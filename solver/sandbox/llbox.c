// llbox: a minimal unprivileged sandbox launcher built on Linux Landlock.
//
//   llbox [--ro PATH]... [--rw PATH]... [--net] -- command [args...]
//
// Everything on the filesystem is denied except the listed paths
// (--ro: read + execute, --rw: full access).  Unless --net is given, all
// TCP bind/connect is denied as well (Landlock ABI >= 4).  Missing paths are
// skipped silently.  No privileges or user namespaces are required.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/landlock.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef LANDLOCK_ACCESS_FS_REFER
#define LANDLOCK_ACCESS_FS_REFER (1ULL << 13)
#endif
#ifndef LANDLOCK_ACCESS_FS_TRUNCATE
#define LANDLOCK_ACCESS_FS_TRUNCATE (1ULL << 14)
#endif
#ifndef LANDLOCK_ACCESS_NET_BIND_TCP
#define LANDLOCK_ACCESS_NET_BIND_TCP (1ULL << 0)
#define LANDLOCK_ACCESS_NET_CONNECT_TCP (1ULL << 1)
#endif

#define FS_READ (LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR)
#define FS_FILE (LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE | \
                 LANDLOCK_ACCESS_FS_TRUNCATE)

struct ruleset_attr_v4 {
  __u64 handled_access_fs;
  __u64 handled_access_net;
};

static int add_path(int ruleset, const char *path, __u64 access) {
  int fd = open(path, O_PATH | O_CLOEXEC);
  if (fd < 0) return 0;  // missing path: skip
  struct stat st;
  if (fstat(fd, &st) != 0) { close(fd); return 0; }
  if (!S_ISDIR(st.st_mode)) access &= FS_FILE;
  struct landlock_path_beneath_attr rule = {.allowed_access = access, .parent_fd = fd};
  int rc = (int)syscall(SYS_landlock_add_rule, ruleset, LANDLOCK_RULE_PATH_BENEATH, &rule, 0);
  close(fd);
  if (rc != 0) { fprintf(stderr, "llbox: cannot add rule for %s: %s\n", path, strerror(errno)); return -1; }
  return 0;
}

int main(int argc, char **argv) {
  int abi = (int)syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
  if (abi < 1) { fprintf(stderr, "llbox: Landlock is unavailable (%s)\n", strerror(errno)); return 126; }
  __u64 fs_all = LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_READ_FILE |
                 LANDLOCK_ACCESS_FS_READ_DIR | LANDLOCK_ACCESS_FS_REMOVE_DIR | LANDLOCK_ACCESS_FS_REMOVE_FILE |
                 LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_DIR | LANDLOCK_ACCESS_FS_MAKE_REG |
                 LANDLOCK_ACCESS_FS_MAKE_SOCK | LANDLOCK_ACCESS_FS_MAKE_FIFO | LANDLOCK_ACCESS_FS_MAKE_BLOCK |
                 LANDLOCK_ACCESS_FS_MAKE_SYM;
  if (abi >= 2) fs_all |= LANDLOCK_ACCESS_FS_REFER;
  if (abi >= 3) fs_all |= LANDLOCK_ACCESS_FS_TRUNCATE;

  int allow_net = 0, first_cmd = -1;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--")) { first_cmd = i + 1; break; }
    if (!strcmp(argv[i], "--net")) allow_net = 1;
    else if ((!strcmp(argv[i], "--ro") || !strcmp(argv[i], "--rw")) && i + 1 < argc) i++;
    else { fprintf(stderr, "llbox: bad argument %s\n", argv[i]); return 125; }
  }
  if (first_cmd < 0 || first_cmd >= argc) {
    fprintf(stderr, "usage: llbox [--ro PATH]... [--rw PATH]... [--net] -- command [args...]\n");
    return 125;
  }
  if (!allow_net && abi < 4) {
    fprintf(stderr, "llbox: this kernel's Landlock (ABI %d) cannot block the network\n", abi);
    return 126;
  }
  struct ruleset_attr_v4 attr = {.handled_access_fs = fs_all, .handled_access_net = 0};
  size_t attr_size = sizeof(__u64);
  if (abi >= 4) {
    attr_size = sizeof(attr);
    if (!allow_net) attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
  }
  int ruleset = (int)syscall(SYS_landlock_create_ruleset, &attr, attr_size, 0);
  if (ruleset < 0) { perror("llbox: landlock_create_ruleset"); return 126; }
  for (int i = 1; i < first_cmd - 1; i++) {
    if (!strcmp(argv[i], "--ro")) { if (add_path(ruleset, argv[++i], FS_READ)) return 126; }
    else if (!strcmp(argv[i], "--rw")) { if (add_path(ruleset, argv[++i], fs_all)) return 126; }
  }
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)) { perror("llbox: PR_SET_NO_NEW_PRIVS"); return 126; }
  if (syscall(SYS_landlock_restrict_self, ruleset, 0)) { perror("llbox: landlock_restrict_self"); return 126; }
  close(ruleset);
  execvp(argv[first_cmd], argv + first_cmd);
  fprintf(stderr, "llbox: cannot exec %s: %s\n", argv[first_cmd], strerror(errno));
  return 127;
}
