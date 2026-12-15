#!/usr/bin/env python3
"""Run a verified checker of `verification/lean` on every job of a code, sector and cutoff, and
form the verdict that its soundness theorem needs.

  python3 run_check.py input   CHECKER CODEFILE X|Z W [--D D]
  python3 run_check.py run     CHECKER CODEFILE X|Z W --out DIR [--D D] [--nproc N] [--chunks C]
                               [--budget B] [--split E R] [--parts-jobs J1,J2,...]
                               [--parts-file FILE] [--sample K] [--exchange PIFILE]
                               [--relabel ORIGINAL PIFILE] [--nice 19] [--bin BINARY]
  python3 run_check.py verdict DIR
  python3 run_check.py paper   CODE --out DIR [--sector X|Z] [--nproc N] [--input FILE] [--sample K]
  python3 run_check.py plan    [CODE]

CHECKER is the name of an executable target of `verification/lean/lakefile.toml`; its binary is
taken from `verification/lean/.lake/build/bin/` (build it first: `lake build CHECKER`), or from
`--bin`, or from the directory in the environment variable QED_BIN_DIR.

`run` asks the checker for its input test and its number of jobs, cuts the jobs into `--chunks`
interleaved chunks (chunk c holds the jobs c, c + C, c + 2C, ...) and runs at most `--nproc` plain
processes at a time, at `nice -n 19`.  Each finished chunk is checked (it must have printed one line
for every job it was given) and stored as DIR/out/<chunk>.jsonl.gz; a chunk that did not finish
leaves only a .tmp file, which is ignored.  Running the same command again resumes: finished chunks
are skipped.  At the end the verdict is written to DIR/verdict.json and printed.

Short-polygon checkers (check06, check06v2, check07, check07g, check24) have two phases.  Phase 1
runs every job as a whole; with `--budget B` a growth run gives up after B nodes, and such a line
(`"aborted": true`) proves nothing.  Phase 2 runs the jobs that gave up, and the jobs named by
`--parts-jobs` (with `--split E R`) or `--parts-file` (lines `JOB E R`), in R parts at split depth E
without node limit.  Named jobs are skipped in phase 1.

`--sample K` runs only the jobs j with j % K == 0 (phase 1 only): a quick test, whose verdict is
INCOMPLETE unless a job returns false.

The verdict (see README.md):
  ACCEPTED    the input test is true and every job j < numJobs is true (for the short-polygon
              checkers: as a whole, or in all R parts of one split), which is the hypothesis of the
              soundness theorem; together with the extra tests of --exchange / --relabel if given;
  REJECTED    some job returned false (without giving up at a node limit): no bound is proved;
  INCOMPLETE  anything else (jobs missing, input test false, extra test missing or false).

`paper CODE` runs the check(s) behind the paper's bound for CODE, as listed in paper_checks.json,
each into DIR/<code>-<checker>-<sector>-<W>; `plan` prints the equivalent `run` commands.
Paths in paper_checks.json are relative to the release root (two levels above this file).
"""
import argparse
import glob
import gzip
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
LEAN = os.path.normpath(os.path.join(HERE, '..', 'lean'))

POLYGON = ('check06', 'check06v2', 'check07', 'check07g', 'check24')
STRIDED = ('check08', 'check08v2', 'check11', 'check21', 'check23', 'check29')
CHECKERS = ('check01',) + POLYGON + STRIDED

# checker -> (soundness theorem, file, theorem for an even cutoff W (d >= W + 2) or None)
THEOREMS = {
    'check01': ('QEDVerify.Check01.check01_sound', 'Check01Sound.lean', 'QEDVerify.Check01.check01_sound_succ'),
    'check06': ('QEDVerify.Check06.check06_sound_parts', 'Check06Sound.lean', 'QEDVerify.Check06.check06_distance'),
    'check06v2': ('QEDVerify.Check06v2.check06v2_sound_parts', 'Check06v2Sound.lean',
                  'QEDVerify.Check06v2.check06v2_distance'),
    'check07': ('QEDVerify.Check07.check07_sound_parts', 'Check07Sound.lean', 'QEDVerify.Check07.check07_distance'),
    'check07g': ('QEDVerify.Check07.G.check07g_sound_parts', 'Check07GSound.lean',
                 'QEDVerify.Check07.G.check07g_distance'),
    'check08': ('QEDVerify.Check08.check08_sound', 'Check08Sound.lean', None),
    'check08v2': ('QEDVerify.Check08v2.check08v2_sound', 'Check08v2Sound.lean', None),
    'check11': ('QEDVerify.Check11.check11_sound', 'Check11Sound.lean', None),
    'check21': ('QEDVerify.Check21.check21_sound', 'Check21Sound.lean', None),
    'check23': ('QEDVerify.Check23.check23_sound', 'Check23Sound.lean', None),
    'check24': ('QEDVerify.Check24.check24_sound_parts', 'Check24Sound.lean', 'QEDVerify.Check24.check24_distance'),
    'check29': ('QEDVerify.Check29.check29_sound', 'Check29Sound.lean', None),
}


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def show(path):
    """A path relative to the release root if it lies inside it."""
    rp = os.path.relpath(os.path.abspath(path), ROOT)
    return path if rp.startswith('..') else rp


def binary_of(checker, given=None):
    if given:
        return os.path.abspath(given)
    d = os.environ.get('QED_BIN_DIR', os.path.join(LEAN, '.lake', 'build', 'bin'))
    return os.path.join(d, checker)


def json_lines(text):
    out = []
    for line in text.splitlines():
        line = line.strip()
        if line.startswith('{') and line.endswith('}'):
            try:
                out.append(json.loads(line))
            except ValueError:
                pass
    return out


def call(argv):
    p = subprocess.run(argv, capture_output=True, text=True)
    recs = json_lines(p.stdout)
    if not recs:
        raise SystemExit(f'no JSON output from: {" ".join(argv)}\n{p.stderr.strip()}')
    return recs[0]


# ---------------------------------------------------------------- the input test and job count

def probe(checker, binp, code, sec, W, D):
    """{'checkInput': bool, 'numJobs': int, ...} for the checker on this file, sector and cutoff."""
    if checker == 'check01':
        # check01 FILE SEC W FIRST STRIDE prints a first line with the input test and the job count
        h = call([binp, code, sec, str(W), str(10 ** 15), '1'])
        return {'checkInput': h['input'], 'numJobs': h['jobs'], 'input_line': h}
    if checker in POLYGON:
        h = call([binp, code, sec, str(W), str(D), 'input'])
        return {'checkInput': h['checkInput'], 'numJobs': h['numJobs'], 'input_line': h}
    if checker == 'check21':
        h = call([binp, code, sec, str(W), 'input'])
        return {'checkInput': h['checkInput'], 'numJobs': h['numJobs'], 'input_line': h}
    h = call([binp, code, sec, str(W), 'input'])
    i = call([binp, code, sec, str(W), 'info'])
    r = {'checkInput': h['checkInput'], 'numJobs': i['numJobs'], 'input_line': h, 'info_line': i}
    if checker == 'check11':
        r['checkExch'] = h.get('checkExch')
    return r


# ---------------------------------------------------------------- running chunks

def phase1_cmd(cfg, lo, step, skipfile):
    c, b, code, sec, W, D, nj = (cfg['checker'], cfg['binary'], cfg['code'], cfg['sector'], cfg['W'],
                                 cfg['D'], cfg['numJobs'])
    if c == 'check01':
        return [b, code, sec, str(W), str(lo), str(step)]
    if c in POLYGON:
        return [b, code, sec, str(W), str(D), 'run', str(lo), str(nj), str(step), skipfile or '-',
                str(cfg['budget'])]
    return [b, code, sec, str(W), 'run', str(lo), str(nj), str(step)]


def part_cmd(cfg, j, E, R, rlo, rstep):
    return [cfg['binary'], cfg['code'], cfg['sector'], str(cfg['W']), str(cfg['D']), 'part', str(j), str(E),
            str(R), str(rlo), str(R), str(rstep), '-', '0']


def run_pool(tasks, nproc, nice):
    """tasks: list of (argv, tmpfile, finalfile, key, expected).  key is 'job' (phase 1) or 'r'
    (phase 2); expected is the sorted list of values that the output must contain exactly."""
    todo = [t for t in tasks if not os.path.exists(t[2])]
    running = []
    failed = []
    prefix = ['nice', '-n', str(nice)] if nice else []
    while todo or running:
        while todo and len(running) < nproc:
            t = todo.pop(0)
            fo = open(t[1], 'w')
            p = subprocess.Popen(prefix + t[0], stdout=fo, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
            running.append((p, fo, t))
        time.sleep(0.2)
        still = []
        for p, fo, t in running:
            if p.poll() is None:
                still.append((p, fo, t))
                continue
            fo.close()
            argv, tmp, final, key, expected = t
            recs = [r for r in json_lines(open(tmp).read()) if 'job' in r]
            got = sorted(r[key] for r in recs)
            if got == expected:
                with open(tmp, 'rb') as fi, gzip.open(final + '.part', 'wb') as fz:
                    fz.write(fi.read())
                os.replace(final + '.part', final)
                os.remove(tmp)
            else:
                failed.append((os.path.basename(final), p.returncode, len(got), len(expected)))
        running = still
    for name, code, got, exp in failed:
        print(f'chunk {name}: exit {code}, {got} of {exp} lines; it will be run again on the next start',
              file=sys.stderr)
    return not failed


def read_out(out, pattern='*.jsonl.gz'):
    for path in sorted(glob.glob(os.path.join(out, 'out', pattern))):
        with gzip.open(path, 'rt') as f:
            for line in f:
                line = line.strip()
                if line.startswith('{') and line.endswith('}'):
                    try:
                        r = json.loads(line)
                    except ValueError:
                        continue
                    if 'job' in r:
                        yield r


def cmd_run(cfg, out, nproc, chunks, nice):
    if not os.path.exists(cfg['binary']):
        raise SystemExit(f'no checker binary {cfg["binary"]}: run `lake build {cfg["checker"]}` in verification/lean')
    os.makedirs(os.path.join(out, 'out'), exist_ok=True)
    runfile = os.path.join(out, 'run.json')
    key = {k: cfg[k] for k in ('checker', 'code', 'sector', 'W', 'D', 'budget', 'sample', 'split', 'parts')}
    if os.path.exists(runfile):
        old = json.load(open(runfile))
        if {k: old['params'].get(k) for k in key} != key:
            raise SystemExit(f'{out} holds a run with other parameters: {old["params"]}')
    pr = probe(cfg['checker'], cfg['binary'], cfg['code'], cfg['sector'], cfg['W'], cfg['D'])
    cfg['numJobs'] = nj = pr['numJobs']
    extra = {}
    if cfg.get('exchange'):
        h = call([cfg['binary'], cfg['code'], 'Z', str(cfg['W']), str(cfg['D']), 'exchange', cfg['exchange']])
        extra['exchange'] = {'pi': cfg['exchange'], 'pi_sha256': sha256(cfg['exchange']),
                             'checkExchange': h['checkExchange']}
    if cfg.get('relabel'):
        orig, pi = cfg['relabel']
        r = call([binary_of('check24r', cfg.get('bin24r')), orig, cfg['code'], pi])
        h = call([cfg['binary'], orig, cfg['sector'], str(cfg['W']), str(cfg['D']), 'input'])
        extra['relabel'] = {'original': orig, 'original_sha256': sha256(orig), 'pi': pi, 'pi_sha256': sha256(pi),
                            'relabelOK': r['relabelOK'], 'same_n': r['same_n'],
                            'checkInput_original': h['checkInput']}
    record = {'params': key, 'binary': cfg['binary'], 'binary_sha256': sha256(cfg['binary']),
              'code_sha256': sha256(cfg['code']), 'probe': pr, 'extra': extra}
    with open(runfile, 'w') as f:
        json.dump(record, f, indent=1)
    if not pr['checkInput']:
        print('the input test of the checker is false: no bound can be proved for this file and sector')
        return cmd_verdict(out)
    K = max(1, cfg['sample'])
    C = max(1, min(chunks, (nj + K - 1) // K))
    skip = set()
    parts = dict()                      # job -> (E, R) to run in parts
    for j, E, R in cfg['parts']:
        parts[j] = (E, R)
    skipfile = None
    if cfg['checker'] in POLYGON and parts:
        skip = set(parts)
        skipfile = os.path.join(out, 'skip.txt')
        with open(skipfile, 'w') as f:
            f.write('\n'.join(str(j) for j in sorted(skip)) + '\n')
    tasks = []
    for c in range(C):
        lo, step = c * K, K * C
        expected = [j for j in range(lo, nj, step) if j not in skip]
        name = f'p1-{c}'
        tasks.append((phase1_cmd(cfg, lo, step, skipfile), os.path.join(out, 'out', name + '.tmp'),
                      os.path.join(out, 'out', name + '.jsonl.gz'), 'job', expected))
    print(f'{cfg["checker"]} {cfg["code"]} sector {cfg["sector"]} W = {cfg["W"]}: {nj} jobs'
          + (f', every {K}-th' if K > 1 else '') + f', {C} chunks, at most {nproc} processes', flush=True)
    ok = run_pool(tasks, nproc, nice)
    if ok and cfg['checker'] in POLYGON and K == 1:
        whole, gave_up, false = set(), set(), False
        for r in read_out(out, 'p1-*.jsonl.gz'):
            if r.get('aborted'):
                gave_up.add(r['job'])
            elif r['verdict']:
                whole.add(r['job'])
            else:
                false = True
        open_jobs = gave_up - whole
        if open_jobs and not cfg['split']:
            print(f'{len(open_jobs)} jobs gave up at the node limit; give --split E R to run them in parts')
        elif open_jobs:
            for j in open_jobs:
                parts.setdefault(j, tuple(cfg['split']))
        todo = sorted((j, ER) for j, ER in parts.items() if j not in whole and j < nj)
        if todo and not false:
            tasks = []
            for j, (E, R) in todo:
                C2 = max(1, min(R, chunks))
                for c in range(C2):
                    name = f'p2-{j}-{E}-{R}-{c}'
                    tasks.append((c, part_cmd(cfg, j, E, R, c, C2), os.path.join(out, 'out', name + '.tmp'),
                                  os.path.join(out, 'out', name + '.jsonl.gz'), 'r', list(range(c, R, C2))))
            tasks.sort(key=lambda t: t[0])                     # interleave the jobs
            print(f'phase 2: {len(todo)} jobs in parts', flush=True)
            run_pool([t[1:] for t in tasks], nproc, nice)
    return cmd_verdict(out)


# ---------------------------------------------------------------- the verdict

def cmd_verdict(out):
    run = json.load(open(os.path.join(out, 'run.json')))
    p, pr, extra = run['params'], run['probe'], run.get('extra', {})
    checker, sec, W = p['checker'], p['sector'], p['W']
    nj = pr['numJobs']
    done = bytearray(nj)
    false_jobs = []
    lines = 0
    split = {}
    for r in read_out(out):
        lines += 1
        j = r['job']
        if checker in POLYGON:
            if r.get('aborted'):
                continue
            if not r['verdict']:
                false_jobs.append(j)
                continue
            if r['R'] == 1:
                if j < nj:
                    done[j] = 1
            else:
                split.setdefault(j, {}).setdefault((r['E'], r['R'], r['B']), set()).add(r['r'])
        else:
            if r['verdict']:
                if j < nj:
                    done[j] = 1
            else:
                false_jobs.append(j)
    for j, fam in split.items():
        if j < nj and any(all(x in rs for x in range(R)) for (E, R, B), rs in fam.items()):
            done[j] = 1
    covered = sum(done)
    thm, thm_file, even_thm = THEOREMS[checker]
    if checker == 'check24' and extra.get('relabel'):
        thm, thm_file, even_thm = ('QEDVerify.Check24.check24_relabel', 'Check24R.lean',
                                   'QEDVerify.Check24.check24_relabel_distance')
    problems = []
    if not pr['checkInput']:
        problems.append('input test false')
    if covered < nj:
        problems.append(f'{nj - covered} jobs missing')
    if checker == 'check21' and W > 28:
        problems.append('check21_sound needs W <= 28')
    rl = extra.get('relabel')
    if rl and not (rl['relabelOK'] and rl['same_n'] and rl['checkInput_original']):
        problems.append('relabelling test false')
    if false_jobs:
        result = 'REJECTED'
    elif problems:
        result = 'INCOMPLETE'
    else:
        result = 'ACCEPTED'
    about = show(rl['original'] if rl else p['code'])
    v = {'checker': checker, 'code': show(p['code']), 'sector': sec, 'W': W, 'D': p['D'],
         'numJobs': nj, 'jobs_true': covered, 'jobs_false': len(set(false_jobs)), 'lines': lines,
         'checkInput': pr['checkInput'], 'result': result, 'problems': problems,
         'theorem': thm, 'theorem_file': 'verification/lean/QEDVerify/' + thm_file}
    if false_jobs:
        v['false_jobs'] = sorted(set(false_jobs))[:20]
    if result == 'ACCEPTED':
        concl = [f'{about}, sector {sec}: no nontrivial logical operator of weight <= {W}, '
                 f'so d_{sec} >= {W + 1} ({thm})']
        if even_thm and W % 2 == 0:
            concl.append(f'all its logical operators have even weight, so d_{sec} >= {W + 2} ({even_thm})')
        ex = extra.get('exchange')
        if checker in ('check07', 'check07g') and sec == 'Z' and ex:
            if not ex['checkExchange']:
                concl.append(f'checkExchange is false on {show(ex["pi"])}: nothing follows for sector X')
            elif W % 2:
                concl.append('the exchange theorem needs an even W: nothing follows for sector X')
            else:
                concl.append(f'checkExchange is true on {show(ex["pi"])}, so d_X >= {W + 2} as well '
                             f'(QEDVerify.Check07.{"G.check07g" if checker == "check07g" else "check07"}'
                             f'_distance_exchange)')
        if checker == 'check11' and sec == 'Z':
            if pr.get('checkExch'):
                concl.append(f'checkExch11 is true, so sector X has no nontrivial logical operator of weight '
                             f'<= {W} either (QEDVerify.Check11.check11_exchange)')
            else:
                concl.append('checkExch11 is false: nothing follows for sector X')
        if checker == 'check11' and W % 2 == 0:
            concl.append(f'if every qubit lies in an odd number of checks of each type (a fact about the file that '
                         f'the checker does not test), every logical operator has even weight '
                         f'(QEDVerify.Code11.even_wt_of_odd_degrees, a separate lemma), so d_{sec} >= {W + 2}')
        if checker == 'check21' and W % 2 == 0:
            concl.append(f'the primary rows partition the qubits (tested by checkInput), so every logical operator '
                         f'has even weight (QEDVerify.even_wt_of_ones_check with QEDVerify.Code06.isCheck_ones_of_partition, '
                         f'separate lemmas), so d_{sec} >= {W + 2}')
        v['conclusion'] = concl
    with open(os.path.join(out, 'verdict.json'), 'w') as f:
        json.dump(v, f, indent=1)
    print(json.dumps(v, indent=1), flush=True)
    return 0 if result == 'ACCEPTED' else 1


# ---------------------------------------------------------------- the paper's checks

def load_plan():
    return json.load(open(os.path.join(HERE, 'paper_checks.json')))


def plan_cfgs(code, entry, input_override=None, sector=None):
    out = []
    for ch in entry['checks']:
        if sector and ch['sector'] != sector:
            continue
        cfg = {'checker': ch['checker'], 'sector': ch['sector'], 'W': ch['W'], 'D': ch.get('D', 0),
               'budget': ch.get('budget', 0), 'split': ch.get('split'),
               'parts': [[j] + list(ch['split']) for j in ch.get('parts_jobs', [])] + ch.get('parts', []),
               'code': input_override or os.path.join(ROOT, entry['input']),
               'exchange': os.path.join(ROOT, ch['exchange']) if ch.get('exchange') else None,
               'relabel': ([os.path.join(ROOT, ch['relabel']['original']), os.path.join(ROOT, ch['relabel']['pi'])]
                           if ch.get('relabel') else None),
               'note': ch.get('note')}
        out.append(cfg)
    return out


def as_command(cfg, outdir):
    rel = lambda p: os.path.relpath(p, ROOT)
    a = ['python3', 'verification/checkers/run_check.py', 'run', cfg['checker'], rel(cfg['code']), cfg['sector'],
         str(cfg['W']), '--out', outdir]
    if cfg['checker'] in POLYGON:
        a += ['--D', str(cfg['D']), '--budget', str(cfg['budget'])]
        if cfg['split']:
            a += ['--split', str(cfg['split'][0]), str(cfg['split'][1])]
        named = [p for p in cfg['parts']]
        if named:
            a += ['--parts', ','.join(f'{j}:{E}:{R}' for j, E, R in named)]
    if cfg.get('exchange'):
        a += ['--exchange', rel(cfg['exchange'])]
    if cfg.get('relabel'):
        a += ['--relabel', rel(cfg['relabel'][0]), rel(cfg['relabel'][1])]
    return ' '.join(a)


# ---------------------------------------------------------------- command line

def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    for name in ('input', 'run'):
        s = sub.add_parser(name)
        s.add_argument('checker', choices=CHECKERS)
        s.add_argument('code')
        s.add_argument('sector', choices=('X', 'Z'))
        s.add_argument('W', type=int)
        s.add_argument('--D', type=int, default=0, help='job depth (short-polygon checkers)')
        s.add_argument('--bin', help='checker binary (default: verification/lean/.lake/build/bin/CHECKER)')
        if name == 'run':
            s.add_argument('--out', required=True)
            s.add_argument('--nproc', type=int, default=4)
            s.add_argument('--chunks', type=int, default=0, help='number of chunks (default 8 per process)')
            s.add_argument('--budget', type=int, default=0)
            s.add_argument('--split', type=int, nargs=2, metavar=('E', 'R'))
            s.add_argument('--parts-jobs', default='', help='J1,J2,...: run these jobs in parts (needs --split)')
            s.add_argument('--parts', default='', help='J:E:R,...: run these jobs in R parts at depth E')
            s.add_argument('--parts-file', help='file with lines "JOB E R"')
            s.add_argument('--sample', type=int, default=1)
            s.add_argument('--exchange', help='check07/check07g, sector Z: permutation file for checkExchange')
            s.add_argument('--relabel', nargs=2, metavar=('ORIGINAL', 'PIFILE'),
                           help='check24 on a relabelled file: the original file and the permutation')
            s.add_argument('--nice', type=int, default=19)
    s = sub.add_parser('verdict')
    s.add_argument('dir')
    s = sub.add_parser('paper')
    s.add_argument('code')
    s.add_argument('--out', required=True)
    s.add_argument('--sector', choices=('X', 'Z'))
    s.add_argument('--input')
    s.add_argument('--nproc', type=int, default=4)
    s.add_argument('--chunks', type=int, default=0)
    s.add_argument('--sample', type=int, default=1)
    s.add_argument('--nice', type=int, default=19)
    s = sub.add_parser('plan')
    s.add_argument('code', nargs='?')
    a = ap.parse_args()

    if a.cmd == 'verdict':
        return cmd_verdict(a.dir)
    if a.cmd == 'plan':
        plan = load_plan()
        for code, entry in plan.items():
            if code == 'about' or (a.code and code != a.code):
                continue
            if not entry['checks']:
                print(f'# {code}: no checker; Lean certificate {entry["certificate"]}')
            for cfg in plan_cfgs(code, entry):
                print(as_command(cfg, f'runs/{code}-{cfg["checker"]}-{cfg["sector"]}-{cfg["W"]}'))
        return 0
    if a.cmd == 'input':
        binp = binary_of(a.checker, a.bin)
        print(json.dumps(probe(a.checker, binp, a.code, a.sector, a.W, a.D)))
        return 0
    if a.cmd == 'paper':
        plan = load_plan()
        if a.code not in plan or a.code == 'about':
            raise SystemExit(f'unknown code {a.code}')
        entry = plan[a.code]
        if not entry['checks']:
            print(f'{a.code}: no checker run; the bound is the Lean certificate {entry["certificate"]}; '
                  f'build it with `lake build` in verification/lean')
            return 0
        rc = 0
        for cfg in plan_cfgs(a.code, entry, a.input, a.sector):
            if not os.path.exists(cfg['code']):
                raise SystemExit(f'input file {cfg["code"]} not found (give --input)')
            cfg.update(binary=binary_of(cfg['checker']), sample=a.sample)
            out = os.path.join(a.out, f'{a.code}-{cfg["checker"]}-{cfg["sector"]}-{cfg["W"]}')
            if cfg.get('note'):
                print(f'{a.code}: {cfg["note"]}')
            rc |= cmd_run(cfg, out, a.nproc, a.chunks or 8 * a.nproc, a.nice)
        return rc
    # run
    parts = []
    if a.parts_jobs:
        if not a.split:
            raise SystemExit('--parts-jobs needs --split E R')
        parts += [[int(j), a.split[0], a.split[1]] for j in a.parts_jobs.split(',') if j]
    if a.parts:
        parts += [[int(x) for x in t.split(':')] for t in a.parts.split(',') if t]
    if a.parts_file:
        parts += [[int(x) for x in l.split()[:3]] for l in open(a.parts_file) if l.strip()]
    if parts and a.checker not in POLYGON:
        raise SystemExit('jobs in parts exist only for the short-polygon checkers')
    cfg = {'checker': a.checker, 'code': os.path.abspath(a.code), 'sector': a.sector, 'W': a.W, 'D': a.D,
           'budget': a.budget, 'split': a.split, 'parts': parts, 'sample': a.sample,
           'binary': binary_of(a.checker, a.bin),
           'exchange': os.path.abspath(a.exchange) if a.exchange else None,
           'relabel': [os.path.abspath(x) for x in a.relabel] if a.relabel else None}
    if a.checker in POLYGON and a.D <= 0:
        raise SystemExit('give the job depth --D for a short-polygon checker')
    return cmd_run(cfg, a.out, a.nproc, a.chunks or 8 * a.nproc, a.nice)


if __name__ == '__main__':
    sys.exit(main())
