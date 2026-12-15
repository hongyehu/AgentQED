from pathlib import Path
import subprocess,sys
checks={'bank33r0.log':'BANK_COMPLETE','bank33r1.log':'BANK_COMPLETE','bank33r2.log':'BANK_COMPLETE','w31r0ref.log':'REFINED','w31r0plane.log':'PENDING_PLANES','three31.log':'PENDING_EXTENSIONS','thirdfilter.log':'PENDING','cap4filter.log':'PENDING','w31cap4wide.log':'{"status":"EXCLUDED"}','w31thirdwide.log':'{"status":"EXCLUDED"}','w31zero.log':'SPARSE_EXCLUDED','w31mixcomplete.log':'{"status":"EXCLUDED"}'}
for tag in ('z31root','z31r1','z31r2'):
    checks[tag+'.log']='PENDING'
    wide=Path(tag+'wide.log');part=tag.removeprefix('z31')
    if wide.exists() and wide.read_text().splitlines()[-1:]==['{"status":"EXCLUDED"}']:checks[tag+'wide.log']='{"status":"EXCLUDED"}'
    else:
        assert Path('last31'+part+'.log').read_text().splitlines()[-1] in ('PENDING','EXCLUDED_DOMAINS')
        assert Path('c31'+part+'.complete').exists()
for p,line in checks.items():assert Path(p).read_text().splitlines()[-1]==line,(p,line)
# The 6608 primary-plane domains were reduced to 1801 by a full-domain soft filter; its remaining file feeds both equality and third-flat proofs.
import struct
assert struct.unpack('i',Path('w31r0.kernels').read_bytes()[:4])[0]==6608
assert struct.unpack('i',Path('w31tail.bin').read_bytes()[:4])[0]==1801
subprocess.run([sys.executable,'record.py','lower','32'],check=True)
print('Both sectors excluded through 31.')
