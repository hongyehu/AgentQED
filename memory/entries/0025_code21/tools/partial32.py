"""Checkpoint completed branches of the weight-32 decision independently of the distance bound."""
import sys,time,json
from pathlib import Path
from sweep_cover import sweep
budget=int(sys.argv[1]);start=time.monotonic()
for t,b,m in [(16,25,10),(15,24,11),(14,23,12),(13,21,7),(12,21,8)]:
    for lo in range(0,31372,256):
        if time.monotonic()-start>=budget or json.load(open('answer.json'))['d_upper']<=32:break
        sweep('./fused32',32,32,32,t,b,m,0,lo,min(31372,lo+256),256,'Z.dat','proof32')
    else:
        print('finished branch',m,flush=True);continue
    break
