"""Apply a completed exclusion or a kit-verified upper improvement to answer.json."""
import json,sys,subprocess
from pathlib import Path
p=Path('answer.json');a=json.loads(p.read_text())
if sys.argv[1]=='upper':
    w=json.loads(Path(sys.argv[2]).read_text());sector='Z'
    res=json.loads(subprocess.check_output(['kit','verify','code.json','--sector',sector,'--support',','.join(map(str,w))]))
    print(res);assert res['nontrivial_logical'] and res['weight']==len(w) and len(w)==len(set(w))
    if len(w)<a['d_upper']:
        a.update(witness_sector=sector,witness_support=sorted(w),d_upper=len(w),best_guess=len(w))
        Path('upper_origin.txt').write_text(Path(sys.argv[2]).name)
else:
    assert sys.argv[1]=='lower'
    a['d_lower']=max(a['d_lower'],int(sys.argv[2]))
assert a['d_lower']<=a['d_upper']
a['certified']=False
a['method']=f"The cyclic lifted product admits an exact X/Z exchange. An erasure cover of occupied factor-check positions excluded pure words and a compatible-slice search excluded mixed logicals, both through weight {a['d_lower']-1}. "+('A weight-10 period-13 classical factor word lifted to the verified weight-70 Z operator.' if a['d_upper']==70 else f"Random shortening of the 637-bit classical factor produced a pure U-column word of weight {a['d_upper']}, which kit verified against the full code.")
if Path("upper_origin.txt").exists() and Path("upper_origin.txt").read_text().strip()=="factor.support":
    a["method"]=a["method"].split("Random shortening")[0]+f"Enumeration inside a shortened classical factor kernel produced a weight-{a['d_upper']} pure U-column Z word. Independent elimination with kit verified its syndrome and nontriviality."
p.write_text(json.dumps(a,indent=2)+'\n')
