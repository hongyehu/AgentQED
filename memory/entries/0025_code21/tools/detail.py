import json,itertools,numpy as np
def detail(code,sym):
 m=len(code['hx'])//4;n=code['n'];assert n==12*m
 shift=[q//m*m+(q+1)%m for q in range(n)]
 def image(rows,p):return {tuple(sorted(p[q] for q in r)) for r in rows}
 rowsets=[image(code[k],range(n)) for k in ['hx','hz']]
 shift_ok=all(image(code[k],shift)==t for k,t in zip(('hx','hz'),rowsets))
 ex=sym['exchange'];assert sorted(ex)==list(range(n))
 exchange_ok=all(image(code[k],ex)==t for k,t in zip(('hx','hz'),rowsets[::-1]))
 assert shift_ok and exchange_ok
 print('complete row-set shift and exchange checked',[(ex[i*m]//m,ex[i*m]%m) for i in range(12)])
 for k in ['hx','hz']:
  e=np.array(code[k][::m])%m;assert all(sorted(r)==[f*m+(t+h)%m for f,h in enumerate(e[i])] for i in range(4) for t,r in enumerate(code[k][m*i:m*i+m]))
  count=sum((e[i,f]-e[j,f]+e[j,g]-e[l,g]+e[l,h]-e[i,h])%m==0 for i,j,l in itertools.combinations(range(4),3) for f,g,h in itertools.permutations(range(12),3))*m
  print(k,'six-cycles',count)
if __name__=='__main__':detail(json.load(open('code.json')),json.load(open('sym.json')))
