"""Configuration-model estimate only. Each syndrome row group randomizes its marked sockets."""
import math,numpy as np
from scipy.special import gammaln
L=91;maximum=70
even=np.array([math.comb(13,i) if i%2==0 else 0 for i in range(14)],dtype=np.longdouble)
coeff=np.array([1.],dtype=np.longdouble)
for _ in range(L):coeff=np.convolve(coeff,even)[:2*maximum+1]
def prob(e):
    return coeff[e]/np.longdouble(str(math.comb(13*L,e)))
summ=0
for w in range(1,maximum+1):
    a=np.array([np.longdouble(str(math.comb(L,j)))*prob(2*w-j) if not j%2 else 0 for j in range(w+1)],dtype=np.longdouble)
    b=np.array([np.longdouble(str(math.comb(4*L,j))) for j in range(w+1)],dtype=np.longdouble)
    weight=np.convolve(np.convolve(np.convolve(a,a),a),b)[w]/L
    summ+=weight
    if 0.00001<summ<100000:print(w,float(weight),float(summ))
