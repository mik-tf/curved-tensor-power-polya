"""MT-425. Independent integer arrays, beta integrals by expansion, numerical heat diagnostics."""
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, factorial as f, prod, isqrt, sqrt, exp, gamma, log, pi
if not __debug__: raise RuntimeError("assertions required")
print("MT-425 boundary scan 2026-12-26. Theorem 1, hemisphere classification and tail lemma")
T=12000
# Machin identity, alternating partial sums
def atan(k,n):
    return sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(n))
lo=16*atan(5,12)-4*atan(239,5)
hi=16*atan(5,13)-4*atan(239,4)
eu=sum(Q(1,f(i)) for i in range(15))+Q(2,f(15))
def G(k): # rational part of Gamma(1+k/2)
    return Q(prod(range(k,0,-2)),2**((k+1)//2))
def coeff(d,n,z):
    return (G(d)/f(d))**n/G(n*d)*z**((d%2)*(n//2))
def modes(d):
    prev=0
    for l in range(1,110):
        e=l*(l+d-1)
        if e>T: break
        cum=comb(l+d-1,d)
        yield e,cum-prev
        prev=cum
def conv(x,a):
    y=[0]*(T+1)
    for i,c in enumerate(x):
        if c:
            for e,v in a:
                if i+e>T: break
                y[i+e]+=c*v
    return y
def tail(d,g,c):
    b=Q(d-1,2)
    def I(j):
        return sum(Q((-1)**i*comb(g,i),j+2*i+1) for i in range(g+1))
    def M(j):
        q=Q(j**j*(2*g)**(2*g),(j+2*g)**(j+2*g))
        return Q(isqrt(int(q*10**24))+1,10**12)
    omitted=sum(Q(k,2)**(d-2) for k in range(d-1,0,-2))
    assert omitted<=b**(d-1)
    assert 10*b**(d-1)<(M(d-2)-Q(1,10**12))*109**(d-2)
    gap=109*(b*I(d-2)-M(d-1))-Q(11,10)*b*M(d-2)-(g+Q(d,2))*c*I(d-1)
    assert gap>0
    print("tail d,g,c,slack",d,g,c,round(float(gap),9))
def riesz(d,g,a):
    den=f(d)*prod(d+2*i for i in range(1,g+1))
    num=f(g)*2**g
    u=d*64
    steps=0
    while u<64*T:
        step=max(1,u//240)
        while True:
            v=min(64*T,u+step)
            s=sum(m*(v-64*e)**g for e,m in a if 64*e<v)
            if (s*den)**2*64**d<=num*num*u**(2*g+d): break
            step//=2
            assert step
        u=v
        steps+=1
    print("Riesz intervals",d,steps)
    tail(d,g,Q((d-1)**2,4))
assert Q(18591,100000)**2>Q(108,3125) and Q(3248,10000)**2>Q(27,256)
assert 65*Q(1409,100000)>Q(3248,10000)+3*hi/16
print("d=3 special tail R>=65 PASS")
for d,last in enumerate([1,2,2,3,11],2):
    a=list(modes(d))
    assert sum(v for e,v in a)**last<2**384
    if d>2: riesz(d,33 if d==6 else 2,a)
    x=[1]
    for n in range(1,last+1):
        x=conv(x,a)
        N=list(accumulate(x))
        if n<last:
            L=d*n+(8 if d==6 and n>1 else 0)
            assert N[L]**2>coeff(d,n,hi)**2*L**(n*d)
            print("counterexample d,n,L,N,ratio",d,n,L,N[L],round(N[L]/float(coeff(d,n,hi))/L**(n*d/2),8))
            if n==1: continue
        shift=4 if n<last else 0
        C=coeff(d,n,lo)
        best=0
        for L in range(d*n,T+1):
            assert (N[L]*C.denominator)**2<=C.numerator**2*(L+shift)**(n*d)
            if L<=(6000 if d==3 else 2999) and (not best or N[L]**2*best**(n*d)>N[best]**2*L**(n*d)): best=L
        if not shift: print("pass d,n,peak L,ratio",d,n,best,round(N[best]/float(C)/best**(n*d/2),9))
        if d in (4,6) or (d==5 and n==3):
            b2=Q((d-1)**2,4)
            tail(d,(n-1)*d//2,b2+(b2 if n==2 else 4)-shift)
for d in range(7,21):
    sq=(G(d)/f(d))**2*hi**(d%2)*(2*eu)**d
    assert sq<(Q(865,1000) if d%2 else Q(521,1000))**2
    for n in range(1,65): assert coeff(d,n,hi)**2*(n*d)**(n*d)<sq**n
    print("all n fail d,ground bracket upper (rounded)",d,round(sqrt(sq),10))
# Heat tests, independent doubles. Mixed example S2+ disjoint union S2.
def heat(d,t,N=False):
    return sum(comb(l+d-2+int(N),d-1)*exp(-t*l*(l+d-1)) for l in range(1-int(N),int(12/sqrt(t))+4))*t**(d/2)*f(d)/gamma(1+d/2)
for d in range(2,21):
    for t in (1e-4,1e-6,1e-8):
        assert heat(d,t)<1<heat(d,t,True)
    assert heat(d,100)<1<heat(d,100,True)
    if d>=7: assert heat(d,.5)>1
    for l in range(1,51):
        assert (f(d)*sum(comb(j+d-1,d-1) for j in range(l)))**2>=(l*(l+d-1))**d
for t in (1e-6,.01,.5,100):
    D,N=heat(2,t),heat(2,t,True)
    assert (D+2*N)/3>1
    if t==100: assert (2*D+N)/3>1
# D7 heat continuity forces an equality between the two strict signs.
a,b=.001,.5
assert heat(7,a)<1<heat(7,b)
for _ in range(42):
    t=(a+b)/2
    if heat(7,t)<1: a=t
    else: b=t
print("D7 heat equality numerical bracket",a,b)
for n in range(1,65):
    assert abs(heat(7,a)**n-1)<1e-9 and coeff(7,n,hi)**2*(7*n)**(7*n)<1
    for L in (0,Q(1,10**20)):
        W=(L/2)**n/f(n)
        assert 0<=W<1<=2**n # D no modes, mixed D one zero, mixed N 2^n
        assert (L>0)==(W>0)
    # On [0,1] the sign gap integrates to a positive value even after weighting by exp(-t L).
    assert 0<Q(1,2**n*f(n)*(n+1))<1 # integral of W and complementary gap both positive
print("zero, small positive, short/long time, mixed components, strict integral obstruction PASS")
# N4 for S2+, compact x in [1/2,8]. Solve by bisection and use monotone heat ratio.
def stats(t):
    w=[(l*(l+1),(l+1)*exp(-t*l*(l+1))) for l in range(60)]
    z=sum(v for e,v in w)
    m=sum(e*v for e,v in w)/z
    return m,sum((e-m)**2*v for e,v in w)/z,2*t*z
r=stats(.05)[2]
assert stats(.05)[0]>8 and stats(3)[0]<.25 and r>1
for n in (2**16,2**32,2**48):
    delta=n**(-.25)
    for i in range(61):
        x=.5+i/8
        a,b=.05,3
        for _ in range(52):
            t=(a+b)/2
            m,v,q=stats(t)
            if m>x-2*delta: a=t
            else: b=t
        assert x-3*delta<m<x-delta<x and q>=r and v<128 and 128/sqrt(n)<=.5
    gain=log(r)-9*delta-log(2)/n
    print("N4 n,conservative log gain/n",n,gain)
assert gain>0
print("PASS")
