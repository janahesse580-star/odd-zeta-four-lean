"""Independent arithmetic for the G46 contour. The verifier uses only stdlib."""
from fractions import Fraction as F
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from functools import lru_cache
from math import isqrt, comb
import json
from pathlib import Path

D = 42
Q = 10**D
RHO = F(70,46)


def ceildiv(a,b):
    return -((-a)//b)


class I:
    """Endpoints are integers in units of 10^-42. All operations round out."""
    __slots__ = ('lo','hi')
    def __init__(self,l,h):
        self.lo=l
        self.hi=h

    def __add__(self,b):
        return I(self.lo+b.lo,self.hi+b.hi)

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,b):
        return self+-b

    def __mul__(self,b):
        u=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(u)//Q,ceildiv(max(u),Q))

    def __truediv__(self,b):
        if b.lo<=0<=b.hi:
            raise ValueError('division through zero')
        if b.hi<0:
            return (-self)/(-b)
        u=((self.lo*Q,b.lo),(self.lo*Q,b.hi),(self.hi*Q,b.lo),(self.hi*Q,b.hi))
        return I(min(a//t for a,t in u),max(ceildiv(a,t) for a,t in u))

    def square(self):
        high=max(self.lo*self.lo,self.hi*self.hi)
        low=0 if self.lo<=0<=self.hi else min(self.lo*self.lo,self.hi*self.hi)
        return I(low//Q,ceildiv(high,Q))

    def sqrt(self):
        if self.lo<0:
            raise ValueError('negative square root')
        l,h=isqrt(self.lo*Q),isqrt(self.hi*Q)
        return I(l,h+(h*h!=self.hi*Q))

    def hull(self,b):
        return I(min(self.lo,b.lo),max(self.hi,b.hi))

    def max(self,b):
        return I(max(self.lo,b.lo),max(self.hi,b.hi))

    def upper(self):
        return F(self.hi,Q)

    def lower(self):
        return F(self.lo,Q)


def num(x):
    if isinstance(x,I):
        return x
    n,d=F(x).as_integer_ratio()
    return I(n*Q//d,ceildiv(n*Q,d))


ZERO,ONE,TWO,FOUR,EIGHT=map(num,(0,1,2,4,8))


@lru_cache(maxsize=200000)
def log_endpoint(n):
    if n==Q:
        return 0,0
    if n<=0:
        raise ValueError('logarithm through zero')
    with localcontext() as c:
        c.prec=68
        c.rounding=ROUND_HALF_EVEN
        x=Decimal(f'{n}e-{D}')
        y=x.ln()
        # Decimal.ln is correctly rounded, hence the adjacent representable
        # numbers enclose the exact log. Multiplication by 10^D is exact here.
        l=y.next_minus().as_integer_ratio()
        h=y.next_plus().as_integer_ratio()
    return (l[0]*Q//l[1],ceildiv(h[0]*Q,h[1]))


def ln(x):
    return I(log_endpoint(x.lo)[0],log_endpoint(x.hi)[1])


def atan_small(x):
    if max(abs(x.lo),abs(x.hi))>Q//2+4:
        raise ValueError('atan_small: out of range')
    z=x.square()
    term=x
    total=ZERO
    for k in range(68):
        t=term/num(2*k+1)
        total=total+t if k%2==0 else total-t
        term=term*z
    t=term/num(137)
    return I(total.lo-max(abs(t.lo),abs(t.hi)),total.hi+max(abs(t.lo),abs(t.hi)))


PI=num(16)*atan_small(num(F(1,5)))-num(4)*atan_small(num(F(1,239)))


@lru_cache(maxsize=150000)
def atan_point(q):
    x=I(q,q)
    if q<0:
        return -atan_point(-q)
    if q>Q:
        v=ONE/x
        return PI/TWO-I(atan_point(v.lo).lo,atan_point(v.hi).hi)
    if q>Q//2:
        return PI/FOUR+atan_small((x-ONE)/(x+ONE))
    return atan_small(x)


def atan(x):
    return I(atan_point(x.lo).lo,atan_point(x.hi).hi)


def cos01(x):
    # The alternating remainder after term 42 is safely bounded on [0,pi].
    xx=x.square()
    term=ONE
    out=ONE
    for k in range(1,43):
        term=term*xx/num((2*k-1)*2*k)
        out=out+(-term if k%2 else term)
    e=term*xx/num(85*86)
    return I(out.lo-e.hi,out.hi+e.hi)


def parts():
    left=((0,10),(-1,10),(-2,10),(-3,11),(-4,12))
    es=[(a,b,1) for l,r in left for a,b in ((l,r),(82-r,82-l))]
    es += [(18+d,64-d,-m) for d,m in ((0,4),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1))]
    return [(F(a-41,46),F(b-41,46),m) for a,b,m in es]


def poly_mul(a,b):
    v=[ZERO]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]=v[i+j]+x*y
    return v


def poly_sub(a,b):
    return [(a[i] if i<len(a) else ZERO)-(b[i] if i<len(b) else ZERO)
            for i in range(max(len(a),len(b)))]


def derivative(a):
    return [num(i)*a[i] for i in range(1,len(a))]


@lru_cache(None)
def bern_map(n):
    return [[num(F(comb(k,i),comb(n,i))) for i in range(k+1)] for k in range(n+1)]


def bern_bounds(a):
    vals=[]
    for row in bern_map(len(a)-1):
        v=ZERO
        for i,y in enumerate(row):
            v=v+a[i]*y
        vals.append(v)
    return I(min(v.lo for v in vals),max(v.hi for v in vals))


def primitive(q,x,y):
    if not q[1]:
        if not q[0]:
            return ZERO
        return x*(ln(x if q[0]>0 else -x)-ONE)
    return x*(ln(x.square()+y.square())/TWO-ONE)+y*atan(x/y)


class Analytic:
    def __init__(self,data):
        self.data=data
        self.knots=[tuple(map(F,xy)) for xy in data['knots']]
        if not len(self.knots)>=2:
            raise ValueError('too few contour knots')
        self.es=parts()
        self.rho=num(RHO)
        self.es_i=[(num(a),num(b),num(m)) for a,b,m in self.es]
        if not (self.knots[0][1]==0 and F(31,46)<self.knots[0][0]<F(41,46)):
            raise ValueError('intercept outside the common zero strip')
        if not all(x[1]<y[1] for x,y in zip(self.knots,self.knots[1:])):
            raise ValueError('invalid contour orientation')
        self.raw=[tuple(map(F,u)) for u in data['circles']]
        if not all(r>0 and w>0 for _,_,r,w in self.raw) or sum(u[3] for u in self.raw)!=1:
            raise ValueError('invalid probability circle witness')
        self.sites=[(num(x),num(y),num(r),num(w)) for x,y,r,w in self.raw]
        self.two=[t for x,y,r,w in self.sites for t in ((x,y,r,self.rho*w/TWO),(x,-y,r,self.rho*w/TWO))]
        self.energy_panels=int(data.get('energy_panels',128))
        if not 1<=self.energy_panels<=4096:
            raise ValueError('invalid angular panel count')
        m=self.energy_panels
        self.cos=[ONE+cos01(PI*num(F(i,m))) for i in range(1,m+1)] if m>1 else []
        self.energy,self.energy_jensen,self.energy_center,self.overlaps=self.measure_energy()
        self.constant=self.rho*(num(3)-TWO*ln(TWO*self.rho))-self.rho*self.energy
        for a,b,m in self.es_i:
            l=b-a
            self.constant=self.constant-m*l*(ln(l)-ONE)

    def cross(self,d,r,s):
        base=ln(d.max(r).max(s))
        if not self.cos or d.lo>(r+s).hi or (d+r).hi<s.lo or (d+s).hi<r.lo or not d.hi:
            return base,base,False
        if r.hi<s.lo:
            r,s=s,r
        t=(d-r).square()
        mul=TWO*d*r
        rr=s.square()
        v=ZERO
        for co in self.cos:
            v=v+ln((t+mul*co).max(rr))
        val=(v/num(2*self.energy_panels)).max(base)
        # Right Riemann sum: each interval already encloses its numerical
        # value but its high end need not bound the actual circular energy.
        return I(val.lo,val.lo),base,True

    def measure_energy(self):
        E,J,C=ZERO,ZERO,ZERO
        overlaps=0
        for i,(x,y,r,w) in enumerate(self.sites):
            for j,(u,v,s,q) in enumerate(self.sites[:i+1]):
                vv=w*q*(ONE if i!=j else num(F(1,2)))
                dx=(x-u).square()
                a=ln(r) if i==j else None
                dd=(dx+(y-v).square()).sqrt()
                d2=(dx+(y+v).square()).sqrt()
                aa,aj,an=(a,a,False) if a is not None else self.cross(dd,r,s)
                bb,bj,bn=self.cross(d2,r,s)
                E=E+vv*(aa+bb)
                J=J+vv*(aj+bj)
                # Diagnostic center-distance lower bound, undefined for a coincidence.
                C=C+vv*(a if a is not None else ln(dd) if dd.lo>0 else aj)+vv*(ln(d2) if d2.lo>0 else bj)
                overlaps+=int(an)+int(bn)
        return E,J,C,overlaps

    def xy(self,k,t):
        a=self.knots[k]
        b=self.knots[k+1]
        return a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1])

    @lru_cache(maxsize=10000)
    def peak(self,xy):
        q,z=xy
        x,y=num(q),num(z)
        res=-TWO*PI*y
        for (af,bf,_),(a,b,m) in zip(self.es,self.es_i):
            res=res+m*(primitive((q+bf,z),x+b,y)-primitive((q+af,z),x+a,y))
        re,im=x.square()-y.square(),TWO*x*y
        for u,v,r,w in self.two:
            d2=(re-u).square()+(im-v).square()
            res=res+w*ln(d2.max(r.square()))
        return self.constant+res

    @staticmethod
    def phase_part(q0,q1,v,sign):
        x,y=map(num,q0)
        xn,yn=map(num,q1)
        a,b=map(num,v)
        rr,ii=a.square()-b.square(),TWO*a*b
        sign=num(sign)
        l=(sign*(rr*x+ii*y)).hull(sign*(rr*xn+ii*yn))
        # The closest point on the segment is computed exactly in Q.
        dx,dy=v
        cx,cy=q0
        h=min(F(1),max(F(0),-(cx*dx+cy*dy)/(dx*dx+dy*dy)))
        mind=(cx+h*dx)**2+(cy+h*dy)**2
        maxd=max(cx*cx+cy*cy,q1[0]**2+q1[1]**2)
        if mind<=0:
            raise ValueError('non-smooth phase on panel')
        return (l/num(mind).hull(num(maxd))).lo

    def lower_second(self,p0,p1):
        v=(p1[0]-p0[0],p1[1]-p0[1])
        S=0
        for a,b,m in self.es:
            for e,sign in ((a,-m),(b,m)):
                S+=self.phase_part((p0[0]+e,p0[1]),(p1[0]+e,p1[1]),v,sign)
        x,y=map(num,p0)
        dx,dy=map(num,v)
        A=[x.square()-y.square(),TWO*(x*dx-y*dy),dx.square()-dy.square()]
        B=[TWO*x*y,TWO*(x*dy+y*dx),TWO*dx*dy]
        for u,vv,r,w in self.two:
            aa=[A[0]-u,*A[1:]]
            bb=[B[0]-vv,*B[1:]]
            G=[a+b for a,b in zip(poly_mul(aa,aa),poly_mul(bb,bb))]
            bounds=bern_bounds(G)
            r2=r.square()
            if bounds.hi<=r2.lo:
                continue
            wden=I(max(bounds.lo,r2.lo),bounds.hi)
            gd=derivative(G)
            gd2=derivative(gd)
            gp=bern_bounds(gd)
            gpp=bern_bounds(gd2)
            # Compute a signed interval bound, and also the direct Bernstein
            # numerator when it can improve cancellation.
            first=(gpp/wden-gp.square()/wden.square()).lo
            if first<0 and bounds.lo<=r2.hi*3:
                Numer=bern_bounds(poly_sub(poly_mul(gd2,G),poly_mul(gd,gd)))
                first=max(first,(Numer/wden.square()).lo)
            # If the branch can be flat, its second derivative is zero.
            low=min(0,first) if bounds.lo<=r2.hi else first
            S+=(w*I(low,low)).lo
        return S

    def upper(self,k,left,right):
        p0,p1=self.xy(k,left),self.xy(k,right)
        a,b=self.peak(p0).hi,self.peak(p1).hi
        M=max(0,-self.lower_second(p0,p1))
        if not M or abs(a-b)*2>=M:
            return max(a,b)
        return a+ceildiv((M+2*(b-a))**2,8*M)

    def tail(self):
        x,y=map(num,self.knots[-1])
        Rs=x.square()+y.square()
        max_u=I(max((u.square()+v.square()).sqrt().hi for u,v,_,_ in self.two),
                max((u.square()+v.square()).sqrt().hi for u,v,_,_ in self.two))
        if Rs.lo<=max_u.hi:
            raise ValueError('tail circle distance not certified')
        lengths=num(sum(m*(b-a) for a,b,m in self.es if m>0))
        d=-TWO*PI+lengths/y+FOUR*self.rho*Rs.sqrt()/(Rs-max_u)
        if d.hi>=0:
            raise ValueError('failed tail sign')
        return d

    def verify(self,panels):
        if len(panels)>600:
            raise ValueError('panel budget exceeded')
        k=0
        prev=F(0)
        upp=[]
        for i,a,b in panels:
            a,b=F(a),F(b)
            if i!=k or a!=prev or not 0<=a<b<=1:
                raise ValueError('non-partition of the contour')
            upp.append(self.upper(i,a,b))
            if b==1:
                k+=1
                prev=F(0)
            else:
                prev=b
        if k!=len(self.knots)-1 or prev:
            raise ValueError('incomplete panel cover')
        return max(upp),self.tail().hi



"""Exact rational budgets for the five G46 arithmetic frequency bands."""

from collections import Counter
from fractions import Fraction as F


G46_H, G46_L, G46_S = 70, 46, 31
G46_RADII = (16, 17, 18, 19, 20, 21, 23)
G46_MULT = (1, 1, 1, 1, 1, 1, 4)
G46_ZERO_LO = (31, 31, 31, 30, 29)
G46_ZERO_HI = (41, 42, 43, 44, 45)
G46_ENDPOINTS = {*G46_RADII, *G46_ZERO_LO, *G46_ZERO_HI, G46_S}
G46_SMALL_END = F(11, 20)
G46_ROUND = 10**18
G46_HURWITZ_ROUND = 10**26


def g46_require(flag, why):
    if not flag:
        raise ValueError(why)


def g46_hits(lo, hi, t, period):
    return (hi - t) // period - (lo - t) // period


def g46_spans(endpoints):
    signed = {0, *endpoints, *(-x for x in endpoints)}
    return {b - a for a in signed for b in signed if b > a}


def g46_partition(lo, hi, endpoints=G46_ENDPOINTS):
    spans = g46_spans(endpoints) | {2 * G46_H}
    cuts = {lo, hi}
    for length in spans:
        for j in range(max(1, int(length / hi)), int(length / lo) + 1):
            r = F(length, j)
            if lo < r < hi:
                cuts.add(r)
    return sorted(cuts)


def g46_period_partition():
    return sorted({F(0), F(1), F(9, 11),
                   *(F(j, d) for d in g46_spans(G46_ENDPOINTS) for j in range(1, d))})


def g46_ceil_scaled(x, scale):
    x = F(x) * scale
    return -(-x.numerator // x.denominator)


G46_HURWITZ_TERMS = 20


def g46_hurwitz_upper(q, exponent):
    # Every summand and the integral tail is rounded upward independently.
    n, d = q.numerator, q.denominator
    e, scale = exponent, G46_HURWITZ_ROUND
    val = scale * d**e
    upper = sum(-(-val // (n + j * d)**e) for j in range(G46_HURWITZ_TERMS))
    tail = (e - 1) * (n + (G46_HURWITZ_TERMS - 1) * d)**(e - 1)
    upper += -(-(scale * d**(e - 1)) // tail)
    return F(upper, scale)


def g46_small_midpoint(x):
    D, i = 2 * x.denominator, 2 * x.numerator
    walls = sorted({0, D, *[(s * v * i) % D for s in (-1, 1) for v in G46_ENDPOINTS]})
    f = g = 0
    for l, u in zip(walls, walls[1:]):
        t = (l + u) // 2
        poles = sum(m * (g46_hits(-v*i, v*i, t, D) - (2*v*i)//D)
                    for v, m in zip(G46_RADII, G46_MULT))
        zeros = sum(g46_hits(-b*i, -a*i, t, D) + g46_hits(a*i, b*i, t, D) - 2*((b-a)*i//D)
                    for a, b in zip(G46_ZERO_LO, G46_ZERO_HI))
        v = max(0, 4 + poles - zeros)
        f += (u-l) * v
        g += (u-l) * ((v-1)**2 // 4)
    return F(f, D), F(g, D)


def g46_small_row(a, b):
    f, g = g46_small_midpoint((a + b)/2)
    q = (2 if a < F(9, 11) else 1) + a
    value = (b-a)/G46_L * (f*g46_hurwitz_upper(q, 2)
                            + (f+g)*g46_hurwitz_upper(q, 3)/(2*G46_H))
    return dict(a=str(a), b=str(b), f=str(f), g=str(g), upper_units=g46_ceil_scaled(value, G46_ROUND))


def g46_max_cost(bag, capacity):
    score = 0
    for value, count in sorted(bag.items(), reverse=True):
        take = min(capacity, count)
        score += take * value
        capacity -= take
        if capacity == 0:
            break
    return score


def g46_middle_bags(P):
    D, p = 4 * P.denominator, 4 * P.numerator
    R = tuple(v*D for v in G46_RADII)
    A = tuple(v*D for v in G46_ZERO_LO)
    B = tuple(v*D for v in G46_ZERO_HI)
    S = G46_S * D
    walls = sorted({0, p//2, *(min(v%p, -v%p) for v in (*R, *A, *B, S))})
    base = sum(m*(2*r//p) for r, m in zip(R, G46_MULT))-2*sum((b-a)//p for a, b in zip(A,B))
    strips = []
    for l, r in zip(walls, walls[1:]):
        g46_require((l+r) % 2 == 0, 'nonintegral scaled midpoint')
        bag = Counter()
        for t in ((l+r)//2, p-(l+r)//2):
            nz = sum(g46_hits(-b,-a,t,p)+g46_hits(a,b,t,p) for a,b in zip(A,B))
            count = sum(m*g46_hits(-r,r,t,p) for r,m in zip(R,G46_MULT))
            m = sum(m for r,m in zip(R,G46_MULT) if t < r)
            if m:
                nd = count - m
                v0 = nz - nd + base
                lo, hi = (S-t)//p, (S+t)//p
                val = 0
                for a in range(m-1,-1,-1):
                    emax=m-a
                    for first,active in ((1,hi>0),(2,lo!=hi)):
                        if first>emax:
                            continue
                        # On each parity, the active score is nondecreasing
                        # in e, and the inactive score is nonincreasing.
                        e=emax-(emax-first)%2 if active else first
                        reserve=emax-e
                        more = reserve if nd > 0 else min(reserve,nz)
                        val = max(val,a-v0+more+(e+4 if active else 0))
                    if val:
                        bag[val] += 1
            val = 4 + count - nz - base
            if val > 0:
                # After the t representative, the cyclic floor counts are
                # constant. Count tail points in each radius shell at once.
                for i,(lo,hi) in enumerate(zip((0,*R[:-1]),R)):
                    qty = max(0, -((t-hi)//p) - max(1,-((t-lo)//p)))
                    bag[val] += qty*sum(G46_MULT[i:])
        strips.append((r-l, sorted(bag.items(), reverse=True)))
    return D, p, strips


def g46_middle_with_witness(D, p, strips, q):
    h = G46_H * D
    bag = Counter()
    kmax = 2*h//p
    g46_require(type(q) is int and -1 <= q <= kmax, 'invalid middle fold witness')
    if q == -1:
        for width, values in strips:
            for v, qty in values:
                bag[v] += width * qty
        return F(g46_max_cost(bag,h), h*G46_L)
    row=(kmax-q)*(4*h-p*(kmax+q+1))//2
    for width, values in strips:
        offset = 0
        for v, qty in values:
            head=max(0,min(q+1-offset,qty))
            bag[v] += width*head
            for rank in range(offset+head,min(offset+qty,q+(v+1)//2)):
                bag[v-2*(rank-q)] += width
            offset += qty
    return F(row+g46_max_cost(bag,h),h*G46_L)


def g46_middle_row(a,b,q=None):
    D, p, strips = g46_middle_bags((a+b)/2)
    if q is None:
        f,q = min((g46_middle_with_witness(D,p,strips,s),s) for s in range(-1,2*G46_H*D//p+1))
    else:
        f = g46_middle_with_witness(D,p,strips,q)
    return dict(a=str(a),b=str(b),q=q,rate=str(f),upper=str((b-a)*f))


def g46_signed_options(P, r, level):
    beta = sum(m*(2*x//P) for x,m in zip(G46_RADII,G46_MULT)) - 2*sum((b-a)//P for a,b in zip(G46_ZERO_LO,G46_ZERO_HI))
    def mult(t):
        return sum(m for a,m in zip(G46_RADII,G46_MULT) if t < a)
    m1,m2 = mult(r),mult(P-r)
    n = m1 + m2
    z = sum(g46_hits(-b,-a,r,P)+g46_hits(a,b,r,P) for a,b in zip(G46_ZERO_LO,G46_ZERO_HI))
    singular = (G46_S+r)//P>0
    if m2:
        g46_require(m1 and (G46_S+P-r)//P>0,'invalid alias shell')
    if not (m2 or singular):
        constant=(beta,)*m1
        line=tuple(beta+z-m1+1+2*a for a in range(m1))
        if level == 'stronger' and z < m1-1:
            return (constant,line)
        return (line if z>=m1-1 else constant,)
    base = beta+z-n-4
    plain = tuple(base+2*a for a in range(n))
    if (P < 31 or level == 'diagonal' or (level == 'alias' and not m2)
            or (level == 'isolated' and m2)):
        return (plain,)
    if m2:
        head = min(n,max(min(m1,m2)+5,n-3-z))
    else:
        head = max(0,5-sum(a<P-r<b for a,b in zip(G46_ZERO_LO,G46_ZERO_HI)))
    split = tuple(min(beta,base+2*a) if a<head else beta for a in range(n))
    return plain,split


def g46_signed_zones(P,level):
    walls = sorted({F(0),P/2,*(min(v%P,-v%P) for v in G46_ENDPOINTS)})
    return [(u-l,g46_signed_options(P,(u+l)/2,level)) for l,u in zip(walls,walls[1:])]


def g46_signed_candidates(P,level,q):
    kmax = 2 * G46_H // P
    g46_require(type(q) is int and 0 <= q <= kmax, 'invalid signed fold witness')
    blocks=[(w,[tuple(v-2*min(i,q) for i,v in enumerate(a)) for a in options])
            for w,options in g46_signed_zones(P,level)]
    ks={v for _,options in blocks for a in options for v in a}
    basis=sum((2*G46_H-j*P for j in range(q+1,kmax+1)),F(0))
    return ks,blocks,basis


def g46_signed_rate(P, level, q, cutoff):
    ks,blocks,basis = g46_signed_candidates(P,level,q)
    g46_require(type(cutoff) is int and cutoff in ks, 'cutoff is not a signed slot value')
    pen=sum((w*min(sum(max(cutoff-v,0) for v in a) for a in choices)
             for w,choices in blocks),F(0))
    return (basis-G46_H*cutoff+pen)/(G46_H*G46_L)


def g46_signed_row(a,b,level,q=None,cutoff=None):
    P=(a+b)/2
    if q is None:
        best=None
        for q_ in range(2*G46_H//P+1):
            ks,blocks,basis=g46_signed_candidates(P,level,q_)
            for x in sorted(ks):
                pen=sum((w*min(sum(max(x-v,0) for v in a) for a in choices)
                         for w,choices in blocks),F(0))
                v=(basis-G46_H*x+pen)/(G46_H*G46_L)
                if best is None or v<best[0]:
                    best=v,q_,x
        f,q,cutoff=best
    else:
        f=g46_signed_rate(P,level,q,cutoff)
    return dict(a=str(a),b=str(b),q=q,cutoff=cutoff,rate=str(f),upper=str((b-a)*f))


def g46_high_heights(p, isolated=False):
    boundary=max(F(0),p-G46_S)
    ends={boundary,F(23),*(F(x) for x in G46_RADII if boundary<x<23)}
    ends.update(x for v in (*G46_ZERO_LO,*G46_ZERO_HI) for s in (-1,1) for k in range(-2,3)
                if boundary<(x:=s*v+k*p)<23)
    out=[F(0)]*14
    walls=sorted(ends)
    for l,u in zip(walls,walls[1:]):
        t=(l+u)/2
        nz=sum(g46_hits(-b,-a,t,p)+g46_hits(a,b,t,p) for a,b in zip(G46_ZERO_LO,G46_ZERO_HI))
        m=sum(w for r,w in zip(G46_RADII,G46_MULT) if t<r)
        if isolated:
            # For p > Ln there is one pole pair in the class and one singular
            # harmonic evaluation, at p-r. Its fourth derivative sees this
            # many jets after accounting for the numerator's vanishing.
            hit_count=sum(a<p-t<b for a,b in zip(G46_ZERO_LO,G46_ZERO_HI))
            mslots=min(m,max(0,5-hit_count))
        else:
            mslots=m
        for j in range(1,15):
            out[j-1]+=(u-l)*max(0,min(mslots,1+(m+4-nz-j)//2))
    return out


def g46_high_row(a,b,isolated=False):
    left,right=g46_high_heights((3*a+b)/4,isolated),g46_high_heights((a+3*b)/4,isolated)
    total=F(0)
    for u,v in zip(left,right):
        le,ri=(3*u-v)/2,(3*v-u)/2
        g46_require(le>=0 and ri>=0,'negative high-layer endpoint')
        if min(le,ri)<G46_H<max(le,ri):
            l,r=sorted((le,ri))
            f=(G46_H-l)/(r-l)
            total+=(b-a)*(f*(l+G46_H)/2+(1-f)*G46_H)
        else:
            total+=(b-a)*(min(G46_H,le)+min(G46_H,ri))/2
    return dict(a=str(a),b=str(b),upper=str(total/(G46_H*G46_L)))


def g46_tail_factorial():
    return [dict(k=k,a=str(G46_L), b=str(F(2*G46_H,k)),
                 upper=str((F(2*G46_H,k)-G46_L)*(2*G46_H-k*G46_L)/(2*G46_H*G46_L)))
            for k in range(1, 2*G46_H//G46_L+1)]


def g46_rows(walls):
    return zip(walls,walls[1:])


def g46_sum_rows(rows):
    return sum((F(r['upper']) for r in rows),F(0))


def g46_add_isolated_tail(data):
    walls=g46_partition(F(46),F(54))
    high=[g46_high_row(a,b,True) for a,b in g46_rows(walls)]
    budget=g46_sum_rows(high)+g46_sum_rows(data['high_factorial'])
    change=F(data['bands']['high'])-budget
    variants={name:{**row,'isolated_tail_total':str(F(row['total'])-change)}
              for name,row in data['variants'].items()}
    return {**data,'high_sites_isolated':high,'high_with_isolated_head':str(budget),
            'variants':variants}


def g46_arithmetic_data(levels=('diagonal','alias','isolated','split','stronger')):
    small=[g46_small_row(a,b) for a,b in g46_rows(g46_period_partition())]
    middle=[g46_middle_row(a,b) for a,b in g46_rows(g46_partition(G46_SMALL_END,F(25)))]
    sw0=g46_partition(F(25),F(31))
    sw1=g46_partition(F(31),F(46))
    levels0=[g46_signed_row(a,b,'diagonal') for a,b in g46_rows(sw0)]
    levels1={k:[g46_signed_row(a,b,k) for a,b in g46_rows(sw1)] for k in levels}
    high=[g46_high_row(a,b) for a,b in g46_rows(g46_partition(F(46),F(54)))]
    tail=g46_tail_factorial()
    budget={k:str(v) for k,v in zip(('small','middle','25_to_31','high'),
            (F(sum(r['upper_units'] for r in small),G46_ROUND),g46_sum_rows(middle),
             g46_sum_rows(levels0),g46_sum_rows(high)+g46_sum_rows(tail)))}
    base=sum(map(F,budget.values()),F(0))
    return g46_add_isolated_tail(dict(small=small,middle=middle,signed_25_31=levels0,
                signed_31_46=levels1,high_sites=high,high_factorial=tail,bands=budget,
                variants={k:dict(short=str(g46_sum_rows(r)),total=str(base+g46_sum_rows(r))) for k,r in levels1.items()}))


def _g46_verify_rows(walls, given, compare):
    g46_require(type(given) is list and len(given)==len(walls)-1,'wrong arithmetic row count')
    for (a,b),r in zip(g46_rows(walls),given):
        g46_require(compare(a,b,r)==r, f'arithmetic row error at [{a}, {b}]')


def verify_arithmetic(data, level='split', isolated_tail=False):
    """Regenerate all five bands, validating each bounded rational witness."""
    _g46_verify_rows(g46_period_partition(),data['small'],lambda a,b,_:g46_small_row(a,b))
    _g46_verify_rows(g46_partition(G46_SMALL_END,F(25)),data['middle'],lambda a,b,r:g46_middle_row(a,b,r['q']))
    short=lambda mode:lambda a,b,r:g46_signed_row(a,b,mode,r['q'],r['cutoff'])
    _g46_verify_rows(g46_partition(F(25),F(31)),data['signed_25_31'],short('diagonal'))
    _g46_verify_rows(g46_partition(F(31),F(46)),data['signed_31_46'][level],short(level))
    _g46_verify_rows(g46_partition(F(46),F(54)),data['high_sites'],lambda a,b,_:g46_high_row(a,b))
    g46_require(data['high_factorial']==g46_tail_factorial(),'invalid factorial tail rows')
    expected=(F(sum(r['upper_units'] for r in data['small']),G46_ROUND),g46_sum_rows(data['middle']),
              g46_sum_rows(data['signed_25_31']),g46_sum_rows(data['high_sites'])+g46_sum_rows(data['high_factorial']))
    budget=tuple(F(data['bands'][k]) for k in ('small','middle','25_to_31','high'))
    g46_require(expected==budget,'incorrect band budget')
    short_budget=g46_sum_rows(data['signed_31_46'][level])
    total=sum(budget,F(0))+short_budget
    g46_require(short_budget==F(data['variants'][level]['short']) and total==F(data['variants'][level]['total']),
                'incorrect signed short or total budget')
    if isolated_tail:
        _g46_verify_rows(g46_partition(F(46),F(54)),data['high_sites_isolated'],
                         lambda a,b,_:g46_high_row(a,b,True))
        high=g46_sum_rows(data['high_sites_isolated'])+g46_sum_rows(data['high_factorial'])
        g46_require(high==F(data['high_with_isolated_head']),'incorrect isolated tail budget')
        total=total-budget[-1]+high
        g46_require(total==F(data['variants'][level]['isolated_tail_total']),'incorrect isolated tail total')
    return total


PARAM={'L': 46, 'U': 18, 's': 10, 'H': 70, 'derivative': 4, 'prime_slope': 39, 'prime_offset': 1, 'pole_offsets': [0, 0, 0, 0, 2, 3, 4, 5, 6, 7], 'left_zero_intervals': [[0, 10], [-1, 10], [-2, 10], [-3, 11], [-4, 12]]}


def display_upper(x,digits=12):
    scale=10**digits
    limit=ceildiv(F(x).numerator*scale,F(x).denominator)
    sign='-' if limit<0 else ''
    whole,rest=divmod(abs(limit),scale)
    return f'{sign}{whole}.{rest:0{digits}d}'


def main():
    import argparse
    parser=argparse.ArgumentParser(description='Verify the G46 Stage 1B arithmetic and analytic budgets.')
    parser.add_argument('certificate',nargs='?',type=Path,default=Path(__file__).resolve().parent/'g46'/'certificate.json')
    args=parser.parse_args()
    cert=json.loads(args.certificate.read_text(encoding='utf-8'))
    g46_require(cert['format']=='g46-certificate-2','unsupported certificate format')
    g46_require(cert['parameters']==PARAM,'G46 parameters changed')
    g46_require(cert['method']=={'short':'isolated','isolated_tail':True,'hurwitz_terms':G46_HURWITZ_TERMS},'unsupported method')
    geom=cert['analytic']
    a=Analytic(geom)
    analytic,tail=a.verify(geom['panels'])
    A,T=F(analytic,Q),F(tail,Q)
    endpoint_count=len({a.xy(k,F(t)) for k,l,r in geom['panels'] for t in (l,r)})
    g46_require((len(a.knots),len(a.raw),len(geom['panels']),endpoint_count,geom['energy_panels'])==(18,74,188,189,1),'unexpected analytic witness shape')
    C=verify_arithmetic(cert['arithmetic'],'isolated',isolated_tail=True)
    budgets=cert['budgets']
    g46_require(A<=F(budgets['A']),'analytic budget exceeded')
    g46_require(T<=F(budgets['tail_derivative']),'tail derivative budget exceeded')
    g46_require(C==F(budgets['C']),'arithmetic budget differs')
    net=F(budgets['A'])+C
    g46_require(net==F(budgets['net']),'net budget differs')
    g46_require(F(budgets['A'])<=F(-6110891,10**6),'Stage 1B analytic threshold missed')
    g46_require(F(cert['arithmetic']['bands']['small'])<=F(49911,10**6),'small band threshold missed')
    g46_require(net<F(-60,1000),'freeze threshold missed')
    print(f"PASS G46 certificate {cert['format']}")
    print(f"Curve knots {len(a.knots)} | circle pairs {len(a.raw)} | curvature panels {len(geom['panels'])} | distinct endpoints {endpoint_count}")
    print(f"Hurwitz cutoff: {G46_HURWITZ_TERMS} terms plus the integral remainder")
    print(f"Recomputed analytic upper bound <= {display_upper(A)}")
    print(f"Stored analytic budget <= {display_upper(budgets['A'])}")
    data=cert['arithmetic']
    bands=data['bands']
    for label,value in (
        ('(0, 0.55]',bands['small']),('(0.55, 25]',bands['middle']),
        ('(25, 31]',bands['25_to_31']),('(31, 46]',data['variants']['isolated']['short']),
        ('(46, infinity)',data['high_with_isolated_head'])):
        print(f"Arithmetic {label} <= {display_upper(value)}")
    print(f"Arithmetic total <= {display_upper(C)}")
    print(f"Net exponent <= {display_upper(net)}")
    print(f"Vertical-tail derivative <= {display_upper(T)}")


if __name__=='__main__':
    main()
