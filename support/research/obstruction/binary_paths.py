"""Complete binary capacity test and separate constructive table emitter.
The test does not enumerate tapes. Use the emitter only on small cases.
"""
from itertools import permutations, product
from pathlib import Path
from collections import Counter
import importlib.util
import random
import sys

PS=tuple(permutations(range(3)))

def local_module(name):
    path=Path(__file__).with_name(name+".py")
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

pairs=local_module("pairs")
previous=local_module("check")


def profile(d):
    assert d>=3
    return (3,0) if d<=4 else (2,1) if d==5 else (1,1)


def cover(route,forced):
    centers=set(forced)
    if any(i in centers and j in centers for i,j in zip(route,route[1:])):
        return None
    out=[(i,route[k-1],route[k+1]) for k,i in enumerate(route) if i in centers]
    out.extend((i,j) for i,j in zip(route,route[1:]) if i not in centers and j not in centers)
    return out


def plan(c):
    """Return a factorized constructive certificate, or None."""
    c=tuple(c)
    n=len(c)
    if n==1:
        return ("unit",) if c[0]>=1 else None
    if n<1 or min(c)<2:
        return None
    two=next((i for i in range(1,n-1) if c[i]==2),None)
    triple=next((i for i in range(1,n-3) if c[i:i+3]==(3,3,3)),None)
    if two is not None or triple is not None:
        i,q,k=(two,2,1) if two is not None else (triple,3,3)
        left=plan(c[:i-1]+(c[i-1]//q,))
        right=plan((c[i+k]//q,)+c[i+k+1:])
        if left is None or right is None:
            return None
        return ("split",q,left,right)
    cores=[i for i in range(1,n-2) if c[i:i+2]==(3,3)]
    if not cores:
        stars=cover(list(range(n)),[j for j in range(1,n-1) if c[j]<=3])
        return ("body",n,[],[("plain",stars)]) if stars is not None else None

    commands=[]
    sends=[]
    def emit(i):
        if i in sends:
            return False
        sends.append(i)
        return True

    def port(i,side):
        return cores[i]-1 if side=="L" else cores[i]+2

    if any(c[port(j,side)]<3 for j in range(len(cores)) for side in ("L","R")):
        return None

    def long(seq,p,q):
        # p, q are core-and-side pairs or None for an ordinary outer end.
        route=list(seq)
        mods=[]
        forced=set()
        for side,e in enumerate((p,q)):
            if e is None:
                continue
            i,j=(seq[0],seq[1]) if side==0 else (seq[-1],seq[-2])
            m,a=profile(c[i])
            if c[j]<2*m:
                return None
            mods.append((i,j,e,m,a))
            if not a:
                route.remove(i)
            elif c[j] < 2*(m+a):
                forced.add(j)
        guarded={j for i,j,e,m,a in mods}
        forced.update(x for x in route[1:-1] if x not in guarded and c[x]<=3)
        stars=cover(route,forced)
        return None if stars is None else ("long",mods,stars)

    # Each exterior is either empty beyond the flank, one edge, or a long segment.
    for p,seq in [((0,"L"),list(range(port(0,"L"),-1,-1))),
                  ((len(cores)-1,"R"),list(range(port(len(cores)-1,"R"),n)))]:
        if len(seq)==1:
            continue
        d=c[seq[0]]
        if d<=5 and not emit(p[0]):
            return None
        if len(seq)==2:
            if c[seq[1]]<(3 if d<=5 else 2):
                return None
            commands.append(("tail",seq,p,d<=5))
        else:
            job=long(seq,p,None)
            if job is None:
                return None
            commands.append(job)

    for j in range(len(cores)-1):
        p,q=(j,"R"),(j+1,"L")
        seq=list(range(port(*p),port(*q)+1))
        d,v=c[seq[0]],c[seq[-1]]
        if len(seq)==1:
            if d<9:
                return None
            continue
        if d<=5 and not emit(j) or v<=5 and not emit(j+1):
            return None
        if len(seq)==2:
            if d>=6 and v>=6:
                use=(6,6)
            elif v>=9:
                use=(3,9)
            elif d>=9:
                use=(9,3)
            elif d>=5 and v>=8:
                assert (d,v)==(5,8)
                if not emit(j+1):
                    return None
                use=(5,8)
            elif d>=8 and v>=5:
                assert (d,v)==(8,5)
                if not emit(j):
                    return None
                use=(8,5)
            else:
                return None
            commands.append(("two",seq,p,q,use))
        elif len(seq)==3:
            def num(x):
                return 0 if x<=4 else 1 if x==5 else 2
            need=((9,9,6),(9,7,4),(6,4,2))[num(d)][num(v)]
            if c[seq[1]]<need:
                return None
            commands.append(("three",seq,p,q,d,v,need==9))
        else:
            job=long(seq,p,q)
            if job is None:
                return None
            commands.append(job)
    return ("body",n,cores,commands)


def witness(p,s):
    """Yield the equal-weight output rows for one secret."""
    typ,*data=p
    if typ=="unit":
        yield (0,)
        return
    if typ=="split":
        q,left,right=data
        for U in witness(left,s):
            for V in witness(right,s):
                if q==2:
                    for K in range(2):
                        yield (*U[:-1],(U[-1],K),K^s,(V[0],K),*V[1:])
                else:
                    for x,y,z in PS:
                        center=(x,y,y) if s==0 else (y,y,z)
                        yield (*U[:-1],(U[-1],x),*center,(V[0],z),*V[1:])
        return

    n,cores,commands=data
    how_many=0
    for job in commands:
        kind,*arg=job
        if kind in ("plain","long"):
            how_many+=len(arg[-1])
        if kind=="tail":
            how_many+=int(not arg[-1])
        if kind=="two":
            how_many+=int(arg[-1]==(6,6))
        if kind=="three":
            how_many+=int(not arg[-1])

    for perms in product(PS,repeat=len(cores)):
        def port_type(e):
            j,side=e
            return perms[j][0 if side=="L" else 1]

        def miss(e):
            j,side=e
            return pairs.missing(perms[j],s,0,"left" if side=="L" else "right")

        for tape in product(range(2),repeat=how_many):
            bits=iter(tape)
            out=[[] for _ in range(n)]
            for i,p0 in zip(cores,perms):
                for k,x in enumerate(pairs.core(s,p0)):
                    out[i-1+k].append(x)

            for job in commands:
                kind,*arg=job
                if kind=="tail":
                    seq,e,small=arg
                    g,t=seq
                    if small:
                        out[t].append(miss(e))
                    else:
                        R=next(bits)
                        out[g].append(R)
                        out[t].append(R^s)
                elif kind=="two":
                    seq,p0,q0,use=arg
                    g,h=seq
                    R=next(bits) if use==(6,6) else 0
                    d,r=pairs.bridge(*use,perms[p0[0]],perms[q0[0]],s,(0,0),R)
                    for i,f in [(g,d),(h,r)]:
                        if isinstance(f,tuple):
                            assert [f[0]]==out[i]
                            out[i].extend(f[1:])
                        else:
                            assert [f]==out[i]
                elif kind=="three":
                    seq,p0,q0,d,v,classic=arg
                    g,t,h=seq
                    R=0 if classic else next(bits)
                    D,M,V=pairs.nine(d,v,perms[p0[0]],perms[q0[0]],s,(0,0),R,classic)
                    out[t].append(M)
                    for i,f in [(g,D),(h,V)]:
                        if isinstance(f,tuple):
                            assert [f[0]]==out[i]
                            out[i].extend(f[1:])
                        else:
                            assert [f]==out[i]
                else:
                    mods,stars=arg if kind=="long" else ([],arg[0])
                    skip=set()
                    for i,j,e,m,a in mods:
                        value=miss(e)
                        if m==3:
                            out[j].append(value)
                        elif m==2:
                            out[j].append(value==0)
                            if port_type(e)==0:
                                skip.add((i,j))
                            if value==0:
                                skip.add((j,i))
                    for center,*leaves in stars:
                        R=next(bits)
                        if any((center,i) not in skip for i in leaves):
                            out[center].append(R)
                        for i in leaves:
                            if (i,center) not in skip:
                                out[i].append(R^s)
            assert next(bits,None) is None
            yield tuple(tuple(field) for field in out)



def local_feasible(c):
    """Bounded-window version (LOCALITY.md), with a fixed finite alphabet."""
    cap=tuple(min(x,9) for x in c)
    width=min(len(cap),12)
    return width>0 and all(plan(cap[i:i+width]) is not None for i in range(len(cap)-width+1))


def forbidden_window(c):
    """First shortest impossible window as zero-based half-open indices."""
    cap=tuple(min(x,9) for x in c)
    for width in range(1,min(len(cap),12)+1):
        for i in range(len(cap)-width+1):
            if plan(cap[i:i+width]) is None:
                return i,i+width
    return None


def observations(n):
    for i in range(n-1):
        yield False,(i,i+1)
    for mask in range(1,1<<n):
        if mask&(mask>>1) or ((mask|(mask<<1)|(mask>>1))&((1<<n)-1)) != (1<<n)-1:
            continue
        yield True,tuple(i for i in range(n) if mask>>i&1)


def audit(c):
    p=plan(c)
    assert p is not None
    rows=[list(witness(p,s)) for s in (0,1)]
    assert len(rows[0])==len(rows[1]) and rows[0]
    counts=[len({r[i] for tab in rows for r in tab}) for i in range(len(c))]
    assert all(a<=b for a,b in zip(counts,c)),(c,counts)
    for hidden,I in observations(len(c)):
        a,b=(Counter(tuple(row[i] for i in I) for row in tab) for tab in rows)
        if hidden:
            assert a==b,(c,I,p)
        else:
            assert a.keys().isdisjoint(b.keys()),(c,I,p)
    return len(rows[0])


def main():
    count=0
    for n in range(2,9):
        for c in product((2,3,4),repeat=n):
            assert (plan(c) is not None)==(previous.formula(2,c) is not None),c
            count+=1
    print("PASS old interior-at-most-four classification,",count,"cases")
    for d,v in product(range(2,11),repeat=2):
        c=(3,3,3,d,v,3,3,3)
        want=any(d>=x and v>=y for x,y in ((3,9),(5,8),(6,6),(8,5),(9,3)))
        assert (plan(c) is not None)==want,c
        for t in range(2,11):
            c=(3,3,3,d,t,v,3,3,3)
            def cat(x): return 0 if x<=4 else 1 if x==5 else 2
            want=min(d,v)>=3 and t>=((9,9,6),(9,7,4),(6,4,2))[cat(d)][cat(v)]
            assert (plan(c) is not None)==want,c
    print("PASS previous short bridge tables across 810 capacity vectors")
    good=[
      (2,), (2,2,4,5,2,2), (2,2,6,3,3,3,3),
      (3,3,3,5,4,4,3),
      (3,3,3,5,4,4,5,3,2),
      (3,3,3,5,6,5,5,3,3,3),
      (3,3,3,5,4,4,6,4,3,3,3),
      (3,3,3,6,3,4,3,4,6,3,3,3),
      (3,3,3,3,6,2,6,3,3,3,3),
      (3,3,3,6,6,3,3,8,5,3,3,3),
      (3,3,3,5,9,3,3,9,5,3,3,3),
      (3,3,3,5,7,5,3,3,3)]
    bad=[
      (3,3,3,5,5,5,5,3,3,3),
      (3,3,3,5,5,3,6),
      (3,3,3,5,4,2,8),
      (3,3,3,5,8,3,3,8,5,3,3,3),
      (3,3,3,5,8,3,3,5,9,3,3,3),
      (3,3,3,5,8,3,3,5,7,5,3,3,3)]
    for c in bad:
        assert plan(c) is None,c
        assert plan(c[::-1]) is None,c
        print("PASS exclusion",c)
    for c in good:
        print("PASS full construction",c,"tapes",audit(c))
        audit(c[::-1])
    # In the directed clash, every proper interval is feasible.
    c=bad[3]
    for i in range(len(c)):
        for j in range(i+1,len(c)+1):
            if (i,j)!=(0,len(c)):
                assert plan(c[i:j]) is not None,(i,j,c[i:j])
    assert not local_feasible(c)
    assert forbidden_window(c)==(0,12)
    assert local_feasible(c[1:]) and local_feasible(c[:-1])
    print("PASS sharp 12-point capacity obstruction; proper windows pass, and their longest have direct witnesses",audit(c[1:]),audit(c[:-1]))
    rng=random.Random(682)
    extras=0
    for z in range(1500):
        n=rng.randint(2,20)
        c=tuple(rng.choice((2,3,3,3,4,5,5,6,7,8,9,12)) for _ in range(n))
        ok=plan(c) is not None
        assert ok==local_feasible(c),("local radius and clamp",c)
        assert ok==(plan(tuple(min(x,9) for x in c)) is not None),("clamp",c)
        assert ok==(plan(c[::-1]) is not None),("reversal",c)
        if ok:
            raised=list(c)
            i=rng.randrange(n)
            raised[i]+=1
            assert plan(raised) is not None,("monotonicity",c,raised)
            if n<=9 and extras<90:
                audit(c)
                extras+=1
    print("PASS locality/clamping/reversal/monotonicity on 1500 seeded vectors and",extras,"further witnesses")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    if len(sys.argv)==1:
        main()
    elif sys.argv[1]=='--local':
        print('YES' if local_feasible(tuple(map(int,sys.argv[2:]))) else 'NO')
    elif sys.argv[1]=='--witness':
        cap=tuple(map(int,sys.argv[2:]))
        window=forbidden_window(cap)
        if window is None:
            print('YES' if cap else 'NO (empty path)')
        else:
            a,b=window
            print('NO; shortest forbidden window',a+1,'through',b,cap[a:b])
    else:
        capacity=tuple(map(int,sys.argv[1:]))
        print("YES" if plan(capacity) is not None else "NO")
