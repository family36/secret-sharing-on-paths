"""Finite cross-checks for REPORT.md. Python standard library only."""
from collections import Counter
from itertools import combinations, permutations, product

T = range(3)
arcs = tuple(permutations(T, 2))


def local():
    # k_b^s=1,2. Every positive A-symbol uses all three b exactly
    # once across the two secrets, with weights k_b^s/2.
    surviving = []
    for one in product(range(2), repeat=3):
        k = [[1 + (s != one[b]) for b in T] for s in range(2)]
        good = [f for f in product(range(2),repeat=3)
                if all(sum(k[s][b] for b in T if f[b]==s)==2 for s in range(2))]
        if good:
            assert len(set(one))==1
            assert len(good)==3
            surviving.append(one)
    assert len(surviving)==2
    # Only a permutation of the singleton C-labels can be uniform.
    assert sum(len(set(a))==3 for a in product(T,repeat=3))==6
    checks=0
    for size in (1,2,3):
        for singletons in combinations(T,size):
            for keep in range(1,1<<6):
                edges=[(i,j) for k,(i,j) in enumerate(arcs) if keep>>k&1]
                first={x for x,_ in edges}
                last={y for _,y in edges}
                if first!=last:  # weaker than exact flow balance
                    continue
                missing={3-x-y for x,y in edges}
                if first & missing & set(singletons):
                    continue
                for i in singletons:
                    assert len({i==j for j in missing})==1
                if size>=2:
                    assert len(missing)==1
                checks+=1
    for i,j in product(T,repeat=2):
        a=sum(z==i and z==j for x,y,z in permutations(T))
        b=sum(x==i and y==j for x,y,z in permutations(T))
        assert a!=b
    print("PASS: ternary orientations, marker supports", checks, "and 9 double markers")


def formula(q,cap):
    if q!=2 or any(c>4 for c in cap[1:-1]):
        raise ValueError("Outside the binary interior-at-most-four theorem")
    n=len(cap)
    if n==1:
        return 1 if cap[0]>=1 else None
    if min(cap)<2:
        return None
    if n<=3:
        return 2
    if n==4:
        if 4 in cap[1:-1]:
            return 4
        return 6 if min(cap)>=3 else None
    if n==5:
        if cap[2]==4:
            return 4
        if min(cap)>=3:
            return 6
        return 8 if cap[1]==cap[3]==4 else None
    I=cap[1:-1]
    if any(max(a,b)<4 for a,b in zip(I,I[1:])):
        return None
    F=[0]
    for j in range(1,len(I)+1):
        candidates=[F[-1]]
        if j>=2:
            candidates.append(F[j-2]+1)
        if j>=3 and I[j-2]<4:
            candidates.append(F[j-3]+2)
        F.append(max(candidates))
    return 2**(1+F[-1])


def stars(cap):
    # Independent optimization: an edge can belong to at most one
    # two-edge star. Internal vertices outside those centers cost four.
    m=len(cap)-2
    allowed=(1<<m)-1
    mandatory=sum(1<<i for i,x in enumerate(cap[1:-1]) if x<4)
    best=None
    for p in range(allowed+1):
        if p & (p>>1) or p&mandatory!=mandatory:
            continue
        if best is None or best.bit_count()<p.bit_count():
            best=p
    if best is None:
        return None
    take={i+1 for i in range(m) if best>>i&1}
    ans=[(i,i-1,i+1) for i in sorted(take)]
    ans.extend((i,i+1) for i in range(m+1) if i not in take and i+1 not in take)
    return ans


def realizing(cap):
    n=len(cap)
    N=formula(2,cap)
    if N==6:
        assert n in (4,5)
        for x,y,z in permutations(T):
            yield (x,x,y,y,z)[:n], (x,z,z,y,y)[:n]
        return
    cover=stars(cap)
    assert cover is not None and (1<<len(cover))==N
    for tape in product(range(2),repeat=len(cover)):
        vals=[[],[]]
        for s in range(2):
            row=[[] for _ in cap]
            for block,r in zip(cover,tape):
                row[block[0]].append(r)
                for i in block[1:]:
                    row[i].append(r^s)
            vals[s]=tuple(tuple(part) for part in row)
        yield tuple(vals)


def audit(cap):
    N=formula(2,cap)
    if N is None:
        return 0
    pairs=list(realizing(cap))
    assert len(pairs)==N
    tables=list(zip(*pairs))
    n=len(cap)
    for i in range(n):
        assert len({row[i] for tab in tables for row in tab})<=cap[i]
    for mask in range(1<<n):
        obs=[i for i in range(n) if mask>>i&1]
        a,b=(Counter(tuple(row[i] for i in obs) for row in tab) for tab in tables)
        if mask & (mask>>1):
            assert not (a.keys() & b.keys())
        else:
            assert a==b
    return 1


def packing(n):
    # All packings (positions numbered from one), independent of capacities.
    def visit(pos,twos,threes):
        if pos>=n:
            yield twos,threes
            return
        yield from visit(pos+1,twos,threes)
        if pos+1<n:
            yield from visit(pos+2,twos+(pos,),threes)
        if pos+2<n:
            yield from visit(pos+3,twos,threes+(pos,))
    total=hard=0
    for twos,threes in visit(2,(),()):
        total+=1
        past=[]
        for i in threes:
            start=max(past)+2 if past else 1
            assert start<=i-1
            if n-start+1==5:
                assert past[-1]==i-3 and i==n-3 and i>=5
                assert all(p<=i-6 for p in past[:-1])
                hard+=1
            past.append(i)
        for vertex in (n,*reversed(twos)):
            assert all(abs(vertex-p)>1 and abs(vertex-1-p)>1 for p in past)
            past.append(vertex)
    return total,hard


def main():
    local()
    windows=joint=short=0
    for n in range(2,6):
        for cap in product((2,3,4),repeat=n):
            short+=audit(cap)
    for n in range(6,11):
        for middle in product((2,3,4),repeat=n-2):
            cap=(3,*middle,3)
            cover=stars(cap)
            assert formula(2,cap)==(None if cover is None else 1<<len(cover))
            windows+=1
            if n<=7 and cover is not None:
                joint+=audit(cap)
        total,hard=packing(n)
        print("n",n,"packings",total,"terminal eight-vertex cases",hard)
    print("PASS: binary length 6..10 capacity vectors",windows)
    print("PASS: positive examples, all projections; n=2..5",short,"n=6..7",joint)
    for cap,want in [
        ((3,4,3,4,4,3,4,3),32),
        ((17,4,3,4,4,3,4,9),32),
        ((2,4,3,4,4,3,4,4,3,4,2),128),
        ((3,3,3,3,3,3),None),
        ((3,3,3,3,4,3),None),
        ((8,3,3,4,4,42),None),
        ((2,4,3,4,2),8),((3,4,3,4,3),6)]:
        assert formula(2,cap)==want
        if want:
            audit(cap)
        print("PASS:",cap,"minimum",want)
    for middle in [10,11]:
        try:
            formula(5,(5,15,middle,15,5))
        except ValueError:
            pass
        else:
            raise AssertionError("q=5 is outside the theorem")
    print("PASS: no binary inference on the two five-secret examples")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
