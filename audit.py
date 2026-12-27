"""Second check of the same proof, written separately from verify.py.
It finds the balanced sets and the area by other formulas, tests every interval of
the boundary order that a visiting path can produce, and uses fixed-point integers
with a proven rounding margin where verify.py uses exact fractions.
Usage: python3 audit.py [cover.json.xz] [number of processes]"""
import itertools, json, lzma, multiprocessing, os, sys
from fractions import Fraction as F
from pathlib import Path

UNIT = 1 << 128          # one unit of the fixed-point numbers is 1/UNIT

def demand(ok, why):
    if not ok:
        raise ArithmeticError(why)

def det(u, v):
    return u[0]*v[1]-u[1]*v[0]

def polygon(N, H):
    """Cut a large square along every side and compare with the list of sides."""
    big = 10
    P = [(F(-big),F(-big)),(F(big),F(-big)),(F(big),F(big)),(F(-big),F(big))]
    for n,h in zip(N,H):
        new = []
        for p,q in zip(P,P[1:]+P[:1]):
            a, b = n[0]*p[0]+n[1]*p[1]-h, n[0]*q[0]+n[1]*q[1]-h
            if a <= 0:
                new.append(p)
            if a*b < 0:
                t = a/(a-b)
                new.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
        P = new
    P = [p for i,p in enumerate(P) if p != P[i-1]]
    demand(len(P) == len(N) and all(abs(c) < big for p in P for c in p), 'bounded, one edge for each side')
    demand(max((p[0]-q[0])**2+(p[1]-q[1])**2 for p in P for q in P) > 1, 'room for a unit segment')
    return sum(det(p,q) for p,q in zip(P,P[1:]+P[:1]))/2

def positive_relations(N):
    """Balanced sets of two or three normals, found by solving for the weights."""
    out = {}
    for i,j in itertools.combinations(range(len(N)),2):
        if det(N[i],N[j]) == 0:
            k = 0 if N[j][0] else 1
            r = -N[j][k]/N[i][k]
            if r > 0:
                out[i,j] = [r,F(1)]
    for i,j,k in itertools.combinations(range(len(N)),3):
        D = det(N[i],N[j])
        if D:
            p, q = -det(N[k],N[j])/D, -det(N[i],N[k])/D
            if p > 0 and q > 0:
                out[i,j,k] = [p,q,F(1)]
    for T,W in out.items():
        demand(all(sum(w*N[i][d] for i,w in zip(T,W)) == 0 for d in (0,1)), 'relation')
    return out

def near(q):
    """Fixed-point value of a fraction, wrong by less than one unit."""
    return q.numerator*UNIT//q.denominator

class Contact:
    """A nonvertical direction. Equal vectors share one object."""
    pool = {}
    __slots__ = ('x','y','right','slope','number')
    def __new__(cls, v):
        c = cls.pool.get(v)
        if c is None:
            c = cls.pool[v] = object.__new__(cls)
            c.x, c.y, c.right = near(v[0]), near(v[1]), v[0] > 0
            c.slope = near(v[1]/v[0])
            c.number = len(cls.pool)
        return c

MINUS, PLUS, TOP = 'minus', 'plus', 'top'

class Audit:
    def __init__(self, cert):
        self.N = [(F(x),F(y)) for x,y in cert['normals']]
        H = [F(h) for h in cert['offsets']]
        self.area = polygon(self.N,H)
        rel = positive_relations(self.N)
        self.sets = [tuple(T) for T in cert['branches']]
        demand(sorted(self.sets) == sorted(rel), 'every balanced set once')
        self.weights = [rel[T] for T in self.sets]
        self.limit = [sum(w*H[i] for i,w in zip(T,W)) for T,W in zip(self.sets,self.weights)]
        self.picks = cert['picks']

    def children(self, t):
        w = F(t)
        c, s = (1-w*w)/(1+w*w), 2*w/(1+w*w)
        demand(c*c+s*s == 1, 'rotation')
        R = [(c*x-s*y,s*x+c*y) for x,y in self.N]
        name = [Contact(v) if v[0] else (PLUS if v[1] < 0 else TOP) for v in R]
        E = [[(name[i],near(w*R[i][0]),near(w*R[i][1])) for i,w in zip(T,W)] for T,W in zip(self.sets,self.weights)]
        out = []
        for k in range(len(E)):
            weak = []
            for q in range(k):
                at = self.picks[k][q]
                demand(len(at) == len(E[q]) and all(z in range(len(E[k])) for z in at), 'picks')
                weak.append((-near(self.limit[q])-1,[(E[k][z][0],-x,-y) for z,(_,x,y) in zip(at,E[q])]))
            out.append(([c for c,_,_ in E[k] if isinstance(c,Contact)],(near(self.limit[k]),E[k]),weak))
        return out

def ring(path, chosen, order):
    S = {c for e in chosen for c in path[e][0]}
    S.update(c for pair in order for c in pair if isinstance(c,Contact))
    right = sorted((c for c in S if c.right), key=lambda c: c.slope)
    left = sorted((c for c in S if not c.right), key=lambda c: c.slope)
    for part in (right,left):
        demand(all(a.slope < b.slope for a,b in zip(part,part[1:])), 'slopes too close to tell apart')
    return [MINUS,PLUS,TOP]+right+left, [MINUS,PLUS]+right+[TOP]+left, right, left

def close(path, order, chosen, keys, weights):
    demand(chosen and all(type(e) is int and 0 <= e < len(path) for e in chosen), 'rows')
    demand(keys == sorted(set(keys)) and all(type(w) is int and w > 0 for w in weights), 'weights')
    store, circle, right, left = ring(path,chosen,order)
    n = len(store)
    rows = [path[e][1] for e in chosen]
    for e in chosen:
        rows += path[e][2]
    demand(0 <= keys[0] and keys[-1] <= n*n+len(rows), 'row numbers')
    fx, fy = dict.fromkeys(store,0), dict.fromkeys(store,0)
    bound = error = 0
    for k,w in zip(keys,weights):
        if k < n*n:
            a, b = store[k//n], store[k%n]
            demand(a is not b, 'pair')
            x, y = (a.x,a.y) if isinstance(a,Contact) else (0,UNIT if a is TOP else -UNIT)
            fx[a] += w*x; fy[a] += w*y
            fx[b] -= w*x; fy[b] -= w*y
            error += 2*w
        elif k == n*n:
            fx[PLUS] += w*UNIT
            fx[MINUS] -= w*UNIT
        else:
            h, row = rows[k-n*n-1]
            bound += w*h
            for c,x,y in row:
                fx[c] += w*x
                fy[c] += w*y
                error += w
    # Every coordinate of every partial sum is wrong by less than `error` units.
    # The stored bound never exceeds the true one, because limits are rounded down.
    demand(bound > 0, 'bound')
    need = {c:set() for c in store}
    need[TOP] = {MINUS,*left}
    need[PLUS].add(TOP)
    for c in right:
        need[c].add(TOP)
    for s,t in order:
        need[t].add(s)
    limit, tested = bound*bound, 0
    place = {c:1 << i for i,c in enumerate(circle)}
    mask = [sum(place[s] for s in need[c]) for c in circle]
    X, Y = [fx[c] for c in circle], [fy[c] for c in circle]
    for start in range(n):
        seen = wanted = x = y = 0
        for q in range(start,start+n-1):
            v = q if q < n else q-n
            seen |= 1 << v
            wanted |= mask[v]
            x += X[v]
            y += Y[v]
            if not wanted & ~seen:
                tested += 1
                if (abs(x)+error)**2+(abs(y)+error)**2 >= limit:
                    demand(False, 'interval too long')
    return tested

def main(cert, part=0, parts=1):
    A = Audit(cert)
    T = cert['tree']
    rot, comp, rows, size, gaps, weights = (T[k][::-1] for k in ('rotations','comparisons','rows','sizes','gaps','weights'))
    todo, leaves, tested = [((),())], 0, 0
    for kind in T['kinds']:
        demand(todo, 'tree ended early')
        path, prior = todo.pop()
        if kind == 'r':
            todo += [(path+(c,),prior) for c in reversed(A.children(rot.pop()))]
        elif kind == 'o':
            chosen, i, j = comp.pop()
            store = ring(path,chosen,prior)[0]
            demand(i in range(len(store)) and j in range(len(store)) and i != j, 'comparison')
            a, b = store[i], store[j]
            todo += [(path,prior+((b,a),)),(path,prior+((a,b),))]
        else:
            demand(kind == 'l', 'node')
            chosen, m = rows.pop(), size.pop()
            demand(0 < m <= len(gaps), 'size')
            g, w = gaps[-m:][::-1], weights[-m:][::-1]
            del gaps[-m:], weights[-m:]
            if leaves % parts == part:
                tested += close(path,prior,chosen,list(itertools.accumulate(g)),w)
            leaves += 1
    demand(not (todo or rot or comp or rows or size or gaps or weights), 'complete tree')
    return A.area, leaves, tested

def read(name):
    with lzma.open(name,'rt') as f:
        return json.load(f)

def share(a):
    return main(read(a[0]),a[1],a[2])

if __name__ == '__main__':
    name = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('cover.json.xz')
    parts = int(sys.argv[2]) if len(sys.argv) > 2 else min(16,os.cpu_count() or 1)
    with multiprocessing.Pool(parts) as pool:
        got = pool.map(share,[(name,k,parts) for k in range(parts)],chunksize=1)
    demand(len({g[:2] for g in got}) == 1, 'all parts agree')
    print('PASS.', got[0][1], 'final cases,', sum(g[2] for g in got), 'intervals tested.')
    print('Area =', got[0][0], '=', float(got[0][0]))
