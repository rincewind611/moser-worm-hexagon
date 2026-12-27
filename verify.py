"""Exact check that a convex polygon covers every curve of length 1, using
rotations and translations only. Python 3.9 or later, standard library only.
Usage: python3 verify.py [cover.json.xz] [number of processes]"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
import json, lzma, multiprocessing, os, sys

DOWN, UP = (0,-1,1), (0,1,1)

def check(ok, why):
    if not ok:
        raise ValueError(why)

def cross(u, v):
    return u[0]*v[1]-u[1]*v[0]

def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]

# ---------------------------------------------------------------- the polygon

def shape(normals, offsets):
    """Vertices and area of {x : n.x <= h}, with the sides counterclockwise."""
    m = len(normals)
    check(m == len(offsets) and m >= 3, 'sides')
    below = lambda w: w[1] < 0 or (w[1] == 0 and w[0] < 0)
    turns = 0
    for i in range(m):
        u, v = normals[i-1], normals[i]
        check(cross(u,v) > 0, 'sides must turn left by less than half a turn')
        turns += below(u) and not below(v)
    check(turns == 1, 'one full turn')
    V = []
    for i in range(m):
        u, v, g, h = normals[i-1], normals[i], offsets[i-1], offsets[i]
        D = cross(u,v)
        V.append(((g*v[1]-h*u[1])/D, (h*u[0]-g*v[0])/D))
    for i,p in enumerate(V):
        for j in range(m):
            s = dot(normals[j],p)-offsets[j]
            check(s == 0 if j in (i,(i-1) % m) else s < 0, 'every side carries an edge')
    area = sum(cross(V[i-1],V[i]) for i in range(m))/2
    check(any((p[0]-q[0])**2+(p[1]-q[1])**2 > 1 for p in V for q in V), 'a unit segment fits')
    return V, area

def balanced(normals):
    """All minimal positive relations sum w_i n_i = 0 between the normals."""
    m, found = len(normals), {}
    for i in range(m):
        for j in range(i+1,m):
            u, v = normals[i], normals[j]
            if cross(u,v) == 0 and dot(u,v) < 0:
                found[i,j] = (-dot(u,v)/dot(u,u), Q(1))
            for k in range(j+1,m):
                w = normals[k]
                a, b, c = cross(v,w), cross(w,u), cross(u,v)
                if min(a,b,c) > 0 or max(a,b,c) < 0:
                    found[i,j,k] = (a/c, b/c, Q(1))
    for T,W in found.items():
        check(min(W) > 0 and all(sum(w*normals[i][d] for i,w in zip(T,W)) == 0 for d in (0,1)), 'relation')
    return found

class Cover:
    def __init__(self, proof):
        self.normals = [(Q(x),Q(y)) for x,y in proof['normals']]
        self.offsets = [Q(h) for h in proof['offsets']]
        self.vertices, self.area = shape(self.normals,self.offsets)
        rel = balanced(self.normals)
        order = [tuple(T) for T in proof['branches']]
        check(len(order) == len(rel) and set(order) == set(rel), 'every balanced set is a branch')
        self.branches = [[(i,w) for i,w in zip(T,rel[T])] for T in order]
        bounds = [sum(w*self.offsets[i] for i,w in g) for g in self.branches]
        check(min(bounds) > 0, 'positive bounds')
        self.scale = lcm(*(b.denominator for b in bounds))
        self.H = [int(b*self.scale) for b in bounds]
        self.picks = proof['picks']
        check(len(self.picks) == len(order), 'picks')
        for k,row in enumerate(self.picks):
            check(len(row) == k and all(len(p) == len(self.branches[q]) and
                  all(type(z) is int and 0 <= z < len(self.branches[k]) for z in p)
                  for q,p in enumerate(row)), 'picks')
        self.packed = []
        for x,y in self.normals:
            d = lcm(x.denominator,y.denominator)
            self.packed.append((int(x*d),int(y*d),d))

    def rows(self, t):
        """The branches of the rotation with half-angle tangent t: for each one
        its bound, its strict row, and the weak rows from earlier branches.
        A vector (x,y,d) stands for (x/d,y/d) and is in lowest terms."""
        w = Q(t)
        a, b = w.numerator, w.denominator
        c, s, d = b*b-a*a, 2*a*b, a*a+b*b
        check(d > 0 and c*c+s*s == d*d, 'proper rotation')
        R = []
        for x,y,z in self.packed:
            X, Y, Z = c*x-s*y, c*y+s*x, d*z
            g = gcd(X,Y,Z)
            R.append((X//g,Y//g,Z//g))
        E = []
        for g in self.branches:
            row = []
            for i,w in g:
                x, y, z = R[i]
                contact = R[i] if x else (1 if y < 0 else 2)
                row.append((contact,w.numerator*x,w.numerator*y,w.denominator*z))
            E.append(row)
        out = []
        for k,row in enumerate(E):
            new = [r[0] for r in row if type(r[0]) is tuple]
            weak = [(-self.H[q],[(row[z][0],-x,-y,d) for z,(_,x,y,d) in zip(self.picks[k][q],E[q])])
                    for q in range(k)]
            out.append((new,(self.H[k],row),weak))
        return out

# ------------------------------------------------------------- the final cases

def boundary_order(vectors):
    """Right-facing vectors from down to up, then left-facing ones from up to down.
    Sorting uses floating point. The exact test afterwards makes it safe."""
    out = []
    for side in (1,-1):
        part = sorted((v for v in vectors if v[0]*side > 0), key=lambda v: v[1]/v[0])
        check(all(cross(u,v) > 0 for u,v in zip(part,part[1:])), 'boundary order')
        out += part
    check(len(out) == len(vectors), 'vertical direction')
    return out

def labels(path, es, prior):
    check(es and all(type(e) is int and 0 <= e < len(path) for e in es), 'selected rows')
    used = {v for e in es for v in path[e][0]}
    for pair in prior:
        for v in pair:
            if type(v) is tuple:
                used.add(v)
    return [0,1,2]+boundary_order(used)

@lru_cache(maxsize=512)
def families(r, s):
    """The four families of visited sets: a block [i,j) plus an optional endpoint k."""
    n = 3+r+s
    blocks, member = [], [0]*n
    def add(i, j, k=-1, complement=False):
        bit = 1 << len(blocks)
        blocks.append((i,j,k))
        for t in range(n):
            if (i <= t < j or t == k) != complement:
                member[t] |= bit
    for i in range(3+r,n):
        for j in range(i+1,n+1):
            add(i,j)
    for i in range(3+r,n+1):
        add(i,n,0)
    for j in range(3,4+r):
        add(3,j,1,True)
    for i in range(3,3+r):
        for j in range(i+1,4+r):
            add(i,j,-1,True)
    return blocks, member

@lru_cache(maxsize=4096)
def possible(r, s, order):
    blocks, contains = families(r,s)
    alive = (1 << len(blocks))-1
    for a,b in order:
        alive &= ~contains[b] | contains[a]
    return [b for i,b in enumerate(blocks) if alive >> i & 1]

def leaf(path, es, keys, weights, prior, scale):
    ids = labels(path,es,prior)
    index = {v:i for i,v in enumerate(ids)}
    n = len(ids)
    nn, strict = n*n, n*n+len(es)
    rows = [path[e][1] for e in es]
    for e in es:
        rows += path[e][2]
    check(len(keys) == len(weights) and all(type(w) is int and w > 0 for w in weights) and
          all(type(k) is int for k in keys) and 0 <= keys[0] and keys[-1] <= nn+len(rows) and all(a < b for a,b in zip(keys,keys[1:])), 'weights')
    check(any(nn < k <= strict for k in keys), 'a strict row')
    ids[:3] = DOWN, DOWN, UP
    # Total coefficient of each contact, grouped by denominator first.
    X, Y, rhs, chosen, D = [0]*n, [0]*n, 0, [], 1
    support = []
    for k,w in zip(keys,weights):
        if k < nn:
            i, j = divmod(k,n)
            check(i != j, 'support row')
            support.append((i,j,w))
        elif k > nn:
            h, row = rows[k-nn-1]
            rhs += w*h
            for v,x,y,d in row:
                chosen.append((v if type(v) is int else index[v],w*x,w*y,d))
        else:
            chosen += [(0,-w,0,1),(1,w,0,1)]
    D = lcm(*{ids[i][2] for i,_,_ in support},*{c[3] for c in chosen})
    up = {}
    for i,j,w in support:
        if i not in up:
            x, y, d = ids[i]
            up[i] = x*(D//d), y*(D//d)
        x, y = up[i]
        X[i] += w*x
        Y[i] += w*y
        X[j] -= w*x
        Y[j] -= w*y
    for i,x,y,d in chosen:
        X[i] += x*(D//d)
        Y[i] += y*(D//d)
    check(sum(X) == 0 == sum(Y), 'zero total')
    # Every visited set must have total coefficient F/D with |F|/D < rhs/scale.
    r = sum(v[0] > 0 for v in ids[3:])
    order = tuple((v if type(v) is int else index[v],u if type(u) is int else index[u]) for v,u in prior)
    sx, sy = list(accumulate(X,initial=0)), list(accumulate(Y,initial=0))
    big = 0
    for i,j,k in possible(r,n-3-r,order):
        x, y = sx[j]-sx[i], sy[j]-sy[i]
        if k >= 0:
            x += X[k]
            y += Y[k]
        z = x*x+y*y
        if z > big:
            big = z
    check(rhs > 0 and big*scale*scale < (rhs*D)**2, 'length bound')

# --------------------------------------------------------------- the case tree

def verify(proof, part=0, parts=1):
    """Walk the whole tree. Test the final cases whose number is `part` modulo `parts`."""
    P = Cover(proof)
    T = proof['tree']
    kinds = T['kinds']
    rotation, comparison = iter(T['rotations']), iter(T['comparisons'])
    chosen, gaps, weights = iter(T['rows']), T['gaps'], T['weights']
    sizes = T['sizes']
    stack, at, count = [([],[])], 0, dict(r=0,o=0,l=0)
    for kind in kinds:
        path, prior = stack.pop()
        if kind == 'r':
            stack += [(path+[row],prior) for row in reversed(P.rows(next(rotation)))]
        elif kind == 'o':
            es, i, j = next(comparison)
            ids = labels(path,es,prior)
            check(type(i) is type(j) is int and 0 <= i < len(ids) and 0 <= j < len(ids) and i != j, 'comparison')
            stack += [(path,prior+[(ids[j],ids[i])]),(path,prior+[(ids[i],ids[j])])]
        else:
            check(kind == 'l', 'node')
            es, size = next(chosen), sizes[count['l']]
            if count['l'] % parts == part:
                check(size > 0 and at+size <= len(gaps), 'size')
                leaf(path,es,list(accumulate(gaps[at:at+size])),weights[at:at+size],prior,P.scale)
            at += size
        count[kind] += 1
    check(not stack and at == len(gaps) == len(weights) and count['l'] == len(sizes), 'complete tree')
    check(next(rotation,None) is next(comparison,None) is next(chosen,None) is None, 'nothing left over')
    return P, count

def load(name):
    with lzma.open(name,'rt',encoding='utf-8') as f:
        return json.load(f)

def job(args):
    name, part, parts = args
    P, count = verify(load(name),part,parts)
    return P.area, len(P.normals), count

if __name__ == '__main__':
    name = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('cover.json.xz')
    parts = int(sys.argv[2]) if len(sys.argv) > 2 else min(16,os.cpu_count() or 1)
    with multiprocessing.Pool(parts) as pool:
        results = pool.map(job,[(name,k,parts) for k in range(parts)],chunksize=1)
    check(len(results) == parts and all(r == results[0] for r in results), 'all parts agree')
    area, sides, count = results[0]
    print('PASS.', sides, 'sides,', count['l'], 'final cases,', count['r'], 'rotations,', count['o'], 'comparisons.')
    print('Area =', area, '=', float(area))
