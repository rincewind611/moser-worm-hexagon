"""Turn a proof (the JSON format of moser-worm-cover, or the older nested form)
into the integer form that the Lean checker reads.
Usage: python3 convert.py proof.json[.xz|.gz] directory [files] [most cases in a piece]

The case tree is cut into connected pieces. Each file k.txt starts with the number of its first
piece, the number of pieces, and the balanced sets of sides (bound left out). A piece starts with
the choices that lead to it, last one first: the rotations (cosine and sine times r, then r) with
the number of the branch, and the comparisons. Then its tree follows in preorder:

  R c s r   a rotation, followed by one subtree for each branch
  Cxxxx     a comparison of two labels, followed by two subtrees
  H         a hole: the next piece of the proof comes here
  L... w w  a final case: all small numbers as one character each, then the weights

A label is given by two characters: the number of rotations to go back on the path and the
number of the side in the selected balanced set. `~` stands for the floor and the top contacts."""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import json, gzip, lzma, os, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
import verify as V   # the checker of this repository
sys.setrecursionlimit(100000)

def load(name):
    op = gzip.open if name.endswith('gz') else lzma.open if name.endswith('xz') else open
    with op(name,'rt') as f:
        return json.load(f)

def nested(T):
    """Rebuild the nested tree from the flat lists."""
    rot, cmp_, rows, sizes = iter(T['rotations']), iter(T['comparisons']), iter(T['rows']), iter(T['sizes'])
    kinds, at = iter(T['kinds']), 0
    G, W = T['gaps'], T['weights']
    def go(m):
        nonlocal at
        k = next(kinds)
        if k == 'r':
            t = next(rot)
            return ['r',t]+[go(m) for _ in range(m)]
        if k == 'o':
            c = next(cmp_)
            return ['o',c]+[go(m) for _ in range(2)]
        s = next(sizes); keys = []; x = 0
        for g in G[at:at+s]:
            x += g; keys.append(x)
        w = W[at:at+s]; at += s
        return ['l',next(rows),[list(p) for p in zip(keys,w)]]
    return go

DOWN = {(0,-1):0,(0,-2):1,(0,1):2}
SPECIAL = {0:(0,-1),1:(0,-2),2:(0,1)}
def prim(v):
    if type(v) is int:
        return SPECIAL[v]
    x, y = v[0], v[1]
    g = gcd(x,y)
    return (x//g,y//g)
CH = [chr(48+i) for i in range(79)]

def short(x):
    s = str(x); t = s.rstrip('0')
    return s if len(s)-len(t) < 3 else '%se%d'%(t,len(s)-len(t))

class Conv:
    def __init__(self, proof):
        self.C = C = V.Cover(proof)
        # Integer polygon: N_i = f_i n_i, D <N_i,x> <= g_i.
        self.N = []; h = []
        for (x,y),o in zip(C.normals,C.offsets):
            f = lcm(x.denominator,y.denominator)
            f = Q(f,gcd(int(x*f),int(y*f)))
            self.N.append((int(x*f),int(y*f))); h.append(o*f)
        self.fac = [Q(a[0])/n[0] if n[0] else Q(a[1])/n[1] for a,n in zip(self.N,C.normals)]
        self.D = lcm(*(x.denominator for x in h))
        self.g = [int(x*self.D) for x in h]
        self.kap, self.B = [], []
        for b in C.branches:
            w = [q/self.fac[i] for i,q in b]      # weights for N_i
            k = Q(lcm(*(q.denominator for q in w)))
            z = [int(q*k) for q in w]
            k /= gcd(*z); z = [int(q*k) for q in w]
            self.kap.append(k)
            self.B.append((sum(a*self.g[i] for (i,_),a in zip(b,z)),[(a*self.N[i][0],a*self.N[i][1]) for (i,_),a in zip(b,z)]))
        self.stat = [0,0,0]

    def rot(self, t):
        w = Q(t); a, b = w.numerator, w.denominator
        c, s, d = b*b-a*a, 2*a*b, a*a+b*b
        g = gcd(c,s,d)
        return c//g, s//g, d//g

    def turned(self, r, k):
        c, s, _ = r
        return [(c*x-s*y,s*x+c*y) for x,y in self.B[k][1]]

    def walk(self, node, path, prior):
        """The tree with nodes (kind, data, children, number of cases). The path holds
        the contacts, the rotation, the branch, and the labels: primitive vector -> (side, vector)."""
        if node[0] == 'r':
            r = self.rot(node[1])
            self.stat[0] += 1
            kids = [self.walk(node[2+k],path+[(row,r,k,{prim(v):(i,v) for i,v in enumerate(self.turned(r,k))})],prior)
                    for k,row in enumerate(self.C.rows(node[1]))]
            return ('R',r,kids,sum(k[3] for k in kids))
        if node[0] == 'o':
            c = node[1]
            if len(node) == 6: c, rest = node[1:4], node[4:]
            else: rest = node[2:]
            es, i, j = c
            ids = V.labels([p[0] for p in path],es,prior)
            self.stat[1] += 1
            kids = [self.walk(rest[0],path,prior+[(ids[i],ids[j])]),
                    self.walk(rest[1],path,prior+[(ids[j],ids[i])])]
            return ('C',[self.ref(prim(ids[x]),path)[1] for x in (i,j)],kids,sum(k[3] for k in kids))
        self.stat[2] += 1
        return ('L',self.leaf(node[1],node[2],path,prior),[],1)

    def ref(self, u, path):
        """The vector of a label and its place on the path."""
        if u in DOWN: return u, (78,DOWN[u])
        for e,p in enumerate(reversed(path)):
            if u in p[3]:
                i, v = p[3][u]
                return v, (e,i)
        raise ValueError('label')

    def leaf(self, es, kw, path, prior):
        ids = V.labels([p[0] for p in path],es,prior)
        n = len(ids)
        r = sum(v[0] > 0 for v in ids[3:])
        new = lambda c: c if c < 2 else r+2 if c == 2 else c-1 if c < 3+r else c
        A, refs, P = [None]*n, [None]*n, [None]*n
        for c,v in enumerate(ids):
            P[new(c)] = prim(v)
            A[new(c)], refs[new(c)] = self.ref(prim(v),path)
        assert len(set(P)) == n
        index = {v:c for c,v in enumerate(ids)}
        at = lambda v: new(v if type(v) is int else index[v])
        # real weights of the integer rows
        sup, flo, row = [], Q(0), []
        names = [(e,None) for e in es]+[(e,q) for e in es for q in range(path[e][2])]
        rows = [path[e][0][1] for e in es]
        for e in es: rows += path[e][0][2]
        L = len(path)
        for k,w in kw:
            if k < n*n:
                i, j = divmod(k,n)
                v = ids[i]
                f = Q(2 if v == 1 else 1) if type(v) is int else Q(v[2],gcd(v[0],v[1]))
                a, p = A[new(i)], P[new(i)]
                f *= Q(a[0],p[0]) if p[0] else Q(a[1],p[1])
                sup.append((new(i),new(j),Q(w)/f))
            elif k == n*n:
                flo = Q(w)
            else:
                e, q = names[k-n*n-1]
                _, zs = rows[k-n*n-1]
                _, (c,s,d), kk, _ = path[e]
                b = kk if q is None else q
                # the integer row is d*kap times the given one
                row.append((L-1-e,0 if q is None else q+1,Q(w)/(d*self.kap[b]),[at(t[0]) for t in zs]))
        row.sort(key=lambda t: t[:2])
        allw = [x[2] for x in sup]+[flo]+[x[2] for x in row]
        low = min(x for x in allw if x > 0)
        idx = {v:i for i,v in enumerate(P)}
        cand = [(idx[prim(a)],idx[prim(b)],len(prior)-1-q) for q,(a,b) in enumerate(prior)
                if prim(a) in idx and prim(b) in idx]
        for bits,digits in [(b,d) for b in (4,6,8,12,16,24,40) for d in (3,4,6,10,60)]:
            S = Q(2)**bits/low
            R = lambda x: int(x*S+Q(1,2))
            def few(x):
                """Round to a few digits."""
                x = R(x); k = max(len(str(x))-digits,0)
                return (x+5*10**k//10)//10**k*10**k
            sup1 = [(i,j,few(w)) for i,j,w in sup if R(w)]
            row1 = [(e,k,R(w),z) for e,k,w,z in row if R(w)]
            res = self.check(sup1,few(flo),row1,A,r,path,cand)
            if res: break
        else:
            raise ValueError('leaf fails')
        return self.text(refs,r,sup1,few(flo),row1,*res)

    def check(self, sup, flo, row, A, r, path, cand):
        n, L = len(A), len(path)
        X = [[0,0] for _ in A]
        def add(i,x,y):
            X[i][0] += x; X[i][1] += y
        rhs, total, size = 0, 2*flo, lambda v: abs(v[0])+abs(v[1])
        for i,j,w in sup:
            x, y = A[i]
            add(i,w*x,w*y); add(j,-w*x,-w*y)
            total += 2*w*size(A[i])
        add(1,flo,0); add(0,-flo,0)
        for e,k,w,z in row:
            _, R, kk, _ = path[L-1-e]
            b = k-1 if k else kk
            if k: w = -w
            rhs += w*R[2]*self.B[b][0]
            for (x,y),c in zip(self.turned(R,b),z):
                add(c,w*x,w*y); total += abs(w)*size((x,y))
        if rhs <= 0 or total >= 2**112: return None
        M = (rhs*rhs-1)//(self.D**2)
        S = [(0,0)]
        for x,y in X: S.append((S[-1][0]+x,S[-1][1]+y))
        assert S[-1] == (0,0)
        used, fs = [], {}
        inn = lambda i,j,x: i <= x < j
        for i in range(1,n+1):
            co = i <= r+2
            js = range(2,n+1) if i == 1 else range(i+1,r+3) if co else range(i+1,n+1)
            ex = lambda j,ab: (inn(i,j,ab[0]) and not inn(i,j,ab[1])) if co else (inn(i,j,ab[1]) and not inn(i,j,ab[0]))
            left = [j for j in js if (S[i][0]-S[j][0])**2+(S[i][1]-S[j][1])**2 > M]
            f = []
            while left:
                # prefer comparisons that are used already
                every = used+[c for c in cand if c not in used]
                best = max(range(len(every)),key=lambda q: (sum(ex(j,every[q]) for j in left),-q),default=None)
                if best is None or not any(ex(j,every[best]) for j in left): return None
                if best >= len(used):
                    old = [q for q,c in enumerate(used) if any(ex(j,c) for j in left)]
                    if old: best = old[0]
                    else: used.append(every[best]); best = len(used)-1
                f.append(best); left = [j for j in left if not ex(j,used[best])]
            if f: fs[i] = f
        return used, fs

    def text(self, refs, r, sup, flo, row, used, fs):
        n = len(refs)
        c, w = [r,n-r-3], []
        for z in list(range(2,2+r))+list(range(r+3,n)): c += refs[z]
        c.append(len(sup))
        for i,j,a in sup: c += [i,j]; w.append(short(a))
        w.append(short(flo)); c.append(len(row))
        last = 0
        for e,k,a,z in row:
            assert len(z) == 3
            c += [e-last,k]+z; w.append(short(a)); last = e
        c.append(len(used))
        for t in used: c += t
        c.append(len(fs))
        assert len(used) < 16 and all(len(f) < 8 for f in fs.values())
        for i,f in fs.items(): c += [n-i,len(f)]+f
        return 'L'+''.join(CH[x] for x in c)+' '+' '.join(w)

def line(kind, data):
    if kind == 'R': return 'R %d %d %d'%data
    if kind == 'C': return 'C'+''.join(CH[x] for p in data for x in p)
    return data

def back(p, k):
    """A label seen from k rotations further on."""
    return p if p[0] == 78 else (p[0]+k,p[1])

def cut(t, n):
    """Cut the tree into connected pieces of at most n cases. Returns the text of the pieces in
    preorder and their numbers of cases."""
    left, roots = {}, set()
    def up(x):
        for k in x[2]: up(k)
        if not x[2]: left[id(x)] = 1; return
        total = sum(left[id(k)] for k in x[2])
        for k in sorted(x[2],key=lambda k: -left[id(k)]):
            if total <= n: break
            roots.add(id(k)); total -= left[id(k)]
        left[id(x)] = total
    up(t); roots.add(id(t))
    out = []
    def down(x, path, prior, text):
        if id(x) in roots:
            if text is not None: text.append('H')
            text = [' '.join(map(str,[len(path)]+[y for (r,k) in path for y in r+(k,)]))+' P'+
                    ''.join(CH[y] for d,uv in prior for p in uv for y in back(p,len(path)-d))]
            out.append((text,left[id(x)]))
        text.append(line(x[0],x[1]))
        if x[0] == 'R':
            for i,k in enumerate(x[2]): down(k,[(x[1],i)]+path,prior,text)
        elif x[0] == 'C':
            u, v = x[1]
            down(x[2][0],path,[(len(path),(u,v))]+prior,text)
            down(x[2][1],path,[(len(path),(v,u))]+prior,text)
    down(t,[],[],None)
    return out

if __name__ == '__main__':
    proof = load(sys.argv[1])
    out = sys.argv[2]
    files = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 100
    K = Conv(proof)
    root = proof['root'] if 'root' in proof else nested(proof['tree'])(len(proof['branches']))
    t = K.walk(root,[],[])
    parts = cut(t,n)
    os.makedirs(out,exist_ok=True)
    head = ' '.join(map(str,[len(K.B)]+[x for _,vs in K.B for x in [len(vs)]+[y for v in vs for y in v]]))
    total, done, at = t[3], 0, 0
    for k in range(files):
        a = at; lines = []
        while at < len(parts) and (k == files-1 or done < total*(k+1)/files):
            lines += parts[at][0]; done += parts[at][1]; at += 1
        with open(out+'/%d.txt'%k,'w') as f:
            f.write('%d %d %s\n'%(a,at-a,head)+'\n'.join(lines))
    assert at == len(parts) and done == total
    print('rotations, comparisons, cases:',K.stat,'pieces:',len(parts),'largest:',max(p[1] for p in parts))
