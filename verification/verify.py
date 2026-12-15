#!/usr/bin/env python3
"""Deterministic exact checks on explicit rectangular separator hierarchies.

No external packages. The finite tests are not a test of KMS or an
asymptotic proof. They exercise the persistent representation, pruning,
composition, and terminal identification with independent Floyd checks.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush
from random import Random

ZERO = (0, Q(0), 0)
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))


@dataclass(eq=False, frozen=True)
class Node:
    token: object
    left: object
    right: object
    height: int
    size: int


def leaf(tok, value): return (value, Node(tok, None, None, 1, 1))
def ht(t): return t[1].height if t else 0
def sz(t): return t[1].size if t else 0


def fork(a, b):
    assert a and b
    m = min(a[0], b[0])
    return (m, Node(None, (sub(a[0], m), a[1]), (sub(b[0], m), b[1]),
                    1 + max(ht(a), ht(b)), sz(a) + sz(b)))


def children(t):
    m, n = t
    return (add(m, n.left[0]), n.left[1]), (add(m, n.right[0]), n.right[1])


def balance(a, b):
    if ht(a) > ht(b) + 1:
        ll, lr = children(a)
        if ht(ll) >= ht(lr):
            return fork(ll, fork(lr, b))
        lrl, lrr = children(lr)
        return fork(fork(ll, lrl), fork(lrr, b))
    if ht(b) > ht(a) + 1:
        rl, rr = children(b)
        if ht(rr) >= ht(rl):
            return fork(fork(a, rl), rr)
        rll, rlr = children(rl)
        return fork(fork(a, rll), fork(rlr, rr))
    return fork(a, b)


def join(a, b):
    if not a: return b
    if not b: return a
    if ht(a) > ht(b) + 1:
        l, r = children(a)
        return balance(l, join(r, b))
    if ht(b) > ht(a) + 1:
        l, r = children(b)
        return balance(join(a, l), r)
    return fork(a, b)


def split(t, k):
    assert 0 <= k <= sz(t)
    if not k: return None, t
    if k == sz(t): return t, None
    l, r = children(t)
    if k <= sz(l):
        a, b = split(l, k)
        return a, join(b, r)
    a, b = split(r, k - sz(l))
    return join(l, a), b


def flatten(t):
    if t is None: return []
    m, n = t
    if n.token is not None:
        assert n.height == n.size == 1
        return [(n.token, m)]
    l, r = children(t)
    assert abs(ht(l) - ht(r)) <= 1 and m == min(l[0], r[0])
    assert n.size == sz(l) + sz(r) and n.height == 1 + max(ht(l), ht(r))
    return flatten(l) + flatten(r)


def make(tokens):
    if len(tokens) == 1: return leaf(*tokens[0])
    k = len(tokens) // 2
    return fork(make(tokens[:k]), make(tokens[k:]))


def dijkstra(s, adj, zero):
    ds, parent = {s: zero}, {}
    pq = [(zero, s)]
    while pq:
        d, u = heappop(pq)
        if d != ds[u]: continue
        for v, a in adj[u]:
            val = add(d, a) if isinstance(zero, tuple) else d + a
            if v not in ds or val < ds[v]:
                ds[v], parent[v] = val, (u, a)
                heappush(pq, (val, v))
    return ds, parent


def euler(root, parent, d):
    c = defaultdict(list)
    for v, (p, _) in parent.items(): c[p].append(v)
    def rec(v):
        yield ((v, 0), d[v])
        for u in sorted(c[v]): yield from rec(u)
        yield ((v, 1), d[v])
    return list(rec(root))


class Net:
    def __init__(self, n):
        self.n = n
        self.edges = []

    def new(self):
        self.n += 1
        return self.n - 1

    def emit(self, u, v, w):
        assert u != v and w >= 0
        self.edges.append((u, v, w))

    def distances(self, sources):
        indeg = [0]*self.n
        adj = defaultdict(list)
        for u, v, w in self.edges:
            adj[u].append((v,w))
            indeg[v] += 1
        order = [v for v in range(self.n) if indeg[v] == 0]
        for u in order:
            for v, _ in adj[u]:
                indeg[v] -= 1
                if not indeg[v]: order.append(v)
        assert len(order) == self.n, "constructed cycle"
        out = {}
        for s in sources:
            d = {s: Q(0)}
            for u in order:
                if u not in d: continue
                for v, w in adj[u]:
                    x = d[u] + w
                    if v not in d or x < d[v]: d[v] = x
            out[s] = d
        return out


def face_access(net, verts, support, original, start, end, reverse=False):
    """Maps start[v] -> end[w], or reverses the whole weighted network."""
    stats = defaultdict(int)
    face = tuple(start)
    if not face or not end: return stats
    root = -1
    adj = defaultdict(list)
    if reverse:
        original = {(v,u): w for (u,v),w in original.items()}
    for i, (u,v) in enumerate(sorted(support)):
        real = (u,v) in original
        adj[u].append((v,(int(not real), original.get((u,v), Q(0)), 1 << i)))
    versions = {}
    snapshots = []
    old = None
    for s in face:
        ds, par = dijkstra(s, adj, ZERO)
        assert len(ds) == len(verts)
        ds[root], par[s] = ZERO, (root, ZERO)
        snapshots.append(par)
        if old is None:
            rope = make(euler(root, par, ds))
        else:
            current = old.copy()
            for (v, mode), _ in euler(root, par, ds):
                if mode or v == root or current[v] == par[v]: continue
                a = flatten(rope)
                indices = {t: i for i,(t,_) in enumerate(a)}
                values = dict(a)
                i, j = indices[v,0], indices[v,1]
                p, w = par[v]
                assert not i <= indices[p,1] <= j
                delta = sub(add(values[p,0], w), values[v,0])
                l, rr = split(rope, i)
                moved, r = split(rr, j-i+1)
                remainder = join(l, r)
                idx = [t for t,_ in flatten(remainder)].index((p,1))
                left,right = split(remainder, idx)
                rope = join(join(left, (add(moved[0],delta), moved[1])), right)
                current[v] = par[v]
                stats['edits'] += 1
            assert current == par
        old = par
        assert all(d == ds[v] for (v,_),d in flatten(rope))
        versions[s] = rope
    for u,v in support:
        bits = [p[v][0] == u for p in snapshots]
        assert sum(a != b for a,b in zip(bits, bits[1:]+bits[:1])) <= 2
    assert stats['edits'] <= 2 * len(support) + len(face)

    def emit(u,v,c):
        assert c >= ZERO
        if c[0] == 0:
            net.emit(v if reverse else u, u if reverse else v, c[1])
        else:
            assert c[0] > 0
            stats['pruned'] += 1
    ids = {}
    def materialize(node):
        if node not in ids:
            here = ids[node] = net.new()
            if node.token is None:
                for w, child in (node.left,node.right):
                    emit(here,materialize(child),w)
            else:
                v, mode = node.token
                if mode == 0 and v in end: emit(here,end[v],ZERO)
        return ids[node]
    for s,(w,node) in versions.items():
        emit(start[s],materialize(node),w)
    stats['immutable_nodes'] = len(ids)
    return stats


def floyd(n, arcs):
    d = [dict() for _ in range(n)]
    for u in range(n): d[u][u] = Q(0)
    for (u,v),w in arcs.items(): d[u][v] = w
    for k in range(n):
        for u in range(n):
            if k in d[u]:
                for v,w in tuple(d[k].items()):
                    x = d[u][k] + w
                    if v not in d[u] or x < d[u][v]: d[u][v] = x
    return d


@dataclass
class Rect:
    x: int
    y: int
    a: int
    b: int
    verts: set
    boundary: tuple
    support: set
    children: tuple
    owners: tuple = ()

def hierarchy(a,b,W,H,support):
    def rec(x,y,a,b):
        ident = lambda i,j: j*W+i
        verts = {ident(i,j) for i in range(x,a+1) for j in range(y,b+1)}
        outer = [(i,y) for i in range(x,a+1)] + [(a,j) for j in range(y+1,b+1)]
        outer += [(i,b) for i in range(a-1,x-1,-1)] + [(x,j) for j in range(b-1,y,-1)]
        boundary = tuple(dict.fromkeys(ident(i,j) for i,j in outer))
        edges = {(u,v) for u,v in support if u in verts and v in verts}
        if a-x >= max(2,b-y):
            j = (x+a)//2
            children = (rec(x,y,j,b),rec(j,y,a,b))
        elif b-y >= 2:
            j = (y+b)//2
            children = (rec(x,y,a,j),rec(x,j,a,b))
        else:
            children = ()
        return Rect(x,y,a,b,verts,boundary,edges,children)
    r = rec(a,b,W-1,H-1)
    unseen = r.verts.copy()
    def own(x):
        x.owners = tuple(v for y in x.children for v in own(y)) if x.children else tuple(sorted(x.verts & unseen))
        if not x.children: unseen.difference_update(x.owners)
        return x.owners
    own(r)
    assert not unseen
    return r


def run(W,H,mode):
    n = W*H
    support = set()
    for v in range(n):
        for u in ((v+1,) if v%W+1 < W else ()) + ((v+W,) if v+W<n else ()):
            support.update(((v,u),(u,v)))
    rng = Random(20261215 + 100*W+H)
    if mode == 'uniform':
        arcs = {e: Q(1) for e in support}
    elif mode == 'missing':
        arcs = {e: Q(rng.randrange(1,40), rng.randrange(1,12))
                for e in sorted(support) if rng.randrange(4) == 0}
    elif mode == 'external':
        # Vertical edges outside the rightmost column are expensive;
        # a pair whose owner LCA is
        # entirely on the left can profit from an excursion to the right.
        arcs = {}
        for u,v in support:
            if abs(u-v)==1:
                w = 1
            else:
                w = 1 if u%W == W-1 else W*H
            arcs[u,v] = Q(w)
    elif mode == 'empty':
        arcs = {}
    else:
        arcs = {e: Q(rng.randrange(1,40),rng.randrange(1,12)) for e in sorted(support)}

    goal = floyd(n, arcs)
    root = hierarchy(0,0,W,H,support)
    local = floyd(n, {e:w for e,w in arcs.items() if e in root.support})
    assert goal == local
    rank = {v:i for i,v in enumerate(root.owners)}
    stats = defaultdict(int)
    nets = [Net(n), Net(n)]

    def check_face(region, reverse=False):
        d = {e:w for e,w in arcs.items() if e in region.support}
        goalr = floyd(n, d)
        vs = sorted(region.verts)
        m = Net(n)
        ports = {u:m.new() for u in region.boundary}
        sinks = dict(zip(vs,vs))
        s = face_access(m,vs,region.support,d,ports,sinks,reverse)
        for k,v in s.items(): stats[k] += v
        if reverse:
            for u,row in m.distances(vs).items():
                for v,p in ports.items(): assert row.get(p) == goalr[u].get(v)
        else:
            for v,row in m.distances(ports.values()).items():
                original = next(x for x,p in ports.items() if v==p)
                for u in vs: assert row.get(u) == goalr[original].get(u)

    def verify_port_formula(r,s,ra,sa):
        dr, ds = floyd(n,ra), floyd(n,sa)
        own_adj = defaultdict(list)
        for (u,v),w in sorted(arcs.items()):
            own_adj[u].append((v,w))
        for u in r.owners:
            for v in s.owners:
                if v not in goal[u]: continue
                path = [u]
                while path[-1] != v:
                    x = path[-1]
                    path.append(next(y for y,w in own_adj[x] if v in goal[y]
                                     and w + goal[y][v] == goal[x][v]))
                    assert len(path) <= n
                i,j = 0,len(path)-1
                while i+1 < len(path) and (path[i],path[i+1]) in r.support: i += 1
                while j>0 and (path[j-1],path[j]) in s.support: j -= 1
                p,q = path[min(i,j)], path[j]
                assert p in r.boundary and q in s.boundary
                assert dr[u][p]+goal[p][q]+ds[q][v] == goal[u][v]
                stats['overlapping'] += int(i>j)
                stats['outside_parent'] += int(any(x not in (r.verts | s.verts) for x in path))

    def cross(net,r,s):
        ra, sa = ({e:w for e,w in arcs.items() if e in t.support} for t in (r,s))
        verify_port_formula(r,s,ra,sa)
        bx = {p:net.new() for p in r.boundary}
        by = {q:net.new() for q in s.boundary}
        for p,u in bx.items():
            for q,v in by.items():
                if q in goal[p]: net.emit(u,v,goal[p][q])
        for d in (face_access(net,r.verts,r.support,ra,bx,{u:u for u in r.owners},True),
                  face_access(net,s.verts,s.support,sa,by,{v:v for v in s.owners})):
            for k,v in d.items(): stats[k] += v

    def recurse(r):
        if r.children:
            a,b = r.children
            assert a.verts & b.verts <= set(a.boundary) & set(b.boundary)
            for j,(x,y) in enumerate(((a,b),(b,a))): cross(nets[j],x,y)
            recurse(a); recurse(b)
        else:
            for j in range(2):
                for u in r.owners:
                    for v in r.owners:
                        if ((rank[u]<rank[v]) if j==0 else (rank[v]<rank[u])) and v in goal[u]:
                            nets[j].emit(u,v,goal[u][v])
    if mode == 'external':
        left, right = root.children
        assert min(right.verts) != 0
        a, b = 0, (H-1)*W
        assert a in left.owners and b in left.owners
        restricted = floyd(n, {e:w for e,w in arcs.items() if e in left.support})
        assert goal[a][b] < restricted[a][b]
    check_face(root); check_face(root, True)
    recurse(root)
    if mode == 'external': assert stats['outside_parent'] > 0
    dd = [net.distances(range(n)) for net in nets]
    for u in range(n):
        for v in range(n):
            a = [d[u][v] for d in dd if v in d[u]]
            assert (min(a) if a else None) == goal[u].get(v)
            for j,d in enumerate(dd):
                if u != v and v in d[u]:
                    assert (rank[u]<rank[v]) == (j==0)
                    assert v in goal[u] and d[u][v] >= goal[u][v]
    print(f'{W}x{H} {mode:8} pairs={n*n:4} arcs={sum(len(g.edges) for g in nets):5} '
          f'edits={stats["edits"]:4} pruned={stats["pruned"]:4} overlap={stats["overlapping"]:4} outside={stats["outside_parent"]:4} DAGs=2 exact=PASS')


def special_faces():
    star = {(0,i) for i in range(1,9)} | {(i,0) for i in range(1,9)}
    # Ring around a single deleted central vertex in a 5 by 5 grid.
    grid = {(u,v) for u in range(25) for v in range(25)
            if u != 12 and v != 12 and abs(u//5-v//5)+abs(u%5-v%5)==1}
    cases = [('tree repeated-face-walk',9,star,(0,1,2,3,4,5,6,7,8)),
             ('annular grid inner-face',25,grid,(6,7,8,13,18,17,16,11))]
    for name,n,edges,face in cases:
        verts = sorted({a for e in edges for a in e})
        arcs = {e: Q(1+(3*i)%19,1+i%7) for i,e in enumerate(sorted(edges))
                if i%4 != 0}
        goal = floyd(n,arcs)
        for reverse in (False,True):
            net = Net(n)
            sources = {u:net.new() for u in face}
            out = {u:u for u in verts}
            face_access(net,verts,edges,arcs,sources,out,reverse)
            d = net.distances(verts if reverse else sources.values())
            for u,p in sources.items():
                for v in verts:
                    if reverse: assert d[v].get(p) == goal[v].get(u)
                    else: assert d[p].get(v) == goal[u].get(v)
        print(f'{name}: both directions PASS')


if __name__ == '__main__':
    cases = [(1,1,'empty'), (1,9,'missing'), (8,1,'uniform'), (3,4,'empty'),
             (3,5,'missing'), (5,7,'rational'), (9,5,'external'), (8,8,'uniform'),
             (9,7,'missing')]
    for args in cases: run(*args)
    special_faces()
    print(f'PASS: {len(cases)} deterministic exact cover checks and 2 additional facial cases (both orientations).')
