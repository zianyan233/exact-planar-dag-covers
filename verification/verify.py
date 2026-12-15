"""Independent exact-integer finite audit of the inherited-port construction.

Python 3.10+, standard library. No file I/O. This is not a proof of a
separator theorem or of asymptotic bounds. Tiny branch tests deliberately
split below the asymptotic stopping threshold to stress repeated ports.
"""
from collections import deque, Counter
from itertools import product, combinations
from random import Random

INF = 10**9
stats = Counter()


def floyd(n, arcs):
    dist = [[INF]*n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
    for u, v, w in arcs:
        assert 0 < w < 10**5
        dist[u][v] = min(w, dist[u][v])
    for k, row in enumerate(dist):
        for a in dist:
            x = a[k]
            if x != INF:
                for j, y in enumerate(row):
                    if x+y < a[j]:
                        a[j] = x+y
    return dist


def make_regions(n, splitting, support, inherit=True, check_shrink=False):
    nodes = {}
    leaves = []
    def visit(path, vertices, boundary):
        assert boundary <= vertices
        if inherit:
            assert all(a not in vertices or b in vertices or a in boundary
                       for u,v in support for a,b in [(u,v),(v,u)])
        children = []
        nodes[path] = (vertices, boundary, children)
        if path not in splitting:
            leaves.append(path)
            return
        sep, cells = splitting[path]
        assert 2 <= len(cells) <= 4
        assert all(cells) and set.union(sep, *cells) == vertices
        assert len(sep)+sum(map(len,cells)) == len(vertices)
        assert all(not (a in x and b in y or a in y and b in x)
                   for x,y in combinations(cells,2) for a,b in support)
        s, r, b = len(sep), len(vertices), len(boundary)
        assert all(3*len(a) <= 2*r for a in cells)
        if inherit:
            assert all(3*len(a&boundary) <= 2*b for a in cells)
        if check_shrink:
            assert 6*s <= r
        for i,cell in enumerate(cells):
            sub = path+(i,)
            children.append(sub)
            visit(sub, cell|sep, sep|(cell&boundary) if inherit else sep)
        total_sq = sum(len(nodes[c][1])**2 for c in children)
        assert 6*total_sq <= 5*b*b+60*s*s
    visit((), set(range(n)), set())
    assert all(p in nodes for p in splitting)
    return nodes, leaves


def architecture(n, tree, owners, reverse):
    nodes, leaves = tree
    assert len(owners) == n
    assert all(L in leaves and u in nodes[L][0] for u,L in enumerate(owners))
    order = sorted(range(n), key=lambda u:(owners[u], u), reverse=reverse)
    place = {u:i for i,u in enumerate(order)}
    label = list(range(n))*2  # terminals, private leaf receivers
    up, down = {}, {}
    for p,(_,boundary,_) in nodes.items():
        for x in sorted(boundary):
            up[p,x] = len(label)
            down[p,x] = len(label)+1
            label.extend([x,x])
    pairs = []
    bags = {}
    for p,(_,boundary,children) in nodes.items():
        keys = [(q,x) for q in [p]+children for x in nodes[q][1]]
        bag = set(up[k] for k in keys) | set(down[k] for k in keys)
        bags[p] = bag
        if not children:
            owned = [u for u in order if owners[u] == p]
            bag.update(owned)
            bag.update(n+u for u in owned)
            for u in owned:
                pairs.append((n+u,u))
                for x in boundary:
                    pairs.extend([(u,up[p,x]),(down[p,x],u)])
            for u,v in combinations(owned,2):
                pairs.append((u,n+v))
        for q in children:
            for x in nodes[q][1]:
                for y in boundary:
                    pairs.extend([(up[q,x],up[p,y]),(down[p,y],down[q,x])])
        siblings = children[::-1] if reverse else children
        for q,r in combinations(siblings,2):
            for x in nodes[q][1]:
                for y in nodes[r][1]:
                    pairs.append((up[q,x],down[r,y]))
    # Independent bag coverage and running intersection.
    assert set.union(*bags.values()) == set(range(len(label)))
    assert all(any(a in bag and b in bag for bag in bags.values()) for a,b in pairs)
    for i in range(len(label)):
        occurrences = {p for p,b in bags.items() if i in b}
        assert sum(not p or p[:-1] not in occurrences for p in occurrences) == 1
    assert len(set(pairs)) == len(pairs)
    return place, label, pairs, up, down, owners


def topo(adj):
    indeg = [0]*len(adj)
    for row in adj:
        for y,_ in row:
            indeg[y] += 1
    q = deque(x for x,c in enumerate(indeg) if not c)
    order = []
    while q:
        x = q.popleft()
        order.append(x)
        for y,_ in adj[x]:
            indeg[y] -= 1
            if not indeg[y]:
                q.append(y)
    assert len(order) == len(adj)
    return order


def audit_one(d, data, positive, access, broken=False):
    pos,label,pairs,up,down,owners = data
    n, m = len(d), len(label)
    adj = [[] for _ in label]
    for i,j in pairs:
        w = d[label[i]][label[j]]
        if w != INF:
            adj[i].append((j,w))
    order = topo(adj)
    scale = 1
    if positive:
        # Use integer numerator m*w + pi(y)-pi(x); m exceeds quotient range.
        rep = [0 if i<n else i for i in range(m)]
        zero = [[] for _ in label]
        for i,row in enumerate(adj):
            for j,w in row:
                if w == 0:
                    zero[rep[i]].append((rep[j],0))
        pi = {x:i for i,x in enumerate(topo(zero))}
        scale = m
        adj = [[(j,m*w+pi[rep[j]]-pi[rep[i]]) for j,w in row]
               for i,row in enumerate(adj)]
        assert all(w>0 for row in adj for _,w in row)
        stats["positive_reweight"] += 1
    max_depth = max(map(len,owners))
    for u in range(n):
        a = [INF]*m
        a[u] = 0
        hops = [m]*m
        hops[u] = 0
        for x in order:
            if a[x] == INF:
                continue
            for y,w in adj[x]:
                t = a[x]+w
                if t < a[y] or (t == a[y] and hops[x]+1<hops[y]):
                    a[y],hops[y] = t,hops[x]+1
        if broken and u == 1 and pos[1]<pos[3]:
            return a[3]
        for v in range(n):
            ref = d[u][v] if pos[u] <= pos[v] else INF
            assert a[v] == (INF if ref == INF else scale*ref)
            if ref != INF:
                assert hops[v] <= max(2,2*max_depth+1)
        if access and not positive:
            # Check the up-only subnetwork, excluding terminal detours.
            only = [INF]*m
            only[u] = 0
            for i in order:
                if only[i] == INF:
                    continue
                for j,w in adj[i]:
                    if j in up.values() and only[i]+w < only[j]:
                        only[j] = only[i]+w
            for (p,x),i in up.items():
                if owners[u][:len(p)] == p:
                    assert only[i] == d[u][x]
        stats["ordered_terminal_pairs"] += n
    if access and not positive:
        # Test each down-only subnetwork in reverse topological order.
        for v in range(n):
            a = [INF]*m
            a[v] = 0
            for i in reversed(order):
                if i in down.values():
                    for j,w in adj[i]:
                        if a[j]+w<a[i]:
                            a[i] = a[j]+w
            for (p,x),i in down.items():
                if owners[v][:len(p)] == p:
                    assert a[i] == d[x][v]
    stats["dags"] += 1


def build_pair(n,tree,owners):
    return [architecture(n,tree,owners,r) for r in [False,True]]


def pitfall():
    arcs = [(1,0,1),(0,4,1),(4,2,1),(2,3,1),(1,5,10),(5,3,10)]
    support = [(u,v) for u,v,_ in arcs]
    cuts = {():({0,2},[{1,3,5},{4}]), (0,):({5},[{1,0},{3,2}])}
    tree = make_regions(6,cuts,support)
    family = list(product(*[[l for l in tree[1] if v in tree[0][l][0]]
                           for v in range(6)]))
    assert len(family)==8
    bad = make_regions(6,cuts,support,False)
    owners = [(1,),(0,0),(1,),(0,1),(1,),(0,0)]
    d = floyd(6,arcs)
    fail = audit_one(d,architecture(6,bad,owners,False),False,False,True)
    assert d[1][3] == 4 and fail == 20
    print("Inheritance negative control: true distance 4, immediate-only ports",fail)
    # All possible absent/forward/backward/both assignments to six edges;
    # every possible leaf ownership, checking both opposing orders.
    cases = [build_pair(6,tree,s) for s in family]
    darts = [(u,v) for a,b in support for u,v in [(a,b),(b,a)]]
    for mask in range(1<<len(darts)):
        active = [(u,v,1+(i*7+mask)%11) for i,(u,v) in enumerate(darts)
                  if mask>>i&1]
        d = floyd(6,active)
        for i,arch in enumerate(cases):
            for net in arch:
                audit_one(d,net,(mask+i)%2==0,True)
            stats["cycle_owner_cases"] += 1
        # Each edge mask also has an unperturbed tie-rich test.
        d = floyd(6,[(u,v,1) for u,v,_ in active])
        for net in cases[mask%len(cases)]:
            audit_one(d,net,False,True)
        stats["cycle_tie_cases"] += 1


def other_checks():
    rng = Random(20261215)
    for n in [1,2,3,7,13,20,48,81,123]:
        cuts={}
        def divide(p,A,B):
            if len(A)<=12:
                return
            x = sorted(A)[len(A)//2]
            y = sorted(B)[len(B)//2] if B else x
            Z = {x,y}
            cells = {}
            for a in A-Z:
                cells.setdefault((a>x,a>y),set()).add(a)
            children = list(cells.values())
            cuts[p] = (Z,children)
            for j,cell in enumerate(children):
                divide(p+(j,),cell|Z,(cell&B)|Z)
        divide((),set(range(n)),set())
        supp=[(i,i+1) for i in range(n-1)]
        tree=make_regions(n,cuts,supp,check_shrink=True)
        for _ in range(3):
            own=[rng.choice([p for p in tree[1] if x in tree[0][p][0]])
                 for x in range(n)]
            arcs=[(u,v,rng.randrange(1,40)) for x,y in supp
                  for u,v in [(x,y),(y,x)] if rng.randrange(6)]
            d=floyd(n,arcs)
            for net in build_pair(n,tree,own):
                audit_one(d,net,False,True)
                audit_one(d,net,True,False)
            stats["path_cases"]+=1
    # Four-way child, cells are unconnected except through the separator.
    cuts={():({0,1},[set(range(2,25)),set(range(25,48))]),
          (0,):({2,3},[{0,4,5,6,7,8},set(range(9,14)),set(range(14,20)),
                       {1,20,21,22,23,24}])}
    temp=make_regions(48,cuts,[],check_shrink=True)
    supp=sorted(set(e for l in temp[1] for e in combinations(sorted(temp[0][l][0]),2)))
    # In each real weighted cut the *other* separator point is assigned
    # to the first open side. Remove forbidden crossing edges, including
    # edge 0--1 which the right-hand leaf would otherwise introduce.
    A,B,C,D=cuts[(0,)][1]
    sides=[(A|B|{3}, C|D), (A|C|{2}, B|D)]
    supp=[(a,b) for a,b in supp
          if not any((a in x and b in y) or (a in y and b in x) for x,y in sides)]
    assert all(3*len(p)<=2*25 for p in sides[0])
    assert all(3*len(p&{0,1})<=2*2 for p in sides[1])
    tree=make_regions(48,cuts,supp,check_shrink=True)
    for _ in range(15):
        own=[rng.choice([p for p in tree[1] if x in tree[0][p][0]]) for x in range(48)]
        arcs=[(u,v,rng.randrange(1,9)) for a,b in supp for u,v in [(a,b),(b,a)]
              if rng.randrange(4)==0]
        d=floyd(48,arcs)
        for net in build_pair(48,tree,own):
            audit_one(d,net,False,True)
            audit_one(d,net,True,False)
        stats["four_way_cases"]+=1


if __name__=="__main__":
    pitfall()
    other_checks()
    print("PASS",dict(stats))
