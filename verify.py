"""Exact identities for The Third Intersection."""
import re
from ast import literal_eval
from collections import Counter
from csv import DictReader
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Unset PYTHONOPTIMIZE and run python3 verify.py without -O or -OO.")

from sympy import Matrix, Rational, ZZ, diag, discriminant, expand, lambdify, ring, symbols

R, *variables = ring("c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 "
                     "x y z u v w p q r", ZZ)
a,b,d,e,m,g,h,i,j,k,x,y,z,u,v,w,p,q,r = variables
P, Q = (x,y,z), (p,q,r)
F = a*x**3 + b*x*x*y + d*x*x*z + e*x*y*y + m*x*y*z + g*x*z*z + h*y**3 + i*y*y*z + j*y*z*z + k*z**3


def det(rows):
    (a,b,c),(d,e,f),(g,h,i) = rows
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


def grad(f):
    return [f.diff(t) for t in P]


def coeff(f, monomial, group=P):
    for t in group:
        f = f.coeff_wrt(t, monomial.degree(t))
    return f


def dot(A, B):
    return sum(a*b for a,b in zip(A,B))


def at_Q(f):
    return f.compose(dict(zip(P,Q)))


def pencil(G, mixed):
    return [[(G[l].diff(t) + mixed*L[l][n]).exquo(R(2))
             for n,t in enumerate(P)] for l in range(3)]


H = (det([grad(f) for f in grad(F)]) + 6*m*m*F).exquo(R(8))
s = b*j + d*i + e*g
B = m*m - s
U = grad(F)
V = [(t-B*f).exquo(R(3)) for t,f in zip(grad(H),U)]
kap = coeff(V[0], y*z)
L = [[0,-z,y],[z,0,-x],[-y,x,0]]
S, W = pencil(U,m), pencil(V,kap)
M = [[dot(row,Q) for row in T] for T in (L,S,W)]
assert det(M) == F*at_Q(H) - H*at_Q(F)

N = [[dot((u,v,w), entries) for entries in zip(*rows)] for rows in zip(L,S,W)]
at_flex = {a:-1, b:0, e:0, h:0, i:1, x:0, y:1, z:0}
assert [[t.compose(at_flex) for t in row] for row in N] == [
    [m*w, w, u+m*v+j*w], [w, 0, v], [-u, v, j*v]]
D = det(N)
fx, fy = coeff(D,x**3), coeff(D,y**3)
hx, hy = coeff(H,x**3), coeff(H,y**3)
J = (a*fy-h*fx).exquo(a*hy-h*hx)
A = (fx-hx*J).exquo(a)
assert D == H*J + F*A

a4 = coeff(J,v*w*w,(u,v,w)) - m*kap
a6 = -coeff(J,w**3,(u,v,w))
X,Y,Z = -v,u+m*v,w
assert J == Y**2*Z + m*X*Y*Z + kap*Y*Z**2 - X**3 + s*X**2*Z - a4*X*Z**2 - a6*Z**3
b2, b4, b6 = m*m-4*s, m*kap+2*a4, kap**2+4*a6
b8 = (b2*b6-b4**2).exquo(R(4))
c4, c6 = b2**2-24*b4, -b2**3+36*b2*b4-216*b6
delta = -b2*b2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
assert c4**3-c6**2 == 1728*delta

basis = (x*x,y*y,z*z,y*z,z*x,x*y)
six = [[coeff(f,t) for t in basis] for f in U+V]
total = R.zero
for perm in permutations(range(6)):
    inversions = sum(l>n for t,l in enumerate(perm) for n in perm[t+1:])
    total += (-1)**inversions * prod(row[n] for row,n in zip(six,perm))
assert total == -delta
assert len(delta) == 2040

def check_normalizations():
    # A cyclic sum of the terms in Artin, Rodriguez-Villegas and Tate, (1.6).
    def orbit(A,B,C,P,Q,R,T,U,V):
        a4 = A*R*Q**2 + A*T*U**2 + P*Q*U*V - 3*A*B*R*U
        a6 = (9*A**2*B*C*Q*U - A*B*Q*R*U*V - A**2*C*Q**3 - A**2*B*U**3
              + 2*A*C*(Q**2*T*V + Q*R*T**2) - A*Q*T*V*U**2 - A*P*Q**2*R*U
              - A*Q**2*R**2*T - A*R*T**2*U**2 + m*(A*B*U**2*V + A*B*R**2*Q
              + A*Q*R*T*U - 3*A*B*C*Q*V) - m**2*A*B*R*U)
        return a4, a6

    shift = b*g*i + d*e*j
    art3 = 9*a*h*k - a*i*j - h*g*d - k*b*e - shift
    parts = [orbit(a,h,k,b,i,g,e,j,d), orbit(h,k,a,i,g,b,j,d,e), orbit(k,a,h,g,b,i,d,e,j)]
    art4,art6 = map(sum,zip(*parts))
    art6 += -27*(a*h*k)**2 + 3*a*h*k*shift - b*i*g*e*j*d + m**3*a*h*k
    assert (kap,a4,a6) == (art3+2*shift,art4-m*shift,art6-art3*shift-shift**2)
    artY = Y + shift*Z
    assert J == artY**2*Z + m*X*artY*Z + art3*artY*Z**2 - X**3 + s*X**2*Z - art4*X*Z**2 - art6*Z**3

    artW = pencil(V,art3)
    assert artW == [[t-shift*l for t,l in zip(row,linear)] for row,linear in zip(W,L)]
    artN = [[dot((u,v,w),entries) for entries in zip(*rows)] for rows in zip(L,S,artW)]
    artD = det(artN)
    artJ = (a*coeff(artD,y**3)-h*coeff(artD,x**3)).exquo(a*hy-h*hx)
    assert artJ == J.compose({u:u-shift*w})

    example = Matrix([[1,1,-3],[6,-3,0],[0,-81,162]])
    assert example.adjugate() == -9*Matrix([1,2,1])*Matrix([[54,-9,1]])

    hesse = {a:1, h:1, k:1, b:0, d:0, e:0, g:0, i:0, j:0}
    columns = [(p*x,q*y,r*z), (q*z,r*x,p*y), (r*y,p*z,q*x)]
    change = [(0,-1,1),(3,0,m),(-m**2,0,9)]
    assert det(change) == 27 + m**3
    assert [[t.compose(hesse) for t in row] for row in M] == [
        [dot(row,col) for col in zip(*columns)] for row in change]
    entries = [coeff(f,n) for f,n in zip(V,(x*x,y*y,z*z))]
    entries += [coeff(f,n) for f,n in zip(V,(x*y,y*z,z*x))]
    entries += [coeff(f,n) for f,n in zip(V,(x*z,y*x,z*y))] + [kap]
    entries[3:9] = [f.exquo(R(2)) for f in entries[3:9]]
    assert list(map(len,entries)) == [7]*3 + [5]*6 + [6]
    assert sum(abs(t)>1 for f in entries for t in f.values()) == 10
    assert max(sum(map(abs,f.values())) for f in entries) == 14


def check_moving_point():
    s,t,u0,u1,u2,prime,scale = symbols("s t u0 u1 u2 prime scale")
    net = Matrix([[1,0,0,s],[0,1,0,t],[0,0,1,0],[s,t,0,prime*scale]])
    assert expand(net.det()) == prime*scale-s**2-t**2
    line = Matrix([u0,u1,u2,1])
    value = line.dot(net*line)
    assert value.subs({u0:0,u1:0,u2:0}) == prime*scale
    z = Matrix([s,t,u0,u1,u2])
    assert Matrix([value]).jacobian(z).jacobian(z).det() == 32


check_moving_point()
check_normalizations()
print("Moore and Weierstrass changes, adjugate, coefficient counts and critical Hessian verified.")

# Lexicographic order makes the two long Weierstrass equations monic in y and q.
affine, *_ = ring("y q x p c111 c012 c201 c102 c003", ZZ)
model = {a:-1,b:0,e:0,h:0,i:1,z:1,r:1}
equations = [t.compose(model).set_ring(affine) for t in (F,at_Q(F))]
dx, t = p-x, -q-m*p-j-y
num = t**2 + m*t*dx + (d-x-p)*dx**2
difference = (t*(x*dx**2-num)-(y+j)*dx**3, -num*dx, dx**3)
for column in zip(*M):
    residual = dot(difference,column).compose(model).set_ring(affine)
    assert not residual.rem(equations)
print("Affine subtraction on the long Weierstrass chart with distinct abscissas verified.")


cover = {a:-1,b:0,d:0,e:0,m:0,g:2,h:0,i:1,j:0,k:-4,x:-u,y:2,z:1,p:0,q:2,r:1}
matrix = [[f.compose(cover) for f in row] for row in M]
right, left = (u,2,1), (6+16*u,-8-u,1)
assert matrix == [[0,u,-2*u],[2,4,-2*u-8],[2*u+16,-2*u,-12*u-4]]
assert all(not dot(row,right).rem([u**2-2]) for row in matrix)
assert all(not dot(left,col).rem([u**2-2]) for col in zip(*matrix))
assert not J.compose(cover).compose(dict(zip((u,v,w),left))).rem([u**2-2])
print("Both kernels on the cover verified over ZZ[sqrt(2)].")


lines = [(31,13,-57),(1,1,-3),(289,400,-441),(-1,-4,9),(709,43,-1461),(-7,-7,3)]
l1,l2,l3,m1,m2,m3 = (dot(row,P) for row in lines)
assert l1*l2*l3 - m1*m2*m3 == 3996*(x**3+y**3-9*z**3)
print("Both determinants, Weierstrass equation, discriminant (2040 terms), and six-line identity verified over ZZ.")

def check_guide():
    root = Path(__file__).parent
    guide = (root / "verification/README.md").read_text()
    with (root / "verification/declarations.tsv").open() as entries:
        index = {}
        for row in DictReader(entries, delimiter="\t"):
            name = row["declaration"].split(".")[-1]
            assert name not in index, name
            index[name] = list(map(int, row["sections"].split("–")))
    tex = (root / "third_intersection.tex").read_text()
    for table in tex.split(r"Module & Result used\\")[1:]:
        for row in table.partition(r"\bottomrule")[0].splitlines():
            if " & " in row:
                module = row.partition(" & ")[0].replace(r"\newline ", "")
                assert (root / "lean/ThirdIntersection" / f"{module}.lean").is_file(), module
    starts = [tex.count("\n", 0, m.start())+1 for m in re.finditer(r"\\begin\{thm\}", tex)]
    anchors = re.findall(r"^\| \[\*\*\d+\.\d+\*\*\]\(\.\./third_intersection.tex#L(\d+)\)", guide, re.M)
    assert list(map(int, anchors)) == starts
    for row in guide.splitlines():
        for name,path,n in re.findall(r"\[(\w+)\]\(\.\./(lean/[^)]+\.lean)#L(\d+)\)", row):
            section = int(re.search(r"(\d+)\.\d+\*\*", row)[1])
            bounds = index[name]
            assert bounds[0] <= section <= bounds[-1], (section,name)
            line = (root / path).read_text().splitlines()[int(n)-1]
            assert re.match(r"theorem " + re.escape(name) + r"\b", line), (path,n,name)


check_guide()


def check_lean_invariants():
    source = (Path(__file__).parent / "lean/ThirdIntersection/TateAronhold10SpecZ.lean").read_text()
    names = {f"F.{v}": v for v in variables[:10]}
    for key, expected in zip(("b2","b4","b6","b8","c4","c6"), (b2,b4,b6,b8,c4,c6)):
        formula, = re.findall(rf"^def {key}Univ [^\n]* :=\n  (.+?)(?=\n\n)", source, re.M | re.S)
        total = R.zero
        for term in formula.replace(" - ", " + -").split(" + "):
            sign = -1 if term.startswith("-") else 1
            body = term.removeprefix("-")
            if body.startswith("(F.") and body.endswith(")"):
                body = body[1:-1]
            factors = re.sub(r"^\((\d+) : R\) \* ", r"\1 * ", body).split(" * ")
            coefficient = int(factors.pop(0)) if factors[0].isdigit() else 1
            total += sign * coefficient * prod(names[t] for t in factors)
        assert total == expected, key

check_lean_invariants()
print("All six integral invariants agree coefficientwise with the Lean definitions.")


def evaluate(inputs, outputs):
    return lambdify([t.as_expr() for t in inputs], [t.as_expr() for t in outputs], "math")


def projective(n, elements):
    for i in range(n):
        for tail in product(elements, repeat=n-i-1):
            yield (elements[0],)*i + (elements[1],) + tail


def check_plane_cubics(prime):
    field = range(prime)
    plane = list(projective(3, field))

    def normalize(vector):
        scale = pow(next(t for t in vector if t % prime), -1, prime)
        return tuple(t*scale % prime for t in vector)

    def kernel(rows, pairs):
        for i,j in pairs:
            a,b = rows[i],rows[j]
            cross = tuple(a[j]*b[k]-a[k]*b[j] for j,k in ((1,2),(2,0),(0,1)))
            if any(t % prime for t in cross):
                assert all(dot(row,cross) % prime == 0 for row in rows)
                return normalize(cross)
        raise AssertionError("rank below two")

    # A reducible cubic has a rational line factor or three conjugate lines.
    monomials = [prod(row) for row in combinations_with_replacement(P,3)]

    def form(f):
        return normalize([f.get(t.LM,0) for t in monomials])

    reducible = {form(dot(line,P)*dot(conic,basis))
                 for line in plane for conic in projective(6,field)}
    # The norm of a + b*T + c*T² for T³ = T+1. The polynomial has no root in F2 or F3.
    extension = [t[::-1] for t in product(field, repeat=3)]
    for line in projective(3,extension):
        a,b,c = (dot(t,P) for t in zip(*line))
        reducible.add(form(det(((a,c,b),(b,a+c,b+c),(c,b,a+c)))))

    def curve(co):
        points = {}
        for pt in plane:
            value, *gradient = value_grad(*co, *pt)
            if value % prime == 0:
                points[pt] = gradient
        return points

    def third(co, points, A, B):
        if A == B:
            B = next(T for T in plane if T != A and dot(points[A],T) % prime == 0)
            f, *gradient = value_grad(*co, *B)
            b = dot(gradient,A)
            return normalize([f*x-b*y for x,y in zip(A,B)])
        r,s = dot(points[A],B), dot(points[B],A)
        return normalize([s*x-r*y for x,y in zip(A,B)])

    models = pairs = triples = no_flex = oriented = 0
    origin = (0,1,0)
    for co in projective(10,field):
        irreducible = co not in reducible
        # Projective enumeration sets the x³ coefficient to 1. The Weierstrass frame uses −1.
        weierstrass = co[0] == 1 and co[1] == co[3] == co[6] == 0 and co[7] == prime-1
        if weierstrass:
            co = tuple(-t % prime for t in co)
        pts = curve(co)
        # A unique geometric singularity is rational over a finite field.
        smooth = irreducible and all(any(x % prime for x in g) for g in pts.values())
        B2,B4,B6,B8 = invariants(*co)
        disc = -B2**2*B8 - 8*B4**3 - 27*B6**2 + 9*B2*B4*B6
        assert smooth == (disc % prime != 0)
        if not smooth:
            continue
        models += 1
        jac = jacobian(*co)
        jac_pts = curve(jac)
        assert len(pts) == len(jac_pts)
        differences = {}
        flex = False
        for A,B in product(pts,repeat=2):
            entries = matrix_entries(*co,*A,*B)
            rows = [entries[i:i+3] for i in (0,3,6)]
            C = kernel(rows, [(1,2) if A == B else (0,1)])
            assert C in pts and C == third(co,pts,A,B)
            if A == B:
                assert (C == A) == (hessian(*co,*A)[0] % prime == 0)
                flex |= C == A
            differences[A,B] = kernel(list(zip(*rows)), combinations(range(3),2))
            if weierstrass:
                u,v,w = differences[A,B]
                minus_B = third(co,pts,origin,B)
                expected = third(co,pts,origin,third(co,pts,A,minus_B))
                assert normalize((-v,u+co[4]*v,w)) == expected
                oriented += 1
        no_flex += not flex
        for B in pts:
            assert differences[B,B] == (1,0,0)
            assert {differences[A,B] for A in pts} == jac_pts.keys()
        for A,B,C in product(pts,repeat=3):
            assert third(jac,jac_pts,differences[A,B],differences[B,C]) == differences[C,A]
        pairs += len(pts)**2
        triples += len(pts)**3
    assert oriented > 0
    print(f"F{prime}: {models} smooth cubics, {no_flex} without a rational flex, "
          f"{pairs} ordered pairs, {triples} ordered triples, {oriented} signed Weierstrass comparisons.")


hessian = evaluate(variables[:10]+list(P), (H,))
value_grad = evaluate(variables[:10]+list(P), (F,*U))
invariants = evaluate(variables[:10], (b2,b4,b6,b8))
matrix_entries = evaluate(variables[:10]+list(P)+list(Q), [t for row in M for t in row])
jacobian = evaluate(variables[:10], [coeff(J,prod(row),(u,v,w))
                                     for row in combinations_with_replacement((u,v,w),3)])
for prime in (2,3):
    check_plane_cubics(prime)


# The leading monomials Z_i^2 and X_i Y_i are pairwise coprime in this order.
K,alpha,delta = ring("alpha delta", ZZ)
S,Z,W,X,U,Y,V,T,H = ring("Z W X U Y V T H", K, order="grevlex")
a, d = alpha**2, delta**2
A, B, C, D = X*V + Y*U, Y*V-a*X*U, Z*W-d*T*H, Z*W+d*T*H
addition = (A*C, B*D, C*D, A*B)


def edwards(P):
    x,y,z,t = P
    return [z*z-a*x*x-y*y+d*t*t, x*y-z*t]


def weights(P):
    x,y,z,t = P
    return y,alpha*x,z,delta*t


def vertex(P, i, j):
    y,x,z,t = weights(P)
    M = [[S.zero]*8 for _ in range(8)]
    for row in range(8):
        odd = ((row >> i) ^ (row >> j)) & 1
        M[row][row] = x if odd else y
        M[row][row ^ (1 << i) ^ (1 << j)] = z if odd else t
    return M


def mul(M,N):
    return [[dot(row,col) for col in zip(*N)] for row in M]


P,Q = (X,Y,Z,T), (U,V,W,H)
basis = edwards(P) + edwards(Q)
assert [f.LM for f in basis] == [m.LM for m in (Z**2,X*Y,W**2,U*V)]
assert all(not f.rem(basis) for f in edwards(addition))
base_point = dict(zip([v.as_expr() for v in (alpha,delta,*P,*Q)], (1,2,0,2,0,1,0,1,1,0)))
assert all(not f.as_expr().subs(base_point) for f in (*basis,*addition))
L = mul(mul(vertex(P,2,1),vertex(addition,2,0)),vertex(Q,1,0))
assert all(not (L[i][j]-L[j][i]).rem(basis) for i in range(8) for j in range(i))
print("Edwards closure and all entries of the Yang-Baxter equation verified over ZZ[alpha,delta].")

# Each extremal pattern gives nonnegative forms in five successive gaps.
def check_elliptic_quotients():
    X, Y, u = symbols("X Y u")
    f = 37-11*u-9*u**2-u**3
    g = 37*u**3-11*u**2-9*u-1
    assert discriminant(f,u) == discriminant(g,u) == 2**8*37
    assert expand(X**6*g.subs(u,X**-2) - f.subs(u,X**2)) == 0
    assert f.subs(u,1) == 4**2
    w,z = X**-2,Y/X**3
    assert Y*(X**2).diff(X) == 2*Y*X and Y*w.diff(X) == -2*z
    maps = Matrix([[(-X**2-3)/4,(Y-4)/8], [(37*w-5)/4,(37*z-4)/8]])
    assert maps.subs({X:1,Y:4}) == Matrix([[-1,0],[8,18]])
    assert maps.subs({X:-1,Y:4}) == Matrix([[-1,0],[8,-19]])
    assert maps.subs({X:-1,Y:-4}) == Matrix([[-1,-1],[8,18]])


check_elliptic_quotients()
print("Both charts of the even sextic and the two pulled-back differentials verified.")


def check_patterns():
    positions = list(combinations_with_replacement(range(4), 2))
    lowers = [m for m in range(1024) if all(
        m >> r & 1 for i, (j, k) in enumerate(positions) if m >> i & 1
        for r, (v, w) in enumerate(positions) if v <= j and w <= k)]
    nested = {(a, b, c) for a, b, c in product(lowers, repeat=3) if a & b == b and b & c == c}

    def contains(x, y):
        return all(i & j == j for i, j in zip(x, y))

    def exclude(patterns, forbidden):
        return {x for x in patterns if not any(contains(x, y) for y in forbidden)}

    def maximal(patterns):
        return {x for x in patterns if not any(contains(y, x) for y in patterns - {x})}

    possible = exclude(nested, [(3,3,3), (7,7,1), (15,1,1), (15,15,0), (55,55,0), (127,0,0), (183,0,0)])
    unmarked = exclude(possible, [(1,1,1), (19,19,0), (63,7,0), (63,23,0)])
    assert list(map(len, (lowers, nested, possible, unmarked))) == [16, 672, 56, 32]
    base = Path(__file__).parent
    source = (base / "lean/ThirdIntersection/Genus3SL3SL4CuspCuttingSpecZ.lean").read_text()
    weight_rows = literal_eval(re.search(r"def weight30_12 .*?:= #(\[.*?\n\])", source, re.S)[1])

    def gap_coefficients(n, i):
        return [12*(i > j) - 12*(n-j-1)//n for j in range(n-1)]

    a = [gap_coefficients(3, i) + [0]*3 for i in range(3)]
    b = [[0]*2 + gap_coefficients(4, j) for j in range(4)]
    assert weight_rows == [tuple(map(sum, zip(ai, b[j], b[k]))) for ai in a for j,k in positions]
    text = (base / "third_intersection.tex").read_text()
    tables = [line for line in text.splitlines() if re.match(r"^\\\([UVPQR]\\\)&", line)]
    assert [line[2] for line in tables] == list("UVPQR") * 2
    triples = [tuple(map(int, re.findall(r"\d+", line.split("&")[1]))) for line in tables[:5]]
    assert maximal(possible) == set(triples[:2]) and maximal(unmarked) == set(triples[2:])
    for index, (diagram, row) in enumerate(zip(triples, tables[5:])):
        forms = [tuple(map(int, v)) for v in re.findall(r"\d{3}", tables[index].split("&")[2])]
        assert all(not diagram[i] >> positions.index((j,k)) & 1 for i,j,k in forms)
        bounds = (10,14,9,10) if index < 2 else (8,8,6,6)
        for h, entry in enumerate(row.split("&")[1:]):
            numbers = re.findall(r"\d+", entry)
            multipliers = [int(x) for x in numbers[0]]
            denom = int(numbers[1]) if len(numbers) == 2 else 1
            assert len(multipliers) == len(forms) and 4*sum(multipliers) <= bounds[h]*denom
            for gap in range(5):
                heading = (-a[0][gap], a[2][gap], -b[0][gap], b[3][gap])[h]
                coefficients = (a[i][gap]+b[j][gap]+b[k][gap] for i,j,k in forms)
                assert sum(w*c for w,c in zip(multipliers, coefficients)) + denom*heading <= 0

    vertices = set()
    for row,count in zip(tables[2:5], (12,12,13)):
        forms = [tuple(map(int, v)) for v in re.findall(r"\d{3}", row.split("&")[2])]
        cuts = Matrix.eye(5).row_join(Matrix.zeros(5,1)).tolist()
        cuts.append([-x for x in weight_rows[0]]+[12])
        cuts.extend([*weight_rows[10*i+positions.index((j,k))],-12] for i,j,k in forms)
        found = set()
        for faces in combinations(cuts,5):
            reduced, pivots = Matrix(faces).rref()
            if pivots == tuple(range(5)):
                u = tuple(reduced[:,5])
                if all(dot(w[:5],u) >= w[5] for w in cuts):
                    found.add(u)
        assert len(found) == count
        vertices.update(found)
    def values(u):
        return [Rational(12+dot(w,u),12) for w in weight_rows]
    E = {u:sum(max(t,0) for t in values(u))-dot((2,2,3,4,3),u) for u in vertices}
    star, left, right = (0,0,Rational(2,3),0,0), (2,2,2,0,0), (2,2,1,1,1)
    assert len(vertices) == 16 and {u for u in E if E[u]==28} == {star,left,right}
    assert max(t for t in E.values() if t!=28) == Rational(138,5)
    assert {left,right} <= found and min(values(star)) == 0
    assert values(star)[1] > 0 > max(values(left)[1],values(right)[1])
    assert all(t*w >= 0 for t,w in zip(values(left),values(right)))


def check_nets():
    grid = [(d-j,j) for d in range(5) for j in range(d+1)]
    assert Matrix([[comb(i,r)*comb(j,s) for r,s in grid] for i,j in grid]).det() == 1
    def q(a):
        return (a & (a >> 3)).bit_count() % 2

    def pairing(a,b):
        return q(a ^ b) ^ q(a) ^ q(b)

    for rows, shift, label in [([42,28,37,3,30,34],55,25), ([6,51,12,18,55,1],14,16)]:
        def apply(a):
            return sum(((a & r).bit_count() % 2) << i for i,r in enumerate(rows))
        assert all(pairing(apply(a),apply(b)) == pairing(a,b) for a,b in product(range(64),repeat=2))
        assert all(q(apply(a)) == q(a) ^ pairing(shift,a) for a in range(64))
        assert all(apply(a) != a for a in range(1,64))
        assert [a for a in range(64) if apply(a ^ shift) == a] == [label]
    assert (q(25),q(16)) == (1,0)
    x,y,z,t,u,v,d,e = symbols("x y z t u v d e")
    M = Matrix([[x,-9*y,0,-3*z],[-9*y,9*x,9*z,-9*z],[0,9*z,3*x+3*y,0],[-3*z,-9*z,0,3*x]])
    A = 3*x**2 + 8*x*y + 6*y**2
    H = 4*x*(x+y)*(x-3*y)*(x+3*y)-A**2
    assert expand(4*M.det()-81*((6*z**2-A)**2+H)) == 0
    assert discriminant(H.subs(y,1),x) == -2**8 * 3**5 * 11**2 * 97
    assert expand(v**2*(t*(t+u)-d**2) - (v*t+e**2+u*v)*(v*t-e**2)) == e**4+u*v*e**2-d**2*v**2
    assert [(s,t) for s,t in product(range(11),repeat=2)
            if any((t*t+s)%p == (t+1)%p == 0 for p in (7,11))] == [(6,6),(10,10)]

    U, V = diag(Rational(1,3),-3), diag(1,-1)
    J = Matrix([[0,1],[1,0]])
    A, B, C = diag(U,V), diag(J,J), diag(U,U)
    g1 = Matrix([[18,3,0,0],[6,-1,0,0],[0,0,6,0],[0,0,0,-6]])/6
    g = Matrix([[0,3,0,0],[-1,0,3,0],[3,0,0,0],[0,1,0,3]])/3
    assert g1.det() == g.det() == 1 and g1.T*A*g1 == diag(J,V)
    assert all(expand((x*D+y*B).det() - (x**2+y**2)**2) == 0 for D in (A,C))
    assert g.T*(x*C+y*B)*g == Matrix([[0,0,x,y],[0,0,y,-x],[x,y,-3*x,0],[y,-x,0,-3*x]])
    assert expand(Matrix([[x,u*z,u*y],[y,x,u*z],[z,y,x]]).det()) == x**3+u*y**3+u**2*z**3-3*u*x*y*z


check_patterns()
check_nets()
print("Net diagrams, weights, theta actions, quartic, pencils, norm and elimination verified.")

def check_planes():
    for p in (2, 3):
        vectors = list(product(range(p), repeat=3))
        ranks = [0, 0, 0]
        for b, c in product(vectors, repeat=2):
            offsets = [tuple((-s*x-t*y) % p for x,y in zip(b,c))
                       for s,t in product(range(p), repeat=2)]
            r = (1,p,p*p).index(len(set(offsets)))
            ranks[r] += 1
            for d in vectors:
                assert offsets.count(d) == (p**(2-r) if d in offsets else 0)
                if r == 2:
                    assert (det([d,b,c]) % p == 0) == (d in offsets)
        assert ranks == [1, (p**3-1)*(p+1), (p**3-1)*(p**3-p)]
        if p == 2:
            assert 4*ranks[2]+2*ranks[1]+ranks[0] == 211

    # At a marked graph the four mixed and three corner derivatives separate.
    def symmetric(name):
        a,b,c = symbols(name+'0:3')
        return Matrix([[a,b],[b,c]])
    H = symmetric('h')
    K = Matrix(2,2,symbols('k0:4'))
    N = H.row_join(-H*K).col_join((-K.T*H).row_join(K.T*H*K))
    def direction(name):
        E = Matrix(2,2,symbols(name+'0:4'))
        return symmetric(name+'a').row_join(E).col_join(E.T.row_join(symmetric(name+'b')))
    B,C = direction('b'),direction('c')
    s,t = symbols('s t')
    u,v,r,w = symbols('u v r w')
    variables = [u,v,r,w,s,t]
    U = (K+Matrix([[u,r],[v,w]])).col_join(Matrix.eye(2))
    M = N+s*B+t*C
    corner = lambda D: [D[0,0],D[0,1],D[1,1]]
    V = U.T*M*U
    equations = list((M*U)[:2,:].T) + corner(V)
    zero = dict.fromkeys(variables,0)
    J = Matrix(equations).jacobian(variables).subs(zero)
    U0 = U.subs(zero)
    assert J[:4,:4] == diag(H,H) and J[4:,:4].is_zero_matrix
    assert J[4:,4:] == Matrix([corner(U0.T*D*U0) for D in (B,C)]).T
    assert comb(12,6) == 924


check_planes()
print("All binary directions and lifts over F2 and F3, and the Jacobian of the plane equations verified.")


def rank_mod(rows, p):
    rows = [list(map(int, row)) for row in rows]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], -1, p)
        rows[rank] = [a * inv % p for a in rows[rank]]
        for i in range(rank+1, len(rows)):
            rows[i] = [(a - rows[i][col]*b) % p for a,b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def derivative_matrix(F, descending=False):
    from sympy import Poly
    x,y,z = symbols('x y z')
    def powers(n):
        triples = [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
        return triples[::-1] if descending else triples
    columns = [Poly(F.diff(t)*x**i*y**j*z**k,x,y,z).as_dict()
               for t in (x,y,z) for i,j,k in powers(4)]
    return Matrix([[c.get(m,0) for c in columns] for m in powers(7)])


def check_lattices():
    x,y,z = symbols('x y z')
    M = Matrix([[x/3,3*z,0,0],[3*z,3*y,3*x,0],[0,3*x,z,3*y],[0,0,3*y,x-y]])
    P = x*y-9*z**2
    F = (x-y)*(z*P-3*x**3)-9*y**2*P
    assert expand(M.det()-F) == 0
    assert rank_mod(derivative_matrix(F).tolist(),7) == 36
    g = Matrix.eye(4)
    g[1,0] = Rational(1,3)
    N = g.T*M*g
    assert g.det() == 1 and list(N[0,:]) == [(x+y)/3+2*z,3*z+y,x,0]
    assert N[1:,1:] == M[1:,1:]
    for a,b,c,d in product(range(9),repeat=4):
        if any(i%3 for i in (a,b,c,d)):
            assert any(i%9 for i in (3*a*a+d*d+6*b*c,3*b*b-d*d+6*c*d,c*c+18*a*b))
            assert any(i%9 for i in (a*a+3*d*d+6*b*c,b*b-3*d*d+18*c*d,3*c*c+6*a*b))

    I, B = Matrix.eye(4), diag(0,1,2,4)
    C = Matrix(4,4,lambda i,j: int(abs(i-j)==1))
    H, G = (x+y)*(3*x+8*y), x*(x+y)*(x+2*y)*(x+4*y)
    path = x*I+y*B+z*C
    F = z**4-H*z*z+G
    assert expand(path.det()-F) == 0
    assert (path.adjugate().adjugate()-F**2*path).applyfunc(expand).is_zero_matrix
    assert expand(H**2-4*G-(x+y)*(5*x+8*y)*(x*x+5*x*y+8*y*y)) == 0
    adjusted = F+7*(2*y*y*z*z+x*y**3-3*y**4)
    def jet(G,P):
        return tuple(H.subs(dict(zip((x,y,z),P))) for H in (G,G.diff(x),G.diff(y),G.diff(z)))
    assert {P for P in projective(3,range(7)) if all(t%7==0 for t in jet(F,P))} == {(1,1,2),(1,1,5)}
    for P in [(1,1,2),(1,1,-2)]:
        assert jet(F,P)[0] == -42 and jet(adjusted,P) == (0,0,0,0)
    assert path[:3,1:].det().expand() == z**3
    assert -(B-I)*(B-2*I)*(B-4*I) == 8*diag(1,0,0,0)
    assert B*(B-2*I)*(B-4*I) == 3*diag(0,1,0,0)
    for e in (I[:,0], I[:,1]):
        assert abs(Matrix.hstack(*(C**j*e for j in range(4))).det()) == 1


def check_local_counts():
    for p in (2,3,5):
        for n in (2,3):
            entries = list(combinations_with_replacement(range(n),2))
            counts = [0]*(n+1)
            for values in product(range(p),repeat=len(entries)):
                rows = [[0]*n for _ in range(n)]
                for (i,j),a in zip(entries,values):
                    rows[i][j] = rows[j][i] = a
                counts[rank_mod(rows,p)] += 1
            assert counts[:2] == [1,p**n-1]
            assert sum(c*(p**(n-r)-1) for r,c in enumerate(counts)) == (p**n-1)*p**(len(entries)-n)

    # Representatives for the five relative positions of two kernel subspaces.
    for U,V,expected in [((0,1),(2,3),14),((0,),(1,2),13),((0,),(0,1),12),
                         ((0,),(1,),12),((0,),(0,),9)]:
        killed = {(k,min(i,j),max(i,j)) for k,W in enumerate((U,V)) for i in W for j in range(4)}
        killed.update((k,W[0],W[0]) for W in (U,V) if len(W)==1 for k in range(3))
        assert len(killed) == expected


check_lattices()
check_local_counts()
print("Unit values, lattice descents, path net, complementary ranks and paired mark constraints verified.")


# The geometric test misses a plane mark at 3 beyond the fixed cutoff 2.
forms = [(-1,-1,-1),(1,0,0),(0,1,0),(0,0,1)]
assert all(abs(det(rows)) == 1 for rows in combinations(forms,3))
assert [dot(row,(0,0,1)) for row in forms] == [-1,0,0,1]


def check_mark_duals():

    p = 3
    entries = list(combinations_with_replacement(range(4), 2))
    mult = Counter()
    for v in projective(4, range(p)):
        pivot = v.index(1)
        for tail in product(range(p), repeat=3):
            z = tail[:pivot] + (0,) + tail[pivot:]
            forms = {(a,b): bytes((a*v[j]*v[k] + b*(v[j]*z[k]+v[k]*z[j])) % p
                                  for j,k in entries) for a,b in product(range(p),repeat=2)}
            for P in projective(3, range(p)):
                for c in product(range(p), repeat=3):
                    mult[b''.join(forms[pair] for pair in zip(c,P))] += 1
    assert mult[bytes(30)] == 520
    assert Counter(mult.values()) == {520:1, 13:40*26, 2:comb(40,2)*26, 1:520*729-520-13*40*26-2*comb(40,2)*26}

    def atom(t):
        v = (1, *t[2:])
        return tuple((1+(j!=k))*a*v[j]*v[k] % 9 for a in (1,*t[:2]) for j,k in entries)

    m = (2,1,1,0,2)
    base = atom(m)
    lifts = [atom([a+3*b for a,b in zip(m,d)]) for d in product(range(3),repeat=5)]
    pure = {bytes(c*x%9 for x in f) for f in lifts for c in range(9)}
    span = {bytes(((c-1)*x+y)%9 for x,y in zip(base,f)) for f in lifts for c in range(9)}
    assert pure <= span and len(span) == 3**7 and len(pure) == 6*3**5+3
    assert len([f for f in span if f[0]%3 == 0]) == 3**6


def check_short_pairs():
    for p in (3,5,7,11,13):
        q = p*p
        for slope in range(q):
            points = [(x,(slope*x+q//2)%q-q//2) for x in range(-(q//2),q//2+1)]

            def height(z):
                return max(map(abs,z))

            c,d = min((z for z in points if z != (0,0)),key=height)
            r = height((c,d))
            for B in range(r,q//2+1):
                box = [(x,y) for x,y in points if max(abs(x),abs(y)) <= B]
                if 2*r*B < q:
                    assert all(c*y == d*x for x,y in box)
                else:
                    assert q*len(box) <= 18*B**2
                if p == 11 and B == 20:
                    if slope == 2:
                        assert box == [(x,2*x) for x in range(-10,11)]
                    if slope == 11:
                        assert set(box) == {(11*k+j,11*j) for k,j in product(range(-1,2),repeat=2)}


check_mark_duals()
check_short_pairs()
print("Tangent multiplicities, the span of the lifts, short pairs and both lattice diagrams verified.")


def check_five_pairs():
    # All normalized symmetric triples modulo nine in a square of radius three.
    def centred(x):
        return (x+4)%9-4

    seen = set()
    for tail in product(range(-4,5), repeat=3):
        v = (1,*tail)
        blocks = [tuple(tuple(centred(a*x*y) for y in v) for x in v) for a in range(-3,4)]
        blocks = [U for U in blocks if all(abs(x)<=3 for row in U for x in row)]
        j = next((i for i in range(1,4) if abs(v[i])>1),None)
        for A,B,C in product(blocks,repeat=3):
            if A[0][0]%3 == 0:
                continue
            if j is None:
                assert all(U[i][k]==U[0][0]*v[i]*v[k] for U in (A,B,C) for i,k in product(range(4),repeat=2))
            else:
                rows = [A[0],B[0],C[0],*(A[i] for i in range(1,4) if i!=j)]
                key = j,v[j],tuple((row[0],row[j]) for row in rows)
                assert key not in seen
                seen.add(key)
    assert {j for j,_,_ in seen} == {1,2,3}


check_five_pairs()
print("Five-pair recovery and the integral square case verified modulo nine.")



def check_columns():
    square = {(x,y) for x,y in product(range(-7,8),repeat=2) if (y-4*x)%25 == 0}
    areas = {(5*x+5*y,7*y-3*x) for x,y in square}
    assert areas == {(0,0),(50,0),(-50,0),(0,50),(0,-50),*product((-25,25),repeat=2)}

    def centred(x):
        return (x+144)%289-144

    def rank(X):
        if any(det(triple) for triple in combinations(X,3)):
            return 3
        if any(u[0]*v[j]!=u[j]*v[0] for u,v in combinations(X,2) for j in (1,2)):
            return 2
        return 1

    S = {}
    for x in range(-46,47):
        col = x,centred(210*x),centred(195*x)
        if max(map(abs,col))<=46:
            S[x] = col
    assert sorted(x for x in S if x>0) == [15,18,22,37,40]
    u,v,w = S[18],S[-37],S[15]
    assert (u,v,w) == ((18,23,42),(-37,33,10),(15,-29,35))
    assert all(det((u,v,x)) == 289*dot((-4,-6,5),x) for x in S.values())
    assert sum(det((u,v,x))==0 for x in S.values()) == 5
    assert max(abs(det(t)) for t in combinations(S.values(),3)) == det((u,v,w)) == 289**2
    T = [(det((x,v,w)),det((u,x,w)),det((u,v,x))) for x in S.values()]
    for j in range(3):
        assert min(a[j]-b[j] for a,b in product(T,repeat=2)
                   if a[:j]==b[:j] and a[j]>b[j]) == 289**2

    counts = Counter()
    for a,b,c,d in product(S,repeat=4):
        if a%17==0:
            continue
        V = [1,*[(x*pow(2*a,-1,289))%289 for x in (b,c,d)]]
        ids = [centred((1+(i!=j))*a*V[i]*V[j]) for i,j in combinations_with_replacement(range(4),2)]
        if all(x in S for x in ids):
            X = [S[x] for x in ids]
            counts[rank(X[:4]),rank(X)] += 1
    assert counts == {(1,1):10,(2,3):24}


check_columns()
print("Signed areas, volume spacings and the 34 completions modulo 289 verified.")


def check_row_spaces():
    U = Matrix([[2,7,4,0],[7,-36,14,0],[4,14,8,0],[0,0,0,0]])
    v = Matrix([1,64,2,0])
    F = Matrix([[1,0],[0,1],[2,0],[0,0]])
    assert U == F*U[:2,:2]*F.T and (U-2*v*v.T)%121 == Matrix.zeros(4)
    assert [U[i:i+2,i:i+2].det() for i in (0,1)] == [-121,-484]
    assert max(abs(F.extract(I,(0,1)).det()) for I in combinations(range(4),2)) == 2

    def graph(m,K,s,t):
        return {(x,y,z) for x,y,z in product(range(-K,K+1),repeat=3) if (s*x+t*y-z)%m == 0}

    for m,K,n in [(3,1,81),(9,2,425)]:
        assert sum(len(graph(m,K,s,t)) for s,t in product(range(-K,K+1),repeat=2)) == n
    u,v = (1,2,-1),(2,-1,-2)
    assert Matrix(u).cross(Matrix(v)) == -5*Matrix([1,0,1])
    points = {(0,0,0),u,v,(-1,-2,1),(-2,1,2)}
    assert {(s,t) for s,t in product(range(25),repeat=2) if graph(25,2,s,t)==points} == {
        (4,10),(9,20),(14,5),(19,15)}


def check_plane_duals():
    planes = []
    for i,j in combinations(range(4),2):
        free = [(r,c) for r,k in enumerate((i,j)) for c in range(k+1,4) if c!=j]
        for vals in product(range(3),repeat=len(free)):
            rows = [[int(k==c) for c in range(4)] for k in (i,j)]
            for (r,c),a in zip(free,vals):
                rows[r][c] = a
            planes.append(tuple(map(tuple,rows)))
    assert len(set(planes)) == len(planes) == 130

    def multiplicity(S):
        kernel = {}
        for x in projective(4,range(3)):
            y = tuple(dot(row,x) for row in S)
            if all(t%3==0 for t in y) and dot(x,y)%9==0:
                kernel[x] = y
        return sum(u in kernel and v in kernel and dot(kernel[u],v)%9==0 for u,v in planes)

    def diagonal(*d):
        return multiplicity(diag(*d).tolist())

    assert [diagonal(1,1,3*a,0) for a in (0,1)] == [1,0]
    assert [diagonal(1,3*b,3*c,0) for b,c in [(0,0),(1,0),(1,-1),(1,1)]] == [13,1,2,0]
    assert [diagonal(3,3*b,0,0) for b in (0,-1,1)] == [13,25,1]
    forms = Counter()
    for a,b,c,d,e,f in product(range(3),repeat=6):
        S = [[1,0,0,0],[0,3*a,3*b,3*c],[0,3*b,3*d,3*e],[0,3*c,3*e,3*f]]
        forms[multiplicity(S)] += 1
    assert forms == {13:1,1:26,2:156,0:546}


check_row_spaces()
check_plane_duals()
print("Row projections, short graphs and plane multiplicities for all 729 ternary residual forms verified.")


def check_smooth_maximum():
    x,y,z = symbols('x y z')
    N = Matrix([[z,y,0,0],[y,x,z,0],[0,z,x,y],[0,0,y,x+y]])
    a = (-2,0,2)
    b = (Rational(-3,2),) + (Rational(1,2),)*3
    entries = list(combinations_with_replacement(range(4),2))
    L = [[1+t+b[j]+b[k] for j,k in entries] for t in a]
    assert [sum(1<<i for i,w in enumerate(row) if w<0) for row in L] == [15,1,0]
    assert all(abs(N[j,k].coeff(t)) <= (1 if w>=0 else 0)
               for t,row in zip((x,y,z),L) for (j,k),w in zip(entries,row))
    assert sum(max(w,0) for row in L for w in row) == 42
    assert [sum(v-u for u,v in combinations(r,2)) for r in (a,b)] == [8,6]
    F = (x*z-y**2)*(x**2+x*y-y**2)-z**3*(x+y)
    assert expand(N.det()-F) == 0
    def derivative_minor(F,omitted,descending=False):
        matrix = derivative_matrix(F,descending)
        return matrix[:,[i for i in range(matrix.cols) if i not in omitted]].det(method='domain-ge')

    def certificate(F):
        assert derivative_minor(F,(24,25,27,38,39,40,41,42,43)) % 7 == 2
    certificate(F)
    M = Matrix([[z,0,y,0],[0,y,0,x],[y,0,x,z],[0,x,z,y]])
    for beta in (b, tuple(Rational(i,2) for i in (-3,-1,1,3))):
        assert all(1+ai+beta[j]+beta[k] >= 0 for ai,t in zip(a,(x,y,z))
                   for j,k in entries if M[j,k].coeff(t))
    certificate(M.det())

    t = symbols('t')
    Q = Matrix([[t*x,x,y,z],[x,y,0,0],[y,0,z,0],[z,0,0,x]])
    F = Q.det().expand()
    assert expand(F+2*x*F.diff(x)-y*F.diff(y)) == 4*t*x**2*y*z-7*x**3*z
    assert derivative_minor(F,(21,25,26,36,39,40,41,43,44),True) == expand(2**14*(2**10*t**7-7**7))


check_smooth_maximum()
print("The sixteen vertices, both smooth equality examples and the universal derivative minor agree.")


def check_factor_digits():
    x,y,z,t = symbols('x y z t')
    N = Matrix([[(1-t)*(x-y),0,t*x+z,z],[0,x+y,0,z],
                [t*x+z,0,y+z,t*x],[z,z,t*x,y-z]])
    F = N.det().expand()
    assert F.subs({x:1,y:0,z:0}).factor() == t**2*(t-1)
    assert F.subs({x:0,y:1,z:0}) == t-1
    M = derivative_matrix(F)
    for i,omit in enumerate(((23,24,27,38,39,40,41,42,44),
                             (26,27,29,40,41,42,43,44,45))):
        R = M[:,[j for j in range(45) if j+1 not in omit]]
        assert R.subs(t,i).det(method='domain-ge') == 0
        for s in (7,49):
            d = R.subs(t,i+s).det(method='domain-ge')
            assert d % (7*s**(2-i)) == 2*s**(2-i)
        f = lambdify((x,y,z), [F.diff(a).subs(t,i) for a in (x,y,z)])
        points = [(1,b,c) for b,c in product(range(7),repeat=2)]
        points += [(0,1,c) for c in range(7)] + [(0,0,1)]
        assert [P for P in points if all(u % 7 == 0 for u in f(*P))] == [(1-i,i,0)]
    for p in (3,5,7):
        for a,b,c,d,e,f in product(range(p),repeat=6):
            i,j,k = b*f-c*e,c*d-a*f,a*e-b*d
            if all(n%p==0 for n in (i,j,k)):
                continue
            common = any((a*x*x+2*b*x*y+c*y*y)%p == (d*x*x+2*e*x*y+f*y*y)%p == 0
                         for x,y in [(1,n) for n in range(p)]+[(0,1)])
            assert common == ((j*j-4*i*k)%p == 0)


check_factor_digits()
print("Both specializations at seven and the binary normal tests at three, five and seven agree.")


def check_factor_degrees():
    from sympy import Poly, resultant
    x,t = symbols('x t')
    a,b = x**4+x+t,1+t*x**2
    R = resultant(a,b,x)
    assert R == t**6+3*t**3+1
    D = Poly(discriminant(a**2-(x**3+1)*b**2,x),t,domain=ZZ)
    Q = D.exquo(Poly(R**2,t,domain=ZZ))
    assert Q.degree()==16 and Q.LC()==-816631
    q = Q.as_expr()
    assert resultant(q,q.diff(t)*R,t) % 5 == 1


check_factor_degrees()
print("The elliptic pencil has sixteen distinct critical parameters away from the resultant.")


def check_short_matrices():
    # Between breakpoints every difference of exponents is affine in log_L(p).
    for a in map(Rational, ('2', '8/3', '3', '31/10')):
        k, d3, d4 = a-1, a/2-Rational(1,3), (a-2)/3
        pencil = (3*k-a-Rational(9,2), 3*k/2-6, 2*a-8, 7*k/2-2*a-Rational(5,2),
                  2*k-a-4, a-6, 5*k/2-a-5, a+k/2-7, 3*k-2*a-3, 3*k/2-5, 2*k-a-6)
        assert max(pencil) <= -Rational(13,10)
        heights = (7*d3-9, a+14*d3/3-9, 2*a+d3-9, 6*a-18-2*d4, 3*a-9-2*d4,
                   3*a+7*d4-12, 6*a-20, 3*a-11, 5*a-16, 2*a-7, 3*a-10)
        tangent = tuple((j-1)*a-4*j for j in range(1,5))
        assert max(heights+tangent) < max(-1, 2*a-Rational(19,3), 5*a-Rational(46,3))
    for a in map(Rational, ('1', '2', '5/2')):
        d = 7*a/6-2
        columns = (11*a-30, 17*a/2-24, 5*a-15, 6*a-18, 3*a-10, a-7, 4*a-14,
                   -2*a/3-3, -8, 4*a-13, 2*a-12, 5*a-17, 4*a/3-6)
        normals = (3*d/2-a-3, (a+d)/2-5, 6*a-20, 3*a-12, 2*a-10, a-6, d-4,
                   4*a-15, 2*a-8, 3*a-11, 2*d-6, 2*d+a-7, 2*d+2*a-10, 2*d+3*a-13)
        assert a+max(columns+normals) < max(-1, 5*a/2-6)
    s,t = symbols('s t')
    pencil = diag(Matrix([[s,-t],[-t,-s]]), Matrix([[t-s,s+t],[s+t,s-t]]))
    assert expand(pencil.det()-2*(s*s+t*t)**2) == 0


check_short_matrices()
print("Selected short-matrix exponents and the nonsplit pencil determinant verified.")
