"""Algebra for the entrance estimates. These checks do not solve or certify the PDE."""
from pathlib import Path
import argparse
import sympy as sp

TARGET = Path("evidence/entrance-algebra.tsv")


def compute():
    def equal(expr, target):
        assert sp.simplify(expr - target) == 0, (expr, target)

    yield ("location", "test", "exact_identity")
    # Differentiate the endpoint map in unit (unweighted cosine) coordinates.
    mu1, mu2, pb, qb = sp.symbols("mu1 mu2 pb qb", real=True)
    d = [qb/(mu - pb) for mu in (mu1, mu2)]
    D = sp.sqrt(2)*sp.Matrix([d, [1, 1]])
    equal(D.det(), 2*qb*(mu2-mu1)/((mu1-pb)*(mu2-pb)))
    yield ("7.1", "endpoint determinant", "2 qb (mu2-mu1)/((mu1-pb)(mu2-pb))")
    r = sp.symbols("r", positive=True)
    equal((1-sp.Rational(1,4))**-1 * r/4, r/3)
    yield ("Section 7.2 proof of B", "label radius upper endpoint", "(4/3)(r/4)=r/3")
    # Write -kappa for a spectral value of L. Each factor is strictly positive at t>0.
    kappa, t, s = sp.symbols("kappa t s", positive=True)
    m = 2*(sp.exp(-2*t)-sp.exp(-kappa*t))/(kappa-2)
    equal(sp.diff(m,t) + kappa*m, 2*sp.exp(-2*t))
    equal(m.subs(t,0), 0)
    equal(sp.limit(m, kappa, 2), 2*t*sp.exp(-2*t))
    yield ("7.1", "lag multiplier", "m'+kappa m=2 exp(-2t), m(0)=0, m(t,2)=2t exp(-2t)")
    # Coordinates near one entrance in the off-center example.
    rb = sp.symbols("rb", positive=True)
    d1, d2 = [-1/(i*i+2*rb) for i in (1, 2)]
    U, V = sp.symbols("U V", real=True)
    mat = sp.Matrix([[d1, d2], [1, 1]])
    A, B = mat.inv()*sp.Matrix([U, V])
    av, bv = [sp.factor(sp.diff(z, V)) for z in (A, B)]
    equal(av, -d2/(d1-d2))
    equal(bv, d1/(d1-d2))
    assert av.is_negative and bv.is_positive
    yield ("entrance counterexample", "v derivative at fixed u", "Av=-(1+2 rb)/3, Bv=(4+2 rb)/3")
    # Work in the positive cone where the cutoff is one.
    F = sp.exp(-1/(B-2*A)-1/(B+2*A))
    line = {U: d2*t, V:t}
    equal(A.subs(line), 0)
    equal(B.subs(line), t)
    equal(sp.cancel(F.args[0].subs(line)), -2/t)
    hess = sp.factor((sp.diff(F,V,2)/F).subs(line))
    equal(hess, 4*bv**2/t**4 - 4*(bv**2+4*av**2)/t**3)
    equal(sp.limit(hess*t**4,t,0,dir="+"), 4*bv**2)
    yield ("entrance counterexample", "Hessian on A=0 and B=t", "t^4 Fvv/F = 4 Bv^2 - 4t(Bv^2+4 Av^2)")
    c = sp.symbols("c", real=True)
    equal(sp.chebyshevt(2,c)-2*c, -1-2*c*(1-c))
    equal(sp.chebyshevt(2,-c)-2*c, -1-2*c*(1-c))
    yield ("entrance counterexample", "c=abs(cos y)", "cos(2y)-2c=-1-2c(1-c) <= -1 for 0<=c<=1")
    # Rank error: D>=a*y and D>=b*x-C*y imply the required bound for x+y.
    a, b, C, x, y, err = sp.symbols("a b C x y err", positive=True)
    equal((1/a+(1+C/a)/b)*err-(x+y),
          (1+C/b)*(err-a*y)/a+(err-b*x+C*y)/b)
    yield ("B and 8.3", "combining bounds", "x+y <= (1/a+(1+C/a)/b) D when ay<=D and bx-Cy<=D")
    # Journal equations (32a-d) at k0=2 with zero remainders.
    # The second Neumann mode in the journal is proportional to cos(y).
    angle = sp.symbols("angle", real=True)
    equal(sp.integrate(sp.cos(angle)**3, (angle,0,sp.pi)), 0)
    yield ("[3] (32c)", "no second-mode square in its own equation", "integral_0^pi cos(y)^3 dy = 0")
    eps, p, z, damp = sp.symbols("eps p z damp", positive=True)
    slow = p**2 - sp.sqrt(2)*eps*t
    y1 = sp.Function("y1")(t)
    rhs = y1**2/sp.sqrt(2)-slow
    equal(rhs.subs(y1,-2**sp.Rational(1,4)*p).subs(t,0), 0)
    equal(sp.diff(rhs,t), sp.sqrt(2)*(y1*y1.diff(t)+eps))
    yield ("[3] (32a,b)", "homogeneous first crossing", "q(0)=0, q'=sqrt(2)(u1 q+eps), q=u1'")
    # A(t) is a primitive of the fast growth coefficient. Differentiate without
    # solving for u1 artificially or replacing it by the unperturbed solution.
    primitive = sp.Function("A")
    forcing = z*sp.exp(-eps*damp*t)
    convolution = -sp.exp(primitive(t))*sp.Integral(
        z*sp.exp(-eps*damp*s-primitive(s)), (s,0,t))
    equal(convolution.subs(t,0).doit(), 0)
    equal(convolution.diff(t)-primitive(t).diff(t)*convolution, -forcing)
    equal(forcing.diff(t),-eps*damp*forcing)
    equal((convolution.diff(t)).subs(t,0).doit(), -z)
    yield ("[3] (32c,d)", "forced solution", "u2'-A' u2=-z exp(-eps d t), u2(0)=0, u2'(0)=-z")
    # Local checks of the two time/normalization issues.
    Astar, lam, q = sp.symbols("Astar lam q", real=True)
    equal((q+lam/3).subs(q,Astar/3), (Astar+lam)/3)
    yield ("10.23", "open endpoint", "A*/3+lambda/3=(A*+lambda)/3")
    R, W, Z, H, k2, om, p0, Gamma = sp.symbols("L w Z H k2 omega p Gamma",real=True)
    M = sp.symbols("Lambda",real=True)
    wt = (M-k2-R+p0)*W
    zt = (om-M+R)*Z+H
    gt = -(om-k2+p0)*Gamma
    equal(gt*W*Z+Gamma*(wt*Z+W*zt), Gamma*W*H)
    yield ("B.6", "product rule after adjoint pairing", "(Gamma <w,Z>)'=Gamma <w,H>")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable checks with -O.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--record", action="store_true")
    args = cli.parse_args()
    rows = list(compute())
    data = "".join("\t".join(row)+"\n" for row in rows)
    if args.record:
        TARGET.write_text(data)
    assert TARGET.read_text() == data
    print(len(rows)-1,"R3 algebra checks, including M1 and the source (45) scope check.")
