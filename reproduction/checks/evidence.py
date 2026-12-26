"""Independent local calculations for the formulas in fold.tex.

Run from the package root. No private inputs, network or TeX needed.
The symbolic checks concern finite expressions. The floating point
checks are illustrations and regression tests, never proofs of limits.
"""
import argparse
import csv
from io import StringIO
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp

OUT = Path("evidence")
mp.mp.dps = 58


def symbolic():
    """Algebra used in the clock correction, initial lag and the pair lemma."""
    rows = [("check", "quantity", "reduced_value")]
    def equal(label, expr, expected):
        assert sp.simplify(expr - expected) == 0, label
        rows.append((label, sp.sstr(expr), sp.sstr(expected)))

    p, q, m0, m1, m2 = sp.symbols("p q m0 m1 m2")
    block = sp.Matrix([[m0, 1, 0], [m1, 1, q*m1], [m2, 1, q*m2]])
    equal("three columns, d0=0", block.det(), q*m0*(m2-m1))
    equal("two input modes", sp.Matrix([[q*m1, q*m2], [1, 1]]).det()*2,
          2*q*(m1-m2))
    r, eps = sp.symbols("r eps", positive=True)
    v, B, C = sp.symbols("v B C")
    F2 = sp.exp(-eps*r)
    F1 = q*sp.exp(-r) + v*(F2-sp.exp(-r))/(1-eps)
    equal("F1 initial", F1.subs(r, 0), q)
    equal("F1 equation", sp.diff(F1, r)+F1-v*F2, sp.Integer(0))
    equal("F2 equation", sp.diff(F2, r)+eps*F2, sp.Integer(0))
    equal("order one", sp.integrate(F2**2, (r, 0, sp.oo)), 1/(2*eps))
    # Isolate the two scalar moments to avoid a removable singularity at eps=1.
    cross = (q-v/(1-eps))*sp.integrate(sp.exp(-r)*F2, (r, 0, sp.oo))
    cross += v/(1-eps)*sp.integrate(F2**2, (r, 0, sp.oo))
    equal("order two, B=dot Dvv and C=Duv",
          B*sp.integrate(r*F2**2, (r, 0, sp.oo))+2*C*cross,
          B/(4*eps**2)+C*(2*q*eps+v)/(eps*(1+eps)))
    L, t = sp.symbols("L t", positive=True)
    # With scalar generator -L, equilibrium P and source L P exp(-2t).
    lag = 2*p*(sp.exp(-2*t)-sp.exp(-L*t))/(L-2)
    equal("lag identity", sp.diff(lag, t)+L*lag, 2*p*sp.exp(-2*t))
    equal("lag resonance", sp.limit(lag, L, 2), 2*p*t*sp.exp(-2*t))
    # Clock variation on one Fourier row plus an abstract mean functional.
    fu, fv, Z, Y, zt, sig, p0, q0 = sp.symbols("fu fv Z Y zt sig p0 q0")
    B0 = fu*(Y+(p0+q0)*sig)+fv*Z-(fu*(p0+q0)+fv*(zt-1))*sig
    equal("equal-mean variation", B0, fu*Y+fv*(Z+(1-zt)*sig))

    # Adjoint identities on three symbolic rows, with no symmetry assumed for L.
    Bmat = sp.Matrix(3,3,sp.symbols("b0:9"))
    V = sp.Matrix(sp.symbols("u0:3"))
    W = sp.Matrix(sp.symbols("w0:3"))
    H = sp.Matrix(sp.symbols("h0:3"))
    D = sp.diag(*sp.symbols("d0:3"))
    sigma, omega, decay, k2 = sp.symbols("sigma omega p k2")
    dV = (-D+Bmat)*V+H
    dW = (D-Bmat.T-sigma*sp.eye(3))*W
    equal("weighted adjoint, A.7", sp.expand(sigma*W.dot(V)+dW.dot(V)+W.dot(dV)),
          W.dot(H))
    dV += omega*V
    dW += (sigma-k2+decay)*W
    result = dW.dot(V)+W.dot(dV)-(omega-k2+decay)*W.dot(V)
    equal("adjoint after the rate shift, B.6", sp.expand(result), W.dot(H))
    return rows


def cosine():
    """Exact convolution of the even Fourier series on [0,pi]."""
    def coeff(j):
        return {j: 1/sp.sqrt(2), -j: 1/sp.sqrt(2)} if j else {0: sp.Integer(1)}
    def product(i, j):
        d = {}
        for k, x in coeff(i).items():
            for m, y in coeff(j).items():
                d[k+m] = d.get(k+m, 0) + x*y
        return {n: sp.simplify(x*(sp.sqrt(2) if n else 1)) for n, x in d.items() if n >= 0}

    rows = [("case", "j", "k", "difference", "coefficient", "sum", "coefficient")]
    for l in range(3):
        for j in (29, 256):
            k = j - l
            d = product(j, k)
            assert set(d) == {l, j+k}
            assert d[l] == (sp.Integer(1) if not l else sp.sqrt(2)/2)
            assert d[j+k] == sp.sqrt(2)/2
            rows.append(("two inputs", j, k, l, d[l], j+k, d[j+k]))
    # Localized Chebyshev pulse in Appendix B, both before and after truncation.
    x = sp.symbols("x")
    for j,k in ((7,2),(15,3),(22,7)):
        a = j-k
        poly = sp.chebyshevt(a,x)
        assert sp.diff(poly,x) == sp.expand(a*sp.chebyshevu(a-1,x))
        assert sp.expand(2*poly*sp.chebyshevt(j,x)-sp.chebyshevt(k,x)
                         -sp.chebyshevt(2*j-k,x)) == 0
        d = {i: sp.simplify(y/sp.sqrt(2)) for i,y in product(j,a).items()}
        assert {i:y for i,y in d.items() if i<=j} == {k:sp.Rational(1,2)}
        rows.append(("pulse", j, a, k, d[k], j+a, d[j+a]))
    # One physical coefficient from an omitted pair for g=nu v^2.
    # The cross term is doubled, its average is removed, and integration
    # of the two heat modes gives the reciprocal of the sum of their rates.
    N, J = 256, 23
    freq = [(4*(i+1)*N, 4*(i+1)*N+i) for i in range(1, J)]
    a, b, nu, delta, w = sp.symbols("a b nu delta w", nonzero=True)
    for i, (j, k) in enumerate(freq, 1):
        d = product(j, k)
        cross = 2*nu*a*b*d[i]/(j*j + k*k)
        required = delta*w*(j*j+k*k)/(sp.sqrt(2)*nu*a)
        assert sp.simplify(cross.subs(b, required)-delta*w) == 0
        for other in freq[:i-1]:
            for u in (j, k):
                for v in other:
                    assert min(product(u, v)) >= N
        rows.append(("omitted pair", j, k, i, d[i], j+k, d[j+k]))
    return rows


def projections():
    """Independent principal-angle and graph calculations on a small space."""
    # Start with five evidence columns in R^9. The variation maps the last
    # two columns to the first two pairs. The in-plane part can be large.
    Q = mp.eye(9)[:, :5]
    P = Q*Q.T
    C = mp.matrix(9, 5)
    for i, row in enumerate(((7, 1), (-3, 4), (0, 0), (0, 0), (0, 0),
                             (1, -2), (3, 1), (0, 0), (0, 0))):
        C[i, 3], C[i, 4] = row
    assert mp.norm(C*Q.T*C) == 0
    rows = [("scale", "normal_norm", "graph_gap", "projection_gap", "polar_gap")]
    def op(X):
        return mp.svd(X, compute_uv=False)[0]

    for value in ("1e-8", "0.01", "0.25", "1", "7", "1e3", "1e6"):
        d = mp.mpf(value)
        W = Q + d*C
        normal = (mp.eye(9)-P)*C*d
        assert mp.norm(W*(mp.eye(5)-Q.T*C*d)-Q-normal) < mp.mpf("1e-45")
        y = op(normal)
        formula = y/mp.sqrt(1+y*y)
        direct = op(W*(W.T*W)**(-1)*W.T-P)
        U, _, V = mp.svd(W, full_matrices=False)
        least = min(mp.svd(Q.T*U*V, compute_uv=False))
        polar = mp.sqrt(1-least*least)
        assert max(abs(formula-direct), abs(formula-polar)) < mp.mpf("1e-38")
        rows.append((value, *(mp.nstr(x, 18) for x in (y, formula, direct, polar))))
    return rows


def inverse():
    """Check a normalized inverse, including the cost of using unequal columns.

    Only the last column moves in a perpendicular two-plane. The singular
    value of the unmoved reference column is exp(-a). The perturbed one
    has length exp(-a)*sqrt(1+d^2), d fixed at a given step.
    """
    rows = [("exponent", "normal_shift", "gap", "relative_inverse", "absolute_inverse")]
    def op(X):
        return mp.svd(X, compute_uv=False)[0]
    for a in (6,20,40):
        b = mp.exp(-a)
        for d in (mp.exp(-a/2),mp.mpf(1),mp.exp(a/2)):
            S = mp.matrix([[1,0],[0,b],[0,0]])
            T = mp.matrix([[1,0],[0,b],[0,b*d]])
            Sinv, Tinv = (S.T*S)**(-1)*S.T, (T.T*T)**(-1)*T.T
            gap = op(S*Sinv-T*Tinv)
            absolute = op(Sinv-Tinv)
            rel = absolute/max(op(Sinv),op(Tinv))
            assert abs(gap-d/mp.sqrt(1+d*d)) < mp.mpf("1e-38")
            assert abs(rel-gap) < mp.mpf("1e-38")
            rows.append((a, *(mp.nstr(x, 18) for x in (d, gap, rel, absolute))))
    return rows


def airy_exit(m):
    """First positive level for the homogeneous quadratic equation, via Airy."""
    eta = mp.power(2, -m)
    eps = eta**3
    b0, rho = mp.mpf("0.01"), mp.mpf("0.1")
    X0 = -mp.sqrt(b0+5*eps)/eta
    z0 = b0/eta**2
    ai, bi = mp.airyai, mp.airybi
    ratio = (ai(z0, 1)-X0*ai(z0))/(X0*bi(z0)-bi(z0, 1))
    def residual(s):
        return ai(-s, 1) + ratio*bi(-s, 1) - (rho/eta)*(ai(-s)+ratio*bi(-s))

    right = -mp.airyaizero(1)
    left = mp.mpf(0)
    assert residual(left) < 0 < residual(right)
    for _ in range(148):
        mid = (left+right)/2
        if residual(mid) < 0:
            left = mid
        else:
            right = mid
    return (left+right)/2


def inverse_exit(m, lam):
    """Inverse orbit X -> s. Evolve dX/ds on the negative branch."""
    eta = 2.0**(-m)
    eps = eta**3
    b0, rho = 0.01, 0.1
    def root(y):
        # Select the root near -sqrt(b0), far from other roots.
        for _ in range(8):
            y -= (y*y*(1+lam*y)-b0-target)/(2*y+3*lam*y*y)
        return y

    target = 0.
    ub = root(-0.1)
    target = -eps/(2*ub+3*lam*ub**2)
    ai = root(ub)
    assert abs(ai*ai*(1+lam*ai)-b0-target) < 1e-16
    # w=X^2+s+lam eta X^3 remains positive by scalar transversality.
    a = solve_ivp(lambda x, w: 1/w+2*x+3*lam*eta*x*x,
                  (ai/eta, 0.), [target/eta**2], method="Radau",
                  jac=lambda x, w: np.array([[-1/w[0]**2]]),
                  atol=2e-14, rtol=4e-12)
    assert a.success and a.y.min() > 0
    b = solve_ivp(lambda x, s: 1/(x*x*(1+lam*eta*x)+s),
                  (0., rho/eta), [a.y[0,-1]], method="DOP853",
                  atol=2e-14, rtol=2e-13)
    assert b.success and b.y.min() > 0
    return b.y[0,-1]


def delay():
    """The log correction is read off from differences, eliminating O(1) offsets."""
    zeta = -mp.airyaizero(1)
    rows = [("m", "epsilon", "lambda", "s_exit_inverse", "s_exit_Airy_if_quadratic",
             "(zeta-s)/eta", "slope_vs_log(1/eta)")]
    for lam in (-0.5, 0., 0.5):
        last = None
        for m in (5, 6, 8, 10, 12, 14, 16):
            value = inverse_exit(m, lam)
            exact = ""
            if lam == 0.:
                a = airy_exit(m)
                exact = mp.nstr(a, 25)
                assert abs(a-value) < 5e-11
            scaled = (float(zeta)-value)*2**m
            slope = None if last is None else (scaled-last[1])/((m-last[0])*math.log(2))
            rows.append((m, f"2^-{3*m}", lam, f"{value:.10f}", exact, f"{scaled:.6f}",
                         "" if slope is None else f"{slope:.5f}"))
            last = (m, scaled)
        assert abs(slope-lam) < 0.003
        if lam == 0.:
            assert abs(scaled-10) < .001
    return rows


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--verify", action="store_true", help="Check archived tables without changing them")
    for_verify = cmd.parse_args().verify
    for task in (symbolic, cosine, projections, inverse, delay):
        records = task()
        dest = OUT/(task.__name__ + ".tsv")
        stream = StringIO()
        csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(records)
        if for_verify:
            if dest.read_text() != stream.getvalue():
                raise ValueError(f"{dest} differs from this run. Check software versions and last digits.")
        else:
            dest.write_text(stream.getvalue())
        print(dest, len(records)-1, "rows")


if __name__ == "__main__":
    main()
