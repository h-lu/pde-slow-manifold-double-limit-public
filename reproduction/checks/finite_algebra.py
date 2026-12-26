"""Local checks for the finite identities, independent of the LaTeX build.

Run from the reproduction root with --verify.  All inputs below are finite
tests of the displayed formulas. They do not test a PDE by simulation.
"""
import argparse
import csv
from fractions import Fraction as F
from io import StringIO
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp


def spectral():
    """Test both projection blocks and a multiplier that mixes the blocks."""
    yield ("L/pi", "N", "lambda", "p_abs", "old_difference", "min_r",
           "max_q_over_r", "tested_orders", "noncommuting")
    # Multiplication by the *unnormalized* first cosine in orthonormal modes.
    # Real-space sampling projects after the multiplication.
    size, sample = 35, 192
    k = np.arange(size)
    sample_x = (np.arange(sample)+0.5)*np.pi/sample
    basis = np.sqrt(2)*np.cos(np.outer(sample_x, k))
    basis[:, 0] = 1
    mix = basis.T @ (basis*np.cos(sample_x[:, None])) / sample
    assert abs(mix[0,1]-2**(-0.5)) < 1e-13
    orders = (-2, -0.75, 0, 0.75, 2)
    p = F(1, 8)
    for length in (1,16):
        mu = [F(j*j,length**2) for j in range(size)]
        q = 1 + np.array(mu, float)
        c = min(p, mu[1])
        for N in (1,4,17):
            for lam in (F(0), F(2,5), F(1)):
                proj = [1 if j < N else lam for j in range(size)]
                r = [mu[j]+p*proj[j] for j in range(size)]
                old = [mu[j]+p-r[j] for j in range(size)]
                assert old[N] == max(old) == p*(1-lam)
                assert min(r) == min(p, mu[N]+p*lam) >= c
                ratio = [(1+x)/y for x,y in zip(mu,r)]
                assert max(ratio) == max(ratio[0],ratio[N]) <= 1+1/c
                P = np.diag(np.array(proj,float))
                L = -np.diag(np.array(r,float))
                E = float(c)/32*P @ mix
                noncommuting = np.linalg.norm(P @ mix-mix @ P) > 1e-12
                assert noncommuting == (lam != 1)
                # Check the Neumann factor on X^i and the inverse on X^(i-2).
                eye = np.eye(size)
                A = np.linalg.solve(L,E)
                direct = np.linalg.inv(L+E)
                factored = np.linalg.solve(eye+A,np.linalg.inv(L))
                assert np.allclose(direct, factored, atol=1e-10, rtol=1e-10)
                for i in orders:
                    scale = q[:,None]**(i/2)/q[None,:]**(i/2)
                    assert np.linalg.norm(scale*E,2) < c/2
                    assert np.linalg.norm(scale*A,2) < .5
                    assert np.linalg.norm(scale*direct*q[None,:],2) <= 2*(1+1/c)
                    generator = scale*(L+E)
                    assert np.linalg.eigvalsh((generator+generator.T)/2)[-1] < -c/2
                    unit = eye[:,N]/q[N]**(i/2)
                    old_error = (L+np.diag(q-1+float(p))) @ unit
                    assert abs(np.linalg.norm(old_error*q**(i/2))-float(old[N])) < 1e-12
                yield (length, N, lam, p, old[N], min(r), max(ratio), len(orders), int(noncommuting))


def sign():
    """The SE-2 wave at entry, one heat time and a fixed positive reference age."""
    yield ("h","frequency","slow_age","height","heat_term","mean_coefficient","sign")
    # Integration over a phase cell. The product has trigonometric degree two.
    # Eight equally spaced samples therefore give its constant coefficient.
    with mp.workdps(95):
        b, d = mp.mpf(2)**(-10), mp.mpf(2)**(-12)
        modes = [mp.sqrt(2)*mp.cos(2*mp.pi*u/8) for u in range(8)]
        for hv in ("0.625","0.75","1","1.25"):
            h = mp.mpf(hv)
            for j in (128,2**40,2**80):
                mu = mp.mpf(j)**2
                a0 = d*(mu+1)**(-h/2)
                assert mp.almosteq(a0**2*(mu+1)**h,d*d)
                for stage,t in [("entry",mp.mpf(0)),("1/mu",1/mu),("b0/4",b/4)]:
                    a = a0*mp.exp(-mu*t)
                    add = 2*mu*a**2
                    exact = -1+2*(b-t)+add
                    independent = mp.fsum((-1+2*(b-t+a*e))*(1+mu*a*e)
                                          for e in modes)/len(modes)
                    assert abs(independent-exact) < mp.mpf("1e-60")
                    if h >= 1 or stage == "b0/4":
                        assert exact < -mp.mpf(".9")
                    if h < 1 and j == 2**80 and stage != "b0/4":
                        assert exact > 1
                    if stage == "1/mu" and h < 1:
                        # Check both inequalities in the sharp power at this time.
                        scaled = add/(d*d*t**(h-1))
                        assert 2**(1-h)*mp.exp(-2) <= scaled <= 2*mp.exp(-2)
                    print_num = lambda x: mp.nstr(x, 14) if abs(x)>mp.mpf("1e-90") else "<1e-90"
                    yield (hv,j,stage,mp.nstr(b-t,13),print_num(add),print_num(exact),int(mp.sign(exact)))


def retained():
    """Evaluate all high-column/label products, including untested outputs l>2."""
    yield ("n","products","nonzero_low","mode_zero","positive_above_2","max_low")
    for n in (12,23,37,64):
        jj = np.arange(n+1)
        low = n//3
        # Midpoint cubature with degree cutoff larger than 3n.
        x = np.pi*(np.arange(4*n)+.5)/(4*n)
        V = np.sqrt(2)*np.cos(np.outer(x,jj))
        V[:,0] = 1
        num = nz = zero = rest = last = 0
        for k in range(3*n//4+1,n+1):
            for i in range(1,n+1):
                measured = V[:,:low+1].T @ (V[:,k]*V[:,i])/len(x)
                expected = np.zeros(low+1)
                assert i+k > low
                l = abs(i-k)
                if l <= low:
                    expected[l] = 1 if l == 0 else 2**(-.5)
                    nz += 1
                    zero += l == 0
                    rest += l > 2
                    last = max(last,l)
                assert max(abs(measured-expected)) < 2e-13
                num += 1
        assert rest and last == low
        yield (n,num,nz,zero,rest,last)


def algebra():
    """Finite identities for the corrections, with exact scalar arithmetic."""
    yield ("case","test","value")
    # Common bases. The two original column maps have the same range.
    e1 = sp.Matrix([1,0])
    e2 = sp.Matrix([0,1])
    assert e1.dot(e1) == 1 and e1.dot(e2) == 0
    yield ("bases","same column / incompatible output bases",f"{e1.dot(e1)} / {e1.dot(e2)}")
    assert (e1.pinv()-(-e1).pinv()).norm() == 2
    yield ("bases","inverse distance after one input sign change",2)
    # Figure 4 and Diagram 3. Use their drawn coordinates (horizontal,vertical).
    for name,U,L,N in (
        ("figure4",(200,125),(2,-1),(90,180)),
        ("diagram3",(142,94),(5,-2),(52,130))):
        V,T = sp.Matrix(U)/100,sp.Matrix(L)
        perp = V-V.dot(T)*T/T.dot(T)
        assert perp == sp.Matrix(N)/100 and perp.dot(T) == 0
        yield (name,"V_perp",str(tuple(perp)))
    # A changing-width heat axis and the two actual entry-to-chart sections.
    for a in (F(1),F(12,25),F(1,10)):
        assert 0 < a <= 1
        y = -mp.log(float(a))
        assert abs(mp.exp(-y)-float(a))<1e-15
        yield ("figure2","ratio exp(-age*mu)",a)
    # At fixed tail the derivative perturbation is < 1/2. Changing tails
    # can change the low row while leaving its physical value fixed.
    S = sp.Matrix([[sp.Rational(2,3),sp.Rational(1,4)],[0,1]])
    assert (S-sp.eye(2)).norm() == sp.Rational(5,12)
    assert abs(S[0,0])**(-1) < 2
    assert (S*sp.Matrix([3,-8]))[0] == 0
    yield ("weak_prefix","inverse cost with fixed tail",abs(S[0,0])**(-1))
    yield ("weak_prefix","low difference hiding in mismatched tails",3)
    # Backward integral of the difference frequency in (10.19).
    # The product sign and the prefactor epsilon cancel exactly.
    k,i,d,g,e = sp.symbols("k i delta g eps",positive=True)
    gamma2 = sp.sqrt(2)*d*(k**2+(k+i)**2)/g
    den = e*(k**2+(k+i)**2-i**2)
    backward = -e*g*gamma2/(sp.sqrt(2)*den)
    residual = sp.factor(1+backward/d)
    assert sp.simplify(residual+i**2/(2*k*(k+i))) == 0
    yield ("entrance","relative low residual after +delta",str(residual))
    for carrier in (64,256,4096):
        val = residual.subs({k:carrier,i:5})
        assert abs(val) < sp.Rational(25,2*carrier**2)
        yield ("entrance",f"k={carrier}, i=5",val)
    # The normal functional kills a low row, a corrected high row and time.
    r,m,a,z = sp.symbols("r m a z")
    normal = sp.Matrix([1,-m,(a-m*z)/e])
    for tag,v in (("low",(m,1,0)),("high",(m*r,r,0)),("velocity",(a,z,-e))):
        assert sp.expand(normal.dot(sp.Matrix(v))) == 0
        yield ("terminal_functional",tag,0)
    # Diagram 4, both alternatives of the rank-one range change.
    chi,t = sp.symbols("chi t",nonzero=True)
    V = sp.Matrix([1,0,1])
    v = sp.Matrix([1,0,0])
    prime = sp.Matrix([0,1,0])
    update = sp.eye(3)+chi*V*sp.Matrix([[t,1,0]])
    assert (update.subs(chi,-1/t)*(-v)) == V-v
    test = -chi*v+(1+chi*t)*prime
    assert sp.simplify(update*test-chi*(V-v)-(1+chi*t)*prime) == sp.zeros(3,1)
    yield ("rank_one","case one, image of -v",str(tuple(V-v)))
    yield ("rank_one","case two, normal coordinate",chi)
    # Bounds of Appendix A independent of which sequence realizes equality.
    A = F(1,50)
    for weight in (F(9,10), F(27,10)):
        C = 1/(weight*A)+1/(1-weight*A)
        bound = (2+2*C)/(1-C*A/100)
        assert C*A/100 < 1 and bound < 5/A
        yield ("section_constraints",f"bound for X, weight={weight} A0",bound)
    cost = 2*(2*(5/A)**2+4)/(F(179,100)*A)
    assert F(8,1)/(F(199,100)*A)<5/A
    yield ("section_constraints","integral cost for Q",cost)
    yield ("section_constraints","upper bound for gamma from Q",1/cost)
    assert F(28,10)-2*F(125,100)>0 and F(125,100)>F(104,100)
    yield ("rank_one","last error exponent in A0*T units",F(28,10)-2*F(125,100))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    action = cli.add_mutually_exclusive_group(required=True)
    action.add_argument("--verify", action="store_true")
    action.add_argument("--record", action="store_true", help="Write the four numerical tables")
    args = cli.parse_args()
    for job in (spectral,sign,retained,algebra):
        rows = list(job())
        s = StringIO()
        csv.writer(s,delimiter="\t",lineterminator="\n").writerows(rows)
        file = Path("evidence") / f"finite-{job.__name__}.tsv"
        if args.record:
            file.write_text(s.getvalue())
        else:
            assert file.read_text() == s.getvalue(), file
        print(file,len(rows)-1,"cases")


if __name__ == "__main__":
    main()
