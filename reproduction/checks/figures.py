"""Test the geometry drawn by the TikZ source, independently of rendering.

Read the coordinates in this edition. All measurements here are on drawings,
not sampled trajectories. The background curves of Figure 1 and Diagram 2
are schematic. In particular an offset cannot be read as a delay coefficient.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re


def drawings():
    source = Path("../paper/fold.tex").read_text()
    blocks = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", source, re.S)
    figs = {}
    for block in blocks:
        key, = re.findall(r"\\label\{((?:fig|diag):\w+)\}", block)
        assert key not in figs and "x=1cm,y=1cm" in block
        figs[key] = block
    assert len(figs) == 8
    return figs


def coords(line):
    return [tuple(map(Fraction, point)) for point in
            re.findall(r"\(([-.\d]+),([-.\d]+)\)", line)]


def paths(src, prefix):
    return [coords(command) for command in re.findall(r"\\draw\[.*?;", src, re.S)
            if command.startswith(r"\draw[" + prefix)]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def projection(src):
    a, b = paths(src, "branch]")[0]
    o, normal = paths(src, "trajectory,->]")[0]
    p, mixed = paths(src, "iris,dashed,thick,->]")[0]
    assert o == p == (0, 0) and cross(a, b) == 0 and dot(a, b) < 0
    assert dot(b, normal) == 0 and dot(normal, normal) > 0
    assert cross(b, (mixed[0]-normal[0], mixed[1]-normal[1])) == 0
    return "perpendicular component (" + ", ".join(map(str, normal)) + ")"


def cubic(curve, axis, value):
    """The other coordinate where a strictly monotone cubic crosses a guide."""
    assert len(curve) == 4
    assert all(u[axis] <= v[axis] for u, v in zip(curve, curve[1:]))
    assert curve[0][axis] < value < curve[-1][axis]

    def point(t, index):
        a, b, c, d = (float(z[index]) for z in curve)
        return a*(1-t)**3 + 3*b*t*(1-t)**2 + 3*c*t*t*(1-t) + d*t**3

    lo, hi = 0.0, 1.0
    for _ in range(54):
        t = (lo+hi)/2
        if point(t, axis) < value:
            lo = t
        else:
            hi = t
    return point((lo+hi)/2, 1-axis)


def measurements(figs):
    yield ("key", "item", "check")
    for k in figs:
        if k != "fig:open":
            assert "schematic" in figs[k]

    k = "fig:delay"
    s = figs[k]
    stable, fast = paths(s,"branch,flow")
    positive, = paths(s,"trajectory,flow")
    segment, = paths(s,"<->")
    assert stable[0][1] == positive[0][1] > 0
    assert stable[-1] == fast[0] == (0,0)
    assert fast[1][0] == positive[-1][0] > 0
    assert fast[1][1] == segment[0][1] == 0 > positive[-1][1] == segment[1][1]
    yield (k,"sections","common entry height and exit abscissa, positive delay")

    k = "fig:open"
    axes = re.findall(r"[\d.]+/([\d.]+)/\{\$", figs[k])
    assert list(map(Fraction, axes)) == [1,Fraction(12,25),Fraction(1,10)]
    assert figs[k].count(r"ellipse (1.18 and {1.18*\bval})") == 2
    yield (k,"vertical / horizontal radii",", ".join(axes))

    k = "diag:proofs"
    s = figs[k]
    for a, b, style in [("w","q","map"),("q","x","map"),("x","y","go"),("y","e","map")]:
        assert re.search(r"\\draw\[" + style + r"\] \("+a+r"\)--[^;]*\("+b+r"\);", s)
    assert r"\foreach \t in {zero,one,test}" in s
    assert r"\eqref{test}" in s and r"\eqref{invtest}" in s
    yield (k, "input to lifted tangent", "three data maps, one evolution, three comparison branches")

    k = "diag:means"
    s = figs[k]
    reduced, frozen = paths(s, "branch,flow")
    trajectory, = paths(s, "trajectory,flow")
    left, right = trajectory[:4], trajectory[3:]
    assert reduced[-1] == frozen[0] and frozen[0][1] == frozen[1][1]
    (u,v),(a,b),(f,g) = paths(s,"<->")
    (_,half),(_,full) = paths(s,"ink!65,densely dashed")
    assert u[1] == v[1] < half[1] and 2*half[1] == full[1]
    assert a[0] == b[0] and f[0] == g[0] and full[1] < a[1] < b[1]
    assert f[1] == frozen[0][1] and f[1] < g[1]
    # Each arrow and guide endpoint on a cubic is given to three decimals.
    endpoints = [("initial time left",u,1,left), ("initial time right",v,1,reduced),
                 ("equal mean lower",a,0,reduced), ("equal mean upper",b,0,left),
                 ("late mean upper",g,0,right), ("half-age guide",half,1,reduced),
                 ("restart guide",full,1,left)]
    for tag, p, i, curve in endpoints:
        x = cubic(curve, i, float(p[i]))
        assert abs(x-float(p[1-i])) < .0005
        yield (k,tag,f"target {float(p[1-i]):.3f}, curve {x:.6f} cm")

    k = "fig:bc"
    s = figs[k]
    marks = list(map(Fraction, re.findall(r"([\d.]+)/\{", s)))
    assert len(marks) == 3 and marks[0] < marks[1] < marks[2]
    arrows = paths(s, "trajectory,->]") + paths(s,"branch,->]") + paths(s,"->,iris")
    assert all(a[1] == b[1] for a,b in arrows)
    assert [(marks.index(a[0]),marks.index(b[0])) for a,b in arrows] == [
        (2,0), (1,0), (1,2), (0,2)]
    dots = re.findall(r"\\fill\[\w+\] (\([^)]*\)) circle",s)
    assert {coords(pt)[0] for pt in dots} == {a for a,b in arrows}
    yield (k,"arrow origins and ends","T_box to -beta, tau to both ends, -beta to T_box")

    for k in ("fig:pair","diag:beats"):
        s = figs[k]
        triples = re.findall(r"\\foreach \\[xX]+/\\l[^\n]*? in \{([^\n]*)\}",s)
        positions = [list(map(Fraction,re.findall(r"([\d.]+)/",row))) for row in triples]
        if k == "diag:beats":
            assert len(positions) == 3
            first, cuts, second = positions
            assert first[0] < cuts[0] < cuts[1] < first[1] and second[2] < second[3]
        triples = [row[:3] for row in positions if len(row)>=3]
        arrows = paths(s,"->,rust,thick]")
        assert len(arrows) == len(triples) == (1 if k=="fig:pair" else 2)
        for nc, ((l,m,n),arc) in enumerate(zip(triples,arrows),1):
            assert 0 < l < m < n and n-m == l == arc[-1][0]
            assert m < arc[0][0] < n
            yield (k,f"difference {nc}",f"{n} - {m} = {l} in drawing units")
        yield (k,"normal to the old line",projection(s))

    k = "diag:normal"
    s = figs[k]
    (o,point), = paths(s,"trajectory,->]")
    (start,mixed), = paths(s,"iris,dashed")
    (a,b), = paths(s,"branch]")
    v, = coords(re.search(r"\\fill\[ocean\] [^;]+;",s)[0])
    assert o == start == (0,0) and a[1] == b[1] == v[1] == 0
    assert a[0] < 0 < v[0] < b[0] and dot(point,v)==0
    assert tuple(x-y for x,y in zip(mixed,v)) == point
    yield (k,"projected component",f"V - v = ({point[0]}, {point[1]})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    rows = list(measurements(drawings()))
    data = "".join("\t".join(r)+"\n" for r in rows)
    path = Path("evidence/finite-geometry.tsv")
    if args.record:
        path.write_text(data)
    assert data == path.read_text()
    print(f"{len(rows)-1} drawing checks from the TeX coordinates passed.")
