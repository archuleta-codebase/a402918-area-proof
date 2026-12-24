"""Write figures.tex (TikZ pictures of the walk and of the pieces used in the proof)."""
from verify import walk, spiral, bbox, rot_rect, central

TINTS = ["blue!18", "green!22", "orange!28", "red!18"]


def picture(k, scale):
    j, r = divmod(k, 4)
    copies = 4 if k % 2 else 2
    m = k - 1 if r == 3 else k
    out = [r"\begin{tikzpicture}[scale=%s]" % scale]
    if j >= 1:
        q = bbox(spiral(k)[:m])
        for t in range(copies):
            xa, xb, ya, yb = rot_rect(q, k, t)
            out.append(r"\fill[%s,fill opacity=.75] (%d,%d) rectangle (%d,%d);" % (TINTS[t], xa, ya, xb, yb))
    for poly in central(k):
        pts = " -- ".join("(%d,%d)" % p for p in poly[:-1])
        out.append(r"\draw[red!75!black,line width=1.1pt,fill=yellow!55,fill opacity=.55] %s -- cycle;" % pts)
    pts = " -- ".join("(%d,%d)" % p for p in walk(k)[:-1])
    out.append(r"\draw[black,line width=.35pt] %s -- cycle;" % pts)
    out.append(r"\fill (0,0) circle[radius=%.2f];" % (0.07 / scale))
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


if __name__ == "__main__":
    with open("figures.tex", "w") as f:
        for name, k, scale in (("figA", 9, 0.25), ("figB", 10, 0.25), ("figC", 11, 0.25)):
            f.write(r"\newcommand{\%s}{%%" % name + "\n" + picture(k, scale) + "}\n")
    print("wrote figures.tex")
