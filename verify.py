"""Cell-by-cell check of every structural claim in the proof of the A402918 area formula.

Usage:  python3 verify.py [K]      (default K = 200)

For every k <= K that is not a multiple of 4 the script checks that
  * the walk closes after 4k segments (k odd) or 2k segments (k = 2 mod 4), and meets its
    starting point only at its two ends;
  * the winding number of the walk about every unit cell equals the sum of indicator
    functions of the pieces named in the paper (central piece plus nested rectangles);
  * the cells with nonzero winding number are exactly the cells cut off from infinity
    by the walk (computed independently by flood fill);
  * that set of cells is the region P described in the paper, and its area is the
    conjectured value.
For k divisible by 4 it checks that one period displaces the walker by (-k/2, -k/2).
Only the Python standard library is used.
"""
import sys
from collections import Counter, deque

DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]   # east, north, west, south
E, N, W, S = 0, 1, 2, 3


def spiral(k):
    """Vertices z_0, ..., z_k of the spiral S_k (segment n has length n; left turns)."""
    pts = [(0, 0)]
    x = y = 0
    for n in range(1, k + 1):
        dx, dy = DIRS[(n - 1) % 4]
        x += n * dx
        y += n * dy
        pts.append((x, y))
    return pts


def walk(k):
    """Vertices of the walk, continued until it is back at the origin heading east."""
    pts = [(0, 0)]
    x = y = d = 0
    while True:
        for n in range(1, k + 1):
            dx, dy = DIRS[d]
            x += n * dx
            y += n * dy
            pts.append((x, y))
            d = (d + 1) % 4
        if (x, y) == (0, 0) and d == 0:
            return pts
        assert len(pts) <= 4 * k + 1


def winding(pts):
    """Winding number of a closed lattice path about each unit cell (cells with 0 omitted).

    The cell (x, y) is the open square (x, x+1) x (y, y+1).  A horizontal ray to the
    right of the cell is used: upward unit edges count +1, downward ones -1.
    """
    dv = Counter()
    for (a, b), (c, d) in zip(pts, pts[1:]):
        if a == c:
            s = 1 if d > b else -1
            for y in range(min(b, d), max(b, d)):
                dv[(a, y)] += s
    xs = [p[0] for p in pts]
    x0, x1 = min(xs), max(xs)
    wn = Counter()
    for y in {y for (_, y) in dv}:
        w = 0
        for x in range(x1 - 1, x0 - 1, -1):
            w += dv[(x + 1, y)]
            if w:
                wn[(x, y)] = w
    return wn


def enclosed(pts):
    """Cells that cannot be joined to infinity without crossing the path (flood fill)."""
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    x0, x1, y0, y1 = min(xs) - 1, max(xs), min(ys) - 1, max(ys)
    v_edges = set()
    h_edges = set()
    for (a, b), (c, d) in zip(pts, pts[1:]):
        if a == c:
            for y in range(min(b, d), max(b, d)):
                v_edges.add((a, y))
        else:
            for x in range(min(a, c), max(a, c)):
                h_edges.add((x, b))
    seen = {(x0, y0)}
    queue = deque(seen)
    while queue:
        x, y = queue.popleft()
        for nx, ny, blocked in ((x + 1, y, (x + 1, y) in v_edges), (x - 1, y, (x, y) in v_edges),
                                (x, y + 1, (x, y + 1) in h_edges), (x, y - 1, (x, y) in h_edges)):
            if blocked or (nx, ny) in seen or not (x0 <= nx <= x1 and y0 <= ny <= y1):
                continue
            seen.add((nx, ny))
            queue.append((nx, ny))
    return {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)} - seen


def rect_cells(xa, xb, ya, yb):
    return {(x, y) for x in range(xa, xb) for y in range(ya, yb)}


def bbox(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return min(xs), max(xs), min(ys), max(ys)


def rot_point(p, k, t):
    """R^t p, where R is the rotation through k right angles that carries z_0 to z_k."""
    zk = spiral(k)[-1]
    x, y = p
    for _ in range(t):
        for _ in range(k % 4):
            x, y = -y, x
        x += zk[0]
        y += zk[1]
    return x, y


def rot_rect(r, k, t):
    xa, xb, ya, yb = r
    p = rot_point((xa, ya), k, t)
    q = rot_point((xb, yb), k, t)
    return min(p[0], q[0]), max(p[0], q[0]), min(p[1], q[1]), max(p[1], q[1])


def poly_from_steps(start, steps):
    x, y = start
    pts = [(x, y)]
    for d, n in steps:
        dx, dy = DIRS[d]
        x += n * dx
        y += n * dy
        pts.append((x, y))
    return pts


def formula(k):
    j, r = divmod(k, 4)
    return {1: 48 * j * j + 8 * j + 1, 2: 28 * j * j + 10 * j + 2, 3: 48 * j * j + 40 * j + 8}[r]


def central(k):
    """The central pieces, as closed vertex lists, exactly as described in the paper."""
    j, r = divmod(k, 4)
    if r == 2:   # the dominoes [2a, 2a+1] x [2a, 2a+2]
        return [[(2 * a, 2 * a), (2 * a + 1, 2 * a), (2 * a + 1, 2 * a + 2), (2 * a, 2 * a + 2), (2 * a, 2 * a)]
                for a in range(j + 1)]
    if r == 1:
        arc = [(E, 1)] + [(S, 2), (E, 2)] * j
    else:
        arc = [(E, 1), (N, 2)] + [(E, 2), (N, 2)] * j + [(E, 1)]
    steps = []
    for t in range(4):
        steps += [((d + t) % 4, n) for d, n in arc]
    poly = poly_from_steps((0, 0), steps)
    assert poly[-1] == (0, 0)
    return [poly]


def check(k):
    j, r = divmod(k, 4)
    pts = walk(k)
    copies = 4 if k % 2 else 2
    assert len(pts) - 1 == copies * k
    # the walk meets its starting point only at its two ends
    for (a, b), (c, d) in zip(pts[1:-1], pts[2:-1]):
        assert not (min(a, c) <= 0 <= max(a, c) and min(b, d) <= 0 <= max(b, d))
    wind = winding(pts)
    enc = enclosed(pts)
    m = k - 1 if r == 3 else k
    # predicted winding function: central piece(s) plus nested rectangles
    pred = Counter()
    for poly in central(k):
        w = winding(poly)
        assert set(w.values()) == {1}          # simple and counterclockwise
        pred.update(w)
    sp = spiral(k)
    for i in range(j):
        mm = m - 4 * i
        q = bbox(sp[:mm])                      # Q_mm = bounding box of S_{mm-1}
        assert (q[1] - q[0]) * (q[3] - q[2]) == (mm - 1) * (mm - 2)
        for t in range(copies):
            pred.update(rect_cells(*rot_rect(q, k, t)))
    assert pred == wind, k
    assert min(wind.values()) >= 1
    assert set(wind) == enc, k
    assert len(enc) == formula(k), k
    # explicit description of the region P for j >= 1
    if j >= 1:
        q = bbox(sp[:m])
        arms = [rect_cells(*rot_rect(q, k, t)) for t in range(copies)]
        region = set().union(*arms)
        if r == 1:
            hole = rect_cells(2 * j - 1, 2 * j + 2, -1, 2)
        elif r == 3:
            hole = rect_cells(-2, 2, 2 * j, 2 * j + 4)
        else:
            hole = set()
        assert all(not (hole & a) for a in arms)
        if r != 2:
            assert not (arms[0] & arms[2]) and not (arms[1] & arms[3])
            for t in range(4):
                assert len(arms[t] & arms[(t + 1) % 4]) == (2 * j - 2) * (2 * j - 1)
        else:
            assert len(arms[0] & arms[1]) == (2 * j + 1) * (2 * j - 2)
        assert region | hole == enc, k
        # the outline stated in the paper (Remark on the outline), starting at (-2j, -2j)
        if r == 1:
            side = [(E, 2 * j + 1), (S, 2 * j), (E, 4 * j)]
        elif r == 3:
            side = [(E, 4 * j + 1), (N, 2 * j + 2), (E, 2 * j + 1)]
        else:
            side = [(E, 4 * j + 1), (N, 2 * j + 2), (E, 2 * j), (N, 4 * j)]
        steps = []
        for t in range(copies):
            steps += [((d + t * (4 // copies)) % 4, n) for d, n in side]
        outline = poly_from_steps((-2 * j, -2 * j), steps)
        assert outline[-1] == outline[0]
        w = winding(outline)
        assert set(w.values()) == {1} and set(w) == enc, k
    else:
        expected = {1: rect_cells(0, 1, 0, 1), 2: rect_cells(0, 1, 0, 2),
                    3: rect_cells(0, 1, 0, 2) | rect_cells(0, 2, 2, 3) | rect_cells(-1, 0, 2, 4) | rect_cells(-2, 0, 1, 2)}[k]
        assert enc == expected


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    count = 0
    for k in range(1, K + 1):
        if k % 4 == 0:
            assert spiral(k)[-1] == (-k // 2, -k // 2)
            continue
        check(k)
        count += 1
    print(f"all checks passed for the {count} values of k <= {K} that are not multiples of 4")
