# The area enclosed by the repeated 1, 2, ..., k left-turn walk (OEIS A402918)

A walker on the square grid takes 1 step, turns left 90 degrees, takes 2 steps, turns left,
and so on up to k steps, then repeats this block of k moves until the walk closes up.
The walk is the spirolateral of order k with turn angle 90 degrees.
[OEIS A402918](https://oeis.org/A402918), contributed by Brooklyn Appling, counts the unit squares
with nonzero winding number about the closed walk and conjectures a formula and a generating
function for that count. This repository contains a proof of both.

**Theorem.** The walk closes if and only if k is not a multiple of 4. With j = floor(k/4), the
enclosed area is

| k      | area             |
|--------|------------------|
| 4j + 1 | 48j² + 8j + 1    |
| 4j + 2 | 28j² + 10j + 2   |
| 4j + 3 | 48j² + 40j + 8   |

The walk also winds at least once around every point of the enclosed region, so the area of the
set of points with nonzero winding number is the same. This is the quantity A402918 counts.

In the indexing of the OEIS entry (k is the n-th positive integer not divisible by 4, so
k = 4j + r corresponds to n = 3j + r), the theorem gives a(n) = (16n² - 24n + 11)/3,
(28n² - 82n + 70)/9 or (16n² - 56n + 48)/3 for n ≡ 1, 2, 0 (mod 3), and the generating function
x(1 + 2x + 8x² + 54x³ + 34x⁴ + 72x⁵ + 41x⁶ + 20x⁷ + 16x⁸)/(1 - x³)³, as conjectured there.

## Files

- `a402918.pdf`: the paper (10 pages).
- `a402918.tex`, `figures.tex`: LaTeX source. Build with `pdflatex a402918.tex` (twice).
- `verify.py`: checks every structural claim of the proof cell by cell. It needs only the Python
  standard library. `python3 verify.py 200` checks all k up to 200.
- `make_figures.py`: regenerates `figures.tex`.

## Idea of the proof

One block of the walk is a square spiral. Four consecutive segments of the spiral, closed up by a
short connector, form a rectangle, and peeling these rectangles off one at a time leaves a
staircase. Doing this in each of the 4 (or 2) rotated copies of the spiral writes the whole walk
as a sum of counterclockwise boundaries: nested rectangles in each copy, plus one central piece
bounded by the staircases (for k = 4j + 2, a diagonal row of dominoes). The winding number of the
walk is therefore the number of these regions that contain a given point, which is at least 1
exactly on their union. The union is a pinwheel of four rectangles around a small central square
(12 sides) for odd k, and two overlapping rectangles (8 sides) for k = 4j + 2, and its area gives
the formula.

## Acknowledgement

This proof was developed with the assistance of Claude, an AI model made by Anthropic.
