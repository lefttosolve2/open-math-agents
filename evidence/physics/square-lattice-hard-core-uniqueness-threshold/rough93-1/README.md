# A weighted contour bound for the square-lattice hard-core model

This computation bounds the length growth of the actual Peierls contours in
Blanca, Chen, Galvin, Randall and Tetali. It uses longer history windows and a
rational weight that is constant on all true contours. The lower endpoint is
the published strong spatial mixing bound of Sinclair, Srivastava,
Štefankovič and Yin. The contour encoding and unweighted positive-vector
method are adapted from Matarener's Apache-2.0
[PR #234942](https://github.com/lefttosolve2/open-math-agents/pull/234942).
The resulting interval is **[2.538, 5.2868]**. The 32-step table has
4,641,331 states and a certified growth bound of 79,173/50,000 with tilt
25/26. The explicit tail check starts at ℓ=34,917,922.

## Which words are counted

Use [Blanca et al., §3.1](https://arxiv.org/html/1611.01115#S3.SS1) and its
notation: the contour separates the connected region R containing the inner
box from its connected exterior C. Each cut edge joins even-in-R to odd-in-C.
Traverse the simple contour counterclockwise, keeping its interior on the
left, and use doubled coordinates. At a midpoint p, let d point from its
even endpoint to p and let t be d rotated counterclockwise by 90 degrees. The
pairing rule gives two choices in the square on the t side of the cut edge:

- Bit 0 joins p to p+t-d, with next outward vector t. The odd corner
  p-d+2t is in C because it is on the next cut edge. The diagonally opposite
  even corner p+d+2t is outside R by the pairing rule and belongs to C by
  adjacency to the odd endpoint in C.
- Bit 1 joins p to p+t+d, with next outward vector -t. The even corner
  p+d+2t is in R because it is on the next cut edge. The odd endpoint stays
  the same.

Assign label 0 to even-in-R or odd-in-C, and label 1 to the other two cases.
By (5), a label-1 site has four label-0 neighbours. Connectedness of R and C,
with R containing the inner box, implies that every label-0 site has a
label-1 neighbour. The enumerator sets the forced corner labels, propagates
both rules, and rejects contradictions. It also rejects repeated midpoints
and `000` or `111`. Those triples would give consecutive turns, excluded by
[Lemma 3.9](https://arxiv.org/html/1611.01115#S3.SS4). Each proper window of
a true contour therefore survives. Normalizing the initial even endpoint
and outward direction preserves the pairing rule and the labels.

## Exact weighted count

An enumerated word of length W+1 gives a directed transition between its
length-W prefix and suffix. For rational s=p/q>0, the edge appending 0 has
weight s and the edge appending 1 has weight 1/s. The integer numerators in
common denominator pq are p² and q². Consecutive bits `00` make a left turn,
`11` make a right turn, and mixed pairs continue straight. A closed simple
counterclockwise polygon makes four net left quarter-turns. Because the
numbers of cyclic `01` and `10` pairs agree, the difference between the
number of 0 and 1 bits is also four. Every true contour's cyclic graph walk
thus has the same weight s⁴, independent of its length.

Let A be the nonnegative weighted adjacency matrix and N its number of
rows. The program constructs an integer v>0 and checks Av≤rv in every row.
Consequently (Aⁿ)ᵢᵢ vᵢ≤(Aⁿv)ᵢ≤rⁿvᵢ, so `trace(Aⁿ)≤N rⁿ`. For any chosen
starting midpoint, a labeled graph walk determines the full contour because
the starting midpoint determines the even-to-odd cut-edge direction. For a
contour of length n=4ℓ enclosing the origin, each coordinate of that midpoint
has absolute value at most 4ℓ in doubled coordinates. Each connector moves
one unit per coordinate, and the coordinate extrema bracket the origin.
Thus there are at most (8ℓ+1)²≤81ℓ² possible starting midpoints. Selecting
one canonical midpoint per contour gives the count bound

```
81 * ell**2 * N * r**(4*ell) / s**4
```

for 4ℓ>W+1. This is a bound on the contours in the Peierls argument, with no
claim about the connective constant of the full taxi-walk class.

## From growth to the threshold

In [Blanca et al., §3.2, equations (8)–(9)](https://arxiv.org/html/1611.01115#S3.SS2),
each fixed contour gives at most four preimages, with each contribution at
most `(1+lambda)**(-ell)`. For upper endpoint U, put `z=r**4/(1+U)<1` and
`C=4*81*N/s**4`. The incoming flow for contours with ℓ≥M is bounded by

```
C * z**M * (M**2/(1-z) + 2*M*z/(1-z)**2 + z*(1+z)/(1-z)**3).
```

Take `B=ceil(1/(1-z))` and `M=b*B`. Bernoulli's inequality gives
`z**(-B) >= 1+B*(1/z-1) >= 2`, so `z**M <= 2**(-b)`. The verifier checks
that the resulting rational bound is less than 1/3. By Lemma 3.3, taking
the inner box radius at least 2M avoids all shorter contours. The flow bound
decreases as the activity increases. The even and odd boundary conditions
therefore give distinct Gibbs measures at all activities at least U, which
implies `lambda_u <= U` for the threshold in the brief. Strong spatial
mixing below 2.538 gives the lower end of the enclosure without a monotonicity
assumption on uniqueness. [Sinclair et al.](https://arxiv.org/abs/1410.2595)

## Reproduction and arithmetic

Run `python3.12 -I run.py` in the project's NumPy sandbox. No external input
or floating-point value is needed. Dense label and visitation arrays are
indexed on 256×256 packed coordinates. Each connector changes both
coordinates by one in magnitude. Corner seeds and all propagation queries
are within ten doubled units per coordinate of a visited midpoint: a forced
1 comes from an assigned 0 with a unique remaining neighbour, and a 0
inferred from a 1 already has its required neighbour and cannot force
another 1. With initial coordinates near (128,128) and at most 62
connectors, the packed coordinates never wrap. The bit encoding and table
index limits are checked before conversion to fixed-width storage.

The rounded integer iteration proposes weights only. Before any row
arithmetic the program bounds the maximum entry so that two scaled terms,
the right-hand product, and the ceiling addition fit signed 64-bit integers.
Only an exact comparison of every row authorizes the output. The final tail
comparison uses Python fractions. Codex (`gpt-6.2-sol`) developed and checked
the extension, with the numerical and exact computations run on compute-01.
