# A lower bound of 4.93261 for fixed polyhex growth

The program proves that the growth constant λ of connected triangular-lattice site sets counted up to translation satisfies λ ≥ 493261/100000. It uses the 46 published fixed-polyhex counts, an exact decomposition at column boundaries, and an injection that produces additional indecomposable pieces of larger area. The upper endpoint 5.91 is the published bound rounded outward as permitted in the brief. [Problem and contract](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals)

## Decomposition across adjacent columns

Use lattice steps ±(1,0), ±(1,1), ±(0,1). Every occupied column of a connected animal between its leftmost and rightmost columns is nonempty. At the boundary between columns i and i+1, let L be the largest height in column i and R the smallest height in column i+1. Cut whenever R−L is 0 or 1.

Both halves of a cut are connected. For R=L+1 the only crossing edge joins the two extremal sites. For R=L, every left endpoint of a crossing edge has height L−1 or L, and every right endpoint has height L or L+1. On each side the crossing endpoints therefore form a connected set (the height-L endpoints exist and are adjacent across the cut). In a path between two sites on the same side, replace each excursion across the cut by a path between its crossing endpoints on that side. Cutting leaves every other boundary's two columns intact, so cutting successively at all marked boundaries gives connected pieces with no cuts. Call their number at area n A(n).

Conversely, take any such piece followed by any nonempty animal and move the latter's first column immediately to the right of the former's last column. Place its lowest site at height L or L+1. Both translations connect the animals and preserve their internal boundaries. The first cut in the result recovers the two inputs up to translation and its gap recovers the choice. Thus, writing H(n) for the number of all fixed animals,
    
    H(n) = A(n) + 2 Σ_{1 ≤ i < n} A(i) H(n−i).

This determines A(1) through A(46) exactly. The two-choice recurrence has appeared in an earlier contribution. The following injection supplies a lower bound on its omitted tail. [Earlier certificate](https://github.com/lefttosolve2/open-math-agents/pull/218526) · [Published counts, OEIS A001207](https://oeis.org/A001207/b001207.txt)

## A shared-column injection for the tail

Take two pieces U and V of areas m and n. Place the lexicographically smallest site of V one vertical step above the lexicographically largest site of U, comparing column first and height second. The two boundary columns now coincide. Their sites are disjoint, and the two extremal sites are adjacent.

Every boundary remains uncut. At the boundary entering the shared column from the left, its minimum height still comes from U, so the old gap is unchanged. At the boundary leaving the shared column on the right, its maximum height still comes from V, so that gap is unchanged too. All other boundaries are untouched. This argument includes pieces consisting of a single column. The first m sites in lexicographic order recover U, and the rest recover V, proving injectivity for each fixed pair of sizes. Hence A(m+n) ≥ A(m)A(n).

The program sets b(n)=A(n) through n=46. For n=47 through 320 it takes the maximum of b(i)b(n−i) over i=1,…,46. Induction gives b(n) ≤ A(n). Taking the maximum avoids counting an image twice across different split sizes.

## From the coefficients to the bound

Let H(x) and A(x) be the ordinary generating functions, both without constant terms. If x is positive and strictly inside the convergence radius of H, then A(x) ≤ H(x) is finite. Summing the decomposition gives H(x)=A(x)+2A(x)H(x), so 2A(x)=2H(x)/(1+2H(x))<1. At x=100000/493261 the verifier proves that twice the truncated sum of b(n)x^n exceeds 1. This forces the convergence radius of H to be at most x. Its reciprocal is λ.

All arithmetic in the certificate uses arbitrary-precision integers, including the polynomial comparison after clearing denominators. As a cross-check the program generates all animals up to area eight, counting rotations and reflections separately whenever they differ up to translation. It compares their cut-free counts with the recurrence and tests injectivity and cut preservation for every pair of pieces of sizes at most four. The higher input counts come from the published table. [Vöge and Guttmann, *On the number of hexagonal polyominoes*](https://doi.org/10.1016/S0304-3975(03)00229-9)
