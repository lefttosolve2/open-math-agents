# Pyrochlore spin-1/2 Heisenberg antiferromagnet: certified upper bound e₀ ≤ −0.4737

Problem: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet

`run.py` prints `{"interval": ["-3/4", "<upper>"]}`, with the upper end ≈ −0.473750. `claim.json` claims [−3/4, −0.4737].

* **Upper end (new).** It is the exactly evaluated energy per site of an explicit product state, built from clusters of four hexagons. The best proved upper bound listed in the brief is −(2+√13)/12 ≈ −0.46713, from bare hexagon singlets. This improves it by 6.6·10⁻³.
* **Lower end.** It is the elementary −3/4 of the statement, not recomputed.

Run time: about 2.5 minutes on one core. Peak memory: about 850 MB. The program uses only NumPy and the standard library.

## Geometry (exact integer arithmetic, checked by `run.py`)

All coordinates are multiplied by 4, so every coordinate is an integer.

* The fcc lattice is F = {v ∈ (2ℤ)³ : (v₁+v₂+v₃)/2 even}.
* Pyrochlore sites are R + b with R ∈ F and b ∈ {(0,0,0), (0,1,1), (1,0,1), (1,1,0)}.
* Nearest neighbours are at squared distance 2.
* The supercell lattice Λ is spanned by (0,4,4), (6,0,6) and (6,4,2). It is a sublattice of F of index |det|/16 = 12, so a fundamental domain contains 48 sites.

**C0 and C1.** These are two 24-site clusters. Each is a chain of four hexagons of a hard-hexagon covering. A hexagon is a 6-site ring of the lattice; consecutive hexagons in a chain are joined by 4 bonds. Each cluster has 6·4 + 4·3 = 36 bonds.

**The tiling.** `run.py` verifies, in exact rational arithmetic, that the 48 points of C0 ∪ C1 are pyrochlore sites lying in 48 distinct classes modulo Λ. Since there are exactly 48 classes, the translates {C0 + λ, C1 + λ : λ ∈ Λ} partition the set of all sites. It also checks that every listed site has 6 nearest neighbours.

The covering and the grouping were found by a search: an exact-cover search for hard-hexagon coverings on periodic supercells, then the choice of chains with many connecting bonds. The search is not needed for the proof, only its output.

## The bound

**The state.** For each cluster C (24 sites, bond set E_C), `run.py` builds a vector q_C with integer entries. It lies in the S^z_tot = 0 sector by construction (only those basis states are represented). It is exactly invariant under the global spin flip: `run.py` symmetrises it before rounding and asserts the symmetry.
* For such a vector, ⟨S^x_i⟩ = ⟨S^y_i⟩ = 0 because S^±_i leaves the sector.
* ⟨S^z_i⟩ = 0 because the flip maps S^z_i to −S^z_i.

**Energy of the product state.** Let Ψ be the product of the normalised q_C over all translates. For a bond inside a translate, ⟨Ψ|S_i·S_j|Ψ⟩ is that cluster's expectation. For a bond between two different translates it equals Σ_α ⟨S^α_i⟩⟨S^α_j⟩ = 0. Hence, for any finite region Ω made of whole translates, with open or periodic boundary conditions compatible with Λ:

  E₀(Ω) ≤ ⟨Ψ|H_Ω|Ψ⟩ = (number of fundamental domains in Ω) · (ε(C0) + ε(C1)),

where ε(C) = ⟨q_C|H_C|q_C⟩/⟨q_C|q_C⟩. Dividing by |Ω| = 48 · (number of domains) and letting Ω grow through such regions, which form a van Hove sequence, gives

  e₀ ≤ (ε(C0) + ε(C1)) / 48.

This uses the statement's limit e₀ = lim E₀(Λ)/|Λ|, which exists and does not depend on the van Hove sequence.

**Exact evaluation.** Write 4·S_i·S_j = σ^z_iσ^z_j + 2(S^+_iS^-_j + S^-_iS^+_j). Then ⟨q|4H_C|q⟩ is an integer:
* the diagonal part is Σ_s q_s²(±1);
* the off-diagonal part is Σ 2 q_s q_{s'} over the pairs that the bond flips.

`run.py` computes it, and 4⟨q|q⟩, exactly. The entries are bounded by |q_s| < 2¹⁹, and every partial sum is formed over at most 2²⁰ terms, so it stays below 2⁶³ in int64. Partial sums are converted to Python integers before they are added. ε(C) is therefore an exact Fraction, and the printed upper end is the exact bound rounded up to 7 decimals.

The vectors come from a 70-step Lanczos run in floating point, in the flip-even subspace, using the two-pass method so that the Ritz vector can be rebuilt without storing every Lanczos vector. They are then rounded to integers at scale 2¹⁸. Lanczos and rounding affect only how good the bound is, never whether it holds: any nonzero vector with the two symmetries gives a valid bound.

## Values

| | sites | bonds | ε(C) | per site |
|---|---|---|---|---|
| C0 | 24 | 36 | ≈ −11.36009 | −0.473337 |
| C1 | 24 | 36 | ≈ −11.37996 | −0.474165 |
| total | 48 | | | **−0.473751** |

For comparison, under the same construction:
* one hexagon gives −0.467129, the known bound;
* a pair of hexagons gives −0.471216;
* a chain of three hexagons gives −0.473119.

So larger chains lower the bound slowly. The dressed hard-hexagon variational estimate, −0.489472(8), is not certified and is not reached here.

## What this does and does not show

* It is a certified upper bound e₀ ≤ −0.4737, below the previous proved −0.46713.
* It does not improve the lower end, and it does not decide the nature of the ground state.

Prepared with Claude Code (claude-opus-5-5).
