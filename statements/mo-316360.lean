import Mathlib

/-!
# Stabilizers in characteristic p: group of points versus scheme-theoretic stabilizer
Source: https://mathoverflow.net/questions/316360

The asker defines the stabilizer of a point `x` under an algebraic group action in characteristic `p`
as the subgroup scheme `G^x` of `G` given on points by `G^x(E'') = {g ∈ G(E'') | g.x = x}` for fields
`E''`, and asks what else can be meant. The other meaning is the scheme-theoretic stabilizer, the
functor `R ↦ {g ∈ G(R) | g.x = x}` on all `E'`-algebras `R` (the fibre product of the orbit map with `x`).
In characteristic `p` the two differ: this is the group scheme `G^x` may be non-reduced.

Precise claim, for the action of the multiplicative group `G_m` on the affine line by
`t . x = t ^ p * x` over a field `E` of characteristic `p`, and the point `x = 1`:
* on points with values in any field `K` over `E`, the stabilizer is trivial (so the group of field
  points sees nothing, as for the reduced group scheme `{1}`);
* on points with values in the `E`-algebra `E[ε]/(ε^p)` the stabilizer is nontrivial
  (this is the infinitesimal group scheme `μ_p`).
Here `stab R x` is the set of `t ∈ Rˣ` with `t . x = x`.
-/

namespace OMA.S_mo_316360

/-- Stabilizer of `x : R` for the action `t . x = t ^ p * x` of `Rˣ` on `R`. -/
def stab (p : ℕ) (R : Type) [CommRing R] (x : R) : Set Rˣ :=
  {t | (t : R) ^ p * x = x}

theorem main : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p],
    (∀ (K : Type) [Field K] [Algebra E K], stab p K 1 = {1}) ∧
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra E R), ∃ t ∈ stab p R 1, t ≠ 1 := by
  sorry

end OMA.S_mo_316360
