import Mathlib

/-!
# A weaker version of Randell Isotopy Theorem

Source: https://mathoverflow.net/questions/206289
Credit: @SirMacke

The "desired statement" of the source: given a continuous one-parameter family of arrangements
`𝒜_t` in `ℂ^d` with constant lattice of intersection, then for any times `t₁` and `t₂` the
complement manifolds `M(𝒜_{t₁})` and `M(𝒜_{t₂})` have the same homotopy type.

Conventions (as in Randell, "Lattice-isotopic arrangements are topologically isomorphic",
Proc. AMS 107 (1989), which the source cites):
* an arrangement is a finite family of affine complex hyperplanes `H_i = {z | α_i(z) = 0}` in `ℂ^d`,
  where `α_i(z) = ∑_j a_{ij} z_j - b_i` with `(a_{i1}, …, a_{id}) ≠ 0`;
* a one-parameter family is given by coefficients `a_i(t)`, `b_i(t)` depending on `t ∈ [0,1]`;
  the source relaxes Randell's smoothness to continuity of these coefficients;
* "constant lattice of intersection": the intersection poset `L(𝒜_t)` (the nonempty intersections
  `X_S(t) = ⋂_{i ∈ S} H_i(t)`, `S ⊆ {1,…,N}`, ordered by inclusion, each labelled by the
  subfamily `S`) does not depend on `t`. Since `X_S ⊆ X_T` iff `X_S ⊆ H_j` for every `j ∈ T`,
  this is exactly: for every `S` and `j`, whether `X_S(t)` is nonempty and whether
  `X_S(t) ⊆ H_j(t)` do not depend on `t`;
* the complement is `M(𝒜_t) = ℂ^d \ ⋃_i H_i(t)` with the subspace topology, and "same homotopy
  type" is the existence of a homotopy equivalence.
-/

namespace OMA.S_mo_206289

open unitInterval

/-- The intersection `X_S(t) = ⋂_{i ∈ S} H_i(t)` of the hyperplanes indexed by `S`, where
`H_i(t) = {z | ∑_j a i t j * z j = b i t}`. For `S = ∅` this is all of `ℂ^d`. -/
def flat {d N : ℕ} (a : Fin N → I → Fin d → ℂ) (b : Fin N → I → ℂ) (t : I)
    (S : Finset (Fin N)) : Set (Fin d → ℂ) :=
  {z | ∀ i ∈ S, ∑ j, a i t j * z j = b i t}

/-- The complement `M(𝒜_t) = ℂ^d \ ⋃_i H_i(t)` of the arrangement at time `t`. -/
def complement {d N : ℕ} (a : Fin N → I → Fin d → ℂ) (b : Fin N → I → ℂ) (t : I) :
    Set (Fin d → ℂ) :=
  {z | ∀ i, ∑ j, a i t j * z j ≠ b i t}

theorem main : ∀ (d N : ℕ) (a : Fin N → I → Fin d → ℂ) (b : Fin N → I → ℂ),
    -- a continuous one-parameter family
    (∀ i, Continuous (a i)) → (∀ i, Continuous (b i)) →
    -- of arrangements of (affine) hyperplanes
    (∀ i t, a i t ≠ 0) →
    -- with constant lattice of intersection
    (∀ (S : Finset (Fin N)) (t t' : I),
      ((flat a b t S).Nonempty ↔ (flat a b t' S).Nonempty) ∧
      ∀ j, (flat a b t S ⊆ flat a b t {j} ↔ flat a b t' S ⊆ flat a b t' {j})) →
    -- the complements at any two times have the same homotopy type
    ∀ t₁ t₂ : I, Nonempty (ContinuousMap.HomotopyEquiv (complement a b t₁) (complement a b t₂)) := by
  sorry

end OMA.S_mo_206289
