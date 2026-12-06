import Mathlib

/-!
# Behavior of irreducible holomorphic germs near the origin

Source: https://mathoverflow.net/questions/75581

In Huybrechts's *Complex Geometry, An Introduction*, Proposition 1.1.35 claims that
if `f` is an irreducible holomorphic germ in `𝒪_{ℂ^n, 0}` at the origin of `ℂ^n`,
then for any `z` sufficiently close to the origin the holomorphic germ induced by `f`
in the local ring `𝒪_{ℂ^n, z}` is irreducible.

This file formalizes the ring of holomorphic germs `𝒪_{ℂ^n, z}` as a subring of
`Filter.Germ (𝓝 z) ℂ` and states Huybrechts's claimed persistence of irreducibility
at nearby points of the zero locus `f z = 0`.
-/

open scoped Topology

namespace OMA.S_mo_75581

/-- Predicate on a germ at `z : Fin n → ℂ` asserting that it has a representative
analytic at `z`. -/
def isHolomorphicGerm (n : ℕ) (z : Fin n → ℂ) (γ : Filter.Germ (𝓝 z) ℂ) : Prop :=
  Filter.Germ.liftOn γ (fun f => AnalyticAt ℂ f z)
    (fun _ _ h => propext (analyticAt_congr h))

/-- The local ring `𝒪_{ℂ^n, z}` of germs of holomorphic functions at `z : Fin n → ℂ`. -/
def HolomorphicGerm (n : ℕ) (z : Fin n → ℂ) : Subring (Filter.Germ (𝓝 z) ℂ) where
  carrier := { γ | isHolomorphicGerm n z γ }
  mul_mem' {a b} := Filter.Germ.inductionOn₂ a b fun f g hf hg => by
    change isHolomorphicGerm n z (↑f * ↑g)
    rw [← Filter.Germ.coe_mul]
    exact hf.mul hg
  one_mem' := by
    change isHolomorphicGerm n z (1 : Filter.Germ (𝓝 z) ℂ)
    rw [← Filter.Germ.coe_one]
    exact analyticAt_const
  add_mem' {a b} := Filter.Germ.inductionOn₂ a b fun f g hf hg => by
    change isHolomorphicGerm n z (↑f + ↑g)
    change AnalyticAt ℂ (fun x => f x + g x) z
    exact hf.add hg
  zero_mem' := by
    change isHolomorphicGerm n z (0 : Filter.Germ (𝓝 z) ℂ)
    change AnalyticAt ℂ (fun _ => (0 : ℂ)) z
    exact analyticAt_const
  neg_mem' {a} := Filter.Germ.inductionOn a fun f hf => by
    change isHolomorphicGerm n z (-↑f)
    change AnalyticAt ℂ (fun x => -f x) z
    exact hf.neg

/-- The holomorphic germ in `𝒪_{ℂ^n, z}` induced by a function analytic at `z`. -/
noncomputable def mkGerm {n : ℕ} (z : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f z) :
    HolomorphicGerm n z :=
  ⟨(f : Filter.Germ (𝓝 z) ℂ), hf⟩

/-- Claim of Huybrechts's Proposition 1.1.35: for every `n ≥ 1`, if `f` is holomorphic
on an open neighborhood `U` of `0 ∈ ℂ^n` and its germ `[f]_0 ∈ 𝒪_{ℂ^n, 0}` is irreducible,
then for all `z ∈ U` sufficiently close to `0` with `f z = 0`, the induced germ
`[f]_z ∈ 𝒪_{ℂ^n, z}` is irreducible. -/
theorem main :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (U : Set (Fin n → ℂ)) (_hU : IsOpen U)
      (h0 : (0 : Fin n → ℂ) ∈ U) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U),
      Irreducible (mkGerm 0 f (hf 0 h0)) →
      ∃ r : ℝ, 0 < r ∧
        ∀ z, (hz : z ∈ U) → dist z 0 < r → f z = 0 →
          Irreducible (mkGerm z f (hf z hz)) := by
  sorry

end OMA.S_mo_75581
