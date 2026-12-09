import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H1

/-!
# Degree stratification and `ℚ`-isomorphism extraction for Hasse–Weil meromorphic continuation

The target step `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H1` asks for a
meromorphic continuation `L : ℂ → ℂ` of the Hasse–Weil L-function for every elliptic curve `E`
over a number field `K`.

Inside this reduction we prove unconditionally:
1. **Strict positivity of `[K : ℚ]`** (`finrank_ge_one`): `1 ≤ Module.finrank ℚ K` for every
   number field `K`.
2. **Canonical `ℚ`-algebra isomorphism in degree 1** (`equiv_rat_of_finrank_eq_one`): whenever
   `Module.finrank ℚ K = 1`, `Algebra.ofId ℚ K` is bijective (by `RingHom.injective` and
   `LinearMap.injective_iff_surjective_of_finrank_eq_finrank`), yielding `Nonempty (K ≃ₐ[ℚ] ℚ)`.

This stratifies the Hasse–Weil conjecture cleanly by number-field degree `[K : ℚ]`:
- `H1`: Degree 1 (`K ≃ₐ[ℚ] ℚ`, known by Wiles 1995 / Breuil–Conrad–Diamond–Taylor 2001).
- `H2`: Degree 2 (quadratic fields, where the real quadratic case is known by
  Freitas–Le Hung–Siksek 2015).
- `H3`: Degree `≥ 3` (higher-degree number fields).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine NumberField

/-- Degree-1 Hasse–Weil meromorphic continuation (`[K : ℚ] = 1`, `K ≃ₐ[ℚ] ℚ`; known via Wiles–BCDT). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 1 → Nonempty (K ≃ₐ[ℚ] ℚ) →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Degree-2 Hasse–Weil meromorphic continuation (elliptic curves over quadratic number fields). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Higher-degree (`[K : ℚ] ≥ 3`) Hasse–Weil meromorphic continuation. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

section Proof

private lemma finrank_ge_one (K : Type) [Field K] [NumberField K] :
    1 ≤ Module.finrank ℚ K := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma equiv_rat_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : Nonempty (K ≃ₐ[ℚ] ℚ) := by
  let f : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ K := by
    rw [Module.finrank_self, h1]
  have hinj : Function.Injective f.toLinearMap := RingHom.injective f.toRingHom
  have hsurj : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end Proof

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hge1 : 1 ≤ Module.finrank ℚ K := finrank_ge_one K
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K hd1 (equiv_rat_of_finrank_eq_one K hd1) E
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K hd2 E
    · exact h3 K (by omega) E

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1
