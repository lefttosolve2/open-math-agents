import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3.H2

/-!
# Degree stratification and `ℚ`-isomorphism extraction for the `2^n`-Selmer corank upper bound

The target step `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H2` asks that for every
elliptic curve `E` over a number field `K` and meromorphic continuation `L` of `L(E/K, s)`,
there exists `a : ℕ` with `meromorphicOrderAt L 1 = a` and eventual Selmer-growth upper bound
`#Sel_{2^(n+1)}(E/K) ≤ 2 ^ a * #Sel_{2^n}(E/K)`.

Inside this reduction we prove unconditionally:
1. **Strict positivity of `[K : ℚ]`** (`finrank_ge_one`): `1 ≤ Module.finrank ℚ K`.
2. **Canonical `ℚ`-algebra isomorphism in degree 1** (`equiv_rat_of_finrank_eq_one`): whenever
   `Module.finrank ℚ K = 1`, `Algebra.ofId ℚ K` is bijective, yielding `Nonempty (K ≃ₐ[ℚ] ℚ)`.

This stratifies the `2^n`-Selmer corank upper bound cleanly by number-field degree `[K : ℚ]`:
- `H1`: Degree 1 (`[K : ℚ] = 1`, `K ≃ₐ[ℚ] ℚ`, where analytic rank `≤ 1` is known via
  Gross–Zagier 1986 and Kolyvagin 1988).
- `H2`: Degree 2 (quadratic number fields).
- `H3`: Degree `≥ 3` (higher-degree number fields).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

/-- Degree-1 `2^n`-Selmer corank upper bound (`[K : ℚ] = 1`, `K ≃ₐ[ℚ] ℚ`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 1 → Nonempty (K ≃ₐ[ℚ] ℚ) →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
      let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
        ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
      let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
        (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
      let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
        ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
          ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
      let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
        (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
          ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
      ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
        ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

/-- Degree-2 `2^n`-Selmer corank upper bound (quadratic number fields). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
      let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
        ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
      let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
        (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
      let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
        ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
          ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
      let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
        (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
          ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
      ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
        ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

/-- Higher-degree (`[K : ℚ] ≥ 3`) `2^n`-Selmer corank upper bound. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
      let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
        ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
      let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
        (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
      let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
        ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
          ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
      let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
        (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
          ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
      ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
        ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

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
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hge1 : 1 ≤ Module.finrank ℚ K := finrank_ge_one K
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K hd1 (equiv_rat_of_finrank_eq_one K hd1) E L hL
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K hd2 E L hL
    · exact h3 K (by omega) E L hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1
