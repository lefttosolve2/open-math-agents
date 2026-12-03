import OMAStatements.S_mo_90460
import Mathlib

/-!
Disproof of MathOverflow 90460 as stated: for every nonempty measurable space both properties
fail.

Fix a point `x` and let `δ` be the Dirac mass at `x`. For measurable `U`, `δ(U)` is `0` or `1`.
- *Not separating.* `e_U(δ · δ) = δ(U)² = δ(U) = e_U(δ)` for every `U`. But `δ · δ ≠ δ` in
  `O(X)`: the ring homomorphism `ψ` extending `μ ↦ 2 μ(X)` sends them to `4` and `2`.
- *Not surjective.* `ψ` is a ring homomorphism `O(X) → ℝ` with `ψ(δ) = 2`, while every `e_U` has
  `e_U(δ) ∈ {0, 1}`.
-/

open OMA.S_mo_90460
open MeasureTheory
open Classical

namespace OMA.P90460

variable {X : Type} [MeasurableSpace X]

/-- The Dirac mass at `x` as a signed measure. -/
noncomputable def δ (x : X) : SignedMeasure X := (Measure.dirac x).toSignedMeasure

lemma δ_apply (x : X) {U : Set X} (hU : MeasurableSet U) :
    δ x U = if x ∈ U then 1 else 0 := by
  unfold δ
  rw [Measure.toSignedMeasure_apply_measurable hU, measureReal_def, Measure.dirac_apply' x hU]
  by_cases h : x ∈ U <;> simp [h]

lemma e_ι (U : {U : Set X // MeasurableSet U}) (μ : SignedMeasure X) :
    e X U (SymmetricAlgebra.ι ℝ _ μ) = μ U.1 := by
  simp [e, SymmetricAlgebra.lift_ι_apply, evalLin]

/-- The ring homomorphism extending `μ ↦ 2 μ(X)`. -/
noncomputable def ψ (X : Type) [MeasurableSpace X] : O X →+* ℝ :=
  (SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)).toRingHom

lemma ψ_ι (μ : SignedMeasure X) : ψ X (SymmetricAlgebra.ι ℝ _ μ) = 2 * μ Set.univ := by
  simp [ψ, SymmetricAlgebra.lift_ι_apply, evalLin]

end OMA.P90460

open OMA.P90460 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  rintro ⟨X, mX, ⟨x⟩, hs | hsep⟩
  · obtain ⟨U, hU⟩ := hs (ψ X)
    have h1 := congrArg (fun φ : O X →+* ℝ => φ (SymmetricAlgebra.ι ℝ _ (δ x))) hU
    simp only [e_ι, ψ_ι, δ_apply x U.2, δ_apply x MeasurableSet.univ, Set.mem_univ,
      if_true] at h1
    split_ifs at h1 <;> norm_num at h1
  · have hpq := hsep (SymmetricAlgebra.ι ℝ _ (δ x) * SymmetricAlgebra.ι ℝ _ (δ x))
      (SymmetricAlgebra.ι ℝ _ (δ x)) (fun U => by
        rw [map_mul, e_ι, δ_apply x U.2]
        split_ifs <;> norm_num)
    have h2 := congrArg (ψ X) hpq
    rw [map_mul, ψ_ι, δ_apply x MeasurableSet.univ] at h2
    simp only [Set.mem_univ, if_true] at h2
    norm_num at h2
