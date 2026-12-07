import OMAStatements.S_mo_264852

/-
Schur-complement invertibility via the common null space of the original blocks.
Source question: https://mathoverflow.net/questions/264852
Known criterion: Benzi, Golub and Liesen, Acta Numerica (2005), section 3.2.
Statement proposal: @harryxo, upstream PR115742. Statement credit retained.
Proof and general finite-index supporting lemmas: janusnode, with Codex.
Mathlib supplies the positive-semidefinite quadratic-form and invertibility facts.
-/
namespace Schur264852

open Matrix

variable {n : Type*} [Fintype n]

lemma quadratic_zero_iff_mulVec_zero {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 ↔ A *ᵥ x = 0 := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_zero_iff x

lemma posDef_of_posSemidef_isUnit [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hU : IsUnit A) : A.PosDef :=
  hA.posDef_iff_isUnit.mpr hU

end Schur264852

open Matrix

namespace Schur264852

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The quadratic form of a rectangular positive sandwich. -/
theorem sandwich_quadratic (B : Matrix n m ℝ) (D : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((B * D * Bᵀ) *ᵥ x) =
      (Bᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Bᵀ *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- The null space of a positive-semidefinite sum with a strictly positive
middle factor is the intersection of two ordinary linear null spaces. -/
theorem sum_sandwich_mulVec_zero_iff {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.PosSemidef) (hD : D.PosDef) (B : Matrix n m ℝ) (x : n → ℝ) :
    (A + B * D * Bᵀ) *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ Bᵀ *ᵥ x = 0 := by
  classical
  constructor
  · intro hx
    have hq : x ⬝ᵥ ((A + B * D * Bᵀ) *ᵥ x) = 0 := by
      rw [hx, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, sandwich_quadratic] at hq
    have hqa : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa using hA.dotProduct_mulVec_nonneg x
    have hqd : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Bᵀ *ᵥ x)) := by
      simpa using hD.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ x)
    have hqa0 : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
    have hqd0 : (Bᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Bᵀ *ᵥ x)) = 0 := by linarith
    refine ⟨(quadratic_zero_iff_mulVec_zero hA x).mp hqa0, ?_⟩
    apply Matrix.mulVec_injective_iff_isUnit.mpr hD.isUnit
    have hz := (quadratic_zero_iff_mulVec_zero hD.posSemidef (Bᵀ *ᵥ x)).mp hqd0
    simpa using hz
  · rintro ⟨hax, hbx⟩
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hax, hbx,
      Matrix.mulVec_zero, add_zero]

/-- A positive sandwich repairs precisely the null directions of `A` detected
by the transpose of `B`. This condition does not require computing an inverse. -/
theorem schur_isUnit_iff_injective [DecidableEq n]
    {A : Matrix n n ℝ} {D : Matrix m m ℝ}
    (hA : A.PosSemidef) (hD : D.PosDef) (B : Matrix n m ℝ) :
    IsUnit (A + B * D * Bᵀ) ↔
      Function.Injective (fun x : n → ℝ => (A *ᵥ x, Bᵀ *ᵥ x)) := by
  classical
  constructor
  · intro hU x y hxy
    apply Matrix.mulVec_injective_iff_isUnit.mpr hU
    have ha := congrArg Prod.fst hxy
    have hb := congrArg Prod.snd hxy
    simp only at ha hb
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [ha, hb]
  · intro hinj
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have hzero : (A + B * D * Bᵀ) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    obtain ⟨ha, hb⟩ := (sum_sandwich_mulVec_zero_iff hA hD B (x - y)).mp hzero
    rw [Matrix.mulVec_sub, sub_eq_zero] at ha hb
    exact hinj (Prod.ext ha hb)

end Schur264852

namespace Schur264852

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible positive semidefinite pivot has a positive definite inverse. -/
theorem inverse_posDef_of_posSemidef_isUnit {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hU : IsUnit C) : C⁻¹.PosDef := by
  exact hC.inv.posDef_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hU)

end Schur264852

namespace Schur264852

open Matrix

/-- Exact Schur-complement criterion on arbitrary finite real index types. -/
theorem schur_inverse_isUnit_iff_injective
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {C : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hU : IsUnit C)
    (B : Matrix ι κ ℝ) :
    IsUnit (A + B * C⁻¹ * Bᵀ) ↔
      Function.Injective (fun x : ι → ℝ => (A *ᵥ x, Bᵀ *ᵥ x)) := by
  exact schur_isUnit_iff_injective hA (inverse_posDef_of_posSemidef_isUnit hC hU) B

end Schur264852

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hU
  exact Schur264852.schur_inverse_isUnit_iff_injective hA hC hU B
