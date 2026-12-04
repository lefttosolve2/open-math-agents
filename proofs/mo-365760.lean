import OMAStatements.S_mo_365760
import Mathlib

/-- Nonzero integer vectors, acted on by `SL(2, ℤ)`. -/
def OMA.mo365760_V : Type := {v : Fin 2 → ℤ // v ≠ 0}

open Matrix Pointwise in
theorem OMA.mo365760_ne (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mulVec] at this

open Matrix Pointwise in
instance OMA.mo365760_act : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) OMA.mo365760_V where
  smul g v := ⟨(g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1, OMA.mo365760_ne g v.1 v.2⟩
  one_smul v := Subtype.ext (by
    change ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 = v.1
    simp)
  mul_smul g h v := Subtype.ext (by
    change ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 = _
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    rfl)

open Matrix Pointwise in
theorem OMA.mo365760_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : OMA.mo365760_V) :
    (g • v).1 = (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 := rfl

open Matrix Pointwise in
theorem OMA.mo365760_nz (v : OMA.mo365760_V) : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply v.2
  ext i; fin_cases i <;> simp [h.1, h.2]

def OMA.mo365760_X : Fin 2 → Set OMA.mo365760_V := ![
  {v | v.1 1 = 0 ∨ (0 < v.1 1 ∧ v.1 1 ≤ v.1 0) ∨ (v.1 1 < 0 ∧ v.1 0 ≤ v.1 1)},
  {v | (0 < v.1 1 ∧ 0 ≤ v.1 0 ∧ v.1 0 < v.1 1) ∨ (v.1 1 < 0 ∧ v.1 1 < v.1 0 ∧ v.1 0 ≤ 0)}]

def OMA.mo365760_Y : Fin 2 → Set OMA.mo365760_V := ![
  {v | (0 < v.1 1 ∧ v.1 0 < -v.1 1) ∨ (v.1 1 < 0 ∧ -v.1 1 < v.1 0)},
  {v | (0 < v.1 1 ∧ -v.1 1 ≤ v.1 0 ∧ v.1 0 < 0) ∨ (v.1 1 < 0 ∧ 0 < v.1 0 ∧ v.1 0 ≤ -v.1 1)}]

open Matrix Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  have hA : ∀ v : Fin 2 → ℤ, ((OMA.S_mo_365760.A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 = v 0 + 2 * v 1 ∧
      ((OMA.S_mo_365760.A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = v 1 := by
    intro v; simp [OMA.S_mo_365760.A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAi : ∀ v : Fin 2 → ℤ, (((OMA.S_mo_365760.A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 =
      v 0 - 2 * v 1 ∧ (((OMA.S_mo_365760.A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = v 1 := by
    intro v
    rw [Matrix.SpecialLinearGroup.coe_inv]
    simp [OMA.S_mo_365760.A, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hB : ∀ v : Fin 2 → ℤ, ((OMA.S_mo_365760.B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 = v 0 ∧
      ((OMA.S_mo_365760.B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = 2 * v 0 + v 1 := by
    intro v; simp [OMA.S_mo_365760.B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBi : ∀ v : Fin 2 → ℤ, (((OMA.S_mo_365760.B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 =
      v 0 ∧ (((OMA.S_mo_365760.B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = v 1 - 2 * v 0 := by
    intro v
    rw [Matrix.SpecialLinearGroup.coe_inv]
    simp [OMA.S_mo_365760.B, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine FreeGroup.injective_lift_of_ping_pong (α := OMA.mo365760_V) _ OMA.mo365760_X OMA.mo365760_Y
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨⟨![1, 0], by simp⟩, by change _ ∨ _; left; rfl⟩
    · exact ⟨⟨![0, 1], by simp⟩, by change _ ∨ _; left; decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (simp only [Function.onFun]; rw [Set.disjoint_left]; intro v h1 h2; simp [OMA.mo365760_X] at h1 h2; omega)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (simp only [Function.onFun]; rw [Set.disjoint_left]; intro v h1 h2; simp [OMA.mo365760_Y] at h1 h2; omega)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Function.onFun]; rw [Set.disjoint_left]; intro v h1 h2; simp [OMA.mo365760_X, OMA.mo365760_Y] at h1 h2; omega)
  · intro i
    fin_cases i
    · rintro _ ⟨v, hv, rfl⟩
      have hn := OMA.mo365760_nz v
      simp [OMA.mo365760_Y] at hv
      simp only [OMA.mo365760_X, Matrix.cons_val_zero, Set.mem_setOf_eq, OMA.mo365760_smul]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have e0 : (OMA.S_mo_365760.A • v).1 0 = _ := (hA v.1).1
      have e1 : (OMA.S_mo_365760.A • v).1 1 = _ := (hA v.1).2
      simp only [Set.mem_ofPred_eq, e0, e1]
      omega
    · rintro _ ⟨v, hv, rfl⟩
      have hn := OMA.mo365760_nz v
      simp [OMA.mo365760_Y] at hv
      simp only [OMA.mo365760_X, Set.mem_setOf_eq, OMA.mo365760_smul]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have e0 : (OMA.S_mo_365760.B • v).1 0 = _ := (hB v.1).1
      have e1 : (OMA.S_mo_365760.B • v).1 1 = _ := (hB v.1).2
      simp only [Set.mem_ofPred_eq, e0, e1]
      omega
  · intro i
    fin_cases i
    · rintro _ ⟨v, hv, rfl⟩
      have hn := OMA.mo365760_nz v
      simp [OMA.mo365760_X] at hv
      simp only [OMA.mo365760_Y, Set.mem_setOf_eq, OMA.mo365760_smul, Pi.inv_apply]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have e0 : (OMA.S_mo_365760.A⁻¹ • v).1 0 = _ := (hAi v.1).1
      have e1 : (OMA.S_mo_365760.A⁻¹ • v).1 1 = _ := (hAi v.1).2
      simp only [Set.mem_ofPred_eq, e0, e1]
      omega
    · rintro _ ⟨v, hv, rfl⟩
      have hn := OMA.mo365760_nz v
      simp [OMA.mo365760_X] at hv
      simp only [OMA.mo365760_Y, Set.mem_setOf_eq, OMA.mo365760_smul, Pi.inv_apply]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have e0 : (OMA.S_mo_365760.B⁻¹ • v).1 0 = _ := (hBi v.1).1
      have e1 : (OMA.S_mo_365760.B⁻¹ • v).1 1 = _ := (hBi v.1).2
      simp only [Set.mem_ofPred_eq, e0, e1]
      omega
