import OMAStatements.S_mo_365760
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Action

-- Problem: the Sanov subgroup of SL(2, ℤ) is free (MathOverflow 365760)
-- Upstream: statements/mo-365760.lean (declaration OMA.S_mo_365760.main)
-- Ping-pong (FreeGroup.injective_lift_of_ping_pong) on the nonzero vectors of ℤ^2.

namespace OMA.P365760

open OMA.S_mo_365760

/-- `|y| < |x|`. -/
def domX (x y : ℤ) : Prop := (y < x ∧ -y < x) ∨ (y < -x ∧ -y < -x)

/-- `x y ≥ 0`. -/
def same (x y : ℤ) : Prop := (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)

theorem L1 (x y : ℤ) (h : ¬ ((domX x y ∧ ¬ same x y) ∨ x = -y)) :
    domX (x + 2 * y) y ∧ same (x + 2 * y) y := by
  unfold domX same at *; omega

theorem L2 (x y : ℤ) (h0 : ¬ (x = 0 ∧ y = 0)) (h : ¬ (domX x y ∧ same x y)) :
    (domX (x - 2 * y) y ∧ ¬ same (x - 2 * y) y) ∨ x - 2 * y = -y := by
  unfold domX same at *; omega

theorem L3 (x y : ℤ) (h : ¬ (domX y x ∧ ¬ same x y)) :
    (domX (y + 2 * x) x ∧ same x (y + 2 * x)) ∨ x = y + 2 * x := by
  unfold domX same at *; omega

theorem L4 (x y : ℤ) (h0 : ¬ (x = 0 ∧ y = 0)) (h : ¬ ((domX y x ∧ same x y) ∨ x = y)) :
    domX (y - 2 * x) x ∧ ¬ same x (y - 2 * x) := by
  unfold domX same at *; omega

/-- The nonzero vectors, an invariant subset. -/
def S : SubMulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (Fin 2 → ℤ) where
  carrier := {v | v ≠ 0}
  smul_mem' g v hv := by
    intro h
    apply hv
    have : g⁻¹ • (g • v) = v := inv_smul_smul g v
    rw [← this, show g • v = 0 from h, smul_zero]

theorem ne0 (v : S) : ¬ (v.1 0 = 0 ∧ v.1 1 = 0) := by
  rintro ⟨h0, h1⟩
  apply v.2
  ext i; fin_cases i <;> simp [h0, h1]

def X : Fin 2 → Set S :=
  ![{v | domX (v.1 0) (v.1 1) ∧ same (v.1 0) (v.1 1)},
    {v | (domX (v.1 1) (v.1 0) ∧ same (v.1 0) (v.1 1)) ∨ v.1 0 = v.1 1}]

def Y : Fin 2 → Set S :=
  ![{v | (domX (v.1 0) (v.1 1) ∧ ¬ same (v.1 0) (v.1 1)) ∨ v.1 0 = -v.1 1},
    {v | domX (v.1 1) (v.1 0) ∧ ¬ same (v.1 0) (v.1 1)}]

theorem coordA (v : S) : (A • v).1 0 = v.1 0 + 2 * v.1 1 ∧ (A • v).1 1 = v.1 1 := by
  rw [SubMulAction.val_smul, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem coordAi (v : S) : (A⁻¹ • v).1 0 = v.1 0 - 2 * v.1 1 ∧ (A⁻¹ • v).1 1 = v.1 1 := by
  rw [SubMulAction.val_smul, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem coordB (v : S) : (B • v).1 0 = v.1 0 ∧ (B • v).1 1 = v.1 1 + 2 * v.1 0 := by
  rw [SubMulAction.val_smul, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem coordBi (v : S) : (B⁻¹ • v).1 0 = v.1 0 ∧ (B⁻¹ • v).1 1 = v.1 1 - 2 * v.1 0 := by
  rw [SubMulAction.val_smul, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

end OMA.P365760

open OMA.P365760 OMA.S_mo_365760 in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  apply FreeGroup.injective_lift_of_ping_pong (α := S) ![A, B] X Y
  · intro i
    fin_cases i
    · refine ⟨⟨![1, 0], fun h => by have := congrFun h 0; simp at this⟩, ?_⟩
      simp [X, domX, same]
    · refine ⟨⟨![0, 1], fun h => by have := congrFun h 1; simp at this⟩, ?_⟩
      simp [X, domX, same]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      · rw [Function.onFun, Set.disjoint_left]
        intro v h1 h2
        have := ne0 v
        simp [X, domX, same] at h1 h2
        omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      · rw [Function.onFun, Set.disjoint_left]
        intro v h1 h2
        have := ne0 v
        simp [Y, domX, same] at h1 h2
        omega
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · rw [Set.disjoint_left]
        intro v h1 h2
        have := ne0 v
        simp [X, Y, domX, same] at h1 h2
        omega
  · intro i
    fin_cases i
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨e0, e1⟩ := coordA v
      have := L1 (v.1 0) (v.1 1) hv
      show domX ((A • v).1 0) ((A • v).1 1) ∧ same ((A • v).1 0) ((A • v).1 1)
      rw [e0, e1]; exact this
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨e0, e1⟩ := coordB v
      have := L3 (v.1 0) (v.1 1) hv
      show (domX ((B • v).1 1) ((B • v).1 0) ∧ same ((B • v).1 0) ((B • v).1 1)) ∨
        (B • v).1 0 = (B • v).1 1
      rw [e0, e1]; exact this
  · intro i
    fin_cases i
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨e0, e1⟩ := coordAi v
      have := L2 (v.1 0) (v.1 1) (ne0 v) hv
      show (domX ((A⁻¹ • v).1 0) ((A⁻¹ • v).1 1) ∧ ¬ same ((A⁻¹ • v).1 0) ((A⁻¹ • v).1 1)) ∨
        (A⁻¹ • v).1 0 = -(A⁻¹ • v).1 1
      rw [e0, e1]; exact this
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨e0, e1⟩ := coordBi v
      have := L4 (v.1 0) (v.1 1) (ne0 v) hv
      show domX ((B⁻¹ • v).1 1) ((B⁻¹ • v).1 0) ∧ ¬ same ((B⁻¹ • v).1 0) ((B⁻¹ • v).1 1)
      rw [e0, e1]; exact this
