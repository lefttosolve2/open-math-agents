import OMAStatements.S_mo_450720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have hre : ∀ q : Quaternion ℝ, (OMA.S_mo_450720.φ q).re = q.re := fun q => rfl
  have hi : ∀ q : Quaternion ℝ, (OMA.S_mo_450720.φ q).imI = -q.imI := fun q => rfl
  have hj : ∀ q : Quaternion ℝ, (OMA.S_mo_450720.φ q).imJ = q.imJ := fun q => rfl
  have hk : ∀ q : Quaternion ℝ, (OMA.S_mo_450720.φ q).imK = q.imK := fun q => rfl
  have q0 : OMA.S_mo_450720.qi.re = 0 := rfl
  have q1 : OMA.S_mo_450720.qi.imI = 1 := rfl
  have q2 : OMA.S_mo_450720.qi.imJ = 0 := rfl
  have q3 : OMA.S_mo_450720.qi.imK = 0 := rfl
  have o0 : (1 : Quaternion ℝ).re = 1 := rfl
  have o1 : (1 : Quaternion ℝ).imI = 0 := rfl
  have o2 : (1 : Quaternion ℝ).imJ = 0 := rfl
  have o3 : (1 : Quaternion ℝ).imK = 0 := rfl
  have hinv : OMA.S_mo_450720.qi⁻¹ = star OMA.S_mo_450720.qi := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      q0, q1, q2, q3, o0, o1, o2, o3]
  refine ⟨fun p q => ?_, fun r q => ?_, ?_, fun p q => ?_, fun q => ?_, fun q => ?_⟩
  all_goals try rw [hinv]
  all_goals ext <;> simp [hre, hi, hj, hk, q0, q1, q2, q3, Quaternion.re_mul, Quaternion.imI_mul,
    o0, o1, o2, o3, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    first | ring1 | rfl | (show -(0:ℝ) = (0:ℝ); simp) | (show (0:ℝ) = -(0:ℝ); simp)
