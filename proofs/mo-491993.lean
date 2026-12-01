import OMAStatements.S_mo_491993
import Mathlib

open scoped Matrix.Norms.L2Operator
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def J : M := !![0,1;1,0]
private def P : M := !![1,0;0,0]
private lemma JJ : J * J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]
private lemma sJ : star J = J := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.star_apply]
private lemma nJ : ‖J‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := J)
  rw [sJ, JJ, norm_one] at h
  nlinarith [norm_nonneg J]
private lemma Jleft (a : M) : ‖J * a‖ = ‖a‖ := by
  have f (x : M) : ‖J * x‖ ≤ ‖x‖ := by simpa [nJ] using norm_mul_le J x
  exact le_antisymm (f a) (by simpa [← mul_assoc, JJ] using f (J * a))
private lemma Jright (a : M) : ‖a * J‖ = ‖a‖ := by
  have f (x : M) : ‖x * J‖ ≤ ‖x‖ := by simpa [nJ] using norm_mul_le x J
  exact le_antisymm (f a) (by simpa [mul_assoc, JJ] using f (a * J))
private def twist (a : M) := J * star a * J
private def twisted : StarRing M where
  star := twist
  star_involutive a := by simp [twist, sJ, mul_assoc, ← mul_assoc J J, JJ]
  star_mul a b := by simp [twist, mul_assoc, ← mul_assoc J J, JJ]
  star_add a b := by simp [twist, mul_add, add_mul]

private lemma twistCondition (a : M) : ∃ b c : M, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ twist b * a * c = twist c * twist a * b ∧ ‖twist b * a * c‖ = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨1, 1, norm_one, norm_one, by simp [ha, twist], by simp [ha]⟩
  let r : ℝ := ‖a‖⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg a)
  have hn : r * ‖a‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)
  refine ⟨r • (J * a), 1, ?_, norm_one, ?_, ?_⟩
  · simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, Jleft] using hn
  · simp [twist, sJ, mul_assoc, ← mul_assoc J J, JJ]
  · simp [twist, sJ, mul_assoc, JJ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, Jleft, CStarRing.norm_star_mul_self, ← mul_assoc r, hn]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491993.main) := by
  intro h
  have hs (r : ℂ) (x : M) : twist (r • x) = star r • twist x := by simp [twist]
  have hnorm (x : M) : ‖twist x‖ ≤ ‖x‖ := by simp [twist, Jright, Jleft]
  have sP : star P = P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.star_apply]
  have hp : twist P * P = 0 := by
    rw [twist, sP]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hn : P ≠ 0 := by intro e; simpa [P] using congrFun (congrFun e 0) 0
  have e := @h M inferInstance inferInstance inferInstance inferInstance inferInstance twisted
    (@StarModule.mk ℂ M inferInstance ⟨twist⟩ inferInstance hs)
    (@NormedStarGroup.mk M inferInstance (@StarRing.toStarAddMonoid M _ twisted) hnorm) twistCondition P
  change ‖twist P * P‖ = ‖P‖ ^ 2 at e
  rw [hp, norm_zero] at e
  nlinarith [norm_pos_iff.mpr hn]
