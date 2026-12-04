import OMAStatements.S_mo_387120

open OMA.S_mo_387120

namespace OMA.P_mo_387120
end OMA.P_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ h1 h2
  have hsym : ∀ x y : F, inner ℝ (M x) y = inner ℝ x (M y) := fun x y => hM x y
  set m := ‖M‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  set Cst : ℝ := 1 / κ + |a| * m ^ 2 + |b| + |c| * m ^ 2 with hCst
  have hCpos : 0 < Cst := by positivity
  refine ⟨K / Cst, by positivity, ?_⟩
  intro h hD
  have hE0 : 0 ≤ energy A C M h := by unfold energy; positivity
  have key : modifiedInner A C M a b c h h ≤ Cst * energy A C M h := by
    have e1 : ‖h‖ ^ 2 ≤ 1 / κ * energy A C M h := by
      have := h2 h hD
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hκ]
      linarith
    have hEdef : energy A C M h = ‖A h‖ ^ 2 + ‖M (M (C h))‖ ^ 2 := rfl
    have hp : ‖A h‖ ^ 2 ≤ energy A C M h := by rw [hEdef]; nlinarith [sq_nonneg ‖M (M (C h))‖]
    have hq : ‖M (M (C h))‖ ^ 2 ≤ energy A C M h := by rw [hEdef]; nlinarith [sq_nonneg ‖A h‖]
    have e2 : a * inner ℝ (M (A h)) (M (A h)) ≤ |a| * m ^ 2 * energy A C M h := by
      rw [real_inner_self_eq_norm_sq]
      have hle : ‖M (A h)‖ ≤ m * ‖A h‖ := M.le_opNorm _
      calc a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
        _ ≤ |a| * (m * ‖A h‖) ^ 2 := by gcongr
        _ = |a| * m ^ 2 * ‖A h‖ ^ 2 := by ring
        _ ≤ |a| * m ^ 2 * energy A C M h :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have e4 : c * inner ℝ (M (M (M (C h)))) (M (M (M (C h)))) ≤ |c| * m ^ 2 * energy A C M h := by
      rw [real_inner_self_eq_norm_sq]
      have hle : ‖M (M (M (C h)))‖ ≤ m * ‖M (M (C h))‖ := M.le_opNorm _
      calc c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
        _ ≤ |c| * (m * ‖M (M (C h))‖) ^ 2 := by gcongr
        _ = |c| * m ^ 2 * ‖M (M (C h))‖ ^ 2 := by ring
        _ ≤ |c| * m ^ 2 * energy A C M h :=
            mul_le_mul_of_nonneg_left hq (by positivity)
    have e3 : -(b * (inner ℝ (M (M (A h))) (C h) + inner ℝ (M (M (A h))) (C h))) ≤
        |b| * energy A C M h := by
      set X : ℝ := inner ℝ (M (M (A h))) (C h) with hX
      have hXle : |X| ≤ ‖A h‖ * ‖M (M (C h))‖ := by
        rw [hX, hsym, hsym]
        exact abs_real_inner_le_norm _ _
      have s1 : -(b * (X + X)) ≤ |b| * (2 * |X|) := by
        have := neg_le_abs (b * (X + X))
        rw [abs_mul] at this
        have e : |X + X| = 2 * |X| := by rw [← two_mul, abs_mul]; simp
        rw [e] at this
        exact this
      have s2 : 2 * |X| ≤ energy A C M h := by
        rw [hEdef]
        nlinarith [sq_nonneg (‖A h‖ - ‖M (M (C h))‖)]
      exact s1.trans (mul_le_mul_of_nonneg_left s2 (abs_nonneg b))
    have hexp : modifiedInner A C M a b c h h = ‖h‖ ^ 2 + a * inner ℝ (M (A h)) (M (A h))
        + -(b * (inner ℝ (M (M (A h))) (C h) + inner ℝ (M (M (A h))) (C h)))
        + c * inner ℝ (M (M (M (C h)))) (M (M (M (C h)))) := by
      unfold modifiedInner
      rw [real_inner_self_eq_norm_sq h]
      ring
    rw [hexp, hCst]
    linarith
  calc K / Cst * modifiedInner A C M a b c h h
      ≤ K / Cst * (Cst * energy A C M h) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = K * energy A C M h := by field_simp
    _ ≤ _ := h1 h hD
