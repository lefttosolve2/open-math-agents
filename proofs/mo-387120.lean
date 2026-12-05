import OMAStatements.S_mo_387120
open OMA.S_mo_387120
open scoped InnerProductSpace
namespace OMAAux_S_mo_387120

theorem main_aux : ∀ {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : Set E) (A C : E → F) (L : E → E) (M : F →L[ℝ] F),
    M.toLinearMap.IsSymmetric → ∀ (a b c K κ : ℝ), 0 < K → 0 < κ →
    (∀ h ∈ D, K * energy A C M h ≤ modifiedInner A C M a b c h (L h)) →
    (∀ h ∈ D, κ * ‖h‖ ^ 2 ≤ energy A C M h) →
    ∃ rate : ℝ, 0 < rate ∧ ∀ h ∈ D,
      rate * modifiedInner A C M a b c h h ≤ modifiedInner A C M a b c h (L h)  := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ h1 h2
  set C0 : ℝ := 1 / κ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2 with hC0
  have hC0pos : 0 < C0 := by
    have : 0 < 1 / κ := by positivity
    have h3 : 0 ≤ |a| * ‖M‖ ^ 2 := by positivity
    have h4 : 0 ≤ |c| * ‖M‖ ^ 2 := by positivity
    have h5 := abs_nonneg b
    linarith
  refine ⟨K / C0, by positivity, fun h hh => ?_⟩
  have key : modifiedInner A C M a b c h h ≤ C0 * energy A C M h := by
    have hs : ∀ x y : F, inner ℝ (M x) y = inner ℝ x (M y) := fun x y => hM x y
    have e1 : ‖h‖ ^ 2 ≤ 1 / κ * energy A C M h := by
      have := h2 h hh
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ]
      linarith
    have hE : energy A C M h = ‖A h‖ ^ 2 + ‖M (M (C h))‖ ^ 2 := rfl
    have e2 : ‖M (A h)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖A h‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2
    have e3 : ‖M (M (M (C h)))‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖M (M (C h))‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2
    have e4 : |inner ℝ (M (M (A h))) (C h)| ≤ energy A C M h / 2 := by
      rw [hs, hs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hE]
      nlinarith [sq_nonneg (‖A h‖ - ‖M (M (C h))‖)]
    have hA : ‖A h‖ ^ 2 ≤ energy A C M h := by
      rw [hE]; nlinarith [sq_nonneg ‖M (M (C h))‖]
    have hC : ‖M (M (C h))‖ ^ 2 ≤ energy A C M h := by
      rw [hE]; nlinarith [sq_nonneg ‖A h‖]
    have t1 : a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M‖ ^ 2 * energy A C M h := by
      calc a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
        _ ≤ |a| * (‖M‖ ^ 2 * energy A C M h) :=
            mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left hA (sq_nonneg _)))
              (abs_nonneg _)
        _ = _ := by ring
    have t3 : c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M‖ ^ 2 * energy A C M h := by
      calc c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
        _ ≤ |c| * (‖M‖ ^ 2 * energy A C M h) :=
            mul_le_mul_of_nonneg_left (e3.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg _)))
              (abs_nonneg _)
        _ = _ := by ring
    have t2 : -(b * (inner ℝ (M (M (A h))) (C h) + inner ℝ (M (M (A h))) (C h)))
        ≤ |b| * energy A C M h := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      linarith
    unfold modifiedInner
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hC0]
    nlinarith [t1, t2, t3, e1]
  have h3 := h1 h hh
  calc K / C0 * modifiedInner A C M a b c h h ≤ K / C0 * (C0 * energy A C M h) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = K * energy A C M h := by field_simp
    _ ≤ _ := h3
end OMAAux_S_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by exact @OMAAux_S_mo_387120.main_aux
