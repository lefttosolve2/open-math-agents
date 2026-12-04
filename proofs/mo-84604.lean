import OMAStatements.S_mo_84604
import Mathlib

/-!
Termwise, for `s, t ≥ 0`: `s t / (s + t) ≤ min s t ≤ 2 s t / (s + t)`. If `s + t = 0` everything
is zero. Otherwise `s t ≤ s (s + t)` and `s t ≤ t (s + t)`, and if `s ≤ t` then
`s (s + t) ≤ 2 s t`. The last claim is `c / 4 < 1 / 2` for `c < 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      s * t / (s + t) ≤ min s t ∧ min s t ≤ 2 * (s * t / (s + t)) := by
    intro s t hs ht
    rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hpos
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      rw [hs0, ht0, mul_zero, zero_div, min_self, mul_zero]
      exact ⟨le_refl 0, le_refl 0⟩
    · have hss := mul_nonneg hs hs
      have htt := mul_nonneg ht ht
      constructor
      · refine le_min ?_ ?_
        · rw [div_le_iff₀ hpos]
          linarith
        · rw [div_le_iff₀ hpos]
          linarith
      · rw [← mul_div_assoc]
        rcases le_total s t with hst | hst
        · rw [min_eq_left hst, le_div_iff₀ hpos]
          have hm := mul_le_mul_of_nonneg_left hst hs
          linarith
        · rw [min_eq_right hst, le_div_iff₀ hpos]
          have hm := mul_le_mul_of_nonneg_left hst ht
          linarith
  refine ⟨⟨Finset.sum_le_sum fun x _ => (key (a x) (b x) (ha x) (hb x)).1, ?_⟩, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (key (a x) (b x) (ha x) (hb x)).2
  · intro c hc
    have e : (1 / 2 * (1 / 2) / (1 / 2 + 1 / 2) : ℝ) = 1 / 4 := by norm_num
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
      one_nsmul, e, min_self]
    linarith
