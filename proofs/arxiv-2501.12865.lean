import OMAStatements.S_arxiv_2501_12865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12865.main := by
  intro k p b S hp hp4 hb hS N D P hN hD hne hneg hsob
  have hDs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hD j
  have hsumP : ∑ i, P i = ∑ i, N i + b * (∑ j, D j) * (∑ j, D j) := by
    rw [← Finset.sum_congr rfl fun i _ => hne i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
  have hp0 : 0 < p := by linarith
  have hc : 0 < (p - 2) / (4 * p) := div_pos (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hlow : ∀ i, S ^ (p / (p - 2)) ≤ N i := fun i => by
      have h := Real.log_le_log (hN i) ((by linarith [hne i, mul_nonneg (mul_nonneg hb.le (hD i)) hDs] :
        N i ≤ P i).trans (hsob i))
      rw [Real.log_mul (Real.rpow_pos_of_pos hS _).ne' (Real.rpow_pos_of_pos (hN i) _).ne', Real.log_rpow hS,
        Real.log_rpow (hN i)] at h
      refine (Real.log_le_log_iff (by positivity) (hN i)).1 ?_
      rw [Real.log_rpow hS, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    have := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => hlow i
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left this hc.le]
  · have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i (_ : i ∈ Finset.univ) => hneg i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    have e : (∑ i, N i) / 4 - (1 / p - 1 / 4) * (∑ i, P i) - (p - 2) / (4 * p) * (∑ i, N i) =
        (2 * (∑ i, N i) - (4 - p) * (∑ i, P i)) / (4 * p) := by
      field_simp; ring
    linarith [div_nonneg (sub_nonneg.2 hs.le) (by linarith : (0:ℝ) ≤ 4 * p)]
  · unfold OMA.S_arxiv_2501_12865.energy
    rw [hsumP]
    exact le_of_eq (by ring)
