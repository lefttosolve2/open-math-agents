import OMAStatements.S_arxiv_2511_17811
import Mathlib

open OMA.S_arxiv_2511_17811 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17811.main := by
  intro P _ _ s hs C hd hC
  ext q r
  have key : ∀ p, (s q / s p * C q p) * (s p / s r * C p r) = (s q / s r) * (C q p * C p r) := by
    intro p
    by_cases h1 : C q p = 0
    · simp [h1]
    by_cases h2 : C p r = 0
    · simp [h2]
    obtain ⟨v, hv⟩ := hd p r h2
    obtain ⟨u, hu⟩ := hd q p h1
    have hr : s r ≠ 0 := (hs r).ne'
    have hp : s p ≠ 0 := (hs p).ne'
    have e1 : s q / s p = u := by rw [hu]; exact Int.mul_ediv_cancel_left u hp
    have e2 : s p / s r = v := by rw [hv]; exact Int.mul_ediv_cancel_left v hr
    have e3 : s q / s r = v * u := by
      rw [hu, hv, mul_assoc]; exact Int.mul_ediv_cancel_left _ hr
    rw [e1, e2, e3]; ring
  have h := congrFun (congrFun hC q) r
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h ⊢
  simp only [invariantDifferential]
  rw [Finset.sum_congr rfl (fun p _ => key p), ← Finset.mul_sum, h, mul_zero]
