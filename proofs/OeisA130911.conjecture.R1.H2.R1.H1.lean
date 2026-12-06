import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

open scoped BigOperators

private theorem signedCount {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then (1 : ℤ) else -1) =
      2 * ((s.filter p).card : ℤ) - (s.card : ℤ) := by
  calc
    _ = ∑ i ∈ s, (2 * (if p i then (1 : ℤ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hn4 : 4 ≤ n := by omega
  have hs := Finset.sum_range_add_sum_Ico (fun i => OeisA130911.signWeight (Nat.nth Nat.Prime i)) hn4
  change OeisA130911.a 4 + _ = OeisA130911.a n at hs
  rw [OeisA130911.a_4, zero_add] at hs
  rw [← hs]
  unfold OeisA130911.signWeight
  rw [signedCount, Nat.card_Ico]
  have he := h n hn
  omega
