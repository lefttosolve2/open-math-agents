import OMAReductions.R_oeis_a242483_R2_H1_R1
-- Step oeis-a242483.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a242483.R2.H1.R1
-- Credit: @lennyRug


open OMA.S_oeis_a242483 in
theorem OMA.solution : OMA.R_oeis_a242483_R2_H1_R1.H1 := by
  intro n hn hodd hsq h
  obtain ⟨r, hr⟩ := hsq
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    omega
  have hσ : Odd (OMA.S_oeis_a242483.sigma n) := by
    unfold OMA.S_oeis_a242483.sigma
    rw [Finset.odd_sum_iff_odd_card_odd]
    have hall : (n.divisors.filter fun d => Odd d) = n.divisors :=
      Finset.filter_true_of_mem (fun d hd => hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    rw [hall, Nat.card_divisors hn0]
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro p _
    rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
    exact ⟨r.factorization p, by ring⟩
  rw [h] at hσ
  exact (Nat.not_odd_iff_even.2 (even_two_mul n)) hσ
