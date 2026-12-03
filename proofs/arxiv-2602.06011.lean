import OMAStatements.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  set n : C → ℕ := fun c => (A.filter fun v => cluster v = c).card with hn
  have hprod : ∀ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v)) =
      ∏ c, sign (spins c) ^ n c := by
    intro spins
    rw [← Finset.prod_fiberwise A cluster (fun v => sign (spins (cluster v)))]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Finset.prod_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
      Finset.prod_const]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun c b => sign b ^ n c)]
  have hsum : ∀ c, ∑ b : Bool, sign b ^ n c = if Even (n c) then 2 else 0 := by
    intro c
    rw [Fintype.sum_bool]
    simp only [sign, if_true, Bool.false_eq_true, if_false, one_pow]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num
  simp only [hsum]
  split_ifs with hall
  · rw [Finset.prod_congr rfl (fun c _ => if_pos (hall c)), Finset.prod_const, Finset.card_univ]
  · push Not at hall
    obtain ⟨c, hc⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
