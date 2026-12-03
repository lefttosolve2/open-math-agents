import OMAStatements.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have h1 : ∀ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v)) =
      ∏ c, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise A cluster (fun v => sign (spins (cluster v)))]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Finset.prod_congr rfl (g := fun _ => sign (spins c))
      (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.prod_const]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)]
  simp only [Fintype.sum_bool, sign, if_true, Bool.false_eq_true, if_false, one_pow]
  split_ifs with hall
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℤ))
      (fun c _ => by rw [(hall c).neg_one_pow]; norm_num), Finset.prod_const, Finset.card_univ]
  · push_neg at hall
    obtain ⟨c, hc⟩ := hall
    rw [Nat.not_even_iff_odd] at hc
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hc.neg_one_pow]; norm_num)
