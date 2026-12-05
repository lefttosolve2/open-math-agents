import OMAStatements.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  classical
  have hg (spins : C → Bool) :
      (∏ v ∈ A, sign (spins (cluster v))) =
        ∏ c : C, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    rw [← Finset.prod_fiberwise' A cluster (fun c => sign (spins c))]
    simp
  simp_rw [hg]
  rw [← Fintype.prod_sum (fun c (b : Bool) => sign b ^ (A.filter fun v => cluster v = c).card)]
  by_cases h : ∀ c, Even ((A.filter fun v => cluster v = c).card)
  · simp only [h, if_true]
    have hf (c : C) : (∑ b : Bool, sign b ^ (A.filter fun v => cluster v = c).card) = 2 := by
      simp [sign, (h c).neg_one_pow]
    simp_rw [hf]
    simp
  · simp only [h, if_false]
    obtain ⟨c, hc⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    have ho : Odd ((A.filter fun v => cluster v = c).card) := Nat.not_even_iff_odd.mp hc
    simp [sign, ho.neg_one_pow]