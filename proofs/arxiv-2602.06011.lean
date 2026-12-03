import OMAStatements.S_arxiv_2602_06011

open OMA.S_arxiv_2602_06011

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have hprod : ∀ spins : C → Bool,
      (∏ v ∈ A, sign (spins (cluster v))) =
        ∏ c : C, (sign (spins c)) ^ (A.filter (fun v => cluster v = c)).card := by
    intro spins
    rw [← Finset.prod_fiberwise_of_maps_to (g := cluster) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hconst : ∀ v ∈ A.filter (fun v => cluster v = c), sign (spins (cluster v)) = sign (spins c) := by
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (c : C) (b : Bool) =>
    (sign b) ^ (A.filter (fun v => cluster v = c)).card)]
  have hterm : ∀ c : C,
      (∑ b : Bool, (sign b) ^ (A.filter (fun v => cluster v = c)).card) =
        if Even (A.filter (fun v => cluster v = c)).card then (2 : ℤ) else 0 := by
    intro c
    rw [Fintype.sum_bool]
    simp only [sign, ↓reduceIte, Bool.false_eq_true, one_pow]
    by_cases he : Even (A.filter (fun v => cluster v = c)).card
    · rw [if_pos he, he.neg_one_pow]; norm_num
    · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
  simp_rw [hterm]
  by_cases hall : ∀ c : C, Even (A.filter (fun v => cluster v = c)).card
  · rw [if_pos hall]
    have h2 : ∀ c ∈ (Finset.univ : Finset C),
        (if Even (A.filter (fun v => cluster v = c)).card then (2 : ℤ) else 0) = 2 :=
      fun c _ => if_pos (hall c)
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ]
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨c₀, hc₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (if_neg hc₀)
