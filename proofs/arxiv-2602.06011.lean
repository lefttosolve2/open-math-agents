import OMAStatements.S_arxiv_2602_06011

namespace OMA.P_arxiv_2602_06011

open OMA.S_arxiv_2602_06011

theorem solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have hprod : ∀ spins : C → Bool,
      ∏ v ∈ A, sign (spins (cluster v)) =
        ∏ c : C, (sign (spins c)) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise_of_maps_to (g := cluster) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun c _ => ?_
    calc ∏ v ∈ A.filter (fun v => cluster v = c), sign (spins (cluster v))
        = ∏ _v ∈ A.filter (fun v => cluster v = c), sign (spins c) :=
          Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      _ = (sign (spins c)) ^ (A.filter fun v => cluster v = c).card := Finset.prod_const _
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun c b => (sign b) ^ (A.filter fun v => cluster v = c).card)]
  have hterm : ∀ k : ℕ, ∑ b : Bool, (sign b) ^ k = if Even k then 2 else 0 := by
    intro k
    rw [Fintype.sum_bool]
    simp only [sign, ↓reduceIte, Bool.false_eq_true, one_pow]
    rcases Nat.even_or_odd k with hev | hodd
    · rw [if_pos hev, hev.neg_one_pow]
      norm_num
    · rw [if_neg (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]
      norm_num
  simp_rw [hterm]
  split_ifs with hall
  · calc ∏ c : C, (if Even (A.filter fun v => cluster v = c).card then (2 : ℤ) else 0)
        = ∏ _c : C, (2 : ℤ) := Finset.prod_congr rfl fun c _ => if_pos (hall c)
      _ = (2 : ℤ) ^ Fintype.card C := by rw [Finset.prod_const, Finset.card_univ]
  · push_neg at hall
    obtain ⟨c₀, hc₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (if_neg hc₀)

end OMA.P_arxiv_2602_06011

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main :=
  OMA.P_arxiv_2602_06011.solution
