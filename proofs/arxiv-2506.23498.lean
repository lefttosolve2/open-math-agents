import OMAStatements.S_arxiv_2506_23498

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hb hsum ε hε
  classical
  let total := ∑' j, b j
  have hlim : Tendsto (fun k => ∑ j ∈ Finset.range k, b j) atTop (𝓝 total) :=
    hsum.hasSum.tendsto_sum_nat
  obtain ⟨K,hK⟩ := (eventually_atTop.mp (hlim.eventually (lt_mem_nhds (show
      total-ε/4 < total by linarith)))) 
  have htail : total - (∑ j ∈ Finset.range K, b j) < ε/4 := by
    have he := hK K le_rfl
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(K:ℝ)/ε)
  refine (finite_lt_nat M).subset ?_
  intro m hm
  change m<M
  by_contra! hle
  obtain ⟨hm0,hmcard⟩ := hm
  let S : Set ℕ := {j | 1 / (2 * (m : ℝ)) < b j}
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have ht : 0 < 1 / (2 * (m : ℝ)) := by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds ht))
  have hS : S.Finite := (finite_lt_nat L).subset (fun j hj => by
    by_contra! hj'
    have hj'' : L ≤ j := Nat.le_of_not_gt hj'
    exact (not_lt_of_ge (hL j hj'').le) hj)
  let F := hS.toFinset \ Finset.range K
  have hdis : Disjoint F (Finset.range K) := Finset.disjoint_sdiff.symm
  have hFtail : (∑ j ∈ F,b j) < ε/4 := by
    have he : (∑ j ∈ F,b j) + (∑ j ∈ Finset.range K,b j) ≤ total := by
      rw [← Finset.sum_union hdis]
      exact hsum.sum_le_tsum _ (fun _ _ => (hb _).le)
    linarith
  have hcount : (F.card : ℝ) / (2*m) ≤ ∑ j ∈ F,b j := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact (show j ∈ S from hS.mem_toFinset.mp (Finset.mem_sdiff.mp hj).1).le
  have hcount' : (F.card : ℝ) < m*ε/2 := by
    have he := (div_lt_iff₀ (show 0 < 2*(m : ℝ) by positivity)).mp (hcount.trans_lt hFtail)
    linarith
  have hcard : S.ncard ≤ F.card + K := by
    rw [Set.ncard_eq_toFinset_card S hS]
    exact (Finset.card_le_card (s := hS.toFinset) (t := F ∪ Finset.range K) (by
      intro j hj
      by_cases hk : j ∈ Finset.range K
      · exact Finset.mem_union_right _ hk
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,hk⟩))).trans
      (by simpa using Finset.card_union_le F (Finset.range K))
  have hcard' : (S.ncard : ℝ) ≤ (F.card : ℝ) + K := by exact_mod_cast hcard
  have hM' : 2*(K:ℝ) < m*ε :=
    (div_lt_iff₀ hε).mp (hM.trans_le (by exact_mod_cast hle))
  change (m : ℝ)*ε ≤ S.ncard at hmcard
  linarith
