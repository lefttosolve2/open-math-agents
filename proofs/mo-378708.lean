import OMAStatements.S_mo_378708

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have hneg : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    rw [hs] at hv ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    linear_combination hv
  have key : (∑ v ∈ s, (α * v.1 + β * v.2)) = ∑ v ∈ s, (α * (-v).1 + β * (-v).2) := by
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => hneg v hv)
      (fun v hv => hneg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) ?_
    intro v _
    simp
  have h2 : (∑ v ∈ s, (α * (-v).1 + β * (-v).2)) = -∑ v ∈ s, (α * v.1 + β * v.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Prod.fst_neg, Prod.snd_neg]; ring
  linarith
