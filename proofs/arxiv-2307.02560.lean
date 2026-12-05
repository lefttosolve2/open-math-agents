import OMAStatements.S_arxiv_2307_02560

open OMA.S_arxiv_2307_02560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) := by
  intro h
  obtain ⟨e, _, he, _⟩ := h ℂ 2 5 18 (by decide) (by decide) (by decide) (by decide)
  change predicted 2 5 18 e at he
  have hb : 21 ≤ hilbertRing 2 ((5 : ℤ) + (e : ℤ)) := by
    have ht : (0 : ℤ) ≤ 5 + (e : ℤ) := by positivity
    have hn : 5 ≤ (5 + (e : ℤ)).toNat := by omega
    have hc := Nat.choose_le_choose 2 (show 7 ≤ 2 + (5 + (e : ℤ)).toNat by omega)
    norm_num [hilbertRing, ht] at hc ⊢
    exact hc
  have hsum := he.2
  change (hilbertRing 2 ((5 : ℤ) + (e : ℤ)) : ℤ) - 18 ≤
    ∑ j ∈ Finset.range (2 - 3),
      (-1 : ℤ) ^ (j + 2) *
        hilbertRing 2 ((5 : ℤ) + e - ((j : ℤ) + 1) * 5) *
        ((hilbertRing 2 5 - 18).choose (j + 1) : ℤ) at hsum
  norm_num at hsum
  omega
