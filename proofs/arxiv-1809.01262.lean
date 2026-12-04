import OMAStatements.S_arxiv_1809_01262

open OMA.S_arxiv_1809_01262

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A heq ν
  have hν := congrArg (fun f : P →₀ Polynomial ℤ => f ν) heq
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finsupp.smul_apply, smul_eq_mul] at hν
  rw [hν, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  unfold layer
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hle : ν ≤ μ
  · rw [if_pos hle, Finset.sum_eq_single ν]
    · simp [mul_comm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ ν, hle⟩) h
  · rw [if_neg hle, Finset.sum_eq_zero, mul_zero]
    intro x hx
    have hxle : x ≤ μ := (Finset.mem_filter.1 hx).2
    have hne : x ≠ ν := fun h => hle (h ▸ hxle)
    simp [hne]
