import OMAReductions.R_arxiv_2506_00360_R2

open OMA.S_arxiv_2506_00360 Equiv

theorem OMA.solution : OMA.R_arxiv_2506_00360_R2.H1 := by
  intro n m T Y hY f0 f s
  classical
  have hT : T.Finite := Set.toFinite T
  rw [finsum_mem_eq_finite_toFinset_sum _ hT]
  have e : ∀ t : SymmetricGroup n,
      {y : SymmetricGroup n | y ∈ Y ∧ (f ∘ ⇑t) ∘ ⇑y = f0 ∧ Perm.sign y = (Perm.sign t)⁻¹ * s}.ncard =
        (Finset.univ.filter (fun y : SymmetricGroup n =>
          y ∈ Y ∧ (f ∘ ⇑t) ∘ ⇑y = f0 ∧ Perm.sign y = (Perm.sign t)⁻¹ * s)).card := by
    intro t
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard =
      (Finset.univ.filter (fun g : SymmetricGroup n => f ∘ ⇑g = f0 ∧ Perm.sign g = s)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_congr rfl (fun t _ => e t), e2, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨t, y⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨_, _, h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.coe_mul]
      exact h1
    · rw [map_mul, h2, mul_inv_cancel_left]
  · rintro ⟨t, y⟩ h ⟨t', y'⟩ h' heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset] at h h'
    have := (hY (t * y)).unique (y₁ := (t, y)) (y₂ := (t', y'))
      ⟨h.1, h.2.1, rfl⟩ ⟨h'.1, h'.2.1, heq.symm⟩
    rw [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨⟨t, y⟩, ⟨ht, hy, hm⟩, _⟩ := hY g
    dsimp only at ht hy hm
    refine ⟨⟨t, y⟩, ?_, hm⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset]
    refine ⟨ht, hy, ?_, ?_⟩
    · rw [← hm, Equiv.Perm.coe_mul] at hg
      exact hg.1
    · rw [← hg.2, ← hm, map_mul, inv_mul_cancel_left]
