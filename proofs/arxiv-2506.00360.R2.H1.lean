import OMAReductions.R_arxiv_2506_00360_R2

/-!
# H1 of reduction R2 for `arxiv-2506.00360`

Fiber counting. The pairs `(t, y) ∈ T × Y` with `(f ∘ t) ∘ y = f0` and
`sign y = (sign t)⁻¹ * s` are in bijection with the `g` such that `f ∘ g = f0` and
`sign g = s`, through `(t, y) ↦ t * y` (uniqueness of the factorization gives injectivity,
existence gives surjectivity). Grouping the pairs by `t` gives the sum over `t ∈ T`.
-/

open OMA.S_arxiv_2506_00360 OMA.R_arxiv_2506_00360_R2 Equiv

theorem OMA.solution : OMA.R_arxiv_2506_00360_R2.H1 := by
  classical
  intro n m T Y hY f0 f s
  show ∑ᶠ (t : SymmetricGroup n) (_ : t ∈ T),
      {y : SymmetricGroup n | y ∈ Y ∧ (f ∘ ⇑t) ∘ ⇑y = f0 ∧ Perm.sign y = (Perm.sign t)⁻¹ * s}.ncard = _
  let A : Set (SymmetricGroup n × SymmetricGroup n) :=
    {p | p.1 ∈ T ∧ p.2 ∈ Y ∧ (f ∘ ⇑p.1) ∘ ⇑p.2 = f0 ∧ Perm.sign p.2 = (Perm.sign p.1)⁻¹ * s}
  have hA : A.ncard = {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard := by
    apply Set.ncard_congr (fun p _ => p.1 * p.2)
    · rintro ⟨a, b⟩ ⟨_, _, hf, hs⟩
      refine ⟨?_, ?_⟩
      · rw [Perm.coe_mul]; exact hf
      · show Perm.sign (a * b) = s
        rw [map_mul, hs, mul_inv_cancel_left]
    · rintro ⟨a, b⟩ ⟨c, d⟩ ha hc h
      obtain ⟨q, _, hq⟩ := hY (a * b)
      have e1 := hq (a, b) ⟨ha.1, ha.2.1, rfl⟩
      have e2 := hq (c, d) ⟨hc.1, hc.2.1, h.symm⟩
      exact e1.trans e2.symm
    · rintro g ⟨hf, hs⟩
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hY g
      refine ⟨(a, b), ⟨ha, hb, ?_, ?_⟩, hab⟩
      · rw [← hf, ← hab, Perm.coe_mul]; rfl
      · rw [← hs, ← hab, map_mul, inv_mul_cancel_left]
  rw [finsum_mem_eq_toFinset_sum, ← hA, Set.ncard_eq_toFinset_card']
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := T.toFinset)]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Set.ncard_eq_toFinset_card']
    symm
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Finset.mem_filter, Set.mem_toFinset, A, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨_, hb, hf, hs⟩, rfl⟩ := hp
      exact ⟨hb, hf, hs⟩
    · intro p hp q hq h
      simp only [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy ht
      refine ⟨(t, y), ?_, rfl⟩
      rw [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨⟨ht, hy⟩, rfl⟩
  · intro p hp
    simp only [Finset.mem_coe, Set.mem_toFinset] at hp ⊢
    exact hp.1
