import OMAStatements.S_mo_378708

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  let f : ℤ × ℤ → ℤ × ℤ := fun v => (-v.1, -v.2)
  have hf_mem : ∀ v ∈ s, f v ∈ s := by
    intro v hv
    rw [hs] at hv ⊢
    dsimp [f]
    linear_combination hv
  have hsum : (∑ v ∈ s, (α * v.1 + β * v.2)) = ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    refine Finset.sum_bij (fun v _ => f v) hf_mem ?_ ?_ ?_
    · intro a _ b _ h
      have h1 : -a.1 = -b.1 := congrArg Prod.fst h
      have h2 : -a.2 = -b.2 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)
    · intro b hb
      refine ⟨f b, hf_mem b hb, ?_⟩
      ext <;> simp [f]
    · intro v _
      dsimp [f]
      ring
  rw [Finset.sum_neg_distrib] at hsum
  omega
