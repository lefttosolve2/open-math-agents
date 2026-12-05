import OMAStatements.S_mo_309702

open OMA.S_mo_309702 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro H
  let z : C2 F := fun _ a c => if a = false ∧ c = false then 1 else 0
  have hz : ∀ s, d2 0 z s = 0 := by
    unfold d2 split z; decide
  obtain ⟨p, hp, b, hb⟩ := H z hz
  have h0 := hp (fun _ => false)
  simp only [d2, split, Fin.sum_univ_three] at h0
  have h1 : p 0 false false + p 1 false false + p 2 false false = 0 := by
    have : (Polynomial.X : R) * (p 0 false false + p 1 false false + p 2 false false) = 0 := by
      rw [← h0]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h Polynomial.X_ne_zero
    · exact h
  have e : ∀ i, z i false false = (p i false false).eval 0 := by
    intro i; rw [hb i false false]; simp [d1, split]
  have := congrArg (Polynomial.eval 0) h1
  simp only [Polynomial.eval_add, Polynomial.eval_zero, ← e] at this
  simp [z] at this
  revert this; decide
