import OMAReductions.R_oeis_a269657_R1

-- The closed form and argument are those of the merged root proof proofs/oeis-a269657.lean, kept to
-- the part this step needs. The only repeated adjacent pair x, x+1 in a length-4 array sits at
-- positions 0 and 2, so the arrays with a repeat are (x, x+1, x, x+1) with x < n: a(n) = (n+1)^4 - n.

open OMA.S_oeis_a269657 Finset in
theorem OMA.solution : OMA.R_oeis_a269657_R1.H2 := by
  have A n : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - n := by
    have h := card_filter_add_card_filter_not (s := univ) fun v : Fin 4 → Fin (n + 1) => repeated fun i => (v i : ℕ)
    rw [show filter _ univ = univ.image fun x : Fin n => ![x.castSucc, x.succ, x.castSucc, x.succ] by
      ext v; simp [Fin.exists_fin_succ]; constructor
      · exact fun h => ⟨⟨v 0, by omega⟩, by ext i; fin_cases i <;> simp <;> omega⟩
      · rintro ⟨x, rfl⟩; simp,
      card_image_of_injective _ fun x y h => by simpa using congrFun h 0] at h
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h; rw [a]; zify at h; linarith
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp [A]; ring
