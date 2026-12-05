import OMAStatements.S_mo_203019

open OMA.S_mo_203019
open scoped BigOperators

lemma splitSS_transfer {m k n : ℕ} {b : Fin n → ℤ}
    (h : SplitSS m b) : SplitSS k b := by
  classical
  intro r hr hrn a f hf hnon
  obtain ⟨I, hI⟩ := hnon
  obtain hz | ⟨d, hd, _⟩ := hf I
  · exact (hI hz).elim
  let s : ℤ := ∑ i ∈ I.1, b i
  have has : a ≤ s := by
    dsimp [s]
    omega
  let g : {J : Finset (Fin n) // J.card = r} → MvPolynomial (Fin m) ℂ :=
    fun J => if J = I then 1 else 0
  apply le_trans (mul_le_mul_of_nonneg_right has (by positivity : 0 ≤ (n : ℤ)))
  apply h r hr hrn s g
  · intro J
    by_cases he : J = I
    · subst J
      right
      refine ⟨0, by simp [s], ?_⟩
      simpa [g] using (MvPolynomial.isHomogeneous_one (Fin m) ℂ)
    · left
      simp [g, he]
  · exact ⟨I, by simp [g]⟩

theorem OMA.solution : type_of% @OMA.S_mo_203019.main := by
  intro d n hd hn b
  exact ⟨splitSS_transfer, splitSS_transfer⟩
