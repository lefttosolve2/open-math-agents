import OMAStatements.S_mo_412023

open OMA.S_mo_412023


namespace OMA.S_mo_412023

lemma derivedSeries_eq_bot_of_pos {G : Type*} [CommGroup G] {k : ℕ} (hk : 1 ≤ k) :
    derivedSeries G k = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h : ∀ n : ℕ, derivedSeries G (n + 1) = ⊥ := by
    intro n
    induction n with
    | zero =>
        simpa using (commutator_eq_bot (G := G))
    | succ n ih =>
        rw [derivedSeries_succ, ih]
        simp
  exact h n

end OMA.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  rw [derivedSeries_eq_bot_of_pos hk]
  simp
