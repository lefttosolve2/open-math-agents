import OMAStatements.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  have hdvd : ∀ m : ℕ, m % 3 = 0 → 3 ∣ m := fun _ => Nat.dvd_of_mod_eq_zero
  by_cases h : p % 3 = 0
  · exact Or.inr (hdvd _ h)
  · left
    by_cases h₁ : p % 3 = 1
    · have hh := (hplus.dvd_iff_eq (a := 3) (by decide)).1 (hdvd _ (by omega))
      omega
    · have hh := (hminus.dvd_iff_eq (a := 3) (by decide)).1 (hdvd _ (by omega))
      omega
