import OMAReductions.R_mo_462321_R1

open OMA.S_mo_462321 Filter

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => f^[k] 7) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h i j hlt)
    · rfl
    · exact absurd hij.symm (h j i hgt)
  rw [← Nat.cofinite_eq_atTop]
  exact hinj.tendsto_cofinite
