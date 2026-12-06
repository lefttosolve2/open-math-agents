import OMAReductions.R_mo_462321_R1

/-! An orbit with no repeated value is an injective sequence of naturals, and an injective
sequence of naturals tends to infinity (cofinite = atTop on ℕ). -/

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => OMA.S_mo_462321.f^[k] 7) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt hij
    · exact h j i hlt hij.symm
  have ht := hinj.tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at ht
