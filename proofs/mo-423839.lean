import OMAStatements.S_mo_423839
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 3 2 1 (by decide) (by decide) (by decide) (1, -1, -1) (by decide)
  have h1 : (1 : ℤ) = a * -2 + b * 0 := congrArg Prod.fst hab
  omega
