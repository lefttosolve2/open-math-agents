import OMAStatements.S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  have h1 := h 3 2 1 (by decide) (by decide) (by decide) (1, -1, -1) (by decide)
  rcases h1 with ⟨a, b, hab⟩
  have hfst : (1 : ℤ) = a * -2 + b * 0 := congrArg Prod.fst hab
  omega
