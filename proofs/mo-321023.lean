import OMAStatements.S_mo_321023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hpow : ∀ g : Equiv.Perm (Fin 3), g ^ 6 = 1 := by decide +kernel
  have ha := (h (Equiv.Perm (Fin 3)) 6 (by decide) a).1
    (fun g => ⟨(hpow _).trans (hpow _).symm, (hpow _).trans (hpow _).symm⟩)
  have hc := Subgroup.mem_center_iff.1 ha.1 (Equiv.swap (1 : Fin 3) 2)
  exact (show Equiv.swap (1 : Fin 3) 2 * a ≠ a * Equiv.swap (1 : Fin 3) 2 by
    dsimp [a]
    decide +kernel) hc
