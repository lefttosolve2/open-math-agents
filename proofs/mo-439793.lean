import OMAStatements.S_mo_439793

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne (i : Fin 4) : A.col i ≠ 0 := by
    have hi : i ≠ i + 1 := by
      fin_cases i <;> decide
    simpa using (hA i (i + 1) hi).ne_zero 0
  let col : Fin 4 → {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    fun i => ⟨A.col i, hne i⟩
  have hinj : Function.Injective col := by
    intro i j hij
    by_contra h
    have he : (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) 0 =
        (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) 1 :=
      congrArg Subtype.val hij
    exact (by decide : (0 : Fin 2) ≠ 1) ((hA i j h).injective he)
  have hc := Fintype.card_le_of_injective col hinj
  have hcard : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by decide
  rw [Fintype.card_fin, hcard] at hc
  omega
