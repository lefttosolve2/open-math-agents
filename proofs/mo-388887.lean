import OMAStatements.S_mo_388887

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have hpart1 : ∀ f : OMA.S_mo_388887.F →+ OMA.S_mo_388887.F,
      OMA.S_mo_388887.Realized f → f = 0 := by
    rintro f ⟨B, _, i, q, hi, hq, hker, h4⟩
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have h2z : ∀ y : ZMod 2, (2 : ℕ) • y = 0 := by
      intro y
      fin_cases y <;> decide
    have hq2 : 2 • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact h2z (q b)
    rw [hker] at hq2
    obtain ⟨a, ha⟩ := hq2
    have h4b : 4 • b = 0 := by
      calc 4 • b = 2 • (2 • b) := by rw [← mul_nsmul]
        _ = 2 • i a := by rw [ha]
        _ = i (2 • a) := (map_nsmul i 2 a).symm
        _ = i 0 := by rw [h2z a]
        _ = 0 := map_zero i
    have hif : i (f (q b)) = i 0 := by
      rw [h4 b, h4b, map_zero]
    exact hi hif
  refine ⟨hpart1, fun h => ?_⟩
  have h0 := hpart1 (AddMonoidHom.id OMA.S_mo_388887.F) h
  have h1 := DFunLike.congr_fun h0 (1 : ZMod 2)
  exact absurd h1 (by decide)
