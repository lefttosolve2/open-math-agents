import OMAStatements.S_mo_73471

open OMA.S_mo_73471

theorem OMA.solution : type_of% @OMA.S_mo_73471.main := by
  rintro ⟨B, hB⟩
  have hc : ∀ n, ‖PowerSeries.coeff n (0 : PowerSeries (Padic 2))‖ ≤ 1 := by
    intro n
    simp
  obtain ⟨hpos, hbound⟩ := hB 0 hc
  have hroot (z : PadicComplex 2) : IsRoot 0 z := by
    simpa [IsRoot] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : PadicComplex 2)) 0)
  let a : PadicComplex 2 := (2 : Padic 2)
  have ha : ‖a‖ < 1 := by
    dsimp [a]
    have hn : ‖(2 : Padic 2)‖ = (2 : ℝ)⁻¹ := by
      simpa using (Padic.norm_p (p := 2))
    simpa [hn] using (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hane : a ≠ 0 := by
    change (algebraMap (Padic 2) (PadicComplex 2)) (2 : Padic 2) ≠ 0
    exact (map_ne_zero (algebraMap (Padic 2) (PadicComplex 2))).2 (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos ha
  have hl := hbound (a ^ n) 0 (hroot _) (hroot _) (pow_ne_zero _ hane)
  rw [sub_zero, norm_pow] at hl
  exact (not_lt_of_ge hl) hn
