import OMAStatements.S_mo_398568

-- Problem: Out(F_2) = GL_2(Z), but F_2 = Gamma(2) (MathOverflow 398568)
-- Credit: @yhay81
-- Disproof: -1 lies in Gamma(2) and has order 2, but a free group is torsion-free.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398568.main) := by
  rintro ⟨e⟩
  have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp
  set g : CongruenceSubgroup.Gamma 2 := ⟨-1, hmem⟩
  have hg2 : g ^ 2 = 1 := by
    apply Subtype.ext
    simp [g]
  have hg1 : g ≠ 1 := by
    intro h
    have h2 := congrArg (fun x : CongruenceSubgroup.Gamma 2 => ((x : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp [g] at h2
  have hx2 : (e.symm g) ^ 2 = 1 := by
    rw [← map_pow, hg2, map_one]
  have hx1 : e.symm g = 1 := by
    have := (pow_left_injective (M := FreeGroup (Fin 2)) (n := 2) (by norm_num)).eq_iff.mp
      (show (e.symm g) ^ 2 = (1 : FreeGroup (Fin 2)) ^ 2 by rw [hx2, one_pow])
    exact this
  exact hg1 (by simpa using congrArg e hx1)
