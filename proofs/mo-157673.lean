import OMAStatements.S_mo_157673

open OMA.S_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  let F := MvPolynomial.X (R := ℤ) (0 : Fin 1)
  have hd : F.totalDegree = 1 := MvPolynomial.totalDegree_X _
  obtain ⟨c, C, X₀, hc, _, hgrowth⟩ := h 1 F 1 (by decide) (by simp [hd]) (by norm_num)
  let t := Set.Icc (-2 : ℤ) 2
  have hfin : t.Finite := Set.finite_Icc ..
  have hbound (X : ℝ) : count F X 1 ≤ t.ncard := by
    unfold count
    refine Set.ncard_le_ncard_of_injOn (fun x : Fin 1 → ℤ => x 0) ?_ ?_ hfin
    · intro x hx
      have hlast := hx.2.2.2 0
      rw [abs_le] at hlast
      change (-2 : ℤ) ≤ x 0 ∧ x 0 ≤ 2
      exact_mod_cast (show (-2 : ℝ) ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ 2 by
        simpa using hlast)
    · intro x _ y _ hxy
      funext i
      fin_cases i
      exact hxy
  let X := max X₀ ((t.ncard + 1 : ℝ) / c)
  have hX : X₀ ≤ X := le_max_left _ _
  have hlower := (hgrowth X hX).1
  simp only [hd, Nat.cast_one, div_one, Real.rpow_one] at hlower
  have hupper : (count F X 1 : ℝ) ≤ t.ncard := by exact_mod_cast hbound X
  have hstrict : (t.ncard : ℝ) + 1 ≤ X * c := by
    apply (div_le_iff₀ hc).mp
    exact le_max_right _ _
  rw [mul_comm] at hstrict
  linarith
