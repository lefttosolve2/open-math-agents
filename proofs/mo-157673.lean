import OMAStatements.S_mo_157673

private theorem emptySmallBox (F : MvPolynomial (Fin 1) ℤ) (X : ℝ) :
    OMA.S_mo_157673.count F X (1 / 4) = 0 := by
  unfold OMA.S_mo_157673.count
  have hempty :
      {x : Fin 1 → ℤ |
        -X ≤ ((MvPolynomial.eval x F : ℤ) : ℝ) ∧
        ((MvPolynomial.eval x F : ℤ) : ℝ) ≤ X ∧
        (∃ i, (1 / 4 : ℝ) < |(x i : ℝ)|) ∧
        ∀ i, |(x i : ℝ)| ≤ 2 * (1 / 4)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, _, ⟨i, hi⟩, hb⟩
    have hpos : (0 : ℝ) < |(x i : ℝ)| := by linarith
    have hint : (0 : ℤ) < |x i| := by exact_mod_cast hpos
    have hone : (1 : ℤ) ≤ |x i| := by omega
    have hreal : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast hone
    linarith [hb i]
  rw [hempty, Set.ncard_empty]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  let F : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  have hd : F.totalDegree = 1 := MvPolynomial.totalDegree_X 0
  obtain ⟨c, C, X₀, hc, _, hb⟩ :=
    h 1 F (1 / 4) (by decide) (by rw [hd]; decide) (by norm_num)
  let X : ℝ := max 1 X₀
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left 1 X₀)
  have hlo := (hb X (le_max_right 1 X₀)).1
  norm_num [hd, emptySmallBox, Real.rpow_one] at hlo
  exact (not_le_of_gt (mul_pos hc hX)) hlo
