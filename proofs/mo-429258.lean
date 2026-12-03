import OMAStatements.S_mo_429258

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro hmain
  have h1 : ∀ n : ℕ, ∃ a b : ℤ,
      0 < (a : ℝ) * (1 : ℝ) * Real.pi + (b : ℝ) ∧
      (a : ℝ) * (1 : ℝ) * Real.pi + (b : ℝ) < 1 / (n.factorial : ℝ) := by
    intro n
    let m : ℕ := n.factorial + 1
    have hm : 0 < m := Nat.succ_pos _
    let frac : Fin (m + 1) → ℝ := fun k => (k.val : ℝ) * Real.pi - ⌊(k.val : ℝ) * Real.pi⌋
    let bucket : Fin (m + 1) → Fin m := fun k =>
      ⟨min (m - 1) ⌊(m : ℝ) * frac k⌋₊, by omega⟩
    obtain ⟨j, k, hjk, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
    have hfrac_ge : ∀ i : Fin (m + 1), 0 ≤ frac i := fun i => Int.fract_nonneg _
    have hfrac_lt : ∀ i : Fin (m + 1), frac i < 1 := fun i => Int.fract_lt_one _
    have hfloor_lt : ∀ i : Fin (m + 1), ⌊(m : ℝ) * frac i⌋₊ < m := by
      intro i
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) (hfrac_ge i))]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      nlinarith [hfrac_lt i]
    have hfeq : ⌊(m : ℝ) * frac j⌋₊ = ⌊(m : ℝ) * frac k⌋₊ := by
      have hv := congrArg Fin.val hbeq
      simp only [bucket] at hv
      have hj := hfloor_lt j
      have hk := hfloor_lt k
      omega
    have hdiff_lt : |frac j - frac k| < 1 / (m : ℝ) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hj1 : (⌊(m : ℝ) * frac j⌋₊ : ℝ) ≤ (m : ℝ) * frac j :=
        Nat.floor_le (mul_nonneg hmpos.le (hfrac_ge j))
      have hj2 : (m : ℝ) * frac j < (⌊(m : ℝ) * frac j⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk1 : (⌊(m : ℝ) * frac k⌋₊ : ℝ) ≤ (m : ℝ) * frac k :=
        Nat.floor_le (mul_nonneg hmpos.le (hfrac_ge k))
      have hk2 : (m : ℝ) * frac k < (⌊(m : ℝ) * frac k⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hfeq] at hj1 hj2
      rw [abs_lt]
      have hbd : |(m : ℝ) * (frac j - frac k)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hmpos] at hbd
      have hdiv : |frac j - frac k| < 1 / (m : ℝ) := (lt_div_iff₀ hmpos).mpr (by linarith)
      exact abs_lt.mp hdiv
    have hne_frac : frac j ≠ frac k := by
      intro heq
      have hjk' : (j.val : ℤ) ≠ (k.val : ℤ) := fun h => hjk (Fin.ext (by omega))
      have hrat : Real.pi = (((⌊(j.val : ℝ) * Real.pi⌋ - ⌊(k.val : ℝ) * Real.pi⌋ : ℤ) : ℚ) /
          (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℚ) : ℚ) := by
        push_cast
        have hden : ((j.val : ℝ) - (k.val : ℝ)) ≠ 0 := by
          intro h0; exact hjk' (by exact_mod_cast sub_eq_zero.mp h0)
        have hnum : ((j.val : ℝ) - (k.val : ℝ)) * Real.pi =
            (⌊(j.val : ℝ) * Real.pi⌋ : ℝ) - (⌊(k.val : ℝ) * Real.pi⌋ : ℝ) := by
          dsimp only [frac] at heq; linarith
        exact (eq_div_iff hden).mpr (by linarith)
      exact irrational_pi ⟨_, hrat.symm⟩
    have hm_lt : 1 / (m : ℝ) < 1 / (n.factorial : ℝ) := by
      apply one_div_lt_one_div_of_lt (by exact_mod_cast Nat.factorial_pos n)
      exact_mod_cast (show n.factorial < m by omega)
    rcases lt_or_gt_of_ne hne_frac with hlt | hgt
    · refine ⟨(k.val : ℤ) - (j.val : ℤ), ⌊(j.val : ℝ) * Real.pi⌋ - ⌊(k.val : ℝ) * Real.pi⌋, ?_, ?_⟩
      · push_cast; dsimp only [frac] at hlt; linarith
      · have h1' : frac k - frac j < 1 / (m : ℝ) := by
          have := (abs_lt.mp hdiff_lt).1; linarith
        push_cast; dsimp only [frac] at h1'; linarith
    · refine ⟨(j.val : ℤ) - (k.val : ℤ), ⌊(k.val : ℝ) * Real.pi⌋ - ⌊(j.val : ℝ) * Real.pi⌋, ?_, ?_⟩
      · push_cast; dsimp only [frac] at hgt; linarith
      · have h1' : frac j - frac k < 1 / (m : ℝ) := by
          have := (abs_lt.mp hdiff_lt).2; linarith
        push_cast; dsimp only [frac] at h1'; linarith
  have hirr : Irrational (1 : ℝ) := hmain 1 h1
  exact hirr ⟨1, by norm_num⟩
