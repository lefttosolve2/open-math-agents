import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hgood
  rcases hgood with ⟨hA0, hAmono, hAleast⟩
  have hElem : ∀ j : ℕ,
      (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) →
        ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
    intro j
    rcases hAleast j with ⟨⟨_, hA_ne⟩, hA_lb⟩
    refine ⟨?_, ?_⟩
    · intro a b hab hbj
      apply hA_ne a b
      intro x hx
      rw [Finset.mem_Iic]
      rw [Finset.mem_Icc] at hx
      exact le_trans hx.2 hbj
    · intro m hjm hmA
      by_contra hno
      have hmem : m ∈ {m : ℕ | A j < m ∧
          ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i} := by
        refine ⟨hjm, ?_⟩
        intro a b hsub hmeq
        have hab : a ≤ b := by
          by_contra hba
          have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hba
          rw [hempty, Finset.sum_empty] at hmeq
          omega
        have hbj : b ≤ j := by
          have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
          exact Finset.mem_Iic.mp (hsub hb_mem)
        exact hno ⟨a, b, hab, hbj, hmeq⟩
      have hle : A (j + 1) ≤ m := hA_lb hmem
      omega
  have hBound := h A hA0 hAmono hElem
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / c))
  have hM1_real : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0] at hM1_real
    norm_num at hM1_real
  have hMc : 1 / c < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans zero_lt_one hM1_real
  obtain ⟨K₀, hK₀⟩ := hBound M hM1
  rw [Filter.eventually_atTop]
  refine ⟨max K₀ 3, ?_⟩
  intro k hk
  have hkK₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
  have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_lt : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hk3_real
  have hlog_gt1 : 1 < Real.log (k : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog_gt1
  have hineq := hK₀ k hkK₀
  have hval_pos : 0 < (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) :=
    div_pos (mul_pos hkpos hlog_pos) hloglog_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hval_pos]
  have hdiff : (A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) =
      ((A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)) /
        Real.log (Real.log (k : ℝ)) := by
    field_simp [ne_of_gt hloglog_pos]
  rw [Pi.sub_apply, hdiff, abs_div, abs_of_pos hloglog_pos]
  have hinv_le : 1 / (M : ℝ) ≤ c := by
    rw [div_le_iff₀ hMpos]
    have h1 : 1 < c * (M : ℝ) := by
      have := (div_lt_iff₀ hc).mp hMc
      linarith
    linarith
  have hstep1 : |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| ≤
      (k : ℝ) * Real.log (k : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact hineq
  calc
    |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| /
        Real.log (Real.log (k : ℝ))
      ≤ ((k : ℝ) * Real.log (k : ℝ) / (M : ℝ)) / Real.log (Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_right hstep1 (le_of_lt hloglog_pos)
    _ = (1 / (M : ℝ)) * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
        ring
    _ ≤ c * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hinv_le (le_of_lt hval_pos)
