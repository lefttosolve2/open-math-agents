import OMAReductions.R_Erdos1132_erdos_1132_parts_ii_R1

-- Credit: @Oceanswave
/-! Countable a.e.-intersection and reciprocal-precision bridge
(`Erdos1132.erdos_1132.parts.ii.R1.H1`). -/

open Filter MeasureTheory
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1132_erdos_1132_parts_ii_R1.H1 := by
  intro h2 x hx h_inj
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ Erdos1132.lebesgueFunction n x t := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 1 ≤ m
    · have hinner : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
            (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ Erdos1132.lebesgueFunction n x t := by
        rw [ae_all_iff]
        exact fun N => h2 x hx h_inj m hm N
      exact hinner.mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  filter_upwards [hae] with t ht ε hε
  set m : ℕ := max 1 ⌈1 / ε⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / ε ≤ (m : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hm_pos]
    linarith
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hbound⟩ := ht m hm1 (max N 1)
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  refine ⟨n, hnN, ?_⟩
  have hmono : (2 / Real.pi - ε) * Real.log (n : ℝ) ≤ (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) := by
    nlinarith
  exact hmono.trans hbound
