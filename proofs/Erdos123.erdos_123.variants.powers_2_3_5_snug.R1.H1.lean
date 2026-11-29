import OMAReductions.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1

-- Credit: @Oceanswave
/-! 5-smooth submonoid unpacking and cleared-denominator snugness bridge
(`Erdos123.erdos_123.variants.powers_2_3_5_snug.R1.H1`). -/

open Filter Submonoid
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1 := by
  intro h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 (k + 1) (by omega)
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  obtain ⟨A, hsmooth, hsnug, hsum⟩ := hN n hnN
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  refine ⟨A, ?_, ⟨hAne, ?_⟩, hsum⟩
  · intro x hx
    obtain ⟨a, b, c, rfl⟩ := hsmooth x (Finset.mem_coe.mp hx)
    refine Set.mem_mul.mpr ⟨2 ^ a * 3 ^ b, ?_, 5 ^ c, ⟨c, rfl⟩, rfl⟩
    exact Set.mem_mul.mpr ⟨2 ^ a, ⟨a, rfl⟩, 3 ^ b, ⟨b, rfl⟩, rfl⟩
  · intro y hy
    have hmin_mem : A.min' hAne ∈ A := Finset.min'_mem A hAne
    have hlt_nat : (k + 1) * y < (k + 1 + 1) * A.min' hAne := hsnug (A.min' hAne) hmin_mem y hy
    have hlt_r : ((k + 1 : ℕ) : ℝ) * (y : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) * (A.min' hAne : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) * (y : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) * (A.min' hAne : ℝ) := by
        exact_mod_cast hlt_nat
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
      simpa [Nat.cast_add, Nat.cast_one] using hk.le
    have hmin_nn : (0 : ℝ) ≤ (A.min' hAne : ℝ) := by positivity
    have hdiv : (y : ℝ) < (1 + 1 / ((k + 1 : ℕ) : ℝ)) * (A.min' hAne : ℝ) := by
      rw [show (1 + 1 / ((k + 1 : ℕ) : ℝ)) * (A.min' hAne : ℝ) =
          ((((k + 1 : ℕ) : ℝ) + 1) * (A.min' hAne : ℝ)) / ((k + 1 : ℕ) : ℝ) by
        field_simp]
      exact (lt_div_iff₀ hk_pos).mpr (by linarith)
    nlinarith
