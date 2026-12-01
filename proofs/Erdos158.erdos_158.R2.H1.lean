import OMAReductions.R_Erdos158_erdos_158_R2

-- Step Erdos158.erdos_158.R2.H1: hypothesis H1 of reduction Erdos158.erdos_158.R2
-- Credit: @builtfirst-ops
-- H1 := (∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧       k ^ 2 * (A ∩ Set.Iio N).ncard ^ 2 < N) →     ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A →       liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0

open Filter

/-- If `k^2 c^2 < N` with `k ≥ 1`, then `c * N^(-1/2) < 1/k`. -/
theorem OMA.erdos158_step_bound (k c N : ℕ) (hk : 1 ≤ k) (h : k ^ 2 * c ^ 2 < N) :
    (c : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) < 1 / (k : ℝ) := by
  have hN : (0 : ℝ) < N := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast this
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN.le
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN
  have hpow : (N : ℝ) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hN.le]
    norm_num
  rw [hpow]
  have hR : ((k : ℝ) * c) ^ 2 < Real.sqrt (N : ℝ) ^ 2 := by
    rw [hsq, mul_pow]; exact_mod_cast h
  have hlt : (k : ℝ) * c < Real.sqrt (N : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 hspos.le hR
  rw [mul_one_div, div_lt_div_iff₀ hspos hkR, one_mul]
  linarith [hlt]

theorem OMA.solution : OMA.R_Erdos158_erdos_158_R2.H1 := by
  unfold OMA.R_Erdos158_erdos_158_R2.H1
  intro hyp A hA hB
  set f : ℕ → ℝ := fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) with hf
  have hnn : ∀ N, 0 ≤ f N := fun N => by
    simp only [hf]; positivity
  have hfreq : ∀ k : ℕ, 1 ≤ k → ∃ᶠ N in atTop, f N ≤ 1 / (k : ℝ) := by
    intro k hk
    rw [frequently_atTop]
    intro N₀
    obtain ⟨N, hN₀, hN⟩ := hyp A hA hB k N₀
    exact ⟨N, hN₀, (OMA.erdos158_step_bound k _ N hk hN).le⟩
  have hbdd : IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop f := by
    refine ⟨1, fun a ha => ?_⟩
    rw [eventually_map] at ha
    obtain ⟨N, hN1, hN2⟩ := ((hfreq 1 le_rfl).and_eventually ha).exists
    simp at hN1
    linarith
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have h1 := liminf_le_of_frequently_le (hfreq (k + 1) (by omega)) hbdd
    have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by push_cast; exact hk
    linarith
  · exact le_liminf_of_le hcobdd (Eventually.of_forall hnn)
