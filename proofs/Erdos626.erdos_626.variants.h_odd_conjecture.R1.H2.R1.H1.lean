import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

-- Step Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1
-- Credit: @Whiteoak789

theorem OMA.Erdos626Step.key (m r n hv : ℕ) (hm : 5 ≤ m) (hr : m + 1 ≤ r) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 1 / (r : ℝ) ≤ ε)
    (h : n ^ (2 * r - (m + 1)) ≤ hv ^ (r * (m + 1))) :
    (n : ℝ) ^ (2 / ((m : ℝ) + 1) - ε) ≤ (hv : ℝ) := by
  have hr0' : 0 < r := by omega
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0'
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < (r : ℝ) * ((m : ℝ) + 1) := mul_pos hr0 hm1
  have hA : ((2 * r - (m + 1) : ℕ) : ℝ) = 2 * (r : ℝ) - ((m : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hreal : (n : ℝ) ^ ((2 * r - (m + 1) : ℕ) : ℝ) ≤ (hv : ℝ) ^ (((r * (m + 1)) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast h
  have hroot := Real.rpow_le_rpow (by positivity) hreal (le_of_lt (inv_pos.mpr hB))
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hroot
  have hc : (((r * (m + 1)) : ℕ) : ℝ) * ((r : ℝ) * ((m : ℝ) + 1))⁻¹ = 1 := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; exact mul_inv_cancel₀ hB.ne'
  rw [hc, Real.rpow_one, hA] at hroot
  refine le_trans ?_ hroot
  apply Real.rpow_le_rpow_of_exponent_le hn1
  have hval : (2 * (r : ℝ) - ((m : ℝ) + 1)) * ((r : ℝ) * ((m : ℝ) + 1))⁻¹
      = 2 / ((m : ℝ) + 1) - 1 / (r : ℝ) := by
    field_simp
  rw [hval]
  linarith

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  intro H m hm hm5 ε hε
  obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / ε)
  set r := max r0 (m + 1) with hrdef
  have hr : m + 1 ≤ r := le_max_right _ _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrε : 1 / (r : ℝ) ≤ ε := by
    have h1 : (r0 : ℝ) ≤ r := by exact_mod_cast le_max_left _ _
    rw [div_le_iff₀ hrpos]
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hr0 h1)
    linarith
  obtain ⟨N, hN⟩ := H m hm hm5 r hr
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  exact OMA.Erdos626Step.key m r n _ hm5 hr (by omega) ε hrε (hN n (by omega))
