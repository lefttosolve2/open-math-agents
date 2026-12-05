import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1
import Mathlib

/-- From `P ^ (m - 1) ≤ c ^ m` with `ε * m ≥ 1` and `P ≥ 1` one gets `P ^ (1 - ε) ≤ c`. -/
theorem OMA.root_lower2 (ε : ℝ) (P c m : ℕ) (hP : 1 ≤ P) (hm : m ≠ 0) (hεm : 1 ≤ ε * m)
    (h : P ^ (m - 1) ≤ c ^ m) : (P : ℝ) ^ (1 - ε) ≤ c := by
  by_contra hcon
  push_neg at hcon
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h1 : (c : ℝ) ^ m < ((P : ℝ) ^ (1 - ε)) ^ m := pow_lt_pow_left₀ hcon hc hm
  have h2 : ((P : ℝ) ^ (1 - ε)) ^ m = (P : ℝ) ^ ((1 - ε) * m) := by
    rw [← Real.rpow_natCast ((P : ℝ) ^ (1 - ε)) m, ← Real.rpow_mul (by linarith)]
  have h3 : (P : ℝ) ^ ((1 - ε) * m) ≤ (P : ℝ) ^ (((m - 1 : ℕ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP' (by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm), Nat.cast_one]
      nlinarith)
  rw [Real.rpow_natCast] at h3
  have h4 : ((P : ℝ)) ^ (m - 1) ≤ (c : ℝ) ^ m := by exact_mod_cast h
  rw [h2] at h1
  linarith

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  have hm2 : 2 ≤ max 2 m0 := le_max_left _ _
  have hmm0 : (m0 : ℝ) ≤ ((max 2 m0 : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 m0
  have hεm : 1 ≤ ε * ((max 2 m0 : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ hε).mp hm0
    have h2 := mul_le_mul_of_nonneg_left hmm0 hε.le
    linarith
  obtain ⟨K, hK⟩ := h (max 2 m0) hm2
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hsub, hcard, hS⟩ := hK k hk
  refine ⟨A, hsub, ?_, hS⟩
  exact OMA.root_lower2 ε (2 ^ k) A.card (max 2 m0) Nat.one_le_two_pow (by omega) hεm hcard
