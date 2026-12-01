import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1.H2
  intro C
  have hlim0 : Tendsto (fun m : ℕ => (m : ℝ) ^ C / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num)
  have hlim : Tendsto (fun m : ℕ => (4 : ℝ) ^ C * ((m : ℝ) ^ C / (2 : ℝ) ^ m))
      atTop (𝓝 0) := by
    simpa using hlim0.const_mul ((4 : ℝ) ^ C)
  have hev : ∀ᶠ m : ℕ in atTop,
      (4 : ℝ) ^ C * ((m : ℝ) ^ C / (2 : ℝ) ^ m) ≤ 1 := by
    filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with m hm
    exact hm.le
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop C))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨hm_bound, hm_C⟩ := hm₀ m hm
  have hlin : 3 * m + C ≤ 4 * m := by omega
  have hpow_nat : (3 * m + C) ^ C ≤ (4 * m) ^ C := Nat.pow_le_pow_left hlin C
  have hpow_real : (((3 * m + C) ^ C : ℕ) : ℝ) ≤ (4 : ℝ) ^ C * (m : ℝ) ^ C := by
    calc
      (((3 * m + C) ^ C : ℕ) : ℝ) ≤ (((4 * m) ^ C : ℕ) : ℝ) := by exact_mod_cast hpow_nat
      _ = (4 : ℝ) ^ C * (m : ℝ) ^ C := by norm_num [Nat.cast_pow, mul_pow]
  have hden : 0 < (2 : ℝ) ^ m := by positivity
  have hbound : (4 : ℝ) ^ C * (m : ℝ) ^ C ≤ (2 : ℝ) ^ m := by
    calc
      (4 : ℝ) ^ C * (m : ℝ) ^ C =
          ((4 : ℝ) ^ C * ((m : ℝ) ^ C / (2 : ℝ) ^ m)) * (2 : ℝ) ^ m := by
            field_simp [hden.ne']
      _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hm_bound hden.le
      _ = (2 : ℝ) ^ m := by ring
  have hreal : (((3 * m + C) ^ C : ℕ) : ℝ) ≤ (((2 ^ m : ℕ) : ℝ)) := by
    simpa [Nat.cast_pow] using hpow_real.trans hbound
  exact_mod_cast hreal
