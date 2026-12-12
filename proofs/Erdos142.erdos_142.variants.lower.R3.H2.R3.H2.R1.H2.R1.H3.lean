import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1
import Mathlib

open Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro A β R hA hβ hβ1
  have h2A : 0 < 2 * A := by linarith
  have hB : 1 < 1 / β := by rw [lt_div_iff₀ hβ]; linarith
  have hBpos : 0 < 1 / β := by positivity
  have hpw : 0 < (2 * A) ^ (1 / β) := rpow_pos_of_pos h2A _
  refine ⟨1 / β, 1 / (2 * (2 * A) ^ (1 / β)), hB, by positivity, ?_⟩
  have htend : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_ge_atTop (2 * R), htend.eventually_ge_atTop (4 * A)]
    with N hN1 hN2 α hα hα1 hlt
  set L := log (log (N : ℝ)) with hL
  set m := max 2 (log (2 / α)) with hm
  have hLpos : 0 < L := by linarith
  have hm2 : (2 : ℝ) ≤ m := le_max_left _ _
  have hmpos : 0 < m := by linarith
  set u := (L / (2 * A)) ^ (1 / β) with hu
  have hbase : 2 ≤ L / (2 * A) := by rw [le_div_iff₀ h2A]; linarith
  have hbase0 : 0 ≤ L / (2 * A) := by linarith
  have hu2 : 2 ≤ u := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
      _ ≤ 2 ^ (1 / β) := rpow_le_rpow_of_exponent_le (by norm_num) hB.le
      _ ≤ u := rpow_le_rpow (by norm_num) hbase hBpos.le
  have hmu : u < m := by
    by_contra hcon
    have hle : m ≤ u := not_lt.mp hcon
    have h1 : m ^ β ≤ u ^ β := rpow_le_rpow hmpos.le hle hβ.le
    have h2 : u ^ β = L / (2 * A) := by
      rw [hu, ← rpow_mul hbase0]
      have : 1 / β * β = 1 := by field_simp
      rw [this, rpow_one]
    rw [h2, le_div_iff₀ h2A] at h1
    nlinarith
  have hlog : u < log (2 / α) := by
    rcases lt_max_iff.mp hmu with h | h
    · linarith
    · exact h
  have h2α : 0 < 2 / α := by positivity
  have hexp : exp u < 2 / α := (lt_log_iff_exp_lt h2α).mp hlog
  have hαlt : α * exp u < 2 := by
    rw [lt_div_iff₀ hα] at hexp
    linarith
  have hrew : -(1 / (2 * (2 * A) ^ (1 / β))) * L ^ (1 / β) = -(u / 2) := by
    rw [hu, div_rpow hLpos.le h2A.le]
    field_simp
  rw [hrew]
  have he2 : 2 ≤ exp (u / 2) := by
    have h1 : (1 : ℝ) ≤ u / 2 := by linarith
    have h2 : exp 1 ≤ exp (u / 2) := exp_le_exp.mpr h1
    have h3 := add_one_le_exp (1 : ℝ)
    linarith
  have hsplit : exp u = exp (u / 2) * exp (u / 2) := by
    rw [← exp_add]; congr 1; ring
  have hneg : exp (-(u / 2)) * exp (u / 2) = 1 := by
    rw [← exp_add]; simp
  have hp := exp_pos (u / 2)
  have hq := exp_pos (-(u / 2))
  rw [hsplit] at hαlt
  by_contra hcon
  have hgt : exp (-(u / 2)) < α := not_le.mp hcon
  have : exp (-(u / 2)) * (exp (u / 2) * exp (u / 2)) < α * (exp (u / 2) * exp (u / 2)) :=
    mul_lt_mul_of_pos_right hgt (by positivity)
  have h5 : exp (-(u / 2)) * (exp (u / 2) * exp (u / 2)) = exp (u / 2) := by
    rw [← mul_assoc, hneg, one_mul]
  linarith
