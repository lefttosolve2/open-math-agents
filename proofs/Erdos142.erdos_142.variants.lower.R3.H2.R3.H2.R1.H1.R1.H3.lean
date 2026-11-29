import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1
import Mathlib


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1.H3 := by
  intro A β R hA hβ0 hβ1
  have hB : 1 < 1 / β := by rw [lt_div_iff₀ hβ0]; linarith
  refine ⟨1 / β, (2 * A) ^ (-(1 / β)) / 2, hB, by positivity, ?_⟩
  have htend : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_ge_atTop (max (2 * R) (max (4 * A) 1))] with N hN α hα0 hα1 hlt
  generalize Real.log (Real.log (N : ℝ)) = L at hN hlt ⊢
  have h1 : 2 * R ≤ L := le_trans (le_max_left _ _) hN
  have h2 : 4 * A ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h3 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : 0 < max 2 (Real.log (2 / α)) := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hx1 : 2 ≤ L / (2 * A) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hmβ : L / (2 * A) < (max 2 (Real.log (2 / α))) ^ β := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hX : (L / (2 * A)) ^ (1 / β) < max 2 (Real.log (2 / α)) := by
    calc (L / (2 * A)) ^ (1 / β) < ((max 2 (Real.log (2 / α))) ^ β) ^ (1 / β) :=
          Real.rpow_lt_rpow (by positivity) hmβ (by positivity)
      _ = max 2 (Real.log (2 / α)) := by
          rw [← Real.rpow_mul hm0.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have hX2 : 2 ≤ (L / (2 * A)) ^ (1 / β) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L / (2 * A)) hB.le
    rw [Real.rpow_one] at this
    linarith
  have hmlog : (L / (2 * A)) ^ (1 / β) < Real.log (2 / α) := by
    rcases max_cases 2 (Real.log (2 / α)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hX; linarith
    · rw [h] at hX; exact hX
  have hXeq : (L / (2 * A)) ^ (1 / β) = 2 * ((2 * A) ^ (-(1 / β)) / 2 * L ^ (1 / β)) := by
    rw [Real.div_rpow (by linarith) (by positivity), Real.rpow_neg (by positivity)]
    field_simp
  have hα : α < 2 * Real.exp (-(L / (2 * A)) ^ (1 / β)) := by
    have h2α : 0 < 2 / α := by positivity
    have : Real.exp ((L / (2 * A)) ^ (1 / β)) < 2 / α := by
      calc Real.exp ((L / (2 * A)) ^ (1 / β)) < Real.exp (Real.log (2 / α)) :=
            Real.exp_lt_exp.mpr hmlog
        _ = 2 / α := Real.exp_log h2α
    rw [lt_div_iff₀ hα0] at this
    rw [Real.exp_neg]
    have he := Real.exp_pos ((L / (2 * A)) ^ (1 / β))
    rw [← div_eq_mul_inv, lt_div_iff₀ he]
    linarith
  obtain ⟨t, ht_def⟩ : ∃ t, t = (2 * A) ^ (-(1 / β)) / 2 * L ^ (1 / β) := ⟨_, rfl⟩
  rw [← ht_def] at hXeq
  rw [hXeq] at hα hX2
  have ht : 1 ≤ t := by linarith
  have he2 : Real.exp (-t) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp t])
  have hsplit : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-t)
  have hfin : α ≤ Real.exp (-t) := by rw [hsplit] at hα; nlinarith
  convert hfin using 2
  rw [ht_def]
  ring
