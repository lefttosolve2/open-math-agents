import OMAReductions.R_OeisA2_density_one_R1_H1_R1
import Mathlib

namespace OeisA2R1H1R1H1

open Filter
open scoped Classical

private theorem solve_H1 : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := m + 1
  have hk_pos : 1 ≤ k := Nat.succ_pos m
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (1 : ℝ) / (k : ℝ) < ε := by simpa [k] using hm
  obtain ⟨B, hB⟩ := hcore k hk_pos
  rw [eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hbB : B ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hnum : (({n : ℕ | OeisA2.a n = 1} ∩ Set.univ) ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card := by
    have hset : ({n : ℕ | OeisA2.a n = 1} ∩ Set.univ) ∩ Set.Iio b =
        (((Finset.range b).filter (fun n => OeisA2.a n = 1) : Finset ℕ) : Set ℕ) := by
      ext n
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset]
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    have hset : (Set.univ : Set ℕ) ∩ Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext n
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  unfold Set.partialDensity
  rw [hnum, hden]
  have hnat := hB b hbB
  have hreal : 2 * (k : ℝ) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) ≤
      ((k : ℝ) + 2) * (b : ℝ) := by
    have h1 : ((2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℕ) : ℝ) ≤
        (((k + 2) * b : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    exact h1
  have hdiv_le : (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) / (b : ℝ) ≤
      1 / 2 + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hb_rpos]
    have h1 : (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) * (2 * (k : ℝ)) ≤
        (1 / 2 + 1 / (k : ℝ)) * (b : ℝ) * (2 * (k : ℝ)) := by
      have hid : (1 / 2 + 1 / (k : ℝ)) * (b : ℝ) * (2 * (k : ℝ)) = ((k : ℝ) + 2) * (b : ℝ) := by
        field_simp [hk_rpos.ne']
      rw [hid]
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity : (0 : ℝ) < 2 * (k : ℝ))
  linarith

end OeisA2R1H1R1H1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 :=
  OeisA2R1H1R1H1.solve_H1
