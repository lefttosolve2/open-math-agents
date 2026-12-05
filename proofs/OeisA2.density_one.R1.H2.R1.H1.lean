import OMAReductions.R_OeisA2_density_one_R1_H2_R1
import Mathlib

namespace OMA.R_OeisA2_density_one_R1_H2_R1

open Filter

lemma oeisA2_partialDensity_eq_count (b : ℕ) :
    ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b =
      ((((Finset.range b).filter fun n => OeisA2.a n = 1).card : ℝ) / (b : ℝ)) := by
  rw [Set.partialDensity]
  congr 1
  · congr 1
    have hset : (({n : ℕ | OeisA2.a n = 1} : Set ℕ) ∩ Set.univ) ∩ Set.Iio b =
        (((Finset.range b).filter fun n => OeisA2.a n = 1) : Set ℕ) := by
      ext n
      simp [Finset.mem_range, Set.mem_Iio, and_comm]
    rw [hset, Set.ncard_coe_finset]
  · have hden : (Set.univ ∩ Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext n
      simp [Set.mem_Iio]
    rw [hden, Set.ncard_coe_finset, Finset.card_range]

lemma half_sub_inv_le_count_div (c b k : ℕ) (hk : 1 ≤ k) (hb : 0 < b)
    (h : k * b ≤ 2 * (k * c + b)) :
    (1 / 2 - 1 / (k : ℝ)) ≤ (c : ℝ) / (b : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hr : (k : ℝ) * (b : ℝ) ≤ 2 * ((k : ℝ) * (c : ℝ) + (b : ℝ)) := by
    exact_mod_cast h
  have hden : 0 < 2 * (k : ℝ) * (b : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hr hden.le
  have hleft : (k : ℝ) * (b : ℝ) / (2 * (k : ℝ) * (b : ℝ)) = 1 / 2 := by
    field_simp [hkR.ne', hbR.ne']
  have hright : 2 * ((k : ℝ) * (c : ℝ) + (b : ℝ)) / (2 * (k : ℝ) * (b : ℝ)) =
      (c : ℝ) / (b : ℝ) + 1 / (k : ℝ) := by
    field_simp [hkR.ne', hbR.ne']
  rw [hleft, hright] at hdiv
  linarith

theorem density_lower_bridge : H1 := by
  intro hbound ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / ε)
  have hkR : 0 < (k : ℝ) := by
    have hpos : 0 < (1 : ℝ) / ε := by positivity
    exact lt_trans hpos hk
  have hkpos : 0 < k := by exact_mod_cast hkR
  obtain ⟨B, hB⟩ := hbound k (Nat.succ_le_of_lt hkpos)
  filter_upwards [Filter.eventually_atTop.2 ⟨max B 1, fun b hb => hb⟩] with b hb
  have hbB : B ≤ b := le_trans (Nat.le_max_left B 1) hb
  have hb1 : 1 ≤ b := le_trans (Nat.le_max_right B 1) hb
  have hbpos : 0 < b := Nat.succ_le_iff.mp hb1
  let c : ℕ := ((Finset.range b).filter fun n => OeisA2.a n = 1).card
  have hbase : (1 / 2 - 1 / (k : ℝ)) ≤ (c : ℝ) / (b : ℝ) :=
    half_sub_inv_le_count_div c b k (Nat.succ_le_of_lt hkpos) hbpos (hB b hbB)
  have hkinv : 1 / (k : ℝ) < ε := (one_div_lt hkR hε).mpr hk
  have hpd : ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b =
      (c : ℝ) / (b : ℝ) := by
    dsimp [c]
    exact oeisA2_partialDensity_eq_count b
  rw [hpd]
  linarith

end OMA.R_OeisA2_density_one_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 :=
  OMA.R_OeisA2_density_one_R1_H2_R1.density_lower_bridge
