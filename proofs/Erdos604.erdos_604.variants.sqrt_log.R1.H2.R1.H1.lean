import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
import Mathlib

/-!
# Erdos604.erdos_604.variants.sqrt_log.R1.H2.R1.H1

For each centre `x`, the reciprocal multiplicities of the distances from `x` sum to the number
of distinct distances from `x`. The real cutoff `m ≤ √(log n)` is weaker than the integer
cutoff `2 m ^ 2 ≤ Nat.log 2 n`, so the integer hypothesis applies, and
`Nat.log 2 n + 1 ≤ 3 log n` for `n ≥ 3` turns `n ^ 4 ≤ A (Nat.log 2 n + 1) S ^ 2` into
`n ^ 2 / (3 A √(log n)) ≤ S`.
-/

open Filter
open scoped EuclideanGeometry Finset

namespace OMA.P_Erdos604_sqrt_log_R1_H2_R1_H1

lemma sum_inv_card_fiber {α β : Type*} [DecidableEq β] (E : Finset α) (g : α → β) :
    ∑ y ∈ E, ((E.filter (fun z => g z = g y)).card : ℝ)⁻¹ = ((E.image g).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := E.image g) (g := g)
    (by intro y hy; exact Finset.mem_image_of_mem g hy)
    (fun y => ((E.filter (fun z => g z = g y)).card : ℝ)⁻¹)]
  rw [Finset.card_eq_sum_ones (E.image g), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have h1 : ∀ y ∈ E.filter (fun y => g y = b), ((E.filter (fun z => g z = g y)).card : ℝ)⁻¹ =
      ((E.filter (fun z => g z = b)).card : ℝ)⁻¹ := by
    intro y hy
    rw [(Finset.mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hne : (E.filter (fun z => g z = b)).Nonempty := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have h2 : ((E.filter (fun z => g z = b)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  rw [mul_inv_cancel₀ h2]
  simp

end OMA.P_Erdos604_sqrt_log_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  classical
  intro P ⟨A, hA, hev⟩
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨1 / (3 * (A : ℝ)), div_pos one_pos (by positivity), ?_⟩
  filter_upwards [hev, eventually_ge_atTop 3] with n hn hn3 B hP hcond
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hln : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have he : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) he
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have h' : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h
    calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 n) := by
          rw [Real.log_pow]
      _ ≤ Real.log n := Real.log_le_log (by positivity) h'
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hLle : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hcondN : ∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card
        ≤ n := by
    intro x hx
    refine le_trans ?_ (hcond x hx)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have h2 : 2 * (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2
        ≤ Nat.log 2 n := by exact_mod_cast hy.2
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith))
  have h4 := hn B hP hcondN
  have hT : ∑ x ∈ B, ∑ y ∈ B.erase x,
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹ =
      ((∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    convert OMA.P_Erdos604_sqrt_log_R1_H2_R1_H1.sum_inv_card_fiber (B.erase x)
      (fun y => dist y x) using 3
  generalize hSdef : (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card) = S at h4 hT
  rw [hT]
  have h4r : (n : ℝ) ^ 4 ≤ A * ((Nat.log 2 n : ℝ) + 1) * (S : ℝ) ^ 2 := by exact_mod_cast h4
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have key : (n : ℝ) ^ 4 ≤ 3 * A * Real.log n * (S : ℝ) ^ 2 := by
    refine le_trans h4r ?_
    have : (Nat.log 2 n : ℝ) + 1 ≤ 3 * Real.log n := by linarith
    have hS2 : (0 : ℝ) ≤ (S : ℝ) ^ 2 := by positivity
    calc A * ((Nat.log 2 n : ℝ) + 1) * (S : ℝ) ^ 2 ≤ A * (3 * Real.log n) * (S : ℝ) ^ 2 := by
          gcongr
      _ = 3 * A * Real.log n * (S : ℝ) ^ 2 := by ring
  have hs0 : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt (Real.log n) ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ hs0]
  have hc0 : 0 < 1 / (3 * (A : ℝ)) := div_pos one_pos (by positivity)
  have hc1 : 1 / (3 * (A : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hsq : (1 / (3 * (A : ℝ)) * (n : ℝ) ^ 2) ^ 2 ≤ ((S : ℝ) * Real.sqrt (Real.log n)) ^ 2 := by
    have hlS : 0 ≤ Real.log n * (S : ℝ) ^ 2 := by positivity
    calc (1 / (3 * (A : ℝ)) * (n : ℝ) ^ 2) ^ 2 = (1 / (3 * (A : ℝ))) ^ 2 * (n : ℝ) ^ 4 := by ring
      _ ≤ (1 / (3 * (A : ℝ))) ^ 2 * (3 * A * Real.log n * (S : ℝ) ^ 2) := by gcongr
      _ = (1 / (3 * (A : ℝ))) * (Real.log n * (S : ℝ) ^ 2) := by field_simp
      _ ≤ 1 * (Real.log n * (S : ℝ) ^ 2) := by gcongr
      _ = ((S : ℝ) * Real.sqrt (Real.log n)) ^ 2 := by rw [mul_pow, hs2]; ring
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
