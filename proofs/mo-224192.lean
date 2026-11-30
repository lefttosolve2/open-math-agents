import OMAStatements.S_mo_224192
import Mathlib

namespace OMA.B224192

open OMA.S_mo_224192

theorem sin_one (j : ℕ) : Real.sin (2 * index j * Real.pi * (1 / 2)) = 0 := by
  have : 2 * index j * Real.pi * (1 / 2) = ((j + 1 : ℕ) : ℝ) * Real.pi := by
    unfold index; push_cast; ring
  rw [this, Real.sin_nat_mul_pi]

theorem sin_two (j : ℕ) : Real.sin (4 * Real.pi * index j * (1 / 2)) = 0 := by
  have : 4 * Real.pi * index j * (1 / 2) = ((2 * j + 2 : ℕ) : ℝ) * Real.pi := by
    unfold index; push_cast; ring
  rw [this, Real.sin_nat_mul_pi]

theorem pair_zero (p : ℕ × ℕ) : pairTerm (1 / 2) (index p.1 + index p.2) (index p.1) = 0 := by
  unfold pairTerm
  have h1 : 2 * Real.pi * (index p.1 + index p.2 - index p.1) * (1 / 2)
      = ((p.2 + 1 : ℕ) : ℝ) * Real.pi := by
    unfold index; push_cast; ring
  have h2 : 2 * Real.pi * (index p.1 + index p.2 + index p.1) * (1 / 2)
      = ((2 * p.1 + p.2 + 3 : ℕ) : ℝ) * Real.pi := by
    unfold index; push_cast; ring
  rw [h1, h2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
  simp

theorem index_pos (j : ℕ) : 0 < index j := by
  unfold index; positivity

theorem summ_Z : Summable (fun j : ℕ => 1 / (index j) ^ 2) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr ?_
  intro j
  unfold index
  push_cast
  ring

theorem summ_C : Summable (fun j : ℕ => Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2) := by
  have hb : ∀ j : ℕ, ‖Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2‖ ≤ 1 / (index j) ^ 2 := by
    intro j
    have hp : 0 < (index j) ^ 2 := by have := index_pos j; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hp.le

  exact Summable.of_norm_bounded summ_Z hb

theorem CZ_nonneg :
    0 ≤ (∑' j : ℕ, Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2) +
      ∑' j : ℕ, 1 / (index j) ^ 2 := by
  have e : (∑' j : ℕ, Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2) +
      ∑' j : ℕ, 1 / (index j) ^ 2 =
      ∑' j : ℕ, (Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2 + 1 / (index j) ^ 2) := by
    first
      | exact (summ_C.tsum_add summ_Z).symm
      | exact (tsum_add summ_C summ_Z).symm
  rw [e]
  apply tsum_nonneg
  intro j
  have hp : 0 < (index j) ^ 2 := by have := index_pos j; positivity
  rw [← add_div]
  exact div_nonneg (by linarith [Real.neg_one_le_cos (2 * index j * Real.pi * (1 / 2))]) hp.le

end OMA.B224192

open OMA.S_mo_224192 OMA.B224192 in
theorem OMA.solution : type_of% @OMA.S_mo_224192.main := by
  intro h
  have hne : ∀ n : ℤ, (1 / 2 : ℝ) ≠ (n : ℝ) := by
    intro n hn
    have a : (0 : ℝ) < n := by rw [← hn]; norm_num
    have b : (n : ℝ) < 1 := by rw [← hn]; norm_num
    have a' : (0 : ℤ) < n := by exact_mod_cast a
    have b' : n < (1 : ℤ) := by exact_mod_cast b
    omega
  have h1 := h (1 / 2) hne
  have hint : (∫ x in (0 : ℝ)..(1 / 2), Int.fract x * (⌊x⌋ : ℝ)) = 0 := by
    have : (∫ x in (0 : ℝ)..(1 / 2), Int.fract x * (⌊x⌋ : ℝ)) = ∫ x in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, by linarith [hx.2]⟩
      simp [this]
    rw [this]
    simp
  rw [hint] at h1
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : displayed (1 / 2) = -1 / 16 -
      ((∑' j : ℕ, Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2) +
        ∑' j : ℕ, 1 / (index j) ^ 2) / (4 * Real.pi ^ 2) := by
    unfold displayed
    simp only [sin_one, sin_two, pair_zero, zero_div, tsum_zero, mul_zero, sub_zero, add_zero]
    field_simp
    ring
  have hnn := CZ_nonneg
  have : 0 ≤ ((∑' j : ℕ, Real.cos (2 * index j * Real.pi * (1 / 2)) / (index j) ^ 2) +
        ∑' j : ℕ, 1 / (index j) ^ 2) / (4 * Real.pi ^ 2) := div_nonneg hnn (by positivity)
  linarith
