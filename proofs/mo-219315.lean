import OMAStatements.S_mo_219315
import Mathlib

open Polynomial

theorem OMA.P219315.apos (k j : ℕ) (hk : 1 ≤ k) (hj : j < k) :
    0 < 1 + Real.cos ((2 * j + 1) * Real.pi / (2 * k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 ≤ (2 * (j : ℝ) + 1) * Real.pi / (2 * k) := by positivity
  have h2 : (2 * (j : ℝ) + 1) * Real.pi / (2 * k) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : (2 * (j : ℝ) + 1) < 2 * k := by
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      linarith
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h1 le_rfl h2
  rw [Real.cos_pi] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  have hn0 : n ≠ 0 := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hw
    exact zero_ne_one hw
  let a : ℕ → ℝ := fun j => 1 + Real.cos ((2 * j + 1) * Real.pi / (2 * k))
  let r : ℕ → ℝ := fun j => a j ^ ((n : ℝ)⁻¹)
  have hrn : ∀ j, j < k → r j ^ n = a j := fun j hj =>
    Real.rpow_inv_natCast_pow (OMA.P219315.apos k j hk hj).le hn0
  have hrpos : ∀ j, j < k → 0 < r j := fun j hj =>
    Real.rpow_pos_of_pos (OMA.P219315.apos k j hk hj) _
  refine ⟨(Finset.range k).image (fun j => (r j : ℂ) * w), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : (r i : ℂ) = r j := mul_right_cancel₀ hw0 hij
    have h2 : r i = r j := by exact_mod_cast h1
    have h3 : a i = a j := by rw [← hrn i hi, ← hrn j hj, h2]
    have h4 : Real.cos ((2 * i + 1) * Real.pi / (2 * k)) =
        Real.cos ((2 * j + 1) * Real.pi / (2 * k)) := by
      have := h3; simp only [a] at this; linarith
    have mem : ∀ m : ℕ, m < k → (2 * (m : ℝ) + 1) * Real.pi / (2 * k) ∈ Set.Icc 0 Real.pi := by
      intro m hm
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
        nlinarith [Real.pi_pos]
    have h5 := Real.injOn_cos (mem i hi) (mem j hj) h4
    have h6 : (2 * (i : ℝ) + 1) = 2 * j + 1 := by
      field_simp at h5
      nlinarith [Real.pi_pos, h5]
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hj
    refine ⟨?_, r j, hrpos j hj, rfl⟩
    rw [eval_comp]
    have hz : eval ((r j : ℂ) * w) (X ^ n - 1 : ℂ[X]) =
        Complex.cos (((2 * j + 1) * Real.pi / (2 * k) : ℝ)) := by
      simp only [eval_sub, eval_pow, eval_X, eval_one]
      rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, hrn j hj, ← Complex.ofReal_cos]
      simp only [a]
      push_cast
      ring
    rw [hz, Polynomial.Chebyshev.T_complex_cos]
    rw [Complex.cos_eq_zero_iff]
    refine ⟨j, ?_⟩
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast
    field_simp
