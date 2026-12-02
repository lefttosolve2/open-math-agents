import OMAStatements.S_mo_219315
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hw; exact zero_ne_one hw
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  set θ : ℕ → ℝ := fun j => (2*j+1)*Real.pi/(2*k) with hθ
  have hmem : ∀ j, j < k → θ j ∈ Set.Icc 0 Real.pi := by
    intro j hj
    have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
    constructor
    · positivity
    · rw [hθ]; dsimp only
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  set r : ℕ → ℝ := fun j => (1 + Real.cos (θ j)) ^ ((n:ℝ)⁻¹) with hr
  have hrn : ∀ j, (r j)^n = 1 + Real.cos (θ j) := by
    intro j
    have := Real.neg_one_le_cos (θ j)
    exact Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hrpos : ∀ j, j < k → 0 < r j := by
    intro j hj
    have h1 : Real.cos (θ j) ≠ -1 := by
      intro h
      have := Real.injOn_cos (hmem j hj) ⟨Real.pi_pos.le, le_refl _⟩ (by rw [h, Real.cos_pi])
      have h2 : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
      rw [hθ] at this; dsimp only at this
      field_simp at this
      nlinarith [Real.pi_pos]
    have := Real.neg_one_le_cos (θ j)
    have : 0 < 1 + Real.cos (θ j) := by
      have := lt_of_le_of_ne this (Ne.symm h1); linarith
    exact Real.rpow_pos_of_pos this _
  refine ⟨(Finset.range k).image (fun j => (r j : ℂ) * w), ?_, ?_⟩
  · refine (Finset.card_image_of_injOn ?_).trans (Finset.card_range k)
    · intro a ha b hb h
      have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
      have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
      have h' : (r a : ℂ) = r b := mul_right_cancel₀ hw0 h
      have h'' : r a = r b := by exact_mod_cast h'
      have : Real.cos (θ a) = Real.cos (θ b) := by
        rw [← add_right_inj 1, ← hrn, ← hrn, h'']
      have := Real.injOn_cos (hmem a ha) (hmem b hb) this
      rw [hθ] at this; dsimp only at this
      field_simp at this
      have : (a:ℝ) = b := by nlinarith [Real.pi_pos]
      exact_mod_cast this
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    have hj := Finset.mem_range.1 hj
    refine ⟨?_, r j, hrpos j hj, rfl⟩
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have : ((r j : ℂ) * w)^n - 1 = (Real.cos (θ j) : ℂ) := by
      rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, hrn]; push_cast; ring
    rw [this, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos, Complex.cos_eq_zero_iff]
    refine ⟨j, ?_⟩
    rw [hθ]; dsimp only
    push_cast
    have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
