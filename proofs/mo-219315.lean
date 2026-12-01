import OMAStatements.S_mo_219315

namespace OMA.X_mo_219315

noncomputable def θ (k j : ℕ) : ℝ := (2 * j + 1) * Real.pi / (2 * k)

lemma θ_mem {k j : ℕ} (hj : j < k) : θ k j ∈ Set.Ioo 0 Real.pi := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hjk : (2 * (j : ℝ) + 1) < 2 * k := by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    linarith
  unfold θ
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

noncomputable def r (k n j : ℕ) : ℝ := (1 + Real.cos (θ k j)) ^ ((n : ℝ)⁻¹)

lemma one_add_cos_pos {k j : ℕ} (hj : j < k) : 0 < 1 + Real.cos (θ k j) := by
  have h := θ_mem hj
  have : -1 < Real.cos (θ k j) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2
  linarith

lemma r_pow {k n j : ℕ} (hn : n ≠ 0) (hj : j < k) : r k n j ^ n = 1 + Real.cos (θ k j) :=
  Real.rpow_inv_natCast_pow (one_add_cos_pos hj).le hn

lemma r_pos {k n j : ℕ} (hj : j < k) : 0 < r k n j :=
  Real.rpow_pos_of_pos (one_add_cos_pos hj) _

lemma cos_k_θ {k j : ℕ} (hk : k ≠ 0) : Real.cos (k * θ k j) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have : (k : ℝ) * θ k j = (2 * (j : ℤ) + 1) * Real.pi / 2 := by
    unfold θ; push_cast; field_simp
  rw [this, Real.cos_eq_zero_iff]
  exact ⟨j, by push_cast; ring⟩

end OMA.X_mo_219315

open Polynomial OMA.X_mo_219315 in
theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hn0] at hw; exact zero_ne_one hw
  let z : ℕ → ℂ := fun j => ((r k n j : ℝ) : ℂ) * w
  have hzpow : ∀ j, j < k → z j ^ n - 1 = ((Real.cos (θ k j) : ℝ) : ℂ) := by
    intro j hj
    simp only [z, mul_pow, hw, mul_one]
    rw [← Complex.ofReal_pow, r_pow hn0 hj]
    push_cast; ring
  have hinj : Set.InjOn z (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : ((r k n i : ℝ) : ℂ) = ((r k n j : ℝ) : ℂ) := mul_right_cancel₀ hw0 hij
    have h2 : r k n i = r k n j := by exact_mod_cast h1
    have h3 : Real.cos (θ k i) = Real.cos (θ k j) := by
      have := congrArg (· ^ n) h2
      simp only [r_pow hn0 hi, r_pow hn0 hj] at this
      linarith
    have h4 : θ k i = θ k j :=
      Real.injOn_cos ⟨(θ_mem hi).1.le, (θ_mem hi).2.le⟩ ⟨(θ_mem hj).1.le, (θ_mem hj).2.le⟩ h3
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    unfold θ at h4
    field_simp at h4
    have : (i : ℝ) = j := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  refine ⟨(Finset.range k).image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨?_, r k n j, r_pos hj, rfl⟩
    rw [eval_comp]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [hzpow j hj, Complex.ofReal_cos]
    have := Polynomial.Chebyshev.T_complex_cos (θ := ((θ k j : ℝ) : ℂ)) (k : ℤ)
    rw [this]
    have h := cos_k_θ (j := j) hk0
    have : ((k : ℤ) : ℂ) * ((θ k j : ℝ) : ℂ) = ((k * θ k j : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_cos, h, Complex.ofReal_zero]
