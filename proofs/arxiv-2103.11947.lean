import OMAStatements.S_arxiv_2103_11947
import Mathlib

lemma OMA.poisson_aux (q φ : ℝ) (hq : |q| < 1) :
    (∑' n : ℤ, (q : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) =
      (1 - (q : ℂ) ^ 2) / (1 - 2 * q * (Real.cos φ : ℂ) + (q : ℂ) ^ 2) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (q : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (q : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hzn : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact hq
  have hwn : ‖w‖ < 1 := by
    have hneg : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hw, hneg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact hq
  have h1 : ∀ n : ℕ, (q : ℂ) ^ (n : ℤ).natAbs *
      Complex.exp ((((n : ℤ) : ℂ)) * (φ : ℂ) * Complex.I) = z ^ n := by
    intro n
    have he : (((n : ℤ) : ℂ)) * (φ : ℂ) * Complex.I = (n : ℂ) * ((φ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [he, hz, mul_pow, ← Complex.exp_nat_mul, Int.natAbs_natCast]
  have h2 : ∀ n : ℕ, (q : ℂ) ^ (-((n : ℤ) + 1)).natAbs *
      Complex.exp ((((-((n : ℤ) + 1) : ℤ) : ℂ)) * (φ : ℂ) * Complex.I) = w * w ^ n := by
    intro n
    have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have he : (((-((n : ℤ) + 1) : ℤ) : ℂ)) * (φ : ℂ) * Complex.I =
        ((n + 1 : ℕ) : ℂ) * (-(φ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [he, hna, ← pow_succ', hw, mul_pow, ← Complex.exp_nat_mul]
  have hs1 : HasSum (fun n : ℕ => (q : ℂ) ^ (n : ℤ).natAbs *
      Complex.exp ((((n : ℤ) : ℂ)) * (φ : ℂ) * Complex.I)) (1 - z)⁻¹ := by
    simp only [h1]
    exact hasSum_geometric_of_norm_lt_one hzn
  have hs2 : HasSum (fun n : ℕ => (q : ℂ) ^ (-((n : ℤ) + 1)).natAbs *
      Complex.exp ((((-((n : ℤ) + 1) : ℤ) : ℂ)) * (φ : ℂ) * Complex.I)) (w * (1 - w)⁻¹) := by
    simp only [h2]
    exact (hasSum_geometric_of_norm_lt_one hwn).mul_left w
  have hs := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => (q : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) hs1 hs2
  rw [hs.tsum_eq]
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hzw : z * w = (q : ℂ) ^ 2 := by
    rw [hz, hw]
    linear_combination (q : ℂ) ^ 2 * hexp
  have hsum : z + w = 2 * q * (Real.cos φ : ℂ) := by
    rw [hz, hw, Complex.ofReal_cos, Complex.cos]
    ring
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have hz' : z = 1 := by linear_combination (-1 : ℂ) * h
    rw [hz', norm_one] at hzn
    exact lt_irrefl _ hzn
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have hw' : w = 1 := by linear_combination (-1 : ℂ) * h
    rw [hw', norm_one] at hwn
    exact lt_irrefl _ hwn
  have hden : 1 - 2 * q * (Real.cos φ : ℂ) + (q : ℂ) ^ 2 = (1 - z) * (1 - w) := by
    linear_combination hsum - hzw
  rw [hden, ← hzw]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  exact OMA.poisson_aux q (2 * Real.pi * θ) hq
