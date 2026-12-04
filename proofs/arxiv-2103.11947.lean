import OMAStatements.S_arxiv_2103_11947
import Mathlib

/-!
Put z = exp (2 pi theta i), a = q z and b = q / z, both of norm |q| < 1. The terms with index k at
least 0 are a ^ k and the terms with index -(k+1) are b ^ (k+1), so the bilateral series splits into
two geometric series with sum 1/(1-a) + b/(1-b) = (1 - a b)/((1-a)(1-b)). Since a b = q^2 and
a + b = 2 q cos (2 pi theta), this is the Poisson kernel on the right-hand side.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact Complex.exp_ne_zero _
  have hznorm : ‖z‖ = 1 := by
    rw [hz]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hcos : 2 * (Real.cos (2 * Real.pi * θ) : ℂ) = z + z⁻¹ := by
    rw [Complex.ofReal_cos, Complex.two_cos, hz, ← Complex.exp_neg, neg_mul]
  have hqn : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have ha : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, hznorm, mul_one]
    exact hqn
  have hb : ‖(q : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hznorm, inv_one, mul_one]
    exact hqn
  have hpos : ∀ k : ℕ, OMA.S_arxiv_2103_11947.spectralTerm q θ k = ((q : ℂ) * z) ^ k := by
    intro k
    rw [OMA.S_arxiv_2103_11947.spectralTerm, Int.natAbs_natCast, Int.cast_natCast,
      mul_assoc (k : ℂ), Complex.exp_nat_mul, ← hz, mul_pow]
  have hneg : ∀ k : ℕ, OMA.S_arxiv_2103_11947.spectralTerm q θ (-((k : ℤ) + 1)) =
      ((q : ℂ) * z⁻¹) * ((q : ℂ) * z⁻¹) ^ k := by
    intro k
    have e1 : (-((k : ℤ) + 1)).natAbs = k + 1 := by
      rw [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast]
    have e2 : (((-((k : ℤ) + 1) : ℤ) : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
        ((k + 1 : ℕ) : ℂ) * (-(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [OMA.S_arxiv_2103_11947.spectralTerm, e1, e2, Complex.exp_nat_mul, Complex.exp_neg, ← hz]
    ring
  have h1 : HasSum (fun k : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ k)
      (1 - (q : ℂ) * z)⁻¹ := by
    have hf : (fun k : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ k) =
        fun k : ℕ => ((q : ℂ) * z) ^ k := funext hpos
    rw [hf]
    exact hasSum_geometric_of_norm_lt_one ha
  have h2 : HasSum (fun k : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ (-((k : ℤ) + 1)))
      ((q : ℂ) * z⁻¹ * (1 - (q : ℂ) * z⁻¹)⁻¹) := by
    have hf : (fun k : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ (-((k : ℤ) + 1))) =
        fun k : ℕ => ((q : ℂ) * z⁻¹) * ((q : ℂ) * z⁻¹) ^ k := funext hneg
    rw [hf]
    exact (hasSum_geometric_of_norm_lt_one hb).mul_left ((q : ℂ) * z⁻¹)
  have ne1 : (1 : ℂ) - q * z ≠ 0 := by
    intro h
    have h' : (q : ℂ) * z = 1 := by linear_combination -h
    rw [h', norm_one] at ha
    exact lt_irrefl _ ha
  have ne2 : (1 : ℂ) - q * z⁻¹ ≠ 0 := by
    intro h
    have h' : (q : ℂ) * z⁻¹ = 1 := by linear_combination -h
    rw [h', norm_one] at hb
    exact lt_irrefl _ hb
  have hden : (1 - 2 * q * (Real.cos (2 * Real.pi * θ) : ℂ) + (q : ℂ) ^ 2) =
      (1 - (q : ℂ) * z) * (1 - (q : ℂ) * z⁻¹) := by
    linear_combination (-(q : ℂ)) * hcos - (q : ℂ) ^ 2 * hzz
  have i1 : (1 - (q : ℂ) * z)⁻¹ * (1 - (q : ℂ) * z) = 1 := inv_mul_cancel₀ ne1
  have i2 : (1 - (q : ℂ) * z⁻¹)⁻¹ * (1 - (q : ℂ) * z⁻¹) = 1 := inv_mul_cancel₀ ne2
  rw [(HasSum.of_nat_of_neg_add_one (f := OMA.S_arxiv_2103_11947.spectralTerm q θ) h1 h2).tsum_eq,
    hden, eq_div_iff (mul_ne_zero ne1 ne2)]
  linear_combination (1 - (q : ℂ) * z⁻¹) * i1 + (q : ℂ) * z⁻¹ * (1 - (q : ℂ) * z) * i2 -
    (q : ℂ) ^ 2 * hzz
