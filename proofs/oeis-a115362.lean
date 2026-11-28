import OMAStatements.S_oeis_a115362
import Mathlib.Tactic.NormNum

namespace A115362

open OMA.S_oeis_a115362 (coefficients powerOfFour)
open scoped BigOperators

private lemma power_injective : Function.Injective (fun k : ℕ => (4 : ℕ) ^ k) :=
  (show StrictMono (fun k : ℕ => (4 : ℕ) ^ k) from
    fun _ _ h => Nat.pow_lt_pow_right (by decide) h).injective

private lemma coefficients_eq_convolution :
    coefficients = LSeries.convolution (1 : ℕ → ℂ) powerOfFour := by
  funext n
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul, coefficients]
  exact (Nat.sum_divisorsAntidiagonal' (n := n) (fun _ d => powerOfFour d)).symm

private lemma term_at_power (s : ℂ) (k : ℕ) :
    LSeries.term powerOfFour s (4 ^ k) = ((4 : ℂ) ^ (-s)) ^ k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ (by decide)), powerOfFour,
    if_pos ⟨k, rfl⟩, one_div, ← Complex.cpow_neg]
  push_cast
  have h : (4 : ℂ) ^ ((k : ℂ) * (-s)) = ((4 : ℂ) ^ k) ^ (-s) := by
    simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul 4 k (-s)
  rw [← h, Complex.cpow_nat_mul]

private lemma hasSum_powerOfFour {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum powerOfFour s (1 - (4 : ℂ) ^ (-s))⁻¹ := by
  have hnorm : ‖(4 : ℂ) ^ (-s)‖ < 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => (4 : ℕ) ^ k)) :
      LSeries.term powerOfFour s n = 0 := by
    simp [LSeries.term_def, powerOfFour, hn]
  change HasSum (LSeries.term powerOfFour s) _
  rw [← power_injective.hasSum_iff hzero]
  change HasSum (fun k : ℕ => LSeries.term powerOfFour s (4 ^ k)) _
  simp_rw [term_at_power]
  exact hasSum_geometric_of_norm_lt_one hnorm

/-- Ralf Stephan's conjectured Dirichlet generating function, in its half-plane
of absolute convergence. -/
theorem dirichletGeneratingFunction {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum coefficients s (riemannZeta s / (1 - (2 : ℂ) ^ (-2 * s))) := by
  rw [coefficients_eq_convolution]
  have hbase : (2 : ℂ) ^ (-2 * s) = (4 : ℂ) ^ (-s) := by
    have h : (2 : ℂ) ^ ((2 : ℂ) * (-s)) = ((2 : ℂ) ^ (2 : ℕ)) ^ (-s) := by
      simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul 2 2 (-s)
    rw [show (-2 : ℂ) * s = (2 : ℂ) * (-s) by ring, h]
    norm_num
  rw [hbase, div_eq_mul_inv]
  exact (LSeriesHasSum_one hs).convolution (hasSum_powerOfFour hs)

end A115362

theorem OMA.solution : type_of% @OMA.S_oeis_a115362.main := by
  intro s hs
  exact A115362.dirichletGeneratingFunction hs
