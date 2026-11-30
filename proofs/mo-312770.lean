import OMAStatements.S_mo_312770
import Mathlib

namespace OMA.P312770

open Set

theorem geom (t : ℝ) (ht : 0 < t) :
    HasSum (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) (1 / (Real.exp t - 1)) := by
  set r := Real.exp (-t) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h' : Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at h'
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have e1 : ∀ i : ℕ, Real.exp (-((i : ℝ) + 1) * t) = r * r ^ i := by
    intro i
    rw [hr, ← pow_succ', ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp : Real.exp t * r = 1 := by
    rw [hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp t - 1 := by
    have := Real.add_one_lt_exp (ne_of_gt ht)
    linarith
  have e2 : r * (1 - r)⁻¹ = 1 / (Real.exp t - 1) := by
    have h1r : (1 - r) ≠ 0 := by linarith
    field_simp
    nlinarith [hexp]
  simp only [e1]
  rw [← e2]
  exact h

theorem solution_aux (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = 1 / Complex.Gamma s *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) / ((Real.exp t - 1 : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ) with hFdef
  have hs0 : 0 < s.re := by linarith
  have hp : ∀ i : ℕ, (fun _ : ℕ => (1 : ℂ)) i = 0 ∨ 0 < (fun i : ℕ => (i : ℝ) + 1) i := by
    intro i
    right
    positivity
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i : ℕ => (fun _ : ℕ => (1 : ℂ)) i *
      Real.exp (-(fun i : ℕ => (i : ℝ) + 1) i * t)) (F t) := by
    intro t ht
    have := (Complex.hasSum_ofReal).mpr (geom t ht)
    simpa [hFdef] using this
  have hsum : Summable fun i : ℕ => ‖(fun _ : ℕ => (1 : ℂ)) i‖ /
      ((fun i : ℕ => (i : ℝ) + 1) i) ^ s.re := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    simpa using this
  have key := hasSum_mellin hp hs0 hF hsum
  have hz : riemannZeta s = ∑' i : ℕ, 1 / ((i : ℂ) + 1) ^ s :=
    zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hmel : mellin F s = Complex.Gamma s * riemannZeta s := by
    rw [← key.tsum_eq, hz, ← tsum_mul_left]
    apply tsum_congr
    intro i
    push_cast
    ring
  have hint : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) / ((Real.exp t - 1 : ℝ) : ℂ) =
      mellin F s := by
    unfold mellin
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    simp [hFdef, div_eq_mul_inv]
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  rw [hint, hmel]
  field_simp

end OMA.P312770

theorem OMA.solution : type_of% @OMA.S_mo_312770.main := by
  intro s hs
  exact OMA.P312770.solution_aux s hs
