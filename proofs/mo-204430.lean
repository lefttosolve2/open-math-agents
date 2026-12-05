import OMAStatements.S_mo_204430
import Mathlib

/-!
The coordinates `ω ↦ g (ω i)` under the infinite product measure are independent and identically
distributed with the law of `g` under `μ`. The first claim is the strong law of large numbers
(`strong_law_ae_real`); the second is Chebyshev's inequality for the empirical mean, whose
variance is `Var[g; μ] / n` by independence.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_204430.main := by
  intro d y S _ g hg
  dsimp only
  have hpm : IsProbabilityMeasure (multivariateGaussian y S) := inferInstance
  revert hpm
  generalize multivariateGaussian y S = μ
  intro hpm
  have hid : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => g (ω i)) g
      (Measure.infinitePi fun _ : ℕ => μ) μ := by
    intro i
    refine ⟨(hg.comp (measurable_pi_apply i)).aemeasurable, hg.aemeasurable, ?_⟩
    show Measure.map (g ∘ fun ω : ℕ → EuclideanSpace ℝ (Fin d) => ω i) _ = _
    rw [← Measure.map_map hg (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) => g (ω i))
      (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => g) (fun _ => hg)
  constructor
  · intro hint
    have h := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) => g (ω i))
      ((hid 0).integrable_iff.2 hint) (fun i j hij => hind.indepFun hij)
      (fun i => (hid i).trans (hid 0).symm)
    filter_upwards [h] with ω hω
    rw [← (hid 0).integral_eq]
    exact hω
  · intro hL n hn ε hε
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hXL : ∀ i, MemLp (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => g (ω i)) 2
        (Measure.infinitePi fun _ : ℕ => μ) := fun i => (hid i).memLp_iff.2 hL
    have hBL := (memLp_finsetSum (Finset.range n) (fun i _ => hXL i)).mul_const ((n : ℝ)⁻¹)
    have hc := meas_ge_le_variance_div_sq hBL hε
    have hE : ∫ ω, (∑ i ∈ Finset.range n, g (ω i)) * (n : ℝ)⁻¹ ∂(Measure.infinitePi fun _ : ℕ => μ)
        = ∫ z, g z ∂μ := by
      rw [integral_mul_const, integral_finsetSum _ (fun i _ => (hXL i).integrable one_le_two),
        Finset.sum_congr rfl (fun i _ => (hid i).integral_eq), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
    have hV : variance (fun ω : ℕ → EuclideanSpace ℝ (Fin d) =>
        (∑ i ∈ Finset.range n, g (ω i)) * (n : ℝ)⁻¹) (Measure.infinitePi fun _ : ℕ => μ)
        = variance g μ * (n : ℝ)⁻¹ := by
      rw [variance_mul_const]
      have hv := IndepFun.variance_sum (s := Finset.range n) (fun i _ => hXL i)
        (fun i _ j _ hij => hind.indepFun hij)
      rw [Finset.sum_fn] at hv
      rw [hv, Finset.sum_congr rfl (fun i _ => (hid i).variance_eq), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      linear_combination (variance g μ * (n : ℝ)⁻¹) * (mul_inv_cancel₀ hn'.ne')
    rw [hE, hV] at hc
    simp only [← div_eq_mul_inv, div_div] at hc
    exact hc
