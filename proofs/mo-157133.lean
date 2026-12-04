import Mathlib
import OMAStatements.S_mo_157133



/-!
# MathOverflow 157133: Skorohod theorem (weak convergence) on a discrete setting

Source: https://mathoverflow.net/questions/157133
Credit: @YevhenDiachenko0

Setting of the post: Ω = ℝ_+^N with coordinates S_1, ..., S_N (here `Fin N → ℝ≥0`, S_k is the
coordinate with index k-1, so S_N is index N-1); U_n = {k/n : k ∈ ℕ}, Ω_n = (U_n)^N; D_n is the set
of probability measures supported on Ω_n with E_Q[‖S‖^p] < ∞ (‖ω‖ = max_i ω_i); p > 2;
H = continuous g : ℝ_+ → ℝ with |g(x)| ≤ C(1 + x^p). Known facts: Q_n ∈ D_n (n ≥ 1) converge weakly
to Q̃ (convergence in the topology of `ProbabilityMeasure`, i.e. against bounded continuous
functions), lim_{A→∞} sup_n E_{Q_n}[S_k 1_{S_k > A}] = 0 for k = 1, ..., N-1 (stated with ε, A₀),
and sup_n E_{Q_n}[S_N^p] < ∞. The asker asks why these facts give
E_{Q̃}[g(S_N)] = lim_n E_{Q_n}[g(S_N)] for g ∈ H (no integrability is available after Skorohod).
The statement is that this conclusion follows from the stated facts.
-/
namespace OMA.S_mo_157133
open MeasureTheory Filter Topology NNReal

open ProbabilityTheory

private abbrev X := Fin 1 → ℝ≥0

private def spike (n : ℕ) : X := fun _ => (n + 1 : ℕ)

private noncomputable def weight (n : ℕ) : unitInterval :=
  ⟨((n : ℝ) + 1)⁻¹ ^ (3 : ℕ), by
    have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)⟩⟩

private noncomputable def laws (n : ℕ) : ProbabilityMeasure X :=
  ⟨bernoulliMeasure (spike n) 0 (weight n), inferInstance⟩

private noncomputable def zeroLaw : ProbabilityMeasure X :=
  ⟨Measure.dirac 0, inferInstance⟩

private lemma laws_integral (n : ℕ) (f : X → ℝ) :
    ∫ x, f x ∂(laws n : Measure X) =
      (weight n : ℝ) * f (spike n) + (1 - (weight n : ℝ)) * f 0 :=
  integral_bernoulliMeasure _ _ _ _

private lemma laws_integrable (n : ℕ) (f : X → ℝ) :
    Integrable f (laws n : Measure X) :=
  integrable_bernoulliMeasure _ _ _ _

private lemma laws_grid (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ x ∂(laws n : Measure X), ∀ i, x i ∈ gridU n := by
  change ∀ᵐ x ∂bernoulliMeasure (spike n) 0 (weight n), _
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq, Filter.eventually_pure]
    intro i
    refine ⟨(n + 1) * n, ?_⟩
    simp only [spike, Nat.cast_mul]
    exact (mul_div_cancel_right₀ _ (by exact_mod_cast (show n ≠ 0 by omega))).symm
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq, Filter.eventually_pure]
    intro i
    exact ⟨0, by simp⟩

private lemma laws_tendsto : Tendsto laws atTop (𝓝 zeroLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [laws_integral]
  change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.dirac (0 : X)))
  rw [integral_dirac, tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (weight n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [weight] using (tendsto_inv_atTop_zero.comp h).pow 3
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using ht.mul_const (2 * ‖f‖))
  intro n
  have hn : 0 ≤ (weight n : ℝ) := (weight n).2.1
  have hb : |f (spike n) - f 0| ≤ 2 * ‖f‖ := by
    calc
      |f (spike n) - f 0| ≤ |f (spike n)| + |f 0| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by
        have h₁ := f.norm_coe_le_norm (spike n)
        have h₂ := f.norm_coe_le_norm (0 : X)
        rw [Real.norm_eq_abs] at h₁ h₂
        linarith
  rw [Real.dist_eq, show (weight n : ℝ) * f (spike n) + (1 - (weight n : ℝ)) * f 0 -
      f 0 = (weight n : ℝ) * (f (spike n) - f 0) by ring, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left hb hn

private lemma laws_moment (n : ℕ) (i : Fin 1) :
    ∫ x, ((x i : ℝ≥0) : ℝ) ^ (3 : ℝ) ∂(laws n : Measure X) = 1 := by
  rw [laws_integral]
  simp only [Real.rpow_ofNat, spike, Pi.zero_apply, Nat.cast_add,
    Nat.cast_one, NNReal.coe_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, add_zero]
  change ((n : ℝ) + 1)⁻¹ ^ (3 : ℕ) * ((n : ℝ) + 1) ^ (3 : ℕ) = 1
  rw [← mul_pow, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_pow]

theorem solution_proof : ¬ (
    ∀ (N : ℕ) (hN : 1 ≤ N) (p : ℝ), 2 < p →
    ∀ (Q : ℕ → ProbabilityMeasure (Fin N → ℝ≥0)) (Qt : ProbabilityMeasure (Fin N → ℝ≥0)),
      (∀ n, 1 ≤ n →
        (∀ᵐ ω ∂(Q n : Measure (Fin N → ℝ≥0)), ∀ i, ω i ∈ gridU n) ∧
        Integrable (fun ω : Fin N → ℝ≥0 => ((Finset.univ.sup ω : ℝ≥0) : ℝ) ^ p)
          (Q n : Measure (Fin N → ℝ≥0))) →
      Tendsto Q atTop (𝓝 Qt) →
      (∀ k : Fin N, k.val + 1 < N → ∀ ε > 0, ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ n, 1 ≤ n →
        ∫ ω, (if A < (ω k : ℝ) then (ω k : ℝ) else 0) ∂(Q n : Measure (Fin N → ℝ≥0)) ≤ ε) →
      (∃ M : ℝ, ∀ n, 1 ≤ n →
        ∫ ω, ((ω ⟨N - 1, by omega⟩ : ℝ≥0) : ℝ) ^ p ∂(Q n : Measure (Fin N → ℝ≥0)) ≤ M) →
      ∀ g : ℝ≥0 → ℝ, Continuous g → (∃ C : ℝ, ∀ x : ℝ≥0, |g x| ≤ C * (1 + (x : ℝ) ^ p)) →
        Tendsto (fun n => ∫ ω, g (ω ⟨N - 1, by omega⟩) ∂(Q n : Measure (Fin N → ℝ≥0))) atTop
          (𝓝 (∫ ω, g (ω ⟨N - 1, by omega⟩) ∂(Qt : Measure (Fin N → ℝ≥0))))) := by
  intro h
  have h' := h 1 (by omega) 3 (by norm_num) laws zeroLaw
    (fun n hn => ⟨laws_grid n hn, laws_integrable _ _⟩) laws_tendsto
    (by intro k hk; have := k.isLt; omega)
    ⟨1, fun n _ => (laws_moment n _).le⟩
    (fun x => (x : ℝ) ^ (3 : ℝ))
    (by rw [show (fun x : ℝ≥0 => (x : ℝ) ^ (3 : ℝ)) = (fun x : ℝ≥0 => (x : ℝ) ^ (3 : ℕ)) by
          funext x; exact Real.rpow_natCast _ 3]; fun_prop)
    ⟨1, by intro x; rw [one_mul, abs_of_nonneg (by positivity)]; linarith⟩
  simp only [laws_moment] at h'
  change Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
    (𝓝 (∫ ω : X, ((ω _ : ℝ≥0) : ℝ) ^ (3 : ℝ) ∂Measure.dirac (0 : X))) at h'
  simp [integral_dirac] at h'

end OMA.S_mo_157133

open OMA.S_mo_157133 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  exact solution_proof
