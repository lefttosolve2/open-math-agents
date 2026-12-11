import OMAStatements.S_mo_298556
import Mathlib.Probability.Martingale.Centering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

/-! Credit: @bigdegenenergy -/

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hadp hint hstep A
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Ω → ℝ, ∀ i, d i =
      μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]| := ⟨_, fun _ => rfl⟩
  have hAeq : ∀ n, A n = ∑ i ∈ Finset.range n, d i := by
    intro n
    simp only [A, hd]
  have hdm : ∀ i, StronglyMeasurable[ℱ i] (d i) := by
    intro i
    rw [hd]
    have h1 : StronglyMeasurable[ℱ i] (μ[X (i + 1) | ℱ i]) := stronglyMeasurable_condExp
    have h2 : StronglyMeasurable[ℱ i] (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) :=
      stronglyMeasurable_condExp
    exact h2.sub (continuous_abs.comp_stronglyMeasurable h1)
  have hdi : ∀ i, Integrable (d i) μ := by
    intro i
    rw [hd]
    exact integrable_condExp.sub integrable_condExp.abs
  have hAm : ∀ n, StronglyMeasurable[ℱ n] (A n) := by
    intro n
    rw [hAeq]
    have : ∀ i ∈ Finset.range n, StronglyMeasurable[ℱ n] (d i) := by
      intro i hi
      exact (hdm i).mono (ℱ.mono (Finset.mem_range.mp hi).le)
    simpa using Finset.stronglyMeasurable_sum (Finset.range n) this
  have hAi : ∀ n, Integrable (A n) μ := by
    intro n
    rw [hAeq]
    have := integrable_finsetSum (Finset.range n) (fun i _ => hdi i)
    have e : (∑ i ∈ Finset.range n, d i) = fun ω => ∑ i ∈ Finset.range n, d i ω := by
      funext ω
      simp [Finset.sum_apply]
    rw [e]
    exact this
  have hAs : ∀ n, A (n + 1) = A n + d n := by
    intro n
    rw [hAeq, hAeq, Finset.sum_range_succ]
  have hYi : ∀ n, Integrable (fun ω => |X n ω|) μ := fun n => (hint n).abs
  have hdnn : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ d i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i) (X (i + 1))] with ω hω
    rw [hd]
    simp only [Pi.sub_apply]
    have : |μ[X (i + 1) | ℱ i]| ω = |μ[X (i + 1) | ℱ i] ω| := rfl
    have h3 : |μ[X (i + 1) | ℱ i] ω| ≤ μ[(fun ω => |X (i + 1) ω|) | ℱ i] ω := hω
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine supermartingale_nat ?_ ?_ ?_
    · intro n
      exact (continuous_abs.comp_stronglyMeasurable (hadp n)).sub (hAm n)
    · intro n
      exact (hYi n).sub (hAi n)
    · intro n
      have hB : μ[A n + d n | ℱ n] = A n + d n :=
        condExp_of_stronglyMeasurable (ℱ.le n) ((hAm n).add (hdm n)) ((hAi n).add (hdi n))
      have hC : μ[A n | ℱ n] = A n :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hAm n) (hAi n)
      have hfun : (fun ω => |X (n + 1) ω|) - A (n + 1) =
          (fun ω => |X (n + 1) ω|) - (A n + d n) := by rw [hAs]
      have hsub := condExp_sub (hYi (n + 1)) ((hAi n).add (hdi n)) (ℱ n) (μ := μ)
      have hdn := hd n
      filter_upwards [hsub, hstep n] with ω h1 h2
      show μ[(fun ω => |X (n + 1) ω|) - A (n + 1) | ℱ n] ω ≤ |X n ω| - A n ω
      rw [hfun, h1]
      simp only [Pi.sub_apply]
      rw [hB]
      have h3 : d n ω = μ[(fun ω => |X (n + 1) ω|) | ℱ n] ω - |μ[X (n + 1) | ℱ n] ω| := by
        rw [hdn]; rfl
      have h4 : |μ[X (n + 1) | ℱ n]| ω = |μ[X (n + 1) | ℱ n] ω| := rfl
      have h5 : (A n + d n) ω = A n ω + d n ω := rfl
      rw [h5, h3]
      have h6 : |μ[X (n + 1) | ℱ n]| ω ≤ |X n| ω := h2
      have h7 : |X n| ω = |X n ω| := rfl
      linarith
  · filter_upwards [hdnn] with ω hω
    apply monotone_nat_of_le_succ
    intro n
    rw [hAs]
    have : (A n + d n) ω = A n ω + d n ω := rfl
    rw [this]
    linarith [hω n]
  · exact martingale_martingalePart hadp hint
