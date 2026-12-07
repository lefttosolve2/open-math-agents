import OMAStatements.S_mo_507357

namespace OMA.R_mo_507357_R1

open OMA.S_mo_507357 MeasureTheory ProbabilityTheory

theorem series_norm_summable {c : ℕ → ℝ} (hc : Summable (fun n => ‖c n‖))
    (x : BoundedSequences) : Summable (fun n => ‖c n * x n‖) := by
  apply (hc.mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg _)

/-- Separate a bounded sequence functional into its ℓ¹ coordinate series and a functional
vanishing on every coordinate vector. -/
def H1 : Prop := ∀ f : BoundedSequences →L[ℝ] ℝ,
  ∃ g : BoundedSequences →L[ℝ] ℝ,
    Summable (fun n : ℕ => ‖f (lp.single ⊤ n 1)‖) ∧
    (∀ n : ℕ, g (lp.single ⊤ n 1) = f (lp.single ⊤ n 1)) ∧
    ∀ x : BoundedSequences, g x = ∑' n : ℕ, f (lp.single ⊤ n 1) * x n

/-- Finite coordinate Gaussian laws determine the laws of absolutely summable linear series. -/
def H2 : Prop :=
  letI : MeasurableSpace WeakSequences := borel WeakSequences
  let z (x : WeakSequences) (n : ℕ) := ((toWeakSpace ℝ BoundedSequences).symm x) n
  ∀ (μ : Measure WeakSequences), IsProbabilityMeasure μ → ∀ c : ℕ → ℝ,
    Summable (fun n => ‖c n‖) →
    (∀ N : ℕ, Measure.map (fun x => ∑ n ∈ Finset.range N, c n * z x n) μ =
      gaussianReal 0 (Real.toNNReal (∑ n ∈ Finset.range N, (c n) ^ 2 / (2 * Real.log (n + 2))))) →
    Measure.map (fun x => ∑' n, c n * z x n) μ =
      gaussianReal 0 (Real.toNNReal (∑' n, (c n) ^ 2 / (2 * Real.log (n + 2))))

/-- The extension problem stated in terms of finite coordinate laws and singular functionals. -/
def H3 : Prop :=
  letI : MeasurableSpace WeakSequences := borel WeakSequences
  let z (x : WeakSequences) (n : ℕ) := ((toWeakSpace ℝ BoundedSequences).symm x) n
  ∃ μ : Measure WeakSequences, IsProbabilityMeasure μ ∧
    (∀ (c : ℕ → ℝ) (N : ℕ), Measure.map (fun x => ∑ n ∈ Finset.range N, c n * z x n) μ =
      gaussianReal 0 (Real.toNNReal (∑ n ∈ Finset.range N, (c n) ^ 2 / (2 * Real.log (n + 2))))) ∧
    ∀ f : BoundedSequences →L[ℝ] ℝ, (∀ n : ℕ, f (lp.single ⊤ n 1) = 0) →
      ∀ᵐ x ∂μ, f ((toWeakSpace ℝ BoundedSequences).symm x) = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_507357.main := by
  intro hdual hlim hμ
  obtain ⟨μ, hprob, hfinite, hsing⟩ := hμ
  refine ⟨μ, hprob, fun f => ?_⟩
  obtain ⟨g, hs, hEq, hg⟩ := hdual f
  have hnull (n : ℕ) : (f - g) (lp.single ⊤ n 1) = 0 := by
    rw [ContinuousLinearMap.sub_apply, hEq, sub_self]
  have he : (fun x => f ((toWeakSpace ℝ BoundedSequences).symm x)) =ᵐ[μ]
      (fun x => ∑' n : ℕ, f (lp.single ⊤ n 1) * ((toWeakSpace ℝ BoundedSequences).symm x) n) := by
    filter_upwards [hsing (f - g) hnull] with x hx
    rw [ContinuousLinearMap.sub_apply, sub_eq_zero, hg] at hx
    exact hx
  rw [Measure.map_congr he]
  exact hlim μ hprob (fun n => f (lp.single ⊤ n 1)) hs (hfinite _)

end OMA.R_mo_507357_R1
