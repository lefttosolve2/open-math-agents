import OMAStatements.S_mo_54830

-- Credit: @Oceanswave
/-! Direct proof of `mo-54830`: Tonelli's theorem (`Measure.prod_apply`) and `Measure.pi_pi` for independent beta laws. -/

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_54830.main := by
  intro n a b α β _ _ hα hβ
  have : ∀ j, IsProbabilityMeasure (betaMeasure (α j) (β j)) := fun j => isProbabilityMeasureBeta (hα j) (hβ j)
  have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} := by
    rw [show {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} = ⋂ j, {p | p.2 j < p.1} from
      Set.ext fun _ => by rw [Set.mem_iInter]; rfl]
    exact MeasurableSet.iInter fun j => measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  rw [Measure.prod_apply hm]
  refine lintegral_congr fun x => ?_
  rw [show Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} = Set.univ.pi fun _ => Set.Iio x from Set.ext fun _ => Set.mem_univ_pi.symm]
  exact Measure.pi_pi _ _
