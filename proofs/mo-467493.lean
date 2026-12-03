import OMAStatements.S_mo_467493

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_467493

private theorem measurableGood {Ω : Type} [MeasurableSpace Ω] (r : ℝ)
    (p : Ω → Point) (hp : Measurable p) (s : List (Ω → Point))
    (hs : ∀ f ∈ s, Measurable f) :
    MeasurableSet {ω | Good r (s.map (fun f => f ω)) (p ω)} := by
  induction s with
  | nil => simp [Good]
  | cons y s ih =>
    have hy := hs y (by simp)
    have htail := ih (fun f hf => hs f (by simp [hf]))
    have hdist : MeasurableSet {ω | separated r (p ω) (y ω)} := by
      unfold separated
      exact measurableSet_le measurable_const
        (((measurable_fst.comp hp).sub (measurable_fst.comp hy)).pow_const 2 |>.add
          (((measurable_snd.comp hp).sub (measurable_snd.comp hy)).pow_const 2))
    have hne : MeasurableSet {ω | p ω ≠ y ω} := (measurableSet_eq_fun hp hy).compl
    exact (hne.inter hdist).inter htail

private theorem measurableCount {Ω : Type} [MeasurableSpace Ω] (r : ℝ) (n : ℕ)
    (p : Ω → Samples n) (hp : Measurable p) (s : List (Ω → Point))
    (hs : ∀ f ∈ s, Measurable f) :
    Measurable (fun ω => count r n (s.map (fun f => f ω)) (p ω)) := by
  classical
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    have hp₁ := measurable_fst.comp hp
    have hp₂ := measurable_snd.comp hp
    have hreject := ih _ hp₂ s hs
    have haccept := ih _ hp₂ ((fun ω => (p ω).1) :: s) (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hp₁
      · exact hs f hf)
    have hshift := (measurable_of_countable (fun k : ℕ => k + 1)).comp haccept
    exact Measurable.ite (measurableGood r _ hp₁ s hs) hshift hreject

private theorem law_probability (ν : Measure Point) [IsProbabilityMeasure ν] :
    ∀ n : ℕ, IsProbabilityMeasure (law ν n)
  | 0 => by
      change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit))
      infer_instance
  | n + 1 => by
      let := law_probability ν n
      change IsProbabilityMeasure (ν.prod (law ν n))
      infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_467493.main := by
  classical
  refine ⟨?_, ?_⟩
  · constructor
    rw [unitSquareLaw, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  intro ν _ r hr s w
  constructor
  · change (∫⁻ _ : PUnit, w 0 ∂(Measure.dirac PUnit.unit)) = w 0
    rw [lintegral_const, measure_univ, mul_one]
  · intro n
    let := law_probability ν n
    have hm : Measurable (fun x : Samples (n + 1) => w (count r (n + 1) s x)) := by
      have h := measurableCount r (n + 1) id measurable_id
        (s.map (fun y : Point => fun _ : Samples (n + 1) => y)) (by
          intro f hf
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hf
          exact measurable_const)
      simpa [Function.comp_def] using (measurable_of_countable w).comp h
    change (∫⁻ z : Point × Samples n, w (count r (n + 1) s z) ∂ν.prod (law ν n)) = _
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro x
    by_cases h : Good r s x <;> simp [distribution, count, h]
