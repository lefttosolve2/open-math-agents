import OMAStatements.S_mo_235570
-- Problem: Lotayou, MathOverflow 235570; Lean statement: unbowedgod, OMA PR 152334.
-- Counterexample: iid standard normal increments. Each positive-time law is atomless.
open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235570.main) := by
  intro h
  let μ : ℕ → Measure ℝ := fun _ => gaussianReal 0 1
  let P := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hm (i) : Measurable (X i) := measurable_pi_apply i
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun (_ : ℕ) => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hp (i) : MeasurePreserving (X i) P (gaussianReal 0 1) := measurePreserving_eval_infinitePi μ i
  have hd (i) : IdentDistrib (X i) (X 0) P P := ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hp i).map_eq.trans (hp 0).map_eq.symm⟩
  have hint : Integrable (X 0) P := (hp 0).integrable_comp_of_integrable IsGaussian.integrable_id
  have he : (∫ ω, X 0 ω ∂P) = 0 := by
    have e := integral_map (μ := P) (hm 0).aemeasurable (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id (P.map (X 0)))
    rw [(hp 0).map_eq] at e
    exact e.symm.trans integral_id_gaussianReal
  specialize h _ P X hm hi hd hint he
  have law (n : ℕ) : P.map (∑ i ∈ Finset.range (n+1), X i) = gaussianReal 0 (n+1) := by
    induction n with
    | zero => simpa using (hp 0).map_eq
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simpa using gaussianReal_add_gaussianReal_of_indepFun (hi.indepFun_finsetSum_of_notMem hm Finset.notMem_range_self) ih (hp (n+1)).map_eq
  have hz (n : ℕ) : P {ω | (∑ i ∈ Finset.range (n+1), X i ω) = 0} = 0 := by
    have hm' : Measurable (∑ i ∈ Finset.range (n+1), X i) := by
      simpa only [← Finset.sum_apply] using Finset.measurable_sum (Finset.range (n+1)) (fun i _ => hm i)
    have h' := Measure.map_apply hm' (measurableSet_singleton (0 : ℝ)) (μ := P)
    rw [law] at h'
    have : NullSingletonClass (gaussianReal 0 ((n : NNReal)+1)) := nullSingletonClass_gaussianReal (by positivity)
    simpa [Set.preimage, Finset.sum_apply] using h'.symm
  simp [hz] at h
