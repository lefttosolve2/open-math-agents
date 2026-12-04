import OMAStatements.S_mo_410318
import Mathlib

/-!
Take Q a i = i + 1 + [a] and one measure for both candidates: the law of
z ↦ (fun (a, i) => sqrt (Q a i) * z) with z standard Gaussian. Each coordinate (a, i) is then
Gaussian of variance Q a i. Since the two laws coincide, any test errs with probability at
least one half under one of them: the two error sets cover the space.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_410318.main := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Bool × ℕ → ℝ), μ = Measure.map
      (fun z (q : Bool × ℕ) => (NNReal.sqrt ((q.2 : NNReal) + 1 + (if q.1 then 1 else 0)) : ℝ) * z)
      (gaussianReal 0 1) := ⟨_, rfl⟩
  have hΦ : Measurable
      (fun z (q : Bool × ℕ) => (NNReal.sqrt ((q.2 : NNReal) + 1 + (if q.1 then 1 else 0)) : ℝ) * z) :=
    measurable_pi_lambda _ (fun _ => measurable_id.const_mul _)
  have hP : IsProbabilityMeasure μ := hμ ▸ Measure.isProbabilityMeasure_map hΦ.aemeasurable
  refine ⟨fun _ => μ, fun a x i => x (a, i),
    fun a i => (i : NNReal) + 1 + (if a then 1 else 0), fun _ => hP,
    fun _ _ => measurable_pi_apply _, fun a i => ?_, fun a => ?_, fun i => ?_, fun a i => ?_, rfl, ?_⟩
  · show (0 : NNReal) < (i : NNReal) + 1 + (if a then 1 else 0)
    positivity
  · intro i j hij
    show (i : NNReal) + 1 + (if a then 1 else 0) < (j : NNReal) + 1 + (if a then 1 else 0)
    have hij' : (i : NNReal) < j := Nat.cast_lt.mpr hij
    gcongr
  · show (i : NNReal) + 1 + (if false then 1 else 0) ≠ (i : NNReal) + 1 + (if true then 1 else 0)
    simp
  · show Measure.map (fun x : Bool × ℕ → ℝ => x (a, i)) μ
      = gaussianReal 0 ((i : NNReal) + 1 + (if a then 1 else 0))
    rw [hμ, Measure.map_map (measurable_pi_apply _) hΦ]
    refine (gaussianReal_map_const_mul (μ := 0) (v := 1)
      (NNReal.sqrt ((i : NNReal) + 1 + (if a then 1 else 0)) : ℝ)).trans ?_
    rw [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    show ((NNReal.sqrt ((i : NNReal) + 1 + (if a then 1 else 0)) : ℝ)) ^ 2
      = (((i : NNReal) + 1 + (if a then 1 else 0) : NNReal) : ℝ)
    rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  · intro T _
    show ∃ a, (1 / 2 : ENNReal) ≤ μ {x | T x ≠ a}
    by_contra h
    rw [not_exists] at h
    have h0 := lt_of_not_ge (h false)
    have h1 := lt_of_not_ge (h true)
    have hu : (Set.univ : Set (Bool × ℕ → ℝ)) ⊆ {x | T x ≠ false} ∪ {x | T x ≠ true} := by
      intro x _
      by_cases hx : T x = false
      · exact Or.inr (by simp [hx])
      · exact Or.inl hx
    have hle : (1 : ENNReal) ≤ μ {x | T x ≠ false} + μ {x | T x ≠ true} :=
      calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
        _ ≤ μ ({x | T x ≠ false} ∪ {x | T x ≠ true}) := measure_mono hu
        _ ≤ _ := measure_union_le _ _
    have hlt := ENNReal.add_lt_add h0 h1
    rw [ENNReal.add_halves] at hlt
    exact absurd hle (not_le.mpr hlt)
