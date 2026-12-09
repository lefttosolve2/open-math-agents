import OMAStatements.S_mo_314102

open MeasureTheory Metric

namespace mo314102

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def F (x : X) (z : X) : ℝ := Real.exp (-(dist x z) ^ 2)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma F_cont (x : X) : Continuous (F x) := by
  unfold F
  fun_prop

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma F_pos (x z : X) : 0 < F x z := Real.exp_pos _

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma F_le_one (x z : X) : F x z ≤ 1 := by
  unfold F
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg (dist x z)]

include μ in
lemma integrable_cont {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

noncomputable def G (x : X) (z : X) : Set.Icc (0 : ℝ) 1 := ⟨F x z, (F_pos x z).le, F_le_one x z⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma G_cont (x : X) : Continuous (G (X := X) x) :=
  Continuous.subtype_mk (F_cont x) _

lemma poly_eq
    (h : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ)
    (x y : X) (p : Polynomial ℝ) :
    ∫ z, p.eval (F x z) ∂μ = ∫ z, p.eval (F y z) ∂μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have hpc : ∀ w : X, Continuous fun z => p.eval (F w z) := fun w => p.continuous.comp (F_cont w)
    have hqc : ∀ w : X, Continuous fun z => q.eval (F w z) := fun w => q.continuous.comp (F_cont w)
    rw [integral_add (integrable_cont μ (hpc x)) (integrable_cont μ (hqc x)),
      integral_add (integrable_cont μ (hpc y)) (integrable_cont μ (hqc y)), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
      have key : ∀ w z : X, F w z ^ (n + 1) =
          Real.exp (-(dist w z) ^ 2 / (1 / ((n : ℝ) + 1))) := by
        intro w z
        unfold F
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      simp_rw [key]
      exact h (1 / ((n : ℝ) + 1)) (by positivity) x y

lemma lip (x : X) : LipschitzWith (μ.real Set.univ).toNNReal
    (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => ∫ z, f (G x z) ∂μ) := by
  refine LipschitzWith.of_dist_le_mul (fun f g => ?_)
  rw [Real.coe_toNNReal _ measureReal_nonneg, dist_eq_norm, dist_eq_norm]
  have hf : Integrable (fun z => f (G x z)) μ := integrable_cont μ (f.continuous.comp (G_cont x))
  have hg : Integrable (fun z => g (G x z)) μ := integrable_cont μ (g.continuous.comp (G_cont x))
  rw [← integral_sub hf hg]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f (G x z) - g (G x z))
    (C := ‖f - g‖) (Filter.Eventually.of_forall (fun z => by
      have := ContinuousMap.norm_coe_le_norm (f - g) (G x z)
      simpa using this))
  linarith

lemma cont_eq
    (h : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ)
    (x y : X) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∫ z, f (G x z) ∂μ = ∫ z, f (G y z) ∂μ := by
  have hclosed : IsClosed {f : C(Set.Icc (0 : ℝ) 1, ℝ) | ∫ z, f (G x z) ∂μ = ∫ z, f (G y z) ∂μ} :=
    isClosed_eq (lip μ x).continuous (lip μ y).continuous
  have hsub : ((polynomialFunctions (Set.Icc (0 : ℝ) 1) : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
      Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆
      {f : C(Set.Icc (0 : ℝ) 1, ℝ) | ∫ z, f (G x z) ∂μ = ∫ z, f (G y z) ∂μ} := by
    intro f hf
    rw [polynomialFunctions_coe] at hf
    obtain ⟨p, rfl⟩ := hf
    have := poly_eq μ h x y p
    simpa [G, F] using this
  have hmem : f ∈ closure ((polynomialFunctions (Set.Icc (0 : ℝ) 1) :
      Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions_closure_eq_top]
    trivial
  exact closure_minimal hsub hclosed hmem

lemma map_eq
    (h : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ)
    (x y : X) : μ.map (G x) = μ.map (G y) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (G_cont x).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (G_cont y).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact cont_eq μ h x y f.toContinuousMap

lemma ball_eq
    (h : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ)
    (r : ℝ) (x y : X) : μ (closedBall x r) = μ (closedBall y r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.2 hr, Metric.closedBall_eq_empty.2 hr]
  · have hset : ∀ w : X, closedBall w r =
        G w ⁻¹' {v : Set.Icc (0 : ℝ) 1 | Real.exp (-r ^ 2) ≤ (v : ℝ)} := by
      intro w
      ext z
      simp only [mem_closedBall, Set.mem_preimage, Set.mem_ofPred_eq, G, F, Real.exp_le_exp]
      rw [dist_comm]
      constructor
      · intro hd
        have : dist w z ^ 2 ≤ r ^ 2 := by gcongr
        linarith
      · intro hd
        have : dist w z ^ 2 ≤ r ^ 2 := by linarith
        exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 this
    have hmeas : MeasurableSet {v : Set.Icc (0 : ℝ) 1 | Real.exp (-r ^ 2) ≤ (v : ℝ)} :=
      (isClosed_le continuous_const continuous_subtype_val).measurableSet
    rw [hset x, hset y, ← Measure.map_apply (G_cont x).measurable hmeas,
      ← Measure.map_apply (G_cont y).measurable hmeas, map_eq μ h x y]

omit [CompactSpace X] in
lemma integral_eq_of_balls
    (h : ∀ (r : ℝ) (x y : X), μ (closedBall x r) = μ (closedBall y r))
    (t : ℝ) (x y : X) :
    ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ := by
  have hd : ∀ w : X, μ.map (fun z => dist w z) = μ.map (fun z => dist x z) := by
    intro w
    apply Measure.ext_of_Iic
    intro a
    have hI : ∀ v : X, μ.map (fun z => dist v z) (Set.Iic a) = μ (closedBall v a) := by
      intro v
      have hc : Measurable (fun z : X => dist v z) := (continuous_const.dist continuous_id).measurable
      rw [Measure.map_apply hc measurableSet_Iic]
      congr 1
      ext z
      simp [mem_closedBall, dist_comm]
    rw [hI w, hI x, h a w x]
  have hint : ∀ w : X, ∫ z, Real.exp (-(dist w z) ^ 2 / t) ∂μ =
      ∫ u, Real.exp (-u ^ 2 / t) ∂(μ.map (fun z => dist x z)) := by
    intro w
    have hc : Measurable (fun z : X => dist w z) := (continuous_const.dist continuous_id).measurable
    have hg : Continuous fun u : ℝ => Real.exp (-u ^ 2 / t) := by fun_prop
    rw [← hd w, integral_map hc.aemeasurable hg.aestronglyMeasurable]
  rw [hint x, hint y]

end mo314102

open mo314102 in
theorem OMA.solution : type_of% @OMA.S_mo_314102.main := by
  intro X _ _ _ _ μ _
  exact ⟨fun h r x y => ball_eq μ h r x y,
    fun h t _ x y => integral_eq_of_balls μ h t x y⟩
