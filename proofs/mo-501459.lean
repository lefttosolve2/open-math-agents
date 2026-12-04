import OMAStatements.S_mo_501459
namespace OMA.X_mo_501459
open MeasureTheory

theorem part1 (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) (hD : Bornology.IsBounded D)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ)
    (hf : AEStronglyMeasurable f μ) (u : Lp ℝ 2 (volume.restrict D)) :
    ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
      (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D] fun x => f ω (u x)) ∧
      AEStronglyMeasurable y μ := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hmem : ∀ g : BoundedContinuousFunction ℝ ℝ,
      MemLp (fun x => g (u x)) 2 (volume.restrict D) := by
    intro g
    refine MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      ‖g‖ (Filter.Eventually.of_forall fun x => ?_)
    exact g.norm_coe_le_norm (u x)
  let Φ : BoundedContinuousFunction ℝ ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun g => (hmem g).toLp _
  have hΦ : ∀ g, (Φ g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D] fun x => g (u x) :=
    fun g => (hmem g).coeFn_toLp
  have hlip : LipschitzWith (measureUnivNNReal (volume.restrict D) ^ (ENNReal.toReal 2)⁻¹) Φ := by
    refine LipschitzWith.of_dist_le_mul (fun g h => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_of_ae_bound (norm_nonneg _) ?_
    filter_upwards [Lp.coeFn_sub (Φ g) (Φ h), hΦ g, hΦ h] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    have := (g - h).norm_coe_le_norm (u x)
    simpa using this
  exact ⟨fun ω => Φ (f ω), fun ω => hΦ (f ω), hlip.continuous.comp_aestronglyMeasurable hf⟩

noncomputable def sinB : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2 (fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := Real.abs_sin_le_one x
    have h2 := Real.abs_sin_le_one y
    calc |Real.sin x - Real.sin y| ≤ |Real.sin x| + |Real.sin y| := abs_sub _ _
      _ ≤ 2 := by linarith)

theorem sinB_apply (x : ℝ) : sinB x = Real.sin x := rfl

theorem part2 : ¬ (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
          eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 (volume.restrict D) ≤
            ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D)) →
        ∀ᵐ ω ∂μ, ∃ (a : Lp ℝ 2 (volume.restrict D))
            (b : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D)),
          ∀ u : Lp ℝ 2 (volume.restrict D),
            (fun x => f ω (u x)) =ᵐ[volume.restrict D] fun x => a x + b u x) := by
  intro H
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  have hDo : IsOpen D := Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hlipK : ∀ᵐ ω ∂(Measure.dirac ()), ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
      eLpNorm (fun x => (fun _ : Unit => sinB) ω (u x) - (fun _ : Unit => sinB) ω (v x)) 2
        (volume.restrict D) ≤
        ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D) := by
    refine Filter.Eventually.of_forall (fun _ => ⟨1, fun u v => ?_⟩)
    rw [ENNReal.ofReal_one, one_mul]
    refine eLpNorm_mono (fun x => ?_)
    simp only [sinB_apply, Real.norm_eq_abs]
    exact Real.abs_sin_sub_sin_le _ _
  have hres := H 1 D hDo hDb Unit (Measure.dirac ()) (fun _ => sinB) aestronglyMeasurable_const hlipK
  rw [ae_dirac_eq, Filter.eventually_pure] at hres
  obtain ⟨a, b, hab⟩ := hres
  let e : Lp ℝ 2 (volume.restrict D) := Lp.const 2 (volume.restrict D) (1 : ℝ)
  have he : (e : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict D] fun _ => 1 := Lp.coeFn_const _ _ _
  have key : ∀ c : ℝ, ∀ᵐ x ∂(volume.restrict D), Real.sin c = a x + c * b e x := by
    intro c
    have h1 := hab (c • e)
    rw [map_smul] at h1
    filter_upwards [h1, Lp.coeFn_smul c e, Lp.coeFn_smul c (b e), he] with x hx h2 h3 h4
    simp only [sinB_apply] at hx
    rw [h2, Pi.smul_apply, h4, smul_eq_mul, mul_one] at hx
    rw [hx, h3, Pi.smul_apply, smul_eq_mul]
  have hfalse : ∀ᵐ x ∂(volume.restrict D), False := by
    filter_upwards [key 0, key Real.pi, key (Real.pi / 2)] with x h0 h1 h2
    simp only [Real.sin_zero, zero_mul, add_zero, Real.sin_pi, Real.sin_pi_div_two] at h0 h1 h2
    have hb : b e x = 0 := by
      have : Real.pi * b e x = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    rw [hb] at h2; linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
  have hpos : 0 < volume D := Metric.measure_ball_pos volume 0 one_pos
  exact hpos.ne' hfalse

end OMA.X_mo_501459

open OMA.X_mo_501459 in
theorem OMA.solution : type_of% @OMA.S_mo_501459.main :=
  ⟨fun n D _ hD Ω _ μ f hf u => part1 n D hD Ω μ f hf u, part2⟩
