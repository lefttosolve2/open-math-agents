import OMAStatements.S_mo_344880
import Mathlib

/-!
The exposing functional `l` is harmonic and continuous, so the integral of `l` against
`omega x` is `l x`.  On the compact boundary, continuity of `f` at `y` and strict
positivity of `l y - l` away from `y` give, for every `eps > 0`, a constant `C` with
`|f z - f y| <= eps + C (l y - l z)` on the boundary.  Integrating against the
probability measure `omega x` (carried by the boundary) yields
`|int f d(omega x) - f y| <= eps + C (l y - l x)`, and `l (x_n)` tends to `l y`.
-/

open MeasureTheory Filter Topology InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_344880.main := by
  intro m D _ hDb ω hprob hsupp hharm y hy hexp xs hxs hlim f hf
  obtain ⟨ℓ, hℓ⟩ := hexp
  have hScl : IsClosed (frontier D) := isClosed_frontier
  have hSsub : frontier D ⊆ closure D := frontier_subset_closure
  have hSc : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded hScl ((Metric.isBounded_closure_iff.2 hDb).subset hSsub)
  have hfd : fderiv ℝ (ℓ : EuclideanSpace ℝ (Fin m) → ℝ) = fun _ => ℓ :=
    funext fun x => ℓ.fderiv
  have hℓharm : HarmonicOnNhd (ℓ : EuclideanSpace ℝ (Fin m) → ℝ) D := by
    intro x _
    refine ⟨ℓ.contDiff.contDiffAt, Filter.Eventually.of_forall fun z => ?_⟩
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, hfd]
  obtain ⟨Cℓ, hCℓ⟩ := hSc.exists_bound_of_continuousOn (f := fun z => ℓ z)
    ℓ.continuous.continuousOn
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hae : ∀ x ∈ D, ∀ᵐ z ∂(ω x), z ∈ frontier D := fun x hx => mem_ae_iff.2 (hsupp x hx)
  have hℓint : ∀ x ∈ D, Integrable (fun z => ℓ z) (ω x) := fun x hx => by
    have := hprob x hx
    exact Integrable.of_bound ℓ.continuous.aestronglyMeasurable Cℓ
      ((hae x hx).mono fun z hz => hCℓ z hz)
  have hfint : ∀ x ∈ D, Integrable f (ω x) := fun x hx => by
    have := hprob x hx
    have hmeas : AEStronglyMeasurable f (ω x) := by
      have h1 : AEStronglyMeasurable f ((ω x).restrict (frontier D)) :=
        hf.aestronglyMeasurable hScl.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (hae x hx)] at h1
    exact Integrable.of_bound hmeas M ((hae x hx).mono fun z hz => hM z hz)
  have key : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ frontier D, |f z - f y| ≤ ε + C * (ℓ y - ℓ z) := by
    intro ε hε
    have hg0 : ∀ z ∈ frontier D, 0 ≤ ℓ y - ℓ z := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy, sub_self]
      · exact sub_nonneg.2 (hℓ z (hSsub hz) hzy).le
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.1 hf y hy ε hε
    by_cases hK : (frontier D \ Metric.ball y δ).Nonempty
    · have hKc : IsCompact (frontier D \ Metric.ball y δ) := hSc.diff Metric.isOpen_ball
      obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hK (f := fun z => ℓ y - ℓ z)
        (continuous_const.sub ℓ.continuous).continuousOn
      have hz₀y : z₀ ≠ y := by
        intro h
        rw [h] at hz₀
        exact hz₀.2 (Metric.mem_ball_self hδ)
      have hc : 0 < ℓ y - ℓ z₀ := sub_pos.2 (hℓ z₀ (hSsub hz₀.1) hz₀y)
      have hC0 : 0 ≤ 2 * M / (ℓ y - ℓ z₀) := div_nonneg (by linarith) hc.le
      refine ⟨2 * M / (ℓ y - ℓ z₀), hC0, ?_⟩
      intro z hz
      by_cases hzb : z ∈ Metric.ball y δ
      · have h1 := hδf z hz hzb
        rw [Real.dist_eq] at h1
        have h2 : 0 ≤ 2 * M / (ℓ y - ℓ z₀) * (ℓ y - ℓ z) := mul_nonneg hC0 (hg0 z hz)
        linarith
      · have h1 : ℓ y - ℓ z₀ ≤ ℓ y - ℓ z := isMinOn_iff.1 hmin z ⟨hz, hzb⟩
        have h2 : |f z - f y| ≤ 2 * M := by
          have ha := hM z hz
          have hb := hM y hy
          rw [Real.norm_eq_abs] at ha hb
          obtain ⟨a1, a2⟩ := abs_le.1 ha
          obtain ⟨b1, b2⟩ := abs_le.1 hb
          rw [abs_le]
          constructor <;> linarith
        have h3 : 2 * M ≤ 2 * M / (ℓ y - ℓ z₀) * (ℓ y - ℓ z) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
    · refine ⟨0, le_rfl, fun z hz => ?_⟩
      have hzb : z ∈ Metric.ball y δ := by
        by_contra h
        exact hK ⟨z, hz, h⟩
      have h1 := hδf z hz hzb
      rw [Real.dist_eq] at h1
      linarith
  have est : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ D, |∫ z, f z ∂(ω x) - f y| ≤ ε + C * (ℓ y - ℓ x) := by
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := key ε hε
    refine ⟨C, hC0, fun x hx => ?_⟩
    have := hprob x hx
    have hi1 : Integrable (fun z => ℓ y - ℓ z) (ω x) :=
      (integrable_const (ℓ y)).sub (hℓint x hx)
    have hi2 : Integrable (fun z => C * (ℓ y - ℓ z)) (ω x) := hi1.const_mul C
    have hgint : Integrable (fun z => ε + C * (ℓ y - ℓ z)) (ω x) := (integrable_const ε).add hi2
    have h1 : ∫ z, f z ∂(ω x) - f y = ∫ z, (f z - f y) ∂(ω x) := by
      rw [integral_sub (hfint x hx) (integrable_const (f y)), integral_const, probReal_univ,
        one_smul]
    have h2 : ∫ z, (ε + C * (ℓ y - ℓ z)) ∂(ω x) = ε + C * (ℓ y - ℓ x) := by
      rw [integral_add (integrable_const ε) hi2, integral_const_mul,
        integral_sub (integrable_const (ℓ y)) (hℓint x hx), integral_const, integral_const,
        hharm x hx ℓ ℓ.continuous.continuousOn hℓharm, probReal_univ, one_smul, one_smul]
    rw [h1, ← Real.norm_eq_abs, ← h2]
    exact norm_integral_le_of_norm_le hgint ((hae x hx).mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact hC z hz)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, -, hC⟩ := est (ε / 2) (half_pos hε)
  have hlim2 : Tendsto (fun n => C * (ℓ y - ℓ (xs n))) atTop (𝓝 (C * (ℓ y - ℓ y))) :=
    (tendsto_const_nhds.sub ((ℓ.continuous.tendsto y).comp hlim)).const_mul C
  rw [sub_self, mul_zero] at hlim2
  filter_upwards [(tendsto_order.1 hlim2).2 (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq]
  have h3 := hC (xs n) (hxs n)
  linarith
