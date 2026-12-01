import OMAStatements.S_mo_328521

/-!
Classification of closed differentiation-invariant subspaces of continuous functions on
the closed unit disk `Disk`, boundedness of the differentiation operator, and triviality
of closed differentiation-invariant subalgebras.

1. Uniform limits on `Disk` preserve `IsDerivative`, so the differentiation operator `D`
   on a closed invariant subspace `V` has closed graph and is bounded by the closed graph
   theorem.
2. Applying the mean value inequality on the open unit disk gives a uniform Lipschitz
   bound on the unit ball of `V`, which is therefore compact by the Arzelà–Ascoli theorem;
   Riesz's theorem then forces `V` to be finite-dimensional.
3. Fixing a basis of `V`, the matrix of `D` yields a constant-coefficient linear ODE system
   `u' = A u` whose solution via `NormedSpace.exp (z • A)` spans `V`.
4. If `V` is also closed under multiplication, positive powers of any `f ∈ V` satisfy a
   nontrivial polynomial relation, so `Set.range f` is finite and connected, hence a
   singleton.
-/

namespace MO328521Proof

open OMA.S_mo_328521 Filter Topology
open scoped BigOperators BoundedContinuousFunction

/-! ### Section 1: Basic Properties of `value`, `IsDerivative`, and Uniform Limits -/

lemma value_eq_apply {f : DiskFn} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    value f z = f ⟨z, hz⟩ :=
  dif_pos hz

lemma value_eq_of_mem_ball {f : DiskFn} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    value f z = f ⟨z, Metric.ball_subset_closedBall hz⟩ :=
  dif_pos (Metric.ball_subset_closedBall hz)

/-- Radial interior points approaching `x : Disk`. -/
noncomputable def radPt (x : Disk) (n : ℕ) : Disk :=
  ⟨((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (x : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real]
    have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hle : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [Real.norm_of_nonneg hpos]
    have hx : ‖(x : ℂ)‖ ≤ 1 := by
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact x.2
    nlinarith [norm_nonneg (x : ℂ)]⟩

lemma radPt_mem_ball (x : Disk) (n : ℕ) : (radPt x n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  change ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (x : ℂ)‖ < 1
  rw [norm_mul, Complex.norm_real]
  have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  rw [Real.norm_of_nonneg hpos]
  have hx : ‖(x : ℂ)‖ ≤ 1 := by
    rw [← dist_zero_right, ← Metric.mem_closedBall]
    exact x.2
  calc
    (1 - 1 / ((n : ℝ) + 2)) * ‖(x : ℂ)‖
        ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hx hpos
    _ < 1 := by linarith

lemma tendsto_radPt (x : Disk) : Tendsto (radPt x) atTop (𝓝 x) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using tendsto_const_nhds.sub h1
  have h3 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (x : ℂ)) atTop (𝓝 (1 * (x : ℂ))) :=
    h2.mul tendsto_const_nhds
  simpa [radPt] using h3

lemma diskFn_ext_on_ball {f g : DiskFn}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, value f z = value g z) : f = g := by
  ext x
  have hf : Tendsto (fun n => f (radPt x n)) atTop (𝓝 (f x)) :=
    (f.continuous.tendsto x).comp (tendsto_radPt x)
  have hg : Tendsto (fun n => g (radPt x n)) atTop (𝓝 (g x)) :=
    (g.continuous.tendsto x).comp (tendsto_radPt x)
  have heq : (fun n => f (radPt x n)) = fun n => g (radPt x n) := by
    ext n
    have hb := radPt_mem_ball x n
    have h1 := h (radPt x n : ℂ) hb
    rw [value_eq_of_mem_ball hb, value_eq_of_mem_ball hb] at h1
    exact h1
  rw [heq] at hf
  exact tendsto_nhds_unique hf hg

lemma isDerivative_unique {f g₁ g₂ : DiskFn}
    (h1 : IsDerivative f g₁) (h2 : IsDerivative f g₂) : g₁ = g₂ :=
  diskFn_ext_on_ball fun z hz => (h1 z hz).unique (h2 z hz)

lemma isDerivative_zero : IsDerivative 0 0 := by
  intro z hz
  have hev : value (0 : DiskFn) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [value_eq_of_mem_ball hw]
    rfl
  have h0 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z := hasDerivAt_const z 0
  rw [show value (0 : DiskFn) z = 0 from by rw [value_eq_of_mem_ball hz]; rfl]
  exact h0.congr_of_eventuallyEq hev

lemma isDerivative_add {f₁ f₂ g₁ g₂ : DiskFn}
    (h1 : IsDerivative f₁ g₁) (h2 : IsDerivative f₂ g₂) :
    IsDerivative (f₁ + f₂) (g₁ + g₂) := by
  intro z hz
  have hev : value (f₁ + f₂) =ᶠ[𝓝 z] fun w => value f₁ w + value f₂ w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [value_eq_of_mem_ball hw, value_eq_of_mem_ball hw, value_eq_of_mem_ball hw]
    rfl
  have hsum := (h1 z hz).add (h2 z hz)
  rw [show value (g₁ + g₂) z = value g₁ z + value g₂ z from by
    rw [value_eq_of_mem_ball hz, value_eq_of_mem_ball hz, value_eq_of_mem_ball hz]; rfl]
  exact hsum.congr_of_eventuallyEq hev

lemma isDerivative_smul (c : ℂ) {f g : DiskFn} (h : IsDerivative f g) :
    IsDerivative (c • f) (c • g) := by
  intro z hz
  have hev : value (c • f) =ᶠ[𝓝 z] fun w => c * value f w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [value_eq_of_mem_ball hw, value_eq_of_mem_ball hw]
    rfl
  have hsmul := (h z hz).const_mul c
  rw [show value (c • g) z = c * value g z from by
    rw [value_eq_of_mem_ball hz, value_eq_of_mem_ball hz]; rfl]
  exact hsmul.congr_of_eventuallyEq hev

lemma isDerivative_of_tendsto {u v : ℕ → DiskFn} {f g : DiskFn}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g))
    (huv : ∀ n, IsDerivative (u n) (v n)) : IsDerivative f g := by
  have hunif : TendstoUniformlyOn (fun n => value (v n)) (value g) atTop (Metric.ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    rw [eventually_atTop]
    refine ⟨N, fun n hn z hz => ?_⟩
    rw [value_eq_of_mem_ball hz, value_eq_of_mem_ball hz, dist_comm]
    exact lt_of_le_of_lt
      (ContinuousMap.dist_apply_le_dist (f := v n) (g := g) ⟨z, Metric.ball_subset_closedBall hz⟩)
      (hN n hn)
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n => value (u n) z) atTop (𝓝 (value f z)) := by
    intro z hz
    rw [value_eq_of_mem_ball hz]
    have hev : (fun n => value (u n) z) = fun n => u n ⟨z, Metric.ball_subset_closedBall hz⟩ := by
      ext n
      exact value_eq_of_mem_ball hz
    rw [hev, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact lt_of_le_of_lt
      (ContinuousMap.dist_apply_le_dist (f := u n) (g := f) ⟨z, Metric.ball_subset_closedBall hz⟩)
      (hN n hn)
  intro z hz
  exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif (Eventually.of_forall huv) hpt hz

/-! ### Section 2: Closed Graph Theorem for Differentiation on `V` -/

/-- The differentiation linear map on a differentiation-invariant subspace `V`. -/
noncomputable def derivLinear {V : Submodule ℂ DiskFn} (hInv : Invariant V) : V →ₗ[ℂ] V where
  toFun f := ⟨Classical.choose (hInv f.1 f.2), (Classical.choose_spec (hInv f.1 f.2)).1⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := (Classical.choose_spec (hInv f.1 f.2)).2
    have hg := (Classical.choose_spec (hInv g.1 g.2)).2
    have hfg := (Classical.choose_spec (hInv (f + g).1 (f + g).2)).2
    exact isDerivative_unique hfg (isDerivative_add hf hg)
  map_smul' c f := by
    apply Subtype.ext
    have hf := (Classical.choose_spec (hInv f.1 f.2)).2
    have hcf := (Classical.choose_spec (hInv (c • f).1 (c • f).2)).2
    exact isDerivative_unique hcf (isDerivative_smul c hf)

lemma derivLinear_spec {V : Submodule ℂ DiskFn} (hInv : Invariant V) (f : V) :
    IsDerivative f.1 (derivLinear hInv f).1 :=
  (Classical.choose_spec (hInv f.1 f.2)).2

lemma exists_deriv_clm {V : Submodule ℂ DiskFn}
    (hV : IsClosed (V : Set DiskFn)) (hInv : Invariant V) :
    ∃ D : V →L[ℂ] V, ∀ f : V, IsDerivative f (D f) := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hcont : Continuous (derivLinear hInv) := by
    refine (derivLinear hInv).continuous_of_seq_closed_graph fun u x y hu hv => ?_
    have hu' : Tendsto (fun n => (u n : DiskFn)) atTop (𝓝 (x : DiskFn)) :=
      continuous_subtype_val.tendsto x |>.comp hu
    have hv' : Tendsto (fun n => ((derivLinear hInv (u n) : V) : DiskFn)) atTop (𝓝 (y : DiskFn)) :=
      continuous_subtype_val.tendsto y |>.comp hv
    have hderiv : IsDerivative (x : DiskFn) (y : DiskFn) :=
      isDerivative_of_tendsto hu' hv' fun n => derivLinear_spec hInv (u n)
    exact Subtype.ext (isDerivative_unique hderiv (derivLinear_spec hInv x))
  exact ⟨⟨derivLinear hInv, hcont⟩, derivLinear_spec hInv⟩

/-! ### Section 3: Lipschitz Bound, Arzelà–Ascoli, and Finite-Dimensionality -/

lemma norm_sub_le_of_isDerivative {f g : DiskFn} (hfg : IsDerivative f g) :
    ∀ x y : Disk, dist (f x) (f y) ≤ ‖g‖ * dist x y := by
  have hball : ∀ z w : ℂ, z ∈ Metric.ball (0 : ℂ) 1 → w ∈ Metric.ball (0 : ℂ) 1 →
      dist (value f z) (value f w) ≤ ‖g‖ * dist z w := by
    intro z w hz hw
    have hmv := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hfg u hu).hasDerivWithinAt)
      (fun u hu => by
        rw [value_eq_of_mem_ball hu]
        exact ContinuousMap.norm_coe_le_norm g _)
      hw hz
    simpa [dist_eq_norm] using hmv
  intro x y
  have hseq : ∀ n : ℕ, dist (f (radPt x n)) (f (radPt y n)) ≤ ‖g‖ * dist (radPt x n) (radPt y n) := by
    intro n
    have hbx := radPt_mem_ball x n
    have hby := radPt_mem_ball y n
    have h := hball (radPt x n : ℂ) (radPt y n : ℂ) hbx hby
    rw [value_eq_of_mem_ball hbx, value_eq_of_mem_ball hby] at h
    exact h
  have hlhs : Tendsto (fun n => dist (f (radPt x n)) (f (radPt y n))) atTop (𝓝 (dist (f x) (f y))) :=
    ((f.continuous.tendsto x).comp (tendsto_radPt x)).dist ((f.continuous.tendsto y).comp (tendsto_radPt y))
  have hrhs : Tendsto (fun n => ‖g‖ * dist (radPt x n) (radPt y n)) atTop (𝓝 (‖g‖ * dist x y)) :=
    tendsto_const_nhds.mul ((tendsto_radPt x).dist (tendsto_radPt y))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)

lemma finiteDimensional_of_invariant {V : Submodule ℂ DiskFn}
    (hV : IsClosed (V : Set DiskFn)) (hInv : Invariant V) :
    FiniteDimensional ℂ V := by
  obtain ⟨D, hD⟩ := exists_deriv_clm hV hInv
  have : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have : CompleteSpace V := hV.completeSpace_coe
  let ι : V → (Disk →ᵇ ℂ) := fun f => BoundedContinuousFunction.mkOfCompact f.1
  have hι_iso : Isometry ι := by
    refine Isometry.of_dist_eq fun f g => ?_
    rfl
  let B : Set V := Metric.closedBall (0 : V) 1
  let A : Set (Disk →ᵇ ℂ) := ι '' B
  have hB_complete : IsComplete B := (Metric.isClosed_closedBall (x := (0 : V)) (ε := 1)).isComplete
  have hA_complete : IsComplete A := hι_iso.isUniformInducing.isComplete_iff.mpr hB_complete
  have hA_closed : IsClosed A := hA_complete.isClosed
  have hA_bd : ∀ (f : Disk →ᵇ ℂ) (x : Disk), f ∈ A → f x ∈ Metric.closedBall (0 : ℂ) 1 := by
    rintro f x ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hv1 : ‖v‖ ≤ 1 := by
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact hv
    have hfx : (ι v) x = v.1 x := rfl
    rw [hfx]
    exact (ContinuousMap.norm_coe_le_norm v.1 x).trans hv1
  have hA_equi : Equicontinuous ((↑) : A → Disk → ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => ‖D‖ * t)
      (by
        have hmul : Tendsto (fun t : ℝ => ‖D‖ * t) (𝓝 0) (𝓝 (‖D‖ * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rwa [mul_zero] at hmul) _ fun x y f => ?_
    rcases f with ⟨f, v, hv, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := by
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact hv
    have hLip := norm_sub_le_of_isDerivative (hD v) x y
    have hDv : ‖(D v).1‖ ≤ ‖D‖ := by
      calc
        ‖(D v).1‖ = ‖D v‖ := rfl
        _ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
        _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg D)
        _ = ‖D‖ := mul_one _
    exact hLip.trans (mul_le_mul_of_nonneg_right hDv dist_nonneg)
  have hA_compact : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1) A hA_closed hA_bd hA_equi
  have hB_compact : IsCompact B :=
    hι_iso.isUniformInducing.isInducing.isCompact_iff.mpr hA_compact
  exact FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one hB_compact

/-! ### Section 4: Classification of Closed Invariant Subspaces -/

lemma isDerivative_coordinate {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) (i : Fin n) :
    IsDerivative (coordinate A v i)
      (∑ j : Fin n, (A (Pi.single j 1) i) • coordinate A v j) := by
  intro z hz
  have hExp : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • A)) (A * NormedSpace.exp (z • A)) z :=
    hasDerivAt_exp_smul_const' A z
  have hVec : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • A) v)
      (A (NormedSpace.exp (z • A) v)) z := by
    simpa using hExp.clm_apply (hasDerivAt_const z v)
  have hCoord : HasDerivAt (fun w : ℂ => (NormedSpace.exp (w • A) v) i)
      ((A (NormedSpace.exp (z • A) v)) i) z :=
    (hasDerivAt_pi.mp hVec) i
  have hev : value (coordinate A v i) =ᶠ[𝓝 z] fun w : ℂ => (NormedSpace.exp (w • A) v) i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [value_eq_of_mem_ball hw]
    rfl
  have hval : value (∑ j : Fin n, (A (Pi.single j 1) i) • coordinate A v j) z =
      (A (NormedSpace.exp (z • A) v)) i := by
    rw [value_eq_of_mem_ball hz]
    have hdecomp : NormedSpace.exp (z • A) v =
        ∑ j : Fin n, (NormedSpace.exp (z • A) v j) • Pi.single j (1 : ℂ) :=
      pi_eq_sum_univ' (NormedSpace.exp (z • A) v)
    conv_rhs => rw [hdecomp, map_sum]
    simp only [map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj : coordinate A v j ⟨z, Metric.ball_subset_closedBall hz⟩ =
        NormedSpace.exp (z • A) v j := rfl
    rw [hcj, mul_comm]
  rw [hval]
  exact hCoord.congr_of_eventuallyEq hev

lemma invariant_of_eq_span_coordinate {V : Submodule ℂ DiskFn} {n : ℕ}
    (A : Vec n →L[ℂ] Vec n) (v : Vec n)
    (hV_eq : V = Submodule.span ℂ (Set.range (coordinate A v))) :
    Invariant V := by
  intro f hf
  rw [hV_eq] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    refine ⟨∑ j : Fin n, (A (Pi.single j 1) i) • coordinate A v j, ?_,
      isDerivative_coordinate A v i⟩
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    exact ⟨0, Submodule.zero_mem _, isDerivative_zero⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨gx, hgxV, hgx⟩
    rcases ihy with ⟨gy, hgyV, hgy⟩
    exact ⟨gx + gy, Submodule.add_mem _ hgxV hgyV, isDerivative_add hgx hgy⟩
  | smul c x _ ihx =>
    rcases ihx with ⟨gx, hgxV, hgx⟩
    exact ⟨c • gx, Submodule.smul_mem _ c hgxV, isDerivative_smul c hgx⟩

lemma exists_coordinate_of_invariant {V : Submodule ℂ DiskFn}
    (hV : IsClosed (V : Set DiskFn)) (hInv : Invariant V) :
    ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
      V = Submodule.span ℂ (Set.range (coordinate A v)) := by
  obtain ⟨D, hD⟩ := exists_deriv_clm hV hInv
  have : FiniteDimensional ℂ V := finiteDimensional_of_invariant hV hInv
  let n := Module.finrank ℂ V
  let b : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
  let Alin : Vec n →ₗ[ℂ] Vec n :=
    { toFun := fun w i => ∑ j : Fin n, b.repr (D (b i)) j * w j
      map_add' := fun w₁ w₂ => by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  let A : Vec n →L[ℂ] Vec n := Alin.toContinuousLinearMap
  let v : Vec n := fun i => (b i).1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hb_eq : ∀ i : Fin n, (b i).1 = coordinate A v i := by
    intro i
    let U : ℂ → Vec n := fun z k => value (b k).1 z
    have hU : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt U (A (U z)) z := by
      intro z hz
      rw [hasDerivAt_pi]
      intro k
      have hk := hD (b k) z hz
      have hrep : D (b k) = ∑ j : Fin n, b.repr (D (b k)) j • b j := (b.sum_repr (D (b k))).symm
      have hval : value (D (b k)).1 z = A (U z) k := by
        rw [value_eq_of_mem_ball hz]
        have hcoe : (D (b k)).1 = ∑ j : Fin n, b.repr (D (b k)) j • (b j).1 := by
          have hsub := congrArg V.subtype hrep
          rw [map_sum] at hsub
          simp only [map_smul] at hsub
          exact hsub
        rw [hcoe]
        simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        change ∑ j : Fin n, b.repr (D (b k)) j * (b j).1 ⟨z, Metric.ball_subset_closedBall hz⟩ =
          ∑ j : Fin n, b.repr (D (b k)) j * value (b j).1 z
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [value_eq_of_mem_ball hz]
      rw [hval] at hk
      exact hk
    let Ψ : ℂ → Vec n := fun z => NormedSpace.exp ((-z) • A) (U z)
    have hΨ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Ψ 0 z := by
      intro z hz
      have hExp : HasDerivAt (fun w : ℂ => NormedSpace.exp ((-w) • A))
          (-(NormedSpace.exp ((-z) • A) * A)) z := by
        have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • A))
            (NormedSpace.exp ((-z) • A) * A) (-z) :=
          hasDerivAt_exp_smul_const A (-z)
        have h2 : HasDerivAt (fun w : ℂ => NormedSpace.exp ((-w) • A))
            ((-1 : ℂ) • (NormedSpace.exp ((-z) • A) * A)) z :=
          h1.scomp z (hasDerivAt_neg z)
        exact h2.congr_deriv (by ext w i; simp)
      have hprod := hExp.clm_apply (hU z hz)
      have hzero : (-(NormedSpace.exp ((-z) • A) * A)) (U z) +
          NormedSpace.exp ((-z) • A) (A (U z)) = 0 := by
        change -(NormedSpace.exp ((-z) • A) (A (U z))) + NormedSpace.exp ((-z) • A) (A (U z)) = 0
        rw [neg_add_cancel]
      rw [hzero] at hprod
      exact hprod
    have hΨ_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ z = Ψ 0 := by
      intro z hz
      have hmv := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun u hu => (hΨ_deriv u hu).hasDerivWithinAt)
        (fun u _ => by simp)
        (Metric.mem_ball_self zero_lt_one) hz
      simp only [zero_mul] at hmv
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hmv)
    have hU_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = NormedSpace.exp (z • A) v := by
      intro z hz
      have h0 : Ψ 0 = v := by
        dsimp [Ψ]
        rw [show (-0 : ℂ) • A = 0 by rw [neg_zero]; exact zero_smul ℂ A, NormedSpace.exp_zero]
        ext k
        simp [U, v, value_eq_apply (Metric.mem_closedBall_self zero_le_one)]
      have hΨz : NormedSpace.exp ((-z) • A) (U z) = v := (hΨ_const z hz).trans h0
      have hcomm : Commute (z • A) ((-z) • A) := by
        rw [neg_smul z A]
        exact (Commute.refl (z • A)).neg_right
      have hinv : NormedSpace.exp (z • A) * NormedSpace.exp ((-z) • A) = 1 := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm
          ((NormedSpace.expSeries_radius_eq_top ℂ (Vec n →L[ℂ] Vec n)).symm ▸ edist_lt_top _ _)
          ((NormedSpace.expSeries_radius_eq_top ℂ (Vec n →L[ℂ] Vec n)).symm ▸ edist_lt_top _ _),
          show z • A + (-z) • A = 0 by rw [neg_smul z A, add_neg_cancel],
          NormedSpace.exp_zero]
      calc
        U z = (1 : Vec n →L[ℂ] Vec n) (U z) := rfl
        _ = (NormedSpace.exp (z • A) * NormedSpace.exp ((-z) • A)) (U z) := by rw [hinv]
        _ = NormedSpace.exp (z • A) (NormedSpace.exp ((-z) • A) (U z)) := rfl
        _ = NormedSpace.exp (z • A) v := by rw [hΨz]
    refine diskFn_ext_on_ball fun z hz => ?_
    rw [value_eq_of_mem_ball hz, value_eq_of_mem_ball hz]
    have h1 : (b i).1 ⟨z, Metric.ball_subset_closedBall hz⟩ = U z i :=
      (value_eq_of_mem_ball hz).symm
    have h2 : coordinate A v i ⟨z, Metric.ball_subset_closedBall hz⟩ =
        (NormedSpace.exp (z • A) v) i := rfl
    rw [h1, h2, hU_eq z hz]
  refine ⟨n, A, v, Submodule.ext fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · have hrep : (⟨f, hf⟩ : V) = ∑ i : Fin n, b.repr ⟨f, hf⟩ i • b i :=
      (b.sum_repr ⟨f, hf⟩).symm
    have hf_eq : f = ∑ i : Fin n, b.repr ⟨f, hf⟩ i • coordinate A v i := by
      have hsub := congrArg V.subtype hrep
      rw [map_sum] at hsub
      simp only [map_smul, Submodule.coe_subtype, hb_eq] at hsub
      exact hsub
    rw [hf_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  · have hsub : Submodule.span ℂ (Set.range (coordinate A v)) ≤ V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [← hb_eq i]
      exact (b i).2
    exact hsub hf

/-! ### Section 5: Closed Invariant Subalgebras Consist of Constants -/

lemma subsingleton_of_finite_isPreconnected {S : Set ℂ}
    (hfin : S.Finite) (hconn : IsPreconnected S) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  let U : Set ℂ := ({a} : Set ℂ)ᶜ
  let W : Set ℂ := (S \ {a})ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hW : IsOpen W := (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hcov : S ⊆ U ∪ W := by
    intro x hx
    by_cases hxa : x = a
    · right
      simp [W, hxa]
    · left
      simp [U, hxa]
  have hSU : (S ∩ U).Nonempty := ⟨b, hb, by simp [U, Ne.symm hab]⟩
  have hSW : (S ∩ W).Nonempty := ⟨a, ha, by simp [W]⟩
  have hUW : (S ∩ (U ∩ W)).Nonempty := hconn U W hU hW hcov hSU hSW
  rcases hUW with ⟨x, hxS, hxU, hxW⟩
  simp only [U, W, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff, not_and] at hxU hxW
  exact hxW hxS hxU

lemma const_of_invariant_mul {V : Submodule ℂ DiskFn}
    (hV : IsClosed (V : Set DiskFn)) (hInv : Invariant V)
    (hmul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) :
    ∀ f ∈ V, ∃ c : ℂ, ∀ z : Disk, f z = c := by
  have : FiniteDimensional ℂ V := finiteDimensional_of_invariant hV hInv
  intro f hf
  have hpow : ∀ k : ℕ, f ^ (k + 1) ∈ V := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ]
      exact hmul _ ih f hf
  let m := Module.finrank ℂ V
  let vec : Fin (m + 1) → V := fun k => ⟨f ^ (k.val + 1), hpow k.val⟩
  have hnot : ¬ LinearIndependent ℂ vec := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, m] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  rcases hnot with ⟨c, hsum, k₀, hk₀⟩
  let P : Polynomial ℂ := ∑ k : Fin (m + 1), Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff (k₀.val + 1) = c k₀ := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        have hne : k₀.val + 1 ≠ k.val + 1 := fun h => hk (Fin.ext (by omega)).symm
        rw [if_neg hne, mul_zero]
      · simp
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hk₀ hcoeff.symm
  have hroot : ∀ z : Disk, P.eval (f z) = 0 := by
    intro z
    have hsum_val : (∑ k : Fin (m + 1), c k • vec k).1 z = 0 := by
      rw [hsum]
      rfl
    simpa [P, vec, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] using hsum_val
  have hfin : (Set.range f).Finite := by
    have hsub : Set.range f ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro _ ⟨z, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      exact hroot z
    exact (P.roots.toFinset.finite_toSet).subset hsub
  have hconn : IsPreconnected (Set.range f) := by
    have hdisk : IsPreconnected (Set.univ : Set Disk) := by
      have hconv : IsPreconnected (Subtype.val '' (Set.univ : Set Disk)) := by
        rw [Subtype.coe_image_univ]
        exact (convex_closedBall (0 : ℂ) 1).isPreconnected
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hconv
    rw [← Set.image_univ]
    exact hdisk.image f f.continuous.continuousOn
  have hsub : (Set.range f).Subsingleton := subsingleton_of_finite_isPreconnected hfin hconn
  refine ⟨f ⟨0, Metric.mem_closedBall_self zero_le_one⟩, fun z => ?_⟩
  exact hsub ⟨z, rfl⟩ ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩

end MO328521Proof

open OMA.S_mo_328521 MO328521Proof

theorem OMA.solution : type_of% @OMA.S_mo_328521.main := by
  intro V hV
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact exists_coordinate_of_invariant hV
    · rintro ⟨n, A, v, hV_eq⟩
      exact invariant_of_eq_span_coordinate A v hV_eq
  · exact exists_deriv_clm hV
  · exact const_of_invariant_mul hV
