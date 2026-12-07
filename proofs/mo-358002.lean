import OMAStatements.S_mo_358002

/-!
# Pointwise wave equation for smooth Schwartz kernels

We prove that on any closed smooth Riemannian manifold `(M, g)`, for any essentially self-adjoint
linear differential operator `D` on `L²(M)` whose unitary wave group `U(t) = e^{itD}` preserves
operators with smooth Schwartz kernels, every smooth Schwartz kernel `k ∈ C^∞(M × M, ℂ)` satisfies
`(d/dt) (e^{itD} k)(x, y) = i (D e^{itD} k)(x, y)` pointwise for all `t ∈ ℝ` and `x, y ∈ M`.

The proof has six steps:
1. Establish finiteness and open-positivity of the Riemannian volume measure `M.vol`.
2. Construct the bounded integral operator `T_k` on `L²(M)` for every `k ∈ C^∞(M × M, ℂ)` and
   prove uniqueness and shrinking-ball recovery of smooth Schwartz kernels.
3. Apply `D` smoothly to the first variable (`D_x k ∈ C^∞(M × M, ℂ)`), prove `D̄ ∘ T_k = T_{D_x k}`
   by Fubini and essential self-adjointness, deduce `D̄ ∘ U(t) ∘ T_k = U(t) ∘ T_{D_x k}`, and
   derive the second-order Taylor estimate for `s ↦ ⟪φ, U(t + s) T_k u⟫` using `D_x² k`.
4. Realize `C^∞(M × M, ℂ)` as a closed `ℝ`-submodule `JetSub` of a countable product of Banach
   spaces of continuous local jet sections (hence complete, Baire, and separable).
5. Prove the Fréchet closed graph theorem on `JetSub` and deduce continuity of each kernel
   propagator `Φ_s : k ↦ e^{isD} k`.
6. Prove Borel measurability of local jet seminorms `s ↦ ‖jet(Φ_s k)‖`, apply Steinhaus's theorem
   to obtain local equicontinuity of `{Φ_s}` near `0` (hence uniform `C⁰` boundedness of
   `s ↦ Φ_{t+s}(D_x² k)` on `[-1, 1]`), and pass to the shrinking-ball limit at `(x, y)`.
-/

noncomputable section

namespace MO358002

open OMA.S_mo_358002 Bundle Filter MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology ENNReal Pointwise Classical

/-! ### Section 1: Finiteness and open-positivity of Riemannian volume -/

def localDensity {n : ℕ} (M : ClosedRiemannianManifold n) (p : M.Carrier) (z : Euc n) : ℝ :=
  Real.sqrt
    |Matrix.det fun i j : Fin n =>
      inner ℝ
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (chartAt (Euc n) p).symm z (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (chartAt (Euc n) p).symm z (EuclideanSpace.single j 1))|

lemma localDensity_continuousAt_and_pos {n : ℕ} (M : ClosedRiemannianManifold n) (p : M.Carrier)
    {z : Euc n} (hz : z ∈ (chartAt (Euc n) p).target) :
    ContinuousAt (localDensity M p) z ∧ 0 < localDensity M p z := by
  let e := chartAt (Euc n) p
  have he_symm : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ e.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz)
  have hvec_smooth : ∀ i : Fin n,
      ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n).tangent ∞
        (fun w : Euc n =>
          (⟨e.symm w, mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single i 1)⟩ :
            TangentBundle 𝓘(ℝ, Euc n) M.Carrier)) z := by
    intro i
    have htm : ContMDiffOn 𝓘(ℝ, Euc n).tangent 𝓘(ℝ, Euc n).tangent ∞
        (tangentMapWithin 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm e.target)
        (π (Euc n) (TangentSpace 𝓘(ℝ, Euc n)) ⁻¹' e.target) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞)
        (x := p)).contMDiffOn_tangentMapWithin le_rfl e.open_target.uniqueMDiffOn
    have hopen_pre : IsOpen (π (Euc n) (TangentSpace 𝓘(ℝ, Euc n)) ⁻¹' e.target) :=
      e.open_target.preimage (FiberBundle.continuous_proj (Euc n) (TangentSpace 𝓘(ℝ, Euc n)))
    have htm_at : ContMDiffAt 𝓘(ℝ, Euc n).tangent 𝓘(ℝ, Euc n).tangent ∞
        (tangentMapWithin 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm e.target)
        (⟨z, EuclideanSpace.single i 1⟩ : TangentBundle 𝓘(ℝ, Euc n) (Euc n)) :=
      htm.contMDiffAt (hopen_pre.mem_nhds hz)
    have hsec : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n).tangent ∞
        (fun w : Euc n =>
          (⟨w, EuclideanSpace.single i 1⟩ : TangentBundle 𝓘(ℝ, Euc n) (Euc n))) z :=
      contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, by
        simpa using (contMDiffAt_const :
          ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ (fun _ : Euc n => EuclideanSpace.single i (1 : ℝ)) z)⟩
    refine (htm_at.comp z hsec).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    dsimp only [Function.comp_def, tangentMapWithin]
    have hmd : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := p)).contMDiffAt
        (e.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
    rw [mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffOn w hw) hmd]
  have hentry_cont : ∀ i j : Fin n,
      ContinuousAt (fun w : Euc n =>
        inner ℝ (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single j 1))) z :=
    fun i j => ((hvec_smooth i).inner_bundle (hvec_smooth j)).continuousAt
  have hdet_cont : ContinuousAt (fun w : Euc n =>
      Matrix.det fun i j : Fin n =>
        inner ℝ (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single j 1))) z := by
    rw [continuousAt_def]
    have hmat : ContinuousAt (fun w : Euc n => fun i j : Fin n =>
        inner ℝ (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm w (EuclideanSpace.single j 1))) z :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hentry_cont i j
    exact (continuous_id.matrix_det.continuousAt.comp hmat)
  have hcont : ContinuousAt (localDensity M p) z :=
    Real.continuous_sqrt.continuousAt.comp (continuous_abs.continuousAt.comp hdet_cont)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z) := by
    intro v₁ v₂ hv
    have hx : e.symm z ∈ e.source := e.map_target hz
    have h1 : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e (e.symm z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := p)).contMDiffAt
        (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z :=
      he_symm.mdifferentiableAt (by simp)
    have hev : e ∘ e.symm =ᶠ[𝓝 z] id :=
      eventually_of_mem (e.open_target.mem_nhds hz) fun w hw => e.right_inv hw
    have hcomp := mfderiv_comp z h1 h2
    rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id] at hcomp
    have hlin : ∀ v, mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e (e.symm z)
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z v) = v :=
      fun v => (DFunLike.congr_fun hcomp v).symm
    rw [← hlin v₁, ← hlin v₂, hv]
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    inner ℝ (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z (EuclideanSpace.single j 1))
  have hGpos : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · ext i j; change G j i = G i j; exact real_inner_comm _ _
    · let u : Euc n := ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)
      have hu : u ≠ 0 := by
        intro h0
        apply hv; ext i
        have hi := congrArg (fun w : Euc n => w i) h0
        simpa [u, PiLp.single_apply, Pi.single_apply] using hi
      have hfu : mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z u ≠ 0 := by
        intro h0
        exact hu (hinj (h0.trans (map_zero _).symm))
      have hcalc : star v ⬝ᵥ G.mulVec v =
          inner ℝ (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z u)
            (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z u) := by
        let φ : Euc n →L[ℝ] TangentSpace 𝓘(ℝ, Euc n) (e.symm z) :=
          mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) e.symm z
        change ∑ i : Fin n, star (v i) * ∑ j : Fin n,
            inner ℝ (φ (EuclideanSpace.single i 1)) (φ (EuclideanSpace.single j 1)) * v j =
          inner ℝ (φ (∑ i : Fin n, v i • EuclideanSpace.single i 1))
            (φ (∑ j : Fin n, v j • EuclideanSpace.single j 1))
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_trivial, Finset.mul_sum, map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, real_inner_smul_right]; ring
      rw [hcalc]
      exact real_inner_self_pos.mpr hfu
  have hpos : 0 < localDensity M p z :=
    Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_gt hGpos.det_pos))
  exact ⟨hcont, hpos⟩

lemma vol_isFiniteMeasure {n : ℕ} (M : ClosedRiemannianManifold n) :
    IsFiniteMeasure M.vol := by
  have hloc : ∀ p : M.Carrier, ∃ U : Set M.Carrier, IsOpen U ∧ p ∈ U ∧ M.vol U < ⊤ := by
    intro p
    let e := chartAt (Euc n) p
    have hp : p ∈ e.source := mem_chart_source (Euc n) p
    have hpt : e p ∈ e.target := e.map_source hp
    obtain ⟨r, hr, hcb⟩ := Metric.isOpen_iff.mp e.open_target (e p) hpt
    let r2 : ℝ := r / 2
    have hr2 : 0 < r2 := half_pos hr
    have hcb2 : closedBall (e p) r2 ⊆ e.target :=
      (closedBall_subset_ball (half_lt_self hr)).trans hcb
    have hcont : ContinuousOn (localDensity M p) (closedBall (e p) r2) :=
      fun z hz => (localDensity_continuousAt_and_pos M p (hcb2 hz)).1.continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e p) r2).exists_bound_of_continuousOn hcont
    let C' : ℝ := max C 0
    let U : Set M.Carrier := e.source ∩ e ⁻¹' ball (e p) r2
    have hUo : IsOpen U := e.isOpen_inter_preimage isOpen_ball
    have hpU : p ∈ U := ⟨hp, mem_ball_self hr2⟩
    have hvol : M.vol U = ∫⁻ z in e '' U, ENNReal.ofReal (localDensity M p z) ∂volume :=
      M.vol_isRiemannian p U hUo.measurableSet inter_subset_left
    have himg : e '' U ⊆ ball (e p) r2 := by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    have hle : M.vol U ≤ ENNReal.ofReal C' * volume (ball (e p) r2) := by
      rw [hvol]
      calc ∫⁻ z in e '' U, ENNReal.ofReal (localDensity M p z) ∂volume
          ≤ ∫⁻ z in ball (e p) r2, ENNReal.ofReal (localDensity M p z) ∂volume :=
            lintegral_mono_set himg
        _ ≤ ∫⁻ _ in ball (e p) r2, ENNReal.ofReal C' ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal ?_
            have h1 := hC z (ball_subset_closedBall hz)
            exact ((le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h1)).trans (le_max_left _ _)
        _ = ENNReal.ofReal C' * volume (ball (e p) r2) := by rw [setLIntegral_const]
    have hfin : ENNReal.ofReal C' * volume (ball (e p) r2) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    exact ⟨U, hUo, hpU, lt_of_le_of_lt hle hfin⟩
  choose U hUo hpU hUfin using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun p _ => mem_iUnion.mpr ⟨p, hpU p⟩
  have hsum_lt : ∑ p ∈ s, M.vol (U p) < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => hUfin p
  exact ⟨lt_of_le_of_lt ((measure_mono hs).trans (measure_biUnion_finset_le s U)) hsum_lt⟩

lemma vol_isOpenPosMeasure {n : ℕ} (M : ClosedRiemannianManifold n) :
    M.vol.IsOpenPosMeasure := by
  refine ⟨fun O hOo hOne => ?_⟩
  rcases hOne with ⟨p, hpO⟩
  let e := chartAt (Euc n) p
  have hp : p ∈ e.source := mem_chart_source (Euc n) p
  have hpt : e p ∈ e.target := e.map_source hp
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (O ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hOo.inter e.open_source)
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (O ∩ e.source) := by
    refine ⟨hpt, ?_⟩
    rw [mem_preimage, e.left_inv hp]
    exact ⟨hpO, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e p) hmem
  let r2 : ℝ := r / 2
  have hr2 : 0 < r2 := half_pos hr
  have hcb : closedBall (e p) r2 ⊆ e.target ∩ e.symm ⁻¹' (O ∩ e.source) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcont : ContinuousOn (localDensity M p) (closedBall (e p) r2) :=
    fun z hz => (localDensity_continuousAt_and_pos M p (hcb hz).1).1.continuousWithinAt
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (e p) r2).exists_isMinOn
    ⟨e p, mem_closedBall_self hr2.le⟩ hcont
  have hcpos : 0 < localDensity M p z₀ :=
    (localDensity_continuousAt_and_pos M p (hcb hz₀).1).2
  let V : Set M.Carrier := e.source ∩ e ⁻¹' ball (e p) r2
  have hVo : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hVO : V ⊆ O := by
    rintro x ⟨hxs, hxb⟩
    have := (hcb (ball_subset_closedBall hxb)).2
    rw [mem_preimage, e.left_inv hxs] at this
    exact this.1
  have himg : e '' V = ball (e p) r2 := by
    ext z; constructor
    · rintro ⟨x, ⟨_, hxb⟩, rfl⟩; exact hxb
    · intro hzb
      have hzt : z ∈ e.target := (hcb (ball_subset_closedBall hzb)).1
      refine ⟨e.symm z, ⟨e.map_target hzt, ?_⟩, e.right_inv hzt⟩
      rw [mem_preimage, e.right_inv hzt]; exact hzb
  have hvolV : M.vol V = ∫⁻ z in ball (e p) r2, ENNReal.ofReal (localDensity M p z) ∂volume := by
    rw [M.vol_isRiemannian p V hVo.measurableSet inter_subset_left, himg]; rfl
  have hge : ENNReal.ofReal (localDensity M p z₀) * volume (ball (e p) r2) ≤ M.vol O := by
    refine le_trans ?_ (measure_mono hVO)
    rw [hvolV]
    calc ENNReal.ofReal (localDensity M p z₀) * volume (ball (e p) r2)
        = ∫⁻ _ in ball (e p) r2, ENNReal.ofReal (localDensity M p z₀) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in ball (e p) r2, ENNReal.ofReal (localDensity M p z) ∂volume :=
          setLIntegral_mono' measurableSet_ball fun z hz =>
            ENNReal.ofReal_le_ofReal (hmin (ball_subset_closedBall hz))
  have hpos : 0 < ENNReal.ofReal (localDensity M p z₀) * volume (ball (e p) r2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcpos).ne'
      (isOpen_ball.measure_pos volume ⟨e p, mem_ball_self hr2⟩).ne'
  exact (lt_of_lt_of_le hpos hge).ne'

/-! ### Section 2: Bounded Schwartz-kernel operators and shrinking-ball recovery -/

def supNorm {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) : ℝ :=
  sSup (insert (0 : ℝ) ((fun q : M.Carrier × M.Carrier => ‖k.1 q‖) '' univ))

lemma supNorm_bddAbove {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    BddAbove (insert (0 : ℝ) ((fun q : M.Carrier × M.Carrier => ‖k.1 q‖) '' univ)) :=
  ((isCompact_univ.image k.2.continuous.norm).bddAbove).insert 0

lemma supNorm_nonneg {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    0 ≤ supNorm M k :=
  le_csSup (supNorm_bddAbove M k) (mem_insert 0 _)

lemma norm_le_supNorm {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M)
    (q : M.Carrier × M.Carrier) : ‖k.1 q‖ ≤ supNorm M k :=
  le_csSup (supNorm_bddAbove M k) (mem_insert_of_mem 0 ⟨q, mem_univ q, rfl⟩)

lemma supNorm_le_iff {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M)
    {C : ℝ} (hC : 0 ≤ C) :
    supNorm M k ≤ C ↔ ∀ q : M.Carrier × M.Carrier, ‖k.1 q‖ ≤ C := by
  constructor
  · exact fun h q => (norm_le_supNorm M k q).trans h
  · intro h
    refine csSup_le ⟨0, mem_insert 0 _⟩ ?_
    rintro _ (rfl | ⟨q, -, rfl⟩)
    · exact hC
    · exact h q

def kernelAdd {n : ℕ} (M : ClosedRiemannianManifold n) (k₁ k₂ : SmoothKernel M) :
    SmoothKernel M :=
  ⟨fun q => k₁.1 q + k₂.1 q, k₁.2.add k₂.2⟩

def kernelSub {n : ℕ} (M : ClosedRiemannianManifold n) (k₁ k₂ : SmoothKernel M) :
    SmoothKernel M :=
  ⟨fun q => k₁.1 q - k₂.1 q, k₁.2.sub k₂.2⟩

def kernelZero {n : ℕ} (M : ClosedRiemannianManifold n) : SmoothKernel M :=
  ⟨fun _ => 0, contMDiff_const⟩

def kernelNeg {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) : SmoothKernel M :=
  ⟨fun q => -k.1 q, k.2.neg⟩

def kernelSMul {n : ℕ} (M : ClosedRiemannianManifold n) (c : ℝ) (k : SmoothKernel M) :
    SmoothKernel M :=
  ⟨fun q => (c : ℂ) * k.1 q,
    ((ContinuousLinearMap.mul ℝ ℂ (c : ℂ)).contDiff.contMDiff.comp k.2)⟩

instance instAddCommGroupKernel {n : ℕ} (M : ClosedRiemannianManifold n) :
    AddCommGroup (SmoothKernel M) where
  add := kernelAdd M
  zero := kernelZero M
  neg := kernelNeg M
  sub := kernelSub M
  nsmul m k := kernelSMul M m k
  zsmul m k := kernelSMul M m k
  add_assoc a b c := Subtype.ext (funext fun q => add_assoc (a.1 q) (b.1 q) (c.1 q))
  zero_add a := Subtype.ext (funext fun q => zero_add (a.1 q))
  add_zero a := Subtype.ext (funext fun q => add_zero (a.1 q))
  add_comm a b := Subtype.ext (funext fun q => add_comm (a.1 q) (b.1 q))
  neg_add_cancel a := Subtype.ext (funext fun q => neg_add_cancel (a.1 q))
  sub_eq_add_neg a b := Subtype.ext (funext fun q => sub_eq_add_neg (a.1 q) (b.1 q))
  nsmul_zero a := Subtype.ext (funext fun q => by change ((0 : ℕ) : ℝ) * a.1 q = 0; simp)
  nsmul_succ m a := Subtype.ext (funext fun q => by
    change (((m + 1 : ℕ) : ℝ) : ℂ) * a.1 q = ((m : ℝ) : ℂ) * a.1 q + a.1 q; push_cast; ring)
  zsmul_zero' a := Subtype.ext (funext fun q => by change (((0 : ℤ) : ℝ) : ℂ) * a.1 q = 0; simp)
  zsmul_succ' m a := Subtype.ext (funext fun q => by
    change ((((m + 1 : ℕ) : ℤ) : ℝ) : ℂ) * a.1 q = (((m : ℕ) : ℝ) : ℂ) * a.1 q + a.1 q
    push_cast; ring)
  zsmul_neg' m a := Subtype.ext (funext fun q => by
    change (((Int.negSucc m) : ℝ) : ℂ) * a.1 q = -(((((m + 1 : ℕ) : ℤ) : ℝ) : ℂ) * a.1 q)
    simp [Int.negSucc_eq]; ring)

instance instModuleRealKernel {n : ℕ} (M : ClosedRiemannianManifold n) :
    Module ℝ (SmoothKernel M) where
  smul := kernelSMul M
  one_smul a := Subtype.ext (funext fun q => by change ((1 : ℝ) : ℂ) * a.1 q = a.1 q; simp)
  mul_smul r s a := Subtype.ext (funext fun q => by
    change (((r * s : ℝ) : ℂ)) * a.1 q = (r : ℂ) * ((s : ℂ) * a.1 q); push_cast; ring)
  smul_zero r := Subtype.ext (funext fun _ => by change (r : ℂ) * 0 = 0; simp)
  smul_add r a b := Subtype.ext (funext fun q => by
    change (r : ℂ) * (a.1 q + b.1 q) = (r : ℂ) * a.1 q + (r : ℂ) * b.1 q; ring)
  add_smul r s a := Subtype.ext (funext fun q => by
    change (((r + s : ℝ) : ℂ)) * a.1 q = (r : ℂ) * a.1 q + (s : ℂ) * a.1 q; push_cast; ring)
  zero_smul a := Subtype.ext (funext fun q => by change ((0 : ℝ) : ℂ) * a.1 q = 0; simp)

lemma l2_integrable {n : ℕ} (M : ClosedRiemannianManifold n) (u : L2Space M) :
    Integrable (u : M.Carrier → ℂ) M.vol := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  exact (Lp.memLp u).integrable one_le_two

lemma l2_integral_norm_le {n : ℕ} (M : ClosedRiemannianManifold n) (u : L2Space M) :
    ∫ y, ‖(u : M.Carrier → ℂ) y‖ ∂M.vol ≤ (M.vol univ).toReal ^ ((1 : ℝ) / 2) * ‖u‖ := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (one_le_two : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable u)
  have h2 : ∫ y, ‖(u : M.Carrier → ℂ) y‖ ∂M.vol =
      (eLpNorm (u : M.Carrier → ℂ) 1 M.vol).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => norm_nonneg _) (Lp.aestronglyMeasurable u).norm]
    congr 1; refine lintegral_congr fun y => by rw [← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
  have hfin : eLpNorm (u : M.Carrier → ℂ) 2 M.vol * M.vol univ ^ (1 / (1 : ℝ) - 1 / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top M.vol univ))
  rw [h2]
  have h3 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def] at h3
  have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp, mul_comm] at h3
  exact h3

lemma smoothFun_memLp {n : ℕ} (M : ClosedRiemannianManifold n) (f : SmoothFun M) :
    MemLp f.1 2 M.vol := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.2.continuous.continuousOn
  exact MemLp.of_bound f.2.continuous.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC x (mem_univ x))

def toL2 {n : ℕ} (M : ClosedRiemannianManifold n) (f : SmoothFun M) : L2Space M :=
  (smoothFun_memLp M f).toLp f.1

lemma toL2_represents {n : ℕ} (M : ClosedRiemannianManifold n) (f : SmoothFun M) :
    RepresentsInL2 M (toL2 M f) f.1 :=
  (smoothFun_memLp M f).coeFn_toLp

lemma represents_unique {n : ℕ} (M : ClosedRiemannianManifold n) {u₁ u₂ : L2Space M}
    {f : M.Carrier → ℂ} (h₁ : RepresentsInL2 M u₁ f) (h₂ : RepresentsInL2 M u₂ f) :
    u₁ = u₂ :=
  Lp.ext_iff.mpr (Filter.EventuallyEq.trans h₁ (Filter.EventuallyEq.symm h₂))

lemma kernelFun_continuous {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M)
    (u : L2Space M) :
    Continuous (fun x : M.Carrier => ∫ y, k.1 (x, y) * (u : M.Carrier → ℂ) y ∂M.vol) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y => supNorm M k * ‖(u : M.Carrier → ℂ) y‖) ?_ ?_ ((l2_integrable M u).norm.const_mul _) ?_
  · exact Eventually.of_forall fun x =>
      ((k.2.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (x, y)) (norm_nonneg _)
  · exact Eventually.of_forall fun y =>
      ((k.2.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).mul
        continuousAt_const

lemma kernelFun_memLp {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M)
    (u : L2Space M) :
    MemLp (fun x : M.Carrier => ∫ y, k.1 (x, y) * (u : M.Carrier → ℂ) y ∂M.vol) 2 M.vol := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  refine MemLp.of_bound (kernelFun_continuous M k u).aestronglyMeasurable
    (supNorm M k * ∫ y, ‖(u : M.Carrier → ℂ) y‖ ∂M.vol) (Eventually.of_forall fun x => ?_)
  calc ‖∫ y, k.1 (x, y) * (u : M.Carrier → ℂ) y ∂M.vol‖
      ≤ ∫ y, ‖k.1 (x, y) * (u : M.Carrier → ℂ) y‖ ∂M.vol := norm_integral_le_integral_norm _
    _ ≤ ∫ y, supNorm M k * ‖(u : M.Carrier → ℂ) y‖ ∂M.vol := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((l2_integrable M u).norm.const_mul _) (Eventually.of_forall fun y => ?_)
        dsimp only; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (x, y)) (norm_nonneg _)
    _ = supNorm M k * ∫ y, ‖(u : M.Carrier → ℂ) y‖ ∂M.vol := integral_const_mul _ _

lemma kernel_prod_integrable {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M)
    (u : L2Space M) (x : M.Carrier) :
    Integrable (fun y => k.1 (x, y) * (u : M.Carrier → ℂ) y) M.vol := by
  refine Integrable.mono' ((l2_integrable M u).norm.const_mul (supNorm M k))
    (((k.2.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (x, y)) (norm_nonneg _)

def kernelLinearMap {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    L2Space M →ₗ[ℂ] L2Space M :=
    { toFun := fun u => (kernelFun_memLp M k u).toLp _
      map_add' := fun u₁ u₂ => by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(kernelFun_memLp M k (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((kernelFun_memLp M k u₁).toLp _) ((kernelFun_memLp M k u₂).toLp _),
          (kernelFun_memLp M k u₁).coeFn_toLp, (kernelFun_memLp M k u₂).coeFn_toLp]
          with x hx hadd hx₁ hx₂
        rw [hx, hadd, Pi.add_apply, hx₁, hx₂, ← integral_add (kernel_prod_integrable M k u₁ x)
          (kernel_prod_integrable M k u₂ x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(kernelFun_memLp M k (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((kernelFun_memLp M k u).toLp _),
          (kernelFun_memLp M k u).coeFn_toLp] with x hx hsm hx₁
        rw [hx, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hx₁, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }

def kernelOp {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    L2Space M →L[ℂ] L2Space M :=
  (kernelLinearMap M k).mkContinuous
    (supNorm M k * (M.vol univ).toReal)
    (fun u => by
      change ‖(kernelFun_memLp M k u).toLp _‖ ≤ _
      have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
      let B : ℝ := supNorm M k * ∫ y, ‖(u : M.Carrier → ℂ) y‖ ∂M.vol
      have hBnn : 0 ≤ B :=
        mul_nonneg (supNorm_nonneg M k) (integral_nonneg fun _ => norm_nonneg _)
      have hpt : ∀ x, ‖∫ y, k.1 (x, y) * (u : M.Carrier → ℂ) y ∂M.vol‖ ≤ B := fun x =>
        (norm_integral_le_integral_norm _).trans <|
          (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((l2_integrable M u).norm.const_mul _) (Eventually.of_forall fun y => by
              dsimp only; rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (x, y))
                (norm_nonneg _))).trans (integral_const_mul _ _).le
      have hnorm : ‖(kernelFun_memLp M k u).toLp _‖ ≤
          (M.vol univ).toReal ^ ((1 : ℝ) / 2) * B := by
        have hae : ∀ᵐ x ∂M.vol, ‖((kernelFun_memLp M k u).toLp _ : M.Carrier → ℂ) x‖ ≤ B := by
          filter_upwards [(kernelFun_memLp M k u).coeFn_toLp] with x hx
          rw [hx]; exact hpt x
        have he : eLpNorm ((kernelFun_memLp M k u).toLp _ : M.Carrier → ℂ) 2 M.vol ≤ _ := eLpNorm_le_of_ae_bound hae
        rw [Lp.norm_def]
        have hfin : M.vol univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal B ≠ ⊤ :=
          ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top M.vol univ))
            ENNReal.ofReal_ne_top
        have htr := ENNReal.toReal_mono hfin he
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBnn, ← ENNReal.toReal_rpow] at htr
        simpa [one_div] using htr
      calc ‖(kernelFun_memLp M k u).toLp _‖
          ≤ (M.vol univ).toReal ^ ((1 : ℝ) / 2) *
              (supNorm M k * ((M.vol univ).toReal ^ ((1 : ℝ) / 2) * ‖u‖)) :=
            hnorm.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (l2_integral_norm_le M u) (supNorm_nonneg M k))
              (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        _ = supNorm M k * ((M.vol univ).toReal ^ ((1 : ℝ) / 2) *
              (M.vol univ).toReal ^ ((1 : ℝ) / 2)) * ‖u‖ := by ring
        _ = supNorm M k * (M.vol univ).toReal * ‖u‖ := by
            rw [← Real.rpow_add' ENNReal.toReal_nonneg (by norm_num)]
            norm_num)

lemma kernelOp_isSchwartz {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    IsSchwartzKernelOf M k (kernelOp M k) := fun u =>
  (kernelFun_memLp M k u).coeFn_toLp

lemma kernelOp_norm_le {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) :
    ‖kernelOp M k‖ ≤ supNorm M k * (M.vol univ).toReal :=
  LinearMap.mkContinuous_norm_le (kernelLinearMap M k)
    (mul_nonneg (supNorm_nonneg M k) ENNReal.toReal_nonneg) _

lemma eq_kernelOp_of_isSchwartz {n : ℕ} (M : ClosedRiemannianManifold n) {k : SmoothKernel M}
    {T : L2Space M →L[ℂ] L2Space M} (hT : IsSchwartzKernelOf M k T) :
    T = kernelOp M k :=
  ContinuousLinearMap.ext fun u => Lp.ext_iff.mpr (Filter.EventuallyEq.trans (hT u) (Filter.EventuallyEq.symm (kernelOp_isSchwartz M k u)))

def ballAvg {n : ℕ} (M : ClosedRiemannianManifold n) (x : M.Carrier) (ε : ℝ) : L2Space M :=
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  let fn : M.Carrier → ℂ := (ball x ε).indicator fun _ => (((M.vol (ball x ε)).toReal)⁻¹ : ℂ)
  have hmem : MemLp fn 2 M.vol :=
    memLp_indicator_const 2 measurableSet_ball _ (Or.inr (measure_ne_top M.vol _))
  hmem.toLp fn

lemma ballAvg_coeFn {n : ℕ} (M : ClosedRiemannianManifold n) (x : M.Carrier) (ε : ℝ) :
    ∀ᵐ p ∂M.vol, (ballAvg M x ε : M.Carrier → ℂ) p =
      (ball x ε).indicator (fun _ => (((M.vol (ball x ε)).toReal)⁻¹ : ℂ)) p := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  exact (memLp_indicator_const 2 measurableSet_ball _ (Or.inr (measure_ne_top M.vol _))).coeFn_toLp

lemma vol_ball_toReal_pos {n : ℕ} (M : ClosedRiemannianManifold n) (x : M.Carrier)
    {ε : ℝ} (hε : 0 < ε) : 0 < (M.vol (ball x ε)).toReal := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  have : M.vol.IsOpenPosMeasure := vol_isOpenPosMeasure M
  exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero M.vol ⟨x, mem_ball_self hε⟩)
    (measure_ne_top M.vol _)

lemma ballAvg_integral_norm {n : ℕ} (M : ClosedRiemannianManifold n) (x : M.Carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ p, ‖(ballAvg M x ε : M.Carrier → ℂ) p‖ ∂M.vol = 1 := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  have hpos := vol_ball_toReal_pos M x hε
  have hae : (fun p => ‖(ballAvg M x ε : M.Carrier → ℂ) p‖) =ᵐ[M.vol]
      (ball x ε).indicator (fun _ => ((M.vol (ball x ε)).toReal)⁻¹) := by
    filter_upwards [ballAvg_coeFn M x ε] with p hp
    rw [hp]
    by_cases h : p ∈ ball x ε
    · simp [h, abs_of_pos hpos]
    · simp [h]
  rw [integral_congr_ae hae, integral_indicator_const _ measurableSet_ball, Measure.real_def,
    smul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]

lemma ballAvg_integral_one {n : ℕ} (M : ClosedRiemannianManifold n) (x : M.Carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ p, (ballAvg M x ε : M.Carrier → ℂ) p ∂M.vol = 1 := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  have hpos := vol_ball_toReal_pos M x hε
  rw [integral_congr_ae (ballAvg_coeFn M x ε), integral_indicator_const _ measurableSet_ball,
    Measure.real_def, Complex.real_smul]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

lemma inner_kernel_eq {n : ℕ} (M : ClosedRiemannianManifold n) {k : SmoothKernel M}
    {T : L2Space M →L[ℂ] L2Space M} (hT : IsSchwartzKernelOf M k T) (φ u : L2Space M) :
    inner ℂ φ (T u) =
      ∫ p, starRingEnd ℂ ((φ : M.Carrier → ℂ) p) *
        (∫ q, k.1 (p, q) * (u : M.Carrier → ℂ) q ∂M.vol) ∂M.vol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hT u] with p hp
  rw [RCLike.inner_apply, hp, mul_comm]

lemma inner_ballAvg_norm_le {n : ℕ} (M : ClosedRiemannianManifold n) {k : SmoothKernel M}
    {T : L2Space M →L[ℂ] L2Space M} (hT : IsSchwartzKernelOf M k T)
    (x y : M.Carrier) {ε : ℝ} (hε : 0 < ε) :
    ‖inner ℂ (ballAvg M x ε) (T (ballAvg M y ε))‖ ≤ supNorm M k := by
  rw [inner_kernel_eq M hT]
  calc ‖∫ p, starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
          (∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol) ∂M.vol‖
      ≤ ∫ p, ‖starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
          (∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol)‖ ∂M.vol :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, ‖(ballAvg M x ε : M.Carrier → ℂ) p‖ * supNorm M k ∂M.vol := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((l2_integrable M (ballAvg M x ε)).norm.mul_const _) (Eventually.of_forall fun p => ?_)
        dsimp only; rw [norm_mul, RingHomIsometric.norm_map]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol‖
            ≤ ∫ q, ‖k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q‖ ∂M.vol :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ q, supNorm M k * ‖(ballAvg M y ε : M.Carrier → ℂ) q‖ ∂M.vol :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                ((l2_integrable M (ballAvg M y ε)).norm.const_mul _)
                (Eventually.of_forall fun q => by
                  dsimp only; rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (p, q)) (norm_nonneg _))
          _ = supNorm M k := by
              rw [integral_const_mul, ballAvg_integral_norm M y hε, mul_one]
    _ = supNorm M k := by
        rw [integral_mul_const, ballAvg_integral_norm M x hε, one_mul]

lemma tendsto_inner_ballAvg {n : ℕ} (M : ClosedRiemannianManifold n) {k : SmoothKernel M}
    {T : L2Space M →L[ℂ] L2Space M} (hT : IsSchwartzKernelOf M k T) (x y : M.Carrier) :
    Tendsto (fun ε : ℝ => inner ℂ (ballAvg M x ε) (T (ballAvg M y ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (k.1 (x, y))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (k.2.continuous.continuousAt (x := (x, y)))
    (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hεδ⟩
  rw [dist_eq_norm, inner_kernel_eq M hT]
  have h1x := ballAvg_integral_one M x hε0
  have h1y := ballAvg_integral_one M y hε0
  have hconjx : ∫ p, starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) ∂M.vol = 1 := by
    have := congrArg (starRingEnd ℂ) h1x
    rwa [← integral_conj, map_one] at this
  have hconst : k.1 (x, y) =
      ∫ p, starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
        (∫ q, k.1 (x, y) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol) ∂M.vol := by
    simp_rw [integral_const_mul, h1y, mul_one, integral_mul_const, hconjx, one_mul]
  have hint1 : Integrable (fun p => starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
      (∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol)) M.vol := by
    refine Integrable.mono' ((l2_integrable M (ballAvg M x ε)).norm.mul_const (supNorm M k))
      ((Lp.aestronglyMeasurable _).star.mul
        (kernelFun_continuous M k (ballAvg M y ε)).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, RingHomIsometric.norm_map]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol‖
        ≤ ∫ q, supNorm M k * ‖(ballAvg M y ε : M.Carrier → ℂ) q‖ ∂M.vol :=
          (norm_integral_le_integral_norm _).trans <|
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((l2_integrable M _).norm.const_mul _) (Eventually.of_forall fun q => by
                dsimp only; rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (norm_le_supNorm M k (p, q)) (norm_nonneg _))
      _ = supNorm M k := by rw [integral_const_mul, ballAvg_integral_norm M y hε0, mul_one]
  have hint2 : Integrable (fun p => starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
      (∫ q, k.1 (x, y) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol)) M.vol :=
    ((RCLike.conjCLE (K := ℂ)).integrable_comp_iff.mpr (l2_integrable M (ballAvg M x ε))).mul_const _
  conv_lhs => arg 1; arg 2; rw [hconst]
  rw [← integral_sub hint1 hint2]
  have hle : ‖∫ p, (starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
        (∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol) -
      starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
        (∫ q, k.1 (x, y) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol)) ∂M.vol‖ ≤ η / 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ p, ‖starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
            (∫ q, k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol) -
          starRingEnd ℂ ((ballAvg M x ε : M.Carrier → ℂ) p) *
            (∫ q, k.1 (x, y) * (ballAvg M y ε : M.Carrier → ℂ) q ∂M.vol)‖ ∂M.vol
        ≤ ∫ p, ‖(ballAvg M x ε : M.Carrier → ℂ) p‖ * (η / 2) ∂M.vol := by
          refine integral_mono_ae (hint1.sub hint2).norm
            ((l2_integrable M (ballAvg M x ε)).norm.mul_const _) ?_
          filter_upwards [ballAvg_coeFn M x ε] with p hp
          rw [← mul_sub, norm_mul, RingHomIsometric.norm_map]
          by_cases hpb : p ∈ ball x ε
          · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← integral_sub (kernel_prod_integrable M k (ballAvg M y ε) p)
              ((l2_integrable M (ballAvg M y ε)).const_mul _)]
            refine (norm_integral_le_integral_norm _).trans ?_
            calc ∫ q, ‖k.1 (p, q) * (ballAvg M y ε : M.Carrier → ℂ) q -
                  k.1 (x, y) * (ballAvg M y ε : M.Carrier → ℂ) q‖ ∂M.vol
                ≤ ∫ q, (η / 2) * ‖(ballAvg M y ε : M.Carrier → ℂ) q‖ ∂M.vol := by
                  refine integral_mono_ae
                    ((kernel_prod_integrable M k _ p).sub ((l2_integrable M _).const_mul _)).norm
                    ((l2_integrable M _).norm.const_mul _) ?_
                  filter_upwards [ballAvg_coeFn M y ε] with q hq
                  rw [← sub_mul, norm_mul]
                  by_cases hqb : q ∈ ball y ε
                  · have hd : dist (p, q) (x, y) < δ :=
                      max_lt ((mem_ball.mp hpb).trans hεδ) ((mem_ball.mp hqb).trans hεδ)
                    have hc := hclose hd
                    rw [dist_eq_norm] at hc
                    exact mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)
                  · simp [hq, hqb]
              _ = η / 2 := by rw [integral_const_mul, ballAvg_integral_norm M y hε0, mul_one]
          · simp [hp, hpb]
      _ = η / 2 := by rw [integral_mul_const, ballAvg_integral_norm M x hε0, one_mul]
  exact lt_of_le_of_lt hle (half_lt_self hη)

lemma schwartzKernel_unique {n : ℕ} (M : ClosedRiemannianManifold n) {k₁ k₂ : SmoothKernel M}
    {T : L2Space M →L[ℂ] L2Space M} (h₁ : IsSchwartzKernelOf M k₁ T)
    (h₂ : IsSchwartzKernelOf M k₂ T) : k₁ = k₂ := by
  refine Subtype.ext (funext fun ⟨x, y⟩ => ?_)
  exact tendsto_nhds_unique (tendsto_inner_ballAvg M h₁ x y) (tendsto_inner_ballAvg M h₂ x y)

/-! ### Section 3: Applying `D` to the first variable and second-order Taylor estimate -/

def sliceFun {n : ℕ} (M : ClosedRiemannianManifold n) (k : SmoothKernel M) (y : M.Carrier) :
    SmoothFun M :=
  ⟨fun x => k.1 (x, y), k.2.comp (contMDiff_id.prodMk contMDiff_const)⟩

lemma iteratedFDeriv_slice_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} {U : Set (E × F)} (hUo : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {z : E} {w : F} (hzw : (z, w) ∈ U) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z' => g (z', w)) z =
      (iteratedFDeriv ℝ m g (z, w)).compContinuousLinearMap
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ E F) := by
  let L : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  let V : Set (E × F) := (fun p => p + ((0 : E), w)) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_id.add continuous_const)
  have hzV : (z, (0 : F)) ∈ V := by simpa [V] using hzw
  have hgV : ContDiffOn ℝ ∞ (fun p : E × F => g (p + (0, w))) V :=
    hg.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hp => hp
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have hzW : z ∈ L ⁻¹' V := by simpa [L] using hzV
  have heq1 : iteratedFDeriv ℝ m (fun z' => g (z', w)) z =
      iteratedFDerivWithin ℝ m ((fun p : E × F => g (p + (0, w))) ∘ L) (L ⁻¹' V) z := by
    rw [iteratedFDerivWithin_of_isOpen m hW hzW]
    congr 1; ext z'; simp [L]
  have hcomp_it := L.iteratedFDerivWithin_comp_right
    hgV hVo.uniqueDiffOn hW.uniqueDiffOn hzV (WithTop.coe_le_coe.mpr le_top : ((m : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hpt : L z = (z, (0 : F)) := rfl
  have hadd : iteratedFDeriv ℝ m (fun p : E × F => g (p + (0, w))) (z, 0) =
      iteratedFDeriv ℝ m g ((z, 0) + (0, w)) :=
    iteratedFDeriv_comp_add_right (f := g) m ((0 : E), w) (z, (0 : F))
  have hpt2 : ((z, (0 : F)) + ((0 : E), w)) = (z, w) := by simp
  rw [heq1, hcomp_it, hpt, iteratedFDerivWithin_of_isOpen m hVo hzV, hadd, hpt2]

lemma contDiffOn_of_contMDiffOn_prod {n : ℕ} {U : Set (Euc n × Euc n)} (hUo : IsOpen U)
    {g : Euc n × Euc n → ℂ}
    (hg : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞ g U) :
    ContDiffOn ℝ ∞ g U := fun zw hzw => by
  have ha := (contMDiffAt_iff.mp (hg.contMDiffAt (hUo.mem_nhds hzw))).2
  have hrself : range (𝓘(ℝ, Euc n) : Euc n → Euc n) = univ := range_id
  rw [ModelWithCorners.range_prod, hrself, univ_prod_univ] at ha
  have ha' : ContDiffAt ℝ ∞ g zw := contDiffWithinAt_univ.mp ha
  exact ha'.contDiffWithinAt

lemma contMDiffAt_of_contDiffAt_prod {n : ℕ} {g : Euc n × Euc n → ℂ} {zw : Euc n × Euc n}
    (hg : ContDiffAt ℝ ∞ g zw) :
    ContMDiffAt (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞ g zw := by
  rw [contMDiffAt_iff]
  refine ⟨hg.continuousAt, ?_⟩
  exact (show ContDiffAt ℝ ∞ g zw from hg).contDiffWithinAt

def applyFirst {n : ℕ} (M : ClosedRiemannianManifold n) (D : SmoothFun M → SmoothFun M)
    (hD : IsLinearDifferentialOperator M D) (k : SmoothKernel M) : SmoothKernel M :=
  ⟨fun q => (D (sliceFun M k q.2)).1 q.1, by
    rcases hD with ⟨_, _, d, hcharts⟩
    intro ⟨x₀, y₀⟩
    obtain ⟨a, ha_smooth, ha_eq⟩ := hcharts x₀
    let e₁ := chartAt (Euc n) x₀
    let e₂ := chartAt (Euc n) y₀
    have hx₀ : x₀ ∈ e₁.source := mem_chart_source (Euc n) x₀
    have hy₀ : y₀ ∈ e₂.source := mem_chart_source (Euc n) y₀
    let O : Set (Euc n × Euc n) := e₁.target ×ˢ e₂.target
    have hOo : IsOpen O := e₁.open_target.prod e₂.open_target
    have hq₀ : (e₁ x₀, e₂ y₀) ∈ O := ⟨e₁.map_source hx₀, e₂.map_source hy₀⟩
    let g : Euc n × Euc n → ℂ := fun zw => k.1 (e₁.symm zw.1, e₂.symm zw.2)
    have hg_mdiff : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞ g O := by
      have hs₁ : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
          (fun zw : Euc n × Euc n => e₁.symm zw.1) O :=
        contMDiffOn_chart_symm.comp contMDiff_fst.contMDiffOn fun _ h => h.1
      have hs₂ : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
          (fun zw : Euc n × Euc n => e₂.symm zw.2) O :=
        contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn fun _ h => h.2
      exact k.2.comp_contMDiffOn (hs₁.prodMk hs₂)
    have hg : ContDiffOn ℝ ∞ g O := contDiffOn_of_contMDiffOn_prod hOo hg_mdiff
    let L : Euc n →L[ℝ] Euc n × Euc n := ContinuousLinearMap.inl ℝ (Euc n) (Euc n)
    have hpull_lin : ∀ m : ℕ, ∃ P : ((Euc n × Euc n) [×m]→L[ℝ] ℂ) →L[ℝ] (Euc n [×m]→L[ℝ] ℂ),
        ∀ T, P T = T.compContinuousLinearMap (fun _ : Fin m => L) := fun m =>
      ⟨LinearMap.mkContinuous
        { toFun := fun T => T.compContinuousLinearMap (fun _ : Fin m => L)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (‖L‖ ^ m)
        (fun T => by change ‖T.compContinuousLinearMap _‖ ≤ _; simpa [Finset.prod_const, Finset.card_fin, mul_comm] using T.norm_compContinuousLinearMap_le (fun _ : Fin m => L)),
        fun _ => rfl⟩
    choose P hP using hpull_lin
    have hbil : ∀ m : ℕ, IsBoundedBilinearMap ℝ
        (fun p : ((Euc n [×m]→L[ℝ] ℂ) →L[ℂ] ℂ) × (Euc n [×m]→L[ℝ] ℂ) => p.1 p.2) := fun m =>
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun f x y => f.map_add x y
        smul_right := fun r f x => f.map_smul_of_tower r x
        bound := ⟨1, zero_lt_one, fun f x => by rw [one_mul]; exact f.le_opNorm x⟩ }
    let F : Euc n × Euc n → ℂ := fun zw =>
      ∑ j : Fin (d + 1),
        (a j zw.1) (P (j : ℕ) (iteratedFDeriv ℝ (j : ℕ) g zw))
    have hF_cd : ContDiffAt ℝ ∞ F (e₁ x₀, e₂ y₀) := by
      refine ContDiffAt.sum fun j _ => ?_
      have ha_at : ContDiffAt ℝ ∞ (fun zw : Euc n × Euc n => a j zw.1) (e₁ x₀, e₂ y₀) :=
        ((ha_smooth j).contDiffAt (e₁.open_target.mem_nhds hq₀.1)).comp
          (e₁ x₀, e₂ y₀) contDiff_fst.contDiffAt
      have hgj : ContDiffAt ℝ ∞ (fun zw => P (j : ℕ) (iteratedFDeriv ℝ (j : ℕ) g zw))
          (e₁ x₀, e₂ y₀) := by
        have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ (j : ℕ) g) (e₁ x₀, e₂ y₀) :=
          contDiffAt_infty.mpr fun l =>
            ((hg.contDiffAt (hOo.mem_nhds hq₀)).iteratedFDeriv_right
              (m := (l : ℕ∞)) (WithTop.coe_le_coe.mpr le_top : (((l : ℕ∞) + (j : ℕ) : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).of_le le_rfl
        exact (P (j : ℕ)).contDiff.contDiffAt.comp (e₁ x₀, e₂ y₀) h1
      exact (hbil (j : ℕ)).contDiff.contDiffAt.comp (e₁ x₀, e₂ y₀) (ha_at.prodMk hgj)
    have hchart : ContMDiffAt (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) ∞
        (fun q : M.Carrier × M.Carrier => (e₁ q.1, e₂ q.2)) (x₀, y₀) :=
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := x₀)).contMDiffAt
        (e₁.open_source.mem_nhds hx₀)).comp (x₀, y₀) contMDiff_fst.contMDiffAt).prodMk
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := y₀)).contMDiffAt
        (e₂.open_source.mem_nhds hy₀)).comp (x₀, y₀) contMDiff_snd.contMDiffAt)
    have hcomp : ContMDiffAt (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞
        (F ∘ fun q : M.Carrier × M.Carrier => (e₁ q.1, e₂ q.2)) (x₀, y₀) :=
      ContMDiffAt.comp (x₀, y₀) (contMDiffAt_of_contDiffAt_prod hF_cd) hchart
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(e₁.open_source.prod e₂.open_source).mem_nhds ⟨hx₀, hy₀⟩]
      with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only [F]
    rw [ha_eq (sliceFun M k y) x hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP]
    have hxyO : (e₁ x, e₂ y) ∈ O := ⟨e₁.map_source hx, e₂.map_source hy⟩
    have hsl := iteratedFDeriv_slice_eq hOo hg hxyO (j : ℕ)
    have hfn : (fun z' => (sliceFun M k y).1 (e₁.symm z')) = (fun z' => g (z', e₂ y)) := by
      ext z'; simp [sliceFun, g, e₂.left_inv hy]
    change a j (e₁ x) (iteratedFDeriv ℝ (j : ℕ) (fun z' => (sliceFun M k y).1 (e₁.symm z'))
      (e₁ x)) = a j (e₁ x) ((iteratedFDeriv ℝ (j : ℕ) g (e₁ x, e₂ y)).compContinuousLinearMap
        (fun _ => L))
    rw [hfn, hsl]⟩

lemma kernelOp_inClosureGraph {n : ℕ} (M : ClosedRiemannianManifold n)
    (D : SmoothFun M → SmoothFun M) (hD : IsLinearDifferentialOperator M D)
    (hSA : IsEssentiallySelfAdjoint M D) (k : SmoothKernel M) (u : L2Space M) :
    InClosureGraph M D (kernelOp M k u) (kernelOp M (applyFirst M D hD k) u) := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  let k₁ := applyFirst M D hD k
  refine hSA.2 _ _ fun f uf vf huf hvf => ?_
  have huf_eq : uf = toL2 M f := represents_unique M huf (toL2_represents M f)
  have hvf_eq : vf = toL2 M (D f) := represents_unique M hvf (toL2_represents M (D f))
  subst huf_eq; subst hvf_eq
  obtain ⟨Cf, hCf⟩ := isCompact_univ.exists_bound_of_continuousOn f.2.continuous.continuousOn
  obtain ⟨CDf, hCDf⟩ := isCompact_univ.exists_bound_of_continuousOn (D f).2.continuous.continuousOn
  have hprod_int : ∀ (g : SmoothFun M) (C : ℝ), (∀ x, ‖g.1 x‖ ≤ C) → ∀ (H : SmoothKernel M),
      Integrable (Function.uncurry fun x y : M.Carrier =>
        starRingEnd ℂ (g.1 x) * (H.1 (x, y) * (u : M.Carrier → ℂ) y)) (M.vol.prod M.vol) := by
    intro g C hC H
    let C' := max C 0
    have hdom : Integrable (Function.uncurry fun (_ : M.Carrier) (y : M.Carrier) =>
        (C' * supNorm M H) * ‖(u : M.Carrier → ℂ) y‖) (M.vol.prod M.vol) :=
      ((integrable_const (C' * supNorm M H)).mul_prod (l2_integrable M u).norm)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x y : M.Carrier =>
        starRingEnd ℂ (g.1 x) * (H.1 (x, y) * (u : M.Carrier → ℂ) y)) (M.vol.prod M.vol) := by
      have h1 : AEStronglyMeasurable (fun q : M.Carrier × M.Carrier =>
          starRingEnd ℂ (g.1 q.1) * H.1 q) (M.vol.prod M.vol) :=
        ((continuous_star.comp (g.2.continuous.comp continuous_fst)).mul
          H.2.continuous).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun q : M.Carrier × M.Carrier =>
          (u : M.Carrier → ℂ) q.2) (M.vol.prod M.vol) :=
        (Lp.aestronglyMeasurable u).comp_snd
      exact (h1.mul h2).congr (Eventually.of_forall fun ⟨x, y⟩ => by dsimp [Function.uncurry]; ring)
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun ⟨x, y⟩ => ?_)
    simp only [Function.uncurry, norm_mul, RingHomIsometric.norm_map]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul ((hC x).trans (le_max_left _ _)) (norm_le_supNorm M H (x, y))
      (norm_nonneg _) (le_max_right _ _)
  have hlhs : inner ℂ (toL2 M (D f)) (kernelOp M k u) =
      ∫ x, ∫ y, starRingEnd ℂ ((D f).1 x) * (k.1 (x, y) * (u : M.Carrier → ℂ) y) ∂M.vol ∂M.vol := by
    rw [inner_kernel_eq M (kernelOp_isSchwartz M k)]
    refine integral_congr_ae ?_
    filter_upwards [toL2_represents M (D f)] with x hx
    rw [hx, ← integral_const_mul]
  have hrhs : inner ℂ (toL2 M f) (kernelOp M k₁ u) =
      ∫ x, ∫ y, starRingEnd ℂ (f.1 x) * (k₁.1 (x, y) * (u : M.Carrier → ℂ) y) ∂M.vol ∂M.vol := by
    rw [inner_kernel_eq M (kernelOp_isSchwartz M k₁)]
    refine integral_congr_ae ?_
    filter_upwards [toL2_represents M f] with x hx
    rw [hx, ← integral_const_mul]
  rw [hlhs, hrhs,
    integral_integral_swap (hprod_int (D f) CDf (fun x => hCDf x (mem_univ x)) k),
    integral_integral_swap (hprod_int f Cf (fun x => hCf x (mem_univ x)) k₁)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hpull1 : (fun x => starRingEnd ℂ ((D f).1 x) * (k.1 (x, y) * (u : M.Carrier → ℂ) y)) =
      fun x => (starRingEnd ℂ ((D f).1 x) * k.1 (x, y)) * (u : M.Carrier → ℂ) y := by
    ext x; ring
  have hpull2 : (fun x => starRingEnd ℂ (f.1 x) * (k₁.1 (x, y) * (u : M.Carrier → ℂ) y)) =
      fun x => (starRingEnd ℂ (f.1 x) * k₁.1 (x, y)) * (u : M.Carrier → ℂ) y := by
    ext x; ring
  dsimp only; rw [hpull1, hpull2, integral_mul_const, integral_mul_const]
  congr 1
  have hsym := hSA.1 f (sliceFun M k y) (toL2 M f) (toL2 M (D f))
    (toL2 M (sliceFun M k y)) (toL2 M (D (sliceFun M k y)))
    (toL2_represents M f) (toL2_represents M (D f))
    (toL2_represents M (sliceFun M k y)) (toL2_represents M (D (sliceFun M k y)))
  have hin : ∀ (a b : SmoothFun M),
      inner ℂ (toL2 M a) (toL2 M b) = ∫ x, starRingEnd ℂ (a.1 x) * b.1 x ∂M.vol := by
    intro a b
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2_represents M a, toL2_represents M b] with x ha hb
    rw [RCLike.inner_apply, ha, hb, mul_comm]
  rw [hin, hin] at hsym
  exact hsym

lemma closureGraph_unique {n : ℕ} (M : ClosedRiemannianManifold n)
    {D : SmoothFun M → SmoothFun M} {U : ℝ → L2Space M →L[ℂ] L2Space M}
    (hU : IsUnitaryWaveGroup M D U) {u v₁ v₂ : L2Space M}
    (h₁ : InClosureGraph M D u v₁) (h₂ : InClosureGraph M D u v₂) : v₁ = v₂ := by
  have heq : Complex.I • v₁ = Complex.I • v₂ :=
    ((hU.2.2.2.2 u v₁).mp h₁).unique ((hU.2.2.2.2 u v₂).mp h₂)
  exact (smul_right_injective (L2Space M) Complex.I_ne_zero) heq

lemma hasDerivAt_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (t : ℝ) (hf : HasDerivAt f v 0) :
    HasDerivAt (fun s : ℝ => f (s - t)) v t := by
  let g : ℝ → ℝ := fun s => s - t
  have h0 : HasDerivAt f v (g t) := by dsimp [g]; rwa [sub_self]
  have hsh : HasDerivAt g 1 t := by simpa [g] using (hasDerivAt_id t).sub_const t
  have hc := h0.scomp t hsh
  rw [one_smul] at hc
  exact hc

lemma hasDerivAt_comp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (t s : ℝ) (hf : HasDerivAt f v (t + s)) :
    HasDerivAt (fun r : ℝ => f (t + r)) v s := by
  have hsh : HasDerivAt (fun r : ℝ => t + r) 1 s := by
    simpa using (hasDerivAt_id s).const_add t
  have hc := hf.scomp s hsh
  rw [one_smul] at hc
  exact hc

lemma hasDerivAt_unitary {n : ℕ} (M : ClosedRiemannianManifold n)
    {D : SmoothFun M → SmoothFun M} {U : ℝ → L2Space M →L[ℂ] L2Space M}
    (hU : IsUnitaryWaveGroup M D U) {u v : L2Space M}
    (huv : InClosureGraph M D u v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U s u) (Complex.I • U t v) t := by
  have h0 : HasDerivAt (fun r : ℝ => U r u) (Complex.I • v) 0 := (hU.2.2.2.2 u v).mp huv
  have hcomp : HasDerivAt (fun r : ℝ => U t (U r u)) (U t (Complex.I • v)) 0 :=
    ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  have htot : HasDerivAt (fun s : ℝ => U t (U (s - t) u)) (U t (Complex.I • v)) t :=
    hasDerivAt_comp_sub_const t hcomp
  have hfn : (fun s : ℝ => U t (U (s - t) u)) = (fun s : ℝ => U s u) := funext fun s =>
    (DFunLike.congr_fun (hU.2.1 t (s - t)) u).symm.trans (by rw [add_sub_cancel])
  rwa [hfn, map_smul] at htot

lemma closureGraph_unitary {n : ℕ} (M : ClosedRiemannianManifold n)
    {D : SmoothFun M → SmoothFun M} {U : ℝ → L2Space M →L[ℂ] L2Space M}
    (hU : IsUnitaryWaveGroup M D U) {u v : L2Space M}
    (huv : InClosureGraph M D u v) (t : ℝ) :
    InClosureGraph M D (U t u) (U t v) := by
  refine (hU.2.2.2.2 (U t u) (U t v)).mpr ?_
  have hd := hasDerivAt_unitary M hU huv t
  have hd' : HasDerivAt (fun s : ℝ => U s u) (Complex.I • U t v) (t + 0) := by rwa [add_zero]
  have hc : HasDerivAt (fun r : ℝ => U (t + r) u) (Complex.I • U t v) 0 :=
    hasDerivAt_comp_const_add t 0 hd'
  have hfn : (fun r : ℝ => U (t + r) u) = (fun r : ℝ => U r (U t u)) := by
    ext r
    rw [add_comm, hU.2.1 r t]; rfl
  rwa [← hfn]

lemma hasDerivAt_inner_unitary {n : ℕ} (M : ClosedRiemannianManifold n)
    {D : SmoothFun M → SmoothFun M} {U : ℝ → L2Space M →L[ℂ] L2Space M}
    (hU : IsUnitaryWaveGroup M D U) (φ : L2Space M) {u v : L2Space M}
    (huv : InClosureGraph M D u v) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => inner ℂ φ (U (t + r) u))
      (Complex.I * inner ℂ φ (U (t + s) v)) s := by
  let clm : L2Space M →L[ℂ] ℂ := innerSL ℂ φ
  have hu : HasDerivAt (fun τ : ℝ => U τ u) (Complex.I • U (t + s) v) (t + s) :=
    hasDerivAt_unitary M hU huv (t + s)
  have hc : HasDerivAt (fun r : ℝ => U (t + r) u) (Complex.I • U (t + s) v) s :=
    hasDerivAt_comp_const_add t s hu
  have hi : HasDerivAt (fun r : ℝ => clm (U (t + r) u)) (clm (Complex.I • U (t + s) v)) s :=
    (clm.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hc
  simpa [clm, inner_smul_right] using hi

lemma second_order_taylor_unitary {n : ℕ} (M : ClosedRiemannianManifold n)
    {D : SmoothFun M → SmoothFun M} {U : ℝ → L2Space M →L[ℂ] L2Space M}
    (hU : IsUnitaryWaveGroup M D U) (φ u₀ u₁ u₂ : L2Space M)
    (h01 : InClosureGraph M D u₀ u₁) (h12 : InClosureGraph M D u₁ u₂)
    (t h A : ℝ) (hA : 0 ≤ A)
    (hbd : ∀ r ∈ Set.uIcc (0 : ℝ) h, ‖inner ℂ φ (U (t + r) u₂)‖ ≤ A) :
    ‖inner ℂ φ (U (t + h) u₀) - inner ℂ φ (U t u₀) -
      (h : ℂ) * (Complex.I * inner ℂ φ (U t u₁))‖ ≤ A * |h| ^ 2 := by
  let g : ℝ → ℂ := fun r => inner ℂ φ (U (t + r) u₀)
  let g1 : ℝ → ℂ := fun r => Complex.I * inner ℂ φ (U (t + r) u₁)
  let g2 : ℝ → ℂ := fun r => -inner ℂ φ (U (t + r) u₂)
  have hg1_cont : Continuous g1 :=
    continuous_const.mul (continuous_const.inner ((hU.2.2.2.1 u₁).comp
      (continuous_const.add continuous_id)))
  have hg2_cont : Continuous g2 :=
    (continuous_const.inner ((hU.2.2.2.1 u₂).comp (continuous_const.add continuous_id))).neg
  have hdg : ∀ r, HasDerivAt g (g1 r) r := fun r => hasDerivAt_inner_unitary M hU φ h01 t r
  have hdg1 : ∀ r, HasDerivAt g1 (g2 r) r := fun r => by
    have hd := (hasDerivAt_inner_unitary M hU φ h12 t r).const_mul Complex.I
    have heq : Complex.I * (Complex.I * inner ℂ φ (U (t + r) u₂)) = g2 r := by
      dsimp [g2]; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rwa [heq] at hd
  have hg1_diff : ∀ s ∈ Set.uIcc (0 : ℝ) h, ‖g1 s - g1 0‖ ≤ A * |h| := by
    intro s hs
    have hftc : ∫ r in (0 : ℝ)..s, g2 r = g1 s - g1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdg1 r)
        (hg2_cont.intervalIntegrable 0 s)
    rw [← hftc]
    have hsub : Set.uIoc (0 : ℝ) s ⊆ Set.uIcc (0 : ℝ) h :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_uIcc_left hs)
    have hsle : |s - 0| ≤ |h| := by
      rw [sub_zero]
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    calc ‖∫ r in (0 : ℝ)..s, g2 r‖
        ≤ A * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
            simpa [g2] using hbd r (hsub hr)
      _ ≤ A * |h| := mul_le_mul_of_nonneg_left hsle hA
  have hftc0 : ∫ s in (0 : ℝ)..h, (g1 s - g1 0) = g h - g 0 - (h : ℂ) * g1 0 := by
    have hd0 : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => g τ - (τ : ℂ) * g1 0) (g1 s - g1 0) s := by
      intro s
      have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) * g1 0) (g1 0) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (g1 0)
      exact (hdg s).sub hlin
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd0 s)
      ((hg1_cont.sub continuous_const).intervalIntegrable 0 h)
    rw [h]; push_cast; ring
  have hgoal : g h - g 0 - (h : ℂ) * g1 0 =
      inner ℂ φ (U (t + h) u₀) - inner ℂ φ (U t u₀) -
        (h : ℂ) * (Complex.I * inner ℂ φ (U t u₁)) := by
    simp [g, g1]
  rw [← hgoal, ← hftc0]
  calc ‖∫ s in (0 : ℝ)..h, (g1 s - g1 0)‖
      ≤ (A * |h|) * |h - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          hg1_diff s (Set.uIoc_subset_uIcc hs)
    _ = A * |h| ^ 2 := by rw [sub_zero]; ring

/-! ### Section 4: Fréchet closed graph theorem for metrizable complete vector spaces -/

lemma frechet_closed_graph {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [CompleteSpace E]
    [(uniformity E).IsCountablyGenerated] [BaireSpace E]
    (T : E →ₗ[ℝ] E) (hgraph : IsClosed {p : E × E | p.2 = T p.1}) :
    Continuous T := by
  obtain ⟨u0, hu0_basis, hu0_anti⟩ := (𝓝 (0 : E)).exists_antitone_basis
  have hstep : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), IsOpen V ∧ (0 : E) ∈ V ∧
      (∀ x ∈ V, -x ∈ V) ∧ ∀ x ∈ V, ∀ y ∈ V, x + y ∈ U := by
    intro U hU
    obtain ⟨W, hW, hWo, h0W, hadd⟩ : ∃ W ∈ 𝓝 (0 : E), IsOpen W ∧ (0 : E) ∈ W ∧
        ∀ x ∈ W, ∀ y ∈ W, x + y ∈ U := by
      have hc : (fun p : E × E => p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : E), (0 : E)) :=
        continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU)
      rcases mem_nhds_prod_iff.mp hc with ⟨W₁, hW₁, W₂, hW₂, hsub⟩
      rcases mem_nhds_iff.mp (inter_mem hW₁ hW₂) with ⟨W, hWsub, hWo, h0W⟩
      refine ⟨W, hWo.mem_nhds h0W, hWo, h0W, fun x hx y hy =>
        by exact hsub (mk_mem_prod (hWsub hx).1 (hWsub hy).2)⟩
    let V : Set E := W ∩ (Neg.neg ⁻¹' W)
    have hVo : IsOpen V := hWo.inter (hWo.preimage continuous_neg)
    have h0V : (0 : E) ∈ V := ⟨h0W, by simpa using h0W⟩
    exact ⟨V, hVo.mem_nhds h0V, hVo, h0V,
      fun x hx => ⟨hx.2, by simpa using hx.1⟩,
      fun x hx y hy => hadd x hx.1 y hy.1⟩
  have hu_seq : ∃ u : ℕ → Set E,
      (∀ k, IsOpen (u k) ∧ (0 : E) ∈ u k ∧ (∀ x ∈ u k, -x ∈ u k) ∧ u k ⊆ u0 k) ∧
      ∀ k, ∀ x ∈ u (k + 1), ∀ y ∈ u (k + 1), x + y ∈ u k := by
    have h0 := hstep (u0 0) (hu0_basis.mem_of_mem trivial)
    choose V0 hV0_mem hV0o h0V0 hV0s hV0add using h0
    let stepFn : ∀ (k : ℕ) (S : {W : Set E // W ∈ 𝓝 (0 : E)}),
        {W : Set E // W ∈ 𝓝 (0 : E) ∧ IsOpen W ∧ (0 : E) ∈ W ∧
          (∀ x ∈ W, -x ∈ W) ∧ W ⊆ u0 (k + 1) ∧ ∀ x ∈ W, ∀ y ∈ W, x + y ∈ S.1} := fun k S => by
      have h := Classical.indefiniteDescription _
        (hstep (S.1 ∩ u0 (k + 1)) (inter_mem S.2 (hu0_basis.mem_of_mem trivial)))
      rcases h with ⟨W, hWm, hWo, h0W, hWs, hWadd⟩
      exact ⟨W, hWm, hWo, h0W, hWs,
        fun x hx => by simpa using (hWadd x hx 0 h0W).2,
        fun x hx y hy => (hWadd x hx y hy).1⟩
    let recSeq : ℕ → {W : Set E // W ∈ 𝓝 (0 : E)} :=
      Nat.rec ⟨V0, hV0_mem⟩ fun k S => ⟨(stepFn k S).1, (stepFn k S).2.1⟩
    refine ⟨fun k => (recSeq k).1, fun k => ?_, fun k => (stepFn k (recSeq k)).2.2.2.2.2.2⟩
    cases k with
    | zero => exact ⟨hV0o, h0V0, hV0s, fun x hx => by simpa using hV0add x hx 0 h0V0⟩
    | succ k =>
      rcases (stepFn k (recSeq k)).2 with ⟨_, hWo, h0W, hWs, hWsub, _⟩
      exact ⟨hWo, h0W, hWs, hWsub⟩
  rcases hu_seq with ⟨u, hu_prop, hu_add⟩
  have hu_mem : ∀ k, u k ∈ 𝓝 (0 : E) := fun k => (hu_prop k).1.mem_nhds (hu_prop k).2.1
  have hu_sub : ∀ k, u (k + 1) ⊆ u k := fun k x hx =>
    by simpa using hu_add k x hx 0 (hu_prop (k + 1)).2.1
  have hu_closure : ∀ k, closure (u (k + 1)) ⊆ u k := by
    intro k x hx
    have hnhd : (fun w : E => w - x) ⁻¹' u (k + 1) ∈ 𝓝 x :=
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds
        (by simpa using hu_mem (k + 1))
    rcases mem_closure_iff_nhds.mp hx _ hnhd with ⟨y, hy1, hy2⟩
    have hny : x - y ∈ u (k + 1) := by
      simpa using (hu_prop (k + 1)).2.2.1 (y - x) hy1
    simpa using hu_add k (x - y) hny y hy2
  have hu_finite_sum : ∀ (a : ℕ) (z : ℕ → E) (r : ℕ),
      (∀ j, z j ∈ u (a + j + 1)) → ∑ j ∈ Finset.range r, z j ∈ u a := by
    intro a z r
    induction r generalizing a z with
    | zero => intro _; simpa using (hu_prop a).2.1
    | succ r ih =>
      intro hz
      rw [Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range r, z (j + 1) ∈ u (a + 1) :=
        ih (a + 1) (fun j => z (j + 1)) (fun j => by
          have heq : a + 1 + j + 1 = a + (j + 1) + 1 := by omega
          simpa [heq] using hz (j + 1))
      have hhead : z 0 ∈ u (a + 1) := by simpa using hz 0
      exact hu_add a _ htail _ hhead
  have hpre_dense : ∀ k, closure (T ⁻¹' u k) ∈ 𝓝 (0 : E) := by
    intro k
    let F : ℕ → Set E := fun m => closure (((m + 1 : ℝ)) • (T ⁻¹' u (k + 1)))
    have hcov : ⋃ m : ℕ, F m = univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      have hsm : (fun c : ℝ => c • T x) ⁻¹' u (k + 1) ∈ 𝓝 (0 : ℝ) :=
        (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
          (by simpa using hu_mem (k + 1))
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hsm
      obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
      have hinv : ‖((m : ℝ) + 1)⁻¹‖ < δ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmpos)]
        rw [inv_lt_comm₀ hmpos hδ]
        exact hm.trans (lt_add_one _)
      have hmem : ((m : ℝ) + 1)⁻¹ • x ∈ T ⁻¹' u (k + 1) := by
        change T (((m : ℝ) + 1)⁻¹ • x) ∈ u (k + 1)
        rw [T.map_smul]
        exact hδsub (by simpa [dist_zero_right] using hinv)
      refine ⟨m, subset_closure ⟨((m : ℝ) + 1)⁻¹ • x, hmem, ?_⟩⟩
      dsimp only; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hmpos), one_smul]
    obtain ⟨m, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hcov
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
    have hmne : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hmpos
    let y₀ : E := ((m : ℝ) + 1)⁻¹ • x₀
    have hy₀ : closure (T ⁻¹' u (k + 1)) ∈ 𝓝 y₀ := by
      have hf : ContinuousAt (fun y : E => ((m : ℝ) + 1) • y) y₀ :=
        continuousAt_const.smul continuousAt_id
      have hfy : ((m : ℝ) + 1) • y₀ = x₀ := by
        simp [y₀, smul_smul, mul_inv_cancel₀ hmne]
      have hpre : (fun y : E => ((m : ℝ) + 1) • y) ⁻¹' F m ∈ 𝓝 y₀ :=
        hf.preimage_mem_nhds (by rw [hfy]; exact mem_interior_iff_mem_nhds.mp hx₀)
      refine mem_of_superset hpre fun y hy => ?_
      have hhomeo : Continuous (fun z : E => ((m : ℝ) + 1)⁻¹ • z) :=
        continuous_const.smul continuous_id
      have himg := mem_closure_image hhomeo.continuousAt hy
      have hset : (fun z : E => ((m : ℝ) + 1)⁻¹ • z) '' (((m : ℝ) + 1) • (T ⁻¹' u (k + 1))) =
          T ⁻¹' u (k + 1) := by
        ext z; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa [smul_smul, inv_mul_cancel₀ hmne] using hw
        · intro hz
          exact ⟨((m : ℝ) + 1) • z, ⟨z, hz, rfl⟩, by
            dsimp only; rw [smul_smul, inv_mul_cancel₀ hmne, one_smul]⟩
      rw [hset] at himg
      simpa [smul_smul, inv_mul_cancel₀ hmne] using himg
    obtain ⟨W, hW_mem, hWo, h0W, hWs, hWsub⟩ :
        ∃ W ∈ 𝓝 (0 : E), IsOpen W ∧ (0 : E) ∈ W ∧ (∀ z ∈ W, -z ∈ W) ∧
          (fun z => y₀ + z) '' W ⊆ closure (T ⁻¹' u (k + 1)) := by
      have hsh : (fun z : E => y₀ + z) ⁻¹' closure (T ⁻¹' u (k + 1)) ∈ 𝓝 (0 : E) :=
        (continuousAt_const.add continuousAt_id).preimage_mem_nhds (by simpa using hy₀)
      rcases hstep _ hsh with ⟨W, hWm, hWo, h0W, hWs, hWa⟩
      refine ⟨W, hWm, hWo, h0W, hWs, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact by simpa using hWa z hz 0 h0W
    have hy₀_cl : y₀ ∈ closure (T ⁻¹' u (k + 1)) := by
      simpa using hWsub ⟨0, h0W, rfl⟩
    refine mem_of_superset hW_mem fun z hz => ?_
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨A, hA_mem, _, _, hAs, hAadd⟩ :=
      hstep ((fun w : E => z + w) ⁻¹' N)
        ((continuousAt_const.add continuousAt_id).preimage_mem_nhds (by simpa using hN))
    have hyz_cl : y₀ + z ∈ closure (T ⁻¹' u (k + 1)) := hWsub ⟨z, hz, rfl⟩
    have hnhd1 : (fun w => y₀ + z + w) '' A ∈ 𝓝 (y₀ + z) :=
      mem_of_superset ((continuousAt_id.sub continuousAt_const).preimage_mem_nhds
        (show A ∈ 𝓝 ((y₀ + z) - (y₀ + z)) by rwa [sub_self]))
        fun q hq => ⟨q - (y₀ + z), hq, by dsimp only; abel⟩
    have hnhd2 : (fun w => y₀ + w) '' A ∈ 𝓝 y₀ :=
      mem_of_superset ((continuousAt_id.sub continuousAt_const).preimage_mem_nhds
        (show A ∈ 𝓝 (y₀ - y₀) by rwa [sub_self]))
        fun q hq => ⟨q - y₀, hq, by dsimp only; abel⟩
    rcases mem_closure_iff_nhds.mp hyz_cl _ hnhd1 with ⟨p₁, ⟨a₁, ha₁, rfl⟩, hp₁⟩
    rcases mem_closure_iff_nhds.mp hy₀_cl _ hnhd2 with ⟨p₂, ⟨a₂, ha₂, rfl⟩, hp₂⟩
    refine ⟨(y₀ + z + a₁) - (y₀ + a₂), ?_, ?_⟩
    · have heq : (y₀ + z + a₁) - (y₀ + a₂) = z + (a₁ + -a₂) := by abel
      rw [heq]
      exact hAadd a₁ ha₁ (-a₂) (hAs a₂ ha₂)
    · change T ((y₀ + z + a₁) - (y₀ + a₂)) ∈ u k
      rw [T.map_sub, sub_eq_add_neg]
      exact hu_add k _ hp₁ _ ((hu_prop (k + 1)).2.2.1 _ hp₂)
  have hv_seq : ∃ v : ℕ → Set E,
      (∀ k, v k ∈ 𝓝 (0 : E) ∧ (∀ x ∈ v k, -x ∈ v k) ∧
        v k ⊆ closure (T ⁻¹' u (k + 2)) ∧ v k ⊆ u k) ∧
      ∀ k, v (k + 1) ⊆ v k := by
    let mkV : ∀ k, {W : Set E // W ∈ 𝓝 (0 : E) ∧ (∀ x ∈ W, -x ∈ W) ∧
        W ⊆ closure (T ⁻¹' u (k + 2)) ∧ W ⊆ u k} := fun k => by
      have h := Classical.indefiniteDescription _
        (hstep (closure (T ⁻¹' u (k + 2)) ∩ u k) (inter_mem (hpre_dense (k + 2)) (hu_mem k)))
      rcases h with ⟨W, hWm, _, h0W, hWs, hWa⟩
      exact ⟨W, hWm, hWs, fun x hx => by simpa using (hWa x hx 0 h0W).1,
        fun x hx => by simpa using (hWa x hx 0 h0W).2⟩
    let v : ℕ → Set E := fun k => ⋂ j ≤ k, (mkV j).1
    refine ⟨v, fun k => ?_, fun k x hx => mem_iInter₂.mpr fun j hj =>
      mem_iInter₂.mp hx j (Nat.le_succ_of_le hj)⟩
    refine ⟨(biInter_mem (Set.finite_le_nat k)).mpr fun j _ => (mkV j).2.1,
      fun x hx => mem_iInter₂.mpr fun j hj => (mkV j).2.2.1 x (mem_iInter₂.mp hx j hj),
      fun x hx => (mkV k).2.2.2.1 (mem_iInter₂.mp hx k le_rfl),
      fun x hx => (mkV k).2.2.2.2 (mem_iInter₂.mp hx k le_rfl)⟩
  rcases hv_seq with ⟨v, hv_prop, _⟩
  have hcont0 : ContinuousAt T 0 := by
    change Tendsto T (𝓝 0) (𝓝 (T 0))
    rw [T.map_zero]
    refine hu0_basis.tendsto_right_iff.mpr fun k₀ _ => ?_
    filter_upwards [(hv_prop k₀).1] with x hx
    have hstep_z : ∀ (r : ℕ) (w : {q : E // q ∈ v (k₀ + r)}),
        {z : E // z ∈ T ⁻¹' u (k₀ + r + 2) ∧ w.1 - z ∈ v (k₀ + (r + 1))} := fun r w => by
      have hwcl : w.1 ∈ closure (T ⁻¹' u (k₀ + r + 2)) := (hv_prop (k₀ + r)).2.2.1 w.2
      have hnhd : (fun q => w.1 - q) ⁻¹' v (k₀ + (r + 1)) ∈ 𝓝 w.1 :=
        (continuousAt_const.sub continuousAt_id).preimage_mem_nhds
          (by simpa using (hv_prop (k₀ + (r + 1))).1)
      have hex : ∃ z, z ∈ T ⁻¹' u (k₀ + r + 2) ∧ w.1 - z ∈ v (k₀ + (r + 1)) := by
        rcases mem_closure_iff_nhds.mp hwcl _ hnhd with ⟨z, hz1, hz2⟩
        exact ⟨z, hz2, hz1⟩
      exact Classical.indefiniteDescription _ hex
    let rem : ∀ r : ℕ, {q : E // q ∈ v (k₀ + r)} :=
      Nat.rec ⟨x, by simpa using hx⟩ fun r w => ⟨w.1 - (hstep_z r w).1, (hstep_z r w).2.2⟩
    let z : ℕ → E := fun r => (hstep_z r (rem r)).1
    have hz_mem : ∀ r, T (z r) ∈ u (k₀ + r + 2) := fun r => (hstep_z r (rem r)).2.1
    have hrem_eq : ∀ r, (rem r).1 = x - ∑ j ∈ Finset.range r, z j := by
      intro r; induction r with
      | zero => simp [rem]
      | succ r ih =>
        change (rem r).1 - z r = x - ∑ j ∈ Finset.range (r + 1), z j
        rw [ih, Finset.sum_range_succ]; abel
    let S : ℕ → E := fun r => ∑ j ∈ Finset.range r, z j
    have hS_lim : Tendsto S atTop (𝓝 x) := by
      have hsub0 : Tendsto (fun r => x - S r) atTop (𝓝 0) :=
        hu0_basis.tendsto_right_iff.mpr fun K _ => by
          refine eventually_atTop.mpr ⟨K, fun r hr => ?_⟩
          have hm : x - S r ∈ u (k₀ + r) := by
            rw [← hrem_eq r]; exact (hv_prop (k₀ + r)).2.2.2 (rem r).2
          exact hu0_anti (by omega : K ≤ k₀ + r) ((hu_prop (k₀ + r)).2.2.2 hm)
      have hts : Tendsto (fun r => x - (x - S r)) atTop (𝓝 (x - 0)) := tendsto_const_nhds.sub hsub0
      rw [sub_zero] at hts
      exact hts.congr fun r => sub_sub_cancel x (S r)
    have hTS_cauchy : CauchySeq (fun r => T (S r)) := by
      rw [CauchySeq, cauchy_map_iff, and_iff_right atTop_neBot, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
      have hdiff : ∀ p q : ℕ, p ≤ q → T (S q) - T (S p) ∈ u (k₀ + p + 1) := by
        intro p q hpq
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
        have hsum : T (S (p + d)) - T (S p) = ∑ j ∈ Finset.range d, T (z (p + j)) := by
          dsimp [S]
          rw [Finset.sum_range_add, map_add, add_sub_cancel_left, map_sum]
        rw [hsum]
        exact hu_finite_sum (k₀ + p + 1) (fun j => T (z (p + j))) d fun j => by
          have : k₀ + p + 1 + j + 1 = k₀ + (p + j) + 2 := by omega
          rw [this]; exact hz_mem (p + j)
      refine hu0_basis.tendsto_right_iff.mpr fun K _ => ?_
      have hprod : {pq : ℕ × ℕ | K ≤ pq.1 ∧ K ≤ pq.2} ∈ atTop ×ˢ (atTop : Filter ℕ) :=
        prod_mem_prod (Filter.mem_atTop K) (Filter.mem_atTop K)
      refine mem_of_superset hprod ?_
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      by_cases hpq : p ≤ q
      · have h1 : T (S q) - T (S p) ∈ u (k₀ + p + 1) := hdiff p q hpq
        exact hu0_anti (by omega : K ≤ k₀ + p + 1) ((hu_prop (k₀ + p + 1)).2.2.2 h1)
      · have hqp : q ≤ p := le_of_not_ge hpq
        have h1 : T (S p) - T (S q) ∈ u (k₀ + q + 1) := hdiff q p hqp
        have h2 : T (S q) - T (S p) ∈ u (k₀ + q + 1) := by
          simpa using (hu_prop (k₀ + q + 1)).2.2.1 _ h1
        exact hu0_anti (by omega : K ≤ k₀ + q + 1) ((hu_prop (k₀ + q + 1)).2.2.2 h2)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hTS_cauchy
    have hyx : y = T x :=
      hgraph.mem_of_tendsto (hS_lim.prodMk_nhds hy) (Eventually.of_forall fun _ => rfl)
    have hTS_in : ∀ r, T (S r) ∈ u (k₀ + 1) := fun r => by
      dsimp [S]; rw [map_sum]
      exact hu_finite_sum (k₀ + 1) (fun j => T (z j)) r fun j => by
        have : k₀ + 1 + j + 1 = k₀ + j + 2 := by omega
        rw [this]; exact hz_mem j
    have hy_cl : y ∈ closure (u (k₀ + 1)) :=
      isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun r => subset_closure (hTS_in r))
    rw [hyx] at hy_cl
    exact (hu_prop k₀).2.2.2 (hu_closure k₀ hy_cl)
  exact continuous_of_continuousAt_zero T.toAddMonoidHom hcont0

/-! ### Section 5: Fréchet jet space of smooth Schwartz kernels -/

lemma contDiffOn_of_iteratedFDeriv_tendsto {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set E} (hBo : IsOpen B) (f : ℕ → E → F) (g₀ : E → F)
    (gm : ∀ m : ℕ, E → (E [×m]→L[ℝ] F))
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) B)
    (hlim0 : ∀ x ∈ B, Tendsto (fun ν => f ν x) atTop (𝓝 (g₀ x)))
    (hunif : ∀ m : ℕ, TendstoUniformlyOn (fun ν x => iteratedFDeriv ℝ m (f ν) x) (gm m) atTop B) :
    ContDiffOn ℝ ∞ g₀ B ∧ ∀ m : ℕ, ∀ x ∈ B, iteratedFDeriv ℝ m g₀ x = gm m x := by
  have heq0 : ∀ x ∈ B, iteratedFDeriv ℝ 0 g₀ x = gm 0 x := by
    intro x hx
    ext v
    have h1 : Tendsto (fun ν => iteratedFDeriv ℝ 0 (f ν) x v) atTop (𝓝 (gm 0 x v)) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F v).continuous.tendsto _).comp
        ((hunif 0).tendsto_at hx)
    have h2 : Tendsto (fun ν => iteratedFDeriv ℝ 0 (f ν) x v) atTop (𝓝 (g₀ x)) := by
      simpa [iteratedFDeriv_zero_apply] using hlim0 x hx
    rw [iteratedFDeriv_zero_apply]
    exact tendsto_nhds_unique h2 h1
  let curryL : ∀ m : ℕ, (E [×(m + 1)]→L[ℝ] F) ≃ₗᵢ[ℝ] (E →L[ℝ] (E [×m]→L[ℝ] F)) :=
    fun m => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  have hhas : ∀ m : ℕ, ∀ x ∈ B, HasFDerivAt (gm m) (curryL m (gm (m + 1) x)) x := by
    intro m x hx
    have hf' : TendstoUniformlyOn (fun ν y => curryL m (iteratedFDeriv ℝ (m + 1) (f ν) y))
        (fun y => curryL m (gm (m + 1) y)) atTop B :=
      (curryL m).isometry.uniformContinuous.comp_tendstoUniformlyOn (hunif (m + 1))
    have hfd : ∀ ν, ∀ y ∈ B,
        HasFDerivAt (iteratedFDeriv ℝ m (f ν))
          (curryL m (iteratedFDeriv ℝ (m + 1) (f ν) y)) y := by
      intro ν y hy
      have hcd : ContDiffAt ℝ ∞ (f ν) y := (hf ν).contDiffAt (hBo.mem_nhds hy)
      have hcd1 : ContDiffAt ℝ ((1 : ℕ∞) : ℕ∞ω) (iteratedFDeriv ℝ m (f ν)) y :=
        hcd.iteratedFDeriv_right (m := (1 : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top : (((1 : ℕ∞) + m : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m (f ν)) y :=
        hcd1.differentiableAt one_ne_zero
      refine hdiff.hasFDerivAt.congr_fderiv ?_
      ext u v
      change fderiv ℝ (iteratedFDeriv ℝ m (f ν)) y u v =
        iteratedFDeriv ℝ (m + 1) (f ν) y (Fin.cons u v)
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    exact hasFDerivAt_of_tendstoUniformlyOn hBo hf' hfd
      (fun y hy => (hunif m).tendsto_at hy) hx
  have hgm_cd : ∀ k m : ℕ, ContDiffOn ℝ k (gm m) B := by
    intro k
    induction k with
    | zero =>
      intro m
      refine contDiffOn_zero.mpr ?_
      exact fun x hx => (hhas m x hx).continuousAt.continuousWithinAt
    | succ k ih =>
      intro m
      let _ : NormedAddCommGroup (E →L[ℝ] E [×m]→L[ℝ] F) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℝ (E →L[ℝ] E [×m]→L[ℝ] F) :=
        ContinuousLinearMap.toNormedSpace
      exact contDiffOn_succ_of_fderivWithin (n := (k : ℕ∞))
        (fun x hx => (hhas m x hx).differentiableAt.differentiableWithinAt) (by simp) (by
          have hfn : EqOn (fderivWithin ℝ (gm m) B) (fun x => curryL m (gm (m + 1) x)) B := by
            intro x hx
            rw [fderivWithin_of_isOpen hBo hx, (hhas m x hx).fderiv]
          exact ((curryL m).toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
            (ih (m + 1))).congr hfn)
  have hg₀_eq : EqOn g₀ (fun x => gm 0 x 0) B := by
    intro x hx
    have := DFunLike.congr_fun (heq0 x hx) 0
    simpa [iteratedFDeriv_zero_apply] using this
  have hg₀_smooth : ContDiffOn ℝ ∞ g₀ B := by
    refine contDiffOn_infty.mpr fun k => ContDiffOn.congr ?_ hg₀_eq
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F 0).contDiff.comp_contDiffOn
      (hgm_cd k 0))
  have hiter : ∀ m : ℕ, ∀ x ∈ B, iteratedFDeriv ℝ m g₀ x = gm m x := by
    intro m
    induction m with
    | zero => exact heq0
    | succ m ih =>
      intro x hx
      have hev : iteratedFDeriv ℝ m g₀ =ᶠ[𝓝 x] gm m :=
        eventually_of_mem (hBo.mem_nhds hx) fun y hy => ih y hy
      have hfd : fderiv ℝ (iteratedFDeriv ℝ m g₀) x = curryL m (gm (m + 1) x) := by
        rw [Filter.EventuallyEq.fderiv_eq hev, (hhas m x hx).fderiv]
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfd]
      change gm (m + 1) x (Fin.cons (v 0) (Fin.tail v)) = gm (m + 1) x v
      rw [Fin.cons_self_tail]
  exact ⟨hg₀_smooth, hiter⟩

def chartPair {n : ℕ} {M : ClosedRiemannianManifold n} (q : M.Carrier × M.Carrier) :
    OpenPartialHomeomorph (M.Carrier × M.Carrier) (Euc n × Euc n) :=
  (chartAt (Euc n) q.1).prod (chartAt (Euc n) q.2)

structure ChartAtlas {n : ℕ} (M : ClosedRiemannianManifold n) where
  N : ℕ
  center : Fin N → M.Carrier × M.Carrier
  rad : Fin N → ℝ
  rad_pos : ∀ i, 0 < rad i
  closedBall_sub : ∀ i,
    closedBall (chartPair (center i) (center i)) (2 * rad i) ⊆
      (chartPair (center i)).target
  cover : ∀ q : M.Carrier × M.Carrier, ∃ i : Fin N,
    q ∈ (chartPair (center i)).source ∧
      chartPair (center i) q ∈
        ball (chartPair (center i) (center i)) (rad i)

lemma exists_chartAtlas {n : ℕ} (M : ClosedRiemannianManifold n) :
    Nonempty (ChartAtlas M) := by
  have hloc : ∀ q : M.Carrier × M.Carrier, ∃ r : ℝ, 0 < r ∧
      closedBall (chartPair q q) (2 * r) ⊆ (chartPair q).target := by
    intro q
    let e := chartPair q
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp e.open_target (e q)
      (e.map_source ⟨mem_chart_source (Euc n) q.1, mem_chart_source (Euc n) q.2⟩)
    refine ⟨R / 4, by linarith, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr hcb using hloc
  let U : M.Carrier × M.Carrier → Set (M.Carrier × M.Carrier) := fun q =>
    (chartPair q).source ∩
      (chartPair q) ⁻¹' ball (chartPair q q) (r q)
  have hUo : ∀ q, IsOpen (U q) := fun q =>
    (chartPair q).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun q _ =>
    mem_iUnion.mpr ⟨q, ⟨mem_chart_source (Euc n) q.1, mem_chart_source (Euc n) q.2⟩, mem_ball_self (hr q)⟩
  let eqv := s.equivFin
  refine ⟨{
    N := s.card
    center := fun i => (eqv.symm i).1
    rad := fun i => r (eqv.symm i).1
    rad_pos := fun i => hr (eqv.symm i).1
    closedBall_sub := fun i => hcb (eqv.symm i).1
    cover := fun q => by
      have hq := hs (mem_univ q)
      simp only [mem_iUnion] at hq
      rcases hq with ⟨c, hcs, hqU⟩
      refine ⟨eqv ⟨c, hcs⟩, ?_⟩
      simpa [U] using hqU }⟩

abbrev JetBall {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) (i : Fin A.N) :
    Set (Euc n × Euc n) :=
  closedBall (chartPair (A.center i) (A.center i)) (2 * A.rad i)

abbrev JetFiber (n m : ℕ) := (Euc n × Euc n) [×m]→L[ℝ] ℂ

def JetCoord {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) (im : Fin A.N × ℕ) :
    Type :=
  C(JetBall A im.1, JetFiber n im.2)

instance instJetCoordNormedGroup {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : NormedAddCommGroup (JetCoord A im) :=
  (inferInstance : NormedAddCommGroup C(JetBall A im.1, JetFiber n im.2))

instance instJetCoordNormedSpace {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : NormedSpace ℝ (JetCoord A im) :=
  (inferInstance : NormedSpace ℝ C(JetBall A im.1, JetFiber n im.2))

instance instJetCoordComplete {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : CompleteSpace (JetCoord A im) :=
  (inferInstance : CompleteSpace C(JetBall A im.1, JetFiber n im.2))

lemma finiteDimensional_jetFiber (n : ℕ) : ∀ m : ℕ, FiniteDimensional ℝ (JetFiber n m)
  | 0 =>
    (continuousMultilinearCurryFin0 ℝ (Euc n × Euc n) ℂ).toLinearEquiv.symm.finiteDimensional
  | m + 1 => by
    have : FiniteDimensional ℝ (JetFiber n m) := finiteDimensional_jetFiber n m
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => Euc n × Euc n) ℂ).toLinearEquiv.symm.finiteDimensional

instance instJetCoordSecondCountable {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : SecondCountableTopology (JetCoord A im) := by
  have : FiniteDimensional ℝ (JetFiber n im.2) := finiteDimensional_jetFiber n im.2
  have : ProperSpace (JetFiber n im.2) := FiniteDimensional.proper ℝ (JetFiber n im.2)
  exact (inferInstance : SecondCountableTopology C(JetBall A im.1, JetFiber n im.2))

instance instJetCoordFunLike {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : FunLike (JetCoord A im) (JetBall A im.1) (JetFiber n im.2) :=
  (inferInstance : FunLike C(JetBall A im.1, JetFiber n im.2) (JetBall A im.1) (JetFiber n im.2))

instance instJetCoordContMapClass {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (im : Fin A.N × ℕ) : ContinuousMapClass (JetCoord A im) (JetBall A im.1) (JetFiber n im.2) :=
  (inferInstance :
    ContinuousMapClass C(JetBall A im.1, JetFiber n im.2) (JetBall A im.1) (JetFiber n im.2))

lemma jetCoord_norm_coe_le {n : ℕ} {M : ClosedRiemannianManifold n} {A : ChartAtlas M}
    {im : Fin A.N × ℕ} (f : JetCoord A im) (w : JetBall A im.1) : ‖f w‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm (show C(JetBall A im.1, JetFiber n im.2) from f) w

lemma jetCoord_norm_le {n : ℕ} {M : ClosedRiemannianManifold n} {A : ChartAtlas M}
    {im : Fin A.N × ℕ} (f : JetCoord A im) {R : ℝ} (hR : 0 ≤ R) :
    ‖f‖ ≤ R ↔ ∀ w : JetBall A im.1, ‖f w‖ ≤ R :=
  ContinuousMap.norm_le (show C(JetBall A im.1, JetFiber n im.2) from f) hR

abbrev JetProd {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) :=
  ∀ im : Fin A.N × ℕ, JetCoord A im

lemma smoothKernel_chart_contDiffOn {n : ℕ} {M : ClosedRiemannianManifold n}
    (k : SmoothKernel M) (c : M.Carrier × M.Carrier) :
    ContDiffOn ℝ ∞ (k.1 ∘ (chartPair c).symm) (chartPair c).target := by
  have hs₁ : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
      (fun zw : Euc n × Euc n => (chartAt (Euc n) c.1).symm zw.1) (chartPair c).target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := c.1)).comp
      contMDiff_fst.contMDiffOn fun _ h => h.1
  have hs₂ : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
      (fun zw : Euc n × Euc n => (chartAt (Euc n) c.2).symm zw.2) (chartPair c).target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := c.2)).comp
      contMDiff_snd.contMDiffOn fun _ h => h.2
  have hmd : ContMDiffOn (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞
      (k.1 ∘ (chartPair c).symm) (chartPair c).target :=
    k.2.comp_contMDiffOn (hs₁.prodMk hs₂)
  exact contDiffOn_of_contMDiffOn_prod (chartPair c).open_target hmd

def jetMap {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) :
    SmoothKernel M →ₗ[ℝ] JetProd A where
  toFun k im :=
    ⟨fun w => iteratedFDeriv ℝ im.2
        (k.1 ∘ (chartPair (A.center im.1)).symm) w.1, by
      have hcd := smoothKernel_chart_contDiffOn k (A.center im.1)
      have ho := (chartPair (A.center im.1)).open_target
      have hcont : ContinuousOn
          (iteratedFDeriv ℝ im.2 (k.1 ∘ (chartPair (A.center im.1)).symm))
          (chartPair (A.center im.1)).target := fun z hz =>
        ((hcd.contDiffAt (ho.mem_nhds hz)).continuousAt_iteratedFDeriv
          (WithTop.coe_le_coe.mpr le_top : ((im.2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuousWithinAt
      exact (hcont.mono (A.closedBall_sub im.1)).comp_continuous continuous_subtype_val
        fun w => w.2⟩
  map_add' k₁ k₂ := by
    funext im; refine DFunLike.ext _ _ fun w => ?_
    let e := chartPair (A.center im.1)
    have ho := e.open_target
    have hw : w.1 ∈ e.target := A.closedBall_sub im.1 w.2
    have h₁ : ContDiffAt ℝ im.2 (k₁.1 ∘ e.symm) w.1 :=
      ((smoothKernel_chart_contDiffOn k₁ (A.center im.1)).contDiffAt (ho.mem_nhds hw)).of_le
        (WithTop.coe_le_coe.mpr le_top : ((im.2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have h₂ : ContDiffAt ℝ im.2 (k₂.1 ∘ e.symm) w.1 :=
      ((smoothKernel_chart_contDiffOn k₂ (A.center im.1)).contDiffAt (ho.mem_nhds hw)).of_le
        (WithTop.coe_le_coe.mpr le_top : ((im.2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    change iteratedFDeriv ℝ im.2 ((k₁.1 ∘ e.symm) + (k₂.1 ∘ e.symm)) w.1 = _
    rw [iteratedFDeriv_add_apply h₁ h₂]; rfl
  map_smul' r k := by
    funext im; refine DFunLike.ext _ _ fun w => ?_
    let e := chartPair (A.center im.1)
    have ho := e.open_target
    have hw : w.1 ∈ e.target := A.closedBall_sub im.1 w.2
    have h₁ : ContDiffAt ℝ im.2 (k.1 ∘ e.symm) w.1 :=
      ((smoothKernel_chart_contDiffOn k (A.center im.1)).contDiffAt (ho.mem_nhds hw)).of_le
        (WithTop.coe_le_coe.mpr le_top : ((im.2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hfn : ((r • k).1 ∘ e.symm) = r • (k.1 ∘ e.symm) := by
      ext z; simp [Function.comp_def, Complex.real_smul]; rfl
    change iteratedFDeriv ℝ im.2 ((r • k).1 ∘ e.symm) w.1 =
      r • iteratedFDeriv ℝ im.2 (k.1 ∘ e.symm) w.1
    rw [hfn]
    exact iteratedFDeriv_const_smul_apply (a := r) h₁

lemma supNorm_le_sum_jetMap {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M)
    (k : SmoothKernel M) :
    supNorm M k ≤ ∑ i : Fin A.N, ‖jetMap A k (i, 0)‖ := by
  refine (supNorm_le_iff M k (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun q => ?_
  obtain ⟨i, hqs, hqb⟩ := A.cover q
  let e := chartPair (A.center i)
  have hcb : e q ∈ JetBall A i :=
    closedBall_subset_closedBall (by linarith [A.rad_pos i]) (ball_subset_closedBall hqb)
  have hval : ‖k.1 q‖ = ‖jetMap A k (i, 0) ⟨e q, hcb⟩‖ := by
    have heq : k.1 q = (k.1 ∘ e.symm) (e q) := by simp [e.left_inv hqs]
    rw [heq]
    change ‖(k.1 ∘ e.symm) (e q)‖ = ‖iteratedFDeriv ℝ 0 (k.1 ∘ e.symm) (e q)‖
    rw [norm_iteratedFDeriv_zero]
  rw [hval]
  exact (jetCoord_norm_coe_le (jetMap A k (i, 0)) ⟨e q, hcb⟩).trans
    (Finset.single_le_sum (fun j _ => norm_nonneg (jetMap A k (j, 0))) (Finset.mem_univ i))

lemma jetMap_injective {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) :
    Function.Injective (jetMap A) := by
  intro k₁ k₂ h
  have hsub : jetMap A (k₁ - k₂) = 0 := by rw [map_sub, h, sub_self]
  have h0 : supNorm M (k₁ - k₂) ≤ 0 := by
    refine (supNorm_le_sum_jetMap A (k₁ - k₂)).trans ?_
    rw [hsub]; simp
  refine Subtype.ext (funext fun q => sub_eq_zero.mp (norm_eq_zero.mp ?_))
  exact le_antisymm ((norm_le_supNorm M (k₁ - k₂) q).trans h0) (norm_nonneg _)

lemma closedBall_point_approx {n : ℕ} {z₀ z : Euc n × Euc n} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ closedBall z₀ R) :
    ∃ seq : ℕ → Euc n × Euc n, (∀ l, seq l ∈ ball z₀ R) ∧ Tendsto seq atTop (𝓝 z) := by
  refine ⟨fun l => z₀ + (1 - (1 / ((l : ℝ) + 2))) • (z - z₀), fun l => ?_, ?_⟩
  · have hl2 : (0 : ℝ) < (l : ℝ) + 2 := by positivity
    have hcoeff_nn : 0 ≤ 1 - (1 / ((l : ℝ) + 2)) := by
      rw [sub_nonneg, div_le_one hl2]; linarith
    have hcoeff_lt : 1 - (1 / ((l : ℝ) + 2)) < 1 := sub_lt_self 1 (one_div_pos.mpr hl2)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hcoeff_nn]
    have hzr : ‖z - z₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hz
    calc (1 - 1 / ((l : ℝ) + 2)) * ‖z - z₀‖
        ≤ (1 - 1 / ((l : ℝ) + 2)) * R := mul_le_mul_of_nonneg_left hzr hcoeff_nn
      _ < 1 * R := mul_lt_mul_of_pos_right hcoeff_lt hR
      _ = R := one_mul R
  · have ht0 : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun l => by dsimp only [Function.comp_def]; push_cast; ring
    have ht1 : Tendsto (fun l : ℕ => (1 : ℝ) - 1 / ((l : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht0
    have hlim := tendsto_const_nhds (x := z₀).add (ht1.smul_const (z - z₀))
    simpa using hlim

lemma jetMap_range_isClosed {n : ℕ} {M : ClosedRiemannianManifold n} (A : ChartAtlas M) :
    IsClosed (Set.range (jetMap A)) := by
  refine IsSeqClosed.isClosed fun seq g hseq hlim => ?_
  choose H hH using fun ν => hseq ν
  have hcoord : ∀ im : Fin A.N × ℕ, Tendsto (fun ν => jetMap A (H ν) im) atTop (𝓝 (g im)) :=
    fun im => (tendsto_pi_nhds.mp hlim) im |>.comp tendsto_id |> fun h => by
      simpa [← hH] using (tendsto_pi_nhds.mp hlim) im
  have hH_cauchy : ∀ q : M.Carrier × M.Carrier, CauchySeq (fun ν => (H ν).1 q) := by
    intro q
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hci : ∀ i : Fin A.N, ∃ N₀, ∀ a ≥ N₀, ∀ b ≥ N₀,
        ‖jetMap A (H a) (i, 0) - jetMap A (H b) (i, 0)‖ < ε / ((A.N : ℝ) + 1) := by
      intro i
      have hc := (hcoord (i, 0)).cauchySeq
      rw [Metric.cauchySeq_iff] at hc
      obtain ⟨N₀, hN₀⟩ := hc (ε / ((A.N : ℝ) + 1)) (div_pos hε (Nat.cast_add_one_pos A.N))
      exact ⟨N₀, fun a ha b hb => by simpa [dist_eq_norm] using hN₀ a ha b hb⟩
    choose N₀ hN₀ using hci
    refine ⟨Finset.univ.sup N₀, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖(H a).1 q - (H b).1 q‖ ≤ ∑ i : Fin A.N, ‖jetMap A (H a - H b) (i, 0)‖ :=
      (norm_le_supNorm M (H a - H b) q).trans (supNorm_le_sum_jetMap A (H a - H b))
    have h2 : ∑ i : Fin A.N, ‖jetMap A (H a - H b) (i, 0)‖ ≤
        (A.N : ℝ) * (ε / ((A.N : ℝ) + 1)) := by
      calc ∑ i : Fin A.N, ‖jetMap A (H a - H b) (i, 0)‖
          ≤ ∑ _i : Fin A.N, (ε / ((A.N : ℝ) + 1)) := Finset.sum_le_sum fun i _ => by
            rw [map_sub, Pi.sub_apply]
            exact (hN₀ i a ((Finset.le_sup (Finset.mem_univ i)).trans ha)
              b ((Finset.le_sup (Finset.mem_univ i)).trans hb)).le
        _ = (A.N : ℝ) * (ε / ((A.N : ℝ) + 1)) := by simp
    have h3 : (A.N : ℝ) * (ε / ((A.N : ℝ) + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_add_one_pos A.N)]
      linarith
    exact lt_of_le_of_lt (h1.trans h2) h3
  choose Hlim hHlim using fun q => cauchySeq_tendsto_of_complete (hH_cauchy q)
  have hchart_lim : ∀ i : Fin A.N,
      let e := chartPair (A.center i)
      let B := ball (e (A.center i)) (2 * A.rad i)
      ContDiffOn ℝ ∞ (Hlim ∘ e.symm) B ∧
        ∀ m : ℕ, ∀ z (hz : z ∈ B),
          iteratedFDeriv ℝ m (Hlim ∘ e.symm) z = g (i, m) ⟨z, ball_subset_closedBall hz⟩ := by
    intro i e B
    let gm : ∀ m : ℕ, Euc n × Euc n → JetFiber n m := fun m z =>
      if hz : z ∈ JetBall A i then g (i, m) ⟨z, hz⟩ else 0
    have hunif : ∀ m : ℕ,
        TendstoUniformlyOn (fun ν z => iteratedFDeriv ℝ m ((H ν).1 ∘ e.symm) z)
          (gm m) atTop B := by
      intro m
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hcoord (i, m)) ε hε] with ν hν z hz
      have hzc : z ∈ JetBall A i := ball_subset_closedBall hz
      simp only [gm, dif_pos hzc, dist_eq_norm]
      rw [norm_sub_rev]
      have hν' : ‖jetMap A (H ν) (i, m) - g (i, m)‖ < ε := by
        rwa [← dist_eq_norm]
      exact lt_of_le_of_lt (jetCoord_norm_coe_le (jetMap A (H ν) (i, m) - g (i, m)) ⟨z, hzc⟩) hν'
    have hcd := contDiffOn_of_iteratedFDeriv_tendsto isOpen_ball
      (fun ν => (H ν).1 ∘ e.symm) (Hlim ∘ e.symm) gm
      (fun ν => (smoothKernel_chart_contDiffOn (H ν) (A.center i)).mono
        (ball_subset_closedBall.trans (A.closedBall_sub i)))
      (fun z _ => hHlim (e.symm z)) hunif
    refine ⟨hcd.1, fun m z hz => ?_⟩
    rw [hcd.2 m z hz]; dsimp only [gm]; rw [dif_pos (ball_subset_closedBall hz)]
  have hsmooth : ContMDiff (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℂ) ∞ Hlim := by
    intro q
    obtain ⟨i, hqs, hqb⟩ := A.cover q
    let e := chartPair (A.center i)
    have hqb2 : e q ∈ ball (e (A.center i)) (2 * A.rad i) :=
      ball_subset_ball (by linarith [A.rad_pos i]) hqb
    have hcd : ContDiffAt ℝ ∞ (Hlim ∘ e.symm) (e q) :=
      (hchart_lim i).1.contDiffAt (isOpen_ball.mem_nhds hqb2)
    have hch : ContMDiffAt (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n).prod 𝓘(ℝ, Euc n)) ∞ e q :=
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := (A.center i).1)).contMDiffAt
        ((chartAt (Euc n) (A.center i).1).open_source.mem_nhds hqs.1)).comp q
        contMDiff_fst.contMDiffAt).prodMk
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (H := Euc n) (n := ∞) (x := (A.center i).2)).contMDiffAt
        ((chartAt (Euc n) (A.center i).2).open_source.mem_nhds hqs.2)).comp q
        contMDiff_snd.contMDiffAt)
    refine ((contMDiffAt_of_contDiffAt_prod hcd).comp q hch).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hqs] with q' hq'
    simp [Function.comp_def, e.left_inv hq']
  let Hinf : SmoothKernel M := ⟨Hlim, hsmooth⟩
  refine ⟨Hinf, ?_⟩
  funext ⟨i, m⟩; refine DFunLike.ext _ _ fun w => ?_
  obtain ⟨zseq, hzball, hzlim⟩ :=
    closedBall_point_approx (mul_pos two_pos (A.rad_pos i)) w.2
  have hwseq : Tendsto (fun l => (⟨zseq l, ball_subset_closedBall (hzball l)⟩ : JetBall A i))
      atTop (𝓝 w) := tendsto_subtype_rng.mpr hzlim
  have h1 : Tendsto (fun l => jetMap A Hinf (i, m) ⟨zseq l, ball_subset_closedBall (hzball l)⟩)
      atTop (𝓝 (jetMap A Hinf (i, m) w)) :=
    ((map_continuous (jetMap A Hinf (i, m))).tendsto w).comp hwseq
  have h2 : Tendsto (fun l => g (i, m) ⟨zseq l, ball_subset_closedBall (hzball l)⟩)
      atTop (𝓝 (g (i, m) w)) :=
    ((map_continuous (g (i, m))).tendsto w).comp hwseq
  have heq : ∀ l, jetMap A Hinf (i, m) ⟨zseq l, ball_subset_closedBall (hzball l)⟩ =
      g (i, m) ⟨zseq l, ball_subset_closedBall (hzball l)⟩ :=
    fun l => by exact (hchart_lim i).2 m (zseq l) (hzball l)
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Section 6: Measurability, Steinhaus equicontinuity, and proof of the main theorem -/

lemma measurable_iteratedFDeriv_apply {n : ℕ} {M : ClosedRiemannianManifold n}
    (A : ChartAtlas M) (Φ : ℝ → SmoothKernel M)
    (hpt : ∀ q : M.Carrier × M.Carrier, Measurable fun s : ℝ => (Φ s).1 q)
    (i : Fin A.N) :
    ∀ (m : ℕ) (w : JetBall A i) (v : Fin m → Euc n × Euc n),
      Measurable fun s : ℝ => (jetMap A (Φ s) (i, m) w) v := by
  let e := chartPair (A.center i)
  let B := ball (e (A.center i)) (2 * A.rad i)
  have hball : ∀ (m : ℕ) (z : Euc n × Euc n) (hz : z ∈ B) (v : Fin m → Euc n × Euc n),
      Measurable fun s : ℝ => iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) z v := by
    intro m
    induction m with
    | zero =>
      intro z _ v
      simp only [iteratedFDeriv_zero_apply]; exact hpt (e.symm z)
    | succ m ih =>
      intro z hz v
      let fn : ℕ → ℝ → ℂ := fun l s =>
        if z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0 ∈ B then
          (((l : ℝ) + 1) : ℂ) *
            (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)
              (z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0) (Fin.tail v) -
            iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) z (Fin.tail v))
        else 0
      have hfn_meas : ∀ l, Measurable (fn l) := by
        intro l
        by_cases hzl : z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0 ∈ B
        · have hfeq : fn l = fun s => (((l : ℝ) + 1) : ℂ) *
              (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)
                (z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0) (Fin.tail v) -
              iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) z (Fin.tail v)) :=
            funext fun _ => if_pos hzl
          rw [hfeq]
          exact ((ih _ hzl (Fin.tail v)).sub (ih z hz (Fin.tail v))).const_mul _
        · have hfeq : fn l = fun _ => 0 := funext fun _ => if_neg hzl
          rw [hfeq]; exact measurable_const
      refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun s => ?_)
      have hcd : ContDiffAt ℝ ∞ ((Φ s).1 ∘ e.symm) z :=
        (smoothKernel_chart_contDiffOn (Φ s) (A.center i)).contDiffAt
          (e.open_target.mem_nhds (A.closedBall_sub i (ball_subset_closedBall hz)))
      have hcd1 : ContDiffAt ℝ ((1 : ℕ∞) : ℕ∞ω) (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)) z :=
        hcd.iteratedFDeriv_right (m := (1 : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top : (((1 : ℕ∞) + m : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)) z :=
        hcd1.differentiableAt one_ne_zero
      have hline : HasDerivAt (fun τ : ℝ =>
          iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) (z + τ • v 0) (Fin.tail v))
          (iteratedFDeriv ℝ (m + 1) ((Φ s).1 ∘ e.symm) z v) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ => z + τ • v 0) (v 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add z
        have hdiff' : HasFDerivAt (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm))
            (fderiv ℝ (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)) z) (z + (0 : ℝ) • v 0) := by
          simpa using hdiff.hasFDerivAt
        have h2 : HasDerivAt
            (fun τ : ℝ => iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) (z + τ • v 0))
            (fderiv ℝ (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)) z (v 0)) 0 :=
          hdiff'.comp_hasDerivAt (0 : ℝ) h1
        have h3 : HasDerivAt
            (fun τ : ℝ => iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm) (z + τ • v 0) (Fin.tail v))
            (fderiv ℝ (iteratedFDeriv ℝ m ((Φ s).1 ∘ e.symm)) z (v 0) (Fin.tail v)) 0 :=
          (ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin m => Euc n × Euc n) ℂ (Fin.tail v)).hasFDerivAt.comp_hasDerivAt
              (0 : ℝ) h2
        rw [iteratedFDeriv_succ_apply_left]
        exact h3
      have hinv : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun l => one_div_ne_zero (Nat.cast_add_one_pos l).ne'⟩
      have hslope := hline.tendsto_slope_zero.comp hinv
      have hevB : ∀ᶠ l : ℕ in atTop, z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0 ∈ B := by
        have hc : Tendsto (fun l : ℕ => z + ((1 : ℝ) / ((l : ℝ) + 1)) • v 0) atTop (𝓝 z) := by
          have h0 : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds (x := z)).add (h0.smul_const (v 0))
        exact hc.eventually (isOpen_ball.mem_nhds hz)
      refine hslope.congr' ?_
      filter_upwards [hevB] with l hzl
      dsimp only [Function.comp_def, fn]
      rw [if_pos hzl, zero_add, zero_smul, add_zero, one_div, inv_inv, Complex.real_smul]
      push_cast; rfl
  intro m w v
  obtain ⟨zseq, hzball, hzlim⟩ :=
    closedBall_point_approx (mul_pos two_pos (A.rad_pos i)) w.2
  have hwseq : Tendsto (fun l => (⟨zseq l, ball_subset_closedBall (hzball l)⟩ : JetBall A i))
      atTop (𝓝 w) := tendsto_subtype_rng.mpr hzlim
  refine measurable_of_tendsto_metrizable (fun l => hball m (zseq l) (hzball l) v)
    (tendsto_pi_nhds.mpr fun s => ?_)
  have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Euc n × Euc n) ℂ
    v).continuous.tendsto _).comp (((map_continuous (jetMap A (Φ s) (i, m))).tendsto w).comp hwseq)
  exact hcomp

lemma measurableSet_jetMap_norm_le {n : ℕ} {M : ClosedRiemannianManifold n}
    (A : ChartAtlas M) (Φ : ℝ → SmoothKernel M)
    (hpt : ∀ q : M.Carrier × M.Carrier, Measurable fun s : ℝ => (Φ s).1 q)
    (im : Fin A.N × ℕ) (R : ℝ) (hR : 0 ≤ R) :
    MeasurableSet {s : ℝ | ‖jetMap A (Φ s) im‖ ≤ R} := by
  rcases im with ⟨i, m⟩
  let UnitVec : Set (Fin m → Euc n × Euc n) := {v | ∀ a : Fin m, ‖v a‖ ≤ 1}
  obtain ⟨DK, hDK_cnt, hDK_dense⟩ := TopologicalSpace.exists_countable_dense (JetBall A i)
  obtain ⟨DV, hDV_cnt, hDV_dense⟩ := TopologicalSpace.exists_countable_dense UnitVec
  have : Countable DK := hDK_cnt.to_subtype
  have : Countable DV := hDV_cnt.to_subtype
  have heq : {s : ℝ | ‖jetMap A (Φ s) (i, m)‖ ≤ R} =
      ⋂ (w : DK) (v : DV), {s : ℝ | ‖(jetMap A (Φ s) (i, m) w.1) v.1.1‖ ≤ R} := by
    ext s; simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hs w v
      calc ‖(jetMap A (Φ s) (i, m) w.1) v.1.1‖
          ≤ ‖jetMap A (Φ s) (i, m) w.1‖ * ∏ a : Fin m, ‖v.1.1 a‖ :=
            (jetMap A (Φ s) (i, m) w.1).le_opNorm v.1.1
        _ ≤ ‖jetMap A (Φ s) (i, m) w.1‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun a _ => v.1.2 a)
              (norm_nonneg _)
        _ ≤ R := by rw [mul_one]; exact (jetCoord_norm_coe_le (jetMap A (Φ s) (i, m)) w.1).trans hs
    · intro h
      refine (jetCoord_norm_le (jetMap A (Φ s) (i, m)) hR).mpr fun w => ?_
      have hw : ∀ v : UnitVec, ‖(jetMap A (Φ s) (i, m) w) v.1‖ ≤ R := by
        intro v
        have hv_fixed : ∀ w' : DK, ‖(jetMap A (Φ s) (i, m) w'.1) v.1‖ ≤ R := fun w' => by
          have hcl : IsClosed {u : UnitVec | ‖(jetMap A (Φ s) (i, m) w'.1) u.1‖ ≤ R} :=
            isClosed_le (((map_continuous (jetMap A (Φ s) (i, m) w'.1)).comp
              continuous_subtype_val).norm) continuous_const
          exact (hcl.closure_subset_iff.mpr fun u hu => h w' ⟨u, hu⟩) (hDV_dense v)
        have hcl : IsClosed {w' : JetBall A i | ‖(jetMap A (Φ s) (i, m) w') v.1‖ ≤ R} :=
          isClosed_le (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Euc n × Euc n) ℂ
            v.1).continuous.comp (map_continuous (jetMap A (Φ s) (i, m)))).norm) continuous_const
        exact (hcl.closure_subset_iff.mpr fun w' hw' => hv_fixed ⟨w', hw'⟩) (hDK_dense w)
      refine ContinuousMultilinearMap.opNorm_le_bound hR fun v => ?_
      by_cases hzero : ∃ a : Fin m, v a = 0
      · rcases hzero with ⟨a, ha⟩
        rw [(jetMap A (Φ s) (i, m) w).map_coord_zero a ha, norm_zero]
        exact mul_nonneg hR (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · push Not at hzero
        let u : Fin m → Euc n × Euc n := fun a => (‖v a‖)⁻¹ • v a
        have hu : u ∈ UnitVec := fun a => by
          simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero a))]
        have hv_eq : v = fun a => ‖v a‖ • u a := funext fun a => by
          simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero a))]
        conv_lhs => rw [hv_eq]
        rw [(jetMap A (Φ s) (i, m) w).map_smul_univ, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hw ⟨u, hu⟩)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [heq]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun v =>
    measurableSet_le (measurable_iteratedFDeriv_apply A Φ hpt i m w.1 v.1.1).norm measurable_const

lemma measurableSet_supNorm_le {n : ℕ} {M : ClosedRiemannianManifold n}
    [Nonempty M.Carrier] (Φ : ℝ → SmoothKernel M)
    (hpt : ∀ q : M.Carrier × M.Carrier, Measurable fun s : ℝ => (Φ s).1 q)
    (R : ℝ) (hR : 0 ≤ R) :
    MeasurableSet {s : ℝ | supNorm M (Φ s) ≤ R} := by
  obtain ⟨DQ, hDQ_cnt, hDQ_dense⟩ :=
    TopologicalSpace.exists_countable_dense (M.Carrier × M.Carrier)
  have : Countable DQ := hDQ_cnt.to_subtype
  have heq : {s : ℝ | supNorm M (Φ s) ≤ R} =
      ⋂ q : DQ, {s : ℝ | ‖(Φ s).1 q.1‖ ≤ R} := by
    ext s; simp only [mem_ofPred_eq, mem_iInter, supNorm_le_iff M (Φ s) hR]
    refine ⟨fun h q => h q.1, fun h q => ?_⟩
    have hcl : IsClosed {q' : M.Carrier × M.Carrier | ‖(Φ s).1 q'‖ ≤ R} :=
      isClosed_le (Φ s).2.continuous.norm continuous_const
    exact (hcl.closure_subset_iff.mpr fun q' hq' => h ⟨q', hq'⟩) (hDQ_dense q)
  rw [heq]
  exact MeasurableSet.iInter fun q => measurableSet_le (hpt q.1).norm measurable_const

lemma uniform_supNorm_bound_on_unit {n : ℕ} (M : ClosedRiemannianManifold n)
    [Nonempty M.Carrier] (U : ℝ → L2Space M →L[ℂ] L2Space M)
    (hUadd : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hUcont : ∀ u : L2Space M, Continuous fun t : ℝ => U t u)
    (hpres : ∀ (k : SmoothKernel M) (T : L2Space M →L[ℂ] L2Space M) (t : ℝ),
      IsSchwartzKernelOf M k T →
      ∃ K : SmoothKernel M, IsSchwartzKernelOf M K ((U t).comp T))
    (H₀ : SmoothKernel M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ) (K : SmoothKernel M),
      s ∈ Icc (-1 : ℝ) 1 →
      IsSchwartzKernelOf M K ((U s).comp (kernelOp M H₀)) →
      supNorm M K ≤ B := by
  have : IsFiniteMeasure M.vol := vol_isFiniteMeasure M
  choose Φ hΦ using fun (s : ℝ) (H : SmoothKernel M) =>
    hpres H (kernelOp M H) s (kernelOp_isSchwartz M H)
  have hΦ_op : ∀ s H, kernelOp M (Φ s H) = (U s).comp (kernelOp M H) :=
    fun s H => (eq_kernelOp_of_isSchwartz M (hΦ s H)).symm
  have hΦ_comp : ∀ s t H, Φ (s + t) H = Φ s (Φ t H) := fun s t H => by
    refine schwartzKernel_unique M (hΦ (s + t) H) ?_
    have : (U (s + t)).comp (kernelOp M H) = (U s).comp (kernelOp M (Φ t H)) := by
      rw [hΦ_op, hUadd]; rfl
    rw [this]; exact hΦ s (Φ t H)
  let hΦ_lin : ∀ s : ℝ, SmoothKernel M →ₗ[ℝ] SmoothKernel M := fun s =>
    { toFun := Φ s
      map_add' := fun H₁ H₂ => by
        refine schwartzKernel_unique M (hΦ s (H₁ + H₂)) ?_
        have hsum_k : IsSchwartzKernelOf M (H₁ + H₂) (kernelOp M H₁ + kernelOp M H₂) := by
          intro u
          filter_upwards [Lp.coeFn_add (kernelOp M H₁ u) (kernelOp M H₂ u),
            kernelOp_isSchwartz M H₁ u, kernelOp_isSchwartz M H₂ u] with x hadd h1 h2
          rw [add_apply, hadd, Pi.add_apply, h1, h2, ← integral_add (kernel_prod_integrable M H₁ u x)
            (kernel_prod_integrable M H₂ u x)]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; change H₁.1 (x, y) * _ + H₂.1 (x, y) * _ = (H₁.1 (x, y) + H₂.1 (x, y)) * _; ring
        have hop : kernelOp M (H₁ + H₂) = kernelOp M H₁ + kernelOp M H₂ :=
          (eq_kernelOp_of_isSchwartz M hsum_k).symm
        rw [hop, ContinuousLinearMap.comp_add]
        intro u
        filter_upwards [Lp.coeFn_add (U s (kernelOp M H₁ u)) (U s (kernelOp M H₂ u)),
          hΦ s H₁ u, hΦ s H₂ u] with x hadd h1 h2
        rw [add_apply]; dsimp only [ContinuousLinearMap.comp_apply]
        rw [hadd, Pi.add_apply]; dsimp only [ContinuousLinearMap.comp_apply] at h1 h2
        rw [h1, h2, ← integral_add (kernel_prod_integrable M (Φ s H₁) u x)
            (kernel_prod_integrable M (Φ s H₂) u x)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; change (Φ s H₁).1 (x, y) * _ + (Φ s H₂).1 (x, y) * _ = ((Φ s H₁).1 (x, y) + (Φ s H₂).1 (x, y)) * _; ring
      map_smul' := fun r H => by
        refine schwartzKernel_unique M (hΦ s (r • H)) ?_
        have hsm_k : IsSchwartzKernelOf M (r • H) ((r : ℂ) • kernelOp M H) := by
          intro u
          filter_upwards [Lp.coeFn_smul (r : ℂ) (kernelOp M H u),
            kernelOp_isSchwartz M H u] with x hsm h1
          rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, h1,
            ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; change (r : ℂ) * (H.1 (x, y) * _) = ((r : ℂ) * H.1 (x, y)) * _; ring
        have hop : kernelOp M (r • H) = (r : ℂ) • kernelOp M H :=
          (eq_kernelOp_of_isSchwartz M hsm_k).symm
        rw [hop, ContinuousLinearMap.comp_smul]
        intro u
        filter_upwards [Lp.coeFn_smul (r : ℂ) (U s (kernelOp M H u)),
          hΦ s H u] with x hsm h1
        rw [smul_apply]; dsimp only [ContinuousLinearMap.comp_apply]
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [ContinuousLinearMap.comp_apply] at h1
        rw [h1, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; change (r : ℂ) * ((Φ s H).1 (x, y) * _) = ((r : ℂ) * (Φ s H).1 (x, y)) * _; ring }
  obtain ⟨A⟩ := exists_chartAtlas M
  let JetSub : Submodule ℝ (JetProd A) := LinearMap.range (jetMap A)
  have hclosed_range : IsClosed (JetSub : Set (JetProd A)) := jetMap_range_isClosed A
  have : CompleteSpace JetSub := hclosed_range.completeSpace_coe
  have : IsUniformAddGroup JetSub := AddSubgroup.isUniformAddGroup JetSub.toAddSubgroup
  have : SecondCountableTopology JetSub :=
    TopologicalSpace.secondCountableTopology_induced JetSub (JetProd A) Subtype.val
  have : TopologicalSpace.SeparableSpace JetSub := inferInstance
  have : (uniformity JetSub).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  let jetEquiv : SmoothKernel M ≃ₗ[ℝ] JetSub :=
    LinearEquiv.ofInjective (jetMap A) (jetMap_injective A)
  have hjetEquiv_coe : ∀ H : SmoothKernel M, (jetEquiv H).1 = jetMap A H := fun _ => rfl
  have hjetEquiv_symm : ∀ a : JetSub, jetMap A (jetEquiv.symm a) = a.1 :=
    fun a => congrArg Subtype.val (jetEquiv.apply_symm_apply a)
  let Ψ : ℝ → JetSub →ₗ[ℝ] JetSub := fun s =>
    jetEquiv.toLinearMap.comp ((hΦ_lin s).comp jetEquiv.symm.toLinearMap)
  have hΨ_cont : ∀ s : ℝ, Continuous (Ψ s) := by
    intro s
    refine frechet_closed_graph (Ψ s) ?_
    refine IsSeqClosed.isClosed fun pseq p hp hplim => ?_
    let Hseq : ℕ → SmoothKernel M := fun ν => jetEquiv.symm (pseq ν).1
    let Hlim : SmoothKernel M := jetEquiv.symm p.1
    let Glim : SmoothKernel M := jetEquiv.symm p.2
    have h1 : Tendsto (fun ν => jetMap A (Hseq ν)) atTop (𝓝 (jetMap A Hlim)) := by
      have hc := (continuous_subtype_val.tendsto p.1).comp (continuous_fst.tendsto p |>.comp hplim)
      rw [hjetEquiv_symm]
      exact hc.congr fun ν => (hjetEquiv_symm (pseq ν).1).symm
    have h2 : Tendsto (fun ν => jetMap A (Φ s (Hseq ν))) atTop (𝓝 (jetMap A Glim)) := by
      have hc := (continuous_subtype_val.tendsto p.2).comp (continuous_snd.tendsto p |>.comp hplim)
      have heq : ∀ ν, (pseq ν).2.1 = jetMap A (Φ s (Hseq ν)) := by
        intro ν
        have hν : (pseq ν).2 = Ψ s (pseq ν).1 := hp ν
        rw [hν]; rfl
      rw [hjetEquiv_symm]
      exact hc.congr heq
    have hsup_to_zero : ∀ (F : ℕ → SmoothKernel M) (F₀ : SmoothKernel M),
        Tendsto (fun ν => jetMap A (F ν)) atTop (𝓝 (jetMap A F₀)) →
        Tendsto (fun ν => kernelOp M (F ν)) atTop (𝓝 (kernelOp M F₀)) := by
      intro F F₀ hF
      have hsum : Tendsto (fun ν => ∑ i : Fin A.N, ‖jetMap A (F ν - F₀) (i, 0)‖)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_zero_iff_norm_tendsto_zero.mp <| by
            simpa [map_sub] using
              ((tendsto_pi_nhds.mp hF (i, 0)).sub_const (jetMap A F₀ (i, 0)))
      have hsup : Tendsto (fun ν => supNorm M (F ν - F₀)) atTop (𝓝 0) :=
        squeeze_zero (fun ν => supNorm_nonneg M _) (fun ν => supNorm_le_sum_jetMap A _) hsum
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hkop : ∀ ν, kernelOp M (F ν) - kernelOp M F₀ = kernelOp M (F ν - F₀) := by
        intro ν
        refine eq_kernelOp_of_isSchwartz M fun u => ?_
        filter_upwards [Lp.coeFn_sub (kernelOp M (F ν) u) (kernelOp M F₀ u),
          kernelOp_isSchwartz M (F ν) u, kernelOp_isSchwartz M F₀ u] with x hsub ha hb
        rw [sub_apply, hsub, Pi.sub_apply, ha, hb,
          ← integral_sub (kernel_prod_integrable M (F ν) u x)
            (kernel_prod_integrable M F₀ u x)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        change (F ν).1 (x, y) * _ - F₀.1 (x, y) * _ = ((F ν).1 (x, y) - F₀.1 (x, y)) * _
        ring
      have hle : ∀ ν, ‖kernelOp M (F ν) - kernelOp M F₀‖ ≤
          supNorm M (F ν - F₀) * (M.vol univ).toReal := fun ν => by
        rw [hkop ν]; exact kernelOp_norm_le M (F ν - F₀)
      refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
      simpa using hsup.mul_const (M.vol univ).toReal
    have hop1 : Tendsto (fun ν => (U s).comp (kernelOp M (Hseq ν))) atTop
        (𝓝 ((U s).comp (kernelOp M Hlim))) :=
      ((ContinuousLinearMap.compL ℂ (L2Space M) (L2Space M) (L2Space M) (U s)).continuous.tendsto
        _).comp (hsup_to_zero Hseq Hlim h1)
    have hop2 : Tendsto (fun ν => (U s).comp (kernelOp M (Hseq ν))) atTop
        (𝓝 (kernelOp M Glim)) := by
      simpa [hΦ_op] using hsup_to_zero (fun ν => Φ s (Hseq ν)) Glim h2
    have heq_op : kernelOp M Glim = (U s).comp (kernelOp M Hlim) :=
      tendsto_nhds_unique hop2 hop1
    have hGeq : Glim = Φ s Hlim :=
      schwartzKernel_unique M (by rw [← heq_op]; exact kernelOp_isSchwartz M Glim) (hΦ s Hlim)
    refine Subtype.ext ?_
    have h := congrArg (jetMap A) hGeq
    rw [hjetEquiv_symm] at h
    exact h
  have hjet_bound : ∀ (s : ℝ) (im : Fin A.N × ℕ),
      ∃ (S : Finset (Fin A.N × ℕ)) (M₀ : ℕ),
        ∀ H : SmoothKernel M, (∀ idx ∈ S, ‖jetMap A H idx‖ ≤ 1) →
          ‖jetMap A (Φ s H) im‖ ≤ (M₀ : ℝ) + 1 := by
    intro s im
    have hc : Continuous (fun a : JetSub => (Ψ s a).1 im) :=
      ((continuous_apply im).comp continuous_subtype_val).comp (hΨ_cont s)
    have h0 : (Ψ s 0).1 im = 0 := by rw [map_zero]; rfl
    have hmem : {a : JetSub | ‖(Ψ s a).1 im‖ < 1} ∈ 𝓝 (0 : JetSub) :=
      (isOpen_lt hc.norm continuous_const).mem_nhds (show ‖(Ψ s 0).1 im‖ < 1 by rw [h0, norm_zero]; exact zero_lt_one)
    rw [nhds_subtype_eq_comap, mem_comap] at hmem
    rcases hmem with ⟨W, hW, hWsub⟩
    rw [nhds_pi, Filter.mem_pi'] at hW
    rcases hW with ⟨S, t, ht, hSt⟩
    have hrad : ∀ idx : Fin A.N × ℕ, ∃ δ : ℝ, 0 < δ ∧ Metric.ball 0 δ ⊆ t idx := fun idx =>
      Metric.mem_nhds_iff.mp (ht idx)
    choose δ hδ hδsub using hrad
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt
      (if hS : S.Nonempty then S.sup' hS (fun idx => (δ idx)⁻¹) else 1)
    refine ⟨S, M₀, fun H hH => ?_⟩
    have hMpos : (0 : ℝ) < (M₀ : ℝ) + 1 := Nat.cast_add_one_pos M₀
    let c : ℝ := ((M₀ : ℝ) + 1)⁻¹
    have hcin : jetEquiv (c • H) ∈ {a : JetSub | ‖(Ψ s a).1 im‖ < 1} := by
      refine hWsub (hSt fun idx hidx => hδsub idx ?_)
      rw [mem_ball, dist_zero_right]
      change ‖jetMap A (c • H) idx‖ < δ idx
      rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
      have hne : S.Nonempty := ⟨idx, hidx⟩
      have hsup_lt : S.sup' hne (fun j => (δ j)⁻¹) < (M₀ : ℝ) := by
        rwa [dif_pos hne] at hM₀
      have hinv_lt : (δ idx)⁻¹ < (M₀ : ℝ) + 1 :=
        ((Finset.le_sup' (fun j => (δ j)⁻¹) hidx).trans_lt hsup_lt).trans (lt_add_one _)
      have hc_lt : c < δ idx := by
        dsimp [c]; rwa [inv_lt_comm₀ hMpos (hδ idx)]
      calc c * ‖jetMap A H idx‖
          ≤ c * 1 := mul_le_mul_of_nonneg_left (hH idx hidx) (inv_pos.mpr hMpos).le
        _ = c := mul_one c
        _ < δ idx := hc_lt
    have hcin' : ‖jetMap A (Φ s (c • H)) im‖ < 1 := by
      change ‖(jetEquiv (Φ s (jetEquiv.symm (jetEquiv (c • H))))).1 im‖ < 1 at hcin
      rwa [jetEquiv.symm_apply_apply, hjetEquiv_coe] at hcin
    have hsm : Φ s (c • H) = c • Φ s H := (hΦ_lin s).map_smul c H
    rw [hsm, map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hMpos), inv_mul_lt_iff₀ hMpos, mul_one] at hcin'
    exact hcin'.le
  have hsup_bound : ∀ s : ℝ, ∃ (S : Finset (Fin A.N × ℕ)) (M₀ : ℕ),
      ∀ H : SmoothKernel M, (∀ idx ∈ S, ‖jetMap A H idx‖ ≤ 1) →
        supNorm M (Φ s H) ≤ (M₀ : ℝ) + 1 := by
    intro s
    choose Si Mi hSi using fun i : Fin A.N => hjet_bound s (i, 0)
    refine ⟨Finset.univ.biUnion Si, ∑ i : Fin A.N, (Mi i + 1), fun H hH => ?_⟩
    refine (supNorm_le_sum_jetMap A (Φ s H)).trans ?_
    calc ∑ i : Fin A.N, ‖jetMap A (Φ s H) (i, 0)‖
        ≤ ∑ i : Fin A.N, ((Mi i : ℝ) + 1) := Finset.sum_le_sum fun i _ =>
          hSi i H fun idx hidx => hH idx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hidx⟩)
      _ ≤ ((∑ i : Fin A.N, (Mi i + 1) : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hΦ_pt_meas : ∀ (H : SmoothKernel M) (q : M.Carrier × M.Carrier),
      Measurable fun s : ℝ => (Φ s H).1 q := by
    intro H ⟨x, y⟩
    have hcont_l : ∀ l : ℕ, Continuous fun s : ℝ =>
        inner ℂ (ballAvg M x ((1 : ℝ) / ((l : ℝ) + 1)))
          (U s (kernelOp M H (ballAvg M y ((1 : ℝ) / ((l : ℝ) + 1))))) :=
      fun l => continuous_const.inner (hUcont _)
    refine measurable_of_tendsto_metrizable (fun l => (hcont_l l).measurable)
      (tendsto_pi_nhds.mpr fun s => ?_)
    have hinv : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun l => show (0 : ℝ) < _ from one_div_pos.mpr (Nat.cast_add_one_pos l)⟩
    exact (tendsto_inner_ballAvg M (hΦ s H) x y).comp hinv
  obtain ⟨DJ, hDJ_cnt, hDJ_dense⟩ := TopologicalSpace.exists_countable_dense JetSub
  have : Countable DJ := hDJ_cnt.to_subtype
  have hdense_equiv : ∀ (S : Finset (Fin A.N × ℕ)) (P : SmoothKernel M → Prop),
      (∀ s_cl : Set JetSub, s_cl = {a | P (jetEquiv.symm a)} → IsClosed s_cl) →
      ((∀ H : SmoothKernel M, (∀ idx ∈ S, ‖jetMap A H idx‖ ≤ 1) → P H) ↔
       (∀ d : DJ, (∀ idx ∈ S, ‖d.1.1 idx‖ < 1) → P (jetEquiv.symm d.1))) := by
    intro S P hPcl
    constructor
    · exact fun h d hd => h (jetEquiv.symm d.1) fun idx hidx => by
        rw [hjetEquiv_symm]; exact (hd idx hidx).le
    · intro h H hH
      have hopen_strict : ∀ r : ℝ, 0 ≤ r → r < 1 → P (r • H) := by
        intro r hr0 hr1
        let O : Set JetSub := {a | ∀ idx ∈ S, ‖a.1 idx‖ < 1}
        have hOo : IsOpen O := by
          have : O = ⋂ idx ∈ S, {a : JetSub | ‖a.1 idx‖ < 1} := by ext a; simp [O]
          rw [this]
          exact S.finite_toSet.isOpen_biInter fun idx _ =>
            isOpen_lt (((continuous_apply idx).comp continuous_subtype_val).norm) continuous_const
        have hrO : jetEquiv (r • H) ∈ O := by
          intro idx hidx
          change ‖jetMap A (r • H) idx‖ < 1
          rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
          calc r * ‖jetMap A H idx‖
              ≤ r * 1 := mul_le_mul_of_nonneg_left (hH idx hidx) hr0
            _ < 1 := by linarith
        have hcl : IsClosed {a : JetSub | P (jetEquiv.symm a)} := hPcl _ rfl
        have hOsub : O ⊆ {a : JetSub | P (jetEquiv.symm a)} := by
          intro a ha
          have ha_cl : a ∈ closure (DJ ∩ O) := by
            rw [inter_comm]; exact hDJ_dense.open_subset_closure_inter hOo ha
          exact (hcl.closure_subset_iff.mpr fun b hb => h ⟨b, hb.1⟩ hb.2) ha_cl
        simpa using hOsub hrO
      have hseq : Tendsto (fun l : ℕ => (1 - (1 : ℝ) / ((l : ℝ) + 2)) • jetEquiv H)
          atTop (𝓝 (jetEquiv H)) := by
        have ht0 : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun l => by dsimp only [Function.comp_def]; push_cast; ring
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul_const (jetEquiv H))
      have hmem := (hPcl _ rfl).mem_of_tendsto hseq (Eventually.of_forall fun l => by
        have hl2 : (0 : ℝ) < (l : ℝ) + 2 := by positivity
        have hr0 : 0 ≤ 1 - (1 : ℝ) / ((l : ℝ) + 2) := by
          rw [sub_nonneg, div_le_one hl2]; linarith
        have hr1 : 1 - (1 : ℝ) / ((l : ℝ) + 2) < 1 := sub_lt_self 1 (one_div_pos.mpr hl2)
        rw [← jetEquiv.map_smul]
        change P (jetEquiv.symm (jetEquiv _))
        rw [jetEquiv.symm_apply_apply]
        exact hopen_strict _ hr0 hr1)
      simpa using hmem
  let Aset : Finset (Fin A.N × ℕ) × ℕ → Set ℝ := fun p =>
    {s : ℝ | ∀ H : SmoothKernel M, (∀ idx ∈ p.1, ‖jetMap A H idx‖ ≤ 1) →
      supNorm M (Φ s H) ≤ (p.2 : ℝ) + 1}
  have hA_meas : ∀ p, MeasurableSet (Aset p) := by
    intro ⟨S, M₀⟩
    have heq : Aset (S, M₀) =
        ⋂ (d : DJ) (_ : ∀ idx ∈ S, ‖d.1.1 idx‖ < 1),
          {s : ℝ | supNorm M (Φ s (jetEquiv.symm d.1)) ≤ (M₀ : ℝ) + 1} := by
      ext s; simp only [Aset, mem_ofPred_eq, mem_iInter]
      refine hdense_equiv S (fun H => supNorm M (Φ s H) ≤ (M₀ : ℝ) + 1) fun _ h => ?_
      rw [h]
      have hcl : ∀ q : M.Carrier × M.Carrier,
          IsClosed {a : JetSub | ‖(Φ s (jetEquiv.symm a)).1 q‖ ≤ (M₀ : ℝ) + 1} := by
        intro q
        refine isClosed_le ?_ continuous_const
        obtain ⟨i, hqs, hqb⟩ := A.cover q
        let e := chartPair (A.center i)
        have hcb : e q ∈ JetBall A i :=
          closedBall_subset_closedBall (by linarith [A.rad_pos i]) (ball_subset_closedBall hqb)
        have hfn : (fun a : JetSub => ‖(Φ s (jetEquiv.symm a)).1 q‖) =
            fun a : JetSub => ‖(Ψ s a).1 (i, 0) ⟨e q, hcb⟩‖ := by
          ext a
          change ‖(Φ s (jetEquiv.symm a)).1 q‖ =
            ‖iteratedFDeriv ℝ 0 ((Φ s (jetEquiv.symm a)).1 ∘ e.symm) (e q)‖
          rw [norm_iteratedFDeriv_zero, Function.comp_apply, e.left_inv hqs]
        rw [hfn]
        have hev : Continuous (fun f : JetCoord A (i, 0) => f ⟨e q, hcb⟩) :=
          (continuous_eval_const (⟨e q, hcb⟩ : JetBall A i) :
            Continuous fun f : C(JetBall A i, JetFiber n 0) => f ⟨e q, hcb⟩)
        exact ((hev.comp
          ((continuous_apply (i, 0)).comp continuous_subtype_val)).comp (hΨ_cont s)).norm
      have : {a : JetSub | supNorm M (Φ s (jetEquiv.symm a)) ≤ (M₀ : ℝ) + 1} =
          ⋂ q, {a : JetSub | ‖(Φ s (jetEquiv.symm a)).1 q‖ ≤ (M₀ : ℝ) + 1} := by
        ext a; simp [supNorm_le_iff M _ (Nat.cast_add_one_pos M₀).le]
      rw [this]; exact isClosed_iInter hcl
    rw [heq]
    exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ =>
      measurableSet_supNorm_le (fun s => Φ s (jetEquiv.symm d.1))
        (fun q => hΦ_pt_meas _ q) _ (Nat.cast_add_one_pos M₀).le
  have hA_cov : ⋃ p : Finset (Fin A.N × ℕ) × ℕ, Aset p = univ := by
    ext s; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨S, M₀, h⟩ := hsup_bound s
    exact ⟨(S, M₀), h⟩
  have hA_pos : ∃ p, 0 < volume (Aset p) := by
    by_contra hall; push Not at hall
    have h0 : volume (univ : Set ℝ) = 0 := by
      rw [← hA_cov]
      exact measure_iUnion_null fun p => nonpos_iff_eq_zero.mp (hall p)
    simp at h0
  rcases hA_pos with ⟨⟨S₀, M₀⟩, hSM_pos⟩
  let Cset : Finset (Fin A.N × ℕ) × ℕ → Set ℝ := fun q =>
    Aset (S₀, M₀) ∩
      {t : ℝ | ∀ H : SmoothKernel M, (∀ idx ∈ q.1, ‖jetMap A H idx‖ ≤ 1) →
        ∀ j ∈ S₀, ‖jetMap A (Φ (-t) H) j‖ ≤ (q.2 : ℝ) + 1}
  have hC_meas : ∀ q, MeasurableSet (Cset q) := by
    intro ⟨L, R₀⟩
    refine (hA_meas (S₀, M₀)).inter ?_
    have heq : {t : ℝ | ∀ H : SmoothKernel M, (∀ idx ∈ L, ‖jetMap A H idx‖ ≤ 1) →
        ∀ j ∈ S₀, ‖jetMap A (Φ (-t) H) j‖ ≤ (R₀ : ℝ) + 1} =
        ⋂ (j : Fin A.N × ℕ) (_ : j ∈ S₀) (d : DJ) (_ : ∀ idx ∈ L, ‖d.1.1 idx‖ < 1),
          (Neg.neg ⁻¹' {s : ℝ | ‖jetMap A (Φ s (jetEquiv.symm d.1)) j‖ ≤ (R₀ : ℝ) + 1}) := by
      ext t; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      have hswap :
          (∀ H : SmoothKernel M, (∀ idx ∈ L, ‖jetMap A H idx‖ ≤ 1) →
            ∀ j ∈ S₀, ‖jetMap A (Φ (-t) H) j‖ ≤ (R₀ : ℝ) + 1) ↔
          (∀ j ∈ S₀, ∀ H : SmoothKernel M, (∀ idx ∈ L, ‖jetMap A H idx‖ ≤ 1) →
            ‖jetMap A (Φ (-t) H) j‖ ≤ (R₀ : ℝ) + 1) :=
        ⟨fun h j hj H hH => h H hH j hj, fun h H hH j hj => h j hj H hH⟩
      rw [hswap]
      refine forall_congr' fun j => ?_
      by_cases hj : j ∈ S₀
      · simp only [hj, forall_true_left]
        refine hdense_equiv L (fun H => ‖jetMap A (Φ (-t) H) j‖ ≤ (R₀ : ℝ) + 1) fun _ h => ?_
        rw [h]
        exact isClosed_le ((((continuous_apply j).comp continuous_subtype_val).comp
          (hΨ_cont (-t))).norm) continuous_const
      · simp [hj]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ =>
        measurable_neg (measurableSet_jetMap_norm_le A (fun s => Φ s (jetEquiv.symm d.1))
          (fun q => hΦ_pt_meas _ q) j _ (Nat.cast_add_one_pos R₀).le)
  have hC_cov : ⋃ q : Finset (Fin A.N × ℕ) × ℕ, Cset q = Aset (S₀, M₀) := by
    ext t; simp only [mem_iUnion, Cset, mem_inter_iff]
    refine ⟨fun ⟨_, h, _⟩ => h, fun ht => ?_⟩
    choose Lj Rj hLj using fun j : Fin A.N × ℕ => hjet_bound (-t) j
    refine ⟨(S₀.biUnion Lj, ∑ j ∈ S₀, (Rj j + 1)), ht, fun H hH j hj => ?_⟩
    refine (hLj j H fun idx hidx => hH idx (Finset.mem_biUnion.mpr ⟨j, hj, hidx⟩)).trans ?_
    have hle : Rj j + 1 ≤ ∑ i ∈ S₀, (Rj i + 1) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (Rj i + 1)) hj
    have hle' : ((Rj j + 1 : ℕ) : ℝ) ≤ ((∑ i ∈ S₀, (Rj i + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at hle' ⊢; linarith
  have hC_pos : ∃ q, 0 < volume (Cset q) := by
    by_contra hall; push Not at hall
    have h0 : volume (Aset (S₀, M₀)) = 0 := by
      rw [← hC_cov]
      exact measure_iUnion_null fun q => nonpos_iff_eq_zero.mp (hall q)
    exact hSM_pos.ne' h0
  rcases hC_pos with ⟨⟨L₀, R₀⟩, hLR_pos⟩
  have hnhds : Cset (L₀, R₀) - Cset (L₀, R₀) ∈ 𝓝 (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos
      volume (Cset (L₀, R₀)) (hC_meas (L₀, R₀)) hLR_pos
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds
  let Kconst : ℝ := ((M₀ : ℝ) + 1) * ((R₀ : ℝ) + 1)
  have hloc_unif : ∀ u ∈ ball (0 : ℝ) δ, ∀ H : SmoothKernel M,
      supNorm M (Φ u H) ≤ Kconst * (1 + ∑ idx ∈ L₀, ‖jetMap A H idx‖) := by
    intro u hu H
    rcases mem_sub.mp (hδsub hu) with ⟨s, hs, t, ht, rfl⟩
    let D : ℝ := 1 + ∑ idx ∈ L₀, ‖jetMap A H idx‖
    have hDpos : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    let H' : SmoothKernel M := D⁻¹ • H
    have hH' : ∀ idx ∈ L₀, ‖jetMap A H' idx‖ ≤ 1 := by
      intro idx hidx
      change ‖jetMap A (D⁻¹ • H) idx‖ ≤ 1
      rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos),
        inv_mul_le_iff₀ hDpos, mul_one]
      have : ‖jetMap A H idx‖ ≤ ∑ i ∈ L₀, ‖jetMap A H i‖ :=
        Finset.single_le_sum (fun i _ => norm_nonneg (jetMap A H i)) hidx
      dsimp [D]; linarith
    have hstep1 : ∀ j ∈ S₀, ‖jetMap A (Φ (-t) H') j‖ ≤ (R₀ : ℝ) + 1 := ht.2 H' hH'
    let R1 : ℝ := (R₀ : ℝ) + 1
    have hR1pos : 0 < R1 := Nat.cast_add_one_pos R₀
    have hstep2 : ∀ j ∈ S₀, ‖jetMap A (R1⁻¹ • Φ (-t) H') j‖ ≤ 1 := by
      intro j hj
      rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR1pos),
        inv_mul_le_iff₀ hR1pos, mul_one]
      exact hstep1 j hj
    have hstep3 : supNorm M (Φ s (R1⁻¹ • Φ (-t) H')) ≤ (M₀ : ℝ) + 1 :=
      hs.1 _ hstep2
    have hΦ_smul : ∀ (r a : ℝ) (K : SmoothKernel M), Φ r (a • K) = a • Φ r K :=
      fun r a K => (hΦ_lin r).map_smul a K
    have hrewrite : Φ (s - t) H = (D * R1) • Φ s (R1⁻¹ • Φ (-t) H') := by
      have hHD : H = D • H' := by
        simp [H', smul_smul, mul_inv_cancel₀ (ne_of_gt hDpos)]
      have hR1_eq : Φ (-t) H' = R1 • (R1⁻¹ • Φ (-t) H') := by
        simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hR1pos)]
      calc Φ (s - t) H = Φ s (Φ (-t) (D • H')) := by
            rw [sub_eq_add_neg, hΦ_comp s (-t) H]; conv_lhs => rw [hHD]
        _ = D • Φ s (Φ (-t) H') := by rw [hΦ_smul (-t), hΦ_smul s]
        _ = D • Φ s (R1 • (R1⁻¹ • Φ (-t) H')) := by conv_lhs => rw [hR1_eq]
        _ = (D * R1) • Φ s (R1⁻¹ • Φ (-t) H') := by rw [hΦ_smul s, smul_smul]
    rw [hrewrite]
    have hDR_pos : 0 < D * R1 := mul_pos hDpos hR1pos
    refine (supNorm_le_iff M _ (by positivity)).mpr fun q => ?_
    change ‖((D * R1 : ℝ) : ℂ) * (Φ s (R1⁻¹ • Φ (-t) H')).1 q‖ ≤ Kconst * D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDR_pos]
    calc (D * R1) * ‖(Φ s (R1⁻¹ • Φ (-t) H')).1 q‖
        ≤ (D * R1) * ((M₀ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ((norm_le_supNorm M _ q).trans hstep3) hDR_pos.le
      _ = Kconst * D := by dsimp [Kconst, R1]; ring
  obtain ⟨centers, hcov⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).elim_finite_subcover
    (fun c : ℝ => ball c δ) (fun _ => isOpen_ball)
    (fun c _ => mem_iUnion.mpr ⟨c, mem_ball_self hδ⟩)
  let boundAt : ℝ → ℝ := fun c => Kconst * (1 + ∑ idx ∈ L₀, ‖jetMap A (Φ c H₀) idx‖)
  let B : ℝ := ∑ c ∈ centers, boundAt c
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun c _ => by
    dsimp [boundAt, Kconst]
    exact mul_nonneg (by positivity)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine ⟨B, hBnn, fun s K hs hK => ?_⟩
  have hKeq : K = Φ s H₀ := schwartzKernel_unique M hK (hΦ s H₀)
  rw [hKeq]
  have hmem := hcov hs
  simp only [mem_iUnion] at hmem
  rcases hmem with ⟨c, hcc, hsc⟩
  have hdiff : s - c ∈ ball (0 : ℝ) δ := by
    rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
  have heq : Φ s H₀ = Φ (s - c) (Φ c H₀) := by
    rw [← hΦ_comp (s - c) c H₀, sub_add_cancel]
  rw [heq]
  refine (hloc_unif (s - c) hdiff (Φ c H₀)).trans ?_
  refine Finset.single_le_sum (f := boundAt) (fun c' _ => ?_) hcc
  dsimp [boundAt, Kconst]
  exact mul_nonneg (by positivity)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem solution_main :
    ∀ (n : ℕ) (M : ClosedRiemannianManifold n)
      (D : SmoothFun M → SmoothFun M)
      (U : ℝ → L2Space M →L[ℂ] L2Space M),
      IsLinearDifferentialOperator M D →
      IsEssentiallySelfAdjoint M D →
      IsUnitaryWaveGroup M D U →
      (∀ (k : SmoothKernel M) (T : L2Space M →L[ℂ] L2Space M) (t : ℝ),
        IsSchwartzKernelOf M k T →
        ∃ K : SmoothKernel M, IsSchwartzKernelOf M K ((U t).comp T)) →
      ∀ (k : SmoothKernel M) (Tk : L2Space M →L[ℂ] L2Space M)
        (K L : ℝ → SmoothKernel M),
        IsSchwartzKernelOf M k Tk →
        (∀ t : ℝ, IsSchwartzKernelOf M (K t) ((U t).comp Tk)) →
        (∀ t : ℝ, IsAppliedClosureKernel M D ((U t).comp Tk) (L t)) →
        ∀ (t : ℝ) (x y : M.Carrier),
          HasDerivAt (fun s : ℝ => (K s).1 (x, y)) (Complex.I * (L t).1 (x, y)) t := by
  intro n M D U hD hSA hU hpres k Tk K L hTk hK hL t x y
  have : Nonempty M.Carrier := ⟨x⟩
  have hTk_eq : Tk = kernelOp M k := eq_kernelOp_of_isSchwartz M hTk
  subst hTk_eq
  let k₁ : SmoothKernel M := applyFirst M D hD k
  let k₂ : SmoothKernel M := applyFirst M D hD k₁
  have hLt : IsSchwartzKernelOf M (L t) ((U t).comp (kernelOp M k₁)) := by
    rcases hL t with ⟨TL, hTL_ker, hTL_gr⟩
    have hTL_eq : TL = (U t).comp (kernelOp M k₁) := by
      refine ContinuousLinearMap.ext fun u => ?_
      exact closureGraph_unique M hU (hTL_gr u)
        (closureGraph_unitary M hU (kernelOp_inClosureGraph M D hD hSA k u) t)
    rwa [← hTL_eq]
  obtain ⟨Ht, hHt⟩ := hpres k₂ (kernelOp M k₂) t (kernelOp_isSchwartz M k₂)
  have hHt_op : kernelOp M Ht = (U t).comp (kernelOp M k₂) :=
    (eq_kernelOp_of_isSchwartz M hHt).symm
  obtain ⟨B, hBnn, hB⟩ := uniform_supNorm_bound_on_unit M U hU.2.1 hU.2.2.2.1 hpres Ht
  have hquad : ∀ h ∈ Icc (-1 : ℝ) 1,
      ‖(K (t + h)).1 (x, y) - (K t).1 (x, y) - (h : ℂ) * (Complex.I * (L t).1 (x, y))‖ ≤
        B * |h| ^ 2 := by
    intro h hh
    have hball_le : ∀ ε : ℝ, 0 < ε →
        ‖inner ℂ (ballAvg M x ε) (U (t + h) (kernelOp M k (ballAvg M y ε))) -
          inner ℂ (ballAvg M x ε) (U t (kernelOp M k (ballAvg M y ε))) -
          (h : ℂ) * (Complex.I *
            inner ℂ (ballAvg M x ε) (U t (kernelOp M k₁ (ballAvg M y ε))))‖ ≤
          B * |h| ^ 2 := by
      intro ε hε
      refine second_order_taylor_unitary M hU (ballAvg M x ε)
        (kernelOp M k (ballAvg M y ε))
        (kernelOp M k₁ (ballAvg M y ε))
        (kernelOp M k₂ (ballAvg M y ε))
        (kernelOp_inClosureGraph M D hD hSA k _)
        (kernelOp_inClosureGraph M D hD hSA k₁ _)
        t h B hBnn fun r hr => ?_
      have hr1 : r ∈ Icc (-1 : ℝ) 1 := by
        have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        exact Set.uIcc_subset_Icc h0 hh hr
      obtain ⟨Mr, hMr⟩ := hpres Ht (kernelOp M Ht) r (kernelOp_isSchwartz M Ht)
      have hop : (U (t + r)).comp (kernelOp M k₂) = (U r).comp (kernelOp M Ht) := by
        rw [hHt_op, add_comm t r, hU.2.1 r t]; rfl
      have h1 : ‖inner ℂ (ballAvg M x ε) (U (t + r) (kernelOp M k₂ (ballAvg M y ε)))‖ ≤
          supNorm M Mr := by
        have hMr' : IsSchwartzKernelOf M Mr ((U (t + r)).comp (kernelOp M k₂)) := by
          rwa [hop]
        exact inner_ballAvg_norm_le M hMr' x y hε
      exact h1.trans (hB r Mr hr1 hMr)
    have htend : Tendsto (fun ε : ℝ =>
        ‖inner ℂ (ballAvg M x ε) ((U (t + h)).comp (kernelOp M k) (ballAvg M y ε)) -
          inner ℂ (ballAvg M x ε) ((U t).comp (kernelOp M k) (ballAvg M y ε)) -
          (h : ℂ) * (Complex.I *
            inner ℂ (ballAvg M x ε) ((U t).comp (kernelOp M k₁) (ballAvg M y ε)))‖)
        (𝓝[>] (0 : ℝ))
        (𝓝 ‖(K (t + h)).1 (x, y) - (K t).1 (x, y) -
          (h : ℂ) * (Complex.I * (L t).1 (x, y))‖) :=
      (((tendsto_inner_ballAvg M (hK (t + h)) x y).sub
        (tendsto_inner_ballAvg M (hK t) x y)).sub
        ((tendsto_inner_ballAvg M hLt x y).const_mul Complex.I |>.const_mul (h : ℂ))).norm
    exact le_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun ε hε => hball_le ε hε)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  let η : ℝ := min 1 (c / (B + 1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : h ∈ Icc (-1 : ℝ) 1 := by
    have := hh.trans_le (min_le_left _ _)
    exact abs_le.mp this.le
  have hq := hquad h hh1
  have hsm : h • (Complex.I * (L t).1 (x, y)) = (h : ℂ) * (Complex.I * (L t).1 (x, y)) :=
    Complex.real_smul
  rw [hsm, Real.norm_eq_abs]
  have hBc : B * |h| ≤ c := by
    have hlt : |h| ≤ c / (B + 1) := hh.le.trans (min_le_right _ _)
    calc B * |h|
        ≤ B * (c / (B + 1)) := mul_le_mul_of_nonneg_left hlt hBnn
      _ ≤ (B + 1) * (c / (B + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hc (by linarith)).le
      _ = c := mul_div_cancel₀ c (by linarith)
  calc ‖(K (t + h)).1 (x, y) - (K t).1 (x, y) - (h : ℂ) * (Complex.I * (L t).1 (x, y))‖
      ≤ (B * |h|) * |h| := by simpa [sq, mul_assoc] using hq
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hBc (abs_nonneg h)

end MO358002

end

theorem OMA.solution : type_of% @OMA.S_mo_358002.main :=
  MO358002.solution_main
