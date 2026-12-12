import OMAReductions.R_wp_osserman_conjecture_R2

-- Step wp-osserman-conjecture.R2.H1: hypothesis H1 of reduction wp-osserman-conjecture.R2
-- Credit: @walterreade

open Manifold Filter Topology Matrix Polynomial
open scoped Manifold ContDiff BigOperators

namespace OssermanDimTwo

open OMA.S_wp_osserman_conjecture

/-! ### Part 1: Chart metric symmetry, positivity, and smoothness -/

private lemma vec_eq_sum_single (u : Model 2) :
    u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma chartMetric_symm {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (x : Model 2) (i j : Fin 2) :
    chartMetric g p x i j = chartMetric g p x j i := by
  unfold chartMetric
  exact g.symm _ _ _

private lemma chartMetric_quad_eq {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) (x u : Model 2) :
    (∑ i, ∑ j, u i * u j * chartMetric g p x i j) =
      g.inner ((chartAt (Model 2) p).symm x)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x u)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x u) := by
  set inv := (chartAt (Model 2) p).symm
  set D := mfderiv (𝓡 2) (𝓡 2) inv x
  have hu : u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := vec_eq_sum_single u
  have hDu : D u = u 0 • D (EuclideanSpace.single 0 1) + u 1 • D (EuclideanSpace.single 1 1) := by
    let e0 : TangentSpace (𝓡 2) x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : TangentSpace (𝓡 2) x := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let w0 : TangentSpace (𝓡 2) x := u 0 • e0
    let w1 : TangentSpace (𝓡 2) x := u 1 • e1
    have hadd : D (w0 + w1) = D w0 + D w1 := map_add D w0 w1
    have hs0 : D w0 = u 0 • D e0 := map_smul D (u 0) e0
    have hs1 : D w1 = u 1 • D e1 := map_smul D (u 1) e1
    have hu' : (u : TangentSpace (𝓡 2) x) = w0 + w1 := hu
    exact (congrArg D hu').trans (hadd.trans (by rw [hs0, hs1]))
  rw [hDu, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, chartMetric, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]
  ring

private lemma mfderiv_chartAt_symm_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 2) M] [IsManifold (𝓡 2) ∞ M] (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x) := by
  set e := chartAt (Model 2) p
  have hx_src : e.symm x ∈ e.source := e.map_target hx
  have hinv_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm x :=
    ((contMDiffOn_chart_symm (I := 𝓡 2) (H := Model 2) (x := p)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableOn one_ne_zero x hx
      |>.mdifferentiableAt (e.open_target.mem_nhds hx)
  have he_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e (e.symm x) :=
    ((contMDiffOn_chart (I := 𝓡 2) (H := Model 2) (x := p)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableOn one_ne_zero (e.symm x) hx_src
      |>.mdifferentiableAt (e.open_source.mem_nhds hx_src)
  have hcomp_eq : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hmf : mfderiv (𝓡 2) (𝓡 2) (e ∘ e.symm) x =
      (mfderiv (𝓡 2) (𝓡 2) e (e.symm x)).comp (mfderiv (𝓡 2) (𝓡 2) e.symm x) :=
    mfderiv_comp x he_diff hinv_diff
  have hmf_id : mfderiv (𝓡 2) (𝓡 2) (e ∘ e.symm) x = ContinuousLinearMap.id ℝ (Model 2) := by
    rw [hcomp_eq.mfderiv_eq]
    exact mfderiv_id
  intro v w hvw
  have h1 : ((mfderiv (𝓡 2) (𝓡 2) e (e.symm x)).comp (mfderiv (𝓡 2) (𝓡 2) e.symm x)) v =
      ((mfderiv (𝓡 2) (𝓡 2) e (e.symm x)).comp (mfderiv (𝓡 2) (𝓡 2) e.symm x)) w := by
    simp only [ContinuousLinearMap.comp_apply, hvw]
  rw [← hmf, hmf_id] at h1
  change v = w at h1
  exact h1

private lemma chartMetric_pos {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) {u : Model 2} (hu : u ≠ 0) :
    0 < ∑ i, ∑ j, u i * u j * chartMetric g p x i j := by
  rw [chartMetric_quad_eq]
  apply g.pos
  intro h0
  apply hu
  have hinj := mfderiv_chartAt_symm_injective p hx
  have hzero : mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 2) p).symm x (0 : TangentSpace (𝓡 2) x) = 0 :=
    map_zero _
  exact hinj (h0.trans hzero.symm)

private lemma chartMetric_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace (Model 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric 2 M) (p : M) {x : Model 2}
    (hx : x ∈ (chartAt (Model 2) p).target) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => chartMetric g p y i j) x := by
  set e := chartAt (Model 2) p
  have hinv_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_chart_symm (I := 𝓡 2) (H := Model 2) (x := p)
  have hinv_cmd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm x :=
    (hinv_on x hx).contMDiffAt (e.open_target.mem_nhds hx)
  have htm_on : ContMDiffOn (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target)
      (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    hinv_on.contMDiffOn_tangentMapWithin (le_refl ∞) e.open_target.uniqueMDiffOn
  have hv : ∀ k : Fin 2, ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y : Model 2 =>
        Bundle.TotalSpace.mk' (Model 2) (E := TangentSpace (𝓡 2) (M := M)) (e.symm y)
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single k 1))) x := by
    intro k
    let sec : Model 2 → TangentBundle (𝓡 2) (Model 2) := fun y =>
      Bundle.TotalSpace.mk' (Model 2) (E := TangentSpace (𝓡 2) (M := Model 2)) y
        (EuclideanSpace.single k 1)
    have hsec : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ sec x := by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simpa [sec, TangentBundle.trivializationAt_apply] using
        (contMDiffAt_const (I := 𝓡 2) (I' := 𝓡 2) (n := ∞) (c := EuclideanSpace.single k (1 : ℝ)))
    have hopen_pre : IsOpen (Bundle.TotalSpace.proj ⁻¹' e.target : Set (TangentBundle (𝓡 2) (Model 2))) :=
      e.open_target.preimage (FiberBundle.continuous_proj (Model 2) (TangentSpace (𝓡 2) (M := Model 2)))
    have htm_at : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞
        (tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target) (sec x) :=
      (htm_on (sec x) hx).contMDiffAt (hopen_pre.mem_nhds hx)
    have hcomp := htm_at.comp x hsec
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    symm
    change tangentMapWithin (𝓡 2) (𝓡 2) e.symm e.target (sec y) = _
    simp only [tangentMapWithin, sec, mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffWithinAt hy)
      (((hinv_on.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableOn one_ne_zero y hy).mdifferentiableAt
        (e.open_target.mem_nhds hy))]
  have hpair : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun y : Model 2 =>
        Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (e.symm y)
          (g.inner (e.symm y)
            (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1))
            (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single j 1)))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
    · exact g.contMDiff.contMDiffAt.comp x hinv_cmd
    · exact hv i
    · exact hv j
  rw [Bundle.contMDiffAt_totalSpace] at hpair
  exact contMDiffAt_iff_contDiffAt.mp hpair.2

/-! ### Part 2: 2x2 symmetric positive-definite matrix algebra -/

private lemma posDef_diag0_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : ∀ u : Model 2, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * A i j) :
    0 < A 0 0 := by
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp [EuclideanSpace.single] at this
  have h := hpos (EuclideanSpace.single 0 1) hne
  simpa [Fin.sum_univ_two, EuclideanSpace.single] using h

private lemma posDef_diag1_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : ∀ u : Model 2, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * A i j) :
    0 < A 1 1 := by
  have hne : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 1
    simp [EuclideanSpace.single] at this
  have h := hpos (EuclideanSpace.single 1 1) hne
  simpa [Fin.sum_univ_two, EuclideanSpace.single] using h

private lemma posDef_det_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : ∀ i j, A i j = A j i)
    (hpos : ∀ u : Model 2, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * A i j) :
    0 < A.det := by
  have h11 : 0 < A 1 1 := posDef_diag1_pos hpos
  let w : Model 2 :=
    A 1 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
    A 0 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hw0 : w 0 = A 1 1 := by simp [w, EuclideanSpace.single]
  have hw1 : w 1 = -A 0 1 := by simp [w, EuclideanSpace.single]
  have hwne : w ≠ 0 := by
    intro h
    have : w 0 = 0 := by simp [h]
    linarith
  have hq := hpos w hwne
  rw [Fin.sum_univ_two] at hq
  simp only [Fin.sum_univ_two, hw0, hw1] at hq
  have h10 : A 1 0 = A 0 1 := hsymm 1 0
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  nlinarith

private lemma posDef_cauchy_schwarz {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : ∀ i j, A i j = A j i)
    (hpos : ∀ u : Model 2, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * A i j)
    {u v : Model 2} (hli : LinearIndependent ℝ (![u, v] : Fin 2 → Model 2)) :
    0 < (∑ i, ∑ j, u i * u j * A i j) * (∑ i, ∑ j, v i * v j * A i j) -
        (∑ i, ∑ j, u i * v j * A i j) ^ 2 := by
  have hu_ne : u ≠ 0 := hli.ne_zero 0
  set a := ∑ i, ∑ j, u i * u j * A i j
  set b := ∑ i, ∑ j, v i * v j * A i j
  set c := ∑ i, ∑ j, u i * v j * A i j
  have ha : 0 < a := hpos u hu_ne
  let w : Model 2 := a • v - c • u
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hlin : (-c) • (![u, v] : Fin 2 → Model 2) 0 + a • (![u, v] : Fin 2 → Model 2) 1 = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
      rw [add_comm, ← sub_eq_add_neg]
      exact hw0
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![-c, a] (by
      simpa [Fin.sum_univ_two] using hlin) 1
    simp at hcoeff
    linarith
  have hqw : 0 < ∑ i, ∑ j, w i * w j * A i j := hpos w hw_ne
  have hexp : (∑ i, ∑ j, w i * w j * A i j) = a * (a * b - c ^ 2) := by
    have h10 : A 1 0 = A 0 1 := hsymm 1 0
    simp only [a, b, c, w, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h10]
    ring
  rw [hexp] at hqw
  nlinarith

private lemma matrix_mul_inv_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0) (c b : Fin 2) :
    (∑ a : Fin 2, A c a * A⁻¹ a b) = if c = b then 1 else 0 := by
  have h : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hcb := congrFun (congrFun h c) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using hcb

private lemma matrix_inv_mul_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0) (c b : Fin 2) :
    (∑ a : Fin 2, A⁻¹ c a * A a b) = if c = b then 1 else 0 := by
  have h : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have hcb := congrFun (congrFun h c) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using hcb

/-! ### Part 3: Coordinate derivative calculus and smoothness of Christoffel symbols -/

private lemma coordDeriv_congr {f h : Model 2 → ℝ} {x : Model 2} (i : Fin 2)
    (heq : f =ᶠ[𝓝 x] h) :
    coordinateDerivative i f x = coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [heq.fderiv_eq]

private lemma coordDeriv_add {f h : Model 2 → ℝ} {x : Model 2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative i (fun y => f y + h y) x =
      coordinateDerivative i f x + coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_add hf hh, _root_.add_apply]

private lemma coordDeriv_sub {f h : Model 2 → ℝ} {x : Model 2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative i (fun y => f y - h y) x =
      coordinateDerivative i f x - coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sub hf hh, _root_.sub_apply]

private lemma coordDeriv_const_mul {f : Model 2 → ℝ} {x : Model 2} (i : Fin 2) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    coordinateDerivative i (fun y => c * f y) x = c * coordinateDerivative i f x := by
  unfold coordinateDerivative
  rw [fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

private lemma coordDeriv_mul {f h : Model 2 → ℝ} {x : Model 2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    coordinateDerivative i (fun y => f y * h y) x =
      coordinateDerivative i f x * h x + f x * coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [fderiv_fun_mul hf hh]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Model 2 → ℝ} {x : Model 2}
    (i : Fin 2) (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordinateDerivative i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, coordinateDerivative i (f a) x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum hf, _root_.sum_apply]

private lemma coordDeriv_contDiffAt {f : Model 2 → ℝ} {x : Model 2} (i : Fin 2)
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (coordinateDerivative i f) x := by
  unfold coordinateDerivative
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact hfd.clm_apply contDiffAt_const

private lemma coordDeriv_comm {f : Model 2 → ℝ} {x : Model 2} (i j : Fin 2)
    (hf : ContDiffAt ℝ ∞ f x) :
    coordinateDerivative i (coordinateDerivative j f) x =
      coordinateDerivative j (coordinateDerivative i f) x := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h11le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    have : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    rw [this]; exact h2le
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) h11le).differentiableAt one_ne_zero
  have happly : ∀ k l : Fin 2,
      coordinateDerivative k (coordinateDerivative l f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    intro k l
    unfold coordinateDerivative
    have h1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single l (1 : ℝ)) x)
    rw [h1.fderiv]
    simp
  rw [happly i j, happly j i]
  have hsymm := hf.isSymmSndFDerivAt (by simpa [minSmoothness] using h2le)
  exact hsymm.eq _ _

private lemma inv_entry_contDiffAt {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hdet : (G x).det ≠ 0) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ a b) x := by
  have hdet_smooth : ContDiffAt ℝ ∞ (fun y => (G y).det) x := by
    have : (fun y => (G y).det) = fun y => G y 0 0 * G y 1 1 - G y 0 1 * G y 1 0 := by
      ext y; exact Matrix.det_fin_two (G y)
    rw [this]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hadj_smooth : ContDiffAt ℝ ∞ (fun y => (G y).adjugate a b) x := by
    match a, b with
    | 0, 0 =>
      have : (fun y => (G y).adjugate 0 0) = fun y => G y 1 1 := by
        ext y; simp [Matrix.adjugate_fin_two]
      rw [this]; exact hG 1 1
    | 0, 1 =>
      have : (fun y => (G y).adjugate 0 1) = fun y => -G y 0 1 := by
        ext y; simp [Matrix.adjugate_fin_two]
      rw [this]; exact (hG 0 1).neg
    | 1, 0 =>
      have : (fun y => (G y).adjugate 1 0) = fun y => -G y 1 0 := by
        ext y; simp [Matrix.adjugate_fin_two]
      rw [this]; exact (hG 1 0).neg
    | 1, 1 =>
      have : (fun y => (G y).adjugate 1 1) = fun y => G y 0 0 := by
        ext y; simp [Matrix.adjugate_fin_two]
      rw [this]; exact hG 0 0
  have heq : (fun y => (G y)⁻¹ a b) = fun y => ((G y).det)⁻¹ * (G y).adjugate a b := by
    ext y
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet_smooth.inv hdet).mul hadj_smooth

private lemma christoffel_contDiffAt {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hdet : (G x).det ≠ 0) (a i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => christoffel G y a i j) x := by
  unfold christoffel
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro b _
  apply ContDiffAt.mul (inv_entry_contDiffAt hG hdet a b)
  exact ((coordDeriv_contDiffAt i (hG j b)).add (coordDeriv_contDiffAt j (hG i b))).sub
    (coordDeriv_contDiffAt b (hG i j))

/-! ### Part 4: Lowered Christoffel symbols, metric compatibility, and curvature symmetries -/

private noncomputable def christoffelLower (G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Model 2) (c i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (coordinateDerivative i (fun y => G y j c) x +
    coordinateDerivative j (fun y => G y i c) x -
    coordinateDerivative c (fun y => G y i j) x)

private lemma christoffel_symm {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hsymm : ∀ y i j, G y i j = G y j i) (a i j : Fin 2) :
    christoffel G x a i j = christoffel G x a j i := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  have hfun : (fun y => G y i j) = (fun y => G y j i) := funext fun y => hsymm y i j
  rw [hfun]
  ring

private lemma sum_G_christoffel {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hdet : (G x).det ≠ 0) (c i j : Fin 2) :
    (∑ a : Fin 2, G x c a * christoffel G x a i j) = christoffelLower G x c i j := by
  unfold christoffel christoffelLower
  let t : Fin 2 → ℝ := fun b =>
    coordinateDerivative i (fun y => G y j b) x +
    coordinateDerivative j (fun y => G y i b) x -
    coordinateDerivative b (fun y => G y i j) x
  calc
    ∑ a : Fin 2, G x c a * ((1 / 2 : ℝ) * ∑ b : Fin 2, (G x)⁻¹ a b * t b)
        = (1 / 2 : ℝ) * ∑ b : Fin 2, (∑ a : Fin 2, G x c a * (G x)⁻¹ a b) * t b := by
            simp only [Fin.sum_univ_two]; ring
    _ = (1 / 2 : ℝ) * ∑ b : Fin 2, (if c = b then 1 else 0) * t b := by
            congr 1; apply Finset.sum_congr rfl; intro b _; rw [matrix_mul_inv_entry hdet c b]
    _ = (1 / 2 : ℝ) * t c := by simp

private lemma metric_compat_lower {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hsymm : ∀ y i j, G y i j = G y j i) (l b k : Fin 2) :
    christoffelLower G x k l b + christoffelLower G x b l k =
      coordinateDerivative l (fun y => G y b k) x := by
  unfold christoffelLower
  have h1 : (fun y => G y b k) = (fun y => G y k b) := funext fun y => hsymm y b k
  have h2 : (fun y => G y l k) = (fun y => G y k l) := funext fun y => hsymm y l k
  have h3 : (fun y => G y l b) = (fun y => G y b l) := funext fun y => hsymm y l b
  rw [h1, h2, h3]
  ring

private lemma metric_compat {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Model 2}
    (hsymm : ∀ y i j, G y i j = G y j i) (hdet : (G x).det ≠ 0) (l b k : Fin 2) :
    coordinateDerivative l (fun y => G y b k) x =
      ∑ a : Fin 2, (christoffel G x a l b * G x a k + christoffel G x a l k * G x b a) := by
  rw [← metric_compat_lower hsymm l b k, ← sum_G_christoffel hdet k l b,
    ← sum_G_christoffel hdet b l k, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [hsymm x k a]
  ring

private noncomputable def loweredCurvature (G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Model 2) (b i j k : Fin 2) : ℝ :=
  ∑ a : Fin 2, G x b a * curvature G x a i j k

private lemma curvature_antisymm_ij (G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Model 2) (a i j k : Fin 2) :
    curvature G x a i j k = -curvature G x a j i k := by
  unfold curvature
  simp only [Fin.sum_univ_two]
  ring

private lemma loweredCurvature_antisymm_ij (G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Model 2) (b i j k : Fin 2) :
    loweredCurvature G x b i j k = -loweredCurvature G x b j i k := by
  unfold loweredCurvature
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [curvature_antisymm_ij, mul_neg]

private lemma loweredCurvature_eq {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set (Model 2)}
    (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U) (b i j k : Fin 2) :
    loweredCurvature G x b i j k =
      coordinateDerivative i (fun y => christoffelLower G y b j k) x -
      coordinateDerivative j (fun y => christoffelLower G y b i k) x -
      ∑ a : Fin 2, christoffelLower G x a i b * christoffel G x a j k +
      ∑ a : Fin 2, christoffelLower G x a j b * christoffel G x a i k := by
  have hprod : ∀ p q : Fin 2,
      coordinateDerivative p (fun y => christoffelLower G y b q k) x =
        ∑ a : Fin 2, (coordinateDerivative p (fun y => G y b a) x * christoffel G x a q k +
          G x b a * coordinateDerivative p (fun y => christoffel G y a q k) x) := by
    intro p q
    have heq : (fun y => christoffelLower G y b q k) =ᶠ[𝓝 x]
        fun y => ∑ a : Fin 2, G y b a * christoffel G y a q k := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (sum_G_christoffel (hdet y hy) b q k).symm
    rw [coordDeriv_congr p heq]
    rw [coordDeriv_sum Finset.univ p (fun a _ =>
      ((hG x hx b a).differentiableAt (by simp)).fun_mul
        ((christoffel_contDiffAt (hG x hx) (hdet x hx) a q k).differentiableAt (by simp)))]
    apply Finset.sum_congr rfl
    intro a _
    exact coordDeriv_mul p ((hG x hx b a).differentiableAt (by simp))
      ((christoffel_contDiffAt (hG x hx) (hdet x hx) a q k).differentiableAt (by simp))
  have hpi := hprod i j
  have hpj := hprod j i
  have hci : ∀ a : Fin 2, coordinateDerivative i (fun y => G y b a) x =
      christoffelLower G x a i b + christoffelLower G x b i a := fun a =>
    (metric_compat_lower hsymm i b a).symm
  have hcj : ∀ a : Fin 2, coordinateDerivative j (fun y => G y b a) x =
      christoffelLower G x a j b + christoffelLower G x b j a := fun a =>
    (metric_compat_lower hsymm j b a).symm
  have hgi : ∀ c : Fin 2, ∑ a : Fin 2, G x b a * christoffel G x a i c =
      christoffelLower G x b i c := fun c => sum_G_christoffel (hdet x hx) b i c
  have hgj : ∀ c : Fin 2, ∑ a : Fin 2, G x b a * christoffel G x a j c =
      christoffelLower G x b j c := fun c => sum_G_christoffel (hdet x hx) b j c
  have hquad :
      (∑ a : Fin 2, G x b a * ∑ c : Fin 2, (christoffel G x a i c * christoffel G x c j k -
          christoffel G x a j c * christoffel G x c i k)) =
      (∑ c : Fin 2, christoffelLower G x b i c * christoffel G x c j k) -
      (∑ c : Fin 2, christoffelLower G x b j c * christoffel G x c i k) := by
    have h0 := hgi 0; have h1 := hgi 1; have k0 := hgj 0; have k1 := hgj 1
    simp only [Fin.sum_univ_two] at h0 h1 k0 k1 ⊢
    linear_combination christoffel G x 0 j k * h0 + christoffel G x 1 j k * h1 -
      christoffel G x 0 i k * k0 - christoffel G x 1 i k * k1
  unfold loweredCurvature curvature
  have hsplit :
      (∑ a : Fin 2, G x b a *
        (coordinateDerivative i (fun y => christoffel G y a j k) x -
         coordinateDerivative j (fun y => christoffel G y a i k) x +
         ∑ c : Fin 2, (christoffel G x a i c * christoffel G x c j k -
           christoffel G x a j c * christoffel G x c i k))) =
      (∑ a : Fin 2, G x b a * coordinateDerivative i (fun y => christoffel G y a j k) x) -
      (∑ a : Fin 2, G x b a * coordinateDerivative j (fun y => christoffel G y a i k) x) +
      (∑ a : Fin 2, G x b a * ∑ c : Fin 2, (christoffel G x a i c * christoffel G x c j k -
        christoffel G x a j c * christoffel G x c i k)) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hsplit, hquad]
  simp only [hci, hcj, Fin.sum_univ_two] at hpi hpj ⊢
  linarith

private lemma loweredCurvature_antisymm_bk {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (Model 2)} (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U) (b i j k : Fin 2) :
    loweredCurvature G x b i j k + loweredCurvature G x k i j b = 0 := by
  rw [loweredCurvature_eq hU hsymm hG hdet hx b i j k,
      loweredCurvature_eq hU hsymm hG hdet hx k i j b]
  have hcl_smooth : ∀ c p q : Fin 2,
      DifferentiableAt ℝ (fun y => christoffelLower G y c p q) x := by
    intro c p q
    unfold christoffelLower
    apply DifferentiableAt.const_mul
    exact (((coordDeriv_contDiffAt p (hG x hx q c)).add
      (coordDeriv_contDiffAt q (hG x hx p c))).sub
      (coordDeriv_contDiffAt c (hG x hx p q))).differentiableAt (by simp)
  have hd_i :
      coordinateDerivative i (fun y => christoffelLower G y b j k) x +
      coordinateDerivative i (fun y => christoffelLower G y k j b) x =
      coordinateDerivative i (coordinateDerivative j (fun y => G y b k)) x := by
    rw [← coordDeriv_add i (hcl_smooth b j k) (hcl_smooth k j b)]
    congr 1; funext y
    exact (add_comm _ _).trans (metric_compat_lower hsymm j b k)
  have hd_j :
      coordinateDerivative j (fun y => christoffelLower G y b i k) x +
      coordinateDerivative j (fun y => christoffelLower G y k i b) x =
      coordinateDerivative j (coordinateDerivative i (fun y => G y b k)) x := by
    rw [← coordDeriv_add j (hcl_smooth b i k) (hcl_smooth k i b)]
    congr 1; funext y
    exact (add_comm _ _).trans (metric_compat_lower hsymm i b k)
  have hcomm :
      coordinateDerivative i (coordinateDerivative j (fun y => G y b k)) x =
      coordinateDerivative j (coordinateDerivative i (fun y => G y b k)) x :=
    coordDeriv_comm i j (hG x hx b k)
  have hquad_sym : ∀ p q : Fin 2,
      (∑ a : Fin 2, christoffelLower G x a p b * christoffel G x a q k) =
      (∑ a : Fin 2, christoffelLower G x a q k * christoffel G x a p b) := by
    intro p q
    have hl1 : ∀ a : Fin 2, christoffelLower G x a p b = ∑ c : Fin 2, G x a c * christoffel G x c p b :=
      fun a => (sum_G_christoffel (hdet x hx) a p b).symm
    have hl2 : ∀ a : Fin 2, christoffelLower G x a q k = ∑ c : Fin 2, G x a c * christoffel G x c q k :=
      fun a => (sum_G_christoffel (hdet x hx) a q k).symm
    simp only [hl1, hl2, Fin.sum_univ_two]
    rw [hsymm x 1 0]
    ring
  have hq1 := hquad_sym i j
  have hq2 := hquad_sym j i
  have hcs1 : ∀ a : Fin 2, christoffel G x a j k = christoffel G x a k j :=
    fun a => christoffel_symm hsymm a j k
  have hcs2 : ∀ a : Fin 2, christoffel G x a i k = christoffel G x a k i :=
    fun a => christoffel_symm hsymm a i k
  have hquad_cross1 :
      (∑ a : Fin 2, christoffelLower G x a i b * christoffel G x a j k) =
      (∑ a : Fin 2, christoffelLower G x a j k * christoffel G x a i b) := hq1
  have hquad_cross2 :
      (∑ a : Fin 2, christoffelLower G x a j b * christoffel G x a i k) =
      (∑ a : Fin 2, christoffelLower G x a i k * christoffel G x a j b) := hq2
  linarith

/-! ### Part 5: Dimension-2 algebraic curvature formula and Jacobi charpoly -/

private noncomputable def gaussCurv (G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Model 2) : ℝ :=
  loweredCurvature G x 0 1 0 1 / (G x).det

private lemma dim2_loweredCurvature {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (Model 2)} (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U) (b i j k : Fin 2) :
    loweredCurvature G x b i j k =
      gaussCurv G x * (G x b j * G x i k - G x b i * G x j k) := by
  have hdetx : (G x).det ≠ 0 := hdet x hx
  have hdet_eq : (G x).det = G x 0 0 * G x 1 1 - G x 0 1 * G x 1 0 := Matrix.det_fin_two (G x)
  have h10 : G x 1 0 = G x 0 1 := hsymm x 1 0
  have hij : ∀ p q r s : Fin 2, loweredCurvature G x p q r s = -loweredCurvature G x p r q s :=
    fun p q r s => loweredCurvature_antisymm_ij G x p q r s
  have hbk : ∀ p q r s : Fin 2, loweredCurvature G x p q r s + loweredCurvature G x s q r p = 0 :=
    fun p q r s => loweredCurvature_antisymm_bk hU hsymm hG hdet hx p q r s
  have hij_eq : ∀ p q s : Fin 2, loweredCurvature G x p q q s = 0 := by
    intro p q s; have := hij p q q s; linarith
  have hbk_eq : ∀ p q r : Fin 2, loweredCurvature G x p q r p = 0 := by
    intro p q r; have := hbk p q r p; linarith
  have hK : gaussCurv G x * (G x 0 0 * G x 1 1 - G x 0 1 * G x 0 1) =
      loweredCurvature G x 0 1 0 1 := by
    unfold gaussCurv
    rw [hdet_eq, h10]
    exact div_mul_cancel₀ _ (by rwa [hdet_eq, h10] at hdetx)
  match b, i, j, k with
  | 0, 0, 0, 0 => rw [hij_eq]; ring
  | 0, 0, 0, 1 => rw [hij_eq]; ring
  | 0, 0, 1, 0 => rw [hbk_eq, h10]; ring
  | 0, 0, 1, 1 =>
    have h := hij 0 0 1 1
    have hmul : gaussCurv G x * (G x 0 1 * G x 0 1 - G x 0 0 * G x 1 1) =
        -(gaussCurv G x * (G x 0 0 * G x 1 1 - G x 0 1 * G x 0 1)) := by ring
    linarith
  | 0, 1, 0, 0 => rw [hbk_eq, h10]; ring
  | 0, 1, 0, 1 => exact hK.symm
  | 0, 1, 1, 0 => rw [hij_eq]; ring
  | 0, 1, 1, 1 => rw [hij_eq]; ring
  | 1, 0, 0, 0 => rw [hij_eq]; ring
  | 1, 0, 0, 1 => rw [hij_eq]; ring
  | 1, 0, 1, 0 =>
    have h1 := hij 1 0 1 0
    have h2 := hbk 0 1 0 1
    have hmul : gaussCurv G x * (G x 1 1 * G x 0 0 - G x 1 0 * G x 1 0) =
        gaussCurv G x * (G x 0 0 * G x 1 1 - G x 0 1 * G x 0 1) := by rw [h10]; ring
    linarith
  | 1, 0, 1, 1 => rw [hbk_eq, h10]; ring
  | 1, 1, 0, 0 =>
    have h2 := hbk 0 1 0 1
    have hmul : gaussCurv G x * (G x 1 0 * G x 1 0 - G x 1 1 * G x 0 0) =
        -(gaussCurv G x * (G x 0 0 * G x 1 1 - G x 0 1 * G x 0 1)) := by rw [h10]; ring
    linarith
  | 1, 1, 0, 1 => rw [hbk_eq, h10]; ring
  | 1, 1, 1, 0 => rw [hij_eq]; ring
  | 1, 1, 1, 1 => rw [hij_eq]; ring

private lemma dim2_curvature {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (Model 2)} (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U) (a i j k : Fin 2) :
    curvature G x a i j k =
      gaussCurv G x * ((if a = j then (1 : ℝ) else 0) * G x i k -
        (if a = i then (1 : ℝ) else 0) * G x j k) := by
  have hraise : curvature G x a i j k = ∑ b : Fin 2, (G x)⁻¹ a b * loweredCurvature G x b i j k := by
    unfold loweredCurvature
    calc
      curvature G x a i j k
          = ∑ c : Fin 2, (if a = c then (1 : ℝ) else 0) * curvature G x c i j k := by simp
      _ = ∑ c : Fin 2, (∑ b : Fin 2, (G x)⁻¹ a b * G x b c) * curvature G x c i j k := by
            apply Finset.sum_congr rfl; intro c _; rw [matrix_inv_mul_entry (hdet x hx) a c]
      _ = ∑ b : Fin 2, (G x)⁻¹ a b * ∑ c : Fin 2, G x b c * curvature G x c i j k := by
            simp only [Fin.sum_univ_two]; ring
  rw [hraise]
  simp_rw [dim2_loweredCurvature hU hsymm hG hdet hx]
  have hj := matrix_inv_mul_entry (hdet x hx) a j
  have hi := matrix_inv_mul_entry (hdet x hx) a i
  simp only [Fin.sum_univ_two] at hj hi ⊢
  linear_combination gaussCurv G x * G x i k * hj - gaussCurv G x * G x j k * hi

private lemma charpoly_fin_two_coeff_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly.coeff 1 = -(M 0 0 + M 1 1) := by
  rw [Matrix.charpoly_fin_two]
  simp [Polynomial.coeff_C, Matrix.trace, Fin.sum_univ_two]

private lemma jacobi_charpoly_coeff_one {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (Model 2)} (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U)
    {u : Model 2} (hu : (∑ i, ∑ j, u i * u j * G x i j) = 1) :
    (jacobi G x u).charpoly.coeff 1 = gaussCurv G x := by
  rw [charpoly_fin_two_coeff_one]
  unfold jacobi
  simp_rw [dim2_curvature hU hsymm hG hdet hx]
  have h10 : G x 1 0 = G x 0 1 := hsymm x 1 0
  simp only [Fin.sum_univ_two] at hu ⊢
  simp only [↓reduceIte, zero_ne_one, one_ne_zero]
  rw [h10] at hu ⊢
  linear_combination gaussCurv G x * hu

/-! ### Part 6: Parallel curvature and strict sectional curvature sign -/

private lemma covariantCurvature_zero_of_const_gaussCurv
    {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ} {U : Set (Model 2)}
    (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) (c : ℝ)
    (hconst : ∀ y ∈ U, gaussCurv G y = c) {x : Model 2} (hx : x ∈ U)
    (a l i j k : Fin 2) :
    covariantCurvature G x a l i j k = 0 := by
  have hR_near : (fun y => curvature G y a i j k) =ᶠ[𝓝 x]
      fun y => c * ((if a = j then (1 : ℝ) else 0) * G y i k -
        (if a = i then (1 : ℝ) else 0) * G y j k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [dim2_curvature hU hsymm hG hdet hy a i j k, hconst y hy]
  have hderiv :
      coordinateDerivative l (fun y => curvature G y a i j k) x =
        c * ((if a = j then (1 : ℝ) else 0) * coordinateDerivative l (fun y => G y i k) x -
          (if a = i then (1 : ℝ) else 0) * coordinateDerivative l (fun y => G y j k) x) := by
    have hd1 : DifferentiableAt ℝ (fun y => (if a = j then (1 : ℝ) else 0) * G y i k) x :=
      ((hG x hx i k).differentiableAt (by simp)).const_mul _
    have hd2 : DifferentiableAt ℝ (fun y => (if a = i then (1 : ℝ) else 0) * G y j k) x :=
      ((hG x hx j k).differentiableAt (by simp)).const_mul _
    rw [coordDeriv_congr l hR_near, coordDeriv_const_mul l c (hd1.fun_sub hd2),
      coordDeriv_sub l hd1 hd2,
      coordDeriv_const_mul l _ ((hG x hx i k).differentiableAt (by simp)),
      coordDeriv_const_mul l _ ((hG x hx j k).differentiableAt (by simp))]
  have hR_at : ∀ a' i' j' k' : Fin 2,
      curvature G x a' i' j' k' =
        c * ((if a' = j' then (1 : ℝ) else 0) * G x i' k' -
          (if a' = i' then (1 : ℝ) else 0) * G x j' k') := by
    intro a' i' j' k'
    rw [dim2_curvature hU hsymm hG hdet hx a' i' j' k', hconst x hx]
  have hmc_ik := metric_compat hsymm (hdet x hx) l i k
  have hmc_jk := metric_compat hsymm (hdet x hx) l j k
  unfold covariantCurvature
  rw [hderiv]
  simp_rw [hR_at]
  rw [hmc_ik, hmc_jk]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      mul_zero, zero_mul, one_mul, sub_zero, zero_sub] <;> ring

private lemma sectionalNumerator_eq {G : Model 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (Model 2)} (hU : IsOpen U) (hsymm : ∀ y i j, G y i j = G y j i)
    (hG : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) {x : Model 2} (hx : x ∈ U) (u v : Model 2) :
    sectionalNumerator G x u v =
      -(gaussCurv G x) *
        ((∑ i, ∑ j, u i * u j * G x i j) * (∑ i, ∑ j, v i * v j * G x i j) -
          (∑ i, ∑ j, u i * v j * G x i j) ^ 2) := by
  have h1 : sectionalNumerator G x u v =
      ∑ i, ∑ j, ∑ k, ∑ b, u i * v j * v k * u b * loweredCurvature G x b i j k := by
    unfold sectionalNumerator loweredCurvature
    have hswap : ∀ i j k b : Fin 2,
        (∑ a : Fin 2, u i * v j * v k * u b * G x a b * curvature G x a i j k) =
          u i * v j * v k * u b * ∑ a : Fin 2, G x b a * curvature G x a i j k := by
      intro i j k b
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hsymm x a b]
      ring
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => u _ * v _ * v _ * u b * G x a b * curvature G x a _ _ _)]
    simp_rw [hswap]
  rw [h1]
  simp_rw [dim2_loweredCurvature hU hsymm hG hdet hx]
  have h10 : G x 1 0 = G x 0 1 := hsymm x 1 0
  simp only [Fin.sum_univ_two]
  rw [h10]
  ring

end OssermanDimTwo

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2.H1 := by
  intro M _ _ _ _ _ _ g ⟨P, hP⟩
  set c : ℝ := P.coeff 1
  have hchart_props : ∀ p : M,
      IsOpen (chartAt (OMA.S_wp_osserman_conjecture.Model 2) p).target ∧
      (∀ y i j, OMA.S_wp_osserman_conjecture.chartMetric g p y i j =
        OMA.S_wp_osserman_conjecture.chartMetric g p y j i) ∧
      (∀ y ∈ (chartAt (OMA.S_wp_osserman_conjecture.Model 2) p).target,
        ∀ i j, ContDiffAt ℝ ∞ (fun z => OMA.S_wp_osserman_conjecture.chartMetric g p z i j) y) ∧
      (∀ y ∈ (chartAt (OMA.S_wp_osserman_conjecture.Model 2) p).target,
        (OMA.S_wp_osserman_conjecture.chartMetric g p y).det ≠ 0) := by
    intro p
    refine ⟨(chartAt _ p).open_target, fun y i j => OssermanDimTwo.chartMetric_symm g p y i j,
      fun y hy i j => OssermanDimTwo.chartMetric_contDiffAt g p hy i j, ?_⟩
    intro y hy
    exact (OssermanDimTwo.posDef_det_pos (OssermanDimTwo.chartMetric_symm g p y)
      (fun u hu => OssermanDimTwo.chartMetric_pos g p hy hu)).ne'
  have hK_const : ∀ p : M, ∀ x ∈ (chartAt (OMA.S_wp_osserman_conjecture.Model 2) p).target,
      OssermanDimTwo.gaussCurv (OMA.S_wp_osserman_conjecture.chartMetric g p) x = c := by
    intro p x hx
    obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
    have h00 : 0 < OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0 :=
      OssermanDimTwo.posDef_diag0_pos (fun u hu => OssermanDimTwo.chartMetric_pos g p hx hu)
    let u : OMA.S_wp_osserman_conjecture.Model 2 :=
      (Real.sqrt (OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0))⁻¹ •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hu : (∑ i, ∑ j, u i * u j * OMA.S_wp_osserman_conjecture.chartMetric g p x i j) = 1 := by
      simp only [u, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply, ↓reduceIte, one_ne_zero,
        mul_zero, zero_mul, mul_one, add_zero]
      have hsq : Real.sqrt (OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0) *
          Real.sqrt (OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0) =
          OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0 := Real.mul_self_sqrt h00.le
      have hne : Real.sqrt (OMA.S_wp_osserman_conjecture.chartMetric g p x 0 0) ≠ 0 :=
        (Real.sqrt_pos.mpr h00).ne'
      field_simp [hne]
      linarith
    have hcp := hP p x hx u hu
    have hcoeff := OssermanDimTwo.jacobi_charpoly_coeff_one hU hsymm hG hdet hx hu
    rw [hcp] at hcoeff
    exact hcoeff.symm
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · right
    refine ⟨?_, Or.inl ?_⟩
    · intro p x hx a l i j k
      obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
      exact OssermanDimTwo.covariantCurvature_zero_of_const_gaussCurv
        hU hsymm hG hdet c (hK_const p) hx a l i j k
    · intro p x hx u v hli
      obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
      rw [OssermanDimTwo.sectionalNumerator_eq hU hsymm hG hdet hx u v, hK_const p x hx]
      have hcs := OssermanDimTwo.posDef_cauchy_schwarz
        (OssermanDimTwo.chartMetric_symm g p x)
        (fun w hw => OssermanDimTwo.chartMetric_pos g p hx hw) hli
      nlinarith
  · left
    intro p x hx a i j k
    obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
    rw [OssermanDimTwo.dim2_curvature hU hsymm hG hdet hx a i j k, hK_const p x hx, hc_zero, zero_mul]
  · right
    refine ⟨?_, Or.inr ?_⟩
    · intro p x hx a l i j k
      obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
      exact OssermanDimTwo.covariantCurvature_zero_of_const_gaussCurv
        hU hsymm hG hdet c (hK_const p) hx a l i j k
    · intro p x hx u v hli
      obtain ⟨hU, hsymm, hG, hdet⟩ := hchart_props p
      rw [OssermanDimTwo.sectionalNumerator_eq hU hsymm hG hdet hx u v, hK_const p x hx]
      have hcs := OssermanDimTwo.posDef_cauchy_schwarz
        (OssermanDimTwo.chartMetric_symm g p x)
        (fun w hw => OssermanDimTwo.chartMetric_pos g p hx hw) hli
      nlinarith
