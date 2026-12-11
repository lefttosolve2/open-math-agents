import OMAStatements.S_mo_250354
import Mathlib

namespace ProofWork
open OMA.S_mo_250354

/-! ### Part A: Helpers, Smoothness, and Derivative of `Ring.inverse` on `EndVec d` -/

private lemma top_succ_le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_refl (⊤ : ℕ∞))

private lemma two_le_top_smooth : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

private lemma one_le_top_smooth : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private noncomputable def coordCLM {d : ℕ} (j : Fin d) : Vec d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j

private lemma coordCLM_apply {d : ℕ} (j : Fin d) (v : Vec d) : coordCLM j v = v j := rfl

private noncomputable def elemEnd {d : ℕ} (i j : Fin d) : EndVec d :=
  ((LinearMap.proj j).smulRight (Pi.single i (1 : ℝ))).toContinuousLinearMap

private lemma elemEnd_apply {d : ℕ} (i j : Fin d) (v : Vec d) (k : Fin d) :
    elemEnd i j v k = if k = i then v j else 0 := by
  simp [elemEnd, Pi.single_apply, eq_comm]

private noncomputable def endToMat {d : ℕ} (A : EndVec d) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' A.toLinearMap

private noncomputable def matToEnd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : EndVec d :=
  ∑ i : Fin d, ∑ j : Fin d, M i j • elemEnd i j

private lemma matToEnd_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) (k : Fin d) :
    matToEnd M v k = (M.mulVec v) k := by
  simp [matToEnd, elemEnd_apply, Matrix.mulVec, dotProduct]

private lemma endToMat_apply {d : ℕ} (A : EndVec d) (i j : Fin d) :
    endToMat A i j = A (Pi.single j 1) i := rfl

private lemma matToEnd_endToMat {d : ℕ} (A : EndVec d) : matToEnd (endToMat A) = A := by
  ext v k
  rw [matToEnd_apply]
  exact congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap v) k

private lemma matToEnd_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    matToEnd (M * N) = matToEnd M * matToEnd N := by
  ext v k
  change matToEnd (M * N) v k = matToEnd M (matToEnd N v) k
  rw [matToEnd_apply, matToEnd_apply]
  have hv : matToEnd N v = N.mulVec v := funext fun j => matToEnd_apply N v j
  rw [hv, Matrix.mulVec_mulVec]

private lemma matToEnd_one {d : ℕ} : matToEnd (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext v k
  rw [matToEnd_apply, Matrix.one_mulVec]
  rfl

private lemma endToMat_mul {d : ℕ} (A B : EndVec d) :
    endToMat (A * B) = endToMat A * endToMat B :=
  LinearMap.toMatrix'_comp A.toLinearMap B.toLinearMap

private lemma endToMat_one {d : ℕ} : endToMat (1 : EndVec d) = 1 :=
  LinearMap.toMatrix'_id

private lemma isUnit_endVec_iff_det_ne_zero {d : ℕ} (A : EndVec d) :
    IsUnit A ↔ (endToMat A).det ≠ 0 := by
  constructor
  · rintro ⟨⟨A, A', h1, _⟩, rfl⟩
    have hm : endToMat A * endToMat A' = 1 := by
      rw [← endToMat_mul, h1, endToMat_one]
    have hd : (endToMat A).det * (endToMat A').det = 1 := by
      rw [← Matrix.det_mul, hm, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  · intro hdet
    have hu : IsUnit (endToMat A).det := isUnit_iff_ne_zero.mpr hdet
    set M := endToMat A
    refine ⟨⟨A, matToEnd M⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← matToEnd_endToMat A, show endToMat A = M from rfl, ← matToEnd_mul,
        Matrix.mul_nonsing_inv M hu, matToEnd_one]
    · rw [← matToEnd_endToMat A, show endToMat A = M from rfl, ← matToEnd_mul,
        Matrix.nonsing_inv_mul M hu, matToEnd_one]

private lemma ring_inverse_eq_matToEnd_inv {d : ℕ} (A : EndVec d) (hA : IsUnit A) :
    Ring.inverse A = matToEnd (endToMat A)⁻¹ := by
  set M := endToMat A
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((isUnit_endVec_iff_det_ne_zero A).mp hA)
  have hmul : A * matToEnd M⁻¹ = 1 := by
    rw [← matToEnd_endToMat A, show endToMat A = M from rfl, ← matToEnd_mul,
      Matrix.mul_nonsing_inv M hdet, matToEnd_one]
  calc Ring.inverse A = Ring.inverse A * 1 := (mul_one _).symm
    _ = Ring.inverse A * (A * matToEnd M⁻¹) := by rw [hmul]
    _ = (Ring.inverse A * A) * matToEnd M⁻¹ := (mul_assoc _ _ _).symm
    _ = 1 * matToEnd M⁻¹ := by rw [Ring.inverse_mul_cancel A hA]
    _ = matToEnd M⁻¹ := one_mul _

private lemma endVec_mul_apply {d : ℕ} (A B : EndVec d) (v : Vec d) :
    (A * B) v = A (B v) := rfl

private lemma endVec_cancel_left {d : ℕ} {A : EndVec d} (hA : IsUnit A) (v : Vec d) :
    Ring.inverse A (A v) = v := by
  rw [← endVec_mul_apply, Ring.inverse_mul_cancel A hA]; rfl

private lemma endVec_cancel_right {d : ℕ} {A : EndVec d} (hA : IsUnit A) (v : Vec d) :
    A (Ring.inverse A v) = v := by
  rw [← endVec_mul_apply, Ring.mul_inverse_cancel A hA]; rfl

private lemma contDiffAt_finset_prod {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → E → ℝ} {y₀ : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) y₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∏ i ∈ s, f i y) y₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const (c := (1 : ℝ))
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) =
        fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_entry {d : ℕ} {B : Vec d → EndVec d} {y₀ : Vec d}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B y₀) (i j : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => endToMat (B y) i j) y₀ := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => B y (Pi.single j (1 : ℝ))) y₀ :=
    hB.clm_apply contDiffAt_const
  exact (contDiffAt_pi.mp h1) i

private lemma contDiffAt_det {d : ℕ} {M : Vec d → Matrix (Fin d) (Fin d) ℝ} {y₀ : Vec d}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => M y i j) y₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (M y).det) y₀ := by
  have h : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M y (σ i) i := by
    funext y
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  exact contDiffAt_finset_prod Finset.univ fun i _ => hM (σ i) i

private lemma contDiffAt_adjugate_entry {d : ℕ} {M : Vec d → Matrix (Fin d) (Fin d) ℝ} {y₀ : Vec d}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => M y i j) y₀) (i j : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (M y).adjugate i j) y₀ := by
  have h : (fun y => (M y).adjugate i j) =
      fun y => (Matrix.updateRow (M y) j (Pi.single i (1 : ℝ))).det := by
    funext y
    exact Matrix.adjugate_apply (M y) i j
  rw [h]
  refine contDiffAt_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simp [Matrix.updateRow_self, contDiffAt_const]
  · simp [Matrix.updateRow_ne ha, hM a b]

private lemma contDiffAt_ring_inverse_endVec {d : ℕ} {B : Vec d → EndVec d} {y₀ : Vec d}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B y₀) (hu : IsUnit (B y₀)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Ring.inverse (B y)) y₀ := by
  have hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => endToMat (B y) i j) y₀ :=
    contDiffAt_entry hB
  have hdet : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (endToMat (B y)).det) y₀ :=
    contDiffAt_det hM
  have hdet0 : (endToMat (B y₀)).det ≠ 0 :=
    (isUnit_endVec_iff_det_ne_zero (B y₀)).mp hu
  have hev : ∀ᶠ y in nhds y₀, (endToMat (B y)).det ≠ 0 :=
    hdet.continuousAt.eventually_ne hdet0
  have hinv_smooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => matToEnd ((endToMat (B y)).det⁻¹ • (endToMat (B y)).adjugate)) y₀ := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    have hc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => (endToMat (B y)).det⁻¹ * (endToMat (B y)).adjugate i j) y₀ :=
      (hdet.inv hdet0).mul (contDiffAt_adjugate_entry hM i j)
    exact hc.smul (contDiffAt_const (c := elemEnd i j))
  refine hinv_smooth.congr_of_eventuallyEq (hev.mono fun y hy => ?_)
  dsimp only
  have huy : IsUnit (B y) := (isUnit_endVec_iff_det_ne_zero (B y)).mpr hy
  rw [ring_inverse_eq_matToEnd_inv (B y) huy, Matrix.inv_def, Ring.inverse_eq_inv']

private lemma contDiffOn_ring_inverse_endVec {d : ℕ} {B : Vec d → EndVec d} {U : Set (Vec d)}
    (hU : IsOpen U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hu : ∀ y ∈ U, IsUnit (B y)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Ring.inverse (B y)) U := fun y hy =>
  (contDiffAt_ring_inverse_endVec (hB.contDiffAt (hU.mem_nhds hy)) (hu y hy)).contDiffWithinAt

/-- Product rule for `EndVec d` multiplication (composition of continuous linear maps). -/
private lemma hasFDerivAt_endVec_mul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EndVec d} {f' g' : E →L[ℝ] EndVec d} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z => f z * g z)
      ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d) (f x)).comp g' +
        ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).flip (g x)).comp f') x := by
  exact hf.clm_comp hg

private lemma fderiv_endVec_mul_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EndVec d} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (u : E) :
    fderiv ℝ (fun z => f z * g z) x u = f x * fderiv ℝ g x u + fderiv ℝ f x u * g x := by
  rw [(hasFDerivAt_endVec_mul hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  rfl

private lemma fderiv_ring_inverse_endVec {d : ℕ} {B : Vec d → EndVec d} {y₀ : Vec d}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B y₀) (hu : IsUnit (B y₀)) (u : Vec d) :
    fderiv ℝ (fun y => Ring.inverse (B y)) y₀ u =
      -(Ring.inverse (B y₀) * fderiv ℝ B y₀ u * Ring.inverse (B y₀)) := by
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Ring.inverse (B y)) y₀ :=
    contDiffAt_ring_inverse_endVec hB hu
  have hdet0 : (endToMat (B y₀)).det ≠ 0 := (isUnit_endVec_iff_det_ne_zero (B y₀)).mp hu
  have hdet : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (endToMat (B y)).det) y₀ :=
    contDiffAt_det (contDiffAt_entry hB)
  have hev : (fun y => Ring.inverse (B y) * B y) =ᶠ[nhds y₀] fun _ => (1 : EndVec d) := by
    refine (hdet.continuousAt.eventually_ne hdet0).mono fun y hy => ?_
    exact Ring.inverse_mul_cancel (B y) ((isUnit_endVec_iff_det_ne_zero (B y)).mpr hy)
  have hd1 : DifferentiableAt ℝ (fun y => Ring.inverse (B y)) y₀ :=
    hinv.differentiableAt one_le_top_smooth
  have hd2 : DifferentiableAt ℝ B y₀ := hB.differentiableAt one_le_top_smooth
  have hzero : fderiv ℝ (fun y => Ring.inverse (B y) * B y) y₀ = 0 :=
    ((hasFDerivAt_const (1 : EndVec d) y₀).congr_of_eventuallyEq hev).fderiv
  have happ : Ring.inverse (B y₀) * fderiv ℝ B y₀ u +
      fderiv ℝ (fun y => Ring.inverse (B y)) y₀ u * B y₀ = 0 := by
    rw [← fderiv_endVec_mul_apply hd1 hd2 u, hzero]
    rfl
  have hmul := congrArg (fun M : EndVec d => M * Ring.inverse (B y₀)) happ
  simp only [add_mul, zero_mul, mul_assoc, Ring.mul_inverse_cancel (B y₀) hu, mul_one] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private lemma contDiffOn_christoffel {d : ℕ} {B : Vec d → EndVec d} {U : Set (Vec d)}
    (hU : IsOpen U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hu : ∀ y ∈ U, IsUnit (B y))
    (u v : Vec d) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel B y u v) U := by
  have hinv := contDiffOn_ring_inverse_endVec hU hB hu
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ B) U :=
    hB.fderiv_of_isOpen hU top_succ_le_top
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (fderiv ℝ B y u) v) U :=
    (hdf.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact hinv.clm_apply h1

private lemma contDiffOn_torsion {d : ℕ} {B : Vec d → EndVec d} {U : Set (Vec d)}
    (hU : IsOpen U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hu : ∀ y ∈ U, IsUnit (B y))
    (u v : Vec d) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => torsion B y u v) U :=
  (contDiffOn_christoffel hU hB hu u v).sub (contDiffOn_christoffel hU hB hu v u)

private lemma contDiffOn_symChristoffel {d : ℕ} {B : Vec d → EndVec d} {U : Set (Vec d)}
    (hU : IsOpen U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hu : ∀ y ∈ U, IsUnit (B y))
    (u v : Vec d) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => symChristoffel B y u v) U :=
  ((contDiffOn_christoffel hU hB hu u v).add (contDiffOn_christoffel hU hB hu v u)).const_smul _

/-! ### Part B: Flatness `R^∇ = 0` and exact `symCurvature` identity -/

private lemma christoffel_linear_u {d : ℕ} (B : Vec d → EndVec d) (y u₁ u₂ v : Vec d) :
    christoffel B y (u₁ + u₂) v = christoffel B y u₁ v + christoffel B y u₂ v := by
  simp [christoffel]

private lemma christoffel_linear_v {d : ℕ} (B : Vec d → EndVec d) (y u v₁ v₂ : Vec d) :
    christoffel B y u (v₁ + v₂) = christoffel B y u v₁ + christoffel B y u v₂ := by
  simp [christoffel]

private lemma christoffel_sub_v {d : ℕ} (B : Vec d → EndVec d) (y u v₁ v₂ : Vec d) :
    christoffel B y u (v₁ - v₂) = christoffel B y u v₁ - christoffel B y u v₂ := by
  simp [christoffel]

private lemma christoffel_smul_u {d : ℕ} (B : Vec d → EndVec d) (y : Vec d) (c : ℝ) (u v : Vec d) :
    christoffel B y (c • u) v = c • christoffel B y u v := by
  simp [christoffel]

private lemma christoffel_smul_v {d : ℕ} (B : Vec d → EndVec d) (y : Vec d) (c : ℝ) (u v : Vec d) :
    christoffel B y u (c • v) = c • christoffel B y u v := by
  simp [christoffel]

private lemma torsion_skew {d : ℕ} (B : Vec d → EndVec d) (y u v : Vec d) :
    torsion B y v u = -torsion B y u v := by
  simp [torsion, neg_sub]

private lemma torsion_self {d : ℕ} (B : Vec d → EndVec d) (y u : Vec d) :
    torsion B y u u = 0 := by
  simp [torsion]

private lemma torsion_add_left {d : ℕ} (B : Vec d → EndVec d) (y u₁ u₂ v : Vec d) :
    torsion B y (u₁ + u₂) v = torsion B y u₁ v + torsion B y u₂ v := by
  simp only [torsion, christoffel_linear_u, christoffel_linear_v]
  abel

private lemma torsion_sub_left {d : ℕ} (B : Vec d → EndVec d) (y u₁ u₂ v : Vec d) :
    torsion B y (u₁ - u₂) v = torsion B y u₁ v - torsion B y u₂ v := by
  simp only [torsion, christoffel, map_sub, sub_apply]
  abel

private lemma torsion_add_right {d : ℕ} (B : Vec d → EndVec d) (y u v₁ v₂ : Vec d) :
    torsion B y u (v₁ + v₂) = torsion B y u v₁ + torsion B y u v₂ := by
  simp only [torsion, christoffel_linear_u, christoffel_linear_v]
  abel

private lemma torsion_sub_right {d : ℕ} (B : Vec d → EndVec d) (y u v₁ v₂ : Vec d) :
    torsion B y u (v₁ - v₂) = torsion B y u v₁ - torsion B y u v₂ := by
  simp only [torsion, christoffel, map_sub, sub_apply]
  abel

private lemma torsion_smul_left {d : ℕ} (B : Vec d → EndVec d) (y : Vec d) (c : ℝ) (u v : Vec d) :
    torsion B y (c • u) v = c • torsion B y u v := by
  simp [torsion, christoffel_smul_u, christoffel_smul_v, smul_sub]

private lemma torsion_smul_right {d : ℕ} (B : Vec d → EndVec d) (y : Vec d) (c : ℝ) (u v : Vec d) :
    torsion B y u (c • v) = c • torsion B y u v := by
  simp [torsion, christoffel_smul_u, christoffel_smul_v, smul_sub]

private lemma symChristoffel_eq_sub_torsion {d : ℕ} (B : Vec d → EndVec d) (y u v : Vec d) :
    symChristoffel B y u v = christoffel B y u v - (2 : ℝ)⁻¹ • torsion B y u v := by
  simp only [symChristoffel, torsion]
  module

private lemma fderiv_christoffel {d : ℕ} {B : Vec d → EndVec d} {y₀ : Vec d}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B y₀) (hu : IsUnit (B y₀)) (u v w : Vec d) :
    fderiv ℝ (fun z => christoffel B z v w) y₀ u =
      -christoffel B y₀ u (christoffel B y₀ v w) +
        Ring.inverse (B y₀) (((fderiv ℝ (fderiv ℝ B) y₀ u) v) w) := by
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Ring.inverse (B z)) y₀ :=
    contDiffAt_ring_inverse_endVec hB hu
  have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ B) y₀ := hB.fderiv_right top_succ_le_top
  have hvw : HasFDerivAt (fun z => (fderiv ℝ B z v) w)
      (((fderiv ℝ (fderiv ℝ B) y₀).flip v).flip w) y₀ := by
    have hd1 : HasFDerivAt (fderiv ℝ B) (fderiv ℝ (fderiv ℝ B) y₀) y₀ :=
      (hdf.differentiableAt one_le_top_smooth).hasFDerivAt
    have hd2 : HasFDerivAt (fun z => fderiv ℝ B z v) ((fderiv ℝ (fderiv ℝ B) y₀).flip v) y₀ :=
      (hd1.clm_apply (hasFDerivAt_const v y₀)).congr_fderiv (by ext a; simp)
    exact (hd2.clm_apply (hasFDerivAt_const w y₀)).congr_fderiv (by ext a; simp)
  have htot := (hinv.differentiableAt one_le_top_smooth).hasFDerivAt.clm_apply hvw
  have happ := congrFun (congrArg DFunLike.coe htot.fderiv) u
  change fderiv ℝ (fun z => Ring.inverse (B z) ((fderiv ℝ B z v) w)) y₀ u = _
  rw [happ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [fderiv_ring_inverse_endVec hB hu u]
  simp only [christoffel, neg_apply, endVec_mul_apply]
  abel

private lemma flat_curvature_zero {d : ℕ} {B : Vec d → EndVec d} {y₀ : Vec d}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B y₀) (hu : IsUnit (B y₀)) (u v w : Vec d) :
    fderiv ℝ (fun z => christoffel B z v w) y₀ u -
      fderiv ℝ (fun z => christoffel B z u w) y₀ v +
      christoffel B y₀ u (christoffel B y₀ v w) -
      christoffel B y₀ v (christoffel B y₀ u w) = 0 := by
  rw [fderiv_christoffel hB hu u v w, fderiv_christoffel hB hu v u w]
  have hsym : (fderiv ℝ (fderiv ℝ B) y₀ u) v = (fderiv ℝ (fderiv ℝ B) y₀ v) u :=
    hB.isSymmSndFDerivAt two_le_top_smooth u v
  rw [hsym]
  abel

private lemma symCurvature_eq_torsion_formula {d : ℕ} {B : Vec d → EndVec d} {U : Set (Vec d)}
    (hU : IsOpen U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hu : ∀ y ∈ U, IsUnit (B y))
    {y : Vec d} (hy : y ∈ U) (u v w : Vec d) :
    symCurvature B y u v w =
      -(2 : ℝ)⁻¹ • covDerivTorsion B y u v w +
      (2 : ℝ)⁻¹ • covDerivTorsion B y v u w +
      (4 : ℝ)⁻¹ • torsion B y u (torsion B y v w) -
      (4 : ℝ)⁻¹ • torsion B y v (torsion B y u w) -
      (2 : ℝ)⁻¹ • torsion B y (torsion B y u v) w := by
  have hBat : ContDiffAt ℝ (⊤ : ℕ∞) B y := hB.contDiffAt (hU.mem_nhds hy)
  have hd_c_vw : DifferentiableAt ℝ (fun z => christoffel B z v w) y :=
    ((contDiffOn_christoffel hU hB hu v w).contDiffAt (hU.mem_nhds hy)).differentiableAt
      one_le_top_smooth
  have hd_t_vw : DifferentiableAt ℝ (fun z => torsion B z v w) y :=
    ((contDiffOn_torsion hU hB hu v w).contDiffAt (hU.mem_nhds hy)).differentiableAt
      one_le_top_smooth
  have hd_c_uw : DifferentiableAt ℝ (fun z => christoffel B z u w) y :=
    ((contDiffOn_christoffel hU hB hu u w).contDiffAt (hU.mem_nhds hy)).differentiableAt
      one_le_top_smooth
  have hd_t_uw : DifferentiableAt ℝ (fun z => torsion B z u w) y :=
    ((contDiffOn_torsion hU hB hu u w).contDiffAt (hU.mem_nhds hy)).differentiableAt
      one_le_top_smooth
  have hfd_vw : fderiv ℝ (fun z => symChristoffel B z v w) y u =
      fderiv ℝ (fun z => christoffel B z v w) y u -
        (2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z v w) y u := by
    have hfun : (fun z => symChristoffel B z v w) =
        fun z => christoffel B z v w - (2 : ℝ)⁻¹ • torsion B z v w := by
      funext z; exact symChristoffel_eq_sub_torsion B z v w
    have hsm : HasFDerivAt (fun z => (2 : ℝ)⁻¹ • torsion B z v w)
        ((2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z v w) y) y := by
      have := (hasFDerivAt_const (2 : ℝ)⁻¹ y).fun_smul hd_t_vw.hasFDerivAt
      exact this.congr_fderiv (by ext a; simp)
    rw [hfun, (hd_c_vw.hasFDerivAt.fun_sub hsm).fderiv]
    simp
  have hfd_uw : fderiv ℝ (fun z => symChristoffel B z u w) y v =
      fderiv ℝ (fun z => christoffel B z u w) y v -
        (2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z u w) y v := by
    have hfun : (fun z => symChristoffel B z u w) =
        fun z => christoffel B z u w - (2 : ℝ)⁻¹ • torsion B z u w := by
      funext z; exact symChristoffel_eq_sub_torsion B z u w
    have hsm : HasFDerivAt (fun z => (2 : ℝ)⁻¹ • torsion B z u w)
        ((2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z u w) y) y := by
      have := (hasFDerivAt_const (2 : ℝ)⁻¹ y).fun_smul hd_t_uw.hasFDerivAt
      exact this.congr_fderiv (by ext a; simp)
    rw [hfun, (hd_c_uw.hasFDerivAt.fun_sub hsm).fderiv]
    simp
  have hflat := flat_curvature_zero hBat (hu y hy) u v w
  have h1 : symChristoffel B y u (symChristoffel B y v w) =
      christoffel B y u (christoffel B y v w) -
        (2 : ℝ)⁻¹ • christoffel B y u (torsion B y v w) -
        (2 : ℝ)⁻¹ • torsion B y u (christoffel B y v w) +
        (4 : ℝ)⁻¹ • torsion B y u (torsion B y v w) := by
    rw [symChristoffel_eq_sub_torsion B y u, symChristoffel_eq_sub_torsion B y v w,
      christoffel_sub_v, torsion_sub_right, christoffel_smul_v, torsion_smul_right]
    module
  have h2 : symChristoffel B y v (symChristoffel B y u w) =
      christoffel B y v (christoffel B y u w) -
        (2 : ℝ)⁻¹ • christoffel B y v (torsion B y u w) -
        (2 : ℝ)⁻¹ • torsion B y v (christoffel B y u w) +
        (4 : ℝ)⁻¹ • torsion B y v (torsion B y u w) := by
    rw [symChristoffel_eq_sub_torsion B y v, symChristoffel_eq_sub_torsion B y u w,
      christoffel_sub_v, torsion_sub_right, christoffel_smul_v, torsion_smul_right]
    module
  have htuv : torsion B y (torsion B y u v) w =
      torsion B y (christoffel B y u v) w - torsion B y (christoffel B y v u) w := by
    conv_lhs => rw [torsion]
    exact torsion_sub_left B y _ _ w
  simp only [symCurvature, hfd_vw, hfd_uw, h1, h2, covDerivTorsion, htuv]
  have hsub :
      fderiv ℝ (fun z => christoffel B z v w) y u -
      (2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z v w) y u -
      (fderiv ℝ (fun z => christoffel B z u w) y v -
        (2 : ℝ)⁻¹ • fderiv ℝ (fun z => torsion B z u w) y v) +
      (christoffel B y u (christoffel B y v w) -
        (2 : ℝ)⁻¹ • christoffel B y u (torsion B y v w) -
        (2 : ℝ)⁻¹ • torsion B y u (christoffel B y v w) +
        (4 : ℝ)⁻¹ • torsion B y u (torsion B y v w)) -
      (christoffel B y v (christoffel B y u w) -
        (2 : ℝ)⁻¹ • christoffel B y v (torsion B y u w) -
        (2 : ℝ)⁻¹ • torsion B y v (christoffel B y u w) +
        (4 : ℝ)⁻¹ • torsion B y v (torsion B y u w)) -
      (-(2 : ℝ)⁻¹ • (fderiv ℝ (fun z => torsion B z v w) y u +
          christoffel B y u (torsion B y v w) -
          torsion B y (christoffel B y u v) w -
          torsion B y v (christoffel B y u w)) +
        (2 : ℝ)⁻¹ • (fderiv ℝ (fun z => torsion B z u w) y v +
          christoffel B y v (torsion B y u w) -
          torsion B y (christoffel B y v u) w -
          torsion B y u (christoffel B y v w)) +
        (4 : ℝ)⁻¹ • torsion B y u (torsion B y v w) -
        (4 : ℝ)⁻¹ • torsion B y v (torsion B y u w) -
        (2 : ℝ)⁻¹ • (torsion B y (christoffel B y u v) w -
          torsion B y (christoffel B y v u) w)) =
      fderiv ℝ (fun z => christoffel B z v w) y u -
        fderiv ℝ (fun z => christoffel B z u w) y v +
        christoffel B y u (christoffel B y v w) -
        christoffel B y v (christoffel B y u w) := by
    module
  exact sub_eq_zero.mp (hsub.trans hflat)

private lemma torsionCondition_implies_symCurvatureZero {d : ℕ} (F : FlatConnectionExp d) :
    TorsionCondition F → SymCurvatureZero F := by
  intro hT y hy u v w
  rw [symCurvature_eq_torsion_formula F.hU_open F.hB_smooth F.hB_unit hy u v w]
  have h1 := hT y hy u v w
  have h2 := hT y hy v u w
  have h1' : covDerivTorsion F.B y u v w =
      -((2 : ℝ)⁻¹ • torsion F.B y (torsion F.B y u v) w +
        (2 : ℝ)⁻¹ • torsion F.B y v (torsion F.B y u w)) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h1)
  have h2' : covDerivTorsion F.B y v u w =
      -((2 : ℝ)⁻¹ • torsion F.B y (torsion F.B y v u) w +
        (2 : ℝ)⁻¹ • torsion F.B y u (torsion F.B y v w)) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h2)
  rw [h1', h2', torsion_skew F.B y u v, ← neg_one_smul ℝ (torsion F.B y u v), torsion_smul_left]
  module

private lemma torsionCondition_iff_dim2 (F : FlatConnectionExp 2) :
    TorsionCondition F ↔ TorsionConditionDim2 F := by
  have hvec : ∀ y ∈ F.U, ∀ u v w : Vec 2,
      torsion F.B y (torsion F.B y u v) w + torsion F.B y v (torsion F.B y u w) =
        torsion F.B y u (torsion F.B y v w) := by
    intro y _ u v w
    set e0 : Vec 2 := Pi.single 0 1
    set e1 : Vec 2 := Pi.single 1 1
    have hdecomp : ∀ z : Vec 2, z = z 0 • e0 + z 1 • e1 := by
      intro z; ext i; fin_cases i <;> simp [e0, e1]
    have hT01 : ∀ a b : Vec 2, torsion F.B y a b =
        (a 0 * b 1 - a 1 * b 0) • torsion F.B y e0 e1 := by
      intro a b
      conv_lhs => rw [hdecomp a, hdecomp b]
      simp only [torsion_add_left, torsion_add_right, torsion_smul_left, torsion_smul_right,
        torsion_self, torsion_skew F.B y e0 e1, smul_zero, add_zero, zero_add, smul_neg]
      module
    set t := torsion F.B y e0 e1
    rw [hT01 u v, hT01 u w, hT01 v w,
      torsion_smul_left, torsion_smul_right, torsion_smul_right,
      hT01 t w, hT01 v t, hT01 u t]
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  constructor
  · intro h y hy u v w
    have h1 := h y hy u v w
    have h2 := hvec y hy u v w
    have h3 : (2 : ℝ)⁻¹ • torsion F.B y (torsion F.B y u v) w +
        (2 : ℝ)⁻¹ • torsion F.B y v (torsion F.B y u w) =
        (2 : ℝ)⁻¹ • torsion F.B y u (torsion F.B y v w) := by
      rw [← smul_add, h2]
    rw [add_assoc, h3] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · intro h y hy u v w
    have h1 := h y hy u v w
    have h2 := hvec y hy u v w
    rw [h1, add_assoc, ← smul_add, h2, neg_add_cancel]

/-! ### Part C: Pullback along `expMap` and Tensoriality -/

private noncomputable def barB {d : ℕ} (F : FlatConnectionExp d) (x : Vec d) : EndVec d :=
  (F.B (F.expMap x)) * (fderiv ℝ F.expMap x)

private noncomputable def tildeB {d : ℕ} (F : FlatConnectionExp d) (x : Vec d) : EndVec d :=
  (Ring.inverse (barB F 0)) * (barB F x)

private lemma fderiv_expMap_isUnit {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) :
    IsUnit (fderiv ℝ F.expMap x) := by
  have hy : F.expMap x ∈ F.U := F.hexp_maps hx
  have hd_exp : DifferentiableAt ℝ F.expMap x :=
    (F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
  have hd_inv : DifferentiableAt ℝ F.invMap (F.expMap x) :=
    (F.hinv_smooth.contDiffAt (F.hU_open.mem_nhds hy)).differentiableAt one_le_top_smooth
  have h1 : fderiv ℝ F.invMap (F.expMap x) * fderiv ℝ F.expMap x = 1 := by
    have hcomp := hd_inv.hasFDerivAt.comp x hd_exp.hasFDerivAt
    have hev : (F.invMap ∘ F.expMap) =ᶠ[nhds x] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => F.hinv_exp z hz
    have hid : HasFDerivAt (F.invMap ∘ F.expMap) (ContinuousLinearMap.id ℝ (Vec d)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev
    exact hcomp.unique hid
  have h2 : fderiv ℝ F.expMap x * fderiv ℝ F.invMap (F.expMap x) = 1 := by
    have hd_exp' : DifferentiableAt ℝ F.expMap (F.invMap (F.expMap x)) := by
      rwa [F.hinv_exp x hx]
    have hcomp := hd_exp'.hasFDerivAt.comp (F.expMap x) hd_inv.hasFDerivAt
    have hev : (F.expMap ∘ F.invMap) =ᶠ[nhds (F.expMap x)] id :=
      Filter.eventually_of_mem (F.hU_open.mem_nhds hy) fun z hz => F.hexp_inv z hz
    have hid : HasFDerivAt (F.expMap ∘ F.invMap) (ContinuousLinearMap.id ℝ (Vec d)) (F.expMap x) :=
      (hasFDerivAt_id (F.expMap x)).congr_of_eventuallyEq hev
    have heq := hcomp.unique hid
    rwa [F.hinv_exp x hx] at heq
  exact ⟨⟨fderiv ℝ F.expMap x, fderiv ℝ F.invMap (F.expMap x), h2, h1⟩, rfl⟩

private lemma barB_isUnit {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) : IsUnit (barB F x) :=
  (F.hB_unit (F.expMap x) (F.hexp_maps hx)).mul (fderiv_expMap_isUnit F hx)

private lemma tildeB_isUnit {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) : IsUnit (tildeB F x) := by
  have h0 : (0 : Vec d) ∈ Metric.ball 0 F.r := Metric.mem_ball_self F.hr
  have hu0 : IsUnit (barB F 0) := barB_isUnit F h0
  have hinv0 : IsUnit (Ring.inverse (barB F 0)) :=
    ⟨⟨Ring.inverse (barB F 0), barB F 0,
      Ring.inverse_mul_cancel _ hu0, Ring.mul_inverse_cancel _ hu0⟩, rfl⟩
  exact hinv0.mul (barB_isUnit F hx)

private lemma tildeB_zero {d : ℕ} (F : FlatConnectionExp d) : tildeB F 0 = 1 :=
  Ring.inverse_mul_cancel (barB F 0) (barB_isUnit F (Metric.mem_ball_self F.hr))

private lemma contDiffOn_barB {d : ℕ} (F : FlatConnectionExp d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (barB F) (Metric.ball 0 F.r) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F.B (F.expMap x)) (Metric.ball 0 F.r) :=
    F.hB_smooth.comp F.hexp_smooth F.hexp_maps
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F.expMap) (Metric.ball 0 F.r) :=
    F.hexp_smooth.fderiv_of_isOpen Metric.isOpen_ball top_succ_le_top
  exact h1.clm_comp h2

private lemma contDiffOn_tildeB {d : ℕ} (F : FlatConnectionExp d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (tildeB F) (Metric.ball 0 F.r) :=
  contDiffOn_const.clm_comp (contDiffOn_barB F)

private lemma christoffel_tildeB_eq_barB {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) (u v : Vec d) :
    christoffel (tildeB F) x u v = christoffel (barB F) x u v := by
  have h0 : (0 : Vec d) ∈ Metric.ball 0 F.r := Metric.mem_ball_self F.hr
  have hu0 : IsUnit (barB F 0) := barB_isUnit F h0
  have hux : IsUnit (barB F x) := barB_isUnit F hx
  set C : EndVec d := Ring.inverse (barB F 0)
  have hd : DifferentiableAt ℝ (barB F) x :=
    ((contDiffOn_barB F).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
      one_le_top_smooth
  have hfd : fderiv ℝ (tildeB F) x u = C * fderiv ℝ (barB F) x u := by
    change fderiv ℝ (fun z => C * barB F z) x u = _
    have := fderiv_endVec_mul_apply (differentiableAt_const C) hd u
    simpa using this
  have hinv : Ring.inverse (tildeB F x) = Ring.inverse (barB F x) * barB F 0 := by
    have hmul : tildeB F x * (Ring.inverse (barB F x) * barB F 0) = 1 := by
      change C * barB F x * (Ring.inverse (barB F x) * barB F 0) = 1
      calc C * barB F x * (Ring.inverse (barB F x) * barB F 0)
          = C * ((barB F x * Ring.inverse (barB F x)) * barB F 0) := by simp [mul_assoc]
        _ = C * (1 * barB F 0) := by rw [Ring.mul_inverse_cancel _ hux]
        _ = C * barB F 0 := by rw [one_mul]
        _ = 1 := Ring.inverse_mul_cancel _ hu0
    have hut := tildeB_isUnit F hx
    calc Ring.inverse (tildeB F x)
        = Ring.inverse (tildeB F x) * 1 := (mul_one _).symm
      _ = Ring.inverse (tildeB F x) * (tildeB F x * (Ring.inverse (barB F x) * barB F 0)) := by
          rw [hmul]
      _ = (Ring.inverse (tildeB F x) * tildeB F x) * (Ring.inverse (barB F x) * barB F 0) := by
          rw [mul_assoc]
      _ = 1 * (Ring.inverse (barB F x) * barB F 0) := by rw [Ring.inverse_mul_cancel _ hut]
      _ = Ring.inverse (barB F x) * barB F 0 := one_mul _
  simp only [christoffel, hfd, hinv]
  rw [← endVec_mul_apply, ← endVec_mul_apply]
  congr 1
  calc Ring.inverse (barB F x) * barB F 0 * (C * fderiv ℝ (barB F) x u)
      = Ring.inverse (barB F x) * ((barB F 0 * C) * fderiv ℝ (barB F) x u) := by simp [mul_assoc]
    _ = Ring.inverse (barB F x) * (1 * fderiv ℝ (barB F) x u) := by
        rw [Ring.mul_inverse_cancel _ hu0]
    _ = Ring.inverse (barB F x) * fderiv ℝ (barB F) x u := by rw [one_mul]

private lemma pullback_christoffel {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) (u v : Vec d) :
    fderiv ℝ F.expMap x (christoffel (tildeB F) x u v) =
      christoffel F.B (F.expMap x) (fderiv ℝ F.expMap x u) (fderiv ℝ F.expMap x v) +
        fderiv ℝ (fderiv ℝ F.expMap) x u v := by
  rw [christoffel_tildeB_eq_barB F hx u v]
  have hy : F.expMap x ∈ F.U := F.hexp_maps hx
  have hB_at : ContDiffAt ℝ (⊤ : ℕ∞) F.B (F.expMap x) :=
    F.hB_smooth.contDiffAt (F.hU_open.mem_nhds hy)
  have hexp_at : ContDiffAt ℝ (⊤ : ℕ∞) F.expMap x :=
    F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hd_Bexp : HasFDerivAt (fun z => F.B (F.expMap z))
      ((fderiv ℝ F.B (F.expMap x)).comp (fderiv ℝ F.expMap x)) x :=
    (hB_at.differentiableAt one_le_top_smooth).hasFDerivAt.comp x
      (hexp_at.differentiableAt one_le_top_smooth).hasFDerivAt
  have hd_dexp : DifferentiableAt ℝ (fderiv ℝ F.expMap) x :=
    (hexp_at.fderiv_right top_succ_le_top).differentiableAt one_le_top_smooth
  have hfd_bar : fderiv ℝ (barB F) x u =
      F.B (F.expMap x) * fderiv ℝ (fderiv ℝ F.expMap) x u +
        fderiv ℝ F.B (F.expMap x) (fderiv ℝ F.expMap x u) * fderiv ℝ F.expMap x := by
    have := fderiv_endVec_mul_apply hd_Bexp.differentiableAt hd_dexp u
    rw [hd_Bexp.fderiv] at this
    exact this
  have huB : IsUnit (F.B (F.expMap x)) := F.hB_unit (F.expMap x) hy
  have hubar : IsUnit (barB F x) := barB_isUnit F hx
  have hkey : F.B (F.expMap x) (fderiv ℝ F.expMap x (christoffel (barB F) x u v)) =
      F.B (F.expMap x) (christoffel F.B (F.expMap x)
        (fderiv ℝ F.expMap x u) (fderiv ℝ F.expMap x v) +
        fderiv ℝ (fderiv ℝ F.expMap) x u v) := by
    have hlhs : F.B (F.expMap x) (fderiv ℝ F.expMap x (christoffel (barB F) x u v)) =
        (fderiv ℝ (barB F) x u) v := by
      change (barB F x) (Ring.inverse (barB F x) ((fderiv ℝ (barB F) x u) v)) = _
      exact endVec_cancel_right hubar _
    rw [hlhs, hfd_bar]
    simp only [map_add, add_apply, christoffel, endVec_mul_apply, endVec_cancel_right huB]
    abel
  have hinv := congrArg (fun z => Ring.inverse (F.B (F.expMap x)) z) hkey
  simpa only [endVec_cancel_left huB] using hinv

private lemma pullback_torsion {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) (u v : Vec d) :
    fderiv ℝ F.expMap x (torsion (tildeB F) x u v) =
      torsion F.B (F.expMap x) (fderiv ℝ F.expMap x u) (fderiv ℝ F.expMap x v) := by
  simp only [torsion, map_sub]
  rw [pullback_christoffel F hx u v, pullback_christoffel F hx v u]
  have hexp_at : ContDiffAt ℝ (⊤ : ℕ∞) F.expMap x :=
    F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hsym : fderiv ℝ (fderiv ℝ F.expMap) x u v = fderiv ℝ (fderiv ℝ F.expMap) x v u :=
    hexp_at.isSymmSndFDerivAt two_le_top_smooth u v
  rw [hsym]
  abel

private lemma torsion_expand {d : ℕ} (B : Vec d → EndVec d) (y a b : Vec d) :
    torsion B y a b =
      ∑ i : Fin d, ∑ j : Fin d, (a i * b j) • torsion B y (Pi.single i 1) (Pi.single j 1) := by
  have hdec : ∀ z : Vec d, z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
    intro z; ext k; simp [Pi.single_apply]
  conv_lhs => rw [hdec a, hdec b]
  have hsumL : ∀ (s : Finset (Fin d)) (g : Fin d → Vec d) (c : Vec d),
      torsion B y (∑ i ∈ s, g i) c = ∑ i ∈ s, torsion B y (g i) c := by
    intro s g c
    induction s using Finset.cons_induction with
    | empty => simp [torsion, christoffel]
    | cons p s hp ih => rw [Finset.sum_cons, Finset.sum_cons, torsion_add_left, ih]
  have hsumR : ∀ (s : Finset (Fin d)) (c : Vec d) (g : Fin d → Vec d),
      torsion B y c (∑ j ∈ s, g j) = ∑ j ∈ s, torsion B y c (g j) := by
    intro s c g
    induction s using Finset.cons_induction with
    | empty => simp [torsion, christoffel]
    | cons p s hp ih => rw [Finset.sum_cons, Finset.sum_cons, torsion_add_right, ih]
  rw [hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsumR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [torsion_smul_left, torsion_smul_right, smul_smul]

private lemma pullback_covDerivTorsion {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) (u v w : Vec d) :
    fderiv ℝ F.expMap x (covDerivTorsion (tildeB F) x u v w) =
      covDerivTorsion F.B (F.expMap x) (fderiv ℝ F.expMap x u)
        (fderiv ℝ F.expMap x v) (fderiv ℝ F.expMap x w) := by
  have hy : F.expMap x ∈ F.U := F.hexp_maps hx
  have hexp_at : ContDiffAt ℝ (⊤ : ℕ∞) F.expMap x :=
    F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hd_dexp : HasFDerivAt (fderiv ℝ F.expMap) (fderiv ℝ (fderiv ℝ F.expMap) x) x :=
    ((hexp_at.fderiv_right top_succ_le_top).differentiableAt one_le_top_smooth).hasFDerivAt
  have hd_tB : HasFDerivAt (fun z => torsion (tildeB F) z v w)
      (fderiv ℝ (fun z => torsion (tildeB F) z v w) x) x :=
    (((contDiffOn_torsion Metric.isOpen_ball (contDiffOn_tildeB F)
      (fun z hz => tildeB_isUnit F hz) v w).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth).hasFDerivAt
  have hLHS := hd_dexp.clm_apply hd_tB
  set Lv := fderiv ℝ F.expMap x v
  set Lw := fderiv ℝ F.expMap x w
  set Lu := fderiv ℝ F.expMap x u
  have hd_coord : ∀ (a : Vec d) (i : Fin d),
      HasFDerivAt (fun z => fderiv ℝ F.expMap z a i)
        ((coordCLM i).comp ((fderiv ℝ (fderiv ℝ F.expMap) x).flip a)) x := by
    intro a i
    have h1 : HasFDerivAt (fun z => fderiv ℝ F.expMap z a)
        ((fderiv ℝ (fderiv ℝ F.expMap) x).flip a) x :=
      (hd_dexp.clm_apply (hasFDerivAt_const a x)).congr_fderiv (by ext b; simp)
    exact (coordCLM i).hasFDerivAt.comp x h1
  have hd_tij : ∀ (i j : Fin d),
      HasFDerivAt (fun z => torsion F.B (F.expMap z) (Pi.single i 1) (Pi.single j 1))
        ((fderiv ℝ (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1)) (F.expMap x)).comp
          (fderiv ℝ F.expMap x)) x := by
    intro i j
    have ht_at : DifferentiableAt ℝ
        (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1)) (F.expMap x) :=
      ((contDiffOn_torsion F.hU_open F.hB_smooth F.hB_unit _ _).contDiffAt
        (F.hU_open.mem_nhds hy)).differentiableAt one_le_top_smooth
    exact ht_at.hasFDerivAt.comp x (hexp_at.differentiableAt one_le_top_smooth).hasFDerivAt
  have hRHS : HasFDerivAt
      (fun z => ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ F.expMap z v i * fderiv ℝ F.expMap z w j) •
          torsion F.B (F.expMap z) (Pi.single i 1) (Pi.single j 1))
      (∑ i : Fin d, ∑ j : Fin d,
        (((Lv i * Lw j) • ((fderiv ℝ (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1))
          (F.expMap x)).comp (fderiv ℝ F.expMap x))) +
          ((Lv i • ((coordCLM j).comp ((fderiv ℝ (fderiv ℝ F.expMap) x).flip w)) +
            Lw j • ((coordCLM i).comp
              ((fderiv ℝ (fderiv ℝ F.expMap) x).flip v))).smulRight
            (torsion F.B (F.expMap x) (Pi.single i 1) (Pi.single j 1))))) x := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have hmul := (hd_coord v i).fun_mul (hd_coord w j)
    have hsm := hmul.fun_smul (hd_tij i j)
    exact hsm.congr_fderiv (by ext a; simp [Lv, Lw])
  have hev : (fun z => fderiv ℝ F.expMap z (torsion (tildeB F) z v w)) =ᶠ[nhds x]
      (fun z => ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ F.expMap z v i * fderiv ℝ F.expMap z w j) •
          torsion F.B (F.expMap z) (Pi.single i 1) (Pi.single j 1)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => by
      dsimp only
      rw [pullback_torsion F hz v w, torsion_expand]
  have heq := hLHS.unique (hRHS.congr_of_eventuallyEq hev)
  have happ := congrFun (congrArg DFunLike.coe heq) u
  have hsum_dtorsion :
      ∑ i : Fin d, ∑ j : Fin d, (Lv i * Lw j) •
        fderiv ℝ (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1)) (F.expMap x) Lu =
      fderiv ℝ (fun y => torsion F.B y Lv Lw) (F.expMap x) Lu := by
    have hfun : (fun y => torsion F.B y Lv Lw) =
        fun y => ∑ i : Fin d, ∑ j : Fin d,
          (Lv i * Lw j) • torsion F.B y (Pi.single i 1) (Pi.single j 1) := by
      funext y; exact torsion_expand F.B y Lv Lw
    rw [hfun]
    have hd_all : HasFDerivAt
        (fun y => ∑ i : Fin d, ∑ j : Fin d,
          (Lv i * Lw j) • torsion F.B y (Pi.single i 1) (Pi.single j 1))
        (∑ i : Fin d, ∑ j : Fin d, (Lv i * Lw j) •
          fderiv ℝ (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1)) (F.expMap x))
        (F.expMap x) := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have ht_at : DifferentiableAt ℝ
          (fun y => torsion F.B y (Pi.single i 1) (Pi.single j 1)) (F.expMap x) :=
        ((contDiffOn_torsion F.hU_open F.hB_smooth F.hB_unit _ _).contDiffAt
          (F.hU_open.mem_nhds hy)).differentiableAt one_le_top_smooth
      exact ht_at.hasFDerivAt.const_smul (Lv i * Lw j)
    rw [hd_all.fderiv]
    simp
  have happ' : fderiv ℝ F.expMap x (fderiv ℝ (fun z => torsion (tildeB F) z v w) x u) +
      fderiv ℝ (fderiv ℝ F.expMap) x u (torsion (tildeB F) x v w) =
      fderiv ℝ (fun y => torsion F.B y Lv Lw) (F.expMap x) Lu +
        torsion F.B (F.expMap x) Lv (fderiv ℝ (fderiv ℝ F.expMap) x u w) +
        torsion F.B (F.expMap x) (fderiv ℝ (fderiv ℝ F.expMap) x u v) Lw := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      coordCLM_apply] at happ
    rw [happ]
    simp only [Finset.sum_add_distrib, add_smul, ← add_assoc, smul_eq_mul]
    rw [hsum_dtorsion, ← torsion_expand F.B (F.expMap x) Lv (fderiv ℝ (fderiv ℝ F.expMap) x u w)]
    have hswap : (∑ i : Fin d, ∑ j : Fin d,
        (Lw j * fderiv ℝ (fderiv ℝ F.expMap) x u v i) •
          torsion F.B (F.expMap x) (Pi.single i 1) (Pi.single j 1)) =
        torsion F.B (F.expMap x) (fderiv ℝ (fderiv ℝ F.expMap) x u v) Lw := by
      rw [torsion_expand F.B (F.expMap x) (fderiv ℝ (fderiv ℝ F.expMap) x u v) Lw]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [hswap]
  have hd2_t := pullback_christoffel F hx u (torsion (tildeB F) x v w)
  have hd2_v := pullback_christoffel F hx u v
  have hd2_w := pullback_christoffel F hx u w
  rw [pullback_torsion F hx v w] at hd2_t
  have hT_v : fderiv ℝ F.expMap x (torsion (tildeB F) x (christoffel (tildeB F) x u v) w) =
      torsion F.B (F.expMap x) (christoffel F.B (F.expMap x) Lu Lv) Lw +
        torsion F.B (F.expMap x) (fderiv ℝ (fderiv ℝ F.expMap) x u v) Lw := by
    rw [pullback_torsion F hx, hd2_v, torsion_add_left]
  have hT_w : fderiv ℝ F.expMap x (torsion (tildeB F) x v (christoffel (tildeB F) x u w)) =
      torsion F.B (F.expMap x) Lv (christoffel F.B (F.expMap x) Lu Lw) +
        torsion F.B (F.expMap x) Lv (fderiv ℝ (fderiv ℝ F.expMap) x u w) := by
    rw [pullback_torsion F hx, hd2_w, torsion_add_right]
  simp only [covDerivTorsion, map_add, map_sub, hT_v, hT_w]
  rw [hd2_t]
  have h1 : fderiv ℝ F.expMap x (fderiv ℝ (fun z => torsion (tildeB F) z v w) x u) =
      fderiv ℝ (fun y => torsion F.B y Lv Lw) (F.expMap x) Lu +
        torsion F.B (F.expMap x) Lv (fderiv ℝ (fderiv ℝ F.expMap) x u w) +
        torsion F.B (F.expMap x) (fderiv ℝ (fderiv ℝ F.expMap) x u v) Lw -
        fderiv ℝ (fderiv ℝ F.expMap) x u (torsion (tildeB F) x v w) :=
    eq_sub_of_add_eq happ'
  rw [h1]
  abel

private lemma straight_line_deriv_and_covAccel {d : ℕ} (F : FlatConnectionExp d)
    (v w : Vec d) {t : ℝ} (ht : v + t • w ∈ Metric.ball 0 F.r) :
    deriv (fun s => F.expMap (v + s • w)) t = fderiv ℝ F.expMap (v + t • w) w ∧
    covAccel F.B (fun s => F.expMap (v + s • w)) t =
      fderiv ℝ F.expMap (v + t • w) (christoffel (tildeB F) (v + t • w) w w) := by
  have hopen : IsOpen {s : ℝ | v + s • w ∈ Metric.ball 0 F.r} :=
    Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hline : ∀ s, HasDerivAt (fun r : ℝ => v + r • w) w s := fun s => by
    have h1 := (hasDerivAt_id' s).smul_const w
    rw [one_smul] at h1
    have h2 := (hasDerivAt_const s v).fun_add h1
    rwa [zero_add] at h2
  have hd1_ev : ∀ s : ℝ, v + s • w ∈ Metric.ball 0 F.r →
      deriv (fun r => F.expMap (v + r • w)) s = fderiv ℝ F.expMap (v + s • w) w := by
    intro s hs
    have hexp_s := (F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt
      one_le_top_smooth
    exact (hexp_s.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hd1 := hd1_ev t ht
  refine ⟨hd1, ?_⟩
  have hev : deriv (fun r => F.expMap (v + r • w)) =ᶠ[nhds t]
      fun s => fderiv ℝ F.expMap (v + s • w) w :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) hd1_ev
  have hexp_at : ContDiffAt ℝ (⊤ : ℕ∞) F.expMap (v + t • w) :=
    F.hexp_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
  have hd_dexp : HasFDerivAt (fun z => fderiv ℝ F.expMap z w)
      ((fderiv ℝ (fderiv ℝ F.expMap) (v + t • w)).flip w) (v + t • w) := by
    have h1 := ((hexp_at.fderiv_right top_succ_le_top).differentiableAt
      one_le_top_smooth).hasFDerivAt
    exact (h1.clm_apply (hasFDerivAt_const w (v + t • w))).congr_fderiv (by ext a; simp)
  have hd2_at : HasDerivAt (fun s => fderiv ℝ F.expMap (v + s • w) w)
      (fderiv ℝ (fderiv ℝ F.expMap) (v + t • w) w w) t := by
    have := hd_dexp.comp_hasDerivAt t (hline t)
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using this
  have hd2 : deriv (deriv (fun r => F.expMap (v + r • w))) t =
      fderiv ℝ (fderiv ℝ F.expMap) (v + t • w) w w :=
    (hd2_at.congr_of_eventuallyEq hev).deriv
  simp only [covAccel, hd1, hd2, pullback_christoffel F ht w w, add_comm]

private lemma tildeB_radial_christoffel {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) :
    christoffel (tildeB F) x x x = 0 := by
  have h1 := F.hradial_geodesic x 1 (by simpa using hx)
  have h2 := (straight_line_deriv_and_covAccel F 0 x (t := 1) (by simpa using hx)).2
  simp only [zero_add, one_smul] at h2
  rw [h1] at h2
  have huL : IsUnit (fderiv ℝ F.expMap x) := fderiv_expMap_isUnit F hx
  have h3 := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap x) z) h2.symm
  simpa only [endVec_cancel_left huL, map_zero] using h3

private lemma is_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t) :
    g 1 = g 0 :=
  Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1)
    (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hd := ((hg s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)).fderivWithin
        (uniqueDiffOn_Icc (by norm_num) s hs)
      rw [hd, ContinuousLinearMap.toSpanSingleton_zero])
    (by simp) (by simp)

private lemma tildeB_mulVec_self {d : ℕ} (F : FlatConnectionExp d)
    {x : Vec d} (hx : x ∈ Metric.ball 0 F.r) :
    tildeB F x x = x := by
  set g : ℝ → Vec d := fun s => tildeB F (s • x) x
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • x ∈ Metric.ball 0 F.r := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    rw [Metric.mem_ball, dist_zero_right] at hx
    calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < F.r := hx
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 s := by
    intro s hs
    have hsm := hmem s hs
    have hdB : DifferentiableAt ℝ (tildeB F) (s • x) :=
      ((contDiffOn_tildeB F).contDiffAt (Metric.isOpen_ball.mem_nhds hsm)).differentiableAt
        one_le_top_smooth
    have h1 : HasFDerivAt (fun z => tildeB F z x) ((fderiv ℝ (tildeB F) (s • x)).flip x) (s • x) :=
      (hdB.hasFDerivAt.clm_apply (hasFDerivAt_const x (s • x))).congr_fderiv (by ext a; simp)
    have h2 : HasDerivAt g ((fderiv ℝ (tildeB F) (s • x) x) x) s := by
      have := h1.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
      simpa only [Function.comp_def, id_eq, one_smul, ContinuousLinearMap.flip_apply] using this
    have hzero : (fderiv ℝ (tildeB F) (s • x) x) x = 0 := by
      by_cases hs0 : s = 0
      · subst hs0
        have h0 : (0 : Vec d) ∈ Metric.ball 0 F.r := Metric.mem_ball_self F.hr
        have hrad0 := F.hradial_geodesic x 0 (by simpa using h0)
        have hst0 := (straight_line_deriv_and_covAccel F 0 x (t := 0) (by simpa using h0)).2
        simp only [zero_add, zero_smul] at hst0
        rw [hrad0] at hst0
        have huL : IsUnit (fderiv ℝ F.expMap 0) := fderiv_expMap_isUnit F h0
        have h3 := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap 0) z) hst0.symm
        have hc0 : christoffel (tildeB F) 0 x x = 0 := by
          simpa only [endVec_cancel_left huL, map_zero] using h3
        simpa [christoffel, tildeB_zero, Ring.inverse_one] using hc0
      · have hcx := tildeB_radial_christoffel F hsm
        rw [christoffel_smul_u, christoffel_smul_v, smul_smul] at hcx
        have hc : christoffel (tildeB F) (s • x) x x = 0 :=
          (smul_eq_zero.mp hcx).resolve_left (mul_ne_zero hs0 hs0)
        have hmul := congrArg (fun z => tildeB F (s • x) z) hc
        simpa only [christoffel, endVec_cancel_right (tildeB_isUnit F hsm), map_zero] using hmul
    rwa [hzero] at h2
  simpa [g, tildeB_zero] using is_const_of_hasDerivAt_zero hderiv

/-! ### Part D: Normal-Coordinate Converse & Affine Characterization -/

private lemma affine_B_implies_torsionCondition {d : ℕ} {B : Vec d → EndVec d} {r : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hS : ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d, symChristoffel B x u v = 0) :
    ∀ x ∈ Metric.ball 0 r, ∀ u v w : Vec d,
      covDerivTorsion B x u v w +
        (2 : ℝ)⁻¹ • torsion B x (torsion B x u v) w +
        (2 : ℝ)⁻¹ • torsion B x v (torsion B x u w) = 0 := by
  have hskew_f : ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d,
      (fderiv ℝ B x u) v + (fderiv ℝ B x v) u = 0 := by
    intro x hx u v
    have hs := hS x hx u v
    simp only [symChristoffel, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hs
    have hm := congrArg (fun z => B x z) hs
    simpa only [map_add, map_zero, christoffel, endVec_cancel_right (hu x hx)] using hm
  have hd2_zero : ∀ x ∈ Metric.ball 0 r, ∀ a b c : Vec d,
      ((fderiv ℝ (fderiv ℝ B) x a) b) c = 0 := by
    intro x hx a b c
    have hBat : ContDiffAt ℝ (⊤ : ℕ∞) B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hsym : ∀ p q : Vec d, (fderiv ℝ (fderiv ℝ B) x p) q = (fderiv ℝ (fderiv ℝ B) x q) p :=
      hBat.isSymmSndFDerivAt two_le_top_smooth
    have hskew2 : ∀ p q s : Vec d,
        ((fderiv ℝ (fderiv ℝ B) x p) q) s + ((fderiv ℝ (fderiv ℝ B) x p) s) q = 0 := by
      intro p q s
      have hdf := ((hBat.fderiv_right top_succ_le_top).differentiableAt
        one_le_top_smooth).hasFDerivAt
      have h1a : HasFDerivAt (fun z => fderiv ℝ B z q)
          ((fderiv ℝ (fderiv ℝ B) x).flip q) x :=
        (hdf.clm_apply (hasFDerivAt_const q x)).congr_fderiv (by ext z; simp)
      have h1 : HasFDerivAt (fun z => (fderiv ℝ B z q) s)
          (((fderiv ℝ (fderiv ℝ B) x).flip q).flip s) x :=
        (h1a.clm_apply (hasFDerivAt_const s x)).congr_fderiv (by ext z; simp)
      have h2a : HasFDerivAt (fun z => fderiv ℝ B z s)
          ((fderiv ℝ (fderiv ℝ B) x).flip s) x :=
        (hdf.clm_apply (hasFDerivAt_const s x)).congr_fderiv (by ext z; simp)
      have h2' : HasFDerivAt (fun z => (fderiv ℝ B z s) q)
          (((fderiv ℝ (fderiv ℝ B) x).flip s).flip q) x :=
        (h2a.clm_apply (hasFDerivAt_const q x)).congr_fderiv (by ext z; simp)
      have hsum := h1.fun_add h2'
      have hev : (fun z => (fderiv ℝ B z q) s + (fderiv ℝ B z s) q) =ᶠ[nhds x]
          fun _ => (0 : Vec d) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => hskew_f z hz q s
      have hz : HasFDerivAt (fun z => (fderiv ℝ B z q) s + (fderiv ℝ B z s) q)
          (0 : Vec d →L[ℝ] Vec d) x :=
        (hasFDerivAt_const (0 : Vec d) x).congr_of_eventuallyEq hev
      have heq := hsum.unique hz
      have happ := congrFun (congrArg DFunLike.coe heq) p
      simpa using happ
    have e1 := hskew2 a b c
    have e2' : ((fderiv ℝ (fderiv ℝ B) x b) c) a + ((fderiv ℝ (fderiv ℝ B) x a) b) c = 0 := by
      have := hskew2 b c a; rwa [hsym b a] at this
    have e3' : ((fderiv ℝ (fderiv ℝ B) x a) c) b + ((fderiv ℝ (fderiv ℝ B) x b) c) a = 0 := by
      have := hskew2 c a b; rwa [hsym c a, hsym c b] at this
    have h2T : (2 : ℝ) • ((fderiv ℝ (fderiv ℝ B) x a) b) c = 0 := by
      calc (2 : ℝ) • ((fderiv ℝ (fderiv ℝ B) x a) b) c
          = (((fderiv ℝ (fderiv ℝ B) x a) b) c + ((fderiv ℝ (fderiv ℝ B) x a) c) b) +
            (((fderiv ℝ (fderiv ℝ B) x b) c) a + ((fderiv ℝ (fderiv ℝ B) x a) b) c) -
            (((fderiv ℝ (fderiv ℝ B) x a) c) b + ((fderiv ℝ (fderiv ℝ B) x b) c) a) := by module
        _ = 0 + 0 - 0 := by rw [e1, e2', e3']
        _ = 0 := by simp
    exact (smul_eq_zero.mp h2T).resolve_left (by norm_num)
  intro x hx u v w
  have hBat : ContDiffAt ℝ (⊤ : ℕ∞) B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hskew_c : ∀ a b : Vec d, christoffel B x a b = -christoffel B x b a := by
    intro a b
    have hs := hS x hx a b
    simp only [symChristoffel, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have ht_eq : ∀ a b : Vec d, torsion B x a b = (2 : ℝ) • christoffel B x a b := by
    intro a b
    rw [torsion, hskew_c b a, sub_neg_eq_add, two_smul]
  have hfd_c : ∀ a b : Vec d,
      fderiv ℝ (fun z => christoffel B z a b) x u =
        -christoffel B x u (christoffel B x a b) := by
    intro a b
    rw [fderiv_christoffel hBat (hu x hx) u a b, hd2_zero x hx u a b, map_zero, add_zero]
  have hd_vw : DifferentiableAt ℝ (fun z => christoffel B z v w) x :=
    ((contDiffOn_christoffel Metric.isOpen_ball hB hu v w).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
  have hd_wv : DifferentiableAt ℝ (fun z => christoffel B z w v) x :=
    ((contDiffOn_christoffel Metric.isOpen_ball hB hu w v).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
  have hfd_t : fderiv ℝ (fun z => torsion B z v w) x u =
      -christoffel B x u (torsion B x v w) := by
    change fderiv ℝ (fun z => christoffel B z v w - christoffel B z w v) x u = _
    rw [(hd_vw.hasFDerivAt.fun_sub hd_wv.hasFDerivAt).fderiv]
    simp only [sub_apply, hfd_c v w, hfd_c w v, torsion, christoffel_sub_v]
    abel
  simp only [covDerivTorsion, hfd_t, neg_add_cancel, zero_sub]
  rw [ht_eq u v, ht_eq u w, torsion_smul_left, torsion_smul_right]
  module

/-- Contraction lemma for the radial matrix ODE `t • f'(t) + f(t) + f(t)^2 = 0` on `[0, 1]`. -/
private lemma radial_matrix_ode_zero {d : ℕ} {f f' : ℝ → EndVec d}
    (hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • f' t + f t + f t * f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    fun t ht => (hfd t ht).continuousAt.continuousWithinAt
  set g : ℝ → EndVec d := fun t => t • f t
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (-(f t * f t)) t := by
    intro t ht
    have h1 : HasDerivAt g (t • f' t + (1 : ℝ) • f t) t :=
      (hasDerivAt_id t).fun_smul (hfd t ht)
    have h2 : t • f' t + (1 : ℝ) • f t = -(f t * f t) := by
      rw [one_smul]
      exact eq_neg_of_add_eq_zero_left (hode t ht)
    rwa [h2] at h1
  have h0_cont : ContinuousAt (fun t => ‖f t‖) 0 :=
    continuous_norm.continuousAt.comp (hfd 0 (by simp)).continuousAt
  have h0_lt : ‖f 0‖ < (2 : ℝ)⁻¹ := by rw [hf0, norm_zero]; norm_num
  have hev0 : ∀ᶠ t in nhds (0 : ℝ), ‖f t‖ < (2 : ℝ)⁻¹ :=
    h0_cont.eventually (gt_mem_nhds h0_lt)
  rw [Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev0
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) one_pos
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hf_small : ∀ t ∈ Set.Icc (0 : ℝ) δ, ‖f t‖ ≤ (2 : ℝ)⁻¹ := by
    intro t ht
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
    exact le_of_lt (hδ₀ hdist)
  have hzero_delta : ∀ t ∈ Set.Icc (0 : ℝ) δ, f t = 0 := by
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr (le_of_lt hδ_pos)⟩
        (continuous_norm.comp_continuousOn (hf_cont.mono (Set.Icc_subset_Icc_right hδ_le)))
    set K : ℝ := ‖f s₀‖
    have hK_le_half : K ≤ (2 : ℝ)⁻¹ := hf_small s₀ hs₀_mem
    have hK_zero : K = 0 := by
      by_cases hs0 : s₀ = 0
      · simp [K, hs0, hf0]
      · have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs0)
        have hsub : Set.Icc (0 : ℝ) s₀ ⊆ Set.Icc (0 : ℝ) 1 :=
          Set.Icc_subset_Icc_right (hs₀_mem.2.trans hδ_le)
        have hmvi : ‖g s₀ - g 0‖ ≤ (K * K) * ‖s₀ - 0‖ := by
          refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht => (hgd t (hsub ht)).hasDerivWithinAt) (fun t ht => ?_)
            (convex_Icc 0 s₀) (Set.left_mem_Icc.mpr hs₀_mem.1) (Set.right_mem_Icc.mpr hs₀_mem.1)
          have hft_le : ‖f t‖ ≤ K := hs₀_max ⟨ht.1, ht.2.trans hs₀_mem.2⟩
          calc ‖-(f t * f t)‖ = ‖f t * f t‖ := norm_neg _
            _ ≤ ‖f t‖ * ‖f t‖ := norm_mul_le _ _
            _ ≤ K * K := mul_le_mul hft_le hft_le (norm_nonneg _) (norm_nonneg _)
        have hgs0 : ‖g s₀ - g 0‖ = s₀ * K := by
          simp [g, norm_smul, Real.norm_of_nonneg hs₀_mem.1, K]
        have hs0_norm : ‖s₀ - (0 : ℝ)‖ = s₀ := by
          simp [Real.norm_of_nonneg hs₀_mem.1]
        rw [hgs0, hs0_norm] at hmvi
        have hK_nn : 0 ≤ K := norm_nonneg (f s₀)
        by_contra hKne
        have hKp : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hKne)
        have h1K : 0 < 1 - K := by linarith
        have hpos : 0 < s₀ * (K * (1 - K)) := mul_pos hs0_pos (mul_pos hKp h1K)
        linarith
    intro t ht
    have hle : ‖f t‖ ≤ 0 := hK_zero ▸ hs₀_max ht
    exact norm_le_zero_iff.mp hle
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, f s = 0}
  have hS_ne : S.Nonempty := ⟨δ, ⟨le_of_lt hδ_pos, hδ_le⟩, hzero_delta⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_ge : δ ≤ t₀ := le_csSup hS_bdd ⟨⟨le_of_lt hδ_pos, hδ_le⟩, hzero_delta⟩
  have ht₀_le : t₀ ≤ 1 := csSup_le hS_ne fun t ht => ht.1.2
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ_pos ht₀_ge
  have hf_zero_t0 : ∀ s ∈ Set.Icc (0 : ℝ) t₀, f s = 0 := by
    intro s hs
    by_cases hslt : s < t₀
    · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hslt
      exact htS.2 s ⟨hs.1, le_of_lt hst⟩
    · have hseq : s = t₀ := le_antisymm hs.2 (le_of_not_gt hslt)
      subst hseq
      have hcont_t0 : ContinuousAt f t₀ := (hfd t₀ ⟨le_of_lt ht₀_pos, ht₀_le⟩).continuousAt
      by_contra hne
      have hev := hcont_t0.eventually_ne hne
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨η, hη_pos, hη⟩ := hev
      set s₁ := max (t₀ - η / 2) 0
      have hs₁_lt : s₁ < t₀ := max_lt (by linarith) ht₀_pos
      have hs₁_dist : dist s₁ t₀ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        have : t₀ - η / 2 ≤ s₁ := le_max_left _ _
        linarith
      obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hs₁_lt
      exact hη hs₁_dist (htS.2 s₁ ⟨le_max_right _ _, le_of_lt hst⟩)
  have ht₀_eq : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le hne
    have hcont_n : ContinuousAt (fun t => ‖f t‖) t₀ :=
      continuous_norm.continuousAt.comp (hfd t₀ ⟨le_of_lt ht₀_pos, ht₀_le⟩).continuousAt
    have hlt_half : ‖f t₀‖ < (2 : ℝ)⁻¹ := by
      rw [hf_zero_t0 t₀ ⟨le_of_lt ht₀_pos, le_refl t₀⟩, norm_zero]; norm_num
    have hev := hcont_n.eventually (gt_mem_nhds hlt_half)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    set ε : ℝ := min (min (η / 2) (1 - t₀)) (t₀ / 2)
    have hε_pos : 0 < ε :=
      lt_min (lt_min (half_pos hη_pos) (sub_pos.mpr ht₀_lt)) (half_pos ht₀_pos)
    have hε_le_1 : ε ≤ 1 - t₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht1_le : t₀ + ε ≤ 1 := by linarith
    have hε_le_t0 : ε ≤ t₀ / 2 := min_le_right _ _
    have hε_le_eta : ε ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩
        (continuous_norm.comp_continuousOn
          (hf_cont.mono (Set.Icc_subset_Icc (le_of_lt ht₀_pos) ht1_le)))
    set K : ℝ := ‖f s₀‖
    have hK_le_half : K ≤ (2 : ℝ)⁻¹ := by
      have hd : dist s₀ t₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₀_mem.1)]
        linarith [hs₀_mem.2]
      exact le_of_lt (hη hd)
    have hsub : Set.Icc t₀ s₀ ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (le_of_lt ht₀_pos) (hs₀_mem.2.trans ht1_le)
    have hmvi : ‖g s₀ - g t₀‖ ≤ (K * K) * ‖s₀ - t₀‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hgd t (hsub ht)).hasDerivWithinAt) (fun t ht => ?_)
        (convex_Icc t₀ s₀) (Set.left_mem_Icc.mpr hs₀_mem.1) (Set.right_mem_Icc.mpr hs₀_mem.1)
      have hft_le : ‖f t‖ ≤ K := hs₀_max ⟨ht.1, ht.2.trans hs₀_mem.2⟩
      calc ‖-(f t * f t)‖ = ‖f t * f t‖ := norm_neg _
        _ ≤ ‖f t‖ * ‖f t‖ := norm_mul_le _ _
        _ ≤ K * K := mul_le_mul hft_le hft_le (norm_nonneg _) (norm_nonneg _)
    have hgt0 : g t₀ = 0 := by simp [g, hf_zero_t0 t₀ ⟨le_of_lt ht₀_pos, le_refl t₀⟩]
    have hgs0 : ‖g s₀ - g t₀‖ = s₀ * K := by
      rw [hgt0, sub_zero]
      simp [g, norm_smul, Real.norm_of_nonneg (le_trans (le_of_lt ht₀_pos) hs₀_mem.1), K]
    have hnorm_sub : ‖s₀ - t₀‖ = s₀ - t₀ := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs₀_mem.1)]
    rw [hgs0, hnorm_sub] at hmvi
    have hK_nn : 0 ≤ K := norm_nonneg (f s₀)
    have hK_zero : K = 0 := by
      have h1 : (K * K) * (s₀ - t₀) ≤ (2 : ℝ)⁻¹ * K * (t₀ / 2) := by
        have hs_sub : s₀ - t₀ ≤ t₀ / 2 := by linarith [hs₀_mem.2]
        have hs_nn : 0 ≤ s₀ - t₀ := sub_nonneg.mpr hs₀_mem.1
        nlinarith
      have h2 : t₀ * K ≤ s₀ * K := mul_le_mul_of_nonneg_right hs₀_mem.1 hK_nn
      nlinarith
    have hzero_ext : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ + ε), f s = 0 := by
      intro s hs
      by_cases hle : s ≤ t₀
      · exact hf_zero_t0 s ⟨hs.1, hle⟩
      · have hle0 : ‖f s‖ ≤ 0 := hK_zero ▸ hs₀_max ⟨le_of_not_ge hle, hs.2⟩
        exact norm_le_zero_iff.mp hle0
    have hmemS : t₀ + ε ∈ S := ⟨⟨by linarith, ht1_le⟩, hzero_ext⟩
    linarith [le_csSup hS_bdd hmemS]
  rw [← ht₀_eq]
  exact hf_zero_t0

private lemma symCurvatureZero_implies_symChristoffel_zero {d : ℕ} {B : Vec d → EndVec d}
    {r : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hrad : ∀ x ∈ Metric.ball 0 r, christoffel B x x x = 0)
    (hR : ∀ x ∈ Metric.ball 0 r, ∀ u v w : Vec d, symCurvature B x u v w = 0) :
    ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d, symChristoffel B x u v = 0 := by
  have hS_sym : ∀ x u v, symChristoffel B x u v = symChristoffel B x v u := fun x u v => by
    simp [symChristoffel, add_comm]
  have hS_add_u : ∀ x u₁ u₂ v,
      symChristoffel B x (u₁ + u₂) v = symChristoffel B x u₁ v + symChristoffel B x u₂ v := by
    intro x u₁ u₂ v
    simp only [symChristoffel, christoffel_linear_u, christoffel_linear_v]
    module
  have hS_smul_u : ∀ x (c : ℝ) u v,
      symChristoffel B x (c • u) v = c • symChristoffel B x u v := by
    intro x c u v
    simp only [symChristoffel, christoffel_smul_u, christoffel_smul_v]
    module
  have hS_add_v : ∀ x u v₁ v₂,
      symChristoffel B x u (v₁ + v₂) = symChristoffel B x u v₁ + symChristoffel B x u v₂ := by
    intro x u v₁ v₂; rw [hS_sym x u, hS_add_u, hS_sym x v₁, hS_sym x v₂]
  have hS_smul_v : ∀ x (c : ℝ) u v,
      symChristoffel B x u (c • v) = c • symChristoffel B x u v := by
    intro x c u v; rw [hS_sym x u, hS_smul_u, hS_sym x v]
  have hS_rad : ∀ x ∈ Metric.ball 0 r, symChristoffel B x x x = 0 := fun x hx => by
    simp [symChristoffel, hrad x hx]
  have hS_expand : ∀ x u v : Vec d,
      symChristoffel B x u v =
        ∑ i : Fin d, ∑ j : Fin d, (u i * v j) •
          symChristoffel B x (Pi.single i 1) (Pi.single j 1) := by
    intro x u v
    have hdec : ∀ a : Vec d, a = ∑ i : Fin d, a i • Pi.single i (1 : ℝ) := by
      intro a; ext k; simp [Pi.single_apply]
    conv_lhs => rw [hdec u, hdec v]
    have hsumL : ∀ (s : Finset (Fin d)) (g : Fin d → Vec d) (b : Vec d),
        symChristoffel B x (∑ i ∈ s, g i) b = ∑ i ∈ s, symChristoffel B x (g i) b := by
      intro s g b
      induction s using Finset.cons_induction with
      | empty => simp [symChristoffel, christoffel]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hS_add_u, ih]
    have hsumR : ∀ (s : Finset (Fin d)) (a : Vec d) (g : Fin d → Vec d),
        symChristoffel B x a (∑ j ∈ s, g j) = ∑ j ∈ s, symChristoffel B x a (g j) := by
      intro s a g
      induction s using Finset.cons_induction with
      | empty => simp [symChristoffel, christoffel]
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, hS_add_v, ih]
    rw [hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS_smul_u, hS_smul_v, smul_smul]
  have hd_Sxx : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d,
      fderiv ℝ (fun z => symChristoffel B z x x) x w + (2 : ℝ) • symChristoffel B x w x = 0 := by
    intro x hx w
    have hd_ij : ∀ i j : Fin d, DifferentiableAt ℝ
        (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x := fun i j =>
      ((contDiffOn_symChristoffel Metric.isOpen_ball hB hu _ _).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
    have hfun : (fun z => symChristoffel B z z z) =
        fun z => ∑ i : Fin d, ∑ j : Fin d,
          (z i * z j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
      funext z; exact hS_expand z z z
    have hd_tot : HasFDerivAt (fun z => symChristoffel B z z z)
        (∑ i : Fin d, ∑ j : Fin d,
          ((x i * x j) • fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x +
            ((x i • coordCLM j + x j • coordCLM i).smulRight
              (symChristoffel B x (Pi.single i 1) (Pi.single j 1))))) x := by
      rw [hfun]
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hmul := ((coordCLM i).hasFDerivAt (x := x)).fun_mul ((coordCLM j).hasFDerivAt (x := x))
      exact (hmul.fun_smul (hd_ij i j).hasFDerivAt).congr_fderiv
        (by
          ext a k
          simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordCLM_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    have hev : (fun z => symChristoffel B z z z) =ᶠ[nhds x] fun _ => (0 : Vec d) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => hS_rad z hz
    have hzero : HasFDerivAt (fun z => symChristoffel B z z z) (0 : Vec d →L[ℝ] Vec d) x :=
      (hasFDerivAt_const (0 : Vec d) x).congr_of_eventuallyEq hev
    have heq := hd_tot.unique hzero
    have happ := congrFun (congrArg DFunLike.coe heq) w
    have hfd_xx : fderiv ℝ (fun z => symChristoffel B z x x) x w =
        ∑ i : Fin d, ∑ j : Fin d, (x i * x j) •
          fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x w := by
      have hfx : (fun z => symChristoffel B z x x) =
          fun z => ∑ i : Fin d, ∑ j : Fin d,
            (x i * x j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
        funext z; exact hS_expand z x x
      rw [hfx]
      have hd_all : HasFDerivAt
          (fun z => ∑ i : Fin d, ∑ j : Fin d,
            (x i * x j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1))
          (∑ i : Fin d, ∑ j : Fin d, (x i * x j) •
            fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x) x :=
        HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
          (hd_ij i j).hasFDerivAt.const_smul (x i * x j)
      rw [hd_all.fderiv]
      simp
    simp only [zero_apply, sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordCLM_apply,
      smul_eq_mul] at happ
    simp only [Finset.sum_add_distrib, add_smul] at happ
    rw [← hfd_xx] at happ
    have hterm1 : (∑ i : Fin d, ∑ j : Fin d, (x i * w j) •
        symChristoffel B x (Pi.single i 1) (Pi.single j 1)) = symChristoffel B x w x := by
      rw [← hS_expand x x w, hS_sym]
    have hterm2 : (∑ i : Fin d, ∑ j : Fin d, (x j * w i) •
        symChristoffel B x (Pi.single i 1) (Pi.single j 1)) = symChristoffel B x w x := by
      rw [hS_expand x w x]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [hterm1, hterm2] at happ
    rw [show fderiv ℝ (fun z => symChristoffel B z x x) x w + (2 : ℝ) • symChristoffel B x w x =
        fderiv ℝ (fun z => symChristoffel B z x x) x w +
          (symChristoffel B x w x + symChristoffel B x w x) by module, happ]
  let M : Vec d → EndVec d := fun x =>
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (x j * (symChristoffel B x (Pi.single i 1) (Pi.single j 1) k)) • elemEnd k i
  have hM_apply : ∀ x u : Vec d, M x u = symChristoffel B x u x := by
    intro x u
    ext k
    simp only [M, sum_apply, smul_apply, elemEnd_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hS_expand x u x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    trans (∑ i : Fin d, ∑ j : Fin d,
        x j * symChristoffel B x (Pi.single i 1) (Pi.single j 1) k * u i)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_ite_eq]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hM_smooth : ContDiffOn ℝ (⊤ : ℕ∞) M (Metric.ball 0 r) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec d => x j) (Metric.ball 0 r) :=
      (coordCLM j).contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => symChristoffel B x (Pi.single i 1) (Pi.single j 1) k) (Metric.ball 0 r) :=
      (coordCLM k).contDiff.comp_contDiffOn
        (contDiffOn_symChristoffel Metric.isOpen_ball hB hu _ _)
    exact (hc1.mul hc2).smul (contDiffOn_const (c := elemEnd k i))
  have hM_zero : ∀ v ∈ Metric.ball 0 r, M v = 0 := by
    intro v hv
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ Metric.ball 0 r := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact lt_of_le_of_lt (by nlinarith [norm_nonneg v, ht.2]) hv
    set f : ℝ → EndVec d := fun t => M (t • v)
    set f' : ℝ → EndVec d := fun t => fderiv ℝ M (t • v) v
    have hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
      intro t ht
      have hMt : DifferentiableAt ℝ M (t • v) :=
        (hM_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))).differentiableAt
          one_le_top_smooth
      have := hMt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
      simpa only [Function.comp_def, id_eq, one_smul] using this
    have hf0 : f 0 = 0 := by
      ext u k
      simp only [f, zero_smul, zero_apply, Pi.zero_apply]
      rw [hM_apply, show (0 : Vec d) = (0 : ℝ) • (0 : Vec d) by simp, hS_smul_v, zero_smul]
      rfl
    have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • f' t + f t + f t * f t = 0 := by
      intro t ht
      set x := t • v
      have hx : x ∈ Metric.ball 0 r := hmem t ht
      ext u k
      suffices hvec : (t • f' t + f t + f t * f t) u = 0 by
        simp [hvec]
      have hfd_M : (t • f' t) u = fderiv ℝ (fun z => M z u) x x := by
        have hMt : DifferentiableAt ℝ M x :=
          (hM_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
            one_le_top_smooth
        have h1 : HasFDerivAt (fun z => M z u) ((fderiv ℝ M x).flip u) x :=
          (hMt.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).congr_fderiv (by ext a; simp)
        rw [h1.fderiv]
        simp [f', x]
      change (t • f' t) u + M x u + M x (M x u) = 0
      rw [hfd_M]
      have hfd_Suz : fderiv ℝ (fun z => M z u) x x =
          fderiv ℝ (fun z => symChristoffel B z u x) x x + symChristoffel B x u x := by
        have hfun : (fun z => M z u) =
            fun z => ∑ i : Fin d, ∑ j : Fin d,
              (u i * z j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
          funext z; rw [hM_apply, hS_expand z u z]
        have hd_ij : ∀ i j : Fin d, DifferentiableAt ℝ
            (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x := fun i j =>
          ((contDiffOn_symChristoffel Metric.isOpen_ball hB hu _ _).contDiffAt
            (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
        have htot : HasFDerivAt (fun z => M z u)
            (∑ i : Fin d, ∑ j : Fin d,
              ((u i * x j) •
                fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x +
                (u i • coordCLM j).smulRight
                  (symChristoffel B x (Pi.single i 1) (Pi.single j 1)))) x := by
          rw [hfun]
          refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
          have hsc : HasFDerivAt (fun z : Vec d => u i * z j) (u i • coordCLM j) x :=
            (coordCLM j).hasFDerivAt.const_mul (u i)
          exact (hsc.fun_smul (hd_ij i j).hasFDerivAt).congr_fderiv (by ext a; simp)
        rw [htot.fderiv]
        simp only [sum_apply, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, coordCLM_apply, Finset.sum_add_distrib]
        congr 1
        · have hfx : (fun z => symChristoffel B z u x) =
              fun z => ∑ i : Fin d, ∑ j : Fin d,
                (u i * x j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
            funext z; exact hS_expand z u x
          rw [hfx]
          have hd_all : HasFDerivAt
              (fun z => ∑ i : Fin d, ∑ j : Fin d,
                (u i * x j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1))
              (∑ i : Fin d, ∑ j : Fin d, (u i * x j) •
                fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x) x :=
            HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
              (hd_ij i j).hasFDerivAt.const_smul (u i * x j)
          rw [hd_all.fderiv]
          simp
        · exact (hS_expand x u x).symm
      rw [hfd_Suz, hM_apply, hM_apply]
      have hcurv := hR x hx x u x
      simp only [symCurvature, hS_rad x hx] at hcurv
      have hS_u0 : symChristoffel B x u 0 = 0 := by
        conv_lhs => rw [show (0 : Vec d) = (0 : ℝ) • (0 : Vec d) by simp]
        rw [hS_smul_v, zero_smul]
      rw [hS_u0, sub_zero] at hcurv
      have hfd_eq : fderiv ℝ (fun z => symChristoffel B z x x) x u =
          -((2 : ℝ) • symChristoffel B x u x) := eq_neg_of_add_eq_zero_left (hd_Sxx x hx u)
      rw [hfd_eq, sub_neg_eq_add, hS_sym x x (symChristoffel B x u x)] at hcurv
      simpa [two_smul, add_assoc] using hcurv
    have h1 := radial_matrix_ode_zero hfd hf0 hode 1 (by simp)
    simpa [f] using h1
  have hS_x_zero : ∀ x ∈ Metric.ball 0 r, ∀ u : Vec d, symChristoffel B x u x = 0 := by
    intro x hx u
    rw [← hM_apply, hM_zero x hx]
    rfl
  have hd_Sxv : ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d,
      fderiv ℝ (fun z => symChristoffel B z x v) x u + symChristoffel B x u v = 0 := by
    intro x hx u v
    have hd_ij : ∀ i j : Fin d, DifferentiableAt ℝ
        (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x := fun i j =>
      ((contDiffOn_symChristoffel Metric.isOpen_ball hB hu _ _).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_le_top_smooth
    have hfun : (fun z => symChristoffel B z z v) =
        fun z => ∑ i : Fin d, ∑ j : Fin d,
          (z i * v j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
      funext z; exact hS_expand z z v
    have htot : HasFDerivAt (fun z => symChristoffel B z z v)
        (∑ i : Fin d, ∑ j : Fin d,
          ((x i * v j) •
            fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x +
            (v j • coordCLM i).smulRight
              (symChristoffel B x (Pi.single i 1) (Pi.single j 1)))) x := by
      rw [hfun]
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hsc : HasFDerivAt (fun z : Vec d => z i * v j) (v j • coordCLM i) x := by
        have := (coordCLM i).hasFDerivAt.fun_mul (hasFDerivAt_const (v j) x)
        exact this.congr_fderiv (by ext a; simp)
      exact (hsc.fun_smul (hd_ij i j).hasFDerivAt).congr_fderiv (by ext a; simp)
    have hev : (fun z => symChristoffel B z z v) =ᶠ[nhds x] fun _ => (0 : Vec d) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => by
        dsimp only
        rw [hS_sym, hS_x_zero z hz v]
    have hzero : HasFDerivAt (fun z => symChristoffel B z z v) (0 : Vec d →L[ℝ] Vec d) x :=
      (hasFDerivAt_const (0 : Vec d) x).congr_of_eventuallyEq hev
    have heq := htot.unique hzero
    have happ := congrFun (congrArg DFunLike.coe heq) u
    simp only [zero_apply, sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordCLM_apply,
      smul_eq_mul, Finset.sum_add_distrib] at happ
    have hfx : fderiv ℝ (fun z => symChristoffel B z x v) x u =
        ∑ i : Fin d, ∑ j : Fin d, (x i * v j) •
          fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x u := by
      have hfun2 : (fun z => symChristoffel B z x v) =
          fun z => ∑ i : Fin d, ∑ j : Fin d,
            (x i * v j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1) := by
        funext z; exact hS_expand z x v
      rw [hfun2]
      have hd_all : HasFDerivAt
          (fun z => ∑ i : Fin d, ∑ j : Fin d,
            (x i * v j) • symChristoffel B z (Pi.single i 1) (Pi.single j 1))
          (∑ i : Fin d, ∑ j : Fin d, (x i * v j) •
            fderiv ℝ (fun z => symChristoffel B z (Pi.single i 1) (Pi.single j 1)) x) x :=
        HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
          (hd_ij i j).hasFDerivAt.const_smul (x i * v j)
      rw [hd_all.fderiv]
      simp
    have hterm : (∑ i : Fin d, ∑ j : Fin d, (v j * u i) •
        symChristoffel B x (Pi.single i 1) (Pi.single j 1)) = symChristoffel B x u v := by
      rw [hS_expand x u v]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [← hfx, hterm] at happ
    exact happ
  intro x hx u v
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ Metric.ball 0 r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact lt_of_le_of_lt (by nlinarith [norm_nonneg x, ht.2]) hx
  set h : ℝ → Vec d := fun t => t • symChristoffel B (t • x) u v
  have hhd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h 0 t := by
    intro t ht
    set z := t • x
    have hz : z ∈ Metric.ball 0 r := hmem t ht
    have hdS : DifferentiableAt ℝ (fun y => symChristoffel B y u v) z :=
      ((contDiffOn_symChristoffel Metric.isOpen_ball hB hu u v).contDiffAt
        (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_le_top_smooth
    have h1 : HasDerivAt (fun s => symChristoffel B (s • x) u v)
        (fderiv ℝ (fun y => symChristoffel B y u v) z x) t := by
      have := hdS.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      simpa only [Function.comp_def, id_eq, one_smul] using this
    have h2 : HasDerivAt h
        (t • fderiv ℝ (fun y => symChristoffel B y u v) z x + (1 : ℝ) • symChristoffel B z u v) t :=
      (hasDerivAt_id t).fun_smul h1
    have hcurv := hR z hz z u v
    simp only [symCurvature] at hcurv
    have hz1 : symChristoffel B z z (symChristoffel B z u v) = 0 := by
      rw [hS_sym, hS_x_zero z hz]
    have hz2 : symChristoffel B z u (symChristoffel B z z v) = 0 := by
      rw [hS_sym z z v, hS_x_zero z hz v]
      conv_lhs => rw [show (0 : Vec d) = (0 : ℝ) • (0 : Vec d) by simp]
      rw [hS_smul_v, zero_smul]
    rw [hz1, hz2, add_zero, sub_zero] at hcurv
    have hdxv : fderiv ℝ (fun y => symChristoffel B y z v) z u = -symChristoffel B z u v :=
      eq_neg_of_add_eq_zero_left (hd_Sxv z hz u v)
    rw [hdxv, sub_neg_eq_add] at hcurv
    have hval : t • fderiv ℝ (fun y => symChristoffel B y u v) z x +
        (1 : ℝ) • symChristoffel B z u v = 0 := by
      rw [one_smul, ← map_smul]
      exact hcurv
    rwa [hval] at h2
  simpa [h] using is_const_of_hasDerivAt_zero hhd

/-! ### Part E: Projective Rigidity (`d ≤ 1`, `d = 2`, and `d ≥ 2`) -/

private lemma symmetric_bilinear_parallel {d : ℕ}
    {S : Vec d → Vec d → Vec d}
    (hadd : ∀ u₁ u₂ v, S (u₁ + u₂) v = S u₁ v + S u₂ v)
    (hsmul : ∀ (c : ℝ) u v, S (c • u) v = c • S u v)
    (hsym : ∀ u v, S u v = S v u)
    (hpar : ∀ w, ∃ c : ℝ, S w w = c • w) :
    ∀ u v, S u v =
      (((d + 1 : ℝ)⁻¹ * ∑ k : Fin d, S u (Pi.single k 1) k) • v) +
      (((d + 1 : ℝ)⁻¹ * ∑ k : Fin d, S v (Pi.single k 1) k) • u) := by
  have hS0l : ∀ v, S 0 v = 0 := fun v => by
    have h0 : (0 : Vec d) = (0 : ℝ) • (0 : Vec d) := by simp
    conv_lhs => rw [h0]
    rw [hsmul, zero_smul]
  have hS0r : ∀ u, S u 0 = 0 := fun u => by rw [hsym, hS0l]
  have hadd_r : ∀ u v₁ v₂, S u (v₁ + v₂) = S u v₁ + S u v₂ := fun u v₁ v₂ => by
    rw [hsym u, hadd, hsym v₁, hsym v₂]
  have hsmul_r : ∀ (c : ℝ) u v, S u (c • v) = c • S u v := fun c u v => by
    rw [hsym u, hsmul, hsym v]
  have hsub_l : ∀ u₁ u₂ v, S (u₁ - u₂) v = S u₁ v - S u₂ v := fun u₁ u₂ v => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ u₂, hadd, hsmul, neg_one_smul, ← sub_eq_add_neg]
  have hsub_r : ∀ u v₁ v₂, S u (v₁ - v₂) = S u v₁ - S u v₂ := fun u v₁ v₂ => by
    rw [hsym u, hsub_l, hsym v₁, hsym v₂]
  classical
  let lam : Vec d → ℝ := fun w => if h : w = 0 then 0 else Classical.choose (hpar w)
  have hlam : ∀ w, S w w = lam w • w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [lam, hS0l]
    · simp only [lam, dif_neg hw]; exact Classical.choose_spec (hpar w)
  have hlam_smul : ∀ (c : ℝ) w, lam (c • w) = c * lam w := by
    intro c w
    by_cases hc : c = 0
    · subst hc; simp [lam]
    · by_cases hw : w = 0
      · subst hw; simp [lam]
      · have hcw : c • w ≠ 0 := smul_ne_zero hc hw
        have h1 : lam (c • w) • (c • w) = (c * lam w) • (c • w) := by
          rw [← hlam (c • w), hsmul, hsmul_r, hlam w]
          module
        exact smul_left_injective ℝ hcw h1
  have hlam_add_and_pol : ∀ u v : Vec d,
      lam (u + v) = lam u + lam v ∧
      S u v = ((2 : ℝ)⁻¹ * lam u) • v + ((2 : ℝ)⁻¹ * lam v) • u := by
    intro u v
    by_cases hdep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0
    · obtain ⟨a, b, hab, hcomb⟩ := hdep
      rcases hab with ha | hb
      · have hu : u = (-a⁻¹ * b) • v := by
          have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hcomb
          have h2 := congrArg (fun z : Vec d => a⁻¹ • z) h1
          simpa [smul_smul, inv_mul_cancel₀ ha, neg_mul] using h2
        rw [hu]
        constructor
        · rw [show (-a⁻¹ * b) • v + v = (-a⁻¹ * b + 1) • v by module,
            hlam_smul, hlam_smul]; ring
        · rw [hsmul, hlam v, hlam_smul]; module
      · have hv : v = (-b⁻¹ * a) • u := by
          have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hcomb
          have h2 := congrArg (fun z : Vec d => b⁻¹ • z) h1
          simpa [smul_smul, inv_mul_cancel₀ hb, neg_mul] using h2
        rw [hv]
        constructor
        · rw [show u + (-b⁻¹ * a) • u = (1 + -b⁻¹ * a) • u by module,
            hlam_smul, hlam_smul]; ring
        · rw [hsmul_r, hlam u, hlam_smul]; module
    · have hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        by_contra h
        push Not at h
        by_cases ha : a = 0
        · exact hdep ⟨a, b, Or.inr (h ha), hab⟩
        · exact hdep ⟨a, b, Or.inl ha, hab⟩
      have hplus : S (u + v) (u + v) = S u u + (2 : ℝ) • S u v + S v v := by
        rw [hadd, hadd_r, hadd_r, hsym v u]; module
      have hminus : S (u - v) (u - v) = S u u - (2 : ℝ) • S u v + S v v := by
        rw [hsub_l, hsub_r, hsub_r, hsym v u]; module
      have hsum : S (u + v) (u + v) + S (u - v) (u - v) = (2 : ℝ) • S u u + (2 : ℝ) • S v v := by
        rw [hplus, hminus]; module
      rw [hlam (u + v), hlam (u - v), hlam u, hlam v] at hsum
      have hcomb : (lam (u + v) + lam (u - v) - 2 * lam u) • u +
          (lam (u + v) - lam (u - v) - 2 * lam v) • v = 0 := by
        have : (lam (u + v) + lam (u - v) - 2 * lam u) • u +
            (lam (u + v) - lam (u - v) - 2 * lam v) • v =
            (lam (u + v) • (u + v) + lam (u - v) • (u - v)) -
              ((2 : ℝ) • (lam u • u) + (2 : ℝ) • (lam v • v)) := by module
        rw [this, hsum, sub_self]
      obtain ⟨heq1, heq2⟩ := hind _ _ hcomb
      have hladd : lam (u + v) = lam u + lam v := by linarith
      have hlsub : lam (u - v) = lam u - lam v := by linarith
      refine ⟨hladd, ?_⟩
      have hdiff : (4 : ℝ) • S u v = S (u + v) (u + v) - S (u - v) (u - v) := by
        rw [hplus, hminus]; module
      rw [hlam (u + v), hlam (u - v), hladd, hlsub] at hdiff
      have h4 : (4 : ℝ) • S u v =
          (4 : ℝ) • (((2 : ℝ)⁻¹ * lam u) • v + ((2 : ℝ)⁻¹ * lam v) • u) := by
        rw [hdiff]; module
      exact smul_right_injective (Vec d) (by norm_num : (4 : ℝ) ≠ 0) h4
  have hlam_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Vec d),
      lam (∑ k ∈ s, g k) = ∑ k ∈ s, lam (g k) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [lam]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, (hlam_add_and_pol _ _).1, ih]
  have hpsi_eq : ∀ u : Vec d,
      (d + 1 : ℝ)⁻¹ * ∑ k : Fin d, S u (Pi.single k 1) k = (2 : ℝ)⁻¹ * lam u := by
    intro u
    have hsum : ∑ k : Fin d, S u (Pi.single k 1) k = ((d : ℝ) + 1) * ((2 : ℝ)⁻¹ * lam u) := by
      have hterm : ∀ k : Fin d, S u (Pi.single k 1) k =
          (2 : ℝ)⁻¹ * lam u + (2 : ℝ)⁻¹ * lam (u k • Pi.single k (1 : ℝ)) := by
        intro k
        rw [(hlam_add_and_pol u (Pi.single k 1)).2, hlam_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← hlam_sum]
      have hdec : (∑ k : Fin d, u k • Pi.single k (1 : ℝ)) = u := by
        ext j; simp [Pi.single_apply]
      rw [hdec]
      ring
    rw [hsum]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]
  intro u v
  rw [hpsi_eq u, hpsi_eq v]
  exact (hlam_add_and_pol u v).2

/-- 2D Projective Rigidity Theorem: on a ball `B(0, r) ⊂ ℝ²`, any smooth flat normal-coordinate
coframe sending straight lines to pregeodesics is affine `B(x) w = w + (x₀ w₁ - x₁ w₀) • u₀`. -/
private lemma projective_rigidity_dim2 {B : Vec 2 → EndVec 2} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hB0 : B 0 = 1)
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x)
    (hpre : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec 2, ∃ c : ℝ, christoffel B x w w = c • w) :
    ∃ u₀ : Vec 2, ∀ x ∈ Metric.ball 0 r, ∀ w : Vec 2,
      B x w = w + (x 0 * w 1 - x 1 * w 0) • u₀ := by
  set e0 : Vec 2 := Pi.single 0 1
  set e1 : Vec 2 := Pi.single 1 1
  have hdec2 : ∀ w : Vec 2, w = w 0 • e0 + w 1 • e1 := by
    intro w; ext i; fin_cases i <;> simp [e0, e1]
  let u : Vec 2 → Vec 2 := fun x =>
    if x 0 ≠ 0 then (x 0)⁻¹ • (B x e1 - e1) else (-(x 1)⁻¹) • (B x e0 - e0)
  have hB_rel : ∀ x ∈ Metric.ball 0 r, x 0 • (B x e0 - e0) + x 1 • (B x e1 - e1) = 0 := by
    intro x hx
    have h1 : B x (x 0 • e0 + x 1 • e1) = x 0 • e0 + x 1 • e1 := by
      rw [← hdec2 x]; exact hBself x hx
    simp only [map_add, map_smul] at h1
    have : x 0 • (B x e0 - e0) + x 1 • (B x e1 - e1) =
        (x 0 • B x e0 + x 1 • B x e1) - (x 0 • e0 + x 1 • e1) := by module
    rw [this, h1, sub_self]
  have hu_eq0 : ∀ x ∈ Metric.ball 0 r, x 0 ≠ 0 → u x = (x 0)⁻¹ • (B x e1 - e1) := by
    intro x _ hx0; simp [u, hx0]
  have hu_eq1 : ∀ x ∈ Metric.ball 0 r, x 1 ≠ 0 → u x = (-(x 1)⁻¹) • (B x e0 - e0) := by
    intro x hx hx1
    by_cases hx0 : x 0 = 0
    · simp [u, hx0]
    · simp only [u, if_pos hx0]
      have hrel := hB_rel x hx
      have h1 : x 0 • (B x e0 - e0) = -(x 1 • (B x e1 - e1)) := eq_neg_of_add_eq_zero_left hrel
      have h2 := congrArg (fun z : Vec 2 => (-(x 0)⁻¹ * (x 1)⁻¹) • z) h1
      have hl : (-(x 0)⁻¹ * (x 1)⁻¹) • (x 0 • (B x e0 - e0)) = (-(x 1)⁻¹) • (B x e0 - e0) := by
        rw [smul_smul]; congr 1; field_simp [hx0, hx1]
      have hr' : (-(x 0)⁻¹ * (x 1)⁻¹) • -(x 1 • (B x e1 - e1)) = (x 0)⁻¹ • (B x e1 - e1) := by
        rw [smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp [hx0, hx1]
      rw [hl, hr'] at h2
      exact h2.symm
  have hB_u : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → ∀ w : Vec 2,
      B x w = w + (x 0 * w 1 - x 1 * w 0) • u x := by
    intro x hx hxne w
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hxne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    have he0 : B x e0 = e0 - x 1 • u x := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := h01.resolve_right (not_not.mpr hx1)
        have hrel := hB_rel x hx
        rw [hx1, zero_smul, add_zero] at hrel
        have : B x e0 - e0 = 0 := (smul_eq_zero.mp hrel).resolve_left hx0
        rw [sub_eq_zero.mp this, hx1, zero_smul, sub_zero]
      · rw [hu_eq1 x hx hx1, smul_smul, mul_neg, mul_inv_cancel₀ hx1, neg_one_smul, sub_neg_eq_add]
        abel
    have he1 : B x e1 = e1 + x 0 • u x := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := h01.resolve_left (not_not.mpr hx0)
        have hrel := hB_rel x hx
        rw [hx0, zero_smul, zero_add] at hrel
        have : B x e1 - e1 = 0 := (smul_eq_zero.mp hrel).resolve_left hx1
        rw [sub_eq_zero.mp this, hx0, zero_smul, add_zero]
      · rw [hu_eq0 x hx hx0, smul_smul, mul_inv_cancel₀ hx0, one_smul]
        abel
    calc B x w = B x (w 0 • e0 + w 1 • e1) := by rw [← hdec2 w]
      _ = w 0 • (e0 - x 1 • u x) + w 1 • (e1 + x 0 • u x) := by
          rw [map_add, map_smul, map_smul, he0, he1]
      _ = (w 0 • e0 + w 1 • e1) + (x 0 * w 1 - x 1 * w 0) • u x := by module
      _ = w + (x 0 * w 1 - x 1 * w 0) • u x := by rw [← hdec2 w]
  have hu_smooth : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u x := by
    intro x hx hxne
    have hBat : ContDiffAt ℝ (⊤ : ℕ∞) B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    by_cases hx0 : x 0 ≠ 0
    · have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec 2 => (y 0)⁻¹ • (B y e1 - e1)) x :=
        (((coordCLM 0).contDiff.contDiffAt).inv hx0).smul
          ((hBat.clm_apply contDiffAt_const).sub contDiffAt_const)
      have hopen : IsOpen {y : Vec 2 | y ∈ Metric.ball 0 r ∧ y 0 ≠ 0} :=
        Metric.isOpen_ball.inter (isOpen_ne.preimage (coordCLM 0).continuous)
      refine hsm.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hx0⟩) ?_)
      intro y hy; exact hu_eq0 y hy.1 hy.2
    · push Not at hx0
      have hx1 : x 1 ≠ 0 := by
        intro h1; exact hxne (by ext i; fin_cases i <;> [exact hx0; exact h1])
      have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec 2 => (-(y 1)⁻¹) • (B y e0 - e0)) x :=
        ((((coordCLM 1).contDiff.contDiffAt).inv hx1).neg).smul
          ((hBat.clm_apply contDiffAt_const).sub contDiffAt_const)
      have hopen : IsOpen {y : Vec 2 | y ∈ Metric.ball 0 r ∧ y 1 ≠ 0} :=
        Metric.isOpen_ball.inter (isOpen_ne.preimage (coordCLM 1).continuous)
      refine hsm.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hx1⟩) ?_)
      intro y hy; exact hu_eq1 y hy.1 hy.2
  let D : Vec 2 → ℝ := fun x => 1 + x 0 * u x 1 - x 1 * u x 0
  have hD_ne : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → D x ≠ 0 := by
    intro x hx hxne
    have hdet : (endToMat (B x)).det ≠ 0 := (isUnit_endVec_iff_det_ne_zero (B x)).mp (hu x hx)
    have hdet_eq : (endToMat (B x)).det = D x := by
      rw [Matrix.det_fin_two]
      simp only [endToMat_apply, hB_u x hx hxne]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), D]
      ring
    rwa [← hdet_eq]
  -- Define partial derivative helpers
  let p0 : (Vec 2 → ℝ) → Vec 2 → ℝ := fun f x => fderiv ℝ f x e0
  let p1 : (Vec 2 → ℝ) → Vec 2 → ℝ := fun f x => fderiv ℝ f x e1
  let u0 : Vec 2 → ℝ := fun x => u x 0
  let u1 : Vec 2 → ℝ := fun x => u x 1
  let lam : Vec 2 → ℝ := fun x => ((fderiv ℝ u x) (Ring.inverse (B x) e0)) 0
  -- First, establish the 4 PDE equations Du = lam * B on punctured ball!
  have hDu_eq : ∀ x ∈ Metric.ball 0 r, x ≠ 0 →
      p0 u0 x = lam x * (1 - x 1 * u0 x) ∧
      p1 u0 x = lam x * (x 0 * u0 x) ∧
      p0 u1 x = lam x * (-x 1 * u1 x) ∧
      p1 u1 x = lam x * (1 + x 0 * u1 x) := by
    intro x hx hxne
    have hu_at : ContDiffAt ℝ (⊤ : ℕ∞) u x := hu_smooth x hx hxne
    have hBat : ContDiffAt ℝ (⊤ : ℕ∞) B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    -- Step 1: det2 (fderiv u x w) (B x w) = 0 for all w with x 0 * w 1 - x 1 * w 0 ≠ 0,
    -- hence by continuity for ALL w!
    have hdet_zero_ne : ∀ w : Vec 2, x 0 * w 1 - x 1 * w 0 ≠ 0 →
        (fderiv ℝ u x w 0) * (B x w 1) - (fderiv ℝ u x w 1) * (B x w 0) = 0 := by
      intro w hxw
      -- Differentiate y ↦ B y w = w + (y 0 * w 1 - y 1 * w 0) • u y at x in direction w!
      have hopen : IsOpen (Metric.ball (0 : Vec 2) r \ {0}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hev : (fun y => B y w) =ᶠ[nhds x] fun y => w + (y 0 * w 1 - y 1 * w 0) • u y :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hxne⟩) fun y hy => hB_u y hy.1 hy.2 w
      have hdL : HasFDerivAt (fun y => B y w) ((fderiv ℝ B x).flip w) x :=
        ((hBat.differentiableAt one_le_top_smooth).hasFDerivAt.clm_apply
          (hasFDerivAt_const w x)).congr_fderiv (by ext a; simp)
      have hsc : HasFDerivAt (fun y : Vec 2 => y 0 * w 1 - y 1 * w 0)
          (w 1 • coordCLM 0 - w 0 • coordCLM 1) x := by
        have h1 : HasFDerivAt (fun y : Vec 2 => y 0 * w 1) (w 1 • coordCLM 0) x :=
          ((coordCLM 0).hasFDerivAt.fun_mul (hasFDerivAt_const (w 1) x)).congr_fderiv
            (by ext a; simp)
        have h2 : HasFDerivAt (fun y : Vec 2 => y 1 * w 0) (w 0 • coordCLM 1) x :=
          ((coordCLM 1).hasFDerivAt.fun_mul (hasFDerivAt_const (w 0) x)).congr_fderiv
            (by ext a; simp)
        exact h1.fun_sub h2
      have hdR : HasFDerivAt (fun y => w + (y 0 * w 1 - y 1 * w 0) • u y)
          ((x 0 * w 1 - x 1 * w 0) • fderiv ℝ u x +
            (w 1 • coordCLM 0 - w 0 • coordCLM 1).smulRight (u x)) x := by
        have := (hasFDerivAt_const w x).fun_add
          (hsc.fun_smul (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt)
        exact this.congr_fderiv (by ext a; simp)
      have heq := hdL.unique (hdR.congr_of_eventuallyEq hev)
      have happ := congrFun (congrArg DFunLike.coe heq) w
      have hBw : (fderiv ℝ B x w) w = (x 0 * w 1 - x 1 * w 0) • fderiv ℝ u x w := by
        simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, sub_apply, coordCLM_apply] at happ
        have h0 : w 1 * w 0 - w 0 * w 1 = 0 := by ring
        simpa [h0] using happ
      obtain ⟨c, hc⟩ := hpre x hx w
      have hpar : (fderiv ℝ B x w) w = c • B x w := by
        have hm := congrArg (fun z => B x z) hc
        simpa only [christoffel, endVec_cancel_right (hu x hx), map_smul] using hm
      rw [hBw] at hpar
      have h0 := congrFun hpar 0
      have h1 := congrFun hpar 1
      simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
      have hprod : (x 0 * w 1 - x 1 * w 0) *
          (fderiv ℝ u x w 0 * B x w 1 - fderiv ℝ u x w 1 * B x w 0) = 0 := by
        linear_combination h0 * B x w 1 - h1 * B x w 0
      exact (mul_eq_zero.mp hprod).resolve_left hxw
    -- Extend to ALL w by continuity (since x ≠ 0, {w | x0 w1 - x1 w0 ≠ 0} is dense)!
    have hdet_zero : ∀ w : Vec 2,
        (fderiv ℝ u x w 0) * (B x w 1) - (fderiv ℝ u x w 1) * (B x w 0) = 0 := by
      intro w
      by_cases hxw : x 0 * w 1 - x 1 * w 0 ≠ 0
      · exact hdet_zero_ne w hxw
      · set q : Vec 2 := fun i => if i = 0 then -x 1 else x 0
        have hxq : x 0 * q 1 - x 1 * q 0 ≠ 0 := by
          have : x 0 * q 1 - x 1 * q 0 = x 0 ^ 2 + x 1 ^ 2 := by simp [q]; ring
          rw [this]
          intro hsum
          have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact hxne (by ext i; fin_cases i <;> assumption)
        have hcont : Continuous (fun t : ℝ =>
            (fderiv ℝ u x (w + t • q) 0) * (B x (w + t • q) 1) -
            (fderiv ℝ u x (w + t • q) 1) * (B x (w + t • q) 0)) := by
          have hlin : Continuous (fun t : ℝ => w + t • q) :=
            continuous_const.add (continuous_id.smul continuous_const)
          exact (((coordCLM 0).continuous.comp ((fderiv ℝ u x).continuous.comp hlin)).mul
            ((coordCLM 1).continuous.comp ((B x).continuous.comp hlin))).sub
            (((coordCLM 1).continuous.comp ((fderiv ℝ u x).continuous.comp hlin)).mul
            ((coordCLM 0).continuous.comp ((B x).continuous.comp hlin)))
        have hzero_t : ∀ t : ℝ, t ≠ 0 →
            (fderiv ℝ u x (w + t • q) 0) * (B x (w + t • q) 1) -
            (fderiv ℝ u x (w + t • q) 1) * (B x (w + t • q) 0) = 0 := by
          intro t ht
          refine hdet_zero_ne (w + t • q) ?_
          push Not at hxw
          have : x 0 * (w + t • q) 1 - x 1 * (w + t • q) 0 =
              (x 0 * w 1 - x 1 * w 0) + t * (x 0 * q 1 - x 1 * q 0) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hxw, zero_add]
          exact mul_ne_zero ht hxq
        have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have htend2 : Filter.Tendsto (fun n : ℕ =>
            (fderiv ℝ u x (w + ((n : ℝ) + 1)⁻¹ • q) 0) * (B x (w + ((n : ℝ) + 1)⁻¹ • q) 1) -
            (fderiv ℝ u x (w + ((n : ℝ) + 1)⁻¹ • q) 1) * (B x (w + ((n : ℝ) + 1)⁻¹ • q) 0))
            Filter.atTop
            (nhds ((fderiv ℝ u x (w + (0 : ℝ) • q) 0) * (B x (w + (0 : ℝ) • q) 1) -
              (fderiv ℝ u x (w + (0 : ℝ) • q) 1) * (B x (w + (0 : ℝ) • q) 0))) :=
          (hcont.continuousAt.tendsto).comp htend
        have heq0 : (fun n : ℕ =>
            (fderiv ℝ u x (w + ((n : ℝ) + 1)⁻¹ • q) 0) * (B x (w + ((n : ℝ) + 1)⁻¹ • q) 1) -
            (fderiv ℝ u x (w + ((n : ℝ) + 1)⁻¹ • q) 1) * (B x (w + ((n : ℝ) + 1)⁻¹ • q) 0)) =
            fun _ => (0 : ℝ) := by
          funext n; exact hzero_t _ (by positivity)
        rw [heq0] at htend2
        simpa using tendsto_nhds_unique htend2 tendsto_const_nhds
    -- Relate p0/p1 of u0/u1 to fderiv u x!
    have hp00 : p0 u0 x = fderiv ℝ u x e0 0 := by
      have := ((coordCLM 0).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have := congrFun (congrArg DFunLike.coe this) e0
      change fderiv ℝ (coordCLM 0 ∘ u) x e0 = _
      simpa [coordCLM_apply] using this
    have hp10 : p1 u0 x = fderiv ℝ u x e1 0 := by
      have := ((coordCLM 0).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have := congrFun (congrArg DFunLike.coe this) e1
      change fderiv ℝ (coordCLM 0 ∘ u) x e1 = _
      simpa [coordCLM_apply] using this
    have hp01 : p0 u1 x = fderiv ℝ u x e0 1 := by
      have := ((coordCLM 1).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have := congrFun (congrArg DFunLike.coe this) e0
      change fderiv ℝ (coordCLM 1 ∘ u) x e0 = _
      simpa [coordCLM_apply] using this
    have hp11 : p1 u1 x = fderiv ℝ u x e1 1 := by
      have := ((coordCLM 1).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have := congrFun (congrArg DFunLike.coe this) e1
      change fderiv ℝ (coordCLM 1 ∘ u) x e1 = _
      simpa [coordCLM_apply] using this
    set a := p0 u0 x; set b := p1 u0 x; set c := p0 u1 x; set d := p1 u1 x
    have hBe0_0 : B x e0 0 = 1 - x 1 * u0 x := by
      rw [hB_u x hx hxne e0]; simp [e0, u0]; ring
    have hBe0_1 : B x e0 1 = -x 1 * u1 x := by
      rw [hB_u x hx hxne e0]; simp [e0, u1]
    have hBe1_0 : B x e1 0 = x 0 * u0 x := by
      rw [hB_u x hx hxne e1]; simp [e1, u0]
    have hBe1_1 : B x e1 1 = 1 + x 0 * u1 x := by
      rw [hB_u x hx hxne e1]; simp [e1, u1]
    have hR1 : a * (-x 1 * u1 x) - c * (1 - x 1 * u0 x) = 0 := by
      have := hdet_zero e0; rwa [← hp00, ← hp01, hBe0_0, hBe0_1] at this
    have hR3 : b * (1 + x 0 * u1 x) - d * (x 0 * u0 x) = 0 := by
      have := hdet_zero e1; rwa [← hp10, ← hp11, hBe1_0, hBe1_1] at this
    have hR2 : (a + b) * (1 + x 0 * u1 x - x 1 * u1 x) -
        (c + d) * (1 - x 1 * u0 x + x 0 * u0 x) = 0 := by
      have := hdet_zero (e0 + e1)
      simp only [map_add, Pi.add_apply, ← hp00, ← hp10, ← hp01, ← hp11,
        hBe0_0, hBe0_1, hBe1_0, hBe1_1] at this
      linear_combination this
    have hR2m : a * (1 + x 0 * u1 x) + b * (-x 1 * u1 x) -
        c * (x 0 * u0 x) - d * (1 - x 1 * u0 x) = 0 := by
      linear_combination hR2 - hR1 - hR3
    -- Compute Ring.inverse (B x) e0 explicitly!
    have hinv_e0 : Ring.inverse (B x) e0 =
        ((D x)⁻¹ * (1 + x 0 * u1 x)) • e0 + ((D x)⁻¹ * (x 1 * u1 x)) • e1 := by
      have hDx : D x ≠ 0 := hD_ne x hx hxne
      have hmul : B x (((D x)⁻¹ * (1 + x 0 * u1 x)) • e0 + ((D x)⁻¹ * (x 1 * u1 x)) • e1) = e0 := by
        ext i
        rw [map_add, map_smul, map_smul]
        fin_cases i
        · dsimp only [Fin.zero_eta, Fin.isValue]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBe0_0, hBe1_0]
          have he00 : e0 0 = 1 := by simp [e0]
          rw [he00]
          simp only [D, u0, u1] at hDx ⊢
          field_simp [hDx]; ring
        · dsimp only [Fin.mk_one, Fin.isValue]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBe0_1, hBe1_1]
          have he01 : e0 1 = 0 := by simp [e0]
          rw [he01]
          simp only [D, u1] at hDx ⊢
          field_simp [hDx]; ring
      have := congrArg (fun z => Ring.inverse (B x) z) hmul
      simpa only [endVec_cancel_left (hu x hx)] using this.symm
    have hL : a * (1 + x 0 * u1 x) + b * (x 1 * u1 x) - D x * lam x = 0 := by
      have hDx : D x ≠ 0 := hD_ne x hx hxne
      have hlam_val : lam x = (D x)⁻¹ * (a * (1 + x 0 * u1 x) + b * (x 1 * u1 x)) := by
        simp only [lam, hinv_e0, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ← hp00, ← hp10]
        ring
      rw [hlam_val]
      field_simp [hDx]
      ring
    have hDx : D x ≠ 0 := hD_ne x hx hxne
    have hid1 : D x * (a * (x 0 * u0 x) - b * (1 - x 1 * u0 x)) = 0 := by
      simp only [D, u0]
      linear_combination x 0 * u0 x * (1 - x 1 * u0 x) * hR2m -
        (x 0 * u0 x) ^ 2 * hR1 - (1 - x 1 * u0 x) ^ 2 * hR3
    have hab : a * (x 0 * u0 x) - b * (1 - x 1 * u0 x) = 0 :=
      (mul_eq_zero.mp hid1).resolve_left hDx
    have ha_eq : a = lam x * (1 - x 1 * u0 x) := by
      have hid2 : D x * (a - lam x * (1 - x 1 * u0 x)) = 0 := by
        simp only [D, u0, u1] at hL ⊢
        linear_combination (1 - x 1 * u0 x) * hL + x 1 * u1 x * hab
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid2).resolve_left hDx)
    have hb_eq : b = lam x * (x 0 * u0 x) := by
      have hid3 : D x * (b - lam x * (x 0 * u0 x)) = 0 := by
        simp only [D, u0, u1] at hL ⊢
        linear_combination x 0 * u0 x * hL - (1 + x 0 * u1 x) * hab
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid3).resolve_left hDx)
    -- Deduce c and d from R1, R3, R2m!
    have hc1 : (1 - x 1 * u0 x) * (c - lam x * (-x 1 * u1 x)) = 0 := by
      linear_combination -hR1 - x 1 * u1 x * (ha_eq)
    have hd1 : (x 0 * u0 x) * (d - lam x * (1 + x 0 * u1 x)) = 0 := by
      linear_combination -hR3 + (1 + x 0 * u1 x) * (hb_eq)
    have hcd : (x 0 * u0 x) * (c - lam x * (-x 1 * u1 x)) +
        (1 - x 1 * u0 x) * (d - lam x * (1 + x 0 * u1 x)) = 0 := by
      linear_combination -hR2m + (1 + x 0 * u1 x) * ha_eq - x 1 * u1 x * hb_eq
    have hcd_eq : c = lam x * (-x 1 * u1 x) ∧ d = lam x * (1 + x 0 * u1 x) := by
      by_cases h10 : 1 - x 1 * u0 x ≠ 0
      · have hc0 : c - lam x * (-x 1 * u1 x) = 0 := (mul_eq_zero.mp hc1).resolve_left h10
        rw [hc0, mul_zero, zero_add] at hcd
        have hd0 : d - lam x * (1 + x 0 * u1 x) = 0 := (mul_eq_zero.mp hcd).resolve_left h10
        exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hd0⟩
      · push Not at h10
        have hx0u0 : x 0 * u0 x ≠ 0 := by
          intro h0
          have hu0_ne : u0 x ≠ 0 := by intro h; rw [h, mul_zero] at h10; norm_num at h10
          have hx0_eq : x 0 = 0 := (mul_eq_zero.mp h0).resolve_right hu0_ne
          have hD0 : D x = 0 := by simp [D, hx0_eq]; linarith
          exact hDx hD0
        have hd0 : d - lam x * (1 + x 0 * u1 x) = 0 := (mul_eq_zero.mp hd1).resolve_left hx0u0
        rw [hd0, mul_zero, add_zero] at hcd
        have hc0 : c - lam x * (-x 1 * u1 x) = 0 := (mul_eq_zero.mp hcd).resolve_left hx0u0
        exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hd0⟩
    exact ⟨ha_eq, hb_eq, hcd_eq.1, hcd_eq.2⟩
  -- Step 2: Smoothness of lam, u0, u1, D on punctured ball, and Clairaut on u => d(lam)!
  have hlam_smooth : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) lam x := by
    intro x hx hxne
    have hopen : IsOpen (Metric.ball (0 : Vec 2) r \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hu_on : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 r \ {0}) := fun y hy =>
      (hu_smooth y hy.1 hy.2).contDiffWithinAt
    have hdu : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ u) x :=
      (hu_on.fderiv_of_isOpen hopen top_succ_le_top).contDiffAt (hopen.mem_nhds ⟨hx, hxne⟩)
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Ring.inverse (B y)) x :=
      contDiffAt_ring_inverse_endVec (hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)) (hu x hx)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (fderiv ℝ u y) (Ring.inverse (B y) e0)) x :=
      hdu.clm_apply (hinv.clm_apply contDiffAt_const)
    exact (coordCLM 0).contDiff.contDiffAt.comp x h1
  -- Helper: symmetry of mixed partials p0 (p1 f) x = p1 (p0 f) x for C^∞ scalar f!
  have hclairaut : ∀ (f : Vec 2 → ℝ) (x : Vec 2),
      ContDiffAt ℝ (⊤ : ℕ∞) f x → p0 (p1 f) x = p1 (p0 f) x := by
    intro f x hf
    have hdf := ((hf.fderiv_right top_succ_le_top).differentiableAt one_le_top_smooth).hasFDerivAt
    have hp1_fd : HasFDerivAt (p1 f) ((fderiv ℝ (fderiv ℝ f) x).flip e1) x :=
      (hdf.clm_apply (hasFDerivAt_const e1 x)).congr_fderiv (by ext a; simp)
    have hp0_fd : HasFDerivAt (p0 f) ((fderiv ℝ (fderiv ℝ f) x).flip e0) x :=
      (hdf.clm_apply (hasFDerivAt_const e0 x)).congr_fderiv (by ext a; simp)
    have hsym := hf.isSymmSndFDerivAt two_le_top_smooth e0 e1
    have h1 : p0 (p1 f) x = (fderiv ℝ (fderiv ℝ f) x e0) e1 := by
      simp [p0, hp1_fd.fderiv]
    have h2 : p1 (p0 f) x = (fderiv ℝ (fderiv ℝ f) x e1) e0 := by
      simp [p1, hp0_fd.fderiv]
    rw [h1, h2, hsym]
  -- Helper: p0 and p1 product/sum/inv rules!
  have hp_add : ∀ {f g : Vec 2 → ℝ} {x v : Vec 2},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ (fun y => f y + g y) x v = fderiv ℝ f x v + fderiv ℝ g x v := fun hf hg => by
    rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; simp
  have hp_sub : ∀ {f g : Vec 2 → ℝ} {x v : Vec 2},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ (fun y => f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := fun hf hg => by
    rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]; simp
  have hp_mul : ∀ {f g : Vec 2 → ℝ} {x v : Vec 2},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    intro f g x v hf hg
    rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]; simp [mul_comm, add_comm]
  have hp_div : ∀ {f g : Vec 2 → ℝ} {x v : Vec 2},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → g x ≠ 0 →
      fderiv ℝ (fun y => f y / g y) x v =
        (fderiv ℝ f x v * g x - f x * fderiv ℝ g x v) / (g x) ^ 2 := by
    intro f g x v hf hg hgx
    have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • fderiv ℝ g x) x :=
      (hasDerivAt_inv hgx).comp_hasFDerivAt x hg.hasFDerivAt
    have hfun : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ :=
      funext fun y => div_eq_mul_inv (f y) (g y)
    rw [hfun, (hf.hasFDerivAt.fun_mul hinv).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hgx]
    ring
  have hp_const : ∀ (c : ℝ) (x v : Vec 2), fderiv ℝ (fun _ : Vec 2 => c) x v = 0 :=
    fun c x v => by simp [fderiv_const_apply]
  have hp_neg : ∀ {f : Vec 2 → ℝ} {x v : Vec 2},
      DifferentiableAt ℝ f x → fderiv ℝ (fun y => -f y) x v = -fderiv ℝ f x v := fun hf => by
    rw [hf.hasFDerivAt.fun_neg.fderiv]; rfl
  have hp_coord : ∀ (i : Fin 2) (x v : Vec 2),
      fderiv ℝ (fun y : Vec 2 => y i) x v = v i := fun i x v => by
    change fderiv ℝ (coordCLM i) x v = v i
    rw [(coordCLM i).hasFDerivAt.fderiv]; rfl
  -- Step 3: Derive p0 lam and p1 lam from Clairaut on u0 and u1!
  have hdlam : ∀ x ∈ Metric.ball 0 r, x ≠ 0 →
      p1 lam x = lam x * (2 * u0 x / D x + lam x * x 0) ∧
      p0 lam x = -(lam x * (2 * u1 x / D x + lam x * x 1)) := by
    intro x hx hxne
    have hopen : IsOpen (Metric.ball (0 : Vec 2) r \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hnhds := hopen.mem_nhds ⟨hx, hxne⟩
    have hu_at := hu_smooth x hx hxne
    have hu0_at : ContDiffAt ℝ (⊤ : ℕ∞) u0 x := (coordCLM 0).contDiff.contDiffAt.comp x hu_at
    have hu1_at : ContDiffAt ℝ (⊤ : ℕ∞) u1 x := (coordCLM 1).contDiff.contDiffAt.comp x hu_at
    have hlam_at := hlam_smooth x hx hxne
    have d_u0 := hu0_at.differentiableAt one_le_top_smooth
    have d_u1 := hu1_at.differentiableAt one_le_top_smooth
    have d_lam := hlam_at.differentiableAt one_le_top_smooth
    have d_x0 : DifferentiableAt ℝ (fun y : Vec 2 => y 0) x := (coordCLM 0).differentiableAt
    have d_x1 : DifferentiableAt ℝ (fun y : Vec 2 => y 1) x := (coordCLM 1).differentiableAt
    have hev_a : p0 u0 =ᶠ[nhds x] fun y => lam y * (1 - y 1 * u0 y) :=
      Filter.eventually_of_mem hnhds fun y hy => (hDu_eq y hy.1 hy.2).1
    have hev_b : p1 u0 =ᶠ[nhds x] fun y => lam y * (y 0 * u0 y) :=
      Filter.eventually_of_mem hnhds fun y hy => (hDu_eq y hy.1 hy.2).2.1
    have hev_c : p0 u1 =ᶠ[nhds x] fun y => lam y * (-y 1 * u1 y) :=
      Filter.eventually_of_mem hnhds fun y hy => (hDu_eq y hy.1 hy.2).2.2.1
    have hev_d : p1 u1 =ᶠ[nhds x] fun y => lam y * (1 + y 0 * u1 y) :=
      Filter.eventually_of_mem hnhds fun y hy => (hDu_eq y hy.1 hy.2).2.2.2
    have hdu := hDu_eq x hx hxne
    have hcl0 := hclairaut u0 x hu0_at
    have hcl1 := hclairaut u1 x hu1_at
    have hcl0_L : p0 (p1 u0) x =
        p0 lam x * (x 0 * u0 x) + lam x * (u0 x + x 0 * p0 u0 x) := by
      simp only [p0]
      rw [hev_b.fderiv_eq, hp_mul d_lam (d_x0.fun_mul d_u0), hp_mul d_x0 d_u0, hp_coord 0 x e0]
      simp only [e0, Pi.single_eq_same]; ring
    have hcl0_R : p1 (p0 u0) x =
        p1 lam x * (1 - x 1 * u0 x) + lam x * (-u0 x - x 1 * p1 u0 x) := by
      simp only [p1]
      rw [hev_a.fderiv_eq,
        hp_mul d_lam ((differentiableAt_const (1 : ℝ)).fun_sub (d_x1.fun_mul d_u0)),
        hp_sub (differentiableAt_const (1 : ℝ)) (d_x1.fun_mul d_u0), hp_const 1 x e1,
        hp_mul d_x1 d_u0, hp_coord 1 x e1]
      simp only [e1, Pi.single_eq_same]; ring
    have hcl1_L : p0 (p1 u1) x =
        p0 lam x * (1 + x 0 * u1 x) + lam x * (u1 x + x 0 * p0 u1 x) := by
      simp only [p0]
      rw [hev_d.fderiv_eq,
        hp_mul d_lam ((differentiableAt_const (1 : ℝ)).fun_add (d_x0.fun_mul d_u1)),
        hp_add (differentiableAt_const (1 : ℝ)) (d_x0.fun_mul d_u1), hp_const 1 x e0,
        hp_mul d_x0 d_u1, hp_coord 0 x e0]
      simp only [e0, Pi.single_eq_same]; ring
    have hcl1_R : p1 (p0 u1) x =
        p1 lam x * (-x 1 * u1 x) + lam x * (-u1 x - x 1 * p1 u1 x) := by
      simp only [p1]
      rw [hev_c.fderiv_eq, hp_mul d_lam ((d_x1.fun_neg).fun_mul d_u1),
        hp_mul d_x1.fun_neg d_u1, hp_neg d_x1, hp_coord 1 x e1]
      simp only [e1, Pi.single_eq_same]; ring
    rw [hcl0_L, hcl0_R, hdu.1, hdu.2.1] at hcl0
    rw [hcl1_L, hcl1_R, hdu.2.2.1, hdu.2.2.2] at hcl1
    have hDx : D x ≠ 0 := hD_ne x hx hxne
    have hEq0 : p1 lam x * (1 - x 1 * u0 x) - p0 lam x * (x 0 * u0 x) =
        lam x * (2 * u0 x + lam x * x 0) := by
      linear_combination -hcl0
    have hEq1 : p1 lam x * (-x 1 * u1 x) - p0 lam x * (1 + x 0 * u1 x) =
        lam x * (2 * u1 x + lam x * x 1) := by
      linear_combination -hcl1
    constructor
    · have : D x * p1 lam x = lam x * (2 * u0 x + lam x * x 0 * D x) := by
        simp only [D]
        linear_combination (1 + x 0 * u1 x) * hEq0 - (x 0 * u0 x) * hEq1
      field_simp [hDx]
      linear_combination this
    · have : D x * p0 lam x = -(lam x * (2 * u1 x + lam x * x 1 * D x)) := by
        simp only [D]
        linear_combination -(x 1 * u1 x) * hEq0 - (1 - x 1 * u0 x) * hEq1
      field_simp [hDx]
      linear_combination this
  -- Step 4: Clairaut on lam gives 6 * (lam x)^2 / D x = 0 => lam x = 0!
  have hlam_zero : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → lam x = 0 := by
    intro x hx hxne
    have hopen : IsOpen (Metric.ball (0 : Vec 2) r \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hnhds := hopen.mem_nhds ⟨hx, hxne⟩
    have hu_at := hu_smooth x hx hxne
    have hu0_at : ContDiffAt ℝ (⊤ : ℕ∞) u0 x := (coordCLM 0).contDiff.contDiffAt.comp x hu_at
    have hu1_at : ContDiffAt ℝ (⊤ : ℕ∞) u1 x := (coordCLM 1).contDiff.contDiffAt.comp x hu_at
    have hlam_at := hlam_smooth x hx hxne
    have d_u0 := hu0_at.differentiableAt one_le_top_smooth
    have d_u1 := hu1_at.differentiableAt one_le_top_smooth
    have d_lam := hlam_at.differentiableAt one_le_top_smooth
    have d_x0 : DifferentiableAt ℝ (fun y : Vec 2 => y 0) x := (coordCLM 0).differentiableAt
    have d_x1 : DifferentiableAt ℝ (fun y : Vec 2 => y 1) x := (coordCLM 1).differentiableAt
    have d_D : DifferentiableAt ℝ D x :=
      ((differentiableAt_const (1 : ℝ)).fun_add (d_x0.fun_mul d_u1)).fun_sub (d_x1.fun_mul d_u0)
    have hDx : D x ≠ 0 := hD_ne x hx hxne
    have d_invD : DifferentiableAt ℝ (fun y => (D y)⁻¹) x :=
      ((hasDerivAt_inv hDx).comp_hasFDerivAt x d_D.hasFDerivAt).differentiableAt
    have hdu := hDu_eq x hx hxne
    have hdl := hdlam x hx hxne
    have hp0D : p0 D x = u1 x - lam x * x 1 * D x := by
      change fderiv ℝ (fun y => 1 + y 0 * u1 y - y 1 * u0 y) x e0 = _
      rw [hp_sub ((differentiableAt_const 1).fun_add (d_x0.fun_mul d_u1)) (d_x1.fun_mul d_u0),
        hp_add (differentiableAt_const 1) (d_x0.fun_mul d_u1), hp_const,
        hp_mul d_x0 d_u1, hp_mul d_x1 d_u0, hp_coord 0 x e0, hp_coord 1 x e0]
      simp only [e0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        zero_add]
      change 1 * u1 x + x 0 * p0 u1 x - (0 * u0 x + x 1 * p0 u0 x) = _
      rw [hdu.1, hdu.2.2.1]; simp only [D, u0, u1]; ring
    have hp1D : p1 D x = -u0 x + lam x * x 0 * D x := by
      change fderiv ℝ (fun y => 1 + y 0 * u1 y - y 1 * u0 y) x e1 = _
      rw [hp_sub ((differentiableAt_const 1).fun_add (d_x0.fun_mul d_u1)) (d_x1.fun_mul d_u0),
        hp_add (differentiableAt_const 1) (d_x0.fun_mul d_u1), hp_const,
        hp_mul d_x0 d_u1, hp_mul d_x1 d_u0, hp_coord 0 x e1, hp_coord 1 x e1]
      simp only [e1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        zero_add]
      change 0 * u1 x + x 0 * p1 u1 x - (1 * u0 x + x 1 * p1 u0 x) = _
      rw [hdu.2.1, hdu.2.2.2]; simp only [D, u0, u1]; ring
    have hev_p1 : p1 lam =ᶠ[nhds x] fun y => lam y * (2 * u0 y / D y + lam y * y 0) :=
      Filter.eventually_of_mem hnhds fun y hy => (hdlam y hy.1 hy.2).1
    have hev_p0 : p0 lam =ᶠ[nhds x] fun y => -(lam y * (2 * u1 y / D y + lam y * y 1)) :=
      Filter.eventually_of_mem hnhds fun y hy => (hdlam y hy.1 hy.2).2
    have hL0 : p0 (p1 lam) x =
        p0 lam x * (2 * u0 x / D x + lam x * x 0) +
        lam x * ((2 * p0 u0 x * D x - 2 * u0 x * p0 D x) / (D x) ^ 2 +
          (p0 lam x * x 0 + lam x)) := by
      simp only [p0]
      have d_2u0 : DifferentiableAt ℝ (fun y => 2 * u0 y) x := d_u0.const_mul 2
      have d_q0 : DifferentiableAt ℝ (fun y => 2 * u0 y / D y) x := by
        simpa only [div_eq_mul_inv] using d_2u0.fun_mul d_invD
      rw [hev_p1.fderiv_eq, hp_mul d_lam (d_q0.fun_add (d_lam.fun_mul d_x0)),
        hp_add d_q0 (d_lam.fun_mul d_x0), hp_div d_2u0 d_D hDx,
        hp_mul (differentiableAt_const (2 : ℝ)) d_u0, hp_const 2 x e0,
        hp_mul d_lam d_x0, hp_coord 0 x e0]
      simp only [e0, Pi.single_eq_same]; ring
    have hR0 : p1 (p0 lam) x =
        -(p1 lam x * (2 * u1 x / D x + lam x * x 1) +
        lam x * ((2 * p1 u1 x * D x - 2 * u1 x * p1 D x) / (D x) ^ 2 +
          (p1 lam x * x 1 + lam x))) := by
      simp only [p1]
      have d_2u1 : DifferentiableAt ℝ (fun y => 2 * u1 y) x := d_u1.const_mul 2
      have d_q1 : DifferentiableAt ℝ (fun y => 2 * u1 y / D y) x := by
        simpa only [div_eq_mul_inv] using d_2u1.fun_mul d_invD
      rw [hev_p0.fderiv_eq, hp_neg (d_lam.fun_mul (d_q1.fun_add (d_lam.fun_mul d_x1))),
        hp_mul d_lam (d_q1.fun_add (d_lam.fun_mul d_x1)),
        hp_add d_q1 (d_lam.fun_mul d_x1), hp_div d_2u1 d_D hDx,
        hp_mul (differentiableAt_const (2 : ℝ)) d_u1, hp_const 2 x e1,
        hp_mul d_lam d_x1, hp_coord 1 x e1]
      simp only [e1, Pi.single_eq_same]; ring
    have h6 : 6 * (lam x) ^ 2 / D x = 0 := by
      have hdiff : p0 (p1 lam) x - p1 (p0 lam) x = 0 := sub_eq_zero.mpr (hclairaut lam x hlam_at)
      rw [hL0, hR0, hdu.1, hdu.2.2.2, hp0D, hp1D, hdl.1, hdl.2] at hdiff
      have heq6 : 6 * (lam x) ^ 2 / D x =
          (-(lam x * (2 * u1 x / D x + lam x * x 1)) * (2 * u0 x / D x + lam x * x 0) +
            lam x * ((2 * (lam x * (1 - x 1 * u0 x)) * D x -
              2 * u0 x * (u1 x - lam x * x 1 * D x)) / D x ^ 2 +
              (-(lam x * (2 * u1 x / D x + lam x * x 1)) * x 0 + lam x))) -
          -(lam x * (2 * u0 x / D x + lam x * x 0) * (2 * u1 x / D x + lam x * x 1) +
            lam x * ((2 * (lam x * (1 + x 0 * u1 x)) * D x -
              2 * u1 x * (-u0 x + lam x * x 0 * D x)) / D x ^ 2 +
              (lam x * (2 * u0 x / D x + lam x * x 0) * x 1 + lam x))) := by
        simp only [D, u0, u1] at hDx ⊢
        field_simp [hDx]
        ring
      rw [heq6]
      exact hdiff
    have hsq : (lam x) ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp h6).resolve_right hDx
      linarith
    exact sq_eq_zero_iff.mp hsq
  -- Step 5: fderiv u x = 0 on ball 0 r \ {0}, and 2-segment connectedness => u is constant!
  have hfderiv_u_zero : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → fderiv ℝ u x = 0 := by
    intro x hx hxne
    have hu_at := hu_smooth x hx hxne
    have hdu := hDu_eq x hx hxne
    have hl0 := hlam_zero x hx hxne
    rw [hl0, zero_mul, zero_mul, zero_mul, zero_mul] at hdu
    have hp00 : fderiv ℝ u x e0 0 = 0 := by
      have h1 := ((coordCLM 0).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have h2 := congrFun (congrArg DFunLike.coe h1) e0
      have h3 : fderiv ℝ (coordCLM 0 ∘ u) x e0 = 0 := hdu.1
      rw [h3] at h2
      simpa [coordCLM_apply] using h2.symm
    have hp10 : fderiv ℝ u x e1 0 = 0 := by
      have h1 := ((coordCLM 0).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have h2 := congrFun (congrArg DFunLike.coe h1) e1
      have h3 : fderiv ℝ (coordCLM 0 ∘ u) x e1 = 0 := hdu.2.1
      rw [h3] at h2
      simpa [coordCLM_apply] using h2.symm
    have hp01 : fderiv ℝ u x e0 1 = 0 := by
      have h1 := ((coordCLM 1).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have h2 := congrFun (congrArg DFunLike.coe h1) e0
      have h3 : fderiv ℝ (coordCLM 1 ∘ u) x e0 = 0 := hdu.2.2.1
      rw [h3] at h2
      simpa [coordCLM_apply] using h2.symm
    have hp11 : fderiv ℝ u x e1 1 = 0 := by
      have h1 := ((coordCLM 1).hasFDerivAt.comp x
        (hu_at.differentiableAt one_le_top_smooth).hasFDerivAt).fderiv
      have h2 := congrFun (congrArg DFunLike.coe h1) e1
      have h3 : fderiv ℝ (coordCLM 1 ∘ u) x e1 = 0 := hdu.2.2.2
      rw [h3] at h2
      simpa [coordCLM_apply] using h2.symm
    ext w i
    rw [hdec2 w, map_add, map_smul, map_smul]
    fin_cases i <;> simp [hp00, hp10, hp01, hp11]
  have hseg : ∀ a b : Vec 2, a ∈ Metric.ball 0 r → b ∈ Metric.ball 0 r →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) → u b = u a := by
    intro a b ha hb hne
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ Metric.ball 0 r := fun t ht =>
      (convex_ball (0 : Vec 2) r) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => u ((1 - s) • a + s • b)) 0 t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ => (1 - s) • a + s • b) (b - a) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) • a) ((-1 : ℝ) • a) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const a |>.congr_deriv
            (by simp)
        have h2 : HasDerivAt (fun s : ℝ => s • b) b t := by
          simpa using (hasDerivAt_id t).smul_const b
        simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
      have hdu := ((hu_smooth _ (hmem t ht) (hne t ht)).differentiableAt
        one_le_top_smooth).hasFDerivAt
      have hcomp := hdu.comp_hasDerivAt t hline
      rwa [hfderiv_u_zero _ (hmem t ht) (hne t ht), zero_apply] at hcomp
    simpa using is_const_of_hasDerivAt_zero hgd
  set xstar : Vec 2 := (r / 2) • e0
  have hxstar_mem : xstar ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have he0_norm : ‖e0‖ = 1 := by simp [e0, Pi.norm_single]
    rw [he0_norm, mul_one]; linarith
  have hxstar_ne : xstar ≠ 0 := by
    intro h; have := congrFun h 0; simp [xstar, e0] at this; linarith
  refine ⟨u xstar, fun x hx w => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [hB0]
  · rw [hB_u x hx hx0 w]
    suffices hux : u x = u xstar by rw [hux]
    by_cases hseg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • xstar + t • x ≠ 0
    · exact hseg xstar x hxstar_mem hx hseg0
    · -- Segment hits 0, so route through z = (r / 2) • e1!
      set z : Vec 2 := (r / 2) • e1
      have hz_mem : z ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have he1_norm : ‖e1‖ = 1 := by simp [e1, Pi.norm_single]
        rw [he1_norm, mul_one]; linarith
      have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • xstar + t • z ≠ 0 := by
        intro t ht h0
        have c0 := congrFun h0 0
        have c1 := congrFun h0 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xstar, z, e0, e1,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, zero_add,
          Pi.zero_apply] at c0 c1
        nlinarith [hr]
      have hx1_eq : x 1 = 0 := by
        push Not at hseg0
        obtain ⟨t, ht, h0⟩ := hseg0
        have c1 := congrFun h0 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xstar, e0,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_add,
          Pi.zero_apply] at c1
        have ht_ne : t ≠ 0 := by
          intro ht0; subst ht0; simp at h0; exact hxstar_ne h0
        exact (mul_eq_zero.mp c1).resolve_left ht_ne
      have hx0_ne : x 0 ≠ 0 := by
        intro h0; exact hx0 (by ext i; fin_cases i <;> assumption)
      have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z + t • x ≠ 0 := by
        intro t ht h0
        have c0 := congrFun h0 0
        have c1 := congrFun h0 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, e1, hx1_eq,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          mul_zero, add_zero, zero_add, Pi.zero_apply] at c0 c1
        have ht0 : t = 0 := (mul_eq_zero.mp c0).resolve_right hx0_ne
        rw [ht0] at c1
        nlinarith [hr]
      exact (hseg z x hz_mem hx h2).trans (hseg xstar z hxstar_mem hz_mem h1)

/-- Projective 1-form `ψ` extracted from the trace of `symChristoffel`. -/
private noncomputable def projForm {d : ℕ} (B : Vec d → EndVec d) (x u : Vec d) : ℝ :=
  ((d + 1 : ℝ)⁻¹) * ∑ k : Fin d, symChristoffel B x u (Pi.single k 1) k

private lemma contDiffOn_projForm {d : ℕ} {B : Vec d → EndVec d} {r : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x)) (w : Vec d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => projForm B x w) (Metric.ball 0 r) := by
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => ?_)
  exact (coordCLM k).contDiff.comp_contDiffOn
    (contDiffOn_symChristoffel Metric.isOpen_ball hB hu w (Pi.single k 1))

private lemma segment_parallel_mu {d : ℕ} {B : Vec d → EndVec d} {r : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x)
    (hB_deriv_ww : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d,
      (fderiv ℝ B x w) w = (2 * projForm B x w) • B x w)
    {x y : Vec d} (hx : x ∈ Metric.ball 0 r) (hy : y ∈ Metric.ball 0 r) :
    ∃ μ : ℝ, 0 < μ ∧ y - B y x = μ • (B x y - x) := by
  set w := y - x
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ Metric.ball 0 r := by
    intro s hs
    have heq : x + s • w = (1 - s) • x + s • y := by simp only [w]; module
    rw [heq]
    exact (convex_ball (0 : Vec d) r) hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  set φ : ℝ → ℝ := fun s => 2 * projForm B (x + s • w) w
  have hline_cont : Continuous (fun s : ℝ => x + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hψ_smooth := contDiffOn_projForm hB hu w
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    continuousOn_const.mul (hψ_smooth.continuousOn.comp hline_cont.continuousOn hmem)
  set E : ℝ → ℝ := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, φ s))
  set g : ℝ → Vec d := fun t => B (x + t • w) w
  have hEg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => E s • g s) 0 t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      have := (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const w)
      simpa only [id_eq, zero_add, one_smul] using this
    have hBat : DifferentiableAt ℝ B (x + t • w) :=
      (hB.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))).differentiableAt one_le_top_smooth
    have hg_d : HasDerivAt g (φ t • g t) t := by
      have h1 : HasFDerivAt (fun z => B z w) ((fderiv ℝ B (x + t • w)).flip w) (x + t • w) :=
        (hBat.hasFDerivAt.clm_apply (hasFDerivAt_const w _)).congr_fderiv (by ext a; simp)
      have h2 := h1.comp_hasDerivAt t hline
      simpa only [Function.comp_def, g, φ, ContinuousLinearMap.flip_apply,
        hB_deriv_ww (x + t • w) (hmem t ht) w] using h2
    have hφ_open : IsOpen {s : ℝ | x + s • w ∈ Metric.ball 0 r} :=
      Metric.isOpen_ball.preimage hline_cont
    have hφ_contOn_open : ContinuousOn φ {s : ℝ | x + s • w ∈ Metric.ball 0 r} :=
      continuousOn_const.mul
        (hψ_smooth.continuousOn.comp hline_cont.continuousOn (fun _ hs => hs))
    have hφ_contAt : ContinuousAt φ t :=
      hφ_contOn_open.continuousAt (hφ_open.mem_nhds (hmem t ht))
    have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t :=
      (hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hmeas : StronglyMeasurableAtFilter φ (nhds t) MeasureTheory.volume :=
      hφ_contOn_open.stronglyMeasurableAtFilter hφ_open t (hmem t ht)
    have hint_d : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, φ s) (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right hφ_int hmeas hφ_contAt
    have hE_d : HasDerivAt E (-(φ t) * E t) t := by
      have := hint_d.fun_neg.exp
      simpa only [E, mul_comm] using this
    have hprod := hE_d.fun_smul hg_d
    have hzero : E t • (φ t • g t) + (-(φ t) * E t) • g t = 0 := by module
    rwa [hzero] at hprod
  have hconst := is_const_of_hasDerivAt_zero hEg_deriv
  have hE0 : E 0 = 1 := by simp [E]
  have hE1_pos : 0 < E 1 := Real.exp_pos _
  have hrel : g 1 = (E 1)⁻¹ • g 0 := by
    rw [hE0, one_smul] at hconst
    have := congrArg (fun z : Vec d => (E 1)⁻¹ • z) hconst
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hE1_pos)] using this
  refine ⟨(E 1)⁻¹, inv_pos.mpr hE1_pos, ?_⟩
  have hg1 : g 1 = y - B y x := by
    simp only [g, w, one_smul, add_sub_cancel, map_sub, hBself y hy]
  have hg0 : g 0 = B x y - x := by
    simp only [g, w, zero_smul, add_zero, map_sub, hBself x hx]
  rwa [hg1, hg0] at hrel

private lemma c_at_zero_self {d : ℕ} {B : Vec d → EndVec d} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r)) (hB0 : B 0 = 1)
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x) (v : Vec d) :
    (fderiv ℝ B 0 v) v = 0 := by
  have h0 : (0 : Vec d) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hopen : IsOpen {t : ℝ | t • v ∈ Metric.ball 0 r} :=
    Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hev2 : (fun t : ℝ => B (t • v) v) =ᶠ[nhds (0 : ℝ)] fun _ => v := by
    refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa using h0)) fun t ht => ?_
    by_cases ht0 : t = 0
    · subst ht0; simp [hB0]
    · have h1 := hBself (t • v) ht
      rw [map_smul] at h1
      exact smul_right_injective (Vec d) ht0 h1
  have hBat0 := (hB.contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt one_le_top_smooth
  have h1 : HasFDerivAt (fun z => B z v) ((fderiv ℝ B 0).flip v) 0 :=
    (hBat0.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)).congr_fderiv (by ext a; simp)
  have hd1 : HasDerivAt (fun t : ℝ => B (t • v) v) ((fderiv ℝ B 0 v) v) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [← zero_smul ℝ v] at h1
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, zero_smul] using
      h1.comp_hasDerivAt 0 hline0
  have hd0 : HasDerivAt (fun t : ℝ => B (t • v) v) 0 0 :=
    (hasDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hev2
  exact hd1.unique hd0

private lemma d2B_parallel_at_zero {d : ℕ} {B : Vec d → EndVec d} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hB0 : B 0 = 1)
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x)
    (hB_deriv_ww : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d,
      (fderiv ℝ B x w) w = (2 * projForm B x w) • B x w) (v x : Vec d) :
    ∃ c : ℝ, ((fderiv ℝ (fderiv ℝ B) 0 v) v) x = c • v := by
  have h0 : (0 : Vec d) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hBat0 := hB.contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hC_self : ∀ w : Vec d, (fderiv ℝ B 0 w) w = 0 := c_at_zero_self hr hB hB0 hBself
  have hψ_smooth := contDiffOn_projForm hB hu
  have hψ0 : ∀ w : Vec d, projForm B 0 w = 0 := by
    intro w
    have h1 := hB_deriv_ww 0 h0 w
    rw [hC_self w, hB0] at h1
    by_cases hw : w = 0
    · subst hw; simp [projForm, symChristoffel, christoffel]
    · have : 2 * projForm B 0 w = 0 := (smul_eq_zero.mp h1.symm).resolve_right hw
      linarith
  let q : Vec d → Vec d → Vec d → Vec d := fun a b c => ((fderiv ℝ (fderiv ℝ B) 0 a) b) c
  have hq_sym : ∀ a b c, q a b c = q b a c := fun a b c => by
    simp only [q, hBat0.isSymmSndFDerivAt two_le_top_smooth a b]
  let α : Vec d → Vec d → ℝ := fun a w => fderiv ℝ (fun z => projForm B z w) 0 a
  have hL_d2 : ∀ w : Vec d, HasFDerivAt (fun z => (fderiv ℝ B z w) w)
      (((fderiv ℝ (fderiv ℝ B) 0).flip w).flip w) 0 := by
    intro w
    have hdf := ((hBat0.fderiv_right top_succ_le_top).differentiableAt
      one_le_top_smooth).hasFDerivAt
    have h1a : HasFDerivAt (fun z => fderiv ℝ B z w) ((fderiv ℝ (fderiv ℝ B) 0).flip w) 0 :=
      (hdf.clm_apply (hasFDerivAt_const w 0)).congr_fderiv (by ext z; simp)
    exact (h1a.clm_apply (hasFDerivAt_const w 0)).congr_fderiv (by ext z; simp)
  have hq_ww : ∀ a w : Vec d, q a w w = (2 * α a w) • w := by
    intro a w
    have hψ_d : DifferentiableAt ℝ (fun z => 2 * projForm B z w) 0 :=
      (((hψ_smooth w).contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt
        one_le_top_smooth).const_mul 2
    have hBw_d : DifferentiableAt ℝ (fun z => B z w) 0 :=
      ((hBat0.differentiableAt one_le_top_smooth).hasFDerivAt.clm_apply
        (hasFDerivAt_const w 0)).differentiableAt
    have hR := hψ_d.hasFDerivAt.fun_smul hBw_d.hasFDerivAt
    have hev : (fun z => (fderiv ℝ B z w) w) =ᶠ[nhds 0]
        fun z => (2 * projForm B z w) • B z w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun z hz => hB_deriv_ww z hz w
    have heq := (hL_d2 w).unique (hR.congr_of_eventuallyEq hev)
    have happ := congrFun (congrArg DFunLike.coe heq) a
    have hfd2ψ : fderiv ℝ (fun z => 2 * projForm B z w) 0 a = 2 * α a w := by
      have hd := (((hψ_smooth w).contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt
        one_le_top_smooth).hasFDerivAt.const_mul 2
      rw [hd.fderiv]; rfl
    simp only [ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, hψ0 w, mul_zero, zero_smul, zero_add,
      hB0, one_apply_eq_self, hfd2ψ] at happ
    exact happ
  have hα_add : ∀ a b₁ b₂ : Vec d, α a (b₁ + b₂) = α a b₁ + α a b₂ := by
    intro a b₁ b₂
    have hfun : (fun z => projForm B z (b₁ + b₂)) = fun z => projForm B z b₁ + projForm B z b₂ := by
      funext z
      simp only [projForm, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [symChristoffel, christoffel_linear_u, christoffel_linear_v,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hd1 := ((hψ_smooth b₁).contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt
      one_le_top_smooth
    have hd2 := ((hψ_smooth b₂).contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt
      one_le_top_smooth
    simp only [α, hfun, (hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, add_apply]
  have hα_skew : ∀ a b : Vec d, α a b = -α b a := by
    have hα_self : ∀ w : Vec d, α w w = 0 := by
      intro w
      by_cases hw : w = 0
      · subst hw; simp [α]
      · have hqw : q w w w = 0 := by
          have hopen : IsOpen {t : ℝ | t • w ∈ Metric.ball 0 r} :=
            Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
          have hev : (fun t : ℝ => (fderiv ℝ B (t • w) w) w) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
            refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa using h0)) fun t ht => ?_
            have h2 : (fun s : ℝ => B (s • w) w) =ᶠ[nhds t] fun _ => w := by
              refine Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => ?_
              by_cases hs0 : s = 0
              · subst hs0; simp [hB0]
              · have hself := hBself (s • w) hs
                rw [map_smul] at hself
                exact smul_right_injective (Vec d) hs0 hself
            have hBt := (hB.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt
              one_le_top_smooth
            have h1a : HasFDerivAt (fun z => B z w) ((fderiv ℝ B (t • w)).flip w) (t • w) :=
              (hBt.hasFDerivAt.clm_apply (hasFDerivAt_const w _)).congr_fderiv (by ext z; simp)
            have hd1 : HasDerivAt (fun s : ℝ => B (s • w) w) ((fderiv ℝ B (t • w) w) w) t := by
              have := h1a.comp_hasDerivAt t ((hasDerivAt_id t).smul_const w)
              simpa only [Function.comp_def, id_eq, one_smul, ContinuousLinearMap.flip_apply] using
                this
            have hd0 := (hasDerivAt_const t w).congr_of_eventuallyEq h2
            exact hd1.unique hd0
          have hd1 : HasDerivAt (fun t : ℝ => (fderiv ℝ B (t • w) w) w) (q w w w) 0 := by
            have hline0 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
              simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
            have hL0 := hL_d2 w
            rw [← zero_smul ℝ w] at hL0
            simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, zero_smul, q] using
              hL0.comp_hasDerivAt 0 hline0
          have hd0 := (hasDerivAt_const (0 : ℝ) (0 : Vec d)).congr_of_eventuallyEq hev
          exact hd1.unique hd0
        have h1 := hq_ww w w
        rw [hqw] at h1
        have : 2 * α w w = 0 := (smul_eq_zero.mp h1.symm).resolve_right hw
        linarith
    intro a b
    have h := hα_self (a + b)
    rw [hα_add, show α (a + b) a = α a a + α b a from by simp [α],
      show α (a + b) b = α a b + α b b from by simp [α], hα_self a, hα_self b] at h
    linarith
  have hpol : ∀ a b c : Vec d, q a b c + q a c b = (2 * α a b) • c + (2 * α a c) • b := by
    intro a b c
    have h := hq_ww a (b + c)
    have hL : q a (b + c) (b + c) = q a b b + q a b c + q a c b + q a c c := by
      simp only [q, map_add, add_apply]; abel
    rw [hL, hq_ww a b, hq_ww a c, hα_add a b c] at h
    have hdiff : q a b c + q a c b =
        ((2 * (α a b + α a c)) • (b + c)) - ((2 * α a b) • b) - ((2 * α a c) • c) := by
      rw [← h]; abel
    rw [hdiff]; module
  have e1 := hpol v v x
  have h1 : q v v x + q x v v = (2 * α v v) • x + (2 * α v x) • v := by
    rw [hq_sym x v v]; exact e1
  have hvv : α v v = 0 := by linarith [hα_skew v v]
  rw [hvv, mul_zero, zero_smul, zero_add] at h1
  refine ⟨4 * α v x, ?_⟩
  calc q v v x = (q v v x + q x v v) - q x v v := by abel
    _ = (2 * α v x) • v - (2 * α x v) • v := by rw [h1, hq_ww x v]
    _ = (4 * α v x) • v := by rw [hα_skew x v]; module

private lemma decomp_and_plane_lemma {d : ℕ} {B : Vec d → EndVec d} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hB0 : B 0 = 1)
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x)
    (hB_deriv_ww : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d,
      (fderiv ℝ B x w) w = (2 * projForm B x w) • B x w)
    {x : Vec d} (hx : x ∈ Metric.ball 0 r) (hxne : x ≠ 0) (v : Vec d) :
    ∃ η : ℝ, B x v = v + (fderiv ℝ B 0 x) v + η • x ∧
      (η ≠ 0 → ∃ a₀ b₀ : ℝ, (fderiv ℝ B 0 x) v = a₀ • x + b₀ • v) := by
  let C : Vec d → Vec d → Vec d := fun u w => (fderiv ℝ B 0 u) w
  have hC_self : ∀ w : Vec d, C w w = 0 := c_at_zero_self hr hB hB0 hBself
  have hC_skew : ∀ a b : Vec d, C a b = -C b a := by
    intro a b
    have h := hC_self (a + b)
    simp only [C, map_add, add_apply] at h
    have ha0 := hC_self a; have hb0 := hC_self b
    simp only [C] at ha0 hb0
    rw [ha0, hb0, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have h0 : (0 : Vec d) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hxx : (∑ i : Fin d, x i * x i) ≠ 0 := by
    intro hsum
    have hsq : ∀ i : Fin d, x i * x i = 0 := fun i =>
      le_antisymm (by
        have hle : x i * x i ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        linarith) (mul_self_nonneg (x i))
    exact hxne (funext fun i => mul_self_eq_zero.mp (hsq i))
  let num : ℝ → ℝ := fun t => ∑ i : Fin d, (t • v - B (t • v) x) i * x i
  let den : ℝ → ℝ := fun t => ∑ i : Fin d, (t • B x v - x) i * x i
  let μfn : ℝ → ℝ := fun t => num t / den t
  have hden0 : den 0 ≠ 0 := by
    have : den 0 = -(∑ i : Fin d, x i * x i) := by simp [den, Finset.sum_neg_distrib]
    rw [this]; exact neg_ne_zero.mpr hxx
  have hnum0 : num 0 = -(∑ i : Fin d, x i * x i) := by simp [num, hB0, Finset.sum_neg_distrib]
  have hμ0 : μfn 0 = 1 := by
    simp only [μfn, hnum0, show den 0 = -(∑ i : Fin d, x i * x i) by
      simp [den, Finset.sum_neg_distrib]]
    exact div_self (neg_ne_zero.mpr hxx)
  have hopen_tv : IsOpen {t : ℝ | t • v ∈ Metric.ball 0 r} :=
    Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hBtv_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => B (t • v) x) 0 := by
    have h0' : (0 : ℝ) • v ∈ Metric.ball (0 : Vec d) r := by simpa using h0
    have h1 := (hB.contDiffAt (Metric.isOpen_ball.mem_nhds h0')).comp (0 : ℝ)
      (contDiffAt_id.smul contDiffAt_const)
    exact h1.clm_apply contDiffAt_const
  have hnum_smooth : ContDiffAt ℝ (⊤ : ℕ∞) num 0 := by
    refine ContDiffAt.sum fun i _ => ?_
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (t • v - B (t • v) x) i) 0 :=
      (coordCLM i).contDiff.contDiffAt.comp 0
        ((contDiffAt_id.smul contDiffAt_const).sub hBtv_smooth)
    exact h1.mul contDiffAt_const
  have hden_smooth : ContDiffAt ℝ (⊤ : ℕ∞) den 0 := by
    refine ContDiffAt.sum fun i _ => ?_
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (t • B x v - x) i) 0 :=
      (coordCLM i).contDiff.contDiffAt.comp 0
        ((contDiffAt_id.smul contDiffAt_const).sub contDiffAt_const)
    exact h1.mul contDiffAt_const
  have hμ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) μfn 0 := hnum_smooth.div hden_smooth hden0
  have hF_zero : (fun t : ℝ => t • v - B (t • v) x - μfn t • (t • B x v - x)) =ᶠ[nhds (0 : ℝ)]
      fun _ => (0 : Vec d) := by
    have hev_den : ∀ᶠ t in nhds (0 : ℝ), den t ≠ 0 :=
      hden_smooth.continuousAt.eventually_ne hden0
    have hev_ball : ∀ᶠ t in nhds (0 : ℝ), t • v ∈ Metric.ball 0 r :=
      hopen_tv.mem_nhds (by simpa using h0)
    refine (hev_den.and hev_ball).mono fun t ⟨hdt, hbt⟩ => ?_
    obtain ⟨μ, _, hμ⟩ := segment_parallel_mu hB hu hBself hB_deriv_ww hx hbt
    rw [map_smul] at hμ
    have hμ_eq : μfn t = μ := by
      have hdot : num t = μ * den t := by
        simp only [num, den, hμ, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      simp only [μfn, hdot, mul_div_cancel_right₀ μ hdt]
    dsimp only
    rw [hμ_eq, hμ, sub_self]
  let F : ℝ → Vec d := fun t => t • v - B (t • v) x - μfn t • (t • B x v - x)
  have hBtv_d1 : ∀ t, t • v ∈ Metric.ball 0 r →
      HasDerivAt (fun s : ℝ => B (s • v) x) ((fderiv ℝ B (t • v) v) x) t := by
    intro t ht
    have hBt := (hB.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt one_le_top_smooth
    have h1 : HasFDerivAt (fun z => B z x) ((fderiv ℝ B (t • v)).flip x) (t • v) :=
      (hBt.hasFDerivAt.clm_apply (hasFDerivAt_const x _)).congr_fderiv (by ext a; simp)
    have := h1.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
    simpa only [Function.comp_def, id_eq, one_smul, ContinuousLinearMap.flip_apply] using this
  have hF_d1 : ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt F (v - (fderiv ℝ B (t • v) v) x -
        (μfn t • B x v + deriv μfn t • (t • B x v - x))) t := by
    have hev_μ : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ μfn t :=
      ((hμ_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eventually
        (by simp)).mono fun t ht => ht.differentiableAt (by simp)
    have hev_b : ∀ᶠ t in nhds (0 : ℝ), t • v ∈ Metric.ball 0 r :=
      hopen_tv.mem_nhds (by simpa using h0)
    refine (hev_μ.and hev_b).mono fun t ⟨hdμ, hbt⟩ => ?_
    have hd_tv : HasDerivAt (fun s : ℝ => s • v) v t := by
      have := (hasDerivAt_id t).smul_const v
      simpa only [id_eq, one_smul] using this
    have hd_bxv : HasDerivAt (fun s : ℝ => s • B x v - x) (B x v) t := by
      have := ((hasDerivAt_id t).smul_const (B x v)).fun_sub (hasDerivAt_const t x)
      simpa only [id_eq, one_smul, sub_zero] using this
    exact (hd_tv.fun_sub (hBtv_d1 t hbt)).fun_sub (hdμ.hasDerivAt.fun_smul hd_bxv)
  have hF'_0 : v - C v x - (B x v + deriv μfn 0 • (-x)) = 0 := by
    have hd0 : HasDerivAt F 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Vec d)).congr_of_eventuallyEq hF_zero
    have heq := hF_d1.self_of_nhds.unique hd0
    simpa [C, hμ0] using heq
  set η : ℝ := deriv μfn 0
  have hBxv : B x v = v + C x v + η • x := by
    rw [hC_skew v x] at hF'_0
    have : B x v - (v + C x v + η • x) = -(v - -C x v - (B x v + η • -x)) := by module
    exact sub_eq_zero.mp (by rw [this, hF'_0, neg_zero])
  refine ⟨η, hBxv, fun hη => ?_⟩
  have hderivF_zero : deriv F =ᶠ[nhds (0 : ℝ)] fun _ => (0 : Vec d) := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), F =ᶠ[nhds t] fun _ => (0 : Vec d) :=
      hF_zero.eventuallyEq_nhds
    exact h1.mono fun t ht => ((hasDerivAt_const t (0 : Vec d)).congr_of_eventuallyEq ht).deriv
  have hderivF_eq : deriv F =ᶠ[nhds (0 : ℝ)]
      fun t => v - (fderiv ℝ B (t • v) v) x -
        (μfn t • B x v + deriv μfn t • (t • B x v - x)) :=
    hF_d1.mono fun t ht => ht.deriv
  have hd_dBtv : HasDerivAt (fun t : ℝ => (fderiv ℝ B (t • v) v) x)
      (((fderiv ℝ (fderiv ℝ B) 0 v) v) x) 0 := by
    have hBat0 := hB.contDiffAt (Metric.isOpen_ball.mem_nhds h0)
    have hdf := ((hBat0.fderiv_right top_succ_le_top).differentiableAt
      one_le_top_smooth).hasFDerivAt
    have h1a : HasFDerivAt (fun z => fderiv ℝ B z v) ((fderiv ℝ (fderiv ℝ B) 0).flip v) 0 :=
      (hdf.clm_apply (hasFDerivAt_const v 0)).congr_fderiv (by ext a; simp)
    have h1 : HasFDerivAt (fun z => (fderiv ℝ B z v) x)
        (((fderiv ℝ (fderiv ℝ B) 0).flip v).flip x) 0 :=
      (h1a.clm_apply (hasFDerivAt_const x 0)).congr_fderiv (by ext a; simp)
    have hline0 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [← zero_smul ℝ v] at h1
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, zero_smul] using
      h1.comp_hasDerivAt 0 hline0
  have hd_dμ : DifferentiableAt ℝ (deriv μfn) 0 := by
    change DifferentiableAt ℝ (fun t => fderiv ℝ μfn t 1) 0
    exact ((hμ_smooth.fderiv_right top_succ_le_top).clm_apply contDiffAt_const).differentiableAt
      one_le_top_smooth
  have hd_μ0 : HasDerivAt μfn η 0 := (hμ_smooth.differentiableAt one_le_top_smooth).hasDerivAt
  have hd_bxv0 : HasDerivAt (fun s : ℝ => s • B x v - x) (B x v) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (B x v)).fun_sub (hasDerivAt_const 0 x)
    simpa only [id_eq, one_smul, sub_zero] using this
  have hd_rhs : HasDerivAt
      (fun t => v - (fderiv ℝ B (t • v) v) x -
        (μfn t • B x v + deriv μfn t • (t • B x v - x)))
      (0 - ((fderiv ℝ (fderiv ℝ B) 0 v) v) x -
        (η • B x v + (η • B x v + deriv (deriv μfn) 0 • ((0 : ℝ) • B x v - x)))) 0 :=
    ((hasDerivAt_const 0 v).fun_sub hd_dBtv).fun_sub
      ((hd_μ0.smul_const (B x v)).fun_add (hd_dμ.hasDerivAt.fun_smul hd_bxv0))
  have hd_zero : HasDerivAt (deriv F) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Vec d)).congr_of_eventuallyEq hderivF_zero
  have hF''_0 := (hd_rhs.congr_of_eventuallyEq hderivF_eq).unique hd_zero
  obtain ⟨c₂, hc₂⟩ := d2B_parallel_at_zero hr hB hu hB0 hBself hB_deriv_ww v x
  rw [hc₂, hBxv] at hF''_0
  set m2 : ℝ := deriv (deriv μfn) 0
  have hlin : (2 * η) • C x v = (m2 - 2 * η ^ 2) • x + (-c₂ - 2 * η) • v := by
    have : (2 * η) • C x v - ((m2 - 2 * η ^ 2) • x + (-c₂ - 2 * η) • v) =
        -(0 - c₂ • v - (η • (v + C x v + η • x) +
          (η • (v + C x v + η • x) + m2 • ((0 : ℝ) • (v + C x v + η • x) - x)))) := by
      module
    exact sub_eq_zero.mp (by rw [this, hF''_0, neg_zero])
  refine ⟨(2 * η)⁻¹ * (m2 - 2 * η ^ 2), (2 * η)⁻¹ * (-c₂ - 2 * η), ?_⟩
  have h2η : 2 * η ≠ 0 := mul_ne_zero (by norm_num) hη
  have := congrArg (fun z : Vec d => (2 * η)⁻¹ • z) hlin
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h2η, one_smul] at this
  exact this

/-- General-dimension Projective Rigidity (`d : ℕ`): every smooth flat normal-coordinate coframe
sending straight lines to pregeodesics actually sends them to affine geodesics (`S = 0`). -/
private lemma projective_rigidity_general {d : ℕ} {B : Vec d → EndVec d} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 r))
    (hu : ∀ x ∈ Metric.ball 0 r, IsUnit (B x))
    (hB0 : B 0 = 1)
    (hBself : ∀ x ∈ Metric.ball 0 r, B x x = x)
    (hpre : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d, ∃ c : ℝ, christoffel B x w w = c • w) :
    ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d, symChristoffel B x u v = 0 := by
  by_cases hd : d ≤ 1
  · intro x hx u v
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · ext k; exact Fin.elim0 k
    · have hB_one : ∀ y ∈ Metric.ball (0 : Vec 1) r, B y = 1 := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0, hB0]
        · have hy0' : y 0 ≠ 0 := by
            intro h; exact hy0 (by ext i; fin_cases i; exact h)
          ext w k
          fin_cases k
          have hw : w = (w 0 / y 0) • y := by
            ext i; fin_cases i; simp [div_mul_cancel₀ _ hy0']
          rw [hw, map_smul, hBself y hy]
          rfl
      have hfd0 : fderiv ℝ B x = 0 :=
        ((hasFDerivAt_const (1 : EndVec 1) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hB_one)).fderiv
      simp [symChristoffel, christoffel, hfd0]
  have hS_psi : ∀ x ∈ Metric.ball 0 r, ∀ u v : Vec d,
      symChristoffel B x u v = projForm B x u • v + projForm B x v • u := by
    intro x hx
    refine symmetric_bilinear_parallel (S := symChristoffel B x)
      (fun u₁ u₂ v => by
        simp only [symChristoffel, christoffel_linear_u, christoffel_linear_v]; module)
      (fun c u v => by simp only [symChristoffel, christoffel_smul_u, christoffel_smul_v]; module)
      (fun u v => by simp [symChristoffel, add_comm])
      (fun w => by
        obtain ⟨c, hc⟩ := hpre x hx w
        exact ⟨c, by simp [symChristoffel, hc]; module⟩)
  have hB_deriv_ww : ∀ x ∈ Metric.ball 0 r, ∀ w : Vec d,
      (fderiv ℝ B x w) w = (2 * projForm B x w) • B x w := by
    intro x hx w
    have h1 : christoffel B x w w = (2 * projForm B x w) • w := by
      have h2 := hS_psi x hx w w
      simp only [symChristoffel] at h2
      have h3 : (2 : ℝ)⁻¹ • (christoffel B x w w + christoffel B x w w) = christoffel B x w w := by
        module
      rw [h3] at h2
      rw [h2]; module
    have h2 := congrArg (fun z => B x z) h1
    simpa only [christoffel, endVec_cancel_right (hu x hx), map_smul] using h2
  let C : Vec d → Vec d → Vec d := fun u v => (fderiv ℝ B 0 u) v
  have hC_self : ∀ v : Vec d, C v v = 0 := c_at_zero_self hr hB hB0 hBself
  have hC_skew : ∀ u v : Vec d, C u v = -C v u := by
    intro u v
    have h := hC_self (u + v)
    simp only [C, map_add, add_apply] at h
    have hu0 := hC_self u; have hv0 := hC_self v
    simp only [C] at hu0 hv0
    rw [hu0, hv0, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hdecomp_and_plane : ∀ x ∈ Metric.ball 0 r, x ≠ 0 → ∀ v : Vec d,
      ∃ η : ℝ, B x v = v + C x v + η • x ∧
        (η ≠ 0 → ∃ a₀ b₀ : ℝ, C x v = a₀ • x + b₀ • v) := fun x hx hxne v =>
    decomp_and_plane_lemma hr hB hu hB0 hBself hB_deriv_ww hx hxne v
  let ψ : Vec d → Vec d → ℝ := projForm B
  -- Step 5: Prove η = 0 for every x ∈ ball 0 r \ {0} and every v : Vec d using 2-plane reduction!
  have hB_affine : ∀ x ∈ Metric.ball 0 r, ∀ v : Vec d, B x v = v + C x v := by
    intro x hx v
    by_cases hx0 : x = 0
    · subst hx0; simp [hB0, C]
    · obtain ⟨η, hBxv, hplane⟩ := hdecomp_and_plane x hx hx0 v
      suffices hη0 : η = 0 by rw [hBxv, hη0, zero_smul, add_zero]
      by_contra hη
      obtain ⟨a₀, b₀, hCxv⟩ := hplane hη
      -- Check x and v are linearly independent (if v = c • x, then B x v = v => η = 0).
      have hind : ∀ s t : ℝ, s • x + t • v = 0 → s = 0 ∧ t = 0 := by
        intro s t hst
        by_cases ht : t = 0
        · subst ht; simp at hst
          exact ⟨hst.resolve_right hx0, rfl⟩
        · exfalso
          have hv : v = (-t⁻¹ * s) • x := by
            have h1 : t • v = -(s • x) := eq_neg_of_add_eq_zero_right hst
            have h2 := congrArg (fun z : Vec d => t⁻¹ • z) h1
            simpa [smul_smul, inv_mul_cancel₀ ht, neg_mul] using h2
          rw [hv, map_smul, hBself x hx, show C x ((-t⁻¹ * s) • x) = 0 by
            simp [C, hC_self x], add_zero] at hBxv
          have : η • x = 0 := by
            have h1 : (-t⁻¹ * s) • x + η • x = (-t⁻¹ * s) • x + 0 := by
              rw [add_zero]; exact hBxv.symm
            exact add_left_cancel h1
          exact hη ((smul_eq_zero.mp this).resolve_right hx0)
      -- Choose r' > 1 and δ > 0 so ι(s, t) = s • x + (δ * t) • v maps ball 0 r' into ball 0 r!
      have hx_norm : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set r' : ℝ := (1 + r / ‖x‖) / 2
      have hr'_gt1 : 1 < r' := by
        have : 1 < r / ‖x‖ := (one_lt_div hx_pos).mpr hx_norm
        simp only [r']; linarith
      have hr'_pos : 0 < r' := by linarith
      have hr'x : r' * ‖x‖ < r := by
        have h1 : r' * ‖x‖ = (‖x‖ + r) / 2 := by
          simp only [r']; field_simp [ne_of_gt hx_pos]
        linarith
      set δ : ℝ := (r - r' * ‖x‖) / (2 * r' * (‖v‖ + 1))
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr'x) (by positivity)
      let v' : Vec d := δ • v
      have hind' : ∀ s t : ℝ, s • x + t • v' = 0 → s = 0 ∧ t = 0 := by
        intro s t hst
        have hst' : s • x + (t * δ) • v = 0 := by simpa [v', smul_smul] using hst
        obtain ⟨hs, htd⟩ := hind s (t * δ) hst'
        exact ⟨hs, (mul_eq_zero.mp htd).resolve_right (ne_of_gt hδ_pos)⟩
      -- Embedding ι : Vec 2 →L[ℝ] Vec d and Gram-matrix left-inverse π : Vec d →L[ℝ] Vec 2!
      let ι : Vec 2 →L[ℝ] Vec d :=
        (coordCLM 0).smulRight x + (coordCLM 1).smulRight v'
      have hι_apply : ∀ y : Vec 2, ι y = y 0 • x + y 1 • v' := fun y => rfl
      have hι_maps : ∀ y ∈ Metric.ball (0 : Vec 2) r', ι y ∈ Metric.ball 0 r := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        have hy0 : |y 0| < r' := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ norm_le_pi_norm y 0) hy
        have hy1 : |y 1| < r' := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ norm_le_pi_norm y 1) hy
        calc ‖ι y‖ = ‖y 0 • x + y 1 • v'‖ := rfl
          _ ≤ ‖y 0 • x‖ + ‖y 1 • v'‖ := norm_add_le _ _
          _ = |y 0| * ‖x‖ + |y 1| * (δ * ‖v‖) := by
              simp [v', norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
          _ ≤ r' * ‖x‖ + r' * (δ * ‖v‖) := by
              have h1 : |y 0| * ‖x‖ ≤ r' * ‖x‖ :=
                mul_le_mul_of_nonneg_right (le_of_lt hy0) (norm_nonneg x)
              have h2 : |y 1| * (δ * ‖v‖) ≤ r' * (δ * ‖v‖) :=
                mul_le_mul_of_nonneg_right (le_of_lt hy1) (by positivity)
              linarith
          _ < r := by
              have hδv : r' * (δ * ‖v‖) ≤ (r - r' * ‖x‖) / 2 := by
                have h2r : 0 < 2 * r' * (‖v‖ + 1) := by positivity
                have hle : ‖v‖ ≤ ‖v‖ + 1 := by linarith
                simp only [δ]
                rw [show r' * ((r - r' * ‖x‖) / (2 * r' * (‖v‖ + 1)) * ‖v‖) =
                    ((r - r' * ‖x‖) / 2) * (‖v‖ / (‖v‖ + 1)) by
                  field_simp [ne_of_gt hr'_pos]]
                have hfrac : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr hle
                nlinarith [sub_pos.mpr hr'x]
              linarith
      -- Gram matrix G of (x, v') is strictly positive determinant (since x, v' are lin. indep.)!
      let ip : Vec d → Vec d → ℝ := fun a b => ∑ i : Fin d, a i * b i
      set g00 : ℝ := ip x x
      set g01 : ℝ := ip x v'
      set g11 : ℝ := ip v' v'
      set detG : ℝ := g00 * g11 - g01 ^ 2
      have hg00_pos : 0 < g00 := by
        have hnn : 0 ≤ g00 := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
        refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
        have hsq : ∀ i : Fin d, x i * x i = 0 := fun i =>
          le_antisymm (by
            have hle : x i * x i ≤ g00 :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            linarith) (mul_self_nonneg (x i))
        exact hx0 (funext fun i => mul_self_eq_zero.mp (hsq i))
      have hdetG_ne : detG ≠ 0 := by
        intro h0
        -- g00 • v' - g01 • x has squared norm g00 * detG = 0!
        have hnorm0 : ip (g00 • v' - g01 • x) (g00 • v' - g01 • x) = g00 * detG := by
          simp only [ip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∀ i : Fin d, (g00 * v' i - g01 * x i) * (g00 * v' i - g01 * x i) =
              g00 ^ 2 * (v' i * v' i) - 2 * g00 * g01 * (x i * v' i) + g01 ^ 2 * (x i * x i) :=
            fun i => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change g00 ^ 2 * g11 - 2 * g00 * g01 * g01 + g01 ^ 2 * g00 = g00 * (g00 * g11 - g01 ^ 2)
          ring
        rw [h0, mul_zero] at hnorm0
        have hvec0 : g00 • v' - g01 • x = 0 := by
          ext i
          have hsq : (g00 • v' - g01 • x) i * (g00 • v' - g01 • x) i = 0 :=
            le_antisymm (by
              have hle : (g00 • v' - g01 • x) i * (g00 • v' - g01 • x) i ≤
                  ip (g00 • v' - g01 • x) (g00 • v' - g01 • x) :=
                Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
              linarith) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp hsq
        have hcomb : (-g01) • x + g00 • v' = 0 := by
          have : (-g01) • x + g00 • v' = g00 • v' - g01 • x := by module
          rw [this, hvec0]
        exact ne_of_gt hg00_pos (hind' (-g01) g00 hcomb).2
      let ipL : Vec d → Vec d →L[ℝ] ℝ := fun a => ∑ i : Fin d, a i • coordCLM i
      have hipL : ∀ a z : Vec d, ipL a z = ip a z := by
        intro a z
        simp only [ipL, ip, sum_apply, smul_apply, coordCLM_apply, smul_eq_mul]
      let π : Vec d →L[ℝ] Vec 2 :=
        ((detG⁻¹ * g11) • ipL x - (detG⁻¹ * g01) • ipL v').smulRight (Pi.single 0 1) +
        ((-(detG⁻¹ * g01)) • ipL x + (detG⁻¹ * g00) • ipL v').smulRight (Pi.single 1 1)
      have hπ_ι : ∀ y : Vec 2, π (ι y) = y := by
        intro y
        have hipx : ip x (ι y) = y 0 * g00 + y 1 * g01 := by
          simp only [ip, hι_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g00, g01]
          have h1 : ∀ i, x i * (y 0 * x i + y 1 * v' i) =
              y 0 * (x i * x i) + y 1 * (x i * v' i) := fun i => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hipv : ip v' (ι y) = y 0 * g01 + y 1 * g11 := by
          simp only [ip, hι_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g01, g11]
          have h1 : ∀ i, v' i * (y 0 * x i + y 1 * v' i) =
              y 0 * (x i * v' i) + y 1 * (v' i * v' i) := fun i => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        ext i
        fin_cases i
        · dsimp only [Fin.zero_eta, Fin.isValue]
          simp only [π, add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
            hipL, hipx, hipv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, mul_one]
          simp only [detG] at hdetG_ne ⊢
          field_simp [hdetG_ne]; ring
        · dsimp only [Fin.mk_one, Fin.isValue]
          simp only [π, add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
            hipL, hipx, hipv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_add, mul_one]
          simp only [detG] at hdetG_ne ⊢
          field_simp [hdetG_ne]; ring
      -- B (ι y) preserves range ι!
      have hB_preserves : ∀ y ∈ Metric.ball (0 : Vec 2) r', ∀ w : Vec 2,
          ∃ z : Vec 2, B (ι y) (ι w) = ι z := by
        intro y hy w
        by_cases hy0 : y = 0
        · subst hy0; exact ⟨w, by simp [hB0]⟩
        · have hιy_ne : ι y ≠ 0 := by
            intro h0
            obtain ⟨hs, ht⟩ := hind' (y 0) (y 1) h0
            exact hy0 (by ext i; fin_cases i <;> assumption)
          obtain ⟨ηy, hBy, _⟩ := hdecomp_and_plane (ι y) (hι_maps y hy) hιy_ne (ι w)
          have hC_yw : C (ι y) (ι w) =
              (δ * (y 0 * w 1 - y 1 * w 0)) • (a₀ • x + b₀ • v) := by
            rw [← hCxv]
            simp only [hι_apply, v', C, map_add, add_apply, map_smul, smul_apply]
            have hxx0 : (fderiv ℝ B 0 x) x = 0 := hC_self x
            have hvv0 : (fderiv ℝ B 0 v) v = 0 := hC_self v
            have hvx : (fderiv ℝ B 0 v) x = -((fderiv ℝ B 0 x) v) := hC_skew v x
            rw [hxx0, hvv0, hvx]
            module
          refine ⟨fun i => if i = 0 then
              w 0 + δ * (y 0 * w 1 - y 1 * w 0) * a₀ + ηy * y 0
            else w 1 + (y 0 * w 1 - y 1 * w 0) * b₀ + ηy * y 1, ?_⟩
          rw [hBy, hC_yw, hι_apply, hι_apply, hι_apply]
          simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, v']
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          have hb_eq : (δ * (y 0 * w 1 - y 1 * w 0)) • (b₀ • v) =
              ((y 0 * w 1 - y 1 * w 0) * b₀) • (δ • v) := by module
          module
      -- Define 2D restricted coframe B₂ : Vec 2 → EndVec 2!
      let B₂ : Vec 2 → EndVec 2 := fun y => π.comp ((B (ι y)).comp ι)
      have hι_B₂ : ∀ y ∈ Metric.ball (0 : Vec 2) r', ∀ w : Vec 2,
          ι (B₂ y w) = B (ι y) (ι w) := by
        intro y hy w
        obtain ⟨z, hz⟩ := hB_preserves y hy w
        simp only [B₂, ContinuousLinearMap.comp_apply, hz, hπ_ι]
      have hB₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) B₂ (Metric.ball 0 r') := by
        have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B (ι y)) (Metric.ball 0 r') :=
          hB.comp ι.contDiff.contDiffOn (fun y hy => hι_maps y hy)
        exact contDiffOn_const.clm_comp (hcomp.clm_comp contDiffOn_const)
      have hB₂_unit : ∀ y ∈ Metric.ball (0 : Vec 2) r', IsUnit (B₂ y) := by
        intro y hy
        -- B₂ y is injective on finite-dimensional Vec 2, hence det ≠ 0!
        have hinj : Function.Injective (B₂ y) := by
          intro w₁ w₂ hEq
          have h1 : B (ι y) (ι w₁) = B (ι y) (ι w₂) := by
            rw [← hι_B₂ y hy w₁, ← hι_B₂ y hy w₂, hEq]
          have h2 := congrArg (fun z => Ring.inverse (B (ι y)) z) h1
          simp only [endVec_cancel_left (hu (ι y) (hι_maps y hy))] at h2
          have h3 := congrArg π h2
          simpa only [hπ_ι] using h3
        have hdet_ne : (endToMat (B₂ y)).det ≠ 0 := by
          intro hdet0
          have hsurj : Function.Surjective (B₂ y).toLinearMap :=
            LinearMap.injective_iff_surjective.mp hinj
          have hbij : Function.Bijective (B₂ y).toLinearMap := ⟨hinj, hsurj⟩
          let e := LinearEquiv.ofBijective (B₂ y).toLinearMap hbij
          have hunit : IsUnit (B₂ y) :=
            ⟨⟨B₂ y, e.symm.toLinearMap.toContinuousLinearMap,
              by ext w k; exact congrFun (e.apply_symm_apply w) k,
              by ext w k; exact congrFun (e.symm_apply_apply w) k⟩, rfl⟩
          exact (isUnit_endVec_iff_det_ne_zero (B₂ y)).mp hunit hdet0
        exact (isUnit_endVec_iff_det_ne_zero (B₂ y)).mpr hdet_ne
      have hB₂_0 : B₂ 0 = 1 := by
        ext w k
        simp only [B₂, ContinuousLinearMap.comp_apply, map_zero, hB0,
          one_apply_eq_self, hπ_ι]
      have hB₂_self : ∀ y ∈ Metric.ball (0 : Vec 2) r', B₂ y y = y := by
        intro y hy
        simp only [B₂, ContinuousLinearMap.comp_apply, hBself (ι y) (hι_maps y hy), hπ_ι]
      have hB₂_fderiv : ∀ y ∈ Metric.ball (0 : Vec 2) r', ∀ a w : Vec 2,
          (fderiv ℝ B₂ y a) w = π ((fderiv ℝ B (ι y) (ι a)) (ι w)) := by
        intro y hy a w
        have hBy := (hB.contDiffAt (Metric.isOpen_ball.mem_nhds (hι_maps y hy))).differentiableAt
          one_le_top_smooth
        have hd1 : HasFDerivAt (fun z => B (ι z) (ι w))
            (((fderiv ℝ B (ι y)).flip (ι w)).comp ι) y :=
          ((hBy.hasFDerivAt.clm_apply (hasFDerivAt_const (ι w) (ι y))).congr_fderiv
            (by ext z; simp)).comp y ι.hasFDerivAt
        have hd2 : HasFDerivAt (fun z => B₂ z w)
            (π.comp (((fderiv ℝ B (ι y)).flip (ι w)).comp ι)) y :=
          π.hasFDerivAt.comp y hd1
        have hdL : HasFDerivAt (fun z => B₂ z w) ((fderiv ℝ B₂ y).flip w) y :=
          (((hB₂_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
            one_le_top_smooth).hasFDerivAt.clm_apply (hasFDerivAt_const w y)).congr_fderiv
            (by ext z; simp)
        have heq := hdL.unique hd2
        have happ := congrFun (congrArg DFunLike.coe heq) a
        simpa using happ
      have hB₂_pre : ∀ y ∈ Metric.ball (0 : Vec 2) r', ∀ w : Vec 2,
          ∃ c : ℝ, christoffel B₂ y w w = c • w := by
        intro y hy w
        refine ⟨2 * ψ (ι y) (ι w), ?_⟩
        have h1 : (fderiv ℝ B₂ y w) w = (2 * ψ (ι y) (ι w)) • B₂ y w := by
          rw [hB₂_fderiv y hy w w, hB_deriv_ww (ι y) (hι_maps y hy) (ι w), map_smul]
          rfl
        have h2 := congrArg (fun z => Ring.inverse (B₂ y) z) h1
        simpa only [christoffel, map_smul, endVec_cancel_left (hB₂_unit y hy)] using h2
      -- Apply the 2D theorem to B₂!
      obtain ⟨u₀, hu₀⟩ :=
        projective_rigidity_dim2 hr'_pos hB₂_smooth hB₂_unit hB₂_0 hB₂_self hB₂_pre
      -- Compare u₀ with fderiv B₂ 0!
      have hu₀_eq : ∀ y w : Vec 2,
          (y 0 * w 1 - y 1 * w 0) • u₀ = π (C (ι y) (ι w)) := by
        intro y w
        have h0' : (0 : Vec 2) ∈ Metric.ball 0 r' := Metric.mem_ball_self hr'_pos
        have hfd0 := hB₂_fderiv 0 h0' y w
        have hev : (fun z : Vec 2 => B₂ z w) =ᶠ[nhds 0]
            fun z => w + (z 0 * w 1 - z 1 * w 0) • u₀ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0') fun z hz => hu₀ z hz w
        have hsc : HasFDerivAt (fun z : Vec 2 => z 0 * w 1 - z 1 * w 0)
            (w 1 • coordCLM 0 - w 0 • coordCLM 1) 0 := by
          have h1 : HasFDerivAt (fun z : Vec 2 => z 0 * w 1) (w 1 • coordCLM 0) 0 :=
            (((coordCLM 0).hasFDerivAt (x := 0)).fun_mul (hasFDerivAt_const (w 1) 0)).congr_fderiv
              (by ext a; simp)
          have h2 : HasFDerivAt (fun z : Vec 2 => z 1 * w 0) (w 0 • coordCLM 1) 0 :=
            (((coordCLM 1).hasFDerivAt (x := 0)).fun_mul (hasFDerivAt_const (w 0) 0)).congr_fderiv
              (by ext a; simp)
          exact h1.fun_sub h2
        have hdR : HasFDerivAt (fun z : Vec 2 => w + (z 0 * w 1 - z 1 * w 0) • u₀)
            ((w 1 • coordCLM 0 - w 0 • coordCLM 1).smulRight u₀) 0 := by
          have := (hasFDerivAt_const w 0).fun_add (hsc.smul_const u₀)
          exact this.congr_fderiv (by ext a; simp)
        have hdL : HasFDerivAt (fun z : Vec 2 => B₂ z w) ((fderiv ℝ B₂ 0).flip w) 0 :=
          (((hB₂_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds h0')).differentiableAt
            one_le_top_smooth).hasFDerivAt.clm_apply (hasFDerivAt_const w 0)).congr_fderiv
            (by ext a; simp)
        have heq := hdL.unique (hdR.congr_of_eventuallyEq hev)
        have happ := congrFun (congrArg DFunLike.coe heq) y
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
          sub_apply, smul_apply, coordCLM_apply, smul_eq_mul] at happ
        rw [hfd0, show ι 0 = 0 from map_zero ι] at happ
        have hring : w 1 * y 0 - w 0 * y 1 = y 0 * w 1 - y 1 * w 0 := by ring
        rw [hring] at happ
        exact happ.symm
      -- Evaluate at y = e0 = (1, 0) ∈ ball 0 r' and w = e1 = (0, 1)!
      set e0_2 : Vec 2 := Pi.single 0 1
      set e1_2 : Vec 2 := Pi.single 1 1
      have he0_mem : e0_2 ∈ Metric.ball (0 : Vec 2) r' := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖e0_2‖ = 1 := by simp [e0_2, Pi.norm_single]
        linarith
      have hB₂_e0e1 : B₂ e0_2 e1_2 = e1_2 + π (C (ι e0_2) (ι e1_2)) := by
        rw [hu₀ e0_2 he0_mem e1_2, hu₀_eq e0_2 e1_2]
      have hι_e0 : ι e0_2 = x := by simp [hι_apply, e0_2]
      have hι_e1 : ι e1_2 = v' := by simp [hι_apply, e1_2]
      have hB₂_direct : B₂ e0_2 e1_2 = e1_2 + π (C x v') + (δ * η) • e0_2 := by
        simp only [B₂, ContinuousLinearMap.comp_apply, hι_e0, hι_e1, v', map_smul, hBxv,
          map_add, C]
        have hπx : π x = e0_2 := by rw [← hι_e0, hπ_ι]
        have hπv' : δ • π v = e1_2 := by
          rw [← map_smul, show δ • v = v' from rfl, ← hι_e1, hπ_ι]
        rw [hπx, smul_add, smul_add, hπv']
        module
      rw [hι_e0, hι_e1] at hB₂_e0e1
      have hdiff : (δ * η) • e0_2 = 0 := by
        have h1 : e1_2 + π (C x v') + (δ * η) • e0_2 = e1_2 + π (C x v') + 0 := by
          rw [add_zero, ← hB₂_direct, hB₂_e0e1]
        exact add_left_cancel h1
      have h0 := congrFun hdiff 0
      simp only [Pi.smul_apply, smul_eq_mul, e0_2, Pi.single_eq_same, mul_one, Pi.zero_apply] at h0
      exact hη ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hδ_pos))
  -- Step 6: Since B x v = v + C x v on ball 0 r, (fderiv B x u) v = C u v is skew in (u, v),
  -- so symChristoffel B x u v = 0!
  intro x hx u v
  have hfd_B : ∀ a b : Vec d, (fderiv ℝ B x a) b = C a b := by
    intro a b
    have hev : (fun z => B z b) =ᶠ[nhds x] fun z => b + C z b :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz => hB_affine z hz b
    have hdL : HasFDerivAt (fun z => B z b) ((fderiv ℝ B x).flip b) x :=
      (((hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
        one_le_top_smooth).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).congr_fderiv
        (by ext z; simp)
    have hdR : HasFDerivAt (fun z => b + C z b) ((fderiv ℝ B 0).flip b) x := by
      have hlin : HasFDerivAt (fun z => C z b) ((fderiv ℝ B 0).flip b) x :=
        ((fderiv ℝ B 0).flip b).hasFDerivAt
      simpa using (hasFDerivAt_const b x).fun_add hlin
    have heq := hdL.unique (hdR.congr_of_eventuallyEq hev)
    have happ := congrFun (congrArg DFunLike.coe heq) a
    simpa [C] using happ
  simp only [symChristoffel, christoffel, hfd_B, hC_skew v u, map_neg, add_neg_cancel, smul_zero]

/-! ### Part F: Explicit Non-Symmetric Witness for `d ≥ 2` and Final Assembly -/

private lemma exists_nonsymmetric_flat_connection (d : ℕ) (hd : 2 ≤ d) :
    ∃ F : FlatConnectionExp d,
      MapsStraightLinesToPregeodesics F ∧
      ∃ u v : Vec d, torsion F.B F.p u v ≠ 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let C : Vec d →L[ℝ] EndVec d :=
    (coordCLM i0).smulRight (elemEnd i0 i1) - (coordCLM i1).smulRight (elemEnd i0 i0)
  let B : Vec d → EndVec d := fun x => 1 + C x
  have hB_apply : ∀ x w : Vec d, ∀ k : Fin d,
      B x w k = w k + (if k = i0 then x i0 * w i1 - x i1 * w i0 else 0) := by
    intro x w k
    simp only [B, C, add_apply, one_apply_eq_self, sub_apply,
      ContinuousLinearMap.smulRight_apply, coordCLM_apply, smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, elemEnd_apply, smul_eq_mul]
    split_ifs <;> ring
  have hB_smooth : ContDiffOn ℝ (⊤ : ℕ∞) B (Metric.ball 0 (2 : ℝ)⁻¹) :=
    (contDiff_const.add C.contDiff).contDiffOn
  have hB_unit : ∀ x ∈ Metric.ball (0 : Vec d) (2 : ℝ)⁻¹, IsUnit (B x) := by
    intro x hx
    have hx1 : |x i1| < (2 : ℝ)⁻¹ := by
      have h1 : ‖x i1‖ ≤ ‖x‖ := norm_le_pi_norm x i1
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt h1 hx
    have hden : 1 - x i1 ≠ 0 := by linarith [abs_lt.mp hx1]
    let A : EndVec d :=
      1 + ((1 - x i1)⁻¹ * x i1) • elemEnd i0 i0 - ((1 - x i1)⁻¹ * x i0) • elemEnd i0 i1
    have hA_apply : ∀ w : Vec d, ∀ k : Fin d,
        A w k = w k + (if k = i0 then (1 - x i1)⁻¹ * (x i1 * w i0 - x i0 * w i1) else 0) := by
      intro w k
      simp only [A, sub_apply, add_apply, one_apply_eq_self, smul_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, elemEnd_apply, smul_eq_mul]
      split_ifs <;> ring
    refine ⟨⟨B x, A, ?_, ?_⟩, rfl⟩
    · ext w k
      change B x (A w) k = w k
      rw [hB_apply, hA_apply, hA_apply w i0, hA_apply w i1]
      simp only [ite_true, hi01.symm, ite_false, add_zero]
      split_ifs
      · field_simp [hden]; ring
      · ring
    · ext w k
      change A (B x w) k = w k
      rw [hA_apply, hB_apply, hB_apply x w i0, hB_apply x w i1]
      simp only [ite_true, hi01.symm, ite_false, add_zero]
      split_ifs
      · field_simp [hden]; ring
      · ring
  have hB_fderiv : ∀ x u : Vec d, fderiv ℝ B x u = C u := by
    intro x u
    have hd : HasFDerivAt B C x := by
      simpa [B] using (hasFDerivAt_const (1 : EndVec d) x).fun_add C.hasFDerivAt
    rw [hd.fderiv]
  have hC_self : ∀ w : Vec d, C w w = 0 := by
    intro w; ext k
    simp only [C, sub_apply, ContinuousLinearMap.smulRight_apply, coordCLM_apply, smul_apply,
      Pi.sub_apply, Pi.smul_apply, elemEnd_apply, smul_eq_mul, Pi.zero_apply]
    split_ifs <;> ring
  have hchrist_self : ∀ x w : Vec d, christoffel B x w w = 0 := by
    intro x w; simp [christoffel, hB_fderiv, hC_self]
  let F : FlatConnectionExp d := {
    U := Metric.ball 0 (2 : ℝ)⁻¹
    hU_open := Metric.isOpen_ball
    p := 0
    hp := Metric.mem_ball_self (by norm_num)
    r := (2 : ℝ)⁻¹
    hr := by norm_num
    B := B
    hB_smooth := hB_smooth
    hB_unit := hB_unit
    expMap := id
    invMap := id
    hexp_smooth := contDiffOn_id
    hinv_smooth := contDiffOn_id
    hexp_maps := Set.mapsTo_id _
    hinv_maps := Set.mapsTo_id _
    hinv_exp := fun _ _ => rfl
    hexp_inv := fun _ _ => rfl
    hexp_zero := rfl
    hexp_fderiv_zero := fderiv_id
    hradial_geodesic := fun v t _ => by
      have hd1 : deriv (fun s : ℝ => s • v) = fun _ => v := by
        funext s; simpa using ((hasDerivAt_id s).smul_const v).deriv
      simp [covAccel, hd1, hchrist_self]
  }
  refine ⟨F, ?_, Pi.single i0 1, Pi.single i1 1, ?_⟩
  · intro v w t _
    refine ⟨0, ?_⟩
    have hd1 : deriv (fun s : ℝ => v + s • w) = fun _ => w := by
      funext s; simpa using ((hasDerivAt_const s v).fun_add ((hasDerivAt_id s).smul_const w)).deriv
    simp [F, covAccel, hd1, hchrist_self]
  · intro h0
    have hB0 : B 0 = 1 := by simp [B]
    have hinv0 : Ring.inverse (B 0) = 1 := by rw [hB0, Ring.inverse_one]
    have hval : torsion B 0 (Pi.single i0 1) (Pi.single i1 1) i0 = 2 := by
      simp only [torsion, christoffel, hinv0, hB_fderiv, one_apply_eq_self,
        Pi.sub_apply, C, sub_apply, ContinuousLinearMap.smulRight_apply,
        coordCLM_apply, smul_apply, Pi.smul_apply, elemEnd_apply, ite_true, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hi01, Pi.single_eq_of_ne hi01.symm]
      norm_num
    have h0i : torsion B 0 (Pi.single i0 1) (Pi.single i1 1) i0 = 0 := by
      simpa [F] using congrFun h0 i0
    linarith

private lemma main_equivalences {d : ℕ} (F : FlatConnectionExp d) :
    (MapsStraightLinesToPregeodesics F ↔ TorsionCondition F) ∧
    (MapsStraightLinesToPregeodesics F ↔ MapsStraightLinesToAffineGeodesics F) ∧
    (TorsionCondition F ↔ SymCurvatureZero F) := by
  -- Pullback equivalences with tildeB on ball 0 F.r!
  have hpre_iff : MapsStraightLinesToPregeodesics F ↔
      ∀ x ∈ Metric.ball 0 F.r, ∀ w : Vec d, ∃ c : ℝ, christoffel (tildeB F) x w w = c • w := by
    constructor
    · intro h x hx w
      obtain ⟨c, hc⟩ := h x w 0 (by simpa using hx)
      have hst := straight_line_deriv_and_covAccel F x w (t := 0) (by simpa using hx)
      simp only [zero_smul, add_zero] at hst
      rw [hst.1, hst.2] at hc
      have huL : IsUnit (fderiv ℝ F.expMap x) := fderiv_expMap_isUnit F hx
      have hm := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap x) z) hc
      refine ⟨c, ?_⟩
      simpa only [map_smul, endVec_cancel_left huL] using hm
    · intro h v w t ht
      obtain ⟨c, hc⟩ := h (v + t • w) ht w
      have hst := straight_line_deriv_and_covAccel F v w ht
      refine ⟨c, ?_⟩
      rw [hst.1, hst.2, hc, map_smul]
  have haff_iff : MapsStraightLinesToAffineGeodesics F ↔
      ∀ x ∈ Metric.ball 0 F.r, ∀ w : Vec d, christoffel (tildeB F) x w w = 0 := by
    constructor
    · intro h x hx w
      have h1 := h x w 0 (by simpa using hx)
      have hst := (straight_line_deriv_and_covAccel F x w (t := 0) (by simpa using hx)).2
      simp only [zero_smul, add_zero] at hst
      rw [hst] at h1
      have huL : IsUnit (fderiv ℝ F.expMap x) := fderiv_expMap_isUnit F hx
      have hm := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap x) z) h1
      simpa only [map_zero, endVec_cancel_left huL] using hm
    · intro h v w t ht
      have hst := (straight_line_deriv_and_covAccel F v w ht).2
      rw [hst, h (v + t • w) ht w, map_zero]
  have htor_iff : TorsionCondition F ↔
      ∀ x ∈ Metric.ball 0 F.r, ∀ u v w : Vec d,
        covDerivTorsion (tildeB F) x u v w +
          (2 : ℝ)⁻¹ • torsion (tildeB F) x (torsion (tildeB F) x u v) w +
          (2 : ℝ)⁻¹ • torsion (tildeB F) x v (torsion (tildeB F) x u w) = 0 := by
    constructor
    · intro h x hx u v w
      have huL := fderiv_expMap_isUnit F hx
      have h1 := h (F.expMap x) (F.hexp_maps hx)
        (fderiv ℝ F.expMap x u) (fderiv ℝ F.expMap x v) (fderiv ℝ F.expMap x w)
      have h2 : fderiv ℝ F.expMap x (covDerivTorsion (tildeB F) x u v w +
          (2 : ℝ)⁻¹ • torsion (tildeB F) x (torsion (tildeB F) x u v) w +
          (2 : ℝ)⁻¹ • torsion (tildeB F) x v (torsion (tildeB F) x u w)) = 0 := by
        simp only [map_add, map_smul, pullback_covDerivTorsion F hx, pullback_torsion F hx]
        exact h1
      have hm := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap x) z) h2
      simpa only [map_zero, endVec_cancel_left huL] using hm
    · intro h y hy u v w
      set x := F.invMap y
      have hx : x ∈ Metric.ball 0 F.r := F.hinv_maps hy
      have hxy : F.expMap x = y := F.hexp_inv y hy
      have huL := fderiv_expMap_isUnit F hx
      set u' := Ring.inverse (fderiv ℝ F.expMap x) u
      set v' := Ring.inverse (fderiv ℝ F.expMap x) v
      set w' := Ring.inverse (fderiv ℝ F.expMap x) w
      have hu' : fderiv ℝ F.expMap x u' = u := endVec_cancel_right huL u
      have hv' : fderiv ℝ F.expMap x v' = v := endVec_cancel_right huL v
      have hw' : fderiv ℝ F.expMap x w' = w := endVec_cancel_right huL w
      have h1 := congrArg (fun z => fderiv ℝ F.expMap x z) (h x hx u' v' w')
      simp only [map_add, map_smul, map_zero, pullback_covDerivTorsion F hx, pullback_torsion F hx,
        hxy, hu', hv', hw'] at h1
      exact h1
  have hcurv_iff : SymCurvatureZero F ↔
      ∀ x ∈ Metric.ball 0 F.r, ∀ u v w : Vec d, symCurvature (tildeB F) x u v w = 0 := by
    constructor
    · intro h x hx u v w
      have huL := fderiv_expMap_isUnit F hx
      have h1 := h (F.expMap x) (F.hexp_maps hx)
        (fderiv ℝ F.expMap x u) (fderiv ℝ F.expMap x v) (fderiv ℝ F.expMap x w)
      rw [symCurvature_eq_torsion_formula F.hU_open F.hB_smooth F.hB_unit (F.hexp_maps hx)] at h1
      rw [symCurvature_eq_torsion_formula Metric.isOpen_ball (contDiffOn_tildeB F)
        (fun z hz => tildeB_isUnit F hz) hx]
      have h2 : fderiv ℝ F.expMap x (-(2 : ℝ)⁻¹ • covDerivTorsion (tildeB F) x u v w +
          (2 : ℝ)⁻¹ • covDerivTorsion (tildeB F) x v u w +
          (4 : ℝ)⁻¹ • torsion (tildeB F) x u (torsion (tildeB F) x v w) -
          (4 : ℝ)⁻¹ • torsion (tildeB F) x v (torsion (tildeB F) x u w) -
          (2 : ℝ)⁻¹ • torsion (tildeB F) x (torsion (tildeB F) x u v) w) = 0 := by
        simp only [map_add, map_sub, map_smul, pullback_covDerivTorsion F hx,
          pullback_torsion F hx]
        exact h1
      have hm := congrArg (fun z => Ring.inverse (fderiv ℝ F.expMap x) z) h2
      simpa only [map_zero, endVec_cancel_left huL] using hm
    · intro h y hy u v w
      set x := F.invMap y
      have hx : x ∈ Metric.ball 0 F.r := F.hinv_maps hy
      have hxy : F.expMap x = y := F.hexp_inv y hy
      have huL := fderiv_expMap_isUnit F hx
      set u' := Ring.inverse (fderiv ℝ F.expMap x) u
      set v' := Ring.inverse (fderiv ℝ F.expMap x) v
      set w' := Ring.inverse (fderiv ℝ F.expMap x) w
      have hu' : fderiv ℝ F.expMap x u' = u := endVec_cancel_right huL u
      have hv' : fderiv ℝ F.expMap x v' = v := endVec_cancel_right huL v
      have hw' : fderiv ℝ F.expMap x w' = w := endVec_cancel_right huL w
      have h1 := h x hx u' v' w'
      rw [symCurvature_eq_torsion_formula Metric.isOpen_ball (contDiffOn_tildeB F)
        (fun z hz => tildeB_isUnit F hz) hx] at h1
      rw [symCurvature_eq_torsion_formula F.hU_open F.hB_smooth F.hB_unit hy]
      have h2 := congrArg (fun z => fderiv ℝ F.expMap x z) h1
      simp only [map_add, map_sub, map_smul, map_zero,
        pullback_covDerivTorsion F hx, pullback_torsion F hx, hxy, hu', hv', hw'] at h2
      exact h2
  -- Now close the 4-way cycle:
  -- Cycle: Pregeodesics -> S = 0 -> TorsionCondition -> SymCurvatureZero -> S = 0 -> Affine
  have h_pre_to_S : MapsStraightLinesToPregeodesics F →
      ∀ x ∈ Metric.ball 0 F.r, ∀ u v : Vec d, symChristoffel (tildeB F) x u v = 0 := fun h =>
    projective_rigidity_general F.hr (contDiffOn_tildeB F) (fun z hz => tildeB_isUnit F hz)
      (tildeB_zero F) (fun z hz => tildeB_mulVec_self F hz) (hpre_iff.mp h)
  have h_S_to_tor :
      (∀ x ∈ Metric.ball 0 F.r, ∀ u v : Vec d, symChristoffel (tildeB F) x u v = 0) →
      TorsionCondition F := fun hS =>
    htor_iff.mpr (affine_B_implies_torsionCondition (contDiffOn_tildeB F)
      (fun z hz => tildeB_isUnit F hz) hS)
  have h_curv_to_S : SymCurvatureZero F →
      ∀ x ∈ Metric.ball 0 F.r, ∀ u v : Vec d, symChristoffel (tildeB F) x u v = 0 := fun hC =>
    symCurvatureZero_implies_symChristoffel_zero (contDiffOn_tildeB F)
      (fun z hz => tildeB_isUnit F hz) (fun z hz => tildeB_radial_christoffel F hz)
      (hcurv_iff.mp hC)
  have h_S_to_aff :
      (∀ x ∈ Metric.ball 0 F.r, ∀ u v : Vec d, symChristoffel (tildeB F) x u v = 0) →
      MapsStraightLinesToAffineGeodesics F := fun hS =>
    haff_iff.mpr fun x hx w => by
      have h1 := hS x hx w w
      simp only [symChristoffel, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
      have h2 : (2 : ℝ) • christoffel (tildeB F) x w w = 0 := by
        rw [two_smul]; exact h1
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h_aff_to_pre : MapsStraightLinesToAffineGeodesics F → MapsStraightLinesToPregeodesics F :=
    fun h v w t ht => ⟨0, by rw [h v w t ht, zero_smul]⟩
  have h_tor_to_curv := torsionCondition_implies_symCurvatureZero F
  exact ⟨
    ⟨fun h => h_S_to_tor (h_pre_to_S h),
     fun h => h_aff_to_pre (h_S_to_aff (h_curv_to_S (h_tor_to_curv h)))⟩,
    ⟨fun h => h_S_to_aff (h_pre_to_S h), h_aff_to_pre⟩,
    ⟨h_tor_to_curv, fun h => h_S_to_tor (h_curv_to_S h)⟩
  ⟩

theorem main_proof :
    (∀ (d : ℕ) (F : FlatConnectionExp d),
      (MapsStraightLinesToPregeodesics F ↔ TorsionCondition F) ∧
      (MapsStraightLinesToPregeodesics F ↔ MapsStraightLinesToAffineGeodesics F) ∧
      (TorsionCondition F ↔ SymCurvatureZero F)) ∧
    (∀ (F : FlatConnectionExp 2),
      MapsStraightLinesToPregeodesics F ↔ TorsionConditionDim2 F) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∃ F : FlatConnectionExp d,
        MapsStraightLinesToPregeodesics F ∧
        ∃ u v : Vec d, torsion F.B F.p u v ≠ 0) :=
  ⟨fun _ F => main_equivalences F,
   fun F => (main_equivalences F).1.trans (torsionCondition_iff_dim2 F),
   exists_nonsymmetric_flat_connection⟩

end ProofWork

theorem OMA.solution : type_of% @OMA.S_mo_250354.main := ProofWork.main_proof
