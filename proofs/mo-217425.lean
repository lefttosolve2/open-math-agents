import OMAStatements.S_mo_217425

namespace OMA.S_mo_217425

open scoped BigOperators
open Set

noncomputable section

def axis : Space →L[ℝ] ℝ := EuclideanSpace.proj 0

def warp (x : Space) : ℝ := 2 + Real.sin ((axis x)^2)

def weight (x : Space) : ℝ := (warp x)^2

def slope (x : Space) : ℝ := 4 * warp x * axis x * Real.cos ((axis x)^2)

def diagonalEntries (x : Space) (i : Fin 3) : ℝ :=
  if i = 0 then 1 else weight x

def warpedMatrix (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (diagonalEntries x)

theorem weight_bounds (x : Space) : 1 ≤ weight x ∧ weight x ≤ 9 := by
  have h₀ := Real.neg_one_le_sin ((axis x)^2)
  have h₁ := Real.sin_le_one ((axis x)^2)
  have hw₀ : 1 ≤ warp x := by unfold warp; linarith
  have hw₁ : warp x ≤ 3 := by unfold warp; linarith
  constructor
  · simpa [weight] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hw₀ 2
  · norm_num [weight] at ⊢
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ warp x) hw₁ 2
    norm_num at h
    exact h

theorem paired_diagonal (d : Fin 3 → ℝ) (u v : Space) :
    pairing (Matrix.diagonal d) u v = ∑ i : Fin 3, u i * (d i * v i) := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · simp

theorem warped_norm_bounds (x v : Space) :
    ‖v‖^2 ≤ pairing (warpedMatrix x) v v ∧
      pairing (warpedMatrix x) v v ≤ 9 * ‖v‖^2 := by
  rw [warpedMatrix, paired_diagonal, EuclideanSpace.real_norm_sq_eq]
  have hd (i : Fin 3) : 1 ≤ diagonalEntries x i ∧ diagonalEntries x i ≤ 9 := by
    by_cases h : i = 0
    · simp [diagonalEntries, h]
    · simpa [diagonalEntries, h] using weight_bounds x
  constructor
  · apply Finset.sum_le_sum
    intro i _
    calc
      _ = 1 * (v i)^2 := by ring
      _ ≤ diagonalEntries x i * (v i)^2 :=
        mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg _)
      _ = _ := by ring
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = diagonalEntries x i * (v i)^2 := by ring
      _ ≤ 9 * (v i)^2 := mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)

def modelMetric : SmoothMetric where
  matrix := warpedMatrix
  smooth := by
    intro i j
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0
      · simpa [warpedMatrix, diagonalEntries, hi] using (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Space => (1:ℝ)))
      · simpa [warpedMatrix, diagonalEntries, hi, weight, warp] using
          ((contDiff_const.add (Real.contDiff_sin.comp (axis.contDiff.pow 2))).pow 2 :
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space => (2 + Real.sin ((axis x)^2))^2))
    · simpa [warpedMatrix, h] using (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Space => (0:ℝ)))
  symmetric := by
    intro x i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [warpedMatrix, h, Ne.symm h]
  positive := by
    intro x v hv
    exact (sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le (warped_norm_bounds x v).1

theorem model_morrey : MorreyRegular modelMetric := by
  refine ⟨1,9,by norm_num,by norm_num,?_⟩
  intro p
  let e : Space ≃ₜ Space := Homeomorph.addRight p
  let ψ := e.toOpenPartialHomeomorphOfImageEq (Metric.ball (0:Space) 1) Metric.isOpen_ball
    (e '' Metric.ball 0 1) rfl
  have hφ : (ψ : Space → Space) = fun y => y+p := rfl
  have hφ' : (ψ.symm : Space → Space) = fun y => y-p := rfl
  refine ⟨ψ,rfl,?_,?_,?_,?_⟩
  · change p ∈ e '' Metric.ball (0:Space) 1
    exact ⟨0, Metric.mem_ball_self (by norm_num), by change 0+p=p; simp⟩
  · rw [hφ]
    exact (contDiff_id.add contDiff_const).contDiffOn
  · rw [hφ']
    exact (contDiff_id.sub contDiff_const).contDiffOn
  · intro x _ v
    dsimp only
    have hd : fderiv ℝ (fun y : Space => y+p) x = ContinuousLinearMap.id ℝ Space :=
      ((hasFDerivAt_id x).add_const p).fderiv
    rw [hφ, hd, ContinuousLinearMap.id_apply, one_mul]
    exact warped_norm_bounds (x+p) v

theorem partial_weight (i : Fin 3) (x : Space) :
    coordinateDerivative i weight x = if i = 0 then slope x else 0 := by
  have h := (Real.hasDerivAt_sin ((axis x)^2)).comp_hasFDerivAt x
    (axis.hasFDerivAt.pow 2)
  have h' := (h.const_add 2).pow 2
  change fderiv ℝ (fun y : Space => (2 + Real.sin ((axis y)^2))^2) x
    (basisVector i) = _
  change HasFDerivAt (fun y : Space => (2 + Real.sin ((axis y)^2))^2) _ x at h'
  rw [h'.fderiv]
  simp [basisVector, axis, PiLp.single_apply, slope, warp, eq_comm]
  split_ifs <;> ring

theorem partial_model (i j k : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => modelMetric.matrix y j k) x =
      if i = 0 ∧ j = k ∧ j ≠ 0 then slope x else 0 := by
  by_cases hj : j = k
  · subst k
    by_cases h₀ : j = 0
    · subst j
      simp [coordinateDerivative, modelMetric, warpedMatrix, diagonalEntries]
    · simpa [modelMetric, warpedMatrix, diagonalEntries, h₀] using partial_weight i x
  · simp [modelMetric, warpedMatrix, hj, coordinateDerivative]

theorem model_inv (x : Space) :
    (modelMetric.matrix x)⁻¹ =
      Matrix.diagonal (fun i => (diagonalEntries x i)⁻¹) := by
  have h (i : Fin 3) : IsUnit (diagonalEntries x i) :=
    isUnit_iff_ne_zero.mpr (by
      by_cases hi : i = 0
      · simp [diagonalEntries, hi]
      · unfold diagonalEntries
        rw [if_neg hi]
        linarith [(weight_bounds x).1])
  change (Matrix.diagonal (diagonalEntries x))⁻¹ = _
  rw [Matrix.inv_diagonal]
  congr 1
  have hunit : IsUnit (diagonalEntries x) := Pi.isUnit_iff.mpr h
  have he : Ring.inverse (diagonalEntries x) = ↑(hunit.unit⁻¹) := by
    calc
      Ring.inverse (diagonalEntries x) = Ring.inverse (↑hunit.unit) := congrArg _ hunit.unit_spec.symm
      _ = _ := Ring.inverse_unit _
  rw [he]
  funext i
  have hd : (diagonalEntries x i) * ((↑(hunit.unit⁻¹) : Fin 3 → ℝ) i) = 1 := by
    have he' := congrFun hunit.unit.mul_inv i
    simpa [hunit.unit_spec] using he'
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hd)

theorem gamma_formula (x : Space) (i j k : Fin 3) :
    christoffel modelMetric x i j k =
      (1/2) * (diagonalEntries x k)⁻¹ *
        (coordinateDerivative i (fun y => modelMetric.matrix y j k) x +
         coordinateDerivative j (fun y => modelMetric.matrix y i k) x -
         coordinateDerivative k (fun y => modelMetric.matrix y i j) x) := by
  unfold christoffel
  rw [model_inv]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem gamma_mixed (x : Space) (k : Fin 3) :
    christoffel modelMetric x 1 2 k = 0 := by
  have h₁ : (1:Fin 3) ≠ 0 := by decide
  have h₂ : (2:Fin 3) ≠ 0 := by decide
  have h₁₂ : (1:Fin 3) ≠ 2 := by decide
  simp [gamma_formula, partial_model, h₁, h₂, h₁₂]

theorem gamma_22 (x : Space) (k : Fin 3) :
    christoffel modelMetric x 2 2 k = if k = 0 then -slope x/2 else 0 := by
  have h₂ : (2:Fin 3) ≠ 0 := by decide
  rw [gamma_formula]
  by_cases h : k = 0
  · simp [partial_model, h, h₂, diagonalEntries]
    ring
  · simp [partial_model, h, h₂]

theorem gamma_10 (x : Space) :
    christoffel modelMetric x 1 0 1 = slope x/(2*weight x) := by
  have h₁ : (1:Fin 3) ≠ 0 := by decide
  simp [gamma_formula, partial_model, h₁, diagonalEntries]
  ring

theorem model_curvature (x : Space) :
    curvature modelMetric x 1 2 2 1 = -slope x^2/(4*weight x) := by
  have he : (fun y => christoffel modelMetric y 2 2 1) = fun _ => 0 := by
    funext y
    simp [gamma_22]
  unfold curvature
  rw [he]
  simp [coordinateDerivative, gamma_mixed, gamma_22, gamma_10]
  ring

theorem model_sectional (x : Space) :
    sectionalCurvature modelMetric x (basisVector 1) (basisVector 2) =
      -((slope x)^2)/(4*(weight x)^2) := by
  have hw : weight x ≠ 0 := by linarith [(weight_bounds x).1]
  unfold sectionalCurvature gramDet
  simp [show modelMetric.matrix x = warpedMatrix x from rfl, warpedMatrix, paired_diagonal,
    diagonalEntries, basisVector, PiLp.single_apply, model_curvature]
  field_simp

theorem model_gram (x : Space) :
    0 < gramDet modelMetric x (basisVector 1) (basisVector 2) := by
  have hw : 0 < weight x := by linarith [(weight_bounds x).1]
  simpa [gramDet, modelMetric, warpedMatrix, paired_diagonal, diagonalEntries,
    Fin.sum_univ_three, basisVector, PiLp.single_apply] using mul_pos hw hw

theorem unbounded_model_curvature : ¬ UniformlyBoundedSectionalCurvature modelMetric := by
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(2*Real.pi))
  let a := Real.sqrt (2*Real.pi*n)
  let x : Space := EuclideanSpace.single 0 a
  have hx : axis x = a := by simp [axis, x]
  have ha : a^2 = 2*Real.pi*n := Real.sq_sqrt (by positivity)
  have harg : 2*Real.pi*(n:ℝ) = (n:ℝ)*(2*Real.pi) := by ring
  have hs : Real.sin (a^2) = 0 := by
    rw [ha, show 2*Real.pi*(n:ℝ) = ((2*n:ℕ):ℝ)*Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hc : Real.cos (a^2) = 1 := by rw [ha, harg, Real.cos_nat_mul_two_pi]
  have hval : sectionalCurvature modelMetric x (basisVector 1) (basisVector 2) = -a^2 := by
    rw [model_sectional, slope, weight, warp, hx, hs, hc]
    ring
  have hb := hC x (basisVector 1) (basisVector 2) (model_gram x)
  rw [hval, abs_neg, abs_of_nonneg (sq_nonneg a), ha] at hb
  exact (not_lt_of_ge hb) (by
    have := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
    linarith)


open scoped Manifold

def modelInner (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight
    ((EuclideanSpace.proj i).smulRight (diagonalEntries x i))

theorem modelInner_eq (x u v : Space) :
    modelInner x u v = pairing (modelMetric.matrix x) u v := by
  simp only [modelInner, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  rw [show modelMetric.matrix x = warpedMatrix x from rfl, warpedMatrix, paired_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.coe_proj]
  ring

theorem diagonal_smooth (i : Fin 3) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => diagonalEntries x i) := by
  simpa [modelMetric, warpedMatrix] using modelMetric.smooth i i

theorem modelInner_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) modelInner := by
  have h (i : Fin 3) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space =>
      (EuclideanSpace.proj i : StrongDual ℝ Space).smulRight
        ((EuclideanSpace.proj i : StrongDual ℝ Space).smulRight (diagonalEntries x i))) := by
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : Space => (EuclideanSpace.proj i : StrongDual ℝ Space)) := contDiff_const
    exact hc.smulRight (hc.smulRight (diagonal_smooth i))
  unfold modelInner
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

theorem modelInner_self_bound (x u : Space) : ‖u‖^2 ≤ modelInner x u u := by
  rw [modelInner_eq]
  exact (warped_norm_bounds x u).1

theorem modelInner_symm (x u v : Space) : modelInner x u v = modelInner x v u := by
  simp only [modelInner_eq, show modelMetric.matrix x = warpedMatrix x from rfl,
    warpedMatrix, paired_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem modelInner_pos (x v : Space) (hv : v ≠ 0) : 0 < modelInner x v v := by
  rw [modelInner_eq]
  exact modelMetric.positive x v hv

theorem modelInner_vonNBounded (x : Space) :
    Bornology.IsVonNBounded ℝ {v : Space | modelInner x v v < 1} := by
  have hunit : Bornology.IsVonNBounded ℝ (Metric.ball (0:Space) 1) :=
    NormedSpace.isVonNBounded_ball ℝ Space 1
  refine hunit.subset ?_
  intro v hv
  change modelInner x v v < 1 at hv
  rw [Metric.mem_ball, dist_zero_right]
  have h₁ := (modelInner_self_bound x v).trans_lt hv
  nlinarith [norm_nonneg v]

/-- The smooth Riemannian metric in the canonical trivialization of the
    tangent bundle of the Euclidean model space. -/
def modelRiemannianMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space) ((⊤ : ℕ∞) : WithTop ℕ∞) (B := Space) Space
      (TangentSpace 𝓘(ℝ, Space)) where
  inner := modelInner
  symm := modelInner_symm
  pos := modelInner_pos
  isVonNBounded := modelInner_vonNBounded
  contMDiff := by
    intro x
    rw [contMDiffAt_hom_bundle]
    constructor
    · exact contMDiffAt_id
    · apply (modelInner_smooth.contMDiff.contMDiffAt (x := x)).congr_of_eventuallyEq
      filter_upwards [] with y
      ext u v
      have hy : y ∈ (chartAt Space x).source := by
        change y ∈ (Set.univ : Set Space)
        exact Set.mem_univ _
      simp [ContinuousLinearMap.inCoordinates, Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.linearMapAt_apply, hom_trivializationAt_apply, hy,
        ContinuousLinearMap.comp_apply]
      rfl

theorem modelRiemannianMetric_matrix (x u v : Space) :
    modelRiemannianMetric.inner x u v = pairing (modelMetric.matrix x) u v :=
  modelInner_eq x u v

theorem standard_chart_derivative (ψ : OpenPartialHomeomorph Space Space) (x : Space) :
    mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) ψ x = fderiv ℝ ψ x :=
  mfderiv_eq_fderiv

def lowerSymbol (g : SmoothMetric) (x : Space) (i j k : Fin 3) : ℝ :=
  ∑ l : Fin 3, christoffel g x i j l * g.matrix x l k

theorem diagonal_pos (x : Space) (i : Fin 3) : 0 < diagonalEntries x i := by
  by_cases h : i = 0
  · simp [diagonalEntries, h]
  · simpa [diagonalEntries, h] using (show 0 < weight x by linarith [(weight_bounds x).1])

theorem model_lower_symbol (x : Space) (i j k : Fin 3) :
    lowerSymbol modelMetric x i j k = (1/2) *
      (coordinateDerivative i (fun y => modelMetric.matrix y j k) x +
       coordinateDerivative j (fun y => modelMetric.matrix y i k) x -
       coordinateDerivative k (fun y => modelMetric.matrix y i j) x) := by
  unfold lowerSymbol
  rw [Finset.sum_eq_single k]
  · rw [gamma_formula]
    have hne := (diagonal_pos x k).ne'
    change _ * (warpedMatrix x k k) = _
    rw [warpedMatrix, Matrix.diagonal_apply_eq]
    field_simp
  · intro l _ hl
    change christoffel modelMetric x i j l * warpedMatrix x l k = 0
    simp [warpedMatrix, hl]
  · simp

theorem model_frame_torsion_free (x : Space) (i j k : Fin 3) :
    christoffel modelMetric x i j k = christoffel modelMetric x j i k := by
  rw [gamma_formula, gamma_formula,
    show (fun y => modelMetric.matrix y i j) = fun y => modelMetric.matrix y j i from
      funext (fun y => modelMetric.symmetric y i j)]
  ring

theorem model_frame_metric_compatible (x : Space) (i j k : Fin 3) :
    coordinateDerivative i (fun y => modelMetric.matrix y j k) x =
      lowerSymbol modelMetric x i j k + lowerSymbol modelMetric x i k j := by
  rw [model_lower_symbol, model_lower_symbol,
    show (fun y => modelMetric.matrix y k j) = fun y => modelMetric.matrix y j k from
      funext (fun y => modelMetric.symmetric y k j)]
  ring

/-- Torsion-freeness and metric compatibility characterize the displayed
    symbols on the coordinate frame. The coefficients are not extra data
    in the counterexample. -/
theorem model_frame_levi_civita_unique (x : Space) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (torsion : ∀ i j k, Γ i j k = Γ j i k)
    (metric : ∀ i j k, coordinateDerivative i (fun y => modelMetric.matrix y j k) x =
      (∑ l : Fin 3, Γ i j l * modelMetric.matrix x l k) +
      (∑ l : Fin 3, Γ i k l * modelMetric.matrix x j l)) :
    ∀ i j k, Γ i j k = christoffel modelMetric x i j k := by
  have hsum (i j k : Fin 3) :
      (∑ l : Fin 3, Γ i j l * modelMetric.matrix x l k) = Γ i j k * diagonalEntries x k := by
    rw [Finset.sum_eq_single k]
    · change _ * warpedMatrix x k k = _
      simp [warpedMatrix]
    · intro l _ hl
      change _ * warpedMatrix x l k = 0
      simp [warpedMatrix, hl]
    · simp
  have hmetric (i j k : Fin 3) :
      coordinateDerivative i (fun y => modelMetric.matrix y j k) x =
        Γ i j k * diagonalEntries x k + Γ i k j * diagonalEntries x j := by
    have hsecond : (∑ l : Fin 3, Γ i k l * modelMetric.matrix x j l) =
        (∑ l : Fin 3, Γ i k l * modelMetric.matrix x l j) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [modelMetric.symmetric x j l]
    rw [metric, hsum, hsecond, hsum]
  intro i j k
  have h₁ := hmetric i j k
  have h₂ := hmetric j i k
  have h₃ := hmetric k i j
  rw [torsion j i k] at h₂
  rw [torsion k i j, torsion k j i] at h₃
  have hk := (diagonal_pos x k).ne'
  rw [gamma_formula]
  field_simp
  linarith



def coordinateField (i : Fin 3) : Space → Space := fun _ => basisVector i

/-- The connection in the global Cartesian trivialization. Its Christoffel
    term is the one characterized by torsion-freeness and metric compatibility
    above. -/
def modelConnection (U V : Space → Space) (x : Space) : Space :=
  fderiv ℝ V x (U x) + WithLp.toLp 2 (fun k =>
    ∑ i : Fin 3, ∑ j : Fin 3, U x i * V x j * christoffel modelMetric x i j k)

theorem connection_coordinate_left (i k : Fin 3) (V : Space → Space) (x : Space) :
    modelConnection (coordinateField i) V x k =
      (fderiv ℝ V x (basisVector i)) k +
        ∑ j : Fin 3, V x j * christoffel modelMetric x i j k := by
  change _ + (∑ a : Fin 3, ∑ j : Fin 3,
    basisVector i a * V x j * christoffel modelMetric x a j k) = _
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [basisVector]
  · intro a _ hai
    simp [basisVector, Ne.symm hai]
  · simp

theorem connection_coordinate_pair (i j k : Fin 3) (x : Space) :
    modelConnection (coordinateField i) (coordinateField j) x k =
      christoffel modelMetric x i j k := by
  rw [connection_coordinate_left]
  have h : fderiv ℝ (coordinateField j) x = 0 := (hasFDerivAt_const (basisVector j) x).fderiv
  simp only [h, zero_apply, PiLp.zero_apply, zero_add, coordinateField]
  rw [Finset.sum_eq_single j]
  · simp [basisVector]
  · intro b _ hbj
    simp [basisVector, Ne.symm hbj]
  · simp

theorem gamma_differentiable (i j k : Fin 3) :
    Differentiable ℝ (fun x => christoffel modelMetric x i j k) := by
  have hs : Differentiable ℝ slope := by
    have h₀ : Differentiable ℝ axis := axis.differentiable
    have h₁ : Differentiable ℝ (fun x => (axis x)^2) := h₀.pow 2
    have hw : Differentiable ℝ warp := (differentiable_const (2:ℝ)).add (Real.differentiable_sin.comp h₁)
    exact ((((differentiable_const (4:ℝ)).mul hw).mul h₀).mul (Real.differentiable_cos.comp h₁))
  have hp (a b c : Fin 3) :
      Differentiable ℝ (fun x => coordinateDerivative a (fun y => modelMetric.matrix y b c) x) := by
    simp_rw [partial_model]
    split_ifs
    · exact hs
    · exact differentiable_const 0
  simp_rw [gamma_formula]
  have hi := ((diagonal_smooth k).differentiable (by simp)).inv (fun x => (diagonal_pos x k).ne')
  exact ((differentiable_const (1/2:ℝ)).mul hi).mul (((hp i j k).add (hp j i k)).sub (hp k i j))

theorem connection_pair_differentiable (i j : Fin 3) :
    Differentiable ℝ (modelConnection (coordinateField i) (coordinateField j)) := by
  have hvector :
      modelConnection (coordinateField i) (coordinateField j) =
        fun x => WithLp.toLp 2 (fun k => christoffel modelMetric x i j k) := by
    funext x
    ext k
    exact connection_coordinate_pair i j k x
  rw [hvector]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp
    (differentiable_pi.mpr (gamma_differentiable i j))

theorem connection_coordinate_second (i j l k : Fin 3) (x : Space) :
    modelConnection (coordinateField i)
        (modelConnection (coordinateField j) (coordinateField l)) x k =
      coordinateDerivative i (fun y => christoffel modelMetric y j l k) x +
        ∑ a : Fin 3, christoffel modelMetric x j l a * christoffel modelMetric x i a k := by
  rw [connection_coordinate_left]
  simp_rw [connection_coordinate_pair]
  let V := modelConnection (coordinateField j) (coordinateField l)
  have hd := ((EuclideanSpace.proj k).hasFDerivAt.comp x
    ((connection_pair_differentiable j l x).hasFDerivAt)).fderiv
  have hp : (EuclideanSpace.proj k) ∘ V = fun y => christoffel modelMetric y j l k := by
    funext y
    exact connection_coordinate_pair j l k y
  change fderiv ℝ ((EuclideanSpace.proj k) ∘ V) x = _ at hd
  rw [hp] at hd
  change (fderiv ℝ V x (basisVector i)) k + _ = _
  rw [coordinateDerivative, hd]
  rfl

/-- In the commuting Cartesian frame there is no Lie bracket term; the
    concrete coordinate tensor is precisely the connection commutator. -/
theorem model_curvature_is_connection_curvature (i j l k : Fin 3) (x : Space) :
    curvature modelMetric x i j l k =
      (modelConnection (coordinateField i)
          (modelConnection (coordinateField j) (coordinateField l)) x -
       modelConnection (coordinateField j)
          (modelConnection (coordinateField i) (coordinateField l)) x) k := by
  change _ = modelConnection (coordinateField i)
          (modelConnection (coordinateField j) (coordinateField l)) x k -
       modelConnection (coordinateField j)
          (modelConnection (coordinateField i) (coordinateField l)) x k
  rw [connection_coordinate_second, connection_coordinate_second]
  unfold curvature
  rw [Finset.sum_sub_distrib]
  ring


theorem counterexample : ∃ g : SmoothMetric, MorreyRegular g ∧
    ¬ UniformlyBoundedSectionalCurvature g :=
  ⟨modelMetric, model_morrey, unbounded_model_curvature⟩

end

end OMA.S_mo_217425

theorem OMA.solution : type_of% @OMA.S_mo_217425.main :=
  OMA.S_mo_217425.counterexample
