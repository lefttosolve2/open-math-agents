import OMAStatements.S_mo_446373

noncomputable section

open OMA.S_mo_446373 Bundle Matrix Set MeasureTheory
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology Polynomial

namespace OMA.P_mo_446373

private theorem hasDerivAt_det_entries {n : ℕ} {Q : ℝ → MetricMatrix n}
    {W : MetricMatrix n} {t : ℝ} (hQ : ∀ i j, HasDerivAt (fun r => Q r i j) (W i j) t) :
    HasDerivAt (fun r => (Q r).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, Q t (σ j) j) * W (σ i) i) t := by
  classical
  simp only [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hQ (σ i) i)

private theorem det_affine_derivative {n : ℕ} (A : MetricMatrix n) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) (Matrix.trace A) 0 := by
  let P : ℝ[X] := Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)
  have hderivative : P.derivative.eval 0 = Matrix.trace A :=
    Matrix.derivative_det_one_add_X_smul A
  have heval (t : ℝ) : (1 + t • A).det = P.eval t := by
    change _ = (Polynomial.evalRingHom t) (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C))
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite]
    exact mul_comm _ _
  simpa only [heval, hderivative] using P.hasDerivAt 0

/-- A matrix polynomial with prescribed velocity at the identity. -/
private def B {n : ℕ} (A : MetricMatrix n) (t : ℝ) : MetricMatrix n :=
  1 + t • A + t ^ 2 • (A * A)

private theorem hasDerivAt_affine_entry {n : ℕ} (A : MetricMatrix n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (1 + t • A) i j) (A i j) 0 := by
  simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (A i j)).const_add
    ((1 : MetricMatrix n) i j)

private theorem hasDerivAt_B_entry {n : ℕ} (A : MetricMatrix n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => B A t i j) (A i j) 0 := by
  have hquad := (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((A * A) i j)
  convert (hasDerivAt_affine_entry A i j).add hquad using 1 <;> first | rfl | norm_num

private theorem det_B_derivative {n : ℕ} (A : MetricMatrix n) :
    HasDerivAt (fun t => (B A t).det) (Matrix.trace A) 0 := by
  have ha := hasDerivAt_det_entries (hasDerivAt_affine_entry A)
  have hb := hasDerivAt_det_entries (hasDerivAt_B_entry A)
  simp only [zero_smul, add_zero] at ha
  simp only [B, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero] at hb
  rw [ha.unique (det_affine_derivative A)] at hb
  exact hb

private theorem B_pos {n : ℕ} {G H : MetricMatrix n} (hG : G.PosDef) (hH : Hᵀ = H)
    (t : ℝ) : (G * B (G⁻¹ * H) t).PosDef := by
  let A := G⁻¹ * H
  let S : MetricMatrix n := (1 / 2 : ℝ) • 1 + t • A
  have hGt : Gᵀ = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hunit := (Matrix.isUnit_iff_isUnit_det (A := G)).mp hG.isUnit
  have hGA : G * A = H := Matrix.mul_nonsing_inv_cancel_left G H hunit
  have hAG : Aᵀ * G = H := by
    calc
      Aᵀ * G = Aᵀ * Gᵀ := congrArg (Aᵀ * ·) hGt.symm
      _ = (G * A)ᵀ := (Matrix.transpose_mul G A).symm
      _ = H := by rw [hGA, hH]
  have hS : Sᵀ * G = G * S := by
    simp [S, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      hAG, hGA]
  have hB : B A t = S * S + (3 / 4 : ℝ) • 1 := by
    simp only [B, S, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
    module
  change (G * B A t).PosDef
  rw [hB, Matrix.mul_add, ← Matrix.mul_assoc, ← hS, Matrix.mul_smul, mul_one]
  have hGram := hG.posSemidef.conjTranspose_mul_mul_same S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hGram
  exact Matrix.PosDef.posSemidef_add hGram (hG.smul (by norm_num : (0 : ℝ) < 3 / 4))

private theorem det_B_pos {n : ℕ} {G H : MetricMatrix n} (hG : G.PosDef) (hH : Hᵀ = H)
    (t : ℝ) : 0 < (B (G⁻¹ * H) t).det := by
  have hd := (B_pos hG hH t).det_pos
  rw [Matrix.det_mul] at hd
  exact (mul_pos_iff_of_pos_left hG.det_pos).mp hd

private theorem chart_end {n : ℕ} (G H P : MetricMatrix n) (hP : IsUnit P.det) :
    (Pᵀ * G * P)⁻¹ * (Pᵀ * H * P) = P⁻¹ * (G⁻¹ * H) * P := by
  have hPt : IsUnit Pᵀ.det := by simpa using hP
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Pᵀ (H * P) hPt]

private theorem B_change {n : ℕ} (A P : MetricMatrix n) (hP : IsUnit P.det) (t : ℝ) :
    B (P⁻¹ * A * P) t = P⁻¹ * B A t * P := by
  rw [B, B]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one]
  rw [Matrix.nonsing_inv_mul P hP]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left P (A * P) hP]

private def density {n : ℕ} (A : MetricMatrix n) (t : ℝ) : ℝ :=
  1 + t * Matrix.trace A / 2

private def factor {n : ℕ} (A : MetricMatrix n) (t : ℝ) : ℝ :=
  ((density A t) ^ 2 / (B A t).det) ^ ((n : ℝ)⁻¹)

private def metric {n : ℕ} (G H : MetricMatrix n) (t : ℝ) : MetricMatrix n :=
  factor (G⁻¹ * H) t • (G * B (G⁻¹ * H) t)

private theorem metric_pos {n : ℕ} {G H : MetricMatrix n} (hG : G.PosDef) (hH : Hᵀ = H)
    {t : ℝ} (hu : 0 < density (G⁻¹ * H) t) : (metric G H t).PosDef := by
  have hd := det_B_pos hG hH t
  exact (B_pos hG hH t).smul (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hu) hd) _)

private theorem density_exact {n : ℕ} [NeZero n] {G H : MetricMatrix n}
    (hG : G.PosDef) (hH : Hᵀ = H) {t : ℝ} (hu : 0 < density (G⁻¹ * H) t) :
    Real.sqrt ((metric G H t).det / G.det) = density (G⁻¹ * H) t := by
  let A := G⁻¹ * H
  have hd : 0 < (B A t).det := det_B_pos hG hH t
  have hg := hG.det_pos
  change Real.sqrt ((factor A t • (G * B A t)).det / G.det) = density A t
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, factor,
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)]
  have heq : (density A t ^ 2 / (B A t).det) * (G.det * (B A t).det) / G.det =
      density A t ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos hu]

private theorem factor_derivative {n : ℕ} (A : MetricMatrix n) :
    HasDerivAt (factor A) 0 0 := by
  have hden : HasDerivAt (density A) (Matrix.trace A / 2) 0 := by
    have hh := (((hasDerivAt_id' (x := (0 : ℝ))).mul_const (Matrix.trace A)).div_const 2).const_add 1
    convert hh using 1 <;> first | rfl | simp
  have hadd : HasDerivAt (fun t => density A t ^ 2 / (B A t).det) 0 0 := by
    have hh := (hden.pow 2).div (det_B_derivative A) (by simp [B])
    convert hh using 1 <;> first | rfl | (simp [density, B]; ring)
  have hn : density A 0 ^ 2 / (B A 0).det ≠ 0 := by simp [density, B]
  have hh := (Real.hasDerivAt_rpow_const (p := (n : ℝ)⁻¹) (Or.inl hn)).comp 0 hadd
  convert hh using 1 <;> first | rfl | simp

private theorem metric_unscaled {n : ℕ} (G H : MetricMatrix n) (hG : G.PosDef) (t : ℝ) :
    G * B (G⁻¹ * H) t = G + t • H + t ^ 2 • (H * (G⁻¹ * H)) := by
  let A := G⁻¹ * H
  have hGA : G * A = H :=
    Matrix.mul_nonsing_inv_cancel_left G H ((Matrix.isUnit_iff_isUnit_det (A := G)).mp hG.isUnit)
  change G * B A t = G + t • H + t ^ 2 • (H * A)
  simp only [B, Matrix.mul_add, Matrix.mul_smul, mul_one, ← Matrix.mul_assoc, hGA]

private theorem metric_initial_derivative {n : ℕ} (G H : MetricMatrix n) (hG : G.PosDef)
    (i j : Fin n) : HasDerivAt (fun t => metric G H t i j) (H i j) 0 := by
  have hlinear := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (H i j)).const_add (G i j)
  have hquad := (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((H * (G⁻¹ * H)) i j)
  have hQ : HasDerivAt (fun t => (G * B (G⁻¹ * H) t) i j) (H i j) 0 := by
    convert hlinear.add hquad using 1 <;>
      first | rfl | (funext t; simp [metric_unscaled G H hG, Pi.add_apply]) | norm_num
  have hh := (factor_derivative (G⁻¹ * H)).mul hQ
  convert hh using 1 <;> first | rfl | simp [factor, density, B]

private theorem evaluate_row {n : ℕ} (G : MetricMatrix n) (u v : ModelVector n) :
    evaluate G u v = ((fun i => u i) ᵥ* G) ⬝ᵥ (fun i => v i) :=
  Matrix.dotProduct_mulVec _ _ _

private theorem row_boundary {n : ℕ} [NeZero n] {G H : MetricMatrix n} {N : ModelVector n}
    (hN : OutwardUnitNormal G N) (hH : ∀ v : ModelVector n, v 0 = 0 → evaluate H N v = 0) :
    (fun i => N i) ᵥ* H = (evaluate H N N) • ((fun i => N i) ᵥ* G) := by
  have hEq (v : ModelVector n) : evaluate H N v = evaluate H N N * evaluate G N v := by
    let a := v 0 / N 0
    let w := v - a • N
    have hN0 := ne_of_lt hN.1
    have hw : w 0 = 0 := by
      simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a]
      field_simp
      ring
    have eval_sub (K : MetricMatrix n) : evaluate K N w = evaluate K N v - a * evaluate K N N := by
      simp only [evaluate_row]
      rw [show (fun i => w i) = (fun i => v i) - a • (fun i => N i) from rfl]
      rw [dotProduct_sub, dotProduct_smul]
      rfl
    have hg := hN.2.2 w hw
    have hh := hH w hw
    rw [eval_sub, hN.2.1, mul_one, sub_eq_zero] at hg
    rw [eval_sub, sub_eq_zero, ← hg, mul_comm] at hh
    exact hh
  funext j
  have hh := hEq (EuclideanSpace.single j 1)
  simp only [evaluate_row, PiLp.single_apply] at hh
  have hsingle : (fun i : Fin n => if i = j then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext i
    simp [Pi.single_apply]
  simpa only [hsingle, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul, evaluate_row] using hh

private theorem metric_mixed {n : ℕ} [NeZero n] {G H : MetricMatrix n} {N v : ModelVector n}
    (hG : G.PosDef) (hN : OutwardUnitNormal G N)
    (hH : ∀ w : ModelVector n, w 0 = 0 → evaluate H N w = 0) (hv : v 0 = 0) (t : ℝ) :
    evaluate (metric G H t) N v = 0 := by
  let A := G⁻¹ * H
  let u : Fin n → ℝ := fun i => N i
  let w : Fin n → ℝ := fun i => v i
  let κ := evaluate H N N
  have hGA : G * A = H :=
    Matrix.mul_nonsing_inv_cancel_left G H ((Matrix.isUnit_iff_isUnit_det (A := G)).mp hG.isUnit)
  have hrow : u ᵥ* H = κ • (u ᵥ* G) := row_boundary hN hH
  have hrowA : (u ᵥ* H) ᵥ* A = κ • (u ᵥ* H) := by
    calc
      (u ᵥ* H) ᵥ* A = (κ • (u ᵥ* G)) ᵥ* A := congrArg (· ᵥ* A) hrow
      _ = κ • (u ᵥ* H) := by rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, hGA]
  have hg : (u ᵥ* G) ⬝ᵥ w = 0 := (evaluate_row G N v).symm.trans (hN.2.2 v hv)
  have hh : (u ᵥ* H) ⬝ᵥ w = 0 := (evaluate_row H N v).symm.trans (hH v hv)
  rw [metric, metric_unscaled G H hG, evaluate_row]
  change (u ᵥ* (factor A t • (G + t • H + t ^ 2 • (H * A)))) ⬝ᵥ w = 0
  simp only [Matrix.vecMul_smul, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hrowA,
    add_dotProduct, smul_dotProduct, hg, hh, smul_zero, add_zero]

private theorem evaluate_derivative {n : ℕ} {K : ℝ → MetricMatrix n} {D : MetricMatrix n}
    {t : ℝ} (N v : ModelVector n)
    (hD : ∀ i j, HasDerivAt (fun r => K r i j) (D i j) t) :
    HasDerivAt (fun r => evaluate (K r) N v) (evaluate D N v) t := by
  simp only [evaluate, dotProduct, Matrix.mulVec]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact (hD i j).mul_const (v j)

private theorem trace_similarity {n : ℕ} (A P : MetricMatrix n) (hP : IsUnit P.det) :
    Matrix.trace (P⁻¹ * A * P) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm (P⁻¹ * A) P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, one_mul]

private theorem det_similarity {n : ℕ} (A P : MetricMatrix n) (hP : IsUnit P.det) :
    (P⁻¹ * A * P).det = A.det := by
  rw [Matrix.det_mul_comm (P⁻¹ * A) P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, one_mul]

private theorem metric_change {n : ℕ} (G H P : MetricMatrix n) (hP : IsUnit P.det) (t : ℝ) :
    metric (Pᵀ * G * P) (Pᵀ * H * P) t = Pᵀ * metric G H t * P := by
  let A := G⁻¹ * H
  rw [metric, chart_end G H P hP]
  change factor (P⁻¹ * A * P) t • ((Pᵀ * G * P) * B (P⁻¹ * A * P) t) = _
  have hscale : factor (P⁻¹ * A * P) t = factor A t := by
    rw [factor, density, trace_similarity A P hP, B_change A P hP, det_similarity _ P hP]
    rfl
  rw [hscale, B_change A P hP, metric]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left P (B A t * P) hP]

section SmoothEntries

variable {n : ℕ} {E X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace P] [ChartedSpace X P] {I : ModelWithCorners ℝ E X}
  {U : Set P} {A G H : P → MetricMatrix n} {s : P → ℝ}

private def SmoothEntries (I : ModelWithCorners ℝ E X) (U : Set P) (A : P → MetricMatrix n) : Prop :=
  ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) U

private theorem smoothEntries_mul (hG : SmoothEntries I U G) (hH : SmoothEntries I U H) :
    SmoothEntries I U (fun x => G x * H x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact contMDiffOn_finsetSum fun k _ => (hG i k).mul (hH k j)

private theorem smoothEntries_smul (hs : ContMDiffOn I 𝓘(ℝ) ∞ s U) (hA : SmoothEntries I U A) :
    SmoothEntries I U (fun x => s x • A x) := by
  intro i j
  exact hs.mul (hA i j)

private theorem smoothEntries_add (hG : SmoothEntries I U G) (hH : SmoothEntries I U H) :
    SmoothEntries I U (fun x => G x + H x) := by
  intro i j
  exact (hG i j).add (hH i j)

private theorem smoothEntries_det (hA : SmoothEntries I U A) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  refine contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul ?_
  exact contMDiffOn_finsetProd fun i _ => hA (σ i) i

private theorem smoothEntries_trace (hA : SmoothEntries I U A) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x).trace) U :=
  contMDiffOn_finsetSum fun i _ => hA i i

private theorem smoothEntries_inv (hA : SmoothEntries I U A) (hdet : ∀ x ∈ U, (A x).det ≠ 0) :
    SmoothEntries I U (fun x => (A x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smoothEntries_det hA).inv₀ hdet).mul (smoothEntries_det ?_)
  intro k l
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, h, if_true]
    apply contMDiffOn_const
  · simpa [Matrix.updateRow_apply, h] using hA k l

private theorem smoothEntries_B (hA : SmoothEntries I U A) (hs : ContMDiffOn I 𝓘(ℝ) ∞ s U) :
    SmoothEntries I U (fun x => B (A x) (s x)) := by
  exact smoothEntries_add
    (smoothEntries_add (fun _ _ => contMDiffOn_const) (smoothEntries_smul hs hA))
    (smoothEntries_smul (hs.pow 2) (smoothEntries_mul hA hA))

private theorem smoothEntries_metric (hG : SmoothEntries I U G) (hH : SmoothEntries I U H)
    (hs : ContMDiffOn I 𝓘(ℝ) ∞ s U) (hg : ∀ x ∈ U, (G x).det ≠ 0)
    (hb : ∀ x ∈ U, 0 < (B ((G x)⁻¹ * H x) (s x)).det)
    (hu : ∀ x ∈ U, 0 < density ((G x)⁻¹ * H x) (s x)) :
    SmoothEntries I U (fun x => metric (G x) (H x) (s x)) := by
  let A (x : P) := (G x)⁻¹ * H x
  have hA : SmoothEntries I U A := smoothEntries_mul (smoothEntries_inv hG hg) hH
  have hB := smoothEntries_B hA hs
  have hden : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => density (A x) (s x)) U :=
    contMDiffOn_const.add ((hs.mul (smoothEntries_trace hA)).div_const 2)
  have hr := (hden.pow 2).div₀ (smoothEntries_det hB) (fun x hx => (hb x hx).ne')
  have hf : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => factor (A x) (s x)) U := by
    intro x hx
    have hr0 := (div_pos (sq_pos_of_pos (hu x hx)) (hb x hx)).ne'
    exact (Real.contDiffAt_rpow_const_of_ne (p := (n : ℝ)⁻¹) hr0).contMDiffAt.comp_contMDiffWithinAt x (hr x hx)
  exact smoothEntries_smul hf (smoothEntries_mul hG hB)

end SmoothEntries

section Chart

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

private theorem chartFrame_unit (b x : M) (hx : x ∈ (chartAt (EuclideanHalfSpace n) b).source) :
    IsUnit (chartFrame b x : MetricMatrix n).det := by
  let e := trivializationAt (ModelVector n) (TangentSpace (𝓡∂ n) : M → Type _) b
  have hb : x ∈ e.baseSet := hx
  let L : ModelVector n →L[ℝ] ModelVector n := e.symmL ℝ x
  let ev : ModelVector n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let f := ((ev.toContinuousLinearMap.comp L).comp ev.symm.toContinuousLinearMap).toLinearMap
  have hL : Function.Injective L := by
    change Function.Injective (e.symmL ℝ x)
    rw [← e.symm_continuousLinearEquivAt_eq' (R := ℝ) hb]
    exact (e.continuousLinearEquivAt ℝ x hb).symm.injective
  have hf : Function.Injective f := ev.injective.comp (hL.comp ev.symm.injective)
  have heq : (chartFrame b x : MetricMatrix n) = f.toMatrix' := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have hs : ev.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by
      apply ev.injective
      simp [ev, EuclideanSpace.equiv]
    change (L (EuclideanSpace.single j 1)) i = ev (L (ev.symm (Pi.single j 1))) i
    rw [hs]
    rfl
  rw [heq, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b h
  apply hf
  simpa only [LinearMap.toMatrix'_mulVec] using h

private theorem chart_det_ne (b x : M) (G : MetricMatrix n) (hG : G.det ≠ 0)
    (hx : x ∈ (chartAt (EuclideanHalfSpace n) b).source) : (chartMatrix b x G).det ≠ 0 := by
  have hP := (chartFrame_unit b x hx).ne_zero
  simp [chartMatrix, Matrix.det_mul, Matrix.det_transpose, hP, hG]

private theorem trace_continuous (G H : M → MetricMatrix n) (hG : SmoothField G) (hH : SmoothField H)
    (hpos : ∀ x, (G x).PosDef) : Continuous (fun x => Matrix.trace ((G x)⁻¹ * H x)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let U := (chartAt (EuclideanHalfSpace n) b).source
  let Gb (x : M) := chartMatrix b x (G x)
  let Hb (x : M) := chartMatrix b x (H x)
  have hb : b ∈ U := mem_chart_source _ b
  have hGb : SmoothEntries (𝓡∂ n) U Gb := hG b
  have hHb : SmoothEntries (𝓡∂ n) U Hb := hH b
  have hdet (x) (hx : x ∈ U) : (Gb x).det ≠ 0 := chart_det_ne b x _ (hpos x).det_pos.ne' hx
  have hs := smoothEntries_trace (smoothEntries_mul (smoothEntries_inv hGb hdet) hHb)
  have heq (x) (hx : x ∈ U) : Matrix.trace ((G x)⁻¹ * H x) = Matrix.trace ((Gb x)⁻¹ * Hb x) := by
    have hP := chartFrame_unit b x hx
    dsimp [Gb, Hb, chartMatrix]
    rw [chart_end _ _ _ hP, trace_similarity _ _ hP]
  exact (hs.congr heq).continuousOn.continuousAt ((chartAt (EuclideanHalfSpace n) b).open_source.mem_nhds hb)

private theorem metric_smoothPath (G H : M → MetricMatrix n) (hG : SmoothField G) (hH : SmoothField H)
    (hpos : ∀ x, (G x).PosDef) (hsym : ∀ x, (H x)ᵀ = H x) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hu : ∀ t x, 0 < density ((G x)⁻¹ * H x) (τ t)) :
    SmoothPath (fun t x => metric (G x) (H x) (τ t)) := by
  intro b i j
  let J := (𝓘(ℝ)).prod (𝓡∂ n)
  let U := (Set.univ : Set ℝ) ×ˢ (chartAt (EuclideanHalfSpace n) b).source
  let Gb (z : ℝ × M) := chartMatrix b z.2 (G z.2)
  let Hb (z : ℝ × M) := chartMatrix b z.2 (H z.2)
  let s (z : ℝ × M) := τ z.1
  have hGb : SmoothEntries J U Gb := fun k l =>
    (hG b k l).comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hHb : SmoothEntries J U Hb := fun k l =>
    (hH b k l).comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hs : ContMDiffOn J 𝓘(ℝ) ∞ s U := (hτ.contMDiff.comp contMDiff_fst).contMDiffOn
  have hg (z) (hz : z ∈ U) : (Gb z).det ≠ 0 := chart_det_ne b z.2 _ (hpos z.2).det_pos.ne' hz.2
  have hb (z) (hz : z ∈ U) : 0 < (B ((Gb z)⁻¹ * Hb z) (s z)).det := by
    have hP := chartFrame_unit b z.2 hz.2
    simp only [Gb, Hb, chartMatrix, chart_end _ _ _ hP, B_change _ _ hP, det_similarity _ _ hP, s]
    exact det_B_pos (hpos z.2) (hsym z.2) (τ z.1)
  have hu' (z) (hz : z ∈ U) : 0 < density ((Gb z)⁻¹ * Hb z) (s z) := by
    have hP := chartFrame_unit b z.2 hz.2
    simp only [Gb, Hb, chartMatrix, chart_end _ _ _ hP, density, trace_similarity _ _ hP, s]
    exact hu z.1 z.2
  apply (smoothEntries_metric hGb hHb hs hg hb hu' i j).congr
  intro z hz
  have hP := chartFrame_unit b z.2 hz.2
  exact congrArg (fun Q : MetricMatrix n => Q i j) (metric_change (G z.2) (H z.2) _ hP (τ z.1)).symm

end Chart

private theorem evaluate_smul_left {n : ℕ} (G : MetricMatrix n) (r : ℝ) (u v : ModelVector n) :
    evaluate G (r • u) v = r * evaluate G u v := by
  change ((r • (fun i => u i)) ⬝ᵥ _) = _
  rw [smul_dotProduct]
  rfl

private theorem evaluate_smul_right {n : ℕ} (G : MetricMatrix n) (r : ℝ) (u v : ModelVector n) :
    evaluate G u (r • v) = r * evaluate G u v := by
  simp only [evaluate_row]
  change (_ ⬝ᵥ (r • (fun i => v i))) = _
  rw [dotProduct_smul]
  rfl

theorem application : type_of% @OMA.S_mo_446373.main := by
  intro n hnz M htop hchart ht2 hcompact hman hmeas hborel hn μ hμ G H N hG hH hpos hsym hnormal hmixed htrace
  classical
  let A (x : M) := (G x)⁻¹ * H x
  have htr : Continuous (fun x => (A x).trace) := trace_continuous G H hG hH hpos
  obtain ⟨C, hC⟩ := (isCompact_range htr.abs).bddAbove
  let c : ℝ := max C 0 + 1
  have hc : 0 < c := by dsimp [c]; linarith [le_max_right C 0]
  have hbound (x : M) : |(A x).trace| ≤ c := by
    have hx : |(A x).trace| ≤ C := hC ⟨x, rfl⟩
    dsimp [c]
    linarith [le_max_left C (0 : ℝ)]
  let τ (t : ℝ) := Real.sin (c * t) / c
  have hτ : ContDiff ℝ ∞ τ := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const c
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτd : HasDerivAt τ 1 0 := by
    have hlin := (hasDerivAt_id' (x := (0 : ℝ))).const_mul c
    have hs := (Real.hasDerivAt_sin (c * 0)).comp 0 hlin
    convert hs.div_const c using 1 <;> first | rfl | (simp [hc.ne'])
  have hu (t : ℝ) (x : M) : 0 < density (A x) (τ t) := by
    have hτb : |τ t| ≤ 1 / c := by
      change |Real.sin (c * t) / c| ≤ 1 / c
      rw [abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (c * t)) hc.le
    have hb : |τ t * (A x).trace| ≤ 1 := calc
      |τ t * (A x).trace| = |τ t| * |(A x).trace| := abs_mul _ _
      _ ≤ (1 / c) * c := mul_le_mul hτb (hbound x) (abs_nonneg _) (by positivity)
      _ = 1 := div_mul_cancel₀ _ hc.ne'
    dsimp [density]
    linarith [neg_abs_le (τ t * (A x).trace)]
  let K (t : ℝ) (x : M) := metric (G x) (H x) (τ t)
  let D (t : ℝ) (x : M) : MetricMatrix n := fun i j => deriv (fun r => K r x i j) t
  let normal (t : ℝ) (x : M) := (Real.sqrt (evaluate (K t x) (N x) (N x)))⁻¹ • N x
  have hKpos (t : ℝ) (x : M) : (K t x).PosDef := metric_pos (hpos x) (hsym x) (hu t x)
  have hKsmooth : SmoothPath K := metric_smoothPath G H hG hH hpos hsym hτ hu
  have hK0 : K 0 = G := by
    funext x
    simp [K, hτ0, metric, factor, density, B]
  have hderiv (t : ℝ) (x : M) (i j : Fin n) : HasDerivAt (fun r => K r x i j) (D t x i j) t := by
    have hp := smoothEntries_metric (I := 𝓘(ℝ)) (U := Set.univ)
      (G := fun _ : ℝ => G x) (H := fun _ : ℝ => H x)
      (fun _ _ => contMDiffOn_const) (fun _ _ => contMDiffOn_const) hτ.contMDiff.contMDiffOn
      (fun _ _ => (hpos x).det_pos.ne')
      (fun r _ => det_B_pos (hpos x) (hsym x) (τ r)) (fun r _ => hu r x) i j
    have hd : DifferentiableAt ℝ (fun r => K r x i j) t := by
      have hp' := hp.contMDiffAt (show (Set.univ : Set ℝ) ∈ 𝓝 t from Filter.univ_mem)
      exact hp'.contDiffAt.differentiableAt (by simp)
    exact hd.hasDerivAt
  have hD0 : D 0 = H := by
    funext x
    ext i j
    have hd := (metric_initial_derivative (G x) (H x) (hpos x) i j).comp_of_eq 0 hτd hτ0.symm
    have hd' : HasDerivAt (fun r => K r x i j) (H x i j) 0 := by
      convert hd using 1 <;> first | rfl | simp
    exact (hderiv 0 x i j).unique hd'
  refine ⟨K, D, normal, hKsmooth, hKpos, hK0, hD0, hderiv, ?_, ?_⟩
  · intro t
    have hrel : (fun x => Real.sqrt ((K t x).det / (G x).det)) = fun x => density (A x) (τ t) :=
      funext (fun x => density_exact (hpos x) (hsym x) (hu t x))
    have hbase : (fun x => Real.sqrt ((G x).det / (G x).det)) = (fun _ : M => (1 : ℝ)) := by
      funext x
      simp [(hpos x).det_pos.ne']
    have hi : Integrable (fun x => (A x).trace) μ :=
      htr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold relativeVolume
    rw [hrel, hbase]
    have hden : (fun x => density (A x) (τ t)) = fun x => 1 + (τ t / 2) * (A x).trace := by
      funext x
      dsimp [density]
      ring
    rw [hden, integral_add (integrable_const 1) (hi.const_mul _), integral_const_mul, htrace, mul_zero, add_zero]
  · intro t x hx
    have hN := hnormal x hx
    have hmix (r : ℝ) (v : ModelVector n) (hv : v 0 = 0) : evaluate (K r x) (N x) v = 0 :=
      metric_mixed (hpos x) hN (hmixed x hx) hv (τ r)
    have hNne : (fun i => N x i) ≠ 0 := by
      intro h
      have hz := congrFun h 0
      exact hN.1.ne hz
    have hL : 0 < evaluate (K t x) (N x) (N x) := by
      simpa [evaluate] using (hKpos t x).dotProduct_mulVec_pos hNne
    have hr : 0 < Real.sqrt (evaluate (K t x) (N x) (N x)) := Real.sqrt_pos.2 hL
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) hN.1
    · dsimp only [normal]
      rw [evaluate_smul_left, evaluate_smul_right]
      field_simp
      nlinarith [Real.sq_sqrt hL.le]
    · intro v hv
      dsimp only [normal]
      rw [evaluate_smul_left, hmix t v hv, mul_zero]
    · intro v hv
      have hd := evaluate_derivative (N x) v (hderiv t x)
      have hz : (fun r => evaluate (K r x) (N x) v) = (fun _ : ℝ => (0 : ℝ)) := funext fun r => hmix r v hv
      rw [hz] at hd
      have hzero := hd.unique (hasDerivAt_const t (0 : ℝ))
      dsimp only [normal]
      rw [evaluate_smul_left, hzero, mul_zero]

end OMA.P_mo_446373

theorem OMA.solution : type_of% @OMA.S_mo_446373.main :=
  OMA.P_mo_446373.application
