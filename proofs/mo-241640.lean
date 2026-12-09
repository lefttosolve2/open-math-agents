import OMAStatements.S_mo_241640

open scoped Manifold ContDiff

namespace OMA.P_mo_241640

open OMA.S_mo_241640

universe u v

private abbrev R3 := Fin 3 → ℝ
private abbrev E3 := ULift.{u} R3

private def G3 : Type v := ULift.{v} R3

private def gToR3 (g : G3.{v}) : R3 := g.down
private def r3ToG (x : R3) : G3.{v} := ULift.up x

private noncomputable def gMul (g h : G3.{v}) : G3.{v} :=
  r3ToG ![gToR3 g 0 + gToR3 h 0,
          gToR3 g 1 + Real.exp (gToR3 g 0) * gToR3 h 1,
          gToR3 g 2 + Real.exp (2 * gToR3 g 0) * gToR3 h 2]

private noncomputable def gOne : G3.{v} := r3ToG ![0, 0, 0]

private noncomputable def gInv (g : G3.{v}) : G3.{v} :=
  r3ToG ![-gToR3 g 0,
          -Real.exp (-gToR3 g 0) * gToR3 g 1,
          -Real.exp (-2 * gToR3 g 0) * gToR3 g 2]

private noncomputable def gGroup : Group G3.{v} where
  mul := gMul
  one := gOne
  inv := gInv
  mul_assoc a b c := by
    change gMul (gMul a b) c = gMul a (gMul b c)
    apply ULift.ext; ext i; fin_cases i
    · simp [gMul, gToR3, r3ToG]; ring
    · simp [gMul, gToR3, r3ToG, Real.exp_add]; ring
    · simp [gMul, gToR3, r3ToG, mul_add, Real.exp_add]; ring
  one_mul a := by
    change gMul gOne a = a
    apply ULift.ext; ext i; fin_cases i <;> simp [gMul, gOne, gToR3, r3ToG]
  mul_one a := by
    change gMul a gOne = a
    apply ULift.ext; ext i; fin_cases i <;> simp [gMul, gOne, gToR3, r3ToG]
  inv_mul_cancel a := by
    change gMul (gInv a) a = gOne
    apply ULift.ext; ext i; fin_cases i <;> simp [gMul, gInv, gOne, gToR3, r3ToG]

private def gTop : TopologicalSpace G3.{v} := TopologicalSpace.induced gToR3 inferInstance

private def gHomeoR3 : @Homeomorph G3.{v} R3 gTop inferInstance :=
  letI : TopologicalSpace G3.{v} := gTop
  { toFun := gToR3
    invFun := r3ToG
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

private def eCLE : E3.{u} ≃L[ℝ] R3 where
  toFun := ULift.down
  invFun := ULift.up
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

private def gHomeoE3 : @Homeomorph G3.{v} E3.{u} gTop inferInstance :=
  letI : TopologicalSpace G3.{v} := gTop
  gHomeoR3.trans eCLE.toHomeomorph.symm

private def gCharted : @ChartedSpace E3.{u} _ G3.{v} gTop :=
  letI : TopologicalSpace G3.{v} := gTop
  { atlas := {gHomeoE3.toOpenPartialHomeomorph}
    chartAt := fun _ => gHomeoE3.toOpenPartialHomeomorph
    mem_chart_source := fun _ => Set.mem_univ _
    chart_mem_atlas := fun _ => Set.mem_singleton _ }

private lemma chartAt_g_apply (x y : G3.{v}) :
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    chartAt E3.{u} x y = ULift.up (gToR3 y) := rfl

private lemma chartAt_g_symm_apply (x : G3.{v}) (t : E3.{u}) :
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    (chartAt E3.{u} x).symm t = r3ToG t.down := rfl

private lemma gIsManifold :
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    IsManifold 𝓘(ℝ, E3.{u}) ∞ G3.{v} := by
  letI : TopologicalSpace G3.{v} := gTop
  letI : ChartedSpace E3.{u} G3.{v} := gCharted
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h1 : e = gHomeoE3.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp he
  have h2 : e' = gHomeoE3.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp he'
  subst h1; subst h2
  have hEq : (fun x : E3.{u} => gHomeoE3 (gHomeoE3.symm x)) = id := by
    ext x; simp
  simpa [hEq] using (contDiff_id (𝕜 := ℝ) (E := E3.{u}) (n := (∞ : WithTop ℕ∞))).contDiffOn

private lemma gT2 : @T2Space G3.{v} gTop := by
  letI : TopologicalSpace G3.{v} := gTop
  exact gHomeoR3.isEmbedding.t2Space

private lemma gSecondCountable : @SecondCountableTopology G3.{v} gTop := by
  letI : TopologicalSpace G3.{v} := gTop
  exact gHomeoR3.isInducing.secondCountableTopology

private lemma gContDiffMulR3 :
    ContDiff ℝ ∞ (fun p : R3 × R3 =>
      (![p.1 0 + p.2 0,
         p.1 1 + Real.exp (p.1 0) * p.2 1,
         p.1 2 + Real.exp (2 * p.1 0) * p.2 2] : R3)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).add ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
  · exact ((contDiff_apply ℝ ℝ 1).comp contDiff_fst).add
      ((Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).mul
        ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))
  · exact ((contDiff_apply ℝ ℝ 2).comp contDiff_fst).add
      ((Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).mul
        ((contDiff_apply ℝ ℝ 2).comp contDiff_snd))

private lemma gContDiffInvR3 :
    ContDiff ℝ ∞ (fun p : R3 =>
      (![-p 0, -Real.exp (-p 0) * p 1, -Real.exp (-2 * p 0) * p 2] : R3)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 0).neg)
  · exact ((Real.contDiff_exp.comp (contDiff_apply ℝ ℝ 0).neg).neg).mul (contDiff_apply ℝ ℝ 1)
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))).neg).mul
      (contDiff_apply ℝ ℝ 2)

private lemma gLieGroup :
    letI : Group G3.{v} := gGroup
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    LieGroup 𝓘(ℝ, E3.{u}) ∞ G3.{v} := by
  letI : Group G3.{v} := gGroup
  letI : TopologicalSpace G3.{v} := gTop
  letI : ChartedSpace E3.{u} G3.{v} := gCharted
  letI : ChartedSpace (E3.{u} × E3.{u}) (G3.{v} × G3.{v}) := prodChartedSpace E3.{u} G3.{v} E3.{u} G3.{v}
  haveI : IsManifold 𝓘(ℝ, E3.{u}) ∞ G3.{v} := gIsManifold
  have hmul_cont : Continuous (fun p : G3.{v} × G3.{v} => p.1 * p.2) := by
    have h1 : (fun p : G3.{v} × G3.{v} => p.1 * p.2) =
        gHomeoR3.symm ∘ (fun p : R3 × R3 =>
          (![p.1 0 + p.2 0, p.1 1 + Real.exp (p.1 0) * p.2 1,
             p.1 2 + Real.exp (2 * p.1 0) * p.2 2] : R3)) ∘
        Prod.map gHomeoR3 gHomeoR3 := rfl
    rw [h1]
    exact gHomeoR3.symm.continuous.comp
      (gContDiffMulR3.continuous.comp (gHomeoR3.continuous.prodMap gHomeoR3.continuous))
  have hinv_cont : Continuous (fun p : G3.{v} => p⁻¹) := by
    have h1 : (fun p : G3.{v} => p⁻¹) =
        gHomeoR3.symm ∘ (fun p : R3 =>
          (![-p 0, -Real.exp (-p 0) * p 1, -Real.exp (-2 * p 0) * p 2] : R3)) ∘ gHomeoR3 := rfl
    rw [h1]
    exact gHomeoR3.symm.continuous.comp (gContDiffInvR3.continuous.comp gHomeoR3.continuous)
  haveI : ContMDiffMul 𝓘(ℝ, E3.{u}) ∞ G3.{v} :=
    ⟨fun p => by
      rw [contMDiffAt_iff]
      refine ⟨hmul_cont.continuousAt, ?_⟩
      have hcd : ContDiff ℝ ∞ (fun q : E3.{u} × E3.{u} =>
          eCLE.symm (![eCLE q.1 0 + eCLE q.2 0,
                       eCLE q.1 1 + Real.exp (eCLE q.1 0) * eCLE q.2 1,
                       eCLE q.1 2 + Real.exp (2 * eCLE q.1 0) * eCLE q.2 2] : R3)) :=
        eCLE.symm.contDiff.comp (gContDiffMulR3.comp (eCLE.contDiff.prodMap eCLE.contDiff))
      exact hcd.contDiffWithinAt⟩
  exact ⟨fun p => by
    rw [contMDiffAt_iff]
    refine ⟨hinv_cont.continuousAt, ?_⟩
    have hcd : ContDiff ℝ ∞ (fun q : E3.{u} =>
        eCLE.symm (![-eCLE q 0, -Real.exp (-eCLE q 0) * eCLE q 1,
                     -Real.exp (-2 * eCLE q 0) * eCLE q 2] : R3)) :=
      eCLE.symm.contDiff.comp (gContDiffInvR3.comp eCLE.contDiff)
    exact hcd.contDiffWithinAt⟩

-- Dual space identification R3 ≃L[ℝ] (E3 →L[ℝ] ℝ)
private noncomputable def dualOfR3 : R3 ≃L[ℝ] (E3.{u} →L[ℝ] ℝ) where
  toFun s :=
    (s 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
     s 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
     s 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
      eCLE.toContinuousLinearMap
  invFun a := ![a (ULift.up ![1, 0, 0]), a (ULift.up ![0, 1, 0]), a (ULift.up ![0, 0, 1])]
  map_add' s t := by ext v; simp [eCLE]; ring
  map_smul' c s := by ext v; simp [eCLE]; ring
  left_inv s := by ext i; fin_cases i <;> simp [eCLE]
  right_inv a := by
    ext v
    have hv : v = (v.down 0) • ULift.up ![1, 0, 0] +
                  (v.down 1) • ULift.up ![0, 1, 0] +
                  (v.down 2) • ULift.up ![0, 0, 1] := by
      apply ULift.ext; ext i; fin_cases i <;> simp
    conv_rhs => rw [hv]
    simp [eCLE]
    ring
  continuous_toFun := by
    have h0 : Continuous (fun s : R3 => s 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) :=
      (continuous_apply 0).smul continuous_const
    have h1 : Continuous (fun s : R3 => s 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) :=
      (continuous_apply 1).smul continuous_const
    have h2 : Continuous (fun s : R3 => s 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) :=
      (continuous_apply 2).smul continuous_const
    exact (ContinuousLinearMap.compL ℝ E3.{u} R3 ℝ |>.flip eCLE.toContinuousLinearMap).continuous.comp
      ((h0.add h1).add h2)
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> exact ContinuousLinearMap.apply ℝ ℝ _ |>.continuous

private lemma dualOfR3_apply (s : R3) (v : E3.{u}) :
    dualOfR3.{u} s v = s 0 * v.down 0 + s 1 * v.down 1 + s 2 * v.down 2 := by
  simp [dualOfR3, eCLE]

private lemma dualOfR3_eq_sum (s : R3) :
    dualOfR3.{u} s =
      s 0 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp eCLE.toContinuousLinearMap) +
      s 1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp eCLE.toContinuousLinearMap) +
      s 2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp eCLE.toContinuousLinearMap) := by
  ext v
  simp [dualOfR3_apply, eCLE]

private lemma dualOfR3_contDiff : ContDiff ℝ ∞ (fun s : R3 => dualOfR3.{u} s) := by
  have heq : (fun s : R3 => dualOfR3.{u} s) = fun s : R3 =>
      s 0 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp eCLE.toContinuousLinearMap) +
      s 1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp eCLE.toContinuousLinearMap) +
      s 2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp eCLE.toContinuousLinearMap) :=
    funext dualOfR3_eq_sum
  rw [heq]
  exact (((contDiff_apply ℝ ℝ 0).smul contDiff_const).add
    ((contDiff_apply ℝ ℝ 1).smul contDiff_const)).add
    ((contDiff_apply ℝ ℝ 2).smul contDiff_const)

private lemma dualOfR3_hasFDerivAt (b : R3) :
    HasFDerivAt (fun s : R3 => dualOfR3.{u} s) dualOfR3.{u}.toContinuousLinearMap b := by
  set L0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp eCLE.{u}.toContinuousLinearMap
  set L1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp eCLE.{u}.toContinuousLinearMap
  set L2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp eCLE.{u}.toContinuousLinearMap
  have hhd : HasFDerivAt (fun s : R3 => dualOfR3.{u} s)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight L0 +
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight L1 +
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight L2) b := by
    have heq : (fun s : R3 => dualOfR3.{u} s) = fun s : R3 => s 0 • L0 + s 1 • L1 + s 2 • L2 :=
      funext dualOfR3_eq_sum
    rw [heq]
    exact (((hasFDerivAt_apply 0 b).smul_const L0).add ((hasFDerivAt_apply 1 b).smul_const L1)).add
      ((hasFDerivAt_apply 2 b).smul_const L2)
  have hL : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight L0 +
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight L1 +
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight L2 =
      dualOfR3.{u}.toContinuousLinearMap := by
    ext s v
    change (s 0 • L0 + s 1 • L1 + s 2 • L2) v = dualOfR3.{u} s v
    rw [← dualOfR3_eq_sum]
  rwa [hL] at hhd

private lemma dualOfR3_fderiv_inj (b : R3) :
    Function.Injective (fderiv ℝ (fun s : R3 => dualOfR3.{u} s) b) := by
  rw [(dualOfR3_hasFDerivAt b).fderiv]
  exact dualOfR3.{u}.injective

private lemma coact_formula (g : G3.{v}) (s : R3) :
    letI : Group G3.{v} := gGroup
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    coact g (dualOfR3.{u} s) =
      dualOfR3.{u} ![s 0 + gToR3 g 1 * Real.exp (-gToR3 g 0) * s 1 +
                       2 * gToR3 g 2 * Real.exp (-2 * gToR3 g 0) * s 2,
                     Real.exp (-gToR3 g 0) * s 1,
                     Real.exp (-2 * gToR3 g 0) * s 2] := by
  letI : Group G3.{v} := gGroup
  letI : TopologicalSpace G3.{v} := gTop
  letI : ChartedSpace E3.{u} G3.{v} := gCharted
  set x := gToR3 g 0
  set y := gToR3 g 1
  set z := gToR3 g 2
  -- Compute conjugation map in coordinates t ∈ E3
  have hconj : (fun t : E3.{u} => chartAt E3.{u} (1 : G3.{v})
        (g⁻¹ * (chartAt E3.{u} (1 : G3.{v})).symm t * g)) =
      fun t : E3.{u} => eCLE.symm
        ![t.down 0,
          Real.exp (-x) * (t.down 1 + (Real.exp (t.down 0) - 1) * y),
          Real.exp (-2 * x) * (t.down 2 + (Real.exp (2 * t.down 0) - 1) * z)] := by
    funext t
    rw [chartAt_g_apply, chartAt_g_symm_apply]
    apply ULift.ext; ext i; fin_cases i
    · change (gMul (gMul (gInv g) (r3ToG t.down)) g).down 0 = t.down 0
      simp [gMul, gInv, gToR3, r3ToG]
    · change (gMul (gMul (gInv g) (r3ToG t.down)) g).down 1 =
        Real.exp (-x) * (t.down 1 + (Real.exp (t.down 0) - 1) * y)
      simp only [gMul, gInv, gToR3, r3ToG, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [Real.exp_add]; ring
    · change (gMul (gMul (gInv g) (r3ToG t.down)) g).down 2 =
        Real.exp (-2 * x) * (t.down 2 + (Real.exp (2 * t.down 0) - 1) * z)
      simp only [gMul, gInv, gToR3, r3ToG, x, z, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have h2 : 2 * (-g.down 0 + t.down 0) = -2 * g.down 0 + 2 * t.down 0 := by ring
      rw [h2, Real.exp_add]; ring
  let L0R : R3 →L[ℝ] R3 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (![1, 0, 0] : R3) +
    (Real.exp (-x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
      y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)).smulRight (![0, 1, 0] : R3) +
    (Real.exp (-2 * x) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
      (2 * z) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)).smulRight (![0, 0, 1] : R3)
  let L : E3.{u} →L[ℝ] E3.{u} :=
    (eCLE.symm.toContinuousLinearMap.comp L0R).comp eCLE.toContinuousLinearMap
  have hderiv : HasFDerivAt
      (fun t : E3.{u} => eCLE.symm
        ![t.down 0,
          Real.exp (-x) * (t.down 1 + (Real.exp (t.down 0) - 1) * y),
          Real.exp (-2 * x) * (t.down 2 + (Real.exp (2 * t.down 0) - 1) * z)])
      L (ULift.up ![0, 0, 0]) := by
    have hR : HasFDerivAt
        (fun w : R3 => (![w 0,
          Real.exp (-x) * (w 1 + (Real.exp (w 0) - 1) * y),
          Real.exp (-2 * x) * (w 2 + (Real.exp (2 * w 0) - 1) * z)] : R3))
        L0R ![0, 0, 0] := by
      rw [hasFDerivAt_pi']
      intro i
      have hp0 : HasFDerivAt (fun w : R3 => w 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) ![0, 0, 0] :=
        hasFDerivAt_apply 0 ![0, 0, 0]
      have hp1 : HasFDerivAt (fun w : R3 => w 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ![0, 0, 0] :=
        hasFDerivAt_apply 1 ![0, 0, 0]
      have hp2 : HasFDerivAt (fun w : R3 => w 2)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ![0, 0, 0] :=
        hasFDerivAt_apply 2 ![0, 0, 0]
      have hcongr : ∀ {f : R3 → ℝ} {f' g' : R3 →L[ℝ] ℝ},
          HasFDerivAt f f' ![0, 0, 0] → (∀ w, g' w = f' w) → HasFDerivAt f g' ![0, 0, 0] := by
        intro f f' g' h heq; rwa [show g' = f' from ContinuousLinearMap.ext heq]
      fin_cases i
      · exact hcongr hp0 (fun w => by simp [L0R])
      · have hexp := (Real.hasDerivAt_exp ((![0, 0, 0] : R3) 0)).comp_hasFDerivAt (![0, 0, 0] : R3) hp0
        have htot := ((hp1.add ((hexp.sub_const 1).mul_const y)).const_mul (Real.exp (-x)))
        exact hcongr htot (fun w => by simp [L0R]; try ring)
      · have h2p0 := hp0.const_mul 2
        have hexp := (Real.hasDerivAt_exp (2 * (![0, 0, 0] : R3) 0)).comp_hasFDerivAt (![0, 0, 0] : R3) h2p0
        have htot := ((hp2.add ((hexp.sub_const 1).mul_const z)).const_mul (Real.exp (-2 * x)))
        exact hcongr htot (fun w => by simp [L0R]; try ring)
    exact eCLE.{u}.symm.hasFDerivAt.comp (ULift.up ![0, 0, 0] : E3.{u})
      (hR.comp (ULift.up ![0, 0, 0] : E3.{u}) eCLE.{u}.hasFDerivAt)
  have hc1 : chartAt E3.{u} (1 : G3.{v}) (1 : G3.{v}) = ULift.up ![0, 0, 0] := rfl
  unfold coact
  dsimp only
  rw [hconj, hc1, hderiv.fderiv]
  ext v
  have heL : ∀ u : E3.{u}, (L u).down = L0R u.down := fun _ => rfl
  simp only [ContinuousLinearMap.comp_apply, dualOfR3_apply, heL]
  simp [L0R, x, y, z]
  ring

private lemma orbitDim_eq_two (s : R3) (hs1 : 0 < s 1) :
    letI : Group G3.{v} := gGroup
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    orbitDim G3.{v} (dualOfR3.{u} s) = 2 := by
  letI : Group G3.{v} := gGroup
  letI : TopologicalSpace G3.{v} := gTop
  letI : ChartedSpace E3.{u} G3.{v} := gCharted
  have hfun : (fun t : E3.{u} => coact ((chartAt E3.{u} (1 : G3.{v})).symm t) (dualOfR3.{u} s)) =
      fun t : E3.{u} => dualOfR3.{u}
        ![s 0 + t.down 1 * Real.exp (-t.down 0) * s 1 + 2 * t.down 2 * Real.exp (-2 * t.down 0) * s 2,
          Real.exp (-t.down 0) * s 1,
          Real.exp (-2 * t.down 0) * s 2] := by
    ext t v
    have h := coact_formula.{u, v} ((chartAt E3.{u} (1 : G3.{v})).symm t) s
    exact congrArg (fun a : E3.{u} →L[ℝ] ℝ => a v) h
  let M : R3 →L[ℝ] R3 :=
    ((s 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
      (2 * s 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight ![1, 0, 0]) +
    ((-s 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight ![0, 1, 0] +
    ((-2 * s 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight ![0, 0, 1]
  have hderivR : HasFDerivAt
      (fun w : R3 => (![s 0 + w 1 * Real.exp (-w 0) * s 1 + 2 * w 2 * Real.exp (-2 * w 0) * s 2,
                        Real.exp (-w 0) * s 1,
                        Real.exp (-2 * w 0) * s 2] : R3))
      M ![0, 0, 0] := by
    rw [hasFDerivAt_pi']
    intro i
    have hp0 : HasFDerivAt (fun w : R3 => w 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) ![0, 0, 0] :=
      hasFDerivAt_apply 0 ![0, 0, 0]
    have hp1 : HasFDerivAt (fun w : R3 => w 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ![0, 0, 0] :=
      hasFDerivAt_apply 1 ![0, 0, 0]
    have hp2 : HasFDerivAt (fun w : R3 => w 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ![0, 0, 0] :=
      hasFDerivAt_apply 2 ![0, 0, 0]
    have he1 := (Real.hasDerivAt_exp (-((![0, 0, 0] : R3) 0))).comp_hasFDerivAt (![0, 0, 0] : R3) hp0.neg
    have he2 := (Real.hasDerivAt_exp (-2 * (![0, 0, 0] : R3) 0)).comp_hasFDerivAt (![0, 0, 0] : R3) (hp0.const_mul (-2))
    have hcongr : ∀ {f : R3 → ℝ} {f' g' : R3 →L[ℝ] ℝ},
        HasFDerivAt f f' ![0, 0, 0] → (∀ w, g' w = f' w) → HasFDerivAt f g' ![0, 0, 0] := by
      intro f f' g' h heq; rwa [show g' = f' from ContinuousLinearMap.ext heq]
    fin_cases i
    · have h1 := ((hp1.mul he1).mul_const (s 1))
      have h2 := (((hp2.const_mul 2).mul he2).mul_const (s 2))
      have htot := ((hasFDerivAt_const (s 0) (![0, 0, 0] : R3)).add h1).add h2
      exact hcongr htot (fun w => by simp [M]; ring)
    · have htot := he1.mul_const (s 1)
      exact hcongr htot (fun w => by simp [M]; try ring)
    · have htot := he2.mul_const (s 2)
      exact hcongr htot (fun w => by simp [M]; try ring)
  have hderiv : HasFDerivAt
      (fun t : E3.{u} => coact ((chartAt E3.{u} (1 : G3.{v})).symm t) (dualOfR3.{u} s))
      (dualOfR3.{u}.toContinuousLinearMap.comp (M.comp eCLE.toContinuousLinearMap))
      (ULift.up ![0, 0, 0]) := by
    rw [hfun]
    set L0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp eCLE.{u}.toContinuousLinearMap
    set L1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp eCLE.{u}.toContinuousLinearMap
    set L2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp eCLE.{u}.toContinuousLinearMap
    have hcomp := hderivR.comp (ULift.up ![0, 0, 0] : E3.{u}) eCLE.{u}.hasFDerivAt
    have h0 := (hasFDerivAt_apply (0 : Fin 3) _).comp (ULift.up ![0, 0, 0] : E3.{u}) hcomp
    have h1 := (hasFDerivAt_apply (1 : Fin 3) _).comp (ULift.up ![0, 0, 0] : E3.{u}) hcomp
    have h2 := (hasFDerivAt_apply (2 : Fin 3) _).comp (ULift.up ![0, 0, 0] : E3.{u}) hcomp
    have hsum := ((h0.smul_const L0).add (h1.smul_const L1)).add (h2.smul_const L2)
    have hfeq : (fun t : E3.{u} =>
        dualOfR3.{u} ![s 0 + (eCLE t) 1 * Real.exp (-(eCLE t) 0) * s 1 +
                        2 * (eCLE t) 2 * Real.exp (-2 * (eCLE t) 0) * s 2,
                      Real.exp (-(eCLE t) 0) * s 1,
                      Real.exp (-2 * (eCLE t) 0) * s 2]) =
        (((fun t : E3.{u} => (![s 0 + (eCLE t) 1 * Real.exp (-(eCLE t) 0) * s 1 +
                        2 * (eCLE t) 2 * Real.exp (-2 * (eCLE t) 0) * s 2,
                      Real.exp (-(eCLE t) 0) * s 1,
                      Real.exp (-2 * (eCLE t) 0) * s 2] : R3) 0 • L0) +
          fun t : E3.{u} => (![s 0 + (eCLE t) 1 * Real.exp (-(eCLE t) 0) * s 1 +
                        2 * (eCLE t) 2 * Real.exp (-2 * (eCLE t) 0) * s 2,
                      Real.exp (-(eCLE t) 0) * s 1,
                      Real.exp (-2 * (eCLE t) 0) * s 2] : R3) 1 • L1) +
          fun t : E3.{u} => (![s 0 + (eCLE t) 1 * Real.exp (-(eCLE t) 0) * s 1 +
                        2 * (eCLE t) 2 * Real.exp (-2 * (eCLE t) 0) * s 2,
                      Real.exp (-(eCLE t) 0) * s 1,
                      Real.exp (-2 * (eCLE t) 0) * s 2] : R3) 2 • L2) := by
      funext t; exact dualOfR3_eq_sum _
    have hLeq :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
            (M.comp eCLE.{u}.toContinuousLinearMap)).smulRight L0 +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
            (M.comp eCLE.{u}.toContinuousLinearMap)).smulRight L1 +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
            (M.comp eCLE.{u}.toContinuousLinearMap)).smulRight L2 =
        dualOfR3.{u}.toContinuousLinearMap.comp (M.comp eCLE.{u}.toContinuousLinearMap) := by
      ext t v
      change (((M (eCLE t)) 0 • L0 + (M (eCLE t)) 1 • L1 + (M (eCLE t)) 2 • L2) v) =
        dualOfR3.{u} (M (eCLE t)) v
      rw [← dualOfR3_eq_sum]
    rw [← hLeq]
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (dualOfR3_eq_sum _).symm)
  unfold orbitDim
  dsimp only
  have hc1 : chartAt E3.{u} (1 : G3.{v}) (1 : G3.{v}) = ULift.up ![0, 0, 0] := rfl
  rw [hc1, hderiv.fderiv]
  -- Range is isomorphic to Fin 2 → ℝ via basis vectors dualOfR3 ![1, 0, 0] and dualOfR3 ![0, -s 1, -2 * s 2]
  let f_range : (Fin 2 → ℝ) →ₗ[ℝ]
      LinearMap.range (dualOfR3.{u}.toContinuousLinearMap.comp (M.comp eCLE.toContinuousLinearMap)).toLinearMap :=
    { toFun := fun p =>
        ⟨dualOfR3.{u} ![p 0, -s 1 * p 1, -2 * s 2 * p 1],
         ⟨ULift.up ![p 1, p 0 / s 1, 0], by
            change dualOfR3.{u} (M ![p 1, p 0 / s 1, 0]) = dualOfR3.{u} ![p 0, -s 1 * p 1, -2 * s 2 * p 1]
            congr 1; ext i; fin_cases i
            · simp [M]; field_simp [hs1.ne']
            · simp [M]; try ring
            · simp [M]; try ring⟩⟩
      map_add' := fun p q => by
        apply Subtype.ext
        change dualOfR3.{u} _ = dualOfR3.{u} _ + dualOfR3.{u} _
        rw [← map_add]; congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by
        apply Subtype.ext
        change dualOfR3.{u} _ = c • dualOfR3.{u} _
        rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp <;> ring }
  let e_range : (Fin 2 → ℝ) ≃ₗ[ℝ]
      LinearMap.range (dualOfR3.{u}.toContinuousLinearMap.comp (M.comp eCLE.toContinuousLinearMap)).toLinearMap :=
    LinearEquiv.ofBijective f_range
      ⟨by
        intro p q heq
        have hval : dualOfR3.{u} ![p 0, -s 1 * p 1, -2 * s 2 * p 1] =
            dualOfR3.{u} ![q 0, -s 1 * q 1, -2 * s 2 * q 1] := congrArg Subtype.val heq
        have hR := dualOfR3.{u}.injective hval
        have h0 := congrFun hR 0
        have h1 := congrFun hR 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
        ext i; fin_cases i
        · exact h0
        · exact mul_left_cancel₀ (neg_ne_zero.mpr hs1.ne') h1,
       by
        rintro ⟨y, ⟨w, hw⟩⟩
        refine ⟨![s 1 * w.down 1 + 2 * s 2 * w.down 2, w.down 0], ?_⟩
        apply Subtype.ext
        change dualOfR3.{u} _ = y
        rw [← hw]
        change dualOfR3.{u} _ = dualOfR3.{u} (M w.down)
        congr 1; ext i; fin_cases i <;> simp [M] <;> ring⟩
  rw [← e_range.finrank_eq]
  simp

private lemma orbit_embeddedDim_two (s : R3) (hs1 : 0 < s 1) :
    letI : Group G3.{v} := gGroup
    letI : TopologicalSpace G3.{v} := gTop
    letI : ChartedSpace E3.{u} G3.{v} := gCharted
    embeddedDim (Set.range (fun g : G3.{v} => coact g (dualOfR3.{u} s))) 2 := by
  letI : Group G3.{v} := gGroup
  letI : TopologicalSpace G3.{v} := gTop
  letI : ChartedSpace E3.{u} G3.{v} := gCharted
  let B : Set (V 2) := {p : V 2 | 0 < p 1}
  let ψ : V 2 → (E3.{u} →L[ℝ] ℝ) := fun p => dualOfR3.{u} ![p 0, p 1 * s 1, p 1 ^ 2 * s 2]
  have hB_open : IsOpen B := isOpen_lt continuous_const (continuous_apply 1)
  have hψ_cd : ContDiffOn ℝ ∞ ψ B := by
    apply ContDiff.contDiffOn
    apply dualOfR3_contDiff.comp
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact (contDiff_apply ℝ ℝ 1).mul contDiff_const
    · exact ((contDiff_apply ℝ ℝ 1).pow 2).mul contDiff_const
  have hψ_inj_deriv : ∀ p ∈ B, Function.Injective (fderiv ℝ ψ p) := by
    intro p _
    set L0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp eCLE.{u}.toContinuousLinearMap
    set L1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp eCLE.{u}.toContinuousLinearMap
    set L2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp eCLE.{u}.toContinuousLinearMap
    set P0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
    set P1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
    have hp0 : HasFDerivAt (fun q : V 2 => q 0) P0 p := hasFDerivAt_apply 0 p
    have hp1 : HasFDerivAt (fun q : V 2 => q 1) P1 p := hasFDerivAt_apply 1 p
    have hψ_eq : ψ = ((fun y : V 2 => y 0 • L0) + fun y : V 2 => (y 1 * s 1) • L1) +
        fun y : V 2 => (y 1 ^ 2 * s 2) • L2 := by
      funext q; dsimp [ψ]; rw [dualOfR3_eq_sum]; simp [L0, L1, L2]
    have hd : HasFDerivAt ψ
        (P0.smulRight L0 +
         (s 1 • P1).smulRight L1 +
         (s 2 • ((2 : ℕ) • p 1 ^ (2 - 1)) • P1).smulRight L2) p := by
      have hd0 := ((hp0.smul_const L0).add ((hp1.mul_const (s 1)).smul_const L1)).add
        (((hp1.pow 2).mul_const (s 2)).smul_const L2)
      rwa [← hψ_eq] at hd0
    rw [hd.fderiv]
    intro v₁ v₂ heq
    have hv : ∀ v : V 2,
        (P0.smulRight L0 +
         (s 1 • P1).smulRight L1 +
         (s 2 • ((2 : ℕ) • p 1 ^ (2 - 1)) • P1).smulRight L2) v =
        dualOfR3.{u} ![v 0, v 1 * s 1, 2 * p 1 * v 1 * s 2] := by
      intro v
      rw [dualOfR3_eq_sum]
      ext w
      simp [L0, L1, L2, P0, P1]
      ring
    rw [hv v₁, hv v₂] at heq
    have hR := dualOfR3.{u}.injective heq
    have h0 : v₁ 0 = v₂ 0 := congrFun hR 0
    have h1 : v₁ 1 * s 1 = v₂ 1 * s 1 := congrFun hR 1
    ext i; fin_cases i
    · exact h0
    · exact mul_right_cancel₀ hs1.ne' h1
  have hψ_emb : Topology.IsEmbedding (fun b : B => ψ b.1) := by
    let inv : (E3.{u} →L[ℝ] ℝ) → V 2 := fun a =>
      ![a (ULift.up ![1, 0, 0]), a (ULift.up ![0, 1, 0]) / s 1]
    have heval_cont : ∀ v : E3.{u}, Continuous (fun a : (E3.{u} →L[ℝ] ℝ) => a v) := fun v =>
      (LipschitzWith.of_dist_le_mul (K := ‖v‖₊) fun a b => by
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_apply]
        simpa [mul_comm] using (a - b).le_opNorm v).continuous
    have hinv_cont : Continuous inv := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · simpa [inv] using heval_cont (ULift.up ![1, 0, 0] : E3.{u})
      · simpa [inv] using (heval_cont (ULift.up ![0, 1, 0] : E3.{u})).div_const (s 1)
    have hleft : Function.LeftInverse (fun a => inv a) ψ := by
      intro p
      ext i; fin_cases i
      · simp [inv, ψ, dualOfR3_apply]
      · simp [inv, ψ, dualOfR3_apply]; field_simp [hs1.ne']
    have hψ_emb_all : Topology.IsEmbedding ψ :=
      hleft.isEmbedding hinv_cont (by
        apply dualOfR3_contDiff.continuous.comp
        rw [continuous_pi_iff]
        intro i; fin_cases i
        · exact continuous_apply 0
        · exact (continuous_apply 1).mul continuous_const
        · exact ((continuous_apply 1).pow 2).mul continuous_const)
    exact hψ_emb_all.comp Topology.IsEmbedding.subtypeVal
  have hψ_im : ψ '' B = Set.range (fun g : G3.{v} => coact g (dualOfR3.{u} s)) := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp1 : 0 < p 1 := hp
      let g : G3.{v} := r3ToG ![-Real.log (p 1), (p 0 - s 0) / (p 1 * s 1), 0]
      refine ⟨g, ?_⟩
      dsimp only
      rw [coact_formula.{u, v} g s]
      congr 1; ext i; fin_cases i
      · simp [g, gToR3, r3ToG, Real.exp_log hp1]
        field_simp [hp1.ne', hs1.ne']; ring
      · simp [g, gToR3, r3ToG, Real.exp_log hp1]
      · simp [g, gToR3, r3ToG]
        left
        rw [show (2 : ℝ) * Real.log (p 1) = ((2 : ℕ) : ℝ) * Real.log (p 1) by norm_num,
          Real.exp_nat_mul, Real.exp_log hp1]
    · rintro ⟨g, rfl⟩
      dsimp only
      rw [coact_formula.{u, v} g s]
      refine ⟨![s 0 + gToR3 g 1 * Real.exp (-gToR3 g 0) * s 1 +
                  2 * gToR3 g 2 * Real.exp (-2 * gToR3 g 0) * s 2,
                Real.exp (-gToR3 g 0)], Real.exp_pos _, ?_⟩
      dsimp [ψ]
      congr 1; ext i; fin_cases i
      · simp
      · simp
      · simp
        left
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
  rintro y ⟨g, rfl⟩
  have hmem : coact g (dualOfR3.{u} s) ∈ ψ '' B := by rw [hψ_im]; exact ⟨g, rfl⟩
  obtain ⟨t, htB, htEq⟩ := hmem
  refine ⟨ψ, t, ⟨B, Set.univ, hB_open, isOpen_univ, htB, Set.mem_univ _, hψ_cd,
    hψ_inj_deriv, hψ_emb, by rw [Set.inter_univ, hψ_im]⟩, htEq⟩

private lemma poly_continuous (f : (E3.{u} →L[ℝ] ℝ) → ℝ)
    (hf : f ∈ Algebra.adjoin ℝ (Set.range (fun v : E3.{u} => fun a : E3.{u} →L[ℝ] ℝ => a v))) :
    Continuous f := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨v, rfl⟩
    exact ContinuousLinearMap.apply ℝ ℝ v |>.continuous
  | algebraMap r =>
    exact continuous_const
  | add _ _ _ _ ih1 ih2 =>
    exact ih1.add ih2
  | mul _ _ _ _ ih1 ih2 =>
    exact ih1.mul ih2

end OMA.P_mo_241640

theorem OMA.solution : type_of% @OMA.S_mo_241640.main := by
  intro hall
  letI : Group OMA.P_mo_241640.G3 := OMA.P_mo_241640.gGroup
  letI : TopologicalSpace OMA.P_mo_241640.G3 := OMA.P_mo_241640.gTop
  haveI : T2Space OMA.P_mo_241640.G3 := OMA.P_mo_241640.gT2
  haveI : SecondCountableTopology OMA.P_mo_241640.G3 := OMA.P_mo_241640.gSecondCountable
  letI : ChartedSpace OMA.P_mo_241640.E3 OMA.P_mo_241640.G3 := OMA.P_mo_241640.gCharted
  haveI : IsManifold 𝓘(ℝ, OMA.P_mo_241640.E3) ∞ OMA.P_mo_241640.G3 := OMA.P_mo_241640.gIsManifold
  haveI : LieGroup 𝓘(ℝ, OMA.P_mo_241640.E3) ∞ OMA.P_mo_241640.G3 := OMA.P_mo_241640.gLieGroup
  let U : Set (OMA.P_mo_241640.E3 →L[ℝ] ℝ) :=
    {a | 0 < (OMA.P_mo_241640.dualOfR3.symm a) 1 ∧ 0 < (OMA.P_mo_241640.dualOfR3.symm a) 2}
  let z0 : OMA.P_mo_241640.E3 →L[ℝ] ℝ := OMA.P_mo_241640.dualOfR3 ![0, 1, 1]
  have hz0U : z0 ∈ U := by
    simp [U, z0]
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply 1).comp OMA.P_mo_241640.dualOfR3.symm.continuous)).inter
      (isOpen_lt continuous_const ((continuous_apply 2).comp OMA.P_mo_241640.dualOfR3.symm.continuous))
  have hB_open : IsOpen (OMA.P_mo_241640.dualOfR3 ⁻¹' U) :=
    hU_open.preimage OMA.P_mo_241640.dualOfR3.continuous
  have hpatch_U : ∀ y ∈ U, OMA.S_mo_241640.patch U OMA.P_mo_241640.dualOfR3
      (OMA.P_mo_241640.dualOfR3.symm y) := by
    intro y hy
    refine ⟨OMA.P_mo_241640.dualOfR3 ⁻¹' U, Set.univ, hB_open, isOpen_univ,
      by simpa using hy, Set.mem_univ _,
      OMA.P_mo_241640.dualOfR3_contDiff.contDiffOn,
      fun b _ => OMA.P_mo_241640.dualOfR3_fderiv_inj b,
      OMA.P_mo_241640.dualOfR3.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    rw [Set.inter_univ, Set.image_preimage_eq _ OMA.P_mo_241640.dualOfR3.surjective]
  have hemb_U : OMA.S_mo_241640.embeddedDim U 3 :=
    fun y hy => ⟨OMA.P_mo_241640.dualOfR3, OMA.P_mo_241640.dualOfR3.symm y, hpatch_U y hy, by simp⟩
  have hinv_U : ∀ (g : OMA.P_mo_241640.G3) a, a ∈ U → OMA.S_mo_241640.coact g a ∈ U := by
    intro g a ha
    have ha_eq : a = OMA.P_mo_241640.dualOfR3 (OMA.P_mo_241640.dualOfR3.symm a) := by simp
    rw [ha_eq, OMA.P_mo_241640.coact_formula]
    simp only [U, Set.mem_setOf_eq, ContinuousLinearEquiv.symm_apply_apply,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨mul_pos (Real.exp_pos _) ha.1, mul_pos (Real.exp_pos _) ha.2⟩
  have horb_dim : ∀ a ∈ U, OMA.S_mo_241640.orbitDim OMA.P_mo_241640.G3 a = 2 := by
    intro a ha
    have ha_eq : a = OMA.P_mo_241640.dualOfR3 (OMA.P_mo_241640.dualOfR3.symm a) := by simp
    rw [ha_eq]
    exact OMA.P_mo_241640.orbitDim_eq_two _ ha.1
  have horb_z0 : OMA.S_mo_241640.orbitDim OMA.P_mo_241640.G3 z0 = 2 := horb_dim z0 hz0U
  obtain ⟨F, hF_poly, hF_inv, hF_subm⟩ :=
    hall OMA.P_mo_241640.E3 OMA.P_mo_241640.G3 U 3 z0 hz0U hemb_U hinv_U
      (fun a ha => by rw [horb_dim a ha, horb_z0])
      (fun a ha _ => by
        rw [horb_dim a ha]
        have ha_eq : a = OMA.P_mo_241640.dualOfR3 (OMA.P_mo_241640.dualOfR3.symm a) := by simp
        rw [ha_eq]
        exact OMA.P_mo_241640.orbit_embeddedDim_two _ ha.1)
  have hdim_sub : 3 - OMA.S_mo_241640.orbitDim OMA.P_mo_241640.G3 z0 = 1 := by omega
  let i0 : Fin (3 - OMA.S_mo_241640.orbitDim OMA.P_mo_241640.G3 z0) := ⟨0, by omega⟩
  -- Every F i is constant on U (equal to F i 0)
  have hF_const : ∀ i, ∀ a ∈ U, F i a = F i 0 := by
    intro i a ha
    set s := OMA.P_mo_241640.dualOfR3.symm a
    have ha_eq : a = OMA.P_mo_241640.dualOfR3 s := by simp [s]
    have hs1 : 0 < s 1 := ha.1
    have hstep1 : ∀ t : ℝ, 0 < t → F i a = F i (OMA.P_mo_241640.dualOfR3 ![0, t * s 1, t ^ 2 * s 2]) := by
      intro t ht
      let g1 : OMA.P_mo_241640.G3 := OMA.P_mo_241640.r3ToG ![0, -s 0 / s 1, 0]
      have hg1 : OMA.S_mo_241640.coact g1 a = OMA.P_mo_241640.dualOfR3 ![0, s 1, s 2] := by
        rw [ha_eq, OMA.P_mo_241640.coact_formula]
        congr 1; ext j; fin_cases j
        · simp [g1, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG]
          field_simp [hs1.ne']; ring
        · simp [g1, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG]
        · simp [g1, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG]
      let g2 : OMA.P_mo_241640.G3 := OMA.P_mo_241640.r3ToG ![-Real.log t, 0, 0]
      have hg2 : OMA.S_mo_241640.coact g2 (OMA.S_mo_241640.coact g1 a) =
          OMA.P_mo_241640.dualOfR3 ![0, t * s 1, t ^ 2 * s 2] := by
        rw [hg1, OMA.P_mo_241640.coact_formula]
        congr 1; ext j; fin_cases j
        · simp [g2, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG]
        · simp [g2, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG, Real.exp_log ht]
        · simp [g2, OMA.P_mo_241640.gToR3, OMA.P_mo_241640.r3ToG]
          left
          rw [show (2 : ℝ) * Real.log t = ((2 : ℕ) : ℝ) * Real.log t by norm_num,
            Real.exp_nat_mul, Real.exp_log ht]
      rw [← hF_inv i g1 a ha, ← hF_inv i g2 (OMA.S_mo_241640.coact g1 a) (hinv_U g1 a ha), hg2]
    have hcont : Continuous (F i) := OMA.P_mo_241640.poly_continuous (F i) (hF_poly i)
    have htend_arg : Filter.Tendsto
        (fun n : ℕ => OMA.P_mo_241640.dualOfR3 ![0, (1 / ((n : ℝ) + 1)) * s 1, (1 / ((n : ℝ) + 1)) ^ 2 * s 2])
        Filter.atTop (nhds 0) := by
      have h0 : OMA.P_mo_241640.dualOfR3 ![0, 0, 0] = 0 := by
        have : (![0, 0, 0] : OMA.P_mo_241640.R3) = 0 := by ext j; fin_cases j <;> rfl
        rw [this, map_zero]
      rw [← h0]
      apply OMA.P_mo_241640.dualOfR3.continuous.tendsto _ |>.comp
      rw [tendsto_pi_nhds]
      intro j
      have h1n : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      fin_cases j
      · simpa using tendsto_const_nhds
      · simpa using h1n.mul_const (s 1)
      · simpa using (h1n.pow 2).mul_const (s 2)
    have htend_val : Filter.Tendsto
        (fun n : ℕ => F i (OMA.P_mo_241640.dualOfR3 ![0, (1 / ((n : ℝ) + 1)) * s 1, (1 / ((n : ℝ) + 1)) ^ 2 * s 2]))
        Filter.atTop (nhds (F i 0)) := (hcont.tendsto 0).comp htend_arg
    have hconst_seq : Filter.Tendsto
        (fun n : ℕ => F i (OMA.P_mo_241640.dualOfR3 ![0, (1 / ((n : ℝ) + 1)) * s 1, (1 / ((n : ℝ) + 1)) ^ 2 * s 2]))
        Filter.atTop (nhds (F i a)) := by
      have heq : (fun n : ℕ => F i (OMA.P_mo_241640.dualOfR3
            ![0, (1 / ((n : ℝ) + 1)) * s 1, (1 / ((n : ℝ) + 1)) ^ 2 * s 2])) = fun _ => F i a := by
        ext n
        exact (hstep1 (1 / ((n : ℝ) + 1)) (by positivity)).symm
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst_seq htend_val
  have hsurj := hF_subm OMA.P_mo_241640.dualOfR3 (OMA.P_mo_241640.dualOfR3.symm z0)
    (hpatch_U z0 hz0U) (by simp)
  have hzero_deriv : fderiv ℝ (fun s : OMA.S_mo_241640.V 3 => fun i => F i (OMA.P_mo_241640.dualOfR3 s))
      (OMA.P_mo_241640.dualOfR3.symm z0) = 0 := by
    have hev : (fun s : OMA.S_mo_241640.V 3 => fun i => F i (OMA.P_mo_241640.dualOfR3 s)) =ᶠ[nhds (OMA.P_mo_241640.dualOfR3.symm z0)]
        (fun _ => fun i => F i 0) := by
      filter_upwards [hB_open.mem_nhds (by simpa using hz0U)] with s hs
      ext i
      exact hF_const i (OMA.P_mo_241640.dualOfR3 s) hs
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  rw [hzero_deriv] at hsurj
  obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
  have h01 : (0 : ℝ) = 1 := congrFun hv i0
  exact zero_ne_one h01
