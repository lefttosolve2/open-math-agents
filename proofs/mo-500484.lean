import OMAStatements.S_mo_500484
import Mathlib

/-!
# Proof of MO 500484: Explicit homotopy equivalence BDiff(ℝ^d) → BGL(d)

Source: https://mathoverflow.net/questions/500484

We construct an explicit recursive basepoint map `basepoint n t g ∈ ℝ^d` on every simplex
`(t, g) ∈ Δ^n × Diff(ℝ^d)^n` satisfying the exact universal monotone-map compatibility identity
`basepoint m t (α^* g) = (prefixProd g (α 0)) (basepoint n (α_* t) g)`. Evaluating the Fréchet
derivative `D(g_k)` along the resulting compatible orbit `pt t g k` defines an explicit continuous
map `f : ‖BDiff(ℝ^d)‖ → ‖BGL(d)‖` (and `f : |BDiff(ℝ^d)| → |BGL(d)|`) with `f ∘ ι = id` strictly
on the nose. Concatenating the translation-conjugation homotopy `T_{-u x_{k+1}} ∘ g_k ∘ T_{u x_k}`
and the Alexander rescaling homotopy `v ↦ s⁻¹ (g_k(x_k + s v) - g_k(x_k))` yields an explicit
homotopy `ι ∘ f ≃ id` on both the fat and thin geometric realizations.
-/

open scoped unitInterval Topology

/-! ### Proof Implementation -/

namespace OMA.MO500484Proof

open OMA.S_mo_500484

private lemma top_ne_zero_withTop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

/-! #### Section 1: Finite-dimensional multilinear continuity & topological groups -/

private noncomputable def coordProd (d m : ℕ) (idx : Fin m → Fin d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (idx j))

private lemma coordProd_apply (d m : ℕ) (idx : Fin m → Fin d) (v : Fin m → Euc d) :
    coordProd d m idx v = ∏ j : Fin m, v j (idx j) := by
  simp [coordProd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]

private lemma cmm_eq_sum_basis (d m : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) (Euc d)) :
    L = ∑ idx : Fin m → Fin d,
      (coordProd d m idx).smulRight (L (fun j => Pi.single (idx j) (1 : ℝ))) := by
  ext v
  have hv : v = fun j => ∑ i : Fin d, (v j i) • (Pi.single i (1 : ℝ) : Euc d) := by
    funext j i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [L.map_sum_finset]
  simp only [sum_apply, ContinuousMultilinearMap.smulRight_apply,
    coordProd_apply, L.map_smul_univ]
  rfl

private lemma continuous_cmm_of_eval_basis {Z : Type*} [TopologicalSpace Z] {d m : ℕ}
    {h : Z → ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) (Euc d)}
    (hh : ∀ idx : Fin m → Fin d,
      Continuous (fun z => h z (fun j => Pi.single (idx j) (1 : ℝ)))) :
    Continuous h := by
  have heq : h = fun z => ∑ idx : Fin m → Fin d,
      ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Euc d) (Euc d)
        (coordProd d m idx) (h z (fun j => Pi.single (idx j) (1 : ℝ))) := by
    funext z
    simpa [ContinuousMultilinearMap.smulRightL] using cmm_eq_sum_basis d m (h z)
  rw [heq]
  refine continuous_finsetSum _ fun idx _ => ?_
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Euc d) (Euc d)
    (coordProd d m idx)).continuous).comp (hh idx)

private lemma continuous_cmm_eval {Z : Type*} [TopologicalSpace Z] {d m : ℕ}
    {L : Z → ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) (Euc d)}
    {v : Z → Fin m → Euc d} (hL : Continuous L) (hv : ∀ j, Continuous (fun z => v z j)) :
    Continuous (fun z => L z (v z)) := by
  have heq : (fun z => L z (v z)) = fun z =>
      ∑ idx : Fin m → Fin d,
        (∏ j : Fin m, v z j (idx j)) • L z (fun j => Pi.single (idx j) (1 : ℝ)) := by
    funext z
    conv_lhs => rw [cmm_eq_sum_basis d m (L z)]
    simp [ContinuousMultilinearMap.smulRight_apply, coordProd_apply]
  rw [heq]
  refine continuous_finsetSum _ fun idx _ => ?_
  have h1 : Continuous (fun z => ∏ j : Fin m, v z j (idx j)) :=
    continuous_finsetProd _ fun j _ => (continuous_apply (idx j)).comp (hv j)
  have h2 : Continuous (fun z => L z (fun j => Pi.single (idx j) (1 : ℝ))) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Euc d) (Euc d)
      (fun j => Pi.single (idx j) (1 : ℝ))).continuous.comp hL
  exact h1.smul h2

private lemma continuous_clm_comp {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    {A B : Z → Euc d →L[ℝ] Euc d} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun z => (A z).comp (B z)) := by
  exact ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).isBoundedBilinearMap.continuous).comp
    (hA.prodMk hB)

private lemma isTopologicalGroup_GLR (d : ℕ) : IsTopologicalGroup (GLR d) := by
  have hdom : Continuous (fun A : GLR d =>
      (A.equiv.toContinuousLinearMap, A.equiv.symm.toContinuousLinearMap)) :=
    continuous_induced_dom
  have h1 : Continuous (fun A : GLR d => A.equiv.toContinuousLinearMap) :=
    continuous_fst.comp hdom
  have h2 : Continuous (fun A : GLR d => A.equiv.symm.toContinuousLinearMap) :=
    continuous_snd.comp hdom
  refine
    { continuous_mul := ?_
      continuous_inv := ?_ }
  · rw [continuous_induced_rng]
    change Continuous (fun p : GLR d × GLR d =>
      ((p.1.equiv.toContinuousLinearMap).comp p.2.equiv.toContinuousLinearMap,
       (p.2.equiv.symm.toContinuousLinearMap).comp p.1.equiv.symm.toContinuousLinearMap))
    exact (continuous_clm_comp (h1.comp continuous_fst) (h1.comp continuous_snd)).prodMk
      (continuous_clm_comp (h2.comp continuous_snd) (h2.comp continuous_fst))
  · rw [continuous_induced_rng]
    change Continuous (fun A : GLR d =>
      (A.equiv.symm.toContinuousLinearMap, A.equiv.toContinuousLinearMap))
    exact h2.prodMk h1

private lemma continuous_jetMap (d m : ℕ) : Continuous (jetMap d m) :=
  continuous_iff_le_induced.mpr
    (iInf_le (fun k => TopologicalSpace.induced (jetMap d k) inferInstance) m)

private lemma continuous_iteratedFDeriv_toFun (d m : ℕ) :
    Continuous (fun p : Diff d × Euc d => iteratedFDeriv ℝ m p.1.1 p.2) :=
  ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun f : Diff d => (jetMap d m f).1, continuous_fst.comp (continuous_jetMap d m)⟩

private lemma continuous_iteratedFDeriv_invFun (d m : ℕ) :
    Continuous (fun p : Diff d × Euc d => iteratedFDeriv ℝ m p.1.1.symm p.2) :=
  ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun f : Diff d => (jetMap d m f).2, continuous_snd.comp (continuous_jetMap d m)⟩

private lemma continuous_eval_diff (d : ℕ) :
    Continuous (fun p : Diff d × Euc d => p.1.1 p.2) := by
  have h := (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).continuous.comp
    (continuous_iteratedFDeriv_toFun d 0)
  have heq : (fun p : Diff d × Euc d => p.1.1 p.2) =
      fun p => continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)
        (iteratedFDeriv ℝ 0 p.1.1 p.2) := by
    funext p; simp
  rw [heq]
  exact h

private lemma continuous_eval_diff_symm (d : ℕ) :
    Continuous (fun p : Diff d × Euc d => p.1.1.symm p.2) := by
  have h := (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).continuous.comp
    (continuous_iteratedFDeriv_invFun d 0)
  have heq : (fun p : Diff d × Euc d => p.1.1.symm p.2) =
      fun p => continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)
        (iteratedFDeriv ℝ 0 p.1.1.symm p.2) := by
    funext p; simp
  rw [heq]
  exact h

private lemma continuous_fderiv_diff (d : ℕ) :
    Continuous (fun p : Diff d × Euc d => fderiv ℝ p.1.1 p.2) := by
  have h := (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).continuous.comp
    (continuous_iteratedFDeriv_toFun d 1)
  have heq : (fun p : Diff d × Euc d => fderiv ℝ p.1.1 p.2) =
      fun p : Diff d × Euc d =>
        continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d) (iteratedFDeriv ℝ 1 p.1.1 p.2) := by
    funext p
    ext v
    simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rw [heq]
  exact h

private lemma continuous_fderiv_diff_symm (d : ℕ) :
    Continuous (fun p : Diff d × Euc d => fderiv ℝ p.1.1.symm p.2) := by
  have h := (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).continuous.comp
    (continuous_iteratedFDeriv_invFun d 1)
  have heq : (fun p : Diff d × Euc d => fderiv ℝ p.1.1.symm p.2) =
      fun p : Diff d × Euc d =>
        continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d) (iteratedFDeriv ℝ 1 p.1.1.symm p.2) := by
    funext p
    ext v
    simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rw [heq]
  exact h

private lemma continuous_to_Diff {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    {F : Z → Diff d}
    (h1 : ∀ m : ℕ, Continuous (fun p : Z × Euc d => iteratedFDeriv ℝ m (F p.1).1 p.2))
    (h2 : ∀ m : ℕ, Continuous (fun p : Z × Euc d => iteratedFDeriv ℝ m (F p.1).1.symm p.2)) :
    Continuous F := by
  rw [continuous_iInf_rng]
  intro m
  rw [continuous_induced_rng]
  refine Continuous.prodMk ?_ ?_
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (h1 m)
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (h2 m)

private lemma iteratedFDeriv_comp_eq_taylorComp {d : ℕ} (g f : Diff d) (m : ℕ) (x : Euc d) :
    iteratedFDeriv ℝ m (g.1 ∘ f.1) x =
      ((ftaylorSeries ℝ g.1 (f.1 x)).taylorComp (ftaylorSeries ℝ f.1 x)) m := by
  have hg := g.2.1.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ
  have hf := f.2.1.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ
  have hcomp := hg.comp hf (Set.mapsTo_univ _ _)
  have hup := hasFTaylorSeriesUpToOn_univ_iff.mp hcomp
  exact (hup.eq_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top) x).symm

private lemma continuous_iteratedFDeriv_comp_toFun (d m : ℕ) :
    Continuous (fun p : (Diff d × Diff d) × Euc d =>
      iteratedFDeriv ℝ m (p.1.1 * p.1.2).1 p.2) := by
  refine continuous_cmm_of_eval_basis fun idx => ?_
  have heq : (fun p : (Diff d × Diff d) × Euc d =>
      iteratedFDeriv ℝ m (p.1.1 * p.1.2).1 p.2 (fun j => Pi.single (idx j) (1 : ℝ))) =
      fun p : (Diff d × Diff d) × Euc d =>
        ∑ c : OrderedFinpartition m,
          (iteratedFDeriv ℝ c.length p.1.1.1 (p.1.2.1 p.2))
            (c.applyOrderedFinpartition
              (fun i => iteratedFDeriv ℝ (c.partSize i) p.1.2.1 p.2)
              (fun j => Pi.single (idx j) (1 : ℝ))) := by
    funext p
    change iteratedFDeriv ℝ m (p.1.1.1 ∘ p.1.2.1) p.2 _ = _
    rw [iteratedFDeriv_comp_eq_taylorComp p.1.1 p.1.2 m p.2]
    simp [FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  rw [heq]
  refine continuous_finsetSum _ fun c _ => ?_
  refine continuous_cmm_eval ?_ fun i => ?_
  · exact (continuous_iteratedFDeriv_toFun d c.length).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_eval_diff d).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · change Continuous (fun p : (Diff d × Diff d) × Euc d =>
      (iteratedFDeriv ℝ (c.partSize i) p.1.2.1 p.2)
        (fun j => Pi.single (idx (c.emb i j)) (1 : ℝ)))
    exact continuous_cmm_eval
      ((continuous_iteratedFDeriv_toFun d (c.partSize i)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      fun _ => continuous_const

private lemma isTopologicalGroup_Diff (d : ℕ) : IsTopologicalGroup (Diff d) := by
  have hinv : Continuous (fun f : Diff d => f⁻¹) := by
    refine continuous_to_Diff ?_ ?_
    · intro m; exact continuous_iteratedFDeriv_invFun d m
    · intro m; exact continuous_iteratedFDeriv_toFun d m
  refine
    { continuous_mul := ?_
      continuous_inv := hinv }
  refine continuous_to_Diff ?_ ?_
  · intro m; exact continuous_iteratedFDeriv_comp_toFun d m
  · intro m
    have heq : (fun p : (Diff d × Diff d) × Euc d =>
        iteratedFDeriv ℝ m (p.1.1 * p.1.2).1.symm p.2) =
        fun p : (Diff d × Diff d) × Euc d =>
          iteratedFDeriv ℝ m (p.1.2⁻¹ * p.1.1⁻¹).1 p.2 := by
      funext p; rfl
    rw [heq]
    exact (continuous_iteratedFDeriv_comp_toFun d m).comp
      ((((hinv.comp continuous_snd).prodMk (hinv.comp continuous_fst)).comp
        continuous_fst).prodMk continuous_snd)

/-! #### Section 2: Derivative map, inclusion, translation conjugation, and Alexander rescaling -/

private lemma iteratedFDeriv_clm_eq_zero {d : ℕ} (L : Euc d →L[ℝ] Euc d) (k : ℕ) (x : Euc d) :
    iteratedFDeriv ℝ (k + 2) L x = 0 := by
  induction k generalizing x with
  | zero =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      have h1 : iteratedFDeriv ℝ 1 L = fun _ =>
          (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).symm L := by
        funext y
        apply (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).injective
        ext v
        simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, L.fderiv]
      rw [h1, Function.comp_apply, fderiv_const_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Euc d) (Euc d)).symm.map_zero
  | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      have h0 : iteratedFDeriv ℝ (k + 2) L = fun _ => 0 := funext ih
      rw [h0, Function.comp_apply, fderiv_const_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 3) => Euc d) (Euc d)).symm.map_zero

private lemma continuous_inclGLR (d : ℕ) : Continuous (inclGLR d) := by
  have hdom : Continuous (fun A : GLR d =>
      (A.equiv.toContinuousLinearMap, A.equiv.symm.toContinuousLinearMap)) :=
    continuous_induced_dom
  have h1 : Continuous (fun A : GLR d => A.equiv.toContinuousLinearMap) :=
    continuous_fst.comp hdom
  have h2 : Continuous (fun A : GLR d => A.equiv.symm.toContinuousLinearMap) :=
    continuous_snd.comp hdom
  refine continuous_to_Diff ?_ ?_
  · intro m
    match m with
    | 0 =>
        have heq : (fun p : GLR d × Euc d => iteratedFDeriv ℝ 0 (inclGLR d p.1).1 p.2) =
            fun p => (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm
              (p.1.equiv.toContinuousLinearMap p.2) := by
          funext p; simp [iteratedFDeriv_zero_eq_comp, inclGLR]
        rw [heq]
        exact (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm.continuous.comp
          ((h1.comp continuous_fst).clm_apply continuous_snd)
    | 1 =>
        have heq : (fun p : GLR d × Euc d => iteratedFDeriv ℝ 1 (inclGLR d p.1).1 p.2) =
            fun p => (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).symm
              p.1.equiv.toContinuousLinearMap := by
          funext p
          apply (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).injective
          apply ContinuousLinearMap.ext; intro v
          rw [LinearIsometryEquiv.apply_symm_apply, continuousMultilinearCurryFin1_apply,
            iteratedFDeriv_one_apply]
          change (fderiv ℝ (p.1.equiv.toContinuousLinearMap : Euc d → Euc d) p.2) v =
            p.1.equiv.toContinuousLinearMap v
          rw [p.1.equiv.toContinuousLinearMap.fderiv]
        rw [heq]
        exact (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).symm.continuous.comp
          (h1.comp continuous_fst)
    | k + 2 =>
        have heq : (fun p : GLR d × Euc d =>
            iteratedFDeriv ℝ (k + 2) (inclGLR d p.1).1 p.2) = fun _ => 0 := by
          funext p
          exact iteratedFDeriv_clm_eq_zero p.1.equiv.toContinuousLinearMap k p.2
        rw [heq]
        exact continuous_const
  · intro m
    match m with
    | 0 =>
        have heq : (fun p : GLR d × Euc d => iteratedFDeriv ℝ 0 (inclGLR d p.1).1.symm p.2) =
            fun p => (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm
              (p.1.equiv.symm.toContinuousLinearMap p.2) := by
          funext p; simp [iteratedFDeriv_zero_eq_comp, inclGLR]
        rw [heq]
        exact (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm.continuous.comp
          ((h2.comp continuous_fst).clm_apply continuous_snd)
    | 1 =>
        have heq : (fun p : GLR d × Euc d => iteratedFDeriv ℝ 1 (inclGLR d p.1).1.symm p.2) =
            fun p => (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).symm
              p.1.equiv.symm.toContinuousLinearMap := by
          funext p
          apply (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).injective
          apply ContinuousLinearMap.ext; intro v
          rw [LinearIsometryEquiv.apply_symm_apply, continuousMultilinearCurryFin1_apply,
            iteratedFDeriv_one_apply]
          change (fderiv ℝ (p.1.equiv.symm.toContinuousLinearMap : Euc d → Euc d) p.2) v =
            p.1.equiv.symm.toContinuousLinearMap v
          rw [p.1.equiv.symm.toContinuousLinearMap.fderiv]
        rw [heq]
        exact (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).symm.continuous.comp
          (h2.comp continuous_fst)
    | k + 2 =>
        have heq : (fun p : GLR d × Euc d =>
            iteratedFDeriv ℝ (k + 2) (inclGLR d p.1).1.symm p.2) = fun _ => 0 := by
          funext p
          exact iteratedFDeriv_clm_eq_zero p.1.equiv.symm.toContinuousLinearMap k p.2
        rw [heq]
        exact continuous_const

private lemma inclGLR_one (d : ℕ) : inclGLR d 1 = 1 :=
  Subtype.ext (Equiv.ext fun _ => rfl)

private lemma inclGLR_mul (d : ℕ) (A B : GLR d) :
    inclGLR d (A * B) = inclGLR d A * inclGLR d B :=
  Subtype.ext (Equiv.ext fun _ => rfl)

private lemma inclGLR_inv (d : ℕ) (A : GLR d) :
    inclGLR d A⁻¹ = (inclGLR d A)⁻¹ :=
  Subtype.ext (Equiv.ext fun _ => rfl)

private noncomputable def diffDeriv {d : ℕ} (f : Diff d) (x : Euc d) : GLR d :=
  ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap
       (fderiv ℝ f.1 x).toLinearMap
       (fderiv ℝ f.1.symm (f.1 x)).toLinearMap
       (by
         apply LinearMap.ext; intro v
         have hc := fderiv_comp (f.1 x)
           (f.2.1.differentiable top_ne_zero_withTop (f.1.symm (f.1 x)))
           (f.2.2.differentiable top_ne_zero_withTop (f.1 x))
         have hid : (f.1 ∘ f.1.symm : Euc d → Euc d) = id := by
           funext y; exact f.1.apply_symm_apply y
         rw [hid, f.1.symm_apply_apply, fderiv_id] at hc
         have hv := congrArg (fun L : Euc d →L[ℝ] Euc d => L v) hc.symm
         simpa using hv)
       (by
         apply LinearMap.ext; intro v
         have hc := fderiv_comp x
           (f.2.2.differentiable top_ne_zero_withTop (f.1 x))
           (f.2.1.differentiable top_ne_zero_withTop x)
         have hid : (f.1.symm ∘ f.1 : Euc d → Euc d) = id := by
           funext y; exact f.1.symm_apply_apply y
         rw [hid, fderiv_id] at hc
         have hv := congrArg (fun L : Euc d →L[ℝ] Euc d => L v) hc.symm
         simpa using hv)
     continuous_toFun := (fderiv ℝ f.1 x).continuous
     continuous_invFun := (fderiv ℝ f.1.symm (f.1 x)).continuous }⟩

private lemma diffDeriv_toCLM {d : ℕ} (f : Diff d) (x : Euc d) :
    (diffDeriv f x).equiv.toContinuousLinearMap = fderiv ℝ f.1 x := by
  apply ContinuousLinearMap.ext; intro v; rfl

private lemma diffDeriv_symm_toCLM {d : ℕ} (f : Diff d) (x : Euc d) :
    (diffDeriv f x).equiv.symm.toContinuousLinearMap = fderiv ℝ f.1.symm (f.1 x) := by
  apply ContinuousLinearMap.ext; intro v; rfl

private lemma continuous_diffDeriv (d : ℕ) :
    Continuous (fun p : Diff d × Euc d => diffDeriv p.1 p.2) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk ?_ ?_
  · have heq : (fun p : Diff d × Euc d => (diffDeriv p.1 p.2).equiv.toContinuousLinearMap) =
        fun p => fderiv ℝ p.1.1 p.2 := funext fun p => diffDeriv_toCLM p.1 p.2
    rw [heq]
    exact continuous_fderiv_diff d
  · have heq : (fun p : Diff d × Euc d => (diffDeriv p.1 p.2).equiv.symm.toContinuousLinearMap) =
        fun p => fderiv ℝ p.1.1.symm (p.1.1 p.2) := funext fun p => diffDeriv_symm_toCLM p.1 p.2
    rw [heq]
    exact (continuous_fderiv_diff_symm d).comp
      (continuous_fst.prodMk (continuous_eval_diff d))

private lemma diffDeriv_one {d : ℕ} (x : Euc d) : diffDeriv (1 : Diff d) x = 1 := by
  apply congrArg GLR.mk
  apply ContinuousLinearEquiv.ext; funext v
  change fderiv ℝ (id : Euc d → Euc d) x v = v
  simp [fderiv_id]

private lemma diffDeriv_mul {d : ℕ} (g f : Diff d) (x : Euc d) :
    diffDeriv (g * f) x = diffDeriv g (f.1 x) * diffDeriv f x := by
  apply congrArg GLR.mk
  apply ContinuousLinearEquiv.ext; funext v
  change fderiv ℝ (g.1 ∘ f.1) x v = fderiv ℝ g.1 (f.1 x) (fderiv ℝ f.1 x v)
  rw [fderiv_comp x (g.2.1.differentiable top_ne_zero_withTop (f.1 x))
    (f.2.1.differentiable top_ne_zero_withTop x)]
  rfl

private lemma diffDeriv_inclGLR {d : ℕ} (A : GLR d) (x : Euc d) :
    diffDeriv (inclGLR d A) x = A := by
  apply congrArg GLR.mk
  apply ContinuousLinearEquiv.ext; funext v
  change fderiv ℝ (A.equiv.toContinuousLinearMap : Euc d → Euc d) x v =
    A.equiv.toContinuousLinearMap v
  rw [A.equiv.toContinuousLinearMap.fderiv]

private lemma fderiv_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {s : ℝ}
    (hf : DifferentiableAt ℝ f (x + s • v)) :
    fderiv ℝ (fun u => f (x + s • u)) v = s • fderiv ℝ f (x + s • v) := by
  have haff : HasFDerivAt (fun u : E => x + s • u) (s • ContinuousLinearMap.id ℝ E) v := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) x v).add ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul s)
    rw [zero_add] at h1
    exact h1
  have hcomp : HasFDerivAt (fun u : E => f (x + s • u))
      ((fderiv ℝ f (x + s • v)).comp (s • ContinuousLinearMap.id ℝ E)) v :=
    hf.hasFDerivAt.comp v haff
  rw [hcomp.fderiv]
  apply ContinuousLinearMap.ext; intro w
  simp

private lemma iteratedFDeriv_affine_scale {d : ℕ} {f : Euc d → Euc d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c s : ℝ) (x y : Euc d) :
    ∀ m : ℕ, 1 ≤ m → ∀ v : Euc d,
      iteratedFDeriv ℝ m (fun u => c • (f (x + s • u) - y)) v =
        (c * s ^ m) • iteratedFDeriv ℝ m f (x + s • v) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      intro v
      cases k with
      | zero =>
          apply (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).injective
          apply ContinuousLinearMap.ext; intro w
          have hd1 : DifferentiableAt ℝ (fun u => f (x + s • u) - y) v := by
            refine DifferentiableAt.sub ?_ (differentiableAt_const y)
            exact (hf.differentiable top_ne_zero_withTop (x + s • v)).comp v
              ((differentiableAt_const x).add ((differentiableAt_id).const_smul s))
          have h1 : fderiv ℝ (fun u => c • (f (x + s • u) - y)) v =
              c • fderiv ℝ (fun u => f (x + s • u) - y) v :=
            fderiv_const_smul hd1 c
          have h2 : fderiv ℝ (fun u => f (x + s • u) - y) v =
              fderiv ℝ (fun u => f (x + s • u)) v := by
            have : (fun u => f (x + s • u) - y) = fun u => f (x + s • u) + (-y) := by
              funext u; abel
            rw [this, fderiv_add_const]
          have h3 : fderiv ℝ (fun u => f (x + s • u)) v =
              s • fderiv ℝ f (x + s • v) :=
            fderiv_comp_add_smul (hf.differentiable top_ne_zero_withTop (x + s • v))
          change (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)
            (iteratedFDeriv ℝ 1 (fun u => c • (f (x + s • u) - y)) v)) w =
            (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)
              ((c * s ^ 1) • iteratedFDeriv ℝ 1 f (x + s • v))) w
          simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
            smul_apply, pow_one]
          rw [h1, h2, h3, smul_smul]
          simp [smul_apply]
      | succ k' =>
          rw [iteratedFDeriv_succ_eq_comp_left]
          have hfun : iteratedFDeriv ℝ (k' + 1) (fun u => c • (f (x + s • u) - y)) =
              (c * s ^ (k' + 1)) • (fun u => iteratedFDeriv ℝ (k' + 1) f (x + s • u)) :=
            funext (ih (Nat.succ_pos k'))
          rw [Function.comp_apply, hfun]
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (k' + 1) f) :=
            hf.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
          have hd : DifferentiableAt ℝ (fun u => iteratedFDeriv ℝ (k' + 1) f (x + s • u)) v :=
            (hcd.differentiable top_ne_zero_withTop (x + s • v)).comp v
              ((differentiableAt_const x).add ((differentiableAt_id).const_smul s))
          rw [fderiv_const_smul hd (c * s ^ (k' + 1))]
          have h3 : fderiv ℝ (fun u => iteratedFDeriv ℝ (k' + 1) f (x + s • u)) v =
              s • fderiv ℝ (iteratedFDeriv ℝ (k' + 1) f) (x + s • v) :=
            fderiv_comp_add_smul (hcd.differentiable top_ne_zero_withTop (x + s • v))
          rw [h3, smul_smul, map_smul, fderiv_iteratedFDeriv]
          simp [pow_succ, mul_comm, mul_left_comm]

private def conjTrans {d : ℕ} (y x : Euc d) (f : Diff d) : Diff d :=
  ⟨{ toFun := fun v => f.1 (x + v) - y
     invFun := fun w => f.1.symm (y + w) - x
     left_inv := fun v => by simp
     right_inv := fun w => by simp },
   (f.2.1.comp (contDiff_const.add contDiff_id)).sub contDiff_const,
   (f.2.2.comp (contDiff_const.add contDiff_id)).sub contDiff_const⟩

private lemma conjTrans_one {d : ℕ} (x : Euc d) : conjTrans x x (1 : Diff d) = 1 :=
  Subtype.ext (Equiv.ext fun v => by change (x + v) - x = v; abel)

private lemma conjTrans_mul {d : ℕ} (z y x : Euc d) (g f : Diff d) :
    conjTrans z y g * conjTrans y x f = conjTrans z x (g * f) :=
  Subtype.ext (Equiv.ext fun v => by
    change g.1 (y + (f.1 (x + v) - y)) - z = g.1 (f.1 (x + v)) - z
    simp)

private lemma conjTrans_zero {d : ℕ} (f : Diff d) : conjTrans 0 0 f = f :=
  Subtype.ext (Equiv.ext fun v => by simp [conjTrans])

private lemma continuous_conjTrans (d : ℕ) :
    Continuous (fun p : (Euc d × Euc d) × Diff d => conjTrans p.1.1 p.1.2 p.2) := by
  refine continuous_to_Diff ?_ ?_
  · intro m
    cases m with
    | zero =>
        have heq : (fun p : ((Euc d × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ 0 (conjTrans p.1.1.1 p.1.1.2 p.1.2).1 p.2) =
            fun p => (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm
              (p.1.2.1 (p.1.1.2 + p.2) - p.1.1.1) := by
          funext p; simp [iteratedFDeriv_zero_eq_comp, conjTrans]
        rw [heq]
        refine (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm.continuous.comp ?_
        refine Continuous.sub ?_ (continuous_fst.comp (continuous_fst.comp continuous_fst))
        exact (continuous_eval_diff d).comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_snd.comp (continuous_fst.comp continuous_fst)).add continuous_snd))
    | succ k =>
        have heq : (fun p : ((Euc d × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ (k + 1) (conjTrans p.1.1.1 p.1.1.2 p.1.2).1 p.2) =
            fun p => iteratedFDeriv ℝ (k + 1) p.1.2.1 (p.1.1.2 + p.2) := by
          funext p
          have h := iteratedFDeriv_affine_scale p.1.2.2.1 1 1 p.1.1.2 p.1.1.1 (k + 1)
            (Nat.succ_pos k) p.2
          simpa [conjTrans] using h
        rw [heq]
        exact (continuous_iteratedFDeriv_toFun d (k + 1)).comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_snd.comp (continuous_fst.comp continuous_fst)).add continuous_snd))
  · intro m
    cases m with
    | zero =>
        have heq : (fun p : ((Euc d × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ 0 (conjTrans p.1.1.1 p.1.1.2 p.1.2).1.symm p.2) =
            fun p => (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm
              (p.1.2.1.symm (p.1.1.1 + p.2) - p.1.1.2) := by
          funext p; simp [iteratedFDeriv_zero_eq_comp, conjTrans]
        rw [heq]
        refine (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm.continuous.comp ?_
        refine Continuous.sub ?_ (continuous_snd.comp (continuous_fst.comp continuous_fst))
        exact (continuous_eval_diff_symm d).comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp (continuous_fst.comp continuous_fst)).add continuous_snd))
    | succ k =>
        have heq : (fun p : ((Euc d × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ (k + 1) (conjTrans p.1.1.1 p.1.1.2 p.1.2).1.symm p.2) =
            fun p => iteratedFDeriv ℝ (k + 1) p.1.2.1.symm (p.1.1.1 + p.2) := by
          funext p
          have h := iteratedFDeriv_affine_scale p.1.2.2.2 1 1 p.1.1.1 p.1.1.2 (k + 1)
            (Nat.succ_pos k) p.2
          simpa [conjTrans] using h
        rw [heq]
        exact (continuous_iteratedFDeriv_invFun d (k + 1)).comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp (continuous_fst.comp continuous_fst)).add continuous_snd))

private noncomputable def rescale {d : ℕ} (s : I) (x : Euc d) (f : Diff d) : Diff d :=
  if hs : (s : ℝ) = 0 then
    inclGLR d (diffDeriv f x)
  else
    ⟨{ toFun := fun v => (s : ℝ)⁻¹ • (f.1 (x + (s : ℝ) • v) - f.1 x)
       invFun := fun w => (s : ℝ)⁻¹ • (f.1.symm (f.1 x + (s : ℝ) • w) - x)
       left_inv := fun v => by
         simp [smul_smul, mul_inv_cancel₀ hs, inv_mul_cancel₀ hs]
       right_inv := fun w => by
         simp [smul_smul, mul_inv_cancel₀ hs, inv_mul_cancel₀ hs] },
     show ContDiff ℝ (⊤ : ℕ∞) (fun v => (s : ℝ)⁻¹ • (f.1 (x + (s : ℝ) • v) - f.1 x)) from
       ((f.2.1.comp (contDiff_const.add (contDiff_id.const_smul (s : ℝ)))).sub
         contDiff_const).const_smul (s : ℝ)⁻¹,
     show ContDiff ℝ (⊤ : ℕ∞) (fun w => (s : ℝ)⁻¹ • (f.1.symm (f.1 x + (s : ℝ) • w) - x)) from
       ((f.2.2.comp (contDiff_const.add (contDiff_id.const_smul (s : ℝ)))).sub
         contDiff_const).const_smul (s : ℝ)⁻¹⟩

private lemma rescale_zero {d : ℕ} (x : Euc d) (f : Diff d) :
    rescale (0 : I) x f = inclGLR d (diffDeriv f x) := by
  simp [rescale]

private lemma rescale_one {d : ℕ} (x : Euc d) (f : Diff d) :
    rescale (1 : I) x f = conjTrans (f.1 x) x f := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  simp [rescale, conjTrans]

private lemma rescale_self_one {d : ℕ} (s : I) (x : Euc d) :
    rescale s x (1 : Diff d) = 1 := by
  by_cases hs : (s : ℝ) = 0
  · simp [rescale, hs, diffDeriv_one, inclGLR_one]
  · apply Subtype.ext
    apply Equiv.ext
    intro v
    simp only [rescale, dif_neg hs]
    change (s : ℝ)⁻¹ • ((x + (s : ℝ) • v) - x) = v
    simp [smul_smul, inv_mul_cancel₀ hs]

private lemma rescale_mul {d : ℕ} (s : I) (x : Euc d) (g f : Diff d) :
    rescale s (f.1 x) g * rescale s x f = rescale s x (g * f) := by
  by_cases hs : (s : ℝ) = 0
  · simp [rescale, hs, diffDeriv_mul, inclGLR_mul]
  · apply Subtype.ext
    apply Equiv.ext
    intro v
    simp only [rescale, dif_neg hs]
    change (s : ℝ)⁻¹ • (g.1 (f.1 x + (s : ℝ) • ((s : ℝ)⁻¹ • (f.1 (x + (s : ℝ) • v) - f.1 x))) -
      g.1 (f.1 x)) = (s : ℝ)⁻¹ • (g.1 (f.1 (x + (s : ℝ) • v)) - g.1 (f.1 x))
    simp [smul_smul, mul_inv_cancel₀ hs]

private lemma rescale_inv {d : ℕ} (s : I) (x : Euc d) (f : Diff d) :
    (rescale s x f)⁻¹ = rescale s (f.1 x) f⁻¹ := by
  by_cases hs : (s : ℝ) = 0
  · rw [rescale, dif_pos hs, rescale, dif_pos hs, ← inclGLR_inv]
    congr 1
    apply congrArg GLR.mk
    apply ContinuousLinearEquiv.ext; funext v
    rfl
  · apply Subtype.ext
    apply Equiv.ext
    intro w
    simp only [rescale, dif_neg hs]
    change (s : ℝ)⁻¹ • (f.1.symm (f.1 x + (s : ℝ) • w) - x) =
      (s : ℝ)⁻¹ • (f.1.symm (f.1 x + (s : ℝ) • w) - f.1.symm (f.1 x))
    rw [f.1.symm_apply_apply]

private lemma rescale_apply_eq_integral {d : ℕ} (s : I) (x : Euc d) (f : Diff d) (v : Euc d) :
    (rescale s x f).1 v = ∫ τ in (0 : ℝ)..1, fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v) v := by
  by_cases hs : (s : ℝ) = 0
  · rw [rescale, dif_pos hs]
    simp only [hs, mul_zero, zero_smul, add_zero, intervalIntegral.integral_const, sub_zero,
      one_smul]
    rfl
  · rw [rescale, dif_neg hs]
    let γ : ℝ → Euc d := (s : ℝ)⁻¹ • (f.1 ∘ fun τ => x + (τ * (s : ℝ)) • v)
    have hderiv : ∀ τ : ℝ, HasDerivAt γ (fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v) v) τ := by
      intro τ
      have hline : HasDerivAt (fun t : ℝ => x + (t * (s : ℝ)) • v) ((s : ℝ) • v) τ := by
        have h1 : HasDerivAt (fun t : ℝ => t * (s : ℝ)) (s : ℝ) τ := by
          simpa using (hasDerivAt_id τ).mul_const (s : ℝ)
        simpa using (h1.smul_const v).const_add x
      have hf' : HasFDerivAt f.1 (fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v)) (x + (τ * (s : ℝ)) • v) :=
        (f.2.1.differentiable top_ne_zero_withTop (x + (τ * (s : ℝ)) • v)).hasFDerivAt
      have hcomp := hf'.comp_hasDerivAt τ hline
      have hsm := hcomp.const_smul (s : ℝ)⁻¹
      have hval : (s : ℝ)⁻¹ • (fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v)) ((s : ℝ) • v) =
          (fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v)) v := by
        rw [map_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rw [hval] at hsm
      exact hsm
    have hint : IntervalIntegrable (deriv γ) MeasureTheory.volume 0 1 := by
      have hcont : Continuous (deriv γ) := by
        have : deriv γ = fun τ => fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v) v :=
          funext fun τ => (hderiv τ).deriv
        rw [this]
        exact (ContinuousLinearMap.apply ℝ (Euc d) v).continuous.comp
          ((f.2.1.continuous_fderiv top_ne_zero_withTop).comp
            (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
      exact hcont.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
      (fun τ _ => (hderiv τ).differentiableAt) hint
    have heq : (∫ τ in (0 : ℝ)..1, fderiv ℝ f.1 (x + (τ * (s : ℝ)) • v) v) =
        ∫ τ in (0 : ℝ)..1, deriv γ τ := by
      refine intervalIntegral.integral_congr fun τ _ => ((hderiv τ).deriv).symm
    rw [heq, hftc]
    simp [γ, smul_sub]

private lemma iteratedFDeriv_rescale_succ {d : ℕ} (s : I) (x : Euc d) (f : Diff d)
    (k : ℕ) (v : Euc d) :
    iteratedFDeriv ℝ (k + 1) (rescale s x f).1 v =
      ((s : ℝ) ^ k) • iteratedFDeriv ℝ (k + 1) f.1 (x + (s : ℝ) • v) := by
  by_cases hs : (s : ℝ) = 0
  · rw [rescale, dif_pos hs]
    simp only [hs, zero_smul, add_zero]
    cases k with
    | zero =>
        simp only [pow_zero, one_smul]
        apply (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)).injective
        apply ContinuousLinearMap.ext; intro w
        change (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d)
          (iteratedFDeriv ℝ 1 (inclGLR d (diffDeriv f x)).1 v)) w =
          (continuousMultilinearCurryFin1 ℝ (Euc d) (Euc d) (iteratedFDeriv ℝ 1 f.1 x)) w
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
          continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        change fderiv ℝ ((diffDeriv f x).equiv.toContinuousLinearMap : Euc d → Euc d) v w =
          fderiv ℝ f.1 x w
        rw [(diffDeriv f x).equiv.toContinuousLinearMap.fderiv, diffDeriv_toCLM]
    | succ k' =>
        simp only [zero_pow (Nat.succ_ne_zero k'), zero_smul]
        exact iteratedFDeriv_clm_eq_zero (diffDeriv f x).equiv.toContinuousLinearMap k' v
  · rw [rescale, dif_neg hs]
    have h := iteratedFDeriv_affine_scale f.2.1 (s : ℝ)⁻¹ (s : ℝ) x (f.1 x) (k + 1)
      (Nat.succ_pos k) v
    have hpow : (s : ℝ)⁻¹ * (s : ℝ) ^ (k + 1) = (s : ℝ) ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    rw [hpow] at h
    exact h

private lemma continuous_rescale (d : ℕ) :
    Continuous (fun p : (I × Euc d) × Diff d => rescale p.1.1 p.1.2 p.2) := by
  have htoFun : ∀ m : ℕ,
      Continuous (fun p : ((I × Euc d) × Diff d) × Euc d =>
        iteratedFDeriv ℝ m (rescale p.1.1.1 p.1.1.2 p.1.2).1 p.2) := by
    intro m
    cases m with
    | zero =>
        have heq : (fun p : ((I × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ 0 (rescale p.1.1.1 p.1.1.2 p.1.2).1 p.2) =
            fun p => (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm
              (∫ τ in (0 : ℝ)..1,
                fderiv ℝ p.1.2.1 (p.1.1.2 + (τ * (p.1.1.1 : ℝ)) • p.2) p.2) := by
          funext p
          rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, rescale_apply_eq_integral]
        rw [heq]
        refine (continuousMultilinearCurryFin0 ℝ (Euc d) (Euc d)).symm.continuous.comp ?_
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
          continuous_const
        change Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ =>
          fderiv ℝ q.1.1.2.1 (q.1.1.1.2 + (q.2 * (q.1.1.1.1 : ℝ)) • q.1.2) q.1.2)
        have hq_f : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ => q.1.1.2) :=
          continuous_snd.comp (continuous_fst.comp continuous_fst)
        have hq_x : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ => q.1.1.1.2) :=
          continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
        have hq_s : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ => (q.1.1.1.1 : ℝ)) :=
          continuous_subtype_val.comp
            (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
        have hq_v : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ => q.1.2) :=
          continuous_snd.comp continuous_fst
        have hq_arg : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ =>
            q.1.1.1.2 + (q.2 * (q.1.1.1.1 : ℝ)) • q.1.2) :=
          hq_x.add ((continuous_snd.mul hq_s).smul hq_v)
        have hfd : Continuous (fun q : (((I × Euc d) × Diff d) × Euc d) × ℝ =>
            fderiv ℝ q.1.1.2.1 (q.1.1.1.2 + (q.2 * (q.1.1.1.1 : ℝ)) • q.1.2)) :=
          (continuous_fderiv_diff d).comp (hq_f.prodMk hq_arg)
        exact hfd.clm_apply hq_v
    | succ k =>
        have heq : (fun p : ((I × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ (k + 1) (rescale p.1.1.1 p.1.1.2 p.1.2).1 p.2) =
            fun p => ((p.1.1.1 : ℝ) ^ k) •
              iteratedFDeriv ℝ (k + 1) p.1.2.1 (p.1.1.2 + (p.1.1.1 : ℝ) • p.2) := by
          funext p
          exact iteratedFDeriv_rescale_succ p.1.1.1 p.1.1.2 p.1.2 k p.2
        rw [heq]
        have hp_s : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => (p.1.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
        have hp_x : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => p.1.1.2) :=
          continuous_snd.comp (continuous_fst.comp continuous_fst)
        have hp_f : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => p.1.2) :=
          continuous_snd.comp continuous_fst
        have h1 : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => (p.1.1.1 : ℝ) ^ k) :=
          hp_s.pow k
        have h2 : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d =>
            iteratedFDeriv ℝ (k + 1) p.1.2.1 (p.1.1.2 + (p.1.1.1 : ℝ) • p.2)) :=
          (continuous_iteratedFDeriv_toFun d (k + 1)).comp
            (hp_f.prodMk (hp_x.add (hp_s.smul continuous_snd)))
        exact h1.smul h2
  refine continuous_to_Diff htoFun ?_
  intro m
  have heq : (fun p : ((I × Euc d) × Diff d) × Euc d =>
      iteratedFDeriv ℝ m (rescale p.1.1.1 p.1.1.2 p.1.2).1.symm p.2) =
      fun p => iteratedFDeriv ℝ m
        (rescale p.1.1.1 (p.1.2.1 p.1.1.2) p.1.2⁻¹).1 p.2 := by
    funext p
    have hinv := rescale_inv p.1.1.1 p.1.1.2 p.1.2
    exact congrArg (fun φ : Diff d => iteratedFDeriv ℝ m φ.1 p.2) hinv
  rw [heq]
  have hinv_cont : Continuous (fun f : Diff d => f⁻¹) :=
    (isTopologicalGroup_Diff d).continuous_inv
  have hp_s : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => p.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hp_x : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => p.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hp_f : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hgmap : Continuous (fun p : ((I × Euc d) × Diff d) × Euc d =>
      (((p.1.1.1, p.1.2.1 p.1.1.2), p.1.2⁻¹), p.2)) :=
    ((hp_s.prodMk ((continuous_eval_diff d).comp (hp_f.prodMk hp_x))).prodMk
      (hinv_cont.comp hp_f)).prodMk continuous_snd
  exact (htoFun m).comp hgmap

/-! #### Section 3: Basepoint recursion, continuity, and universal monotone compatibility -/

private lemma simplex_le_one {n : ℕ} (t : StdSimplex n) (i : Fin (n + 1)) : t.1 i ≤ 1 := by
  calc t.1 i ≤ ∑ j, t.1 j := Finset.single_le_sum (fun j _ => t.2.1 j) (Finset.mem_univ i)
    _ = 1 := t.2.2

private lemma simplex_tail_sum {n : ℕ} (t : StdSimplex (n + 1)) :
    ∑ i : Fin (n + 1), t.1 i.succ = 1 - t.1 0 := by
  have h := t.2.2
  rw [Fin.sum_univ_succ] at h
  linarith

private noncomputable def tailSimplex {n : ℕ} (t : StdSimplex (n + 1)) (h : t.1 0 ≠ 1) :
    StdSimplex n :=
  ⟨fun i => t.1 i.succ / (1 - t.1 0),
   ⟨fun i => div_nonneg (t.2.1 i.succ) (sub_nonneg.mpr (simplex_le_one t 0)),
    by
      have hpos : 1 - t.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      rw [← Finset.sum_div, simplex_tail_sum, div_self hpos]⟩⟩

private noncomputable def basepoint {d : ℕ} :
    (n : ℕ) → StdSimplex n → (Fin n → Diff d) → Euc d
  | 0, _, _ => 0
  | n + 1, t, g =>
      if h : t.1 0 = 1 then 0
      else (1 - t.1 0) • (g 0).1.symm (basepoint n (tailSimplex t h) (fun i => g i.succ))

private lemma basepoint_one {d : ℕ} :
    ∀ (n : ℕ) (t : StdSimplex n), basepoint n t (fun _ => (1 : Diff d)) = 0
  | 0, _ => rfl
  | n + 1, t => by
      simp only [basepoint]
      split_ifs with h
      · rfl
      · rw [basepoint_one n]
        change (1 - t.1 0) • (0 : Euc d) = 0
        simp

private lemma simplexMap_comp {l m n : ℕ} (β : Fin (m + 1) →o Fin (n + 1))
    (α : Fin (l + 1) →o Fin (m + 1)) (t : StdSimplex l) :
    simplexMap β (simplexMap α t) = simplexMap (β.comp α) t := by
  apply Subtype.ext
  funext j
  simp only [simplexMap]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      OrderHom.comp_coe, Function.comp_apply]
    constructor
    · rintro ⟨k, hk1, hk2⟩; rw [hk2, hk1]
    · intro hi; exact ⟨α i, hi, rfl⟩
  · intro a _ b _ hab
    change Disjoint (Finset.univ.filter fun i => α i = a) (Finset.univ.filter fun i => α i = b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_filter] at hxa hxb
    exact hab (hxa.2.symm.trans hxb.2)

private def merge0Hom (m : ℕ) : Fin (m + 2) →o Fin (m + 1) :=
  ⟨fun i => if h : i = 0 then 0 else i.pred h, by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; exact absurd (le_antisymm hab (Fin.zero_le a)) ha
      · simp only [ha, hb, dif_neg, not_false_eq_true]
        exact Fin.pred_le_pred_iff.mpr hab⟩

private lemma merge0Hom_apply (m : ℕ) (i : Fin (m + 2)) :
    merge0Hom m i = if h : i = 0 then 0 else i.pred h := rfl

private def merge0Simplex {m : ℕ} (t : StdSimplex (m + 1)) : StdSimplex m :=
  simplexMap (merge0Hom m) t

private lemma merge0Simplex_zero {m : ℕ} (t : StdSimplex (m + 1)) :
    (merge0Simplex t).1 0 = t.1 0 + t.1 1 := by
  simp only [merge0Simplex, simplexMap]
  have hfilt : (Finset.univ.filter fun i : Fin (m + 2) => merge0Hom m i = 0) = {0, 1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, merge0Hom_apply]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, dif_neg, not_false_eq_true, false_or]
      constructor
      · intro hp
        have := congrArg Fin.succ hp
        simpa [Fin.succ_pred] using this
      · intro h1; subst h1; rfl
  rw [hfilt, Finset.sum_pair Fin.zero_ne_one]

private lemma merge0Simplex_succ {m : ℕ} (t : StdSimplex (m + 1)) (j : Fin m) :
    (merge0Simplex t).1 j.succ = t.1 j.succ.succ := by
  simp only [merge0Simplex, simplexMap]
  have hfilt : (Finset.univ.filter fun i : Fin (m + 2) => merge0Hom m i = j.succ) =
      {j.succ.succ} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, merge0Hom_apply]
    by_cases hi : i = 0
    · subst hi
      exact ⟨fun h => absurd h.symm (Fin.succ_ne_zero j),
        fun h => absurd h.symm (Fin.succ_ne_zero j.succ)⟩
    · simp only [hi, dif_neg, not_false_eq_true]
      constructor
      · intro hp
        have := congrArg Fin.succ hp
        simpa [Fin.succ_pred] using this
      · intro h1; subst h1; rfl
  rw [hfilt, Finset.sum_singleton]

private lemma basepoint_leading_one {d : ℕ} :
    ∀ (m : ℕ) (t : StdSimplex (m + 1)) (g : Fin (m + 1) → Diff d),
      g 0 = 1 → basepoint (m + 1) t g = basepoint m (merge0Simplex t) (fun j => g j.succ)
  | 0, t, g, hg => by
      simp only [basepoint]
      split_ifs with h
      · rfl
      · rw [hg]; change (1 - t.1 0) • (0 : Euc d) = 0; simp
  | m + 1, t, g, hg => by
      have h0le : t.1 0 + t.1 1 ≤ 1 := by
        have h := merge0Simplex_zero t
        rw [← h]; exact simplex_le_one (merge0Simplex t) 0
      by_cases h0 : t.1 0 = 1
      · have h1 : t.1 1 = 0 := by linarith [t.2.1 1]
        have hm0 : (merge0Simplex t).1 0 = 1 := by rw [merge0Simplex_zero, h0, h1, add_zero]
        simp [basepoint, h0, hm0]
      · by_cases h01 : t.1 0 + t.1 1 = 1
        · have ht'0 : (tailSimplex t h0).1 0 = 1 := by
            simp only [tailSimplex, Fin.succ_zero_eq_one]
            have hne : 1 - t.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
            rw [div_eq_one_iff_eq hne]
            linarith
          have hm0 : (merge0Simplex t).1 0 = 1 := by rw [merge0Simplex_zero, h01]
          simp only [basepoint, dif_neg h0, dif_pos ht'0, dif_pos hm0, hg]
          change (1 - t.1 0) • (0 : Euc d) = 0
          simp
        · have hne0 : 1 - t.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
          have hne01 : 1 - (t.1 0 + t.1 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
          have hne01' : 1 - t.1 0 - t.1 1 ≠ 0 := by intro h; apply h01; linarith
          have ht'0 : (tailSimplex t h0).1 0 ≠ 1 := by
            simp only [tailSimplex, Fin.succ_zero_eq_one, ne_eq, div_eq_one_iff_eq hne0]
            intro heq; apply h01; linarith
          have hm0 : (merge0Simplex t).1 0 ≠ 1 := by rw [merge0Simplex_zero]; exact h01
          simp only [basepoint, dif_neg h0, dif_neg ht'0, dif_neg hm0, hg]
          change (1 - t.1 0) • ((1 - (tailSimplex t h0).1 0) •
            (g 1).1.symm (basepoint m (tailSimplex (tailSimplex t h0) ht'0)
              (fun i => g i.succ.succ))) =
            (1 - (merge0Simplex t).1 0) •
              (g 1).1.symm (basepoint m (tailSimplex (merge0Simplex t) hm0)
                (fun i => g i.succ.succ))
          have hscalar : (1 - t.1 0) * (1 - (tailSimplex t h0).1 0) =
              1 - (merge0Simplex t).1 0 := by
            rw [merge0Simplex_zero]
            simp only [tailSimplex, Fin.succ_zero_eq_one]
            field_simp [hne0]
            ring
          have hsimp : tailSimplex (tailSimplex t h0) ht'0 =
              tailSimplex (merge0Simplex t) hm0 := by
            apply Subtype.ext
            funext j
            simp only [tailSimplex, merge0Simplex_zero, merge0Simplex_succ,
              Fin.succ_zero_eq_one]
            field_simp [hne0, hne01, hne01']
            ring
          rw [smul_smul, hscalar, hsimp]

private lemma prefixProd_tail {G : Type*} [Group G] {n : ℕ} (g : Fin (n + 1) → G)
    (k : ℕ) (hk : k ≤ n) :
    prefixProd g (k + 1) (Nat.succ_le_succ hk) =
      prefixProd (fun i => g i.succ) k hk * g 0 := by
  induction k with
  | zero =>
      simp [prefixProd]
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n' =>
          have hk' : k ≤ n' + 1 := Nat.le_of_succ_le hk
          change g ⟨k + 1, Nat.succ_le_succ hk⟩ * prefixProd g (k + 1) (Nat.succ_le_succ hk') =
            (g ⟨k + 1, Nat.succ_le_succ hk⟩ * prefixProd (fun i => g i.succ) k hk') * g 0
          rw [ih hk', mul_assoc]

private lemma prefixProd_nerveMap {G : Type*} [Group G] {m n : ℕ}
    (α : Fin (m + 1) →o Fin (n + 1)) (g : Fin n → G) (k : ℕ) (hk : k ≤ m) :
    prefixProd (nerveMap α g) k hk =
      prefixProd g (α ⟨k, Nat.lt_succ_of_le hk⟩).1
        (Nat.le_of_lt_succ (α ⟨k, Nat.lt_succ_of_le hk⟩).2) *
      (prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2))⁻¹ := by
  induction k with
  | zero =>
      change (1 : G) = prefixProd g (α 0).1 _ * (prefixProd g (α 0).1 _)⁻¹
      exact (mul_inv_cancel _).symm
  | succ k ih =>
      cases m with
      | zero => omega
      | succ m' =>
          have hk' : k ≤ m' + 1 := Nat.le_of_succ_le hk
          change nerveMap α g ⟨k, hk⟩ * prefixProd (nerveMap α g) k hk' = _
          rw [ih hk']
          change (prefixProd g (α ⟨k + 1, _⟩).1 _ * (prefixProd g (α ⟨k, _⟩).1 _)⁻¹) *
            (prefixProd g (α ⟨k, _⟩).1 _ * (prefixProd g (α 0).1 _)⁻¹) = _
          group

private lemma fin_one_le_of_ne_zero {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    (1 : Fin (n + 2)) ≤ i := by
  rw [Fin.le_def]
  have h1 : (1 : Fin (n + 2)).1 = 1 := rfl
  rw [h1]
  exact Fin.pos_of_ne_zero hi

private lemma fin_val_eq_pred_succ {n : ℕ} (x : Fin (n + 1)) (hx : x ≠ 0) :
    x.1 = (x.pred hx).1 + 1 := by
  have h := Fin.pos_of_ne_zero hx
  simp only [Fin.val_pred]
  omega

private lemma basepoint_nerveMap_aux {d : ℕ} :
    ∀ (N : ℕ) (n m : ℕ), n + m ≤ N →
      ∀ (α : Fin (m + 1) →o Fin (n + 1)) (t : StdSimplex m) (g : Fin n → Diff d),
        basepoint m t (nerveMap α g) =
          (prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2)).1
            (basepoint n (simplexMap α t) g) := by
  intro N
  induction N with
  | zero =>
      intro n m hnm α t g
      have hn : n = 0 := by omega
      have hm : m = 0 := by omega
      subst hn; subst hm
      have h0 : α 0 = 0 := Fin.eq_zero _
      simp only [basepoint, h0, Fin.val_zero, prefixProd]
      rfl
  | succ N ih =>
      intro n m hnm α t g
      cases n with
      | zero =>
          have h0 : α 0 = 0 := Fin.eq_zero _
          have hnm1 : nerveMap α g = fun _ => 1 := by
            funext k
            have h1 : α k.succ = 0 := Fin.eq_zero _
            have h2 : α k.castSucc = 0 := Fin.eq_zero _
            simp [nerveMap, h1, h2, prefixProd]
          rw [hnm1, basepoint_one]
          simp only [basepoint, h0, Fin.val_zero, prefixProd]
          rfl
      | succ n' =>
          by_cases hα0 : α 0 = 0
          · cases m with
            | zero =>
                have hst0 : (simplexMap α t).1 0 = 1 := by
                  simp only [simplexMap]
                  have hfilt : (Finset.univ.filter fun i : Fin 1 => α i = 0) = Finset.univ := by
                    ext i; simp [Fin.eq_zero i, hα0]
                  rw [hfilt, t.2.2]
                rw [basepoint, basepoint, dif_pos hst0]
                simp only [hα0, Fin.val_zero, prefixProd]
                rfl
            | succ m' =>
                by_cases hα1 : α 1 = 0
                · have hnerve0 : nerveMap α g 0 = 1 := by
                    simp [nerveMap, hα0, hα1]
                  rw [basepoint_leading_one m' t (nerveMap α g) hnerve0]
                  let α' : Fin (m' + 1) →o Fin (n' + 2) :=
                    ⟨fun i => α i.succ, fun a b hab => α.monotone (Fin.succ_le_succ_iff.mpr hab)⟩
                  have hnerve_tail : (fun j : Fin m' => nerveMap α g j.succ) = nerveMap α' g := by
                    funext j; rfl
                  have hcomp_α : α'.comp (merge0Hom m') = α := by
                    apply OrderHom.ext; funext i
                    change α (merge0Hom m' i).succ = α i
                    rw [merge0Hom_apply]
                    by_cases hi : i = 0
                    · subst hi
                      simp [hα1, hα0]
                    · simp only [dif_neg hi, Fin.succ_pred]
                  have hmerge : simplexMap α' (merge0Simplex t) = simplexMap α t := by
                    rw [merge0Simplex, simplexMap_comp, hcomp_α]
                  rw [hnerve_tail, ih (n' + 1) m' (by omega) α' (merge0Simplex t) g, hmerge]
                  have hα'0 : α' 0 = α 0 := by
                    change α 1 = α 0
                    rw [hα1, hα0]
                  rw [hα'0]
                · have hst0 : (simplexMap α t).1 0 = t.1 0 := by
                    simp only [simplexMap]
                    have hfilt : (Finset.univ.filter fun i : Fin (m' + 2) => α i = 0) = {0} := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                      constructor
                      · intro hi
                        by_contra hne
                        have := α.monotone (fin_one_le_of_ne_zero hne)
                        rw [hi] at this
                        exact hα1 (le_antisymm this (Fin.zero_le _))
                      · intro hi; subst hi; exact hα0
                    rw [hfilt, Finset.sum_singleton]
                  by_cases ht0 : t.1 0 = 1
                  · have hst01 : (simplexMap α t).1 0 = 1 := by rw [hst0, ht0]
                    rw [basepoint, dif_pos ht0, basepoint, dif_pos hst01]
                    simp only [hα0, Fin.val_zero, prefixProd]
                    rfl
                  · have hst0ne : (simplexMap α t).1 0 ≠ 1 := by rw [hst0]; exact ht0
                    have hpos_α : ∀ i : Fin (m' + 1), α i.succ ≠ 0 := by
                      intro i hi
                      have := α.monotone (fin_one_le_of_ne_zero (Fin.succ_ne_zero i))
                      rw [hi] at this
                      exact hα1 (le_antisymm this (Fin.zero_le _))
                    let α' : Fin (m' + 1) →o Fin (n' + 1) :=
                      ⟨fun i => (α i.succ).pred (hpos_α i), fun a b hab =>
                        Fin.pred_le_pred_iff.mpr (α.monotone (Fin.succ_le_succ_iff.mpr hab))⟩
                    let g' : Fin n' → Diff d := fun i => g i.succ
                    have htail_eq : simplexMap α' (tailSimplex t ht0) =
                        tailSimplex (simplexMap α t) hst0ne := by
                      apply Subtype.ext
                      funext j
                      simp only [simplexMap, tailSimplex, ← Finset.sum_div]
                      have hdenom : 1 - t.1 0 = 1 - ∑ i ∈ Finset.univ.filter (fun i => α i = 0),
                          t.1 i := by
                        rw [← hst0]; rfl
                      rw [hdenom]
                      congr 1
                      have hfilt : (Finset.univ.filter fun i : Fin (m' + 2) => α i = j.succ) =
                          (Finset.univ.filter fun i : Fin (m' + 1) => α' i = j).map
                            ⟨Fin.succ, Fin.succ_injective _⟩ := by
                        ext i
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                          Function.Embedding.coeFn_mk]
                        constructor
                        · intro hi
                          have hne : i ≠ 0 := by
                            intro hz; subst hz; rw [hα0] at hi; exact (Fin.succ_ne_zero j).symm hi
                          refine ⟨i.pred hne, ?_, Fin.succ_pred i hne⟩
                          change (α (i.pred hne).succ).pred (hpos_α (i.pred hne)) = j
                          apply Fin.succ_injective
                          rw [Fin.succ_pred, Fin.succ_pred, hi]
                        · rintro ⟨k, hk, rfl⟩
                          change (α k.succ).pred (hpos_α k) = j at hk
                          have := congrArg Fin.succ hk
                          rwa [Fin.succ_pred] at this
                      rw [hfilt, Finset.sum_map]
                      rfl
                    have hnerve_tail : (fun i : Fin m' => nerveMap α g i.succ) =
                        nerveMap α' g' := by
                      funext k
                      simp only [nerveMap]
                      have hs1 : (α k.succ.succ).1 = (α' k.succ).1 + 1 :=
                        fin_val_eq_pred_succ (α k.succ.succ) (hpos_α k.succ)
                      have hs2 : (α k.succ.castSucc).1 = (α' k.castSucc).1 + 1 :=
                        fin_val_eq_pred_succ (α k.succ.castSucc) (hpos_α k.castSucc)
                      have h1 : prefixProd g (α k.succ.succ).1
                            (Nat.le_of_lt_succ (α k.succ.succ).2) =
                          prefixProd g' (α' k.succ).1
                            (Nat.le_of_lt_succ (α' k.succ).2) * g 0 := by
                        have := prefixProd_tail g (α' k.succ).1 (Nat.le_of_lt_succ (α' k.succ).2)
                        convert this using 2
                      have h2 : prefixProd g (α k.succ.castSucc).1
                            (Nat.le_of_lt_succ (α k.succ.castSucc).2) =
                          prefixProd g' (α' k.castSucc).1
                            (Nat.le_of_lt_succ (α' k.castSucc).2) * g 0 := by
                        have := prefixProd_tail g (α' k.castSucc).1
                          (Nat.le_of_lt_succ (α' k.castSucc).2)
                        convert this using 2
                      rw [h1, h2]
                      group
                    have hnerve0 : nerveMap α g 0 =
                        prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2) * g 0 := by
                      simp only [nerveMap, Fin.succ_zero_eq_one, Fin.castSucc_zero, hα0,
                        Fin.val_zero, prefixProd, inv_one, mul_one]
                      have hs : (α 1).1 = (α' 0).1 + 1 :=
                        fin_val_eq_pred_succ (α 1) hα1
                      have := prefixProd_tail g (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)
                      convert this using 2
                    rw [basepoint, dif_neg ht0, basepoint, dif_neg hst0ne]
                    simp only [hα0, Fin.val_zero, prefixProd, hst0]
                    change (1 - t.1 0) • (nerveMap α g 0).1.symm
                        (basepoint m' (tailSimplex t ht0) (fun i => nerveMap α g i.succ)) =
                      (1 - t.1 0) • (g 0).1.symm
                        (basepoint n' (tailSimplex (simplexMap α t) hst0ne) g')
                    rw [hnerve_tail, ih n' m' (by omega) α' (tailSimplex t ht0) g',
                      htail_eq, hnerve0]
                    change (1 - t.1 0) • (g 0).1.symm
                      ((prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)).1.symm
                        ((prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)).1
                          (basepoint n' (tailSimplex (simplexMap α t) hst0ne) g'))) = _
                    simp
          · have hpos_α : ∀ i : Fin (m + 1), α i ≠ 0 := by
              intro i hi
              exact hα0 (le_antisymm (by rw [← hi]; exact α.monotone (Fin.zero_le i))
                (Fin.zero_le _))
            let α' : Fin (m + 1) →o Fin (n' + 1) :=
              ⟨fun i => (α i).pred (hpos_α i), fun a b hab =>
                Fin.pred_le_pred_iff.mpr (α.monotone hab)⟩
            let g' : Fin n' → Diff d := fun i => g i.succ
            have hst0 : (simplexMap α t).1 0 = 0 := by
              simp only [simplexMap]
              have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => α i = 0) = ∅ := by
                ext i; simp [hpos_α i]
              rw [hfilt, Finset.sum_empty]
            have hst0ne : (simplexMap α t).1 0 ≠ 1 := by rw [hst0]; norm_num
            have htail_eq : tailSimplex (simplexMap α t) hst0ne = simplexMap α' t := by
              apply Subtype.ext
              funext j
              simp only [tailSimplex]
              rw [hst0, sub_zero, div_one]
              simp only [simplexMap]
              congr 1
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hi
                change (α i).pred (hpos_α i) = j
                apply Fin.succ_injective
                rw [Fin.succ_pred, hi]
              · intro hi
                change (α i).pred (hpos_α i) = j at hi
                have := congrArg Fin.succ hi
                rwa [Fin.succ_pred] at this
            have hnerve_eq : nerveMap α g = nerveMap α' g' := by
              funext k
              simp only [nerveMap]
              have hs1 : (α k.succ).1 = (α' k.succ).1 + 1 :=
                fin_val_eq_pred_succ (α k.succ) (hpos_α k.succ)
              have hs2 : (α k.castSucc).1 = (α' k.castSucc).1 + 1 :=
                fin_val_eq_pred_succ (α k.castSucc) (hpos_α k.castSucc)
              have h1 : prefixProd g (α k.succ).1 (Nat.le_of_lt_succ (α k.succ).2) =
                  prefixProd g' (α' k.succ).1 (Nat.le_of_lt_succ (α' k.succ).2) * g 0 := by
                have := prefixProd_tail g (α' k.succ).1 (Nat.le_of_lt_succ (α' k.succ).2)
                convert this using 2
              have h2 : prefixProd g (α k.castSucc).1 (Nat.le_of_lt_succ (α k.castSucc).2) =
                  prefixProd g' (α' k.castSucc).1 (Nat.le_of_lt_succ (α' k.castSucc).2) * g 0 := by
                have := prefixProd_tail g (α' k.castSucc).1 (Nat.le_of_lt_succ (α' k.castSucc).2)
                convert this using 2
              rw [h1, h2]
              group
            have hp0 : prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2) =
                prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2) * g 0 := by
              have hs : (α 0).1 = (α' 0).1 + 1 :=
                fin_val_eq_pred_succ (α 0) hα0
              have := prefixProd_tail g (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)
              convert this using 2
            rw [hnerve_eq, ih n' m (by omega) α' t g', hp0]
            rw [basepoint, dif_neg hst0ne, htail_eq, hst0, sub_zero, one_smul]
            change (prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)).1
              (basepoint n' (simplexMap α' t) g') =
              (prefixProd g' (α' 0).1 (Nat.le_of_lt_succ (α' 0).2)).1
                ((g 0).1 ((g 0).1.symm (basepoint n' (simplexMap α' t) g')))
            simp

private lemma basepoint_nerveMap {d m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) :
    basepoint m t (nerveMap α g) =
      (prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2)).1
        (basepoint n (simplexMap α t) g) :=
  basepoint_nerveMap_aux (n + m) n m le_rfl α t g

private lemma compactSpace_StdSimplex (n : ℕ) : CompactSpace (StdSimplex n) := by
  have hsub : { t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 } ⊆
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro t ⟨h0, hsum⟩ i _
    refine ⟨h0 i, ?_⟩
    calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      _ = 1 := hsum
  have hclosed : IsClosed { t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 } := by
    have h1 : IsClosed { t : Fin (n + 1) → ℝ | ∀ i, 0 ≤ t i } := by
      have : { t : Fin (n + 1) → ℝ | ∀ i, 0 ≤ t i } =
          ⋂ i : Fin (n + 1), { t : Fin (n + 1) → ℝ | 0 ≤ t i } := by ext t; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { t : Fin (n + 1) → ℝ | ∑ i, t i = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hcomp : IsCompact { t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 } :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

private lemma continuous_basepoint (d : ℕ) :
    ∀ n : ℕ, Continuous (fun p : StdSimplex n × (Fin n → Diff d) => basepoint n p.1 p.2)
  | 0 => continuous_const
  | n + 1 => by
      have : CompactSpace (StdSimplex n) := compactSpace_StdSimplex n
      have ih := continuous_basepoint d n
      rw [continuous_iff_continuousAt]
      rintro ⟨t₀, g₀⟩
      by_cases ht₀ : t₀.1 0 = 1
      · rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hslice : Continuous (fun u : StdSimplex n => basepoint n u (fun i => g₀ i.succ)) :=
          ih.comp (continuous_id.prodMk continuous_const)
        obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hslice.continuousOn
        let M : ℝ := max R 0 + 1
        have hS_open :
            IsOpen { q : StdSimplex n × (Fin n → Diff d) | ‖basepoint n q.1 q.2‖ < M } :=
          isOpen_lt ih.norm continuous_const
        have hS_sub :
            (Set.univ : Set (StdSimplex n)) ×ˢ ({fun i => g₀ i.succ} : Set (Fin n → Diff d)) ⊆
            { q | ‖basepoint n q.1 q.2‖ < M } := by
          rintro ⟨u, h⟩ ⟨_, hh⟩
          rw [Set.mem_singleton_iff] at hh; subst hh
          change ‖basepoint n u (fun i => g₀ i.succ)‖ < max R 0 + 1
          have := hR u (Set.mem_univ u)
          linarith [le_max_left R 0]
        obtain ⟨U, V, _, hV_open, hU_sub, hg₀V, hV_sub⟩ :=
          generalized_tube_lemma isCompact_univ isCompact_singleton hS_open hS_sub
        have hK : IsCompact (Metric.closedBall (0 : Euc d) M) := isCompact_closedBall 0 M
        have hev : Continuous (fun q : Diff d × Euc d => q.1.1.symm q.2) :=
          continuous_eval_diff_symm d
        have hslice2 : Continuous (fun y : Euc d => (g₀ 0).1.symm y) :=
          hev.comp (continuous_const.prodMk continuous_id)
        obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hslice2.continuousOn
        let C : ℝ := max C₀ 0 + 1
        have hC_pos : 0 < C := by positivity
        have hT_open : IsOpen { q : Diff d × Euc d | ‖q.1.1.symm q.2‖ < C } :=
          isOpen_lt hev.norm continuous_const
        have hT_sub : ({g₀ 0} : Set (Diff d)) ×ˢ Metric.closedBall (0 : Euc d) M ⊆
            { q | ‖q.1.1.symm q.2‖ < C } := by
          rintro ⟨f, y⟩ ⟨hf, hy⟩
          rw [Set.mem_singleton_iff] at hf; subst hf
          change ‖(g₀ 0).1.symm y‖ < max C₀ 0 + 1
          have := hC₀ y hy
          linarith [le_max_left C₀ 0]
        obtain ⟨W, U₂, hW_open, _, hg₀W, hK_sub, hW_sub⟩ :=
          generalized_tube_lemma isCompact_singleton hK hT_open hT_sub
        have hnhds : { p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) |
            1 - p.1.1 0 < ε / C ∧ p.2 0 ∈ W ∧ (fun i => p.2 i.succ) ∈ V } ∈ 𝓝 (t₀, g₀) := by
          refine Filter.inter_mem ?_ (Filter.inter_mem ?_ ?_)
          · exact (isOpen_lt (continuous_const.sub
              ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)))
              continuous_const).mem_nhds (by simp [ht₀, div_pos hε hC_pos])
          · exact (hW_open.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds
              (hg₀W (Set.mem_singleton _))
          · exact (hV_open.preimage
              (continuous_pi fun i : Fin n =>
                (continuous_apply i.succ).comp continuous_snd)).mem_nhds
              (hg₀V (Set.mem_singleton _))
        rw [Filter.Eventually]
        refine Filter.mem_of_superset hnhds ?_
        rintro ⟨t, g⟩ ⟨ht_small, hg0W, hgtailV⟩
        simp only [Set.mem_ofPred_eq, basepoint, dif_pos ht₀, dist_zero_right]
        split_ifs with ht
        · simpa using hε
        · let y : Euc d := basepoint n (tailSimplex t ht) (fun i => g i.succ)
          have hyM : ‖y‖ < M :=
            hV_sub (show (tailSimplex t ht, fun i => g i.succ) ∈ U ×ˢ V from
              ⟨hU_sub (Set.mem_univ _), hgtailV⟩)
          have hyK : y ∈ Metric.closedBall (0 : Euc d) M := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_of_lt hyM
          have hgyC : ‖(g 0).1.symm y‖ < C :=
            hW_sub (show (g 0, y) ∈ W ×ˢ U₂ from ⟨hg0W, hK_sub hyK⟩)
          have h1sub : 0 ≤ 1 - t.1 0 := sub_nonneg.mpr (simplex_le_one t 0)
          change ‖(1 - t.1 0) • (g 0).1.symm y‖ < ε
          rw [norm_smul, Real.norm_of_nonneg h1sub]
          calc (1 - t.1 0) * ‖(g 0).1.symm y‖
              ≤ (1 - t.1 0) * C := mul_le_mul_of_nonneg_left (le_of_lt hgyC) h1sub
            _ < (ε / C) * C := mul_lt_mul_of_pos_right ht_small hC_pos
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)
      · have hopen : IsOpen { p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) | p.1.1 0 ≠ 1 } :=
          isOpen_ne.preimage
            ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
        have hmem : { p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) | p.1.1 0 ≠ 1 } ∈
            𝓝 (t₀, g₀) := hopen.mem_nhds ht₀
        have htail_simplex_cont : ContinuousAt
            (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
              if h : p.1.1 0 = 1 then (tailSimplex t₀ ht₀) else tailSimplex p.1 h) (t₀, g₀) := by
          rw [ContinuousAt, nhds_induced]
          have hraw : ContinuousAt
              (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
                (if h : p.1.1 0 = 1 then (tailSimplex t₀ ht₀) else tailSimplex p.1 h).1)
              (t₀, g₀) := by
            have h1 : ContinuousAt
                (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
                  fun i : Fin (n + 1) => p.1.1 i.succ / (1 - p.1.1 0)) (t₀, g₀) := by
              refine continuousAt_pi.mpr fun i => ?_
              exact ((continuous_apply i.succ).comp
                (continuous_subtype_val.comp continuous_fst)).continuousAt.div
                (continuous_const.sub
                  ((continuous_apply 0).comp
                    (continuous_subtype_val.comp continuous_fst))).continuousAt
                (sub_ne_zero.mpr (Ne.symm ht₀))
            refine h1.congr ?_
            filter_upwards [hmem] with p hp
            simp [hp, tailSimplex]
          exact Filter.tendsto_comap_iff.mpr hraw
        have htail_g : Continuous
            (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) => fun i : Fin n => p.2 i.succ) :=
          continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
        have hb_cont : ContinuousAt
            (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
              basepoint n
                (if h : p.1.1 0 = 1 then tailSimplex t₀ ht₀ else tailSimplex p.1 h)
                (fun i => p.2 i.succ)) (t₀, g₀) :=
          ContinuousAt.comp
            (g := fun q : StdSimplex n × (Fin n → Diff d) => basepoint n q.1 q.2)
            ih.continuousAt (htail_simplex_cont.prodMk htail_g.continuousAt)
        have hev_cont : ContinuousAt
            (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
              (p.2 0).1.symm
                (basepoint n
                  (if h : p.1.1 0 = 1 then tailSimplex t₀ ht₀ else tailSimplex p.1 h)
                  (fun i => p.2 i.succ))) (t₀, g₀) :=
          ContinuousAt.comp
            (g := fun q : Diff d × Euc d => q.1.1.symm q.2)
            (continuous_eval_diff_symm d).continuousAt
            (((continuous_apply (0 : Fin (n + 1))).comp continuous_snd).continuousAt.prodMk
              hb_cont)
        have hsm_cont : ContinuousAt
            (fun p : StdSimplex (n + 1) × (Fin (n + 1) → Diff d) =>
              (1 - p.1.1 0) •
                (p.2 0).1.symm
                  (basepoint n
                    (if h : p.1.1 0 = 1 then tailSimplex t₀ ht₀ else tailSimplex p.1 h)
                    (fun i => p.2 i.succ))) (t₀, g₀) :=
          (continuous_const.sub
            ((continuous_apply 0).comp
              (continuous_subtype_val.comp continuous_fst))).continuousAt.smul hev_cont
        refine hsm_cont.congr ?_
        filter_upwards [hmem] with p hp
        simp [basepoint, hp]

/-! #### Section 4: Generic cocycle lifting & explicit maps/homotopies -/

private noncomputable def pt {d n : ℕ} (t : StdSimplex n) (g : Fin n → Diff d)
    (k : Fin (n + 1)) : Euc d :=
  (prefixProd g k.1 (Nat.le_of_lt_succ k.2)).1 (basepoint n t g)

private lemma pt_nerveMap {d m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) (k : Fin (m + 1)) :
    pt t (nerveMap α g) k = pt (simplexMap α t) g (α k) := by
  simp only [pt, prefixProd_nerveMap, basepoint_nerveMap]
  change (prefixProd g (α k).1 (Nat.le_of_lt_succ (α k).2)).1
    ((prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2)).1.symm
      ((prefixProd g (α 0).1 (Nat.le_of_lt_succ (α 0).2)).1
        (basepoint n (simplexMap α t) g))) = _
  simp

private lemma continuous_prefixProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∀ {n : ℕ} (k : ℕ) (hk : k ≤ n),
      Continuous (fun g : Fin n → G => prefixProd g k hk)
  | _, 0, _ => continuous_const
  | n + 1, k + 1, hk =>
      (continuous_apply (⟨k, hk⟩ : Fin (n + 1))).mul
        (continuous_prefixProd k (Nat.le_of_succ_le hk))

private lemma continuous_pt (d n : ℕ) (k : Fin (n + 1)) :
    Continuous (fun p : StdSimplex n × (Fin n → Diff d) => pt p.1 p.2 k) := by
  have : IsTopologicalGroup (Diff d) := isTopologicalGroup_Diff d
  exact (continuous_eval_diff d).comp
    (((continuous_prefixProd k.1 (Nat.le_of_lt_succ k.2)).comp continuous_snd).prodMk
      (continuous_basepoint d n))

private lemma cocycle_prefixProd {d : ℕ} {H : Type*} [Group H]
    (Φ : Euc d → Diff d → H)
    (h1 : ∀ x, Φ x 1 = 1)
    (hmul : ∀ x g f, Φ (f.1 x) g * Φ x f = Φ x (g * f))
    {n : ℕ} (t : StdSimplex n) (g : Fin n → Diff d) (k : ℕ) (hk : k ≤ n) :
    prefixProd (fun j : Fin n => Φ (pt t g j.castSucc) (g j)) k hk =
      Φ (basepoint n t g) (prefixProd g k hk) := by
  induction k with
  | zero =>
      simp [prefixProd, h1]
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n' =>
          have hk' : k ≤ n' + 1 := Nat.le_of_succ_le hk
          change Φ (pt t g (⟨k, hk⟩ : Fin (n' + 1)).castSucc) (g ⟨k, hk⟩) *
              prefixProd (fun j : Fin (n' + 1) => Φ (pt t g j.castSucc) (g j)) k hk' =
            Φ (basepoint (n' + 1) t g) (g ⟨k, hk⟩ * prefixProd g k hk')
          rw [ih hk']
          exact hmul (basepoint (n' + 1) t g) (g ⟨k, hk⟩) (prefixProd g k hk')

private lemma cocycle_nerveMap {d : ℕ} {H : Type*} [Group H]
    (Φ : Euc d → Diff d → H)
    (h1 : ∀ x, Φ x 1 = 1)
    (hmul : ∀ x g f, Φ (f.1 x) g * Φ x f = Φ x (g * f))
    {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) :
    (fun k : Fin m => Φ (pt t (nerveMap α g) k.castSucc) (nerveMap α g k)) =
      nerveMap α (fun j : Fin n => Φ (pt (simplexMap α t) g j.castSucc) (g j)) := by
  funext k
  simp only [nerveMap, cocycle_prefixProd Φ h1 hmul, pt_nerveMap]
  let a := prefixProd g (α k.castSucc).1 (Nat.le_of_lt_succ (α k.castSucc).2)
  let b := prefixProd g (α k.succ).1 (Nat.le_of_lt_succ (α k.succ).2)
  let x₀ := basepoint n (simplexMap α t) g
  have hmul' := hmul x₀ (b * a⁻¹) a
  have hba : (b * a⁻¹) * a = b := inv_mul_cancel_right b a
  rw [hba] at hmul'
  have hpt : a.1 x₀ = pt (simplexMap α t) g (α k.castSucc) := rfl
  rw [← hpt]
  exact eq_mul_inv_of_mul_eq hmul'

private lemma prefixProd_map {G H : Type*} [Group G] [Group H] (φ : G → H)
    (h1 : φ 1 = 1) (hmul : ∀ a b, φ (a * b) = φ a * φ b) :
    ∀ {n : ℕ} (g : Fin n → G) (k : ℕ) (hk : k ≤ n),
      prefixProd (fun i => φ (g i)) k hk = φ (prefixProd g k hk)
  | _, _, 0, _ => h1.symm
  | _ + 1, g, k + 1, hk => by
      simp only [prefixProd]
      rw [prefixProd_map φ h1 hmul g k (Nat.le_of_succ_le hk), hmul]

private lemma nerveMap_map {G H : Type*} [Group G] [Group H] (φ : G → H)
    (h1 : φ 1 = 1) (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hinv : ∀ a, φ a⁻¹ = (φ a)⁻¹)
    {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (g : Fin n → G) :
    nerveMap α (fun i => φ (g i)) = fun k => φ (nerveMap α g k) := by
  funext k
  simp [nerveMap, prefixProd_map φ h1 hmul, hmul, hinv]

private lemma continuous_homotopy_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → X → Prop} (H : I → X → Y)
    (hH : Continuous (fun p : I × X => H p.1 p.2))
    (hrel : ∀ (s : I) (a b : X), r a b → H s a = H s b) :
    Continuous (fun p : I × Quot r => Quot.lift (H p.1) (hrel p.1) p.2) := by
  let curried : X → C(I, Y) := fun x =>
    ⟨fun s => H s x, hH.comp (continuous_id.prodMk continuous_const)⟩
  have hcurried_cont : Continuous curried :=
    ContinuousMap.continuous_of_continuous_uncurry curried (hH.comp continuous_swap)
  have hcurried_rel : ∀ a b : X, r a b → curried a = curried b := by
    intro a b hab
    ext s
    exact hrel s a b hab
  let lifted : C(Quot r, C(I, Y)) :=
    ⟨Quot.lift curried hcurried_rel, continuous_quot_lift hcurried_rel hcurried_cont⟩
  have huncurry := ContinuousMap.continuous_uncurry_of_continuous lifted
  have heq : (fun p : I × Quot r => Quot.lift (H p.1) (hrel p.1) p.2) =
      fun p : I × Quot r => Function.uncurry (fun q s => lifted q s) (p.2, p.1) := by
    funext ⟨s, q⟩
    refine Quot.inductionOn q fun x => rfl
  rw [heq]
  exact huncurry.comp continuous_swap

/-! #### Section 5: Explicit maps and homotopies on Fat and Thin realizations -/

private noncomputable def retractTotal (d : ℕ) : NerveTotal (Diff d) → NerveTotal (GLR d) :=
  fun ⟨n, t, g⟩ => ⟨n, t, fun k => diffDeriv (g k) (pt t g k.castSucc)⟩

private lemma continuous_retractTotal (d : ℕ) : Continuous (retractTotal d) := by
  rw [continuous_sigma_iff]
  intro n
  refine continuous_sigmaMk.comp (Continuous.prodMk continuous_fst ?_)
  refine continuous_pi fun k => ?_
  exact (continuous_diffDeriv d).comp
    (((continuous_apply k).comp continuous_snd).prodMk (continuous_pt d n k.castSucc))

private lemma retractTotal_rel {d m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) :
    retractTotal d ⟨m, t, nerveMap α g⟩ =
      ⟨m, t, nerveMap α (retractTotal d ⟨n, simplexMap α t, g⟩).2.2⟩ := by
  simp only [retractTotal]
  congr 1
  congr 1
  exact cocycle_nerveMap (fun x f => diffDeriv f x) diffDeriv_one
    (fun x h f => (diffDeriv_mul h f x).symm) α t g

private lemma retractTotal_inclTotal (d : ℕ) (x : NerveTotal (GLR d)) :
    retractTotal d (inclTotal d x) = x := by
  rcases x with ⟨n, t, A⟩
  simp only [retractTotal, inclTotal]
  congr 1
  congr 1
  funext k
  exact diffDeriv_inclGLR (A k) _

private lemma continuous_inclTotal (d : ℕ) : Continuous (inclTotal d) := by
  rw [continuous_sigma_iff]
  intro n
  refine continuous_sigmaMk.comp (Continuous.prodMk continuous_fst ?_)
  exact continuous_pi fun k =>
    (continuous_inclGLR d).comp ((continuous_apply k).comp continuous_snd)

private lemma inclTotal_rel {d m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (A : Fin n → GLR d) :
    inclTotal d ⟨m, t, nerveMap α A⟩ =
      ⟨m, t, nerveMap α (inclTotal d ⟨n, simplexMap α t, A⟩).2.2⟩ := by
  simp only [inclTotal]
  congr 1
  congr 1
  exact (nerveMap_map (inclGLR d) (inclGLR_one d) (inclGLR_mul d) (inclGLR_inv d) α A).symm

private noncomputable def conjHomTotal (d : ℕ) (u : I) :
    NerveTotal (Diff d) → NerveTotal (Diff d) :=
  fun ⟨n, t, g⟩ =>
    ⟨n, t, fun k => conjTrans ((u : ℝ) • (g k).1 (pt t g k.castSucc))
      ((u : ℝ) • pt t g k.castSucc) (g k)⟩

private lemma continuous_conjHomTotal (d : ℕ) :
    Continuous (fun p : I × NerveTotal (Diff d) => conjHomTotal d p.1 p.2) := by
  have hcont_n : ∀ n : ℕ,
      Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) =>
        conjHomTotal d p.1 ⟨n, p.2⟩) := by
    intro n
    have hp_u : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hp_t : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp_g : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    refine continuous_sigmaMk.comp (hp_t.prodMk ?_)
    refine continuous_pi fun k => ?_
    have hgk : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.2 k) :=
      (continuous_apply k).comp hp_g
    have hpt : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) =>
        pt p.2.1 p.2.2 k.castSucc) :=
      (continuous_pt d n k.castSucc).comp continuous_snd
    have hgx : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) =>
        (p.2.2 k).1 (pt p.2.1 p.2.2 k.castSucc)) :=
      (continuous_eval_diff d).comp (hgk.prodMk hpt)
    exact (continuous_conjTrans d).comp (((hp_u.smul hgx).prodMk (hp_u.smul hpt)).prodMk hgk)
  let curried : NerveTotal (Diff d) → C(I, NerveTotal (Diff d)) := fun x =>
    ⟨fun u => conjHomTotal d u x, by
      rcases x with ⟨n, p⟩
      exact (hcont_n n).comp (continuous_id.prodMk continuous_const)⟩
  have hcurried : Continuous curried := by
    rw [continuous_sigma_iff]
    intro n
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((hcont_n n).comp continuous_swap)
  have huncurry := ContinuousMap.continuous_uncurry_of_continuous ⟨curried, hcurried⟩
  exact huncurry.comp continuous_swap

private lemma conjHomTotal_rel {d m n : ℕ} (u : I) (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) :
    conjHomTotal d u ⟨m, t, nerveMap α g⟩ =
      ⟨m, t, nerveMap α (conjHomTotal d u ⟨n, simplexMap α t, g⟩).2.2⟩ := by
  simp only [conjHomTotal]
  congr 1
  congr 1
  exact cocycle_nerveMap
    (fun x f => conjTrans ((u : ℝ) • f.1 x) ((u : ℝ) • x) f)
    (fun x => conjTrans_one ((u : ℝ) • x))
    (fun x h f => conjTrans_mul ((u : ℝ) • h.1 (f.1 x)) ((u : ℝ) • f.1 x) ((u : ℝ) • x) h f)
    α t g

private noncomputable def rescaleHomTotal (d : ℕ) (s : I) :
    NerveTotal (Diff d) → NerveTotal (Diff d) :=
  fun ⟨n, t, g⟩ =>
    ⟨n, t, fun k => rescale s (pt t g k.castSucc) (g k)⟩

private lemma continuous_rescaleHomTotal (d : ℕ) :
    Continuous (fun p : I × NerveTotal (Diff d) => rescaleHomTotal d p.1 p.2) := by
  have hcont_n : ∀ n : ℕ,
      Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) =>
        rescaleHomTotal d p.1 ⟨n, p.2⟩) := by
    intro n
    have hp_t : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hp_g : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.2) :=
      continuous_snd.comp continuous_snd
    refine continuous_sigmaMk.comp (hp_t.prodMk ?_)
    refine continuous_pi fun k => ?_
    have hgk : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) => p.2.2 k) :=
      (continuous_apply k).comp hp_g
    have hpt : Continuous (fun p : I × (StdSimplex n × (Fin n → Diff d)) =>
        pt p.2.1 p.2.2 k.castSucc) :=
      (continuous_pt d n k.castSucc).comp continuous_snd
    exact (continuous_rescale d).comp ((continuous_fst.prodMk hpt).prodMk hgk)
  let curried : NerveTotal (Diff d) → C(I, NerveTotal (Diff d)) := fun x =>
    ⟨fun s => rescaleHomTotal d s x, by
      rcases x with ⟨n, p⟩
      exact (hcont_n n).comp (continuous_id.prodMk continuous_const)⟩
  have hcurried : Continuous curried := by
    rw [continuous_sigma_iff]
    intro n
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((hcont_n n).comp continuous_swap)
  have huncurry := ContinuousMap.continuous_uncurry_of_continuous ⟨curried, hcurried⟩
  exact huncurry.comp continuous_swap

private lemma rescaleHomTotal_rel {d m n : ℕ} (s : I) (α : Fin (m + 1) →o Fin (n + 1))
    (t : StdSimplex m) (g : Fin n → Diff d) :
    rescaleHomTotal d s ⟨m, t, nerveMap α g⟩ =
      ⟨m, t, nerveMap α (rescaleHomTotal d s ⟨n, simplexMap α t, g⟩).2.2⟩ := by
  simp only [rescaleHomTotal]
  congr 1
  congr 1
  exact cocycle_nerveMap (fun x f => rescale s x f) (rescale_self_one s)
    (fun x h f => rescale_mul s x h f) α t g

private lemma conjHomTotal_zero (d : ℕ) (x : NerveTotal (Diff d)) :
    conjHomTotal d 0 x = x := by
  rcases x with ⟨n, t, g⟩
  simp only [conjHomTotal]
  congr 1
  congr 1
  funext k
  simpa using conjTrans_zero (g k)

private lemma conjHomTotal_one_eq_rescale_one (d : ℕ) (x : NerveTotal (Diff d)) :
    conjHomTotal d 1 x = rescaleHomTotal d 1 x := by
  rcases x with ⟨n, t, g⟩
  simp only [conjHomTotal, rescaleHomTotal]
  congr 1
  congr 1
  funext k
  simpa using (rescale_one (pt t g k.castSucc) (g k)).symm

private lemma rescaleHomTotal_zero (d : ℕ) (x : NerveTotal (Diff d)) :
    rescaleHomTotal d 0 x = inclTotal d (retractTotal d x) := by
  rcases x with ⟨n, t, g⟩
  simp only [rescaleHomTotal, inclTotal, retractTotal]
  congr 1
  congr 1
  funext k
  exact rescale_zero (pt t g k.castSucc) (g k)

private lemma buildFatEquiv (d : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (FatRealization (Diff d)) (FatRealization (GLR d)),
      (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
      (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x) := by
  have hret_rel : ∀ a b : NerveTotal (Diff d), FatRel (Diff d) a b →
      Quot.mk (FatRel (GLR d)) (retractTotal d a) =
        Quot.mk (FatRel (GLR d)) (retractTotal d b) := by
    intro a b hab
    cases hab with
    | step α t g =>
        rw [retractTotal_rel α.toOrderHom t g]
        exact Quot.sound (FatRel.step α t (retractTotal d ⟨_, simplexMap α.toOrderHom t, g⟩).2.2)
  have hincl_rel : ∀ a b : NerveTotal (GLR d), FatRel (GLR d) a b →
      Quot.mk (FatRel (Diff d)) (inclTotal d a) =
        Quot.mk (FatRel (Diff d)) (inclTotal d b) := by
    intro a b hab
    cases hab with
    | step α t A =>
        rw [inclTotal_rel α.toOrderHom t A]
        exact Quot.sound (FatRel.step α t (inclTotal d ⟨_, simplexMap α.toOrderHom t, A⟩).2.2)
  let f : C(FatRealization (Diff d), FatRealization (GLR d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (retractTotal d x)) hret_rel,
     continuous_quot_lift hret_rel (continuous_quot_mk.comp (continuous_retractTotal d))⟩
  let ι : C(FatRealization (GLR d), FatRealization (Diff d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (inclTotal d x)) hincl_rel,
     continuous_quot_lift hincl_rel (continuous_quot_mk.comp (continuous_inclTotal d))⟩
  have hconj_rel : ∀ (u : I) (a b : NerveTotal (Diff d)), FatRel (Diff d) a b →
      Quot.mk (FatRel (Diff d)) (conjHomTotal d u a) =
        Quot.mk (FatRel (Diff d)) (conjHomTotal d u b) := by
    intro u a b hab
    cases hab with
    | step α t g =>
        rw [conjHomTotal_rel u α.toOrderHom t g]
        exact Quot.sound (FatRel.step α t
          (conjHomTotal d u ⟨_, simplexMap α.toOrderHom t, g⟩).2.2)
  have hres_rel : ∀ (s : I) (a b : NerveTotal (Diff d)), FatRel (Diff d) a b →
      Quot.mk (FatRel (Diff d)) (rescaleHomTotal d s a) =
        Quot.mk (FatRel (Diff d)) (rescaleHomTotal d s b) := by
    intro s a b hab
    cases hab with
    | step α t g =>
        rw [rescaleHomTotal_rel s α.toOrderHom t g]
        exact Quot.sound (FatRel.step α t
          (rescaleHomTotal d s ⟨_, simplexMap α.toOrderHom t, g⟩).2.2)
  let mid : C(FatRealization (Diff d), FatRealization (Diff d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (rescaleHomTotal d 1 x)) (hres_rel 1),
     continuous_quot_lift (hres_rel 1)
       (continuous_quot_mk.comp ((continuous_rescaleHomTotal d).comp
         (continuous_const.prodMk continuous_id)))⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id (FatRealization (Diff d))) mid :=
    { toFun := fun p => Quot.lift (fun x => Quot.mk _ (conjHomTotal d p.1 x)) (hconj_rel p.1) p.2
      continuous_toFun := continuous_homotopy_lift
        (fun u x => Quot.mk _ (conjHomTotal d u x))
        (continuous_quot_mk.comp (continuous_conjHomTotal d)) hconj_rel
      map_zero_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (conjHomTotal d 0 x) = Quot.mk _ x
        rw [conjHomTotal_zero]
      map_one_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (conjHomTotal d 1 x) = Quot.mk _ (rescaleHomTotal d 1 x)
        rw [conjHomTotal_one_eq_rescale_one] }
  let H₂ : ContinuousMap.Homotopy (ι.comp f) mid :=
    { toFun := fun p => Quot.lift (fun x => Quot.mk _ (rescaleHomTotal d p.1 x)) (hres_rel p.1) p.2
      continuous_toFun := continuous_homotopy_lift
        (fun s x => Quot.mk _ (rescaleHomTotal d s x))
        (continuous_quot_mk.comp (continuous_rescaleHomTotal d)) hres_rel
      map_zero_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (rescaleHomTotal d 0 x) = Quot.mk _ (inclTotal d (retractTotal d x))
        rw [rescaleHomTotal_zero]
      map_one_left := fun q => Quot.inductionOn q fun _ => rfl }
  have hcomp_id : f.comp ι = ContinuousMap.id (FatRealization (GLR d)) := by
    ext q
    refine Quot.inductionOn q fun x => ?_
    change Quot.mk _ (retractTotal d (inclTotal d x)) = Quot.mk _ x
    rw [retractTotal_inclTotal]
  let e : ContinuousMap.HomotopyEquiv (FatRealization (Diff d)) (FatRealization (GLR d)) :=
    { toFun := f
      invFun := ι
      left_inv := ⟨H₂.trans H₁.symm⟩
      right_inv := by rw [hcomp_id] }
  refine ⟨e, fun _ => rfl, fun x => ?_⟩
  change Quot.mk _ (retractTotal d (inclTotal d x)) = Quot.mk _ x
  rw [retractTotal_inclTotal]

private lemma buildThinEquiv (d : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (ThinRealization (Diff d)) (ThinRealization (GLR d)),
      (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
      (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x) := by
  have hret_rel : ∀ a b : NerveTotal (Diff d), ThinRel (Diff d) a b →
      Quot.mk (ThinRel (GLR d)) (retractTotal d a) =
        Quot.mk (ThinRel (GLR d)) (retractTotal d b) := by
    intro a b hab
    cases hab with
    | step α t g =>
        rw [retractTotal_rel α t g]
        exact Quot.sound (ThinRel.step α t (retractTotal d ⟨_, simplexMap α t, g⟩).2.2)
  have hincl_rel : ∀ a b : NerveTotal (GLR d), ThinRel (GLR d) a b →
      Quot.mk (ThinRel (Diff d)) (inclTotal d a) =
        Quot.mk (ThinRel (Diff d)) (inclTotal d b) := by
    intro a b hab
    cases hab with
    | step α t A =>
        rw [inclTotal_rel α t A]
        exact Quot.sound (ThinRel.step α t (inclTotal d ⟨_, simplexMap α t, A⟩).2.2)
  let f : C(ThinRealization (Diff d), ThinRealization (GLR d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (retractTotal d x)) hret_rel,
     continuous_quot_lift hret_rel (continuous_quot_mk.comp (continuous_retractTotal d))⟩
  let ι : C(ThinRealization (GLR d), ThinRealization (Diff d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (inclTotal d x)) hincl_rel,
     continuous_quot_lift hincl_rel (continuous_quot_mk.comp (continuous_inclTotal d))⟩
  have hconj_rel : ∀ (u : I) (a b : NerveTotal (Diff d)), ThinRel (Diff d) a b →
      Quot.mk (ThinRel (Diff d)) (conjHomTotal d u a) =
        Quot.mk (ThinRel (Diff d)) (conjHomTotal d u b) := by
    intro u a b hab
    cases hab with
    | step α t g =>
        rw [conjHomTotal_rel u α t g]
        exact Quot.sound (ThinRel.step α t (conjHomTotal d u ⟨_, simplexMap α t, g⟩).2.2)
  have hres_rel : ∀ (s : I) (a b : NerveTotal (Diff d)), ThinRel (Diff d) a b →
      Quot.mk (ThinRel (Diff d)) (rescaleHomTotal d s a) =
        Quot.mk (ThinRel (Diff d)) (rescaleHomTotal d s b) := by
    intro s a b hab
    cases hab with
    | step α t g =>
        rw [rescaleHomTotal_rel s α t g]
        exact Quot.sound (ThinRel.step α t (rescaleHomTotal d s ⟨_, simplexMap α t, g⟩).2.2)
  let mid : C(ThinRealization (Diff d), ThinRealization (Diff d)) :=
    ⟨Quot.lift (fun x => Quot.mk _ (rescaleHomTotal d 1 x)) (hres_rel 1),
     continuous_quot_lift (hres_rel 1)
       (continuous_quot_mk.comp ((continuous_rescaleHomTotal d).comp
         (continuous_const.prodMk continuous_id)))⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id (ThinRealization (Diff d))) mid :=
    { toFun := fun p => Quot.lift (fun x => Quot.mk _ (conjHomTotal d p.1 x)) (hconj_rel p.1) p.2
      continuous_toFun := continuous_homotopy_lift
        (fun u x => Quot.mk _ (conjHomTotal d u x))
        (continuous_quot_mk.comp (continuous_conjHomTotal d)) hconj_rel
      map_zero_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (conjHomTotal d 0 x) = Quot.mk _ x
        rw [conjHomTotal_zero]
      map_one_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (conjHomTotal d 1 x) = Quot.mk _ (rescaleHomTotal d 1 x)
        rw [conjHomTotal_one_eq_rescale_one] }
  let H₂ : ContinuousMap.Homotopy (ι.comp f) mid :=
    { toFun := fun p => Quot.lift (fun x => Quot.mk _ (rescaleHomTotal d p.1 x)) (hres_rel p.1) p.2
      continuous_toFun := continuous_homotopy_lift
        (fun s x => Quot.mk _ (rescaleHomTotal d s x))
        (continuous_quot_mk.comp (continuous_rescaleHomTotal d)) hres_rel
      map_zero_left := fun q => Quot.inductionOn q fun x => by
        change Quot.mk _ (rescaleHomTotal d 0 x) = Quot.mk _ (inclTotal d (retractTotal d x))
        rw [rescaleHomTotal_zero]
      map_one_left := fun q => Quot.inductionOn q fun _ => rfl }
  have hcomp_id : f.comp ι = ContinuousMap.id (ThinRealization (GLR d)) := by
    ext q
    refine Quot.inductionOn q fun x => ?_
    change Quot.mk _ (retractTotal d (inclTotal d x)) = Quot.mk _ x
    rw [retractTotal_inclTotal]
  let e : ContinuousMap.HomotopyEquiv (ThinRealization (Diff d)) (ThinRealization (GLR d)) :=
    { toFun := f
      invFun := ι
      left_inv := ⟨H₂.trans H₁.symm⟩
      right_inv := by rw [hcomp_id] }
  refine ⟨e, fun _ => rfl, fun x => ?_⟩
  change Quot.mk _ (retractTotal d (inclTotal d x)) = Quot.mk _ x
  rw [retractTotal_inclTotal]

private theorem solution_body :
    ∀ d : ℕ,
      IsTopologicalGroup (GLR d) ∧
      IsTopologicalGroup (Diff d) ∧
      (∃ e : ContinuousMap.HomotopyEquiv
          (FatRealization (Diff d)) (FatRealization (GLR d)),
        (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
        (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x)) ∧
      (∃ e : ContinuousMap.HomotopyEquiv
          (ThinRealization (Diff d)) (ThinRealization (GLR d)),
        (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
        (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x)) := by
  intro d
  refine ⟨isTopologicalGroup_GLR d, isTopologicalGroup_Diff d, ?_, ?_⟩
  · exact buildFatEquiv d
  · exact buildThinEquiv d

end OMA.MO500484Proof

theorem OMA.solution : type_of% @OMA.S_mo_500484.main :=
  OMA.MO500484Proof.solution_body
