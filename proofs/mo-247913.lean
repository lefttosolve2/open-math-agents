import OMAStatements.S_mo_247913
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory CategoryTheory.Limits OMA.S_mo_247913
open scoped Manifold ContDiff Topology

namespace Mo247913Proof

/-! ### Section 1: Euclidean charts, basic manifolds, and manifold builder -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem inf_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by intro h; cases h

private theorem hom_ext {M N : SmoothMan} {f g : M ⟶ N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f with | mk ff hf =>
  cases g with | mk fg hg =>
  have hfg : ff = fg := funext h
  subst hfg
  rfl

private theorem comp_toFun {L M N : SmoothMan} (f : L ⟶ M) (g : M ⟶ N) (x : L.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) :=
  rfl

private abbrev eucMan (n : ℕ) : SmoothMan where
  carrier := Euc n
  dim := n

private instance instChartedPEmpty : ChartedSpace (Euc 0) PEmpty where
  atlas := ∅
  chartAt x := x.elim
  mem_chart_source x := x.elim
  chart_mem_atlas x := x.elim

private instance instManifoldPEmpty : IsManifold (𝓡 0) ∞ PEmpty where
  compatible := fun {_ _} he _ => he.elim

private abbrev emptyMan : SmoothMan where
  carrier := PEmpty
  dim := 0

private def constHom (M N : SmoothMan) (y : N.carrier) : M ⟶ N where
  toFun _ := y
  contMDiff_toFun := contMDiff_const

private def emptyHom (M N : SmoothMan) [IsEmpty M.carrier] : M ⟶ N where
  toFun x := (IsEmpty.false x).elim
  contMDiff_toFun x := (IsEmpty.false x).elim

private theorem contMDiffAt_euc_iff {M N : SmoothMan} {f : M.carrier → N.carrier}
    {x : M.carrier} :
    ContMDiffAt (𝓡 M.dim) (𝓡 N.dim) ∞ f x ↔
      ContinuousAt f x ∧
        ContDiffAt ℝ ∞
          (chartAt (Euc N.dim) (f x) ∘ f ∘ (chartAt (Euc M.dim) x).symm)
          (chartAt (Euc M.dim) x x) := by
  rw [contMDiffAt_iff]
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]

private theorem contDiffAt_in_charts {M N : SmoothMan} (f : M ⟶ N) (x : M.carrier) :
    ContDiffAt ℝ ∞
      (chartAt (Euc N.dim) (f.toFun x) ∘ f.toFun ∘ (chartAt (Euc M.dim) x).symm)
      (chartAt (Euc M.dim) x x) :=
  (contMDiffAt_euc_iff.1 (f.contMDiff_toFun x)).2

private theorem atlas_contMDiffAt {M : SmoothMan}
    {c : OpenPartialHomeomorph M.carrier (Euc M.dim)}
    (hc : c ∈ atlas (Euc M.dim) M.carrier) {x : M.carrier} (hx : x ∈ c.source) :
    ContMDiffAt (𝓡 M.dim) (𝓡 M.dim) ∞ c x :=
  (contMDiffOn_of_mem_maximalAtlas
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 M.dim)) hc) x hx).contMDiffAt
    (c.open_source.mem_nhds hx)

private theorem atlas_symm_contMDiffAt {M : SmoothMan}
    {c : OpenPartialHomeomorph M.carrier (Euc M.dim)}
    (hc : c ∈ atlas (Euc M.dim) M.carrier) {u : Euc M.dim} (hu : u ∈ c.target) :
    ContMDiffAt (𝓡 M.dim) (𝓡 M.dim) ∞ c.symm u :=
  (contMDiffOn_symm_of_mem_maximalAtlas
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 M.dim)) hc) u hu).contMDiffAt
    (c.open_target.mem_nhds hu)

private theorem contDiffOn_in_charts {M N : SmoothMan} (f : M ⟶ N)
    {cM : OpenPartialHomeomorph M.carrier (Euc M.dim)}
    {cN : OpenPartialHomeomorph N.carrier (Euc N.dim)}
    (hcM : cM ∈ atlas (Euc M.dim) M.carrier) (hcN : cN ∈ atlas (Euc N.dim) N.carrier) :
    ContDiffOn ℝ ∞ (cN ∘ f.toFun ∘ cM.symm)
      (cM.target ∩ cM.symm ⁻¹' (f.toFun ⁻¹' cN.source)) := by
  intro u hu
  have h1 : ContMDiffAt (𝓡 M.dim) (𝓡 M.dim) ∞ cM.symm u :=
    atlas_symm_contMDiffAt hcM hu.1
  have h2 : ContMDiffAt (𝓡 M.dim) (𝓡 N.dim) ∞ f.toFun (cM.symm u) :=
    f.contMDiff_toFun (cM.symm u)
  have h3 : ContMDiffAt (𝓡 N.dim) (𝓡 N.dim) ∞ cN (f.toFun (cM.symm u)) :=
    atlas_contMDiffAt hcN hu.2
  exact ((h3.comp u (h2.comp u h1)).contDiffAt).contDiffWithinAt

private theorem mfderiv_in_charts {M N : SmoothMan} (f : M ⟶ N) (x : M.carrier) :
    (mfderiv (𝓡 M.dim) (𝓡 N.dim) f.toFun x : Euc M.dim →L[ℝ] Euc N.dim) =
      fderiv ℝ
        (chartAt (Euc N.dim) (f.toFun x) ∘ f.toFun ∘ (chartAt (Euc M.dim) x).symm)
        (chartAt (Euc M.dim) x x) := by
  have hmd : MDifferentiableAt (𝓡 M.dim) (𝓡 N.dim) f.toFun x :=
    (f.contMDiff_toFun x).mdifferentiableAt inf_ne_zero
  simp only [mfderiv, hmd, reduceIte, writtenInExtChartAt, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id]
  rfl

private abbrev mkSmoothManOfCharts (X : Type) (d : ℕ) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] (ch : X → OpenPartialHomeomorph X (Euc d))
    (hmem : ∀ x, x ∈ (ch x).source)
    (htrans : ∀ x y : X, ContDiffOn ℝ ∞ (ch y ∘ (ch x).symm)
      ((ch x).target ∩ (ch x).symm ⁻¹' (ch y).source)) : SmoothMan :=
  letI : ChartedSpace (Euc d) X :=
    { atlas := Set.range ch
      chartAt := ch
      mem_chart_source := hmem
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : IsManifold (𝓡 d) ∞ X :=
    { compatible := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
        refine ⟨?_, ?_⟩
        · change ContDiffOn ℝ ∞ ((𝓡 d) ∘ ((ch y ∘ (ch x).symm) ∘ (𝓡 d).symm))
            ((𝓡 d).symm ⁻¹' ((ch x).target ∩ (ch x).symm ⁻¹' (ch y).source) ∩ Set.range (𝓡 d))
          simpa using htrans x y
        · change ContDiffOn ℝ ∞ ((𝓡 d) ∘ ((ch x ∘ (ch y).symm) ∘ (𝓡 d).symm))
            ((𝓡 d).symm ⁻¹' ((ch y).target ∩ (ch y).symm ⁻¹' (ch x).source) ∩ Set.range (𝓡 d))
          simpa using htrans y x }
  { carrier := X, dim := d }

private noncomputable def flatLinearEquiv (a b : ℕ) : (Euc a × Euc b) ≃ₗ[ℝ] Euc (a + b) where
  toFun p := WithLp.toLp 2 (Fin.addCases (fun i => p.1.ofLp i) (fun j => p.2.ofLp j))
  map_add' p q := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  map_smul' c p := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  invFun v :=
    (WithLp.toLp 2 (fun i => v.ofLp (Fin.castAdd b i)),
     WithLp.toLp 2 (fun j => v.ofLp (Fin.natAdd a j)))
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> (ext i; simp)
  right_inv v := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

private noncomputable def flatEquiv (a b : ℕ) : (Euc a × Euc b) ≃L[ℝ] Euc (a + b) :=
  (flatLinearEquiv a b).toContinuousLinearEquiv

/-! ### Section 2: `C^∞` local submersion normal form via the Inverse Function Theorem -/

private theorem exists_cle_of_norm_sub_id_lt_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A : W →L[ℝ] W}
    (hA : ‖A - ContinuousLinearMap.id ℝ W‖ < 1) :
    ∃ e : W ≃L[ℝ] W, (e : W →L[ℝ] W) = A := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hne
    have h1 : (A - ContinuousLinearMap.id ℝ W) v = -v := by
      change A v - v = -v
      have : A v = 0 := hv
      rw [this, zero_sub]
    have h2 : ‖v‖ ≤ ‖A - ContinuousLinearMap.id ℝ W‖ * ‖v‖ := by
      calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
        _ = ‖(A - ContinuousLinearMap.id ℝ W) v‖ := by rw [h1]
        _ ≤ ‖A - ContinuousLinearMap.id ℝ W‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
    have h3 : ‖A - ContinuousLinearMap.id ℝ W‖ * ‖v‖ < 1 * ‖v‖ :=
      mul_lt_mul_of_pos_right hA hvpos
    linarith
  have hsurj : Function.Surjective A.toLinearMap :=
    LinearMap.injective_iff_surjective.1 hinj
  let e : W ≃L[ℝ] W :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  ext v; rfl

private structure LocalSubmersionData {k m : ℕ} (F : Euc k → Euc m) (U : Set (Euc k))
    (x₀ : Euc k) where
  Φ : (Euc m × Euc (k - m)) ≃L[ℝ] Euc k
  e : OpenPartialHomeomorph (Euc m × Euc (k - m)) (Euc m × Euc (k - m))
  zero_mem_source : (0 : Euc m × Euc (k - m)) ∈ e.source
  zero_mem_target : (0 : Euc m × Euc (k - m)) ∈ e.target
  source_maps : ∀ r ∈ e.source, x₀ + Φ r ∈ U
  apply_eq : ∀ r ∈ e.source, e r = (F (x₀ + Φ r) - F x₀, r.2)
  contDiffOn_symm : ContDiffOn ℝ ∞ e.symm e.target
  inv_eq : ∀ q ∈ e.target, F (x₀ + Φ (e.symm q)) = F x₀ + q.1

private theorem dim_le_of_surjective_clm {k m : ℕ} {L : Euc k →L[ℝ] Euc m}
    (hsurj : Function.Surjective L) : m ≤ k := by
  have hrange : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hsurj
  have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  omega

private noncomputable def mkLocalSubmersionData {k m : ℕ} {F : Euc k → Euc m}
    {U : Set (Euc k)} {x₀ : Euc k} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (hsurj : Function.Surjective (fderiv ℝ F x₀)) :
    LocalSubmersionData F U x₀ := by
  classical
  let L : Euc k →L[ℝ] Euc m := fderiv ℝ F x₀
  have hmk : m ≤ k := dim_le_of_surjective_clm hsurj
  have hrange : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker_dim : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = k - m := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
    omega
  have hR_ex : ∃ R : Euc m →ₗ[ℝ] Euc k, L.toLinearMap.comp R = LinearMap.id :=
    Module.projective_lifting_property L.toLinearMap LinearMap.id hsurj
  let R : Euc m →L[ℝ] Euc k := (Classical.choose hR_ex).toContinuousLinearMap
  have hLR : ∀ y : Euc m, L (R y) = y := fun y =>
    LinearMap.congr_fun (Classical.choose_spec hR_ex) y
  let Kequiv : Euc (k - m) ≃ₗ[ℝ] LinearMap.ker L.toLinearMap :=
    LinearEquiv.ofFinrankEq (Euc (k - m)) (LinearMap.ker L.toLinearMap)
      (by rw [finrank_euclideanSpace_fin, hker_dim])
  let K : Euc (k - m) →L[ℝ] Euc k :=
    ((LinearMap.ker L.toLinearMap).subtype.comp Kequiv.toLinearMap).toContinuousLinearMap
  have hLK : ∀ z : Euc (k - m), L (K z) = 0 := fun z => (Kequiv z).2
  let W := Euc m × Euc (k - m)
  let Φclm : W →L[ℝ] Euc k :=
    R.comp (ContinuousLinearMap.fst ℝ (Euc m) (Euc (k - m))) +
      K.comp (ContinuousLinearMap.snd ℝ (Euc m) (Euc (k - m)))
  have hΦinj : Function.Injective Φclm.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, z⟩ h0
    have h0' : R y + K z = 0 := h0
    have hy : y = 0 := by
      have := congrArg L h0'
      rw [map_add, hLR, hLK, add_zero, map_zero] at this
      exact this
    subst hy
    rw [map_zero, zero_add] at h0'
    have hz : Kequiv z = 0 := Subtype.ext h0'
    exact Prod.ext rfl (Kequiv.injective (by simpa using hz))
  have hΦfin : Module.finrank ℝ W = Module.finrank ℝ (Euc k) := by
    simp only [W, Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  have hΦsurj : Function.Surjective Φclm.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hΦfin).1 hΦinj
  let Φ : W ≃L[ℝ] Euc k :=
    (LinearEquiv.ofBijective Φclm.toLinearMap ⟨hΦinj, hΦsurj⟩).toContinuousLinearEquiv
  have hLΦ : ∀ r : W, L (Φ r) = r.1 := fun r => by
    change L (R r.1 + K r.2) = r.1
    rw [map_add, hLR, hLK, add_zero]
  let tr : W → Euc k := fun r => x₀ + Φ r
  have htr_smooth : ContDiff ℝ ∞ tr :=
    contDiff_const.add Φ.contDiff
  let U₀ : Set W := tr ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage htr_smooth.continuous
  have h0U₀ : (0 : W) ∈ U₀ := by
    change x₀ + Φ 0 ∈ U
    simpa using hx₀
  let G : W → W := fun r => (F (tr r) - F x₀, r.2)
  have hG : ContDiffOn ℝ ∞ G U₀ :=
    ((hF.comp htr_smooth.contDiffOn (fun _ hr => hr)).sub contDiffOn_const).prodMk
      contDiff_snd.contDiffOn
  have hG0 : ContDiffAt ℝ ∞ G 0 := hG.contDiffAt (hU₀.mem_nhds h0U₀)
  have hF0 : HasFDerivAt F L x₀ :=
    ((hF.contDiffAt (hU.mem_nhds hx₀)).differentiableAt inf_ne_zero).hasFDerivAt
  have htr0 : HasFDerivAt tr (Φ : W →L[ℝ] Euc k) 0 :=
    (Φ : W →L[ℝ] Euc k).hasFDerivAt.const_add x₀
  have hFtr0 : HasFDerivAt (fun r : W => F (tr r) - F x₀)
      (L.comp (Φ : W →L[ℝ] Euc k)) 0 := by
    have hF0' : HasFDerivAt F L (tr 0) := by
      have : tr 0 = x₀ := by simp [tr]
      rwa [this]
    exact (hF0'.comp 0 htr0).sub_const (F x₀)
  have hG'0 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ W : W ≃L[ℝ] W) : W →L[ℝ] W) 0 := by
    have hraw := hFtr0.prodMk (ContinuousLinearMap.snd ℝ (Euc m) (Euc (k - m))).hasFDerivAt
    have hclm : ((ContinuousLinearEquiv.refl ℝ W : W ≃L[ℝ] W) : W →L[ℝ] W) =
        (L.comp (Φ : W →L[ℝ] Euc k)).prod
          (ContinuousLinearMap.snd ℝ (Euc m) (Euc (k - m))) :=
      ContinuousLinearMap.ext fun r => Prod.ext (hLΦ r).symm rfl
    rwa [hclm]
  let e₀ : OpenPartialHomeomorph W W := hG0.toOpenPartialHomeomorph G hG'0 inf_ne_zero
  have hG_fderiv_cont : ContinuousOn (fderiv ℝ G) U₀ :=
    hG.continuousOn_fderiv_of_isOpen hU₀ (by simp)
  have hball_open : IsOpen {A : W →L[ℝ] W | ‖A - ContinuousLinearMap.id ℝ W‖ < 1} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  let U₁ : Set W := U₀ ∩ fderiv ℝ G ⁻¹' {A : W →L[ℝ] W | ‖A - ContinuousLinearMap.id ℝ W‖ < 1}
  have hU₁ : IsOpen U₁ := hG_fderiv_cont.isOpen_inter_preimage hU₀ hball_open
  have h0U₁ : (0 : W) ∈ U₁ := by
    refine ⟨h0U₀, ?_⟩
    change ‖fderiv ℝ G 0 - ContinuousLinearMap.id ℝ W‖ < 1
    rw [hG'0.fderiv]
    have hzero : ((ContinuousLinearEquiv.refl ℝ W : W ≃L[ℝ] W) : W →L[ℝ] W) -
        ContinuousLinearMap.id ℝ W = 0 := ContinuousLinearMap.ext fun _ => sub_self _
    rw [hzero, norm_zero]
    exact zero_lt_one
  let e : OpenPartialHomeomorph W W := e₀.restrOpen U₁ hU₁
  have h0src : (0 : W) ∈ e.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hG0 hG'0 inf_ne_zero, h0U₁⟩
  have hG_zero : G 0 = 0 := Prod.ext (by simp [G, tr]) rfl
  have h0tgt : (0 : W) ∈ e.target := by
    have hm : G 0 ∈ e.target := e.map_source h0src
    rwa [hG_zero] at hm
  have hsymm : ContDiffOn ℝ ∞ e.symm e.target := by
    intro q hq
    have hr : e.symm q ∈ e.source := e.map_target hq
    have hre₀ : e.symm q ∈ e₀.source := hr.1
    have hrU₀ : e.symm q ∈ U₀ := hr.2.1
    have hrnorm : ‖fderiv ℝ G (e.symm q) - ContinuousLinearMap.id ℝ W‖ < 1 := hr.2.2
    obtain ⟨A, hA⟩ := exists_cle_of_norm_sub_id_lt_one hrnorm
    have hGr : ContDiffAt ℝ ∞ G (e.symm q) := hG.contDiffAt (hU₀.mem_nhds hrU₀)
    have hG'r : HasFDerivAt G (A : W →L[ℝ] W) (e.symm q) := by
      rw [hA]
      exact (hGr.differentiableAt inf_ne_zero).hasFDerivAt
    have hqe₀ : q ∈ e₀.target := by
      have hqq : e₀ (e.symm q) = q := e.right_inv hq
      rw [← hqq]
      exact e₀.map_source hre₀
    have hfeq : e₀ (e₀.symm q) = q := e₀.right_inv hqe₀
    have hcs : ContDiffAt ℝ ∞ e₀.symm q :=
      e₀.contDiffAt_symm hqe₀ (by simpa [e, e₀] using hG'r) (by simpa [e, e₀] using hGr)
    exact hcs.contDiffWithinAt
  have hinv : ∀ q ∈ e.target, F (x₀ + Φ (e.symm q)) = F x₀ + q.1 := by
    intro q hq
    have hreq : G (e.symm q) = q := e.right_inv hq
    have h1 : F (x₀ + Φ (e.symm q)) - F x₀ = q.1 := congrArg Prod.fst hreq
    rw [← h1, add_sub_cancel]
  exact
    { Φ := Φ
      e := e
      zero_mem_source := h0src
      zero_mem_target := h0tgt
      source_maps := fun _ hr => hr.2.1
      apply_eq := fun _ _ => rfl
      contDiffOn_symm := hsymm
      inv_eq := hinv }

/-! ### Section 3: Local smooth sections, fiber products, and regular epimorphisms -/

private theorem exists_local_smooth_section {E B : SmoothMan} {f : E ⟶ B}
    (hf : IsSubmersion f) (e₀ : E.carrier) :
    ∃ (V : Set B.carrier) (σ : B.carrier → E.carrier),
      IsOpen V ∧ f.toFun e₀ ∈ V ∧ ContMDiffOn (𝓡 B.dim) (𝓡 E.dim) ∞ σ V ∧
        ∀ b ∈ V, f.toFun (σ b) = b := by
  let b₀ := f.toFun e₀
  let cE := chartAt (Euc E.dim) e₀
  let cB := chartAt (Euc B.dim) b₀
  let x₀ := cE e₀
  let y₀ := cB b₀
  let U : Set (Euc E.dim) := cE.target ∩ cE.symm ⁻¹' (f.toFun ⁻¹' cB.source)
  have hU : IsOpen U :=
    (f.contMDiff_toFun.continuous.comp_continuousOn cE.continuousOn_symm).isOpen_inter_preimage
      cE.open_target cB.open_source
  have hx₀ : x₀ ∈ U :=
    ⟨cE.map_source (mem_chart_source _ e₀), by
      change f.toFun (cE.symm (cE e₀)) ∈ cB.source
      rw [cE.left_inv (mem_chart_source _ e₀)]
      exact mem_chart_source _ b₀⟩
  let F : Euc E.dim → Euc B.dim := cB ∘ f.toFun ∘ cE.symm
  have hF : ContDiffOn ℝ ∞ F U :=
    contDiffOn_in_charts f (chart_mem_atlas _ e₀) (chart_mem_atlas _ b₀)
  have hsurj : Function.Surjective (fderiv ℝ F x₀) := by
    rw [← mfderiv_in_charts f e₀]; exact hf e₀
  let D := mkLocalSubmersionData hU hx₀ hF hsurj
  let η : Euc B.dim → Euc B.dim × Euc (E.dim - B.dim) := fun y => (y - y₀, 0)
  have hη : ContDiff ℝ ∞ η := (contDiff_id.sub contDiff_const).prodMk contDiff_const
  let V : Set B.carrier := cB.source ∩ (η ∘ cB) ⁻¹' D.e.target
  have hV : IsOpen V :=
    (hη.continuous.comp_continuousOn cB.continuousOn).isOpen_inter_preimage
      cB.open_source D.e.open_target
  have hb₀V : b₀ ∈ V :=
    ⟨mem_chart_source _ b₀, by simpa [η, y₀, Prod.mk_zero_zero] using D.zero_mem_target⟩
  let ψ : Euc B.dim → Euc E.dim := fun y => x₀ + D.Φ (D.e.symm (η y))
  let σ : B.carrier → E.carrier := fun b => cE.symm (ψ (cB b))
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (η ⁻¹' D.e.target) :=
    contDiffOn_const.add
      (D.Φ.contDiff.comp_contDiffOn (D.contDiffOn_symm.comp hη.contDiffOn (fun _ h => h)))
  have hψ_maps : ∀ y ∈ η ⁻¹' D.e.target, ψ y ∈ U := fun y hy =>
    D.source_maps _ (D.e.map_target hy)
  have hσ_smooth : ContMDiffOn (𝓡 B.dim) (𝓡 E.dim) ∞ σ V := by
    intro b hb
    have h1 : ContMDiffAt (𝓡 B.dim) (𝓡 B.dim) ∞ cB b :=
      atlas_contMDiffAt (chart_mem_atlas _ b₀) hb.1
    have h2 : ContMDiffAt (𝓡 B.dim) (𝓡 E.dim) ∞ ψ (cB b) :=
      (hψ_smooth.contDiffAt ((D.e.open_target.preimage hη.continuous).mem_nhds hb.2)).contMDiffAt
    have h3 : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ cE.symm (ψ (cB b)) :=
      atlas_symm_contMDiffAt (chart_mem_atlas _ e₀) (hψ_maps (cB b) hb.2).1
    exact (h3.comp b (h2.comp b h1)).contMDiffWithinAt
  have hσ_sec : ∀ b ∈ V, f.toFun (σ b) = b := by
    intro b hb
    have hmemU : ψ (cB b) ∈ U := hψ_maps (cB b) hb.2
    have hfs : f.toFun (σ b) ∈ cB.source := hmemU.2
    have hFeq : F (ψ (cB b)) = cB b := by
      have h1 := D.inv_eq (η (cB b)) hb.2
      have hFx₀ : F x₀ = y₀ := by
        simp only [F, Function.comp_apply, x₀, cE.left_inv (mem_chart_source _ e₀), b₀, y₀]
      simp only [ψ, η] at h1 ⊢
      rw [h1, hFx₀, add_sub_cancel]
    exact cB.injOn hfs hb.1 hFeq
  exact ⟨V, σ, hV, hb₀V, hσ_smooth, hσ_sec⟩

private abbrev FiberCarrier {E B B' : SmoothMan} (f : E ⟶ B) (g : B' ⟶ B) : Type :=
  {p : B'.carrier × E.carrier // g.toFun p.1 = f.toFun p.2}

private structure FiberChartAux {E B B' : SmoothMan} (f : E ⟶ B) (g : B' ⟶ B)
    (p₀ : FiberCarrier f g) where
  chart : OpenPartialHomeomorph (FiberCarrier f g) (Euc (B'.dim + (E.dim - B.dim)))
  mem_source : p₀ ∈ chart.source
  fst_smooth : ContMDiffOn (𝓡 (B'.dim + (E.dim - B.dim))) (𝓡 B'.dim) ∞
    (fun u => (chart.symm u).1.1) chart.target
  snd_smooth : ContMDiffOn (𝓡 (B'.dim + (E.dim - B.dim))) (𝓡 E.dim) ∞
    (fun u => (chart.symm u).1.2) chart.target
  lift_smooth : ∀ {Z : SmoothMan} {α : Z.carrier → B'.carrier} {β : Z.carrier → E.carrier}
    {s : Set Z.carrier} {z : Z.carrier},
    ContMDiffWithinAt (𝓡 Z.dim) (𝓡 B'.dim) ∞ α s z →
    ContMDiffWithinAt (𝓡 Z.dim) (𝓡 E.dim) ∞ β s z →
    ∀ (h : ∀ z', g.toFun (α z') = f.toFun (β z')),
    (⟨(α z, β z), h z⟩ : FiberCarrier f g) ∈ chart.source →
    ContMDiffWithinAt (𝓡 Z.dim) (𝓡 (B'.dim + (E.dim - B.dim))) ∞
      (fun z' => chart ⟨(α z', β z'), h z'⟩) s z
  fst_in_chart : ∀ u ∈ chart.target,
    chartAt (Euc B'.dim) p₀.1.1 (chart.symm u).1.1 =
      ((flatEquiv B'.dim (E.dim - B.dim)).symm u).1

private noncomputable def mkFiberChartAux {E B B' : SmoothMan} (f : E ⟶ B) (g : B' ⟶ B)
    (hf : IsSubmersion f) (p₀ : FiberCarrier f g) : FiberChartAux f g p₀ := by
  classical
  let b'₀ : B'.carrier := p₀.1.1
  let e₀ : E.carrier := p₀.1.2
  let b₀ : B.carrier := f.toFun e₀
  have hgb'₀ : g.toFun b'₀ = b₀ := p₀.2
  let cB' := chartAt (Euc B'.dim) b'₀
  let cE := chartAt (Euc E.dim) e₀
  let cB := chartAt (Euc B.dim) b₀
  let x₀ := cE e₀
  let y₀ := cB b₀
  let UE : Set (Euc E.dim) := cE.target ∩ cE.symm ⁻¹' (f.toFun ⁻¹' cB.source)
  have hUE : IsOpen UE :=
    (f.contMDiff_toFun.continuous.comp_continuousOn cE.continuousOn_symm).isOpen_inter_preimage
      cE.open_target cB.open_source
  have hx₀ : x₀ ∈ UE :=
    ⟨cE.map_source (mem_chart_source _ e₀), by
      change f.toFun (cE.symm (cE e₀)) ∈ cB.source
      rw [cE.left_inv (mem_chart_source _ e₀)]
      exact mem_chart_source _ b₀⟩
  let F : Euc E.dim → Euc B.dim := cB ∘ f.toFun ∘ cE.symm
  have hF : ContDiffOn ℝ ∞ F UE :=
    contDiffOn_in_charts f (chart_mem_atlas _ e₀) (chart_mem_atlas _ b₀)
  have hFx₀ : F x₀ = y₀ := by
    simp only [F, Function.comp_apply, x₀, cE.left_inv (mem_chart_source _ e₀), b₀, y₀]
  have hsurj : Function.Surjective (fderiv ℝ F x₀) := by
    rw [← mfderiv_in_charts f e₀]; exact hf e₀
  let D := mkLocalSubmersionData hUE hx₀ hF hsurj
  let d := B'.dim + (E.dim - B.dim)
  let fl := flatEquiv B'.dim (E.dim - B.dim)
  let ρ : Euc E.dim → Euc B.dim × Euc (E.dim - B.dim) := fun x => D.Φ.symm (x - x₀)
  have hρ : ContDiff ℝ ∞ ρ := D.Φ.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let VB' : Set B'.carrier := cB'.source ∩ g.toFun ⁻¹' cB.source
  have hVB' : IsOpen VB' := cB'.open_source.inter (cB.open_source.preimage g.contMDiff_toFun.continuous)
  let VE : Set E.carrier := cE.source ∩ (ρ ∘ cE) ⁻¹' D.e.source
  have hVE : IsOpen VE :=
    (hρ.continuous.comp_continuousOn cE.continuousOn).isOpen_inter_preimage
      cE.open_source D.e.open_source
  let S : Set (FiberCarrier f g) := {p | p.1.1 ∈ VB' ∧ p.1.2 ∈ VE}
  have hS : IsOpen S :=
    (hVB'.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hVE.preimage (continuous_snd.comp continuous_subtype_val))
  have hp₀S : p₀ ∈ S := by
    refine ⟨⟨mem_chart_source _ b'₀, ?_⟩, ⟨mem_chart_source _ e₀, ?_⟩⟩
    · change g.toFun b'₀ ∈ cB.source; rw [hgb'₀]; exact mem_chart_source _ b₀
    · change ρ (cE e₀) ∈ D.e.source; simpa [ρ, x₀] using D.zero_mem_source
  let UB' : Set (Euc B'.dim) := cB'.target ∩ cB'.symm ⁻¹' (g.toFun ⁻¹' cB.source)
  have hUB' : IsOpen UB' :=
    (g.contMDiff_toFun.continuous.comp_continuousOn cB'.continuousOn_symm).isOpen_inter_preimage
      cB'.open_target cB.open_source
  let Gmap : Euc B'.dim → Euc B.dim := cB ∘ g.toFun ∘ cB'.symm
  have hGmap : ContDiffOn ℝ ∞ Gmap UB' :=
    contDiffOn_in_charts g (chart_mem_atlas _ b'₀) (chart_mem_atlas _ b₀)
  let τ : Euc d → Euc B.dim × Euc (E.dim - B.dim) :=
    fun u => (Gmap (fl.symm u).1 - y₀, (fl.symm u).2)
  let T : Set (Euc d) := {u | (fl.symm u).1 ∈ UB' ∧ τ u ∈ D.e.target}
  have hτ_smooth : ContDiffOn ℝ ∞ τ {u : Euc d | (fl.symm u).1 ∈ UB'} :=
    ((hGmap.comp (contDiff_fst.comp fl.symm.contDiff).contDiffOn (fun _ h => h)).sub
      contDiffOn_const).prodMk (contDiff_snd.comp fl.symm.contDiff).contDiffOn
  have hT : IsOpen T :=
    hτ_smooth.continuousOn.isOpen_inter_preimage
      (hUB'.preimage (continuous_fst.comp fl.symm.continuous)) D.e.open_target
  let toF : FiberCarrier f g → Euc d :=
    fun p => fl (cB' p.1.1, (ρ (cE p.1.2)).2)
  let invE : Euc d → E.carrier :=
    fun u => cE.symm (x₀ + D.Φ (D.e.symm (τ u)))
  have hinv_eq : ∀ u ∈ T, g.toFun (cB'.symm (fl.symm u).1) = f.toFun (invE u) := by
    intro u hu
    have hmemUE : x₀ + D.Φ (D.e.symm (τ u)) ∈ UE := D.source_maps _ (D.e.map_target hu.2)
    have hgs : g.toFun (cB'.symm (fl.symm u).1) ∈ cB.source := hu.1.2
    have hfs : f.toFun (invE u) ∈ cB.source := hmemUE.2
    have hceq : cB (f.toFun (invE u)) = cB (g.toFun (cB'.symm (fl.symm u).1)) := by
      have h1 := D.inv_eq (τ u) hu.2
      simp only [invE, τ, Gmap, Function.comp_apply] at h1 ⊢
      change F (x₀ + D.Φ (D.e.symm (cB (g.toFun (cB'.symm (fl.symm u).1)) - y₀,
        (fl.symm u).2))) = cB (g.toFun (cB'.symm (fl.symm u).1))
      rw [h1, hFx₀, add_sub_cancel]
    exact (cB.injOn hfs hgs hceq).symm
  let invF : Euc d → FiberCarrier f g :=
    fun u => if hu : u ∈ T then ⟨(cB'.symm (fl.symm u).1, invE u), hinv_eq u hu⟩ else p₀
  have hmaps_to : Set.MapsTo toF S T := by
    intro p hp
    have hu1 : cB' p.1.1 ∈ UB' := by
      refine ⟨cB'.map_source hp.1.1, ?_⟩
      change g.toFun (cB'.symm (cB' p.1.1)) ∈ cB.source
      rw [cB'.left_inv hp.1.1]; exact hp.1.2
    have hr : ρ (cE p.1.2) ∈ D.e.source := hp.2.2
    have hx_eq : x₀ + D.Φ (ρ (cE p.1.2)) = cE p.1.2 := by
      simp only [ρ, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    have hDe : D.e (ρ (cE p.1.2)) = (cB (g.toFun p.1.1) - y₀, (ρ (cE p.1.2)).2) := by
      rw [D.apply_eq _ hr, hx_eq, hFx₀]
      simp only [F, Function.comp_apply, cE.left_inv hp.2.1, p.2]
    refine ⟨by simpa only [toF, ContinuousLinearEquiv.symm_apply_apply] using hu1, ?_⟩
    have hτeq : τ (toF p) = D.e (ρ (cE p.1.2)) := by
      simp only [τ, toF, ContinuousLinearEquiv.symm_apply_apply, Gmap, Function.comp_apply,
        cB'.left_inv hp.1.1, hDe]
    rw [hτeq]
    exact D.e.map_source hr
  have hmaps_inv : Set.MapsTo invF T S := by
    intro u hu
    have hif : invF u = ⟨(cB'.symm (fl.symm u).1, invE u), hinv_eq u hu⟩ := dif_pos hu
    rw [hif]
    have hmemUE : x₀ + D.Φ (D.e.symm (τ u)) ∈ UE := D.source_maps _ (D.e.map_target hu.2)
    refine ⟨⟨cB'.map_target hu.1.1, hu.1.2⟩, ⟨cE.map_target hmemUE.1, ?_⟩⟩
    change ρ (cE (invE u)) ∈ D.e.source
    simp only [invE, cE.right_inv hmemUE.1, ρ, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply]
    exact D.e.map_target hu.2
  have hleft : Set.LeftInvOn invF toF S := by
    intro p hp
    have htp : toF p ∈ T := hmaps_to hp
    rw [show invF (toF p) = ⟨(cB'.symm (fl.symm (toF p)).1, invE (toF p)), hinv_eq _ htp⟩
      from dif_pos htp]
    apply Subtype.ext
    apply Prod.ext
    · simp only [toF, ContinuousLinearEquiv.symm_apply_apply, cB'.left_inv hp.1.1]
    · have hr : ρ (cE p.1.2) ∈ D.e.source := hp.2.2
      have hx_eq : x₀ + D.Φ (ρ (cE p.1.2)) = cE p.1.2 := by
        simp only [ρ, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      have hτeq : τ (toF p) = D.e (ρ (cE p.1.2)) := by
        rw [D.apply_eq _ hr, hx_eq, hFx₀]
        simp only [τ, toF, ContinuousLinearEquiv.symm_apply_apply, Gmap, F, Function.comp_apply,
          cB'.left_inv hp.1.1, cE.left_inv hp.2.1, p.2]
      simp only [invE, hτeq, D.e.left_inv hr, hx_eq, cE.left_inv hp.2.1]
  have hright : Set.RightInvOn invF toF T := by
    intro u hu
    rw [show invF u = ⟨(cB'.symm (fl.symm u).1, invE u), hinv_eq u hu⟩ from dif_pos hu]
    have hmemUE : x₀ + D.Φ (D.e.symm (τ u)) ∈ UE := D.source_maps _ (D.e.map_target hu.2)
    have h2 : (D.e.symm (τ u)).2 = (fl.symm u).2 := by
      have h1 := D.apply_eq (D.e.symm (τ u)) (D.e.map_target hu.2)
      rw [D.e.right_inv hu.2] at h1
      exact (congrArg Prod.snd h1).symm
    simp only [toF, cB'.right_inv hu.1.1, invE, cE.right_inv hmemUE.1, ρ, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply, h2, Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcont_to : ContinuousOn toF S := by
    refine fl.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact cB'.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
        (fun _ hp => hp.1.1)
    · exact (continuous_snd.comp hρ.continuous).comp_continuousOn
        (cE.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
          (fun _ hp => hp.2.1))
  have hfst_smooth : ContMDiffOn (𝓡 d) (𝓡 B'.dim) ∞ (fun u : Euc d => cB'.symm (fl.symm u).1) T := by
    intro u hu
    have h1 : ContMDiffAt (𝓡 d) (𝓡 B'.dim) ∞ (fun u : Euc d => (fl.symm u).1) u :=
      (contDiff_fst.comp fl.symm.contDiff).contDiffAt.contMDiffAt
    have h2 : ContMDiffAt (𝓡 B'.dim) (𝓡 B'.dim) ∞ cB'.symm (fl.symm u).1 :=
      atlas_symm_contMDiffAt (chart_mem_atlas _ b'₀) hu.1.1
    exact (h2.comp u h1).contMDiffWithinAt
  have hsnd_smooth : ContMDiffOn (𝓡 d) (𝓡 E.dim) ∞ invE T := by
    intro u hu
    let ξ : Euc d → Euc E.dim := fun v => x₀ + D.Φ (D.e.symm (τ v))
    have hξ : ContDiffOn ℝ ∞ ξ T :=
      contDiffOn_const.add (D.Φ.contDiff.comp_contDiffOn
        (D.contDiffOn_symm.comp (hτ_smooth.mono (fun _ hv => hv.1)) (fun _ hv => hv.2)))
    have h1 : ContMDiffAt (𝓡 d) (𝓡 E.dim) ∞ ξ u :=
      (hξ.contDiffAt (hT.mem_nhds hu)).contMDiffAt
    have hmemUE : ξ u ∈ UE := D.source_maps _ (D.e.map_target hu.2)
    have h2 : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ cE.symm (ξ u) :=
      atlas_symm_contMDiffAt (chart_mem_atlas _ e₀) hmemUE.1
    exact (h2.comp u h1).contMDiffWithinAt
  have hcont_inv : ContinuousOn invF T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : T.domRestrict invF =
        fun u : T => ⟨(cB'.symm (fl.symm u.1).1, invE u.1), hinv_eq u.1 u.2⟩ :=
      funext fun u => dif_pos u.2
    rw [hdom]
    exact Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.1 hfst_smooth.continuousOn).prodMk
        (continuousOn_iff_continuous_domRestrict.1 hsnd_smooth.continuousOn))
      (fun u => hinv_eq u.1 u.2)
  let ch : OpenPartialHomeomorph (FiberCarrier f g) (Euc d) :=
    { toFun := toF
      invFun := invF
      source := S
      target := T
      map_source' := hmaps_to
      map_target' := hmaps_inv
      left_inv' := hleft
      right_inv' := hright
      open_source := hS
      open_target := hT
      continuousOn_toFun := hcont_to
      continuousOn_invFun := hcont_inv }
  exact
    { chart := ch
      mem_source := hp₀S
      fst_smooth := hfst_smooth.congr fun u hu => by
        change (invF u).1.1 = cB'.symm (fl.symm u).1
        dsimp only [invF]; rw [dif_pos hu]
      snd_smooth := hsnd_smooth.congr fun u hu => by
        change (invF u).1.2 = invE u
        dsimp only [invF]; rw [dif_pos hu]
      lift_smooth := by
        intro Z α β s z hα hβ h hz
        have h1 : ContMDiffWithinAt (𝓡 Z.dim) (𝓡 B'.dim) ∞ (cB' ∘ α) s z :=
          (atlas_contMDiffAt (chart_mem_atlas _ b'₀) hz.1.1).comp_contMDiffWithinAt z hα
        have h2a : ContMDiffWithinAt (𝓡 Z.dim) (𝓡 E.dim) ∞ (cE ∘ β) s z :=
          (atlas_contMDiffAt (chart_mem_atlas _ e₀) hz.2.1).comp_contMDiffWithinAt z hβ
        have h2 : ContMDiffWithinAt (𝓡 Z.dim) (𝓡 (E.dim - B.dim)) ∞
            ((fun x => (ρ x).2) ∘ (cE ∘ β)) s z :=
          ((contDiff_snd.comp hρ).contDiffAt.contMDiffAt).comp_contMDiffWithinAt z h2a
        have hpair : ContMDiffWithinAt (𝓡 Z.dim)
            (modelWithCornersSelf ℝ (Euc B'.dim × Euc (E.dim - B.dim))) ∞
            (fun z' => (cB' (α z'), (ρ (cE (β z'))).2)) s z :=
          h1.prodMk_space h2
        exact fl.contDiff.contDiffAt.contMDiffAt.comp_contMDiffWithinAt z hpair
      fst_in_chart := fun u hu => by
        have huT : u ∈ T := hu
        change cB' (invF u).1.1 = (fl.symm u).1
        dsimp only [invF]; rw [dif_pos huT]
        exact cB'.right_inv huT.1.1 }

private theorem exists_surjectiveSubmersion_pullback {E B B' : SmoothMan}
    (f : E ⟶ B) (g : B' ⟶ B) (hf : surjectiveSubmersions f) :
    ∃ (Q : SmoothMan) (fst : Q ⟶ B') (snd : Q ⟶ E) (w : fst ≫ g = snd ≫ f),
      Nonempty (IsLimit (PullbackCone.mk fst snd w)) ∧ surjectiveSubmersions fst := by
  by_cases hB' : IsEmpty B'.carrier
  · let fst : emptyMan ⟶ B' := emptyHom emptyMan B'
    let snd : emptyMan ⟶ E := emptyHom emptyMan E
    have hw : fst ≫ g = snd ≫ f := hom_ext fun x => x.elim
    refine ⟨emptyMan, fst, snd, hw, ⟨PullbackCone.IsLimit.mk hw
      (fun s => @emptyHom s.pt emptyMan ⟨fun z => hB'.false (s.fst.toFun z)⟩)
      (fun s => hom_ext fun z => (hB'.false (s.fst.toFun z)).elim)
      (fun s => hom_ext fun z => (hB'.false (s.fst.toFun z)).elim)
      (fun s _ _ _ => hom_ext fun z => (hB'.false (s.fst.toFun z)).elim)⟩, ?_⟩
    exact ⟨fun b' => (hB'.false b').elim, fun x => x.elim⟩
  · let A : ∀ p₀ : FiberCarrier f g, FiberChartAux f g p₀ :=
      fun p₀ => mkFiberChartAux f g hf.2 p₀
    let d := B'.dim + (E.dim - B.dim)
    have htrans : ∀ x y : FiberCarrier f g,
        ContDiffOn ℝ ∞ ((A y).chart ∘ (A x).chart.symm)
          ((A x).chart.target ∩ (A x).chart.symm ⁻¹' (A y).chart.source) := by
      intro x y u hu
      have hsub : (A x).chart.target ∩ (A x).chart.symm ⁻¹' (A y).chart.source ⊆
          (A x).chart.target := Set.inter_subset_left
      have hα := ((A x).fst_smooth u hu.1).mono hsub
      have hβ := ((A x).snd_smooth u hu.1).mono hsub
      have hcm := (A y).lift_smooth (Z := eucMan d) hα hβ
        (fun u' => ((A x).chart.symm u').2) hu.2
      exact hcm.contDiffWithinAt
    have : SecondCountableTopology (FiberCarrier f g) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    let Q : SmoothMan := mkSmoothManOfCharts (FiberCarrier f g) d
      (fun p => (A p).chart) (fun p => (A p).mem_source) htrans
    have hQchart : ∀ p : Q.carrier, @chartAt (Euc Q.dim) _ Q.carrier Q.top Q.charted p =
        (A p).chart := fun _ => rfl
    let fst : Q ⟶ B' :=
      { toFun := fun p => p.1.1
        contMDiff_toFun := fun p => by
          rw [contMDiffAt_euc_iff]
          refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
          have hmem : (A p).chart p ∈ (A p).chart.target :=
            (A p).chart.map_source (A p).mem_source
          have hsm : ContMDiffAt (𝓡 d) (𝓡 B'.dim) ∞ (fun u => ((A p).chart.symm u).1.1)
              ((A p).chart p) :=
            ((A p).fst_smooth _ hmem).contMDiffAt ((A p).chart.open_target.mem_nhds hmem)
          have hlin : ContDiffAt ℝ ∞
              (fun u : Euc d => ((flatEquiv B'.dim (E.dim - B.dim)).symm u).1)
              ((A p).chart p) :=
            (contDiff_fst.comp (flatEquiv B'.dim (E.dim - B.dim)).symm.contDiff).contDiffAt
          refine hlin.congr_of_eventuallyEq ?_
          filter_upwards [(A p).chart.open_target.mem_nhds hmem] with u hu
          have _ := hsm
          exact (A p).fst_in_chart u hu }
    let snd : Q ⟶ E :=
      { toFun := fun p => p.1.2
        contMDiff_toFun := fun p => by
          rw [contMDiffAt_euc_iff]
          refine ⟨(continuous_snd.comp continuous_subtype_val).continuousAt, ?_⟩
          have hmem : (A p).chart p ∈ (A p).chart.target :=
            (A p).chart.map_source (A p).mem_source
          have hsm : ContMDiffAt (𝓡 d) (𝓡 E.dim) ∞ (fun u => ((A p).chart.symm u).1.2)
              ((A p).chart p) :=
            ((A p).snd_smooth _ hmem).contMDiffAt ((A p).chart.open_target.mem_nhds hmem)
          have hc : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ (chartAt (Euc E.dim) p.1.2)
              (((A p).chart.symm ((A p).chart p)).1.2) := by
            rw [(A p).chart.left_inv (A p).mem_source]
            exact atlas_contMDiffAt (chart_mem_atlas _ p.1.2) (mem_chart_source _ p.1.2)
          exact (hc.comp ((A p).chart p) hsm).contDiffAt }
    have hw : fst ≫ g = snd ≫ f := hom_ext fun p => p.2
    have hlim : IsLimit (PullbackCone.mk fst snd hw) :=
      PullbackCone.IsLimit.mk hw
        (fun s =>
          { toFun := fun z => ⟨(s.fst.toFun z, s.snd.toFun z),
              congrFun (congrArg SmoothHom.toFun s.condition) z⟩
            contMDiff_toFun := fun z => by
              have hcond : ∀ z', g.toFun (s.fst.toFun z') = f.toFun (s.snd.toFun z') :=
                fun z' => congrFun (congrArg SmoothHom.toFun s.condition) z'
              let pz : Q.carrier := ⟨(s.fst.toFun z, s.snd.toFun z), hcond z⟩
              rw [contMDiffAt_euc_iff]
              have hcont : Continuous (fun z' => (⟨(s.fst.toFun z', s.snd.toFun z'),
                  hcond z'⟩ : Q.carrier)) :=
                Continuous.subtype_mk
                  (s.fst.contMDiff_toFun.continuous.prodMk s.snd.contMDiff_toFun.continuous) hcond
              refine ⟨hcont.continuousAt, ?_⟩
              have h1 : ContMDiffWithinAt (𝓡 s.pt.dim) (𝓡 B'.dim) ∞
                  (s.fst.toFun ∘ (chartAt (Euc s.pt.dim) z).symm)
                  Set.univ (chartAt (Euc s.pt.dim) z z) := by
                refine ((s.fst.contMDiff_toFun _).comp _ ?_).contMDiffWithinAt
                exact atlas_symm_contMDiffAt (chart_mem_atlas _ z)
                  ((chartAt (Euc s.pt.dim) z).map_source (mem_chart_source _ z))
              have h2 : ContMDiffWithinAt (𝓡 s.pt.dim) (𝓡 E.dim) ∞
                  (s.snd.toFun ∘ (chartAt (Euc s.pt.dim) z).symm)
                  Set.univ (chartAt (Euc s.pt.dim) z z) := by
                refine ((s.snd.contMDiff_toFun _).comp _ ?_).contMDiffWithinAt
                exact atlas_symm_contMDiffAt (chart_mem_atlas _ z)
                  ((chartAt (Euc s.pt.dim) z).map_source (mem_chart_source _ z))
              have hsrc : (⟨((s.fst.toFun ∘ (chartAt (Euc s.pt.dim) z).symm)
                    (chartAt (Euc s.pt.dim) z z),
                  (s.snd.toFun ∘ (chartAt (Euc s.pt.dim) z).symm)
                    (chartAt (Euc s.pt.dim) z z)),
                  hcond _⟩ : FiberCarrier f g) ∈ (A pz).chart.source := by
                have hzz : (chartAt (Euc s.pt.dim) z).symm (chartAt (Euc s.pt.dim) z z) = z :=
                  (chartAt (Euc s.pt.dim) z).left_inv (mem_chart_source _ z)
                convert (A pz).mem_source using 1
                exact Subtype.ext (Prod.ext (congrArg s.fst.toFun hzz)
                  (congrArg s.snd.toFun hzz))
              have hcm := (A pz).lift_smooth (Z := eucMan s.pt.dim) h1 h2
                (fun u => hcond ((chartAt (Euc s.pt.dim) z).symm u)) hsrc
              exact (contMDiffWithinAt_univ.1 hcm).contDiffAt })
        (fun _ => hom_ext fun _ => rfl)
        (fun _ => hom_ext fun _ => rfl)
        (fun s m hm1 hm2 => hom_ext fun z => Subtype.ext (Prod.ext
          (congrFun (congrArg SmoothHom.toFun hm1) z)
          (congrFun (congrArg SmoothHom.toFun hm2) z)))
    have hfst_surj : Function.Surjective fst.toFun := fun b' => by
      obtain ⟨e, he⟩ := hf.1 (g.toFun b')
      exact ⟨⟨(b', e), he.symm⟩, rfl⟩
    have hfst_subm : IsSubmersion fst := fun p v => by
      rw [mfderiv_in_charts fst p, hQchart p]
      let πL : Euc d →L[ℝ] Euc B'.dim :=
        (ContinuousLinearMap.fst ℝ (Euc B'.dim) (Euc (E.dim - B.dim))).comp
          ((flatEquiv B'.dim (E.dim - B.dim)).symm : Euc d →L[ℝ] _)
      have hmem : (A p).chart p ∈ (A p).chart.target :=
        (A p).chart.map_source (A p).mem_source
      have hev : (chartAt (Euc B'.dim) (fst.toFun p) ∘ fst.toFun ∘ (A p).chart.symm)
          =ᶠ[𝓝 ((A p).chart p)] πL := by
        filter_upwards [(A p).chart.open_target.mem_nhds hmem] with u hu
        exact (A p).fst_in_chart u hu
      have hfd : fderiv ℝ (chartAt (Euc B'.dim) (fst.toFun p) ∘ fst.toFun ∘ (A p).chart.symm)
          ((A p).chart p) = πL :=
        (πL.hasFDerivAt.congr_of_eventuallyEq hev).fderiv
      rw [hfd]
      refine ⟨flatEquiv B'.dim (E.dim - B.dim) (v, 0),
        congrArg Prod.fst ((flatEquiv B'.dim (E.dim - B.dim)).symm_apply_apply (v, 0))⟩
    exact ⟨Q, fst, snd, hw, ⟨hlim⟩, ⟨hfst_surj, hfst_subm⟩⟩

private theorem surjectiveSubmersions_iso_comp {Q' Q B' : SmoothMan}
    (i : Q' ≅ Q) {fst : Q ⟶ B'} (hfst : surjectiveSubmersions fst) :
    surjectiveSubmersions (i.hom ≫ fst) := by
  have hi_surj : Function.Surjective i.hom.toFun := fun q =>
    ⟨i.inv.toFun q, congrFun (congrArg SmoothHom.toFun i.inv_hom_id) q⟩
  refine ⟨hfst.1.comp hi_surj, fun x => ?_⟩
  have hcomp_f : mfderiv (𝓡 Q'.dim) (𝓡 B'.dim) (i.hom ≫ fst).toFun x =
      (mfderiv (𝓡 Q.dim) (𝓡 B'.dim) fst.toFun (i.hom.toFun x)).comp
        (mfderiv (𝓡 Q'.dim) (𝓡 Q.dim) i.hom.toFun x) :=
    mfderiv_comp x (fst.contMDiff_toFun.mdifferentiable inf_ne_zero _)
      (i.hom.contMDiff_toFun.mdifferentiable inf_ne_zero _)
  have hi_subm : Function.Surjective (mfderiv (𝓡 Q'.dim) (𝓡 Q.dim) i.hom.toFun x) := by
    intro w
    have h1 : (i.inv.toFun ∘ i.hom.toFun) = id :=
      congrArg SmoothHom.toFun i.hom_inv_id
    have h2 : (i.hom.toFun ∘ i.inv.toFun) = id :=
      congrArg SmoothHom.toFun i.inv_hom_id
    have _ := h1
    let y := i.hom.toFun x
    have hy : i.inv.toFun y = x := congrFun h1 x
    have hmc : (mfderiv (𝓡 Q'.dim) (𝓡 Q.dim) i.hom.toFun (i.inv.toFun y)).comp
        (mfderiv (𝓡 Q.dim) (𝓡 Q'.dim) i.inv.toFun y) =
        mfderiv (𝓡 Q.dim) (𝓡 Q.dim) (i.hom.toFun ∘ i.inv.toFun) y :=
      (mfderiv_comp y (i.hom.contMDiff_toFun.mdifferentiable inf_ne_zero _)
        (i.inv.contMDiff_toFun.mdifferentiable inf_ne_zero _)).symm
    rw [h2, mfderiv_id] at hmc
    have hmv : mfderiv (𝓡 Q'.dim) (𝓡 Q.dim) i.hom.toFun (i.inv.toFun y)
        (mfderiv (𝓡 Q.dim) (𝓡 Q'.dim) i.inv.toFun y w) = w :=
      DFunLike.congr_fun hmc w
    let u0 : Euc Q'.dim := mfderiv (𝓡 Q.dim) (𝓡 Q'.dim) i.inv.toFun y w
    refine ⟨u0, ?_⟩
    have hmv' : (mfderiv (𝓡 Q'.dim) (𝓡 Q.dim) i.hom.toFun (i.inv.toFun y) :
        Euc Q'.dim →L[ℝ] Euc Q.dim) u0 = w := hmv
    rw [hy] at hmv'
    exact hmv'
  rw [hcomp_f]
  exact (hfst.2 (i.hom.toFun x)).comp hi_subm

private theorem surjectiveSubmersions_regularEpi {E B : SmoothMan} (f : E ⟶ B)
    (hf : surjectiveSubmersions f) : regularEpimorphisms f := by
  obtain ⟨R, π₁, π₂, hw, ⟨hlim⟩, _⟩ := exists_surjectiveSubmersion_pullback f f hf
  have hpair : ∀ e₁ e₂ : E.carrier, f.toFun e₁ = f.toFun e₂ →
      ∃ r : R.carrier, π₁.toFun r = e₁ ∧ π₂.toFun r = e₂ := by
    intro e₁ e₂ heq
    let c₁ : eucMan 0 ⟶ E := constHom (eucMan 0) E e₁
    let c₂ : eucMan 0 ⟶ E := constHom (eucMan 0) E e₂
    have hc : c₁ ≫ f = c₂ ≫ f := hom_ext fun _ => heq
    let cone := PullbackCone.mk c₁ c₂ hc
    let ℓ : eucMan 0 ⟶ R := hlim.lift cone
    refine ⟨ℓ.toFun (0 : Euc 0), ?_, ?_⟩
    · exact congrFun (congrArg SmoothHom.toFun (hlim.fac cone WalkingCospan.left)) (0 : Euc 0)
    · exact congrFun (congrArg SmoothHom.toFun (hlim.fac cone WalkingCospan.right)) (0 : Euc 0)
  have hcolim : IsColimit (Cofork.ofπ f hw) :=
    Cofork.IsColimit.mk (Cofork.ofπ f hw)
      (fun s => by
        let q : E ⟶ s.pt := s.π
        have hqeq : ∀ e₁ e₂ : E.carrier, f.toFun e₁ = f.toFun e₂ →
            q.toFun e₁ = q.toFun e₂ := by
          intro e₁ e₂ heq
          obtain ⟨r, hr1, hr2⟩ := hpair e₁ e₂ heq
          have hcond := congrFun (congrArg SmoothHom.toFun s.condition) r
          simpa only [comp_toFun, hr1, hr2] using hcond
        let descFun : B.carrier → s.pt.carrier :=
          fun b => q.toFun (Classical.choose (hf.1 b))
        have hdesc : ∀ e : E.carrier, descFun (f.toFun e) = q.toFun e := fun e =>
          hqeq _ e (Classical.choose_spec (hf.1 (f.toFun e)))
        refine (⟨descFun, fun b => ?_⟩ : B ⟶ s.pt)
        let e₀ : E.carrier := Classical.choose (hf.1 b)
        have he₀ : f.toFun e₀ = b := Classical.choose_spec (hf.1 b)
        obtain ⟨V, σ, hV, hbV, hσ, hsec⟩ := exists_local_smooth_section hf.2 e₀
        rw [he₀] at hbV
        have hσat : ContMDiffAt (𝓡 B.dim) (𝓡 E.dim) ∞ σ b :=
          (hσ b hbV).contMDiffAt (hV.mem_nhds hbV)
        have hqσ : ContMDiffAt (𝓡 B.dim) (𝓡 s.pt.dim) ∞ (q.toFun ∘ σ) b :=
          (q.contMDiff_toFun (σ b)).comp b hσat
        refine hqσ.congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hbV] with b' hb'
        change descFun b' = q.toFun (σ b')
        rw [← hdesc (σ b'), hsec b' hb'])
      (fun s => hom_ext fun e => by
        obtain ⟨r, hr1, hr2⟩ :=
          hpair (Classical.choose (hf.1 (f.toFun e))) e (Classical.choose_spec (hf.1 (f.toFun e)))
        have hcond : (π₁ ≫ s.π).toFun r = (π₂ ≫ s.π).toFun r :=
          congrFun (congrArg SmoothHom.toFun s.condition) r
        rw [comp_toFun, comp_toFun, hr1, hr2] at hcond
        exact hcond)
      (fun s m hm => hom_ext fun b => by
        let e := Classical.choose (hf.1 b)
        have he : f.toFun e = b := Classical.choose_spec (hf.1 b)
        have hme : m.toFun (f.toFun e) = s.π.toFun e :=
          congrFun (congrArg SmoothHom.toFun hm) e
        rw [he] at hme
        exact hme)
  exact ⟨{ W := R, left := π₁, right := π₂, w := hw, isColimit := hcolim }⟩

private theorem universal_surjectiveSubmersions :
    IsUniversalSubclassOfRegularEpis surjectiveSubmersions := by
  refine ⟨fun _ _ f hf => surjectiveSubmersions_regularEpi f hf,
    fun E B B' f g hf => ?_, ⟨fun {X Y Y' S f g f' g'} sq hg => ?_⟩⟩
  · obtain ⟨Q, fst, snd, hw, ⟨hlim⟩, _⟩ := exists_surjectiveSubmersion_pullback f g hf
    exact ⟨⟨⟨PullbackCone.mk fst snd hw, hlim⟩⟩⟩
  · obtain ⟨Q, fst, snd, hw, ⟨hlim⟩, hfst⟩ := exists_surjectiveSubmersion_pullback g f hg
    let c₁ := PullbackCone.mk g' f' sq.w.symm
    let c₂ := PullbackCone.mk fst snd hw
    let i : Y' ≅ Q := IsLimit.conePointUniqueUpToIso sq.flip.isLimit hlim
    have hfac : i.hom ≫ fst = g' :=
      IsLimit.conePointUniqueUpToIso_hom_comp sq.flip.isLimit hlim WalkingCospan.left
    rw [← hfac]
    exact surjectiveSubmersions_iso_comp i hfst

/-! ### Section 4: Every universal subclass of regular epimorphisms consists of surjective
submersions -/

private theorem surjective_of_mem_universal {P : MorphismProperty SmoothMan}
    (hP : IsUniversalSubclassOfRegularEpis P) {E B : SmoothMan} (f : E ⟶ B) (hf : P f) :
    Function.Surjective f.toFun := by
  rcases hP with ⟨hReg, hHas, hStab⟩
  intro b
  by_contra hnb
  push Not at hnb
  let g : eucMan 0 ⟶ B := constHom (eucMan 0) B b
  have : HasPullback g f := hHas f g hf
  have hsq : IsPullback (pullback.snd g f) (pullback.fst g f) f g :=
    (IsPullback.of_hasPullback g f).flip
  have hPfst : P (pullback.fst g f) := hStab.of_isPullback hsq hf
  obtain ⟨hre⟩ := hReg (pullback.fst g f) hPfst
  have hempty : ∀ q : (pullback g f).carrier, False := fun q => by
    have hcomm := congrFun (congrArg SmoothHom.toFun (pullback.condition (f := g) (g := f))) q
    exact hnb ((pullback.snd g f).toFun q) hcomm.symm
  let c₀ : eucMan 0 ⟶ eucMan 1 := constHom (eucMan 0) (eucMan 1) (0 : Euc 1)
  let c₁ : eucMan 0 ⟶ eucMan 1 :=
    constHom (eucMan 0) (eucMan 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have heq_comp : pullback.fst g f ≫ c₀ = pullback.fst g f ≫ c₁ :=
    hom_ext fun q => (hempty q).elim
  have hc01 : c₀ = c₁ := by
    have : Epi (pullback.fst g f) := hre.epi
    exact (cancel_epi (pullback.fst g f)).1 heq_comp
  have h := congrFun (congrArg SmoothHom.toFun hc01) (0 : Euc 0)
  have h' := congrArg (fun v : Euc 1 => v (0 : Fin 1)) h
  simp [c₀, c₁, constHom] at h'

private theorem quadratic_bound_of_zero_deriv {n : ℕ} {b : ℝ → Euc n} {x₀ : Euc n}
    (hb : ContDiffAt ℝ ∞ b 0) (hb0 : b 0 = x₀) (hb'0 : HasDerivAt b 0 0) :
    ∃ δ > 0, ∃ M ≥ (0 : ℝ), ∀ s : ℝ, |s| ≤ δ → ‖b s - x₀‖ ≤ M * s ^ 2 := by
  have hbd : ContDiffAt ℝ ∞ (deriv b) 0 := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ b) 0 := hb.fderiv_right (m := ∞) (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ b t (1 : ℝ)) 0 :=
      hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hd0 : deriv b 0 = 0 := hb'0.deriv
  have hdd : DifferentiableAt ℝ (deriv b) 0 := hbd.differentiableAt inf_ne_zero
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ b t := by
    have hb1 : ContDiffAt ℝ (1 : ℕ) b 0 :=
      hb.of_le (WithTop.coe_le_coe.2 le_top)
    exact (hb1.eventually (by intro h; cases h)).mono fun t ht => ht.differentiableAt one_ne_zero
  have hbound_d : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv b t‖ ≤ (‖deriv (deriv b) 0‖ + 1) * |t| := by
    have hlo := hdd.hasDerivAt.isLittleO
    have hev := hlo.bound (zero_lt_one' ℝ)
    filter_upwards [hev] with t ht
    simp only [hd0, sub_zero, one_mul, Real.norm_eq_abs] at ht
    calc ‖deriv b t‖ = ‖(deriv b t - t • deriv (deriv b) 0) + t • deriv (deriv b) 0‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖deriv b t - t • deriv (deriv b) 0‖ + ‖t • deriv (deriv b) 0‖ := norm_add_le _ _
      _ ≤ |t| + |t| * ‖deriv (deriv b) 0‖ := by
          have : ‖t • deriv (deriv b) 0‖ = |t| * ‖deriv (deriv b) 0‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          linarith
      _ = (‖deriv (deriv b) 0‖ + 1) * |t| := by ring
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 (hdiff_ev.and hbound_d)
  refine ⟨r / 2, half_pos hr, ‖deriv (deriv b) 0‖ + 1, by positivity, fun s hs => ?_⟩
  let M : ℝ := ‖deriv (deriv b) 0‖ + 1
  have hM : 0 ≤ M := by positivity
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) s, DifferentiableAt ℝ b t ∧ ‖deriv b t‖ ≤ M * |s| := by
    intro t ht
    have htabs : |t| ≤ |s| := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have htr : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero]; linarith
    obtain ⟨hdt, hbt⟩ := hsub htr
    exact ⟨hdt, hbt.trans (mul_le_mul_of_nonneg_left htabs hM)⟩
  have hmvt : ‖b s - b 0‖ ≤ (M * |s|) * ‖s - 0‖ := by
    rcases le_total (0 : ℝ) s with h0s | hs0
    · exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hseg t (Set.uIcc_of_le h0s ▸ ht)).1)
        (fun t ht => (hseg t (Set.uIcc_of_le h0s ▸ ht)).2)
        (convex_Icc 0 s) (Set.left_mem_Icc.2 h0s) (Set.right_mem_Icc.2 h0s)
    · rw [norm_sub_rev (b s) (b 0), norm_sub_rev s 0]
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hseg t (Set.uIcc_of_ge hs0 ▸ ht)).1)
        (fun t ht => (hseg t (Set.uIcc_of_ge hs0 ▸ ht)).2)
        (convex_Icc s 0) (Set.left_mem_Icc.2 hs0) (Set.right_mem_Icc.2 hs0)
  rw [hb0, sub_zero, Real.norm_eq_abs] at hmvt
  calc ‖b s - x₀‖ ≤ M * |s| * |s| := hmvt
    _ = M * |s| ^ 2 := by ring
    _ = M * s ^ 2 := by rw [sq_abs]

private theorem submersion_of_hasPullbacks {E B : SmoothMan} (f : E ⟶ B)
    (hHas : ∀ B' : SmoothMan, ∀ g : B' ⟶ B, HasPullback g f) : IsSubmersion f := by
  intro e₀
  by_contra hnsurj
  let b₀ : B.carrier := f.toFun e₀
  let cE := chartAt (Euc E.dim) e₀
  let cB := chartAt (Euc B.dim) b₀
  let x₀ : Euc E.dim := cE e₀
  let y₀ : Euc B.dim := cB b₀
  let F : Euc E.dim → Euc B.dim := cB ∘ f.toFun ∘ cE.symm
  let L : Euc E.dim →L[ℝ] Euc B.dim := fderiv ℝ F x₀
  have hF_smooth : ContDiffAt ℝ ∞ F x₀ := contDiffAt_in_charts f e₀
  have hFx₀ : F x₀ = y₀ := by
    simp only [F, Function.comp_apply, x₀, cE.left_inv (mem_chart_source _ e₀), b₀, y₀]
  have hL_nsurj : ¬ Function.Surjective L := by
    rw [mfderiv_in_charts f e₀] at hnsurj; exact hnsurj
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Euc B.dim, ∀ v : Euc E.dim, L v ≠ u₀ := by
    simpa only [Function.Surjective, not_forall, not_exists] using hL_nsurj
  let K : Submodule ℝ (Euc B.dim) := LinearMap.range L.toLinearMap
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  let w : Euc B.dim := u₀ - (K.orthogonalProjectionOnto u₀ : Euc B.dim)
  have hw_ne : w ≠ 0 := by
    intro h0
    have huK : u₀ ∈ K := by
      rw [sub_eq_zero.1 h0]; exact (K.orthogonalProjectionOnto u₀).2
    rcases huK with ⟨v, hv⟩
    exact hu₀ v hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let u : Euc B.dim := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  let ℓ : Euc B.dim →L[ℝ] ℝ := innerSL ℝ u
  have hℓu : ℓ u = 1 := by
    change @inner ℝ (Euc B.dim) _ u u = 1
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hℓL : ℓ.comp L = 0 := by
    ext v
    change @inner ℝ (Euc B.dim) _ (‖w‖⁻¹ • w) (L v) = 0
    rw [real_inner_smul_left, real_inner_comm]
    have hw_orth : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u₀
    have hLv : L v ∈ K := ⟨v, rfl⟩
    rw [(Submodule.mem_orthogonal K w).1 hw_orth (L v) hLv, mul_zero]
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 cB.open_target y₀ (cB.map_source (mem_chart_source _ b₀))
  let h : ℝ → ℝ := fun t => (r / 2) * (t / (1 + t ^ 2))
  have hh_smooth : ContDiff ℝ ∞ h :=
    contDiff_const.mul
      (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun t => by positivity))
  have hh0 : h 0 = 0 := by simp [h]
  have hh_bound : ∀ t : ℝ, |h t| < r := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hle : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hdiv : |t / (1 + t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hle
    calc |h t| = (r / 2) * |t / (1 + t ^ 2)| := by
          rw [abs_mul, abs_of_pos (half_pos hr)]
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (half_pos hr).le
      _ < r := by linarith
  let coord : Euc 2 → Euc B.dim := fun t => y₀ + h (t 0 * t 1) • u
  have hcoord_smooth : ContDiff ℝ ∞ coord := by
    have hp0 : ContDiff ℝ ∞ (fun t : Euc 2 => t (0 : Fin 2)) :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ ∞ (fun t : Euc 2 => t (1 : Fin 2)) :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    exact contDiff_const.add ((hh_smooth.comp (hp0.mul hp1)).smul contDiff_const)
  have hcoord_mem : ∀ t : Euc 2, coord t ∈ cB.target := by
    intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [coord, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    exact hh_bound _
  let g : eucMan 2 ⟶ B :=
    { toFun := fun t => cB.symm (coord t)
      contMDiff_toFun := fun t =>
        (atlas_symm_contMDiffAt (chart_mem_atlas _ b₀) (hcoord_mem t)).comp t
          hcoord_smooth.contDiffAt.contMDiffAt }
  have hg_axis : ∀ t : Euc 2, t 0 * t 1 = 0 → g.toFun t = b₀ := by
    intro t ht
    change cB.symm (y₀ + h (t 0 * t 1) • u) = b₀
    rw [ht, hh0, zero_smul, add_zero]
    exact cB.left_inv (mem_chart_source _ b₀)
  have : HasPullback g f := hHas (eucMan 2) g
  let Q : SmoothMan := pullback g f
  let α : Q ⟶ eucMan 2 := pullback.fst g f
  let β : Q ⟶ E := pullback.snd g f
  have hcomm : ∀ q : Q.carrier, g.toFun (α.toFun q) = f.toFun (β.toFun q) :=
    fun q => congrFun (congrArg SmoothHom.toFun (pullback.condition (f := g) (g := f))) q
  have hp₀_cond : constHom (eucMan 0) (eucMan 2) (0 : Euc 2) ≫ g =
      constHom (eucMan 0) E e₀ ≫ f :=
    hom_ext fun _ => hg_axis 0 (by simp)
  let p₀Hom : eucMan 0 ⟶ Q :=
    pullback.lift (constHom (eucMan 0) (eucMan 2) (0 : Euc 2)) (constHom (eucMan 0) E e₀) hp₀_cond
  let p₀ : Q.carrier := p₀Hom.toFun (0 : Euc 0)
  let L₁ : Euc 1 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let L₂ : Euc 1 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let ι₁ : eucMan 1 ⟶ eucMan 2 := ⟨L₁, L₁.contDiff.contMDiff⟩
  let ι₂ : eucMan 1 ⟶ eucMan 2 := ⟨L₂, L₂.contDiff.contMDiff⟩
  have hγ₁_cond : ι₁ ≫ g = constHom (eucMan 1) E e₀ ≫ f :=
    hom_ext fun s => hg_axis (L₁ s) (by
      have : (L₁ s) (1 : Fin 2) = 0 := by simp [L₁]
      rw [this, mul_zero])
  have hγ₂_cond : ι₂ ≫ g = constHom (eucMan 1) E e₀ ≫ f :=
    hom_ext fun s => hg_axis (L₂ s) (by
      have : (L₂ s) (0 : Fin 2) = 0 := by simp [L₂]
      rw [this, zero_mul])
  let γ₁ : eucMan 1 ⟶ Q := pullback.lift ι₁ (constHom (eucMan 1) E e₀) hγ₁_cond
  let γ₂ : eucMan 1 ⟶ Q := pullback.lift ι₂ (constHom (eucMan 1) E e₀) hγ₂_cond
  have hγ₁0 : γ₁.toFun (0 : Euc 1) = p₀ := by
    have heq : constHom (eucMan 0) (eucMan 1) (0 : Euc 1) ≫ γ₁ = p₀Hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        exact hom_ext fun _ => L₁.map_zero
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        exact hom_ext fun _ => rfl
    exact congrFun (congrArg SmoothHom.toFun heq) (0 : Euc 0)
  have hγ₂0 : γ₂.toFun (0 : Euc 1) = p₀ := by
    have heq : constHom (eucMan 0) (eucMan 1) (0 : Euc 1) ≫ γ₂ = p₀Hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        exact hom_ext fun _ => L₂.map_zero
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        exact hom_ext fun _ => rfl
    exact congrFun (congrArg SmoothHom.toFun heq) (0 : Euc 0)
  have hαp₀ : α.toFun p₀ = 0 :=
    congrFun (congrArg SmoothHom.toFun
      (pullback.lift_fst (constHom (eucMan 0) (eucMan 2) (0 : Euc 2))
        (constHom (eucMan 0) E e₀) hp₀_cond)) (0 : Euc 0)
  have hβp₀ : β.toFun p₀ = e₀ :=
    congrFun (congrArg SmoothHom.toFun
      (pullback.lift_snd (constHom (eucMan 0) (eucMan 2) (0 : Euc 2))
        (constHom (eucMan 0) E e₀) hp₀_cond)) (0 : Euc 0)
  let cQ := chartAt (Euc Q.dim) p₀
  let z₀ : Euc Q.dim := cQ p₀
  let e1 : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hcγ₁ : ContDiffAt ℝ ∞ (cQ ∘ γ₁.toFun) 0 := by
    have hm : γ₁.toFun 0 ∈ cQ.source := hγ₁0 ▸ mem_chart_source _ p₀
    exact ((atlas_contMDiffAt (chart_mem_atlas _ p₀) hm).comp 0
      (γ₁.contMDiff_toFun 0)).contDiffAt
  have hcγ₂ : ContDiffAt ℝ ∞ (cQ ∘ γ₂.toFun) 0 := by
    have hm : γ₂.toFun 0 ∈ cQ.source := hγ₂0 ▸ mem_chart_source _ p₀
    exact ((atlas_contMDiffAt (chart_mem_atlas _ p₀) hm).comp 0
      (γ₂.contMDiff_toFun 0)).contDiffAt
  let v₁ : Euc Q.dim := fderiv ℝ (cQ ∘ γ₁.toFun) 0 e1
  let v₂ : Euc Q.dim := fderiv ℝ (cQ ∘ γ₂.toFun) 0 e1
  let αloc : Euc Q.dim → Euc 2 := α.toFun ∘ cQ.symm
  let βloc : Euc Q.dim → Euc E.dim := cE ∘ β.toFun ∘ cQ.symm
  have hαloc : ContDiffAt ℝ ∞ αloc z₀ :=
    ((α.contMDiff_toFun (cQ.symm z₀)).comp z₀
      (atlas_symm_contMDiffAt (chart_mem_atlas _ p₀)
        (cQ.map_source (mem_chart_source _ p₀)))).contDiffAt
  have hβloc : ContDiffAt ℝ ∞ βloc z₀ := by
    have h1 := atlas_symm_contMDiffAt (chart_mem_atlas _ p₀)
      (cQ.map_source (mem_chart_source _ p₀))
    have h2 := β.contMDiff_toFun (cQ.symm z₀)
    have h3 : ContMDiffAt (𝓡 E.dim) (𝓡 E.dim) ∞ cE (β.toFun (cQ.symm z₀)) := by
      have : β.toFun (cQ.symm z₀) = e₀ := by
        rw [cQ.left_inv (mem_chart_source _ p₀), hβp₀]
      rw [this]
      exact atlas_contMDiffAt (chart_mem_atlas _ e₀) (mem_chart_source _ e₀)
    exact (h3.comp z₀ (h2.comp z₀ h1)).contDiffAt
  have hα_v₁ : fderiv ℝ αloc z₀ v₁ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hev : αloc ∘ (cQ ∘ γ₁.toFun) =ᶠ[𝓝 (0 : Euc 1)] L₁ := by
      have hsrc : ∀ᶠ s in 𝓝 (0 : Euc 1), γ₁.toFun s ∈ cQ.source :=
        γ₁.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
          (cQ.open_source.mem_nhds (hγ₁0 ▸ mem_chart_source _ p₀))
      filter_upwards [hsrc] with s hs
      simp only [αloc, Function.comp_apply, cQ.left_inv hs]
      exact congrFun (congrArg SmoothHom.toFun
        (pullback.lift_fst ι₁ (constHom (eucMan 1) E e₀) hγ₁_cond)) s
    have hcomp : HasFDerivAt (αloc ∘ (cQ ∘ γ₁.toFun))
        ((fderiv ℝ αloc z₀).comp (fderiv ℝ (cQ ∘ γ₁.toFun) 0)) 0 := by
      have h1 : HasFDerivAt αloc (fderiv ℝ αloc z₀) ((cQ ∘ γ₁.toFun) 0) := by
        have hz : (cQ ∘ γ₁.toFun) 0 = z₀ := by simp [Function.comp_apply, hγ₁0, z₀]
        rw [hz]; exact (hαloc.differentiableAt inf_ne_zero).hasFDerivAt
      exact h1.comp 0 (hcγ₁.differentiableAt inf_ne_zero).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique L₁.hasFDerivAt
    simpa [v₁, L₁, e1] using DFunLike.congr_fun heq e1
  have hα_v₂ : fderiv ℝ αloc z₀ v₂ = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have hev : αloc ∘ (cQ ∘ γ₂.toFun) =ᶠ[𝓝 (0 : Euc 1)] L₂ := by
      have hsrc : ∀ᶠ s in 𝓝 (0 : Euc 1), γ₂.toFun s ∈ cQ.source :=
        γ₂.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
          (cQ.open_source.mem_nhds (hγ₂0 ▸ mem_chart_source _ p₀))
      filter_upwards [hsrc] with s hs
      simp only [αloc, Function.comp_apply, cQ.left_inv hs]
      exact congrFun (congrArg SmoothHom.toFun
        (pullback.lift_fst ι₂ (constHom (eucMan 1) E e₀) hγ₂_cond)) s
    have hcomp : HasFDerivAt (αloc ∘ (cQ ∘ γ₂.toFun))
        ((fderiv ℝ αloc z₀).comp (fderiv ℝ (cQ ∘ γ₂.toFun) 0)) 0 := by
      have h1 : HasFDerivAt αloc (fderiv ℝ αloc z₀) ((cQ ∘ γ₂.toFun) 0) := by
        have hz : (cQ ∘ γ₂.toFun) 0 = z₀ := by simp [Function.comp_apply, hγ₂0, z₀]
        rw [hz]; exact (hαloc.differentiableAt inf_ne_zero).hasFDerivAt
      exact h1.comp 0 (hcγ₂.differentiableAt inf_ne_zero).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique L₂.hasFDerivAt
    simpa [v₂, L₂, e1] using DFunLike.congr_fun heq e1
  have hβ_v₁ : fderiv ℝ βloc z₀ v₁ = 0 := by
    have hev : βloc ∘ (cQ ∘ γ₁.toFun) =ᶠ[𝓝 (0 : Euc 1)] fun _ => x₀ := by
      have hsrc : ∀ᶠ s in 𝓝 (0 : Euc 1), γ₁.toFun s ∈ cQ.source :=
        γ₁.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
          (cQ.open_source.mem_nhds (hγ₁0 ▸ mem_chart_source _ p₀))
      filter_upwards [hsrc] with s hs
      simp only [βloc, Function.comp_apply, cQ.left_inv hs]
      have hb : β.toFun (γ₁.toFun s) = e₀ :=
        congrFun (congrArg SmoothHom.toFun
          (pullback.lift_snd ι₁ (constHom (eucMan 1) E e₀) hγ₁_cond)) s
      rw [hb]
    have hcomp : HasFDerivAt (βloc ∘ (cQ ∘ γ₁.toFun))
        ((fderiv ℝ βloc z₀).comp (fderiv ℝ (cQ ∘ γ₁.toFun) 0)) 0 := by
      have h1 : HasFDerivAt βloc (fderiv ℝ βloc z₀) ((cQ ∘ γ₁.toFun) 0) := by
        have hz : (cQ ∘ γ₁.toFun) 0 = z₀ := by simp [Function.comp_apply, hγ₁0, z₀]
        rw [hz]; exact (hβloc.differentiableAt inf_ne_zero).hasFDerivAt
      exact h1.comp 0 (hcγ₁.differentiableAt inf_ne_zero).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const x₀ (0 : Euc 1))
    simpa [v₁] using DFunLike.congr_fun heq e1
  have hβ_v₂ : fderiv ℝ βloc z₀ v₂ = 0 := by
    have hev : βloc ∘ (cQ ∘ γ₂.toFun) =ᶠ[𝓝 (0 : Euc 1)] fun _ => x₀ := by
      have hsrc : ∀ᶠ s in 𝓝 (0 : Euc 1), γ₂.toFun s ∈ cQ.source :=
        γ₂.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
          (cQ.open_source.mem_nhds (hγ₂0 ▸ mem_chart_source _ p₀))
      filter_upwards [hsrc] with s hs
      simp only [βloc, Function.comp_apply, cQ.left_inv hs]
      have hb : β.toFun (γ₂.toFun s) = e₀ :=
        congrFun (congrArg SmoothHom.toFun
          (pullback.lift_snd ι₂ (constHom (eucMan 1) E e₀) hγ₂_cond)) s
      rw [hb]
    have hcomp : HasFDerivAt (βloc ∘ (cQ ∘ γ₂.toFun))
        ((fderiv ℝ βloc z₀).comp (fderiv ℝ (cQ ∘ γ₂.toFun) 0)) 0 := by
      have h1 : HasFDerivAt βloc (fderiv ℝ βloc z₀) ((cQ ∘ γ₂.toFun) 0) := by
        have hz : (cQ ∘ γ₂.toFun) 0 = z₀ := by simp [Function.comp_apply, hγ₂0, z₀]
        rw [hz]; exact (hβloc.differentiableAt inf_ne_zero).hasFDerivAt
      exact h1.comp 0 (hcγ₂.differentiableAt inf_ne_zero).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const x₀ (0 : Euc 1))
    simpa [v₂] using DFunLike.congr_fun heq e1
  let ray : ℝ → Euc Q.dim := fun s => z₀ + s • (v₁ + v₂)
  have hray_smooth : ContDiff ℝ ∞ ray :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hray0 : ray 0 = z₀ := by simp [ray]
  have hray' : HasDerivAt ray (v₁ + v₂) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (v₁ + v₂)).const_add z₀
    rwa [one_smul] at h1
  let a : ℝ → Euc 2 := αloc ∘ ray
  let b : ℝ → Euc E.dim := βloc ∘ ray
  have ha0 : a 0 = 0 := by
    simp only [a, Function.comp_apply, hray0, αloc, z₀,
      cQ.left_inv (mem_chart_source _ p₀), hαp₀]
  have hb0 : b 0 = x₀ := by
    simp only [b, Function.comp_apply, hray0, βloc, z₀,
      cQ.left_inv (mem_chart_source _ p₀), hβp₀, x₀]
  have ha' : HasDerivAt a
      (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1) 0 := by
    have h1 : HasFDerivAt αloc (fderiv ℝ αloc z₀) (ray 0) := by
      rw [hray0]; exact (hαloc.differentiableAt inf_ne_zero).hasFDerivAt
    have hc := h1.comp_hasDerivAt 0 hray'
    rwa [map_add, hα_v₁, hα_v₂] at hc
  have hb_smooth : ContDiffAt ℝ ∞ b 0 := by
    have h1 : ContDiffAt ℝ ∞ βloc (ray 0) := by rwa [hray0]
    exact h1.comp 0 hray_smooth.contDiffAt
  have hb' : HasDerivAt b 0 0 := by
    have h1 : HasFDerivAt βloc (fderiv ℝ βloc z₀) (ray 0) := by
      rw [hray0]; exact (hβloc.differentiableAt inf_ne_zero).hasFDerivAt
    have hc := h1.comp_hasDerivAt 0 hray'
    rwa [map_add, hβ_v₁, hβ_v₂, add_zero] at hc
  have ha0' : HasDerivAt (fun s : ℝ => a s (0 : Fin 2)) 1 0 := by
    have hc := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 ha'
    have hv : (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1) = 1 := by simp
    rwa [hv] at hc
  have ha1' : HasDerivAt (fun s : ℝ => a s (1 : Fin 2)) 1 0 := by
    have hc := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 ha'
    have hv : (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1) = 1 := by simp
    rwa [hv] at hc
  have htend_a0 : Filter.Tendsto (fun s : ℝ => a s 0 / s) (𝓝[≠] 0) (𝓝 1) := by
    simpa [ha0, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 ha0'
  have htend_a1 : Filter.Tendsto (fun s : ℝ => a s 1 / s) (𝓝[≠] 0) (𝓝 1) := by
    simpa [ha0, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 ha1'
  have htend_prod : Filter.Tendsto (fun s : ℝ => (a s 0 * a s 1) / s ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hm := htend_a0.mul htend_a1
    rw [mul_one] at hm
    refine hm.congr fun s => ?_
    ring
  have htend_den : Filter.Tendsto (fun s : ℝ => 1 + (a s 0 * a s 1) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hc0 : ContinuousAt (fun s : ℝ => 1 + (a s 0 * a s 1) ^ 2) 0 :=
      continuousAt_const.add ((ha0'.continuousAt.mul ha1'.continuousAt).pow 2)
    have hval : (1 : ℝ) + (a 0 0 * a 0 1) ^ 2 = 1 := by simp [ha0]
    have ht : Filter.Tendsto (fun s : ℝ => 1 + (a s 0 * a s 1) ^ 2) (𝓝[≠] 0)
        (𝓝 (1 + (a 0 0 * a 0 1) ^ 2)) := hc0.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at ht
  have htend_lhs : Filter.Tendsto (fun s : ℝ => h (a s 0 * a s 1) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (r / 2)) := by
    have hq := Filter.Tendsto.div (htend_prod.const_mul (r / 2)) htend_den one_ne_zero
    rw [mul_one, div_one] at hq
    refine hq.congr fun s => ?_
    simp only [Pi.div_apply, h]; ring
  obtain ⟨δ, hδ, M, hM, hquad⟩ := quadratic_bound_of_zero_deriv hb_smooth hb0 hb'
  have hℓF' : HasFDerivAt (ℓ ∘ F) (0 : Euc E.dim →L[ℝ] ℝ) x₀ := by
    rw [← hℓL]
    exact ℓ.hasFDerivAt.comp x₀ (hF_smooth.differentiableAt inf_ne_zero).hasFDerivAt
  have htend_rhs : Filter.Tendsto (fun s : ℝ => (ℓ (F (b s)) - ℓ y₀) / s ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let c : ℝ := ε / (M + 1)
    have hc_pos : 0 < c := div_pos hε (by linarith)
    have hlo : ∀ᶠ y in 𝓝 x₀, ‖(ℓ ∘ F) y - (ℓ ∘ F) x₀‖ ≤ c * ‖y - x₀‖ := by
      filter_upwards [hℓF'.isLittleO.bound hc_pos] with y hy
      simpa only [zero_apply, sub_zero] using hy
    have hbev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖ℓ (F (b s)) - ℓ y₀‖ ≤ c * ‖b s - x₀‖ := by
      have hbc : ContinuousAt b 0 := hb'.continuousAt
      filter_upwards [hbc.preimage_mem_nhds (hb0.symm ▸ hlo)] with s hs
      have hs' : ‖(ℓ ∘ F) (b s) - (ℓ ∘ F) (b 0)‖ ≤ c * ‖b s - b 0‖ := hs
      simpa only [Function.comp_apply, hb0, hFx₀] using hs'
    have hδev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hs.le
    filter_upwards [nhdsWithin_le_nhds (hbev.and hδev), self_mem_nhdsWithin] with s ⟨hs1, hs2⟩ hsne
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hsne
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs2_pos, ← Real.norm_eq_abs]
    have hle1 : ‖ℓ (F (b s)) - ℓ y₀‖ ≤ c * (M * s ^ 2) :=
      hs1.trans (mul_le_mul_of_nonneg_left (hquad s hs2) hc_pos.le)
    have hcm : c * M < ε := by
      have : c * M < c * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hc_pos
      have hcancel : c * (M + 1) = ε := div_mul_cancel₀ ε (by linarith)
      linarith
    rw [div_lt_iff₀ hs2_pos]
    calc ‖ℓ (F (b s)) - ℓ y₀‖ ≤ (c * M) * s ^ 2 := by linarith
      _ < ε * s ^ 2 := mul_lt_mul_of_pos_right hcm hs2_pos
  have heq_ev : (fun s : ℝ => h (a s 0 * a s 1) / s ^ 2) =ᶠ[𝓝[≠] 0]
      (fun s : ℝ => (ℓ (F (b s)) - ℓ y₀) / s ^ 2) := by
    have hβ_cont : ContinuousAt (fun s : ℝ => β.toFun (cQ.symm (ray s))) 0 := by
      have h1 : ContinuousAt cQ.symm (ray 0) :=
        hray0.symm ▸ cQ.continuousOn_symm.continuousAt
          (cQ.open_target.mem_nhds (cQ.map_source (mem_chart_source _ p₀)))
      exact (β.contMDiff_toFun.continuous.continuousAt).comp (h1.comp hray_smooth.continuous.continuousAt)
    have hβ0_val : β.toFun (cQ.symm (ray 0)) = e₀ := by
      rw [hray0, cQ.left_inv (mem_chart_source _ p₀), hβp₀]
    have hβ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), β.toFun (cQ.symm (ray s)) ∈ cE.source :=
      hβ_cont.preimage_mem_nhds (cE.open_source.mem_nhds (hβ0_val ▸ mem_chart_source _ e₀))
    filter_upwards [nhdsWithin_le_nhds hβ_ev] with s hs
    have hFb : F (b s) = coord (a s) := by
      simp only [F, b, βloc, Function.comp_apply, cE.left_inv hs, ← hcomm (cQ.symm (ray s))]
      exact cB.right_inv (hcoord_mem (a s))
    have hℓeq : ℓ (F (b s)) - ℓ y₀ = h (a s 0 * a s 1) := by
      rw [hFb]
      simp only [coord, map_add, map_smul, smul_eq_mul, hℓu, mul_one, add_sub_cancel_left]
    rw [hℓeq]
  have htend_zero : Filter.Tendsto (fun s : ℝ => h (a s 0 * a s 1) / s ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    htend_rhs.congr' heq_ev.symm
  have hr0 : r / 2 = 0 := tendsto_nhds_unique htend_lhs htend_zero
  linarith

end Mo247913Proof

theorem OMA.solution : type_of% @OMA.S_mo_247913.main :=
  ⟨Mo247913Proof.universal_surjectiveSubmersions,
   fun _ hP _ _ f hf =>
     ⟨Mo247913Proof.surjective_of_mem_universal hP f hf,
      Mo247913Proof.submersion_of_hasPullbacks f fun _ g => hP.2.1 f g hf⟩⟩
