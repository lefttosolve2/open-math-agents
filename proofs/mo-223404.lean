import OMAStatements.S_mo_223404
import Mathlib

/-!
Complete proof of both parts of MO 223404:
- Part A (`Mo223404.partA_symm_finite_order`): every rank-`n` real vector bundle with
  structure group `Σ_n` over a finite CW-complex `B` has finite order in `KÕ(B)`, proved via
  an elementary Clifford/Dirac Koszul bundle cancellation on projection bundles.
- Part B (`Mo223404.partB_S4_infinite_order`): the quaternionic Hopf rank-4 bundle over the
  finite CW-complex `S⁴` has infinite order in `KÕ(S⁴)`, proved via projection-monoid
  Grothendieck cancellation, Stone-Weierstrass smooth rational approximation, and a
  5-dimensional Chern-Weil 4-form divergence obstruction over the hyperspherical 5-box.
-/

namespace Mo223404

open Classical Topology Matrix OMA.S_mo_223404

/-! ### Section 1: Basic KO lemmas, matrix continuity, and compactness of finite CW-complexes -/

lemma compactSpace_of_finite_cw (B : Type) [TopologicalSpace B]
    [CWComplex (Set.univ : Set B)] [RelCWComplex.Finite (Set.univ : Set B)] :
    CompactSpace B := by
  have hdim := Filter.eventually_atTop.mp
    (@RelCWComplex.FiniteDimensional.eventually_isEmpty_cell B _ Set.univ ∅ _ _)
  obtain ⟨N, hN⟩ := hdim
  have hfin := @RelCWComplex.FiniteType.finite_cell B _ Set.univ ∅ _ _
  have huniv : (Set.univ : Set B) =
      ⋃ n : Fin N, ⋃ j : RelCWComplex.cell (Set.univ : Set B) n.1,
        RelCWComplex.closedCell (C := (Set.univ : Set B)) n.1 j := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    have hx : x ∈ (Set.univ : Set B) := Set.mem_univ x
    rw [← CWComplex.union' (C := (Set.univ : Set B))] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, j, hxj⟩ := hx
    by_cases hn : n < N
    · exact ⟨⟨n, hn⟩, j, hxj⟩
    · exact False.elim ((hN n (not_lt.mp hn)).false j)
  refine ⟨?_⟩
  rw [huniv]
  refine isCompact_iUnion fun n => ?_
  have : Finite (RelCWComplex.cell (Set.univ : Set B) n.1) := hfin n.1
  exact isCompact_iUnion fun j => RelCWComplex.isCompact_closedCell

lemma classOf_eq_of_iso {B : Type} [TopologicalSpace B]
    {E F : RealVectorBundle B} (h : BundleIso E F) : classOf E = classOf F := by
  unfold classOf
  rw [QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of E - FreeAbelianGroup.of F ∈ KOKernel B :=
    AddSubgroup.subset_closure (Or.inl ⟨E, F, h, rfl⟩)
  have hneg := (KOKernel B).neg_mem hmem
  simpa [sub_eq_add_neg, add_comm] using hneg

lemma classOf_directSum {B : Type} [TopologicalSpace B]
    {E F S : RealVectorBundle B} (h : IsDirectSum E F S) :
    classOf S = classOf E + classOf F := by
  unfold classOf
  change QuotientAddGroup.mk (FreeAbelianGroup.of S) =
    QuotientAddGroup.mk (FreeAbelianGroup.of E + FreeAbelianGroup.of F)
  rw [QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of S - FreeAbelianGroup.of E - FreeAbelianGroup.of F ∈
      KOKernel B :=
    AddSubgroup.subset_closure (Or.inr ⟨E, F, S, h, rfl⟩)
  have hneg := (KOKernel B).neg_mem hmem
  convert hneg using 1
  abel

lemma bundleIso_refl {B : Type} [TopologicalSpace B] (E : RealVectorBundle B) :
    BundleIso E E := by
  let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
  exact ⟨fun _ => LinearEquiv.refl ℝ _, continuous_id, continuous_id⟩

lemma bundleIso_symm {B : Type} [TopologicalSpace B] {E F : RealVectorBundle B}
    (h : BundleIso E F) : BundleIso F E := by
  let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
  let _ := F.addCommGroup; let _ := F.module; let _ := F.totalTop
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨fun b => (L b).symm, h2, h1⟩

lemma bundleIso_trans {B : Type} [TopologicalSpace B] {E F G : RealVectorBundle B}
    (h1 : BundleIso E F) (h2 : BundleIso F G) : BundleIso E G := by
  let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
  let _ := F.addCommGroup; let _ := F.module; let _ := F.totalTop
  let _ := G.addCommGroup; let _ := G.module; let _ := G.totalTop
  obtain ⟨L1, h1f, h1b⟩ := h1
  obtain ⟨L2, h2f, h2b⟩ := h2
  exact ⟨fun b => (L1 b).trans (L2 b), h2f.comp h1f, h1b.comp h2b⟩

lemma continuous_matrix_mul {X : Type*} [TopologicalSpace X]
    {α β γ : Type*} [Fintype β]
    {A : X → Matrix α β ℝ} {C : X → Matrix β γ ℝ}
    (hA : Continuous A) (hC : Continuous C) :
    Continuous (fun x => A x * C x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hEq : (fun x => (A x * C x) i j) = fun x => ∑ k : β, A x i k * C x k j :=
    funext fun _ => Matrix.mul_apply
  rw [hEq]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hC))

lemma continuous_matrix_mulVec {X : Type*} [TopologicalSpace X]
    {α β : Type*} [Fintype β]
    {A : X → Matrix α β ℝ} {v : X → β → ℝ}
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun x => A x *ᵥ v x) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp hv)

lemma continuous_matrix_det {X : Type*} [TopologicalSpace X]
    {α : Type*} [Fintype α] [DecidableEq α]
    {A : X → Matrix α α ℝ} (hA : Continuous A) :
    Continuous (fun x => (A x).det) := by
  have hEq : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) • ∏ i : α, A x (σ i) i :=
    funext fun x => Matrix.det_apply (A x)
  rw [hEq]
  exact continuous_finsetSum _ fun σ _ =>
    Continuous.zsmul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply (σ i)).comp hA)) _

lemma continuous_matrix_adjugate {X : Type*} [TopologicalSpace X]
    {α : Type*} [Fintype α] [DecidableEq α]
    {A : X → Matrix α α ℝ} (hA : Continuous A) :
    Continuous (fun x => (A x).adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hEq : (fun x => (A x).adjugate i j) =
      fun x => ((A x).updateRow j (Pi.single i 1)).det :=
    funext fun x => Matrix.adjugate_apply (A x) i j
  rw [hEq]
  refine continuous_matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
  · simp [Matrix.updateRow_ne hr]
    exact (continuous_apply c).comp ((continuous_apply r).comp hA)

/-! ### Section 2: Idempotent matrix projection bundles `projBundle` -/

lemma idempotent_finrank_eq_trace {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (hP : P * P = P) :
    (Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) : ℝ) = P.trace := by
  let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) := Matrix.toLin' P
  have hT2 : T.comp T = T := by
    apply LinearMap.ext; intro v; ext i
    change (P *ᵥ (P *ᵥ v)) i = (P *ᵥ v) i
    rw [Matrix.mulVec_mulVec, hP]
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨w, rfl⟩, hv⟩
        have : T (T w) = T w := by simpa using LinearMap.congr_fun hT2 w
        rw [← this, hv]
      · rintro rfl; exact ⟨⟨0, map_zero T⟩, map_zero T⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨T v, LinearMap.mem_range_self T v, v - T v, ?_, add_sub_cancel (T v) v⟩
      rw [LinearMap.mem_ker, map_sub]
      have : T (T v) = T v := by simpa using LinearMap.congr_fun hT2 v
      rw [this, sub_self]
  let b1 := Module.finBasis ℝ (LinearMap.range T)
  let b2 := Module.finBasis ℝ (LinearMap.ker T)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range T) (LinearMap.ker T) hcompl
  let b := (b1.prod b2).map e
  have htr : LinearMap.trace ℝ (α → ℝ) T = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ α) T]
    congr 1; ext i j
    simp [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← htr, LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix b b T (Sum.inl i) (Sum.inl i) = 1 := by
    intro i; rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (b1 i : α → ℝ) := by simp [b, e, Module.Basis.prod_apply]
    have hTbi : T (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]; obtain ⟨w, hw⟩ := (b1 i).2; rw [← hw]
      simpa using LinearMap.congr_fun hT2 w
    rw [hTbi, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, LinearMap.toMatrix b b T (Sum.inr j) (Sum.inr j) = 0 := by
    intro j; rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (b2 j : α → ℝ) := by simp [b, e, Module.Basis.prod_apply]
    have hTbj : T (b (Sum.inr j)) = 0 := by rw [hbj]; exact (b2 j).2
    rw [hTbj, map_zero, Finsupp.zero_apply]
  simp [hleft, hright, T]

lemma idempotent_finrank_eq {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (hP : P * P = P) (r : ℕ) (htr : P.trace = (r : ℝ)) :
    Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) = r := by
  have h := idempotent_finrank_eq_trace P hP
  rw [htr] at h
  exact_mod_cast h

/-- Fiber of the projection bundle `Im(P) ⊆ ℝ^α`. -/
abbrev projFiber {α : Type} [Fintype α] (P : Matrix α α ℝ) : Type :=
  { v : α → ℝ // P *ᵥ v = v }

instance instAddCommGroupProjFiber {α : Type} [Fintype α] (P : Matrix α α ℝ) :
    AddCommGroup (projFiber P) where
  add u v := ⟨u.1 + v.1, by rw [Matrix.mulVec_add, u.2, v.2]⟩
  add_assoc u v w := Subtype.ext (add_assoc u.1 v.1 w.1)
  zero := ⟨0, Matrix.mulVec_zero _⟩
  zero_add u := Subtype.ext (zero_add u.1)
  add_zero u := Subtype.ext (add_zero u.1)
  nsmul n u := ⟨n • u.1, by rw [Matrix.mulVec_smul, u.2]⟩
  nsmul_zero u := Subtype.ext (zero_smul ℕ u.1)
  nsmul_succ n u := Subtype.ext (succ_nsmul u.1 n)
  neg u := ⟨-u.1, by rw [Matrix.mulVec_neg, u.2]⟩
  zsmul n u := ⟨n • u.1, by rw [Matrix.mulVec_smul, u.2]⟩
  zsmul_zero' u := Subtype.ext (zero_smul ℤ u.1)
  zsmul_succ' n u := Subtype.ext (SubNegMonoid.zsmul_succ' n u.1)
  zsmul_neg' n u := Subtype.ext (SubNegMonoid.zsmul_neg' n u.1)
  neg_add_cancel u := Subtype.ext (neg_add_cancel u.1)
  add_comm u v := Subtype.ext (add_comm u.1 v.1)

instance instModuleProjFiber {α : Type} [Fintype α] (P : Matrix α α ℝ) :
    Module ℝ (projFiber P) where
  smul c u := ⟨c • u.1, by rw [Matrix.mulVec_smul, u.2]⟩
  one_smul u := Subtype.ext (one_smul ℝ u.1)
  mul_smul a c u := Subtype.ext (mul_smul a c u.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c u v := Subtype.ext (smul_add c u.1 v.1)
  add_smul a c u := Subtype.ext (add_smul a c u.1)
  zero_smul u := Subtype.ext (zero_smul ℝ u.1)

/-- The real vector bundle `Im(P) ⊆ B × (α → ℝ)` of constant trace `r`. -/
def projBundle {B : Type} [TopologicalSpace B] {α : Type} [Fintype α] [DecidableEq α]
    (P : B → Matrix α α ℝ) (hP_cont : Continuous P) (hP_idem : ∀ b, P b * P b = P b)
    (r : ℕ) (hP_tr : ∀ b, (P b).trace = (r : ℝ)) : RealVectorBundle B where
  rank := r
  Fiber := fun b => projFiber (P b)
  addCommGroup := fun b => instAddCommGroupProjFiber (P b)
  module := fun b => instModuleProjFiber (P b)
  totalTop :=
    TopologicalSpace.induced (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) inferInstance
  projContinuous := by
    let _ : TopologicalSpace (Σ b : B, projFiber (P b)) :=
      TopologicalSpace.induced (fun x => (x.1, x.2.1)) inferInstance
    have hdom : Continuous (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) :=
      continuous_induced_dom
    exact continuous_fst.comp hdom
  locallyTrivial := by
    let _ : TopologicalSpace (Σ b : B, projFiber (P b)) :=
      TopologicalSpace.induced (fun x => (x.1, x.2.1)) inferInstance
    intro b₀
    let eqvFiber : ∀ b, projFiber (P b) ≃ₗ[ℝ] LinearMap.range (Matrix.toLin' (P b)) := fun b =>
      { toFun := fun v => ⟨v.1, ⟨v.1, v.2⟩⟩
        invFun := fun w => ⟨w.1, by
          obtain ⟨u, hu⟩ := w.2
          rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP_idem b]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfr : ∀ b, Module.finrank ℝ (projFiber (P b)) = r := fun b => by
      rw [(eqvFiber b).finrank_eq]
      exact idempotent_finrank_eq (P b) (hP_idem b) r (hP_tr b)
    let W₀ : Submodule ℝ (α → ℝ) := LinearMap.range (Matrix.toLin' (P b₀))
    have hW₀_dim : Module.finrank ℝ W₀ = r :=
      idempotent_finrank_eq (P b₀) (hP_idem b₀) r (hP_tr b₀)
    let e₀ : (Fin r → ℝ) ≃ₗ[ℝ] W₀ :=
      (Module.finBasisOfFinrankEq ℝ W₀ hW₀_dim).equivFun.symm
    let ι₀ : (Fin r → ℝ) →ₗ[ℝ] (α → ℝ) := W₀.subtype.comp e₀.toLinearMap
    let π₀ : (α → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      e₀.symm.toLinearMap.comp (LinearMap.rangeRestrict (Matrix.toLin' (P b₀)))
    have hπ₀_ι₀ : π₀.comp ι₀ = LinearMap.id := by
      apply LinearMap.ext; intro w
      have hw : P b₀ *ᵥ (e₀ w).1 = (e₀ w).1 := by
        obtain ⟨u, hu⟩ := (e₀ w).2
        rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP_idem b₀]
      have hrr : LinearMap.rangeRestrict (Matrix.toLin' (P b₀)) (ι₀ w) = e₀ w :=
        Subtype.ext hw
      change e₀.symm (LinearMap.rangeRestrict (Matrix.toLin' (P b₀)) (ι₀ w)) = w
      rw [hrr, LinearEquiv.symm_apply_apply]
    let A₀ : Matrix α (Fin r) ℝ := LinearMap.toMatrix' ι₀
    let B₀ : Matrix (Fin r) α ℝ := LinearMap.toMatrix' π₀
    have hBA₀ : B₀ * A₀ = 1 := by
      have : Matrix.toLin' (B₀ * A₀) = Matrix.toLin' (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
          hπ₀_ι₀, Matrix.toLin'_one]
      exact Matrix.toLin'.injective this
    have hPA₀ : P b₀ * A₀ = A₀ := by
      ext i j
      have hcol : (P b₀ * A₀) *ᵥ Pi.single j 1 = A₀ *ᵥ Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec]
        have hA : A₀ *ᵥ Pi.single j 1 = ι₀ (Pi.single j 1) := by
          change Matrix.toLin' (LinearMap.toMatrix' ι₀) (Pi.single j 1) = ι₀ (Pi.single j 1)
          rw [Matrix.toLin'_toMatrix']
        rw [hA]
        obtain ⟨u, hu⟩ := (e₀ (Pi.single j 1)).2
        change P b₀ *ᵥ (e₀ (Pi.single j 1)).1 = (e₀ (Pi.single j 1)).1
        rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP_idem b₀]
      simpa [Matrix.mulVec_single] using congr_fun hcol i
    let M : B → Matrix (Fin r) (Fin r) ℝ := fun b => B₀ * P b * A₀
    have hM_cont : Continuous M :=
      continuous_matrix_mul (continuous_matrix_mul continuous_const hP_cont) continuous_const
    have hMb₀ : M b₀ = 1 := by simp only [M, Matrix.mul_assoc, hPA₀, hBA₀]
    let U : Set B := { b : B | (M b).det ≠ 0 }
    have hU_open : IsOpen U := isOpen_ne.preimage (continuous_matrix_det hM_cont)
    have hb₀_U : b₀ ∈ U := by simp [U, hMb₀]
    let hf_lin : ∀ (b : U), projFiber (P b.1) →ₗ[ℝ] (Fin r → ℝ) := fun b =>
      { toFun := fun v => B₀ *ᵥ v.1
        map_add' := fun u v => Matrix.mulVec_add B₀ u.1 v.1
        map_smul' := fun c u => Matrix.mulVec_smul B₀ c u.1 }
    let hg_lin : ∀ (b : U), (Fin r → ℝ) →ₗ[ℝ] projFiber (P b.1) := fun b =>
      { toFun := fun w =>
          ⟨P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ w)), by rw [Matrix.mulVec_mulVec, hP_idem b.1]⟩
        map_add' := fun u v => Subtype.ext (by
          change P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ (u + v))) =
            P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ u)) + P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ v))
          simp [Matrix.mulVec_add])
        map_smul' := fun c u => Subtype.ext (by
          change P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ (c • u))) =
            c • (P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ u)))
          simp [Matrix.mulVec_smul]) }
    have hfg : ∀ (b : U) (w : Fin r → ℝ), hf_lin b (hg_lin b w) = w := by
      intro b w
      change B₀ *ᵥ (P b.1 *ᵥ (A₀ *ᵥ ((M b.1)⁻¹ *ᵥ w))) = w
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      change (M b.1 * (M b.1)⁻¹) *ᵥ w = w
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b.2), Matrix.one_mulVec]
    have hgf : ∀ (b : U) (v : projFiber (P b.1)), hg_lin b (hf_lin b v) = v := by
      intro b
      have : FiniteDimensional ℝ (projFiber (P b.1)) :=
        Module.Finite.equiv (eqvFiber b.1).symm
      have hinj : Function.Injective (hg_lin b) := by
        intro w1 w2 h
        have := congr_arg (hf_lin b) h
        simpa [hfg b] using this
      have hsurj : Function.Surjective (hg_lin b) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_fin_fun, hfr b.1])).mp hinj
      intro v
      obtain ⟨w, rfl⟩ := hsurj v
      rw [hfg b w]
    let L : (b : U) → projFiber (P b.1) ≃ₗ[ℝ] (Fin r → ℝ) := fun b =>
      LinearEquiv.ofLinearMap (hf_lin b) (hg_lin b)
        (LinearMap.ext (hfg b)) (LinearMap.ext (hgf b))
    refine ⟨U, hU_open, hb₀_U, L, ?_, ?_⟩
    · have hdom : Continuous (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) :=
        continuous_induced_dom
      refine continuous_prodMk.mpr ⟨?_, ?_⟩
      · exact (continuous_fst.comp (hdom.comp continuous_subtype_val)).subtype_mk _
      · exact continuous_matrix_mulVec continuous_const
          (continuous_snd.comp (hdom.comp continuous_subtype_val))
    · refine continuous_induced_rng.mpr (continuous_prodMk.mpr
        ⟨continuous_subtype_val.comp continuous_fst, ?_⟩)
      have hMinv_cont : Continuous (fun y : U × (Fin r → ℝ) => (M y.1.1)⁻¹) := by
        have hEq : (fun y : U × (Fin r → ℝ) => (M y.1.1)⁻¹) =
            fun y => (M y.1.1).det⁻¹ • (M y.1.1).adjugate := by
          ext y i j
          rw [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [hEq]
        exact Continuous.smul
          ((continuous_matrix_det (hM_cont.comp (continuous_subtype_val.comp continuous_fst))).inv₀
            (fun y => y.1.2))
          (continuous_matrix_adjugate (hM_cont.comp (continuous_subtype_val.comp continuous_fst)))
      have hcont_mat : Continuous (fun y : U × (Fin r → ℝ) => P y.1.1 * A₀ * (M y.1.1)⁻¹) :=
        continuous_matrix_mul
          (continuous_matrix_mul (hP_cont.comp (continuous_subtype_val.comp continuous_fst))
            continuous_const)
          hMinv_cont
      have hEq2 : (fun y : U × (Fin r → ℝ) => ((L y.1).symm y.2).1) =
          fun y => (P y.1.1 * A₀ * (M y.1.1)⁻¹) *ᵥ y.2 := by
        ext y i
        change (P y.1.1 *ᵥ (A₀ *ᵥ ((M y.1.1)⁻¹ *ᵥ y.2))) i = _
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hEq2]
      exact continuous_matrix_mulVec hcont_mat continuous_snd

lemma bundleIso_projBundle {B : Type} [TopologicalSpace B]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : B → Matrix α α ℝ} {hPc hPi r hPt}
    {Q : B → Matrix β β ℝ} {hQc hQi s hQt}
    (U : B → Matrix β α ℝ) (V : B → Matrix α β ℝ)
    (hUc : Continuous U) (hVc : Continuous V)
    (hUV : ∀ b, U b * V b = Q b) (hVU : ∀ b, V b * U b = P b)
    (hQU : ∀ b, Q b * U b = U b) (hPV : ∀ b, P b * V b = V b) :
    BundleIso (projBundle P hPc hPi r hPt) (projBundle Q hQc hQi s hQt) := by
  let tP := (projBundle P hPc hPi r hPt).totalTop
  let tQ := (projBundle Q hQc hQi s hQt).totalTop
  let L : (b : B) → projFiber (P b) ≃ₗ[ℝ] projFiber (Q b) := fun b =>
    { toFun := fun v => ⟨U b *ᵥ v.1, by rw [Matrix.mulVec_mulVec, hQU b]⟩
      invFun := fun w => ⟨V b *ᵥ w.1, by rw [Matrix.mulVec_mulVec, hPV b]⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun c u => Subtype.ext (by
        change U b *ᵥ (c • u.1) = c • (U b *ᵥ u.1); exact Matrix.mulVec_smul _ _ _)
      left_inv := fun v => Subtype.ext (by
        change V b *ᵥ (U b *ᵥ v.1) = v.1
        rw [Matrix.mulVec_mulVec, hVU b, v.2])
      right_inv := fun w => Subtype.ext (by
        change U b *ᵥ (V b *ᵥ w.1) = w.1
        rw [Matrix.mulVec_mulVec, hUV b, w.2]) }
  refine ⟨L, ?_, ?_⟩
  · have hdom : @Continuous _ _ tP _ (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) :=
      continuous_induced_dom
    change @Continuous _ _ tP
      (TopologicalSpace.induced (fun y : Σ b : B, projFiber (Q b) => (y.1, y.2.1)) inferInstance) _
    exact continuous_induced_rng.mpr (continuous_prodMk.mpr
      ⟨continuous_fst.comp hdom,
        continuous_matrix_mulVec (hUc.comp (continuous_fst.comp hdom))
          (continuous_snd.comp hdom)⟩)
  · have hdom : @Continuous _ _ tQ _ (fun y : Σ b : B, projFiber (Q b) => (y.1, y.2.1)) :=
      continuous_induced_dom
    change @Continuous _ _ tQ
      (TopologicalSpace.induced (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) inferInstance) _
    exact continuous_induced_rng.mpr (continuous_prodMk.mpr
      ⟨continuous_fst.comp hdom,
        continuous_matrix_mulVec (hVc.comp (continuous_fst.comp hdom))
          (continuous_snd.comp hdom)⟩)

lemma isDirectSum_projBundle_add {B : Type} [TopologicalSpace B]
    {α : Type} [Fintype α] [DecidableEq α]
    {P : B → Matrix α α ℝ} {hPc hPi r hPt}
    {Q : B → Matrix α α ℝ} {hQc hQi s hQt}
    (hPQ : ∀ b, P b * Q b = 0) (hQP : ∀ b, Q b * P b = 0)
    (hSc : Continuous (fun b => P b + Q b))
    (hSi : ∀ b, (P b + Q b) * (P b + Q b) = P b + Q b)
    (hSt : ∀ b, (P b + Q b).trace = ((r + s : ℕ) : ℝ)) :
    IsDirectSum (projBundle P hPc hPi r hPt) (projBundle Q hQc hQi s hQt)
      (projBundle (fun b => P b + Q b) hSc hSi (r + s) hSt) := by
  let tP : TopologicalSpace (Σ b : B, projFiber (P b)) := (projBundle P hPc hPi r hPt).totalTop
  let tQ : TopologicalSpace (Σ b : B, projFiber (Q b)) := (projBundle Q hQc hQi s hQt).totalTop
  let tS : TopologicalSpace (Σ b : B, projFiber (P b + Q b)) :=
    (projBundle (fun b => P b + Q b) hSc hSi (r + s) hSt).totalTop
  let L : (b : B) → (projFiber (P b) × projFiber (Q b)) ≃ₗ[ℝ] projFiber (P b + Q b) := fun b =>
    { toFun := fun vw => ⟨vw.1.1 + vw.2.1, by
        rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, vw.1.2, vw.2.2]
        have h1 : P b *ᵥ vw.2.1 = 0 := by
          rw [← vw.2.2, Matrix.mulVec_mulVec, hPQ b, Matrix.zero_mulVec]
        have h2 : Q b *ᵥ vw.1.1 = 0 := by
          rw [← vw.1.2, Matrix.mulVec_mulVec, hQP b, Matrix.zero_mulVec]
        rw [h1, h2, add_zero, zero_add]⟩
      invFun := fun z =>
        (⟨P b *ᵥ z.1, by rw [Matrix.mulVec_mulVec, hPi b]⟩,
         ⟨Q b *ᵥ z.1, by rw [Matrix.mulVec_mulVec, hQi b]⟩)
      map_add' := fun x y => Subtype.ext (by
        change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = (x.1.1 + x.2.1) + (y.1.1 + y.2.1)
        abel)
      map_smul' := fun c x => Subtype.ext (by
        change c • x.1.1 + c • x.2.1 = c • (x.1.1 + x.2.1)
        rw [smul_add])
      left_inv := fun vw => Prod.ext
        (Subtype.ext (by
          change P b *ᵥ (vw.1.1 + vw.2.1) = vw.1.1
          rw [Matrix.mulVec_add, vw.1.2, ← vw.2.2, Matrix.mulVec_mulVec, hPQ b,
            Matrix.zero_mulVec, add_zero]))
        (Subtype.ext (by
          change Q b *ᵥ (vw.1.1 + vw.2.1) = vw.2.1
          rw [Matrix.mulVec_add, vw.2.2, ← vw.1.2, Matrix.mulVec_mulVec, hQP b,
            Matrix.zero_mulVec, zero_add]))
      right_inv := fun z => Subtype.ext (by
        change P b *ᵥ z.1 + Q b *ᵥ z.1 = z.1
        rw [← Matrix.add_mulVec, z.2]) }
  refine ⟨L, ?_, ?_⟩
  · dsimp only [projBundle]
    let tPQ : TopologicalSpace (Σ b : B, projFiber (P b) × projFiber (Q b)) :=
      TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) tP ⊓
      TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) tQ
    let _ : TopologicalSpace (Σ b : B, projFiber (P b) × projFiber (Q b)) := tPQ
    have hp1 : @Continuous (Σ b : B, projFiber (P b) × projFiber (Q b))
        (Σ b : B, projFiber (P b)) tPQ tP (fun x => ⟨x.1, x.2.1⟩) :=
      continuous_def.mpr fun s hs =>
        (inf_le_left : tPQ ≤ TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) tP) _ ⟨s, hs, rfl⟩
    have hp2 : @Continuous (Σ b : B, projFiber (P b) × projFiber (Q b))
        (Σ b : B, projFiber (Q b)) tPQ tQ (fun x => ⟨x.1, x.2.2⟩) :=
      continuous_def.mpr fun s hs =>
        (inf_le_right : tPQ ≤ TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) tQ) _ ⟨s, hs, rfl⟩
    have h1 : Continuous (fun x : Σ b : B, projFiber (P b) × projFiber (Q b) => (x.1, x.2.1.1)) :=
      (@continuous_induced_dom _ _ (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) _).comp hp1
    have h2 : Continuous (fun x : Σ b : B, projFiber (P b) × projFiber (Q b) => (x.1, x.2.2.1)) :=
      (@continuous_induced_dom _ _ (fun x : Σ b : B, projFiber (Q b) => (x.1, x.2.1)) _).comp hp2
    exact continuous_induced_rng.mpr (continuous_prodMk.mpr
      ⟨continuous_fst.comp h1, (continuous_snd.comp h1).add (continuous_snd.comp h2)⟩)
  · have hdom : @Continuous _ _ tS _ (fun y : Σ b : B, projFiber (P b + Q b) => (y.1, y.2.1)) :=
      continuous_induced_dom
    refine continuous_inf_rng.mpr ⟨?_, ?_⟩
    · refine continuous_induced_rng.mpr ?_
      change @Continuous _ _ tS
        (TopologicalSpace.induced (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1))
          inferInstance) _
      exact continuous_induced_rng.mpr (continuous_prodMk.mpr ⟨continuous_fst.comp hdom,
        continuous_matrix_mulVec (hPc.comp (continuous_fst.comp hdom))
          (continuous_snd.comp hdom)⟩)
    · refine continuous_induced_rng.mpr ?_
      change @Continuous _ _ tS
        (TopologicalSpace.induced (fun x : Σ b : B, projFiber (Q b) => (x.1, x.2.1))
          inferInstance) _
      exact continuous_induced_rng.mpr (continuous_prodMk.mpr ⟨continuous_fst.comp hdom,
        continuous_matrix_mulVec (hQc.comp (continuous_fst.comp hdom))
          (continuous_snd.comp hdom)⟩)

private lemma trace_one_fin_const (B : Type) (r : ℕ) :
    ∀ _ : B, (1 : Matrix (Fin r) (Fin r) ℝ).trace = (r : ℝ) := fun _ => by
  simp [Matrix.trace]

lemma bundleIso_projBundle_one (B : Type) [TopologicalSpace B] (r : ℕ) :
    BundleIso (TrivialBundle B r)
      (projBundle (fun _ : B => (1 : Matrix (Fin r) (Fin r) ℝ))
        continuous_const (fun _ => one_mul 1) r (trace_one_fin_const B r)) := by
  let tT := (TrivialBundle B r).totalTop
  let tP := (projBundle (fun _ : B => (1 : Matrix (Fin r) (Fin r) ℝ))
    continuous_const (fun _ => one_mul 1) r (fun _ => by simp [Matrix.trace])).totalTop
  let L : (b : B) → (Fin r → ℝ) ≃ₗ[ℝ] projFiber (1 : Matrix (Fin r) (Fin r) ℝ) := fun _ =>
    { toFun := fun v => ⟨v, Matrix.one_mulVec v⟩
      invFun := fun w => w.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, ?_, ?_⟩
  · have hdom : @Continuous _ _ tT _ (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) :=
      continuous_induced_dom
    change @Continuous _ _ tT
      (TopologicalSpace.induced
        (fun y : Σ _ : B, projFiber (1 : Matrix (Fin r) (Fin r) ℝ) => (y.1, y.2.1))
        inferInstance) _
    exact continuous_induced_rng.mpr hdom
  · have hdom : @Continuous _ _ tP _
        (fun y : Σ _ : B, projFiber (1 : Matrix (Fin r) (Fin r) ℝ) => (y.1, y.2.1)) :=
      continuous_induced_dom
    change @Continuous _ _ tP
      (TopologicalSpace.induced (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) inferInstance) _
    exact continuous_induced_rng.mpr hdom

/-! ### Section 3: Kronecker products and finite orthogonal sums in KO(B) -/

def kron {α β : Type*} (A : Matrix α α ℝ) (C : Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  fun i j => A i.1 j.1 * C i.2 j.2

lemma kron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A1 A2 : Matrix α α ℝ) (C1 C2 : Matrix β β ℝ) :
    kron A1 C1 * kron A2 C2 = kron (A1 * A2) (C1 * C2) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rw [Matrix.mul_apply]
  simp only [kron, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma kron_trace {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (kron A C).trace = A.trace * C.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kron, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

lemma continuous_kron {B : Type} [TopologicalSpace B] {α β : Type*}
    {A : B → Matrix α α ℝ} {C : B → Matrix β β ℝ}
    (hA : Continuous A) (hC : Continuous C) :
    Continuous (fun b => kron (A b) (C b)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (((continuous_apply j.1).comp ((continuous_apply i.1).comp hA)).mul
      ((continuous_apply j.2).comp ((continuous_apply i.2).comp hC)))

lemma classOf_projBundle_sum {B : Type} [TopologicalSpace B]
    {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι)
    (Q : ι → B → Matrix α α ℝ)
    (hQc : ∀ i ∈ S, Continuous (Q i))
    (hQi : ∀ i ∈ S, ∀ b, Q i b * Q i b = Q i b)
    (hQorth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ b, Q i b * Q j b = 0)
    (r : ι → ℕ)
    (hQt : ∀ i ∈ S, ∀ b, (Q i b).trace = (r i : ℝ)) :
    ∃ (hSc : Continuous (fun b => ∑ i ∈ S, Q i b))
      (hSi : ∀ b, (∑ i ∈ S, Q i b) * (∑ i ∈ S, Q i b) = ∑ i ∈ S, Q i b)
      (hSt : ∀ b, (∑ i ∈ S, Q i b).trace = ((∑ i ∈ S, r i : ℕ) : ℝ)),
      classOf (projBundle (fun b => ∑ i ∈ S, Q i b) hSc hSi (∑ i ∈ S, r i) hSt) =
        ∑ i ∈ S.attach, classOf (projBundle (Q i.1) (hQc i.1 i.2) (hQi i.1 i.2)
          (r i.1) (hQt i.1 i.2)) := by
  induction S using Finset.induction with
  | empty =>
    have hSc : Continuous (fun _ : B => (0 : Matrix α α ℝ)) := continuous_const
    have hSi : ∀ _ : B, (0 : Matrix α α ℝ) * 0 = 0 := fun _ => zero_mul 0
    have hSt : ∀ _ : B, (0 : Matrix α α ℝ).trace = ((0 : ℕ) : ℝ) := fun _ => by
      simp [Matrix.trace]
    refine ⟨by simp [hSc], by simp, by simp [Matrix.trace], ?_⟩
    simp only [Finset.sum_empty, Finset.attach_empty]
    let Z := projBundle (fun _ : B => (0 : Matrix α α ℝ)) hSc hSi 0 hSt
    have hds : IsDirectSum Z Z Z := by
      have h := isDirectSum_projBundle_add (P := fun _ : B => (0 : Matrix α α ℝ))
        (Q := fun _ : B => (0 : Matrix α α ℝ))
        (hPc := hSc) (hPi := hSi) (r := 0) (hPt := hSt)
        (hQc := hSc) (hQi := hSi) (s := 0) (hQt := hSt)
        (fun _ => zero_mul 0) (fun _ => zero_mul 0)
        (by simp [hSc]) (by simp) (by simp [Matrix.trace])
      simpa [Z] using h
    have heq := classOf_directSum hds
    have hzero : classOf Z = 0 := by
      have := congr_arg (fun x => x - classOf Z) heq
      simpa using this.symm
    exact hzero
  | @insert a S ha ih =>
    have hQc' : ∀ i ∈ S, Continuous (Q i) := fun i hi => hQc i (Finset.mem_insert_of_mem hi)
    have hQi' : ∀ i ∈ S, ∀ b, Q i b * Q i b = Q i b :=
      fun i hi => hQi i (Finset.mem_insert_of_mem hi)
    have hQorth' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ b, Q i b * Q j b = 0 :=
      fun i hi j hj => hQorth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hQt' : ∀ i ∈ S, ∀ b, (Q i b).trace = (r i : ℝ) :=
      fun i hi => hQt i (Finset.mem_insert_of_mem hi)
    obtain ⟨hSc', hSi', hSt', hsum'⟩ := ih hQc' hQi' hQorth' hQt'
    have ha_mem : a ∈ insert a S := Finset.mem_insert_self a S
    have hQa_c := hQc a ha_mem
    have hQa_i := hQi a ha_mem
    have hQa_t := hQt a ha_mem
    have hPQ : ∀ b, Q a b * (∑ i ∈ S, Q i b) = 0 := by
      intro b; rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun i hi =>
        hQorth a ha_mem i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)) b
    have hQP : ∀ b, (∑ i ∈ S, Q i b) * Q a b = 0 := by
      intro b; rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun i hi =>
        hQorth i (Finset.mem_insert_of_mem hi) a ha_mem (fun h => ha (h ▸ hi)) b
    have hSc : Continuous (fun b => ∑ i ∈ insert a S, Q i b) := by
      have : (fun b => ∑ i ∈ insert a S, Q i b) = fun b => Q a b + ∑ i ∈ S, Q i b :=
        funext fun b => Finset.sum_insert ha
      rw [this]; exact hQa_c.add hSc'
    have hSi : ∀ b, (∑ i ∈ insert a S, Q i b) * (∑ i ∈ insert a S, Q i b) =
        ∑ i ∈ insert a S, Q i b := by
      intro b
      rw [Finset.sum_insert ha, add_mul, mul_add, mul_add, hQa_i b, hPQ b, hQP b, hSi' b,
        add_zero, zero_add]
    have hSt : ∀ b, (∑ i ∈ insert a S, Q i b).trace = ((∑ i ∈ insert a S, r i : ℕ) : ℝ) := by
      intro b
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.trace_add, hQa_t b, hSt' b]
      push_cast; rfl
    refine ⟨hSc, hSi, hSt, ?_⟩
    have hds := isDirectSum_projBundle_add
      (P := Q a) (hPc := hQa_c) (hPi := hQa_i) (r := r a) (hPt := hQa_t)
      (Q := fun b => ∑ i ∈ S, Q i b) (hQc := hSc') (hQi := hSi')
      (s := ∑ i ∈ S, r i) (hQt := hSt') hPQ hQP
      (hQa_c.add hSc')
      (fun b => by rw [add_mul, mul_add, mul_add, hQa_i b, hPQ b, hQP b, hSi' b,
        add_zero, zero_add])
      (fun b => by rw [Matrix.trace_add, hQa_t b, hSt' b]; push_cast; rfl)
    have hcls1 : classOf (projBundle (fun b => ∑ i ∈ insert a S, Q i b) hSc hSi
        (∑ i ∈ insert a S, r i) hSt) =
        classOf (projBundle (fun b => Q a b + ∑ i ∈ S, Q i b) (hQa_c.add hSc')
          (fun b => by rw [add_mul, mul_add, mul_add, hQa_i b, hPQ b, hQP b, hSi' b,
            add_zero, zero_add])
          (r a + ∑ i ∈ S, r i)
          (fun b => by rw [Matrix.trace_add, hQa_t b, hSt' b]; push_cast; rfl)) := by
      apply classOf_eq_of_iso
      refine bundleIso_projBundle (fun b => ∑ i ∈ insert a S, Q i b)
        (fun b => ∑ i ∈ insert a S, Q i b) hSc hSc
        (fun b => by rw [hSi b, Finset.sum_insert ha])
        (fun b => hSi b)
        (fun b => by
          have heq : Q a b + ∑ i ∈ S, Q i b = ∑ i ∈ insert a S, Q i b :=
            (Finset.sum_insert (f := fun i => Q i b) ha).symm
          rw [heq, hSi b])
        (fun b => hSi b)
    rw [hcls1, classOf_directSum hds, hsum']
    let F : ι → KO B := fun i =>
      if h : i ∈ insert a S then
        classOf (projBundle (Q i) (hQc i h) (hQi i h) (r i) (hQt i h))
      else 0
    have hLHS : ∑ i ∈ (insert a S).attach,
        classOf (projBundle (Q i.1) (hQc i.1 i.2) (hQi i.1 i.2) (r i.1) (hQt i.1 i.2)) =
        ∑ i ∈ insert a S, F i := by
      rw [← Finset.sum_attach (insert a S) F]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [F]; rw [dif_pos i.2]
    rw [hLHS, Finset.sum_insert ha]
    simp only [F, ha_mem, ↓reduceDIte]
    congr 1
    rw [← Finset.sum_attach S F]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [F]; rw [dif_pos (Finset.mem_insert_of_mem i.2)]

private lemma kron_one_idem {B α : Type} [Fintype α] [DecidableEq α]
    (P : B → Matrix α α ℝ) (hPi : ∀ b, P b * P b = P b) (k : ℕ) :
    ∀ b, kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ) *
      kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ) =
      kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ) := fun b => by
  rw [kron_mul, hPi b, one_mul]

private lemma kron_one_trace {B α : Type} [Fintype α] [DecidableEq α]
    (P : B → Matrix α α ℝ) (r : ℕ) (hPt : ∀ b, (P b).trace = (r : ℝ)) (k : ℕ) :
    ∀ b, (kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ)).trace = ((r * k : ℕ) : ℝ) := fun b => by
  rw [kron_trace, hPt b]; simp [Matrix.trace]

lemma classOf_kron_one_right {B : Type} [TopologicalSpace B]
    {α : Type} [Fintype α] [DecidableEq α]
    (P : B → Matrix α α ℝ) (hPc : Continuous P) (hPi : ∀ b, P b * P b = P b)
    (r : ℕ) (hPt : ∀ b, (P b).trace = (r : ℝ)) (k : ℕ) :
    classOf (projBundle (fun b => kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ))
      (continuous_kron hPc continuous_const)
      (kron_one_idem P hPi k)
      (r * k) (kron_one_trace P r hPt k)) =
    k • classOf (projBundle P hPc hPi r hPt) := by
  let Q : Fin k → B → Matrix (α × Fin k) (α × Fin k) ℝ :=
    fun j b => kron (P b) (Matrix.single j j 1)
  have hQsum : ∀ b, (∑ j : Fin k, Q j b) = kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    intro b; ext ⟨a1, j1⟩ ⟨a2, j2⟩
    simp only [Matrix.sum_apply, Q, kron, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases h : j1 = j2
    · subst h; simp [Finset.sum_ite_eq']
    · simp only [h, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬(j = j1 ∧ j = j2) := fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
      simp [this]
  have hQc : ∀ j ∈ (Finset.univ : Finset (Fin k)), Continuous (Q j) := fun j _ =>
    continuous_kron hPc continuous_const
  have hQi : ∀ j ∈ (Finset.univ : Finset (Fin k)), ∀ b, Q j b * Q j b = Q j b := by
    intro j _ b; dsimp only [Q]; rw [kron_mul, hPi b]; congr 1
    ext x y; rw [Matrix.mul_apply]; simp only [Matrix.single, Matrix.of_apply]
    by_cases h1 : j = x ∧ j = y
    · obtain ⟨rfl, rfl⟩ := h1; simp
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases h2 : j = x ∧ j = t
      · obtain ⟨rfl, rfl⟩ := h2
        have hxy : ¬(j = y) := fun hy => h1 ⟨rfl, hy⟩
        simp [hxy]
      · simp [h2]
  have hQorth : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j → ∀ b, Q i b * Q j b = 0 := by
    intro i _ j _ hij b; dsimp only [Q]; rw [kron_mul, hPi b]
    ext ⟨a1, x1⟩ ⟨a2, x2⟩
    simp only [kron, Matrix.zero_apply]
    rw [Matrix.mul_apply]
    have : ∑ t : Fin k, Matrix.single i i (1 : ℝ) x1 t * Matrix.single j j 1 t x2 = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : i = x1 ∧ i = t
      · have h2 : ¬(j = t ∧ j = x2) := fun ⟨hjt, _⟩ => hij (h1.2.trans hjt.symm)
        simp [h1, h2]
      · simp [h1]
    rw [this, mul_zero]
  have hQt : ∀ j ∈ (Finset.univ : Finset (Fin k)), ∀ b, (Q j b).trace = (r : ℝ) := by
    intro j _ b; dsimp only [Q]; rw [kron_trace, hPt b]
    have : (Matrix.single j j (1 : ℝ)).trace = 1 := by simp [Matrix.trace, Matrix.single]
    rw [this, mul_one]
  obtain ⟨hSc, hSi, hSt, hsum⟩ :=
    classOf_projBundle_sum (Finset.univ : Finset (Fin k)) Q hQc hQi hQorth (fun _ => r) hQt
  have hQiso : ∀ j : Fin k,
      classOf (projBundle (Q j) (hQc j (Finset.mem_univ j)) (hQi j (Finset.mem_univ j))
        r (hQt j (Finset.mem_univ j))) = classOf (projBundle P hPc hPi r hPt) := by
    intro j
    apply classOf_eq_of_iso
    let U : B → Matrix α (α × Fin k) ℝ := fun b i p => if p.2 = j then P b i p.1 else 0
    let V : B → Matrix (α × Fin k) α ℝ := fun b p i => if p.2 = j then P b p.1 i else 0
    refine bundleIso_projBundle U V ?_ ?_ ?_ ?_ ?_ ?_
    · exact continuous_pi fun i => continuous_pi fun p => by
        by_cases hp : p.2 = j
        · simp only [U, hp, ↓reduceIte]
          exact (continuous_apply p.1).comp ((continuous_apply i).comp hPc)
        · simp only [U, hp, ↓reduceIte]; exact continuous_const
    · exact continuous_pi fun p => continuous_pi fun i => by
        by_cases hp : p.2 = j
        · simp only [V, hp, ↓reduceIte]
          exact (continuous_apply i).comp ((continuous_apply p.1).comp hPc)
        · simp only [V, hp, ↓reduceIte]; exact continuous_const
    · intro b; ext a1 a2; rw [Matrix.mul_apply]; dsimp only [U, V]; rw [Fintype.sum_prod_type]
      have h1 : ∀ x : α, ∑ y : Fin k, (if y = j then P b a1 x else 0) *
          (if y = j then P b x a2 else 0) = P b a1 x * P b x a2 := fun x => by
        rw [Finset.sum_eq_single j] <;> simp_all
      simp_rw [h1]; exact congr_fun (congr_fun (hPi b) a1) a2
    · intro b; ext ⟨a1, j1⟩ ⟨a2, j2⟩; rw [Matrix.mul_apply]
      dsimp only [U, V, Q, kron, Matrix.single, Matrix.of_apply]
      by_cases h1 : j1 = j
      · by_cases h2 : j2 = j
        · subst h1; subst h2; simp only [↓reduceIte, and_self, mul_one]
          exact congr_fun (congr_fun (hPi b) a1) a2
        · simp [h1, h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    · intro b; ext a1 ⟨a2, j2⟩; rw [Matrix.mul_apply]; dsimp only [U]
      by_cases h2 : j2 = j
      · simp only [h2, ↓reduceIte]; exact congr_fun (congr_fun (hPi b) a1) a2
      · simp [h2]
    · intro b; ext ⟨a1, j1⟩ a2; rw [Matrix.mul_apply]
      dsimp only [Q, kron, Matrix.single, Matrix.of_apply, V]; rw [Fintype.sum_prod_type]
      by_cases h1 : j1 = j
      · subst h1
        have hstep : ∀ x : α, ∑ y : Fin k,
            P b a1 x * (if j1 = j1 ∧ j1 = y then (1 : ℝ) else 0) *
              (if y = j1 then P b x a2 else 0) = P b a1 x * P b x a2 := fun x => by
          rw [Finset.sum_eq_single j1]
          · simp
          · intro y _ hy; simp [hy]
          · intro hj; exact False.elim (hj (Finset.mem_univ j1))
        rw [Finset.sum_congr rfl fun x _ => hstep x, if_pos rfl]
        exact congr_fun (congr_fun (hPi b) a1) a2
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp [Ne.symm h1]
  have hLeft :
      classOf (projBundle (fun b => kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ))
        (continuous_kron hPc continuous_const)
        (fun b => by rw [kron_mul, hPi b, one_mul])
        (r * k) (fun b => by rw [kron_trace, hPt b]; simp [Matrix.trace])) =
      classOf (projBundle (fun b => ∑ j ∈ (Finset.univ : Finset (Fin k)), Q j b)
        hSc hSi (∑ _ ∈ (Finset.univ : Finset (Fin k)), r) hSt) := by
    apply classOf_eq_of_iso
    refine bundleIso_projBundle
      (fun b => kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ))
      (fun b => kron (P b) (1 : Matrix (Fin k) (Fin k) ℝ))
      (continuous_kron hPc continuous_const) (continuous_kron hPc continuous_const)
      (fun b => by rw [kron_mul, hPi b, one_mul, hQsum b])
      (fun b => by rw [kron_mul, hPi b, one_mul])
      (fun b => by rw [hQsum b, kron_mul, hPi b, one_mul])
      (fun b => by rw [kron_mul, hPi b, one_mul])
  rw [hLeft, hsum]
  have : (∑ j ∈ (Finset.univ : Finset (Fin k)).attach,
      classOf (projBundle (Q j.1) (hQc j.1 j.2) (hQi j.1 j.2) r (hQt j.1 j.2))) =
      ∑ _j ∈ (Finset.univ : Finset (Fin k)).attach, classOf (projBundle P hPc hPi r hPt) :=
    Finset.sum_congr rfl fun j _ => hQiso j.1
  rw [this, Finset.sum_const, Finset.card_attach, Finset.card_univ, Fintype.card_fin]

/-! ### Section 4: Abstract Clifford/Dirac Koszul cancellation lemma -/

/-- `m`-fold tensor product of matrices on `Fin m → γ`. -/
def mkTensor {m : ℕ} {γ : Type*} (Ms : Fin m → Matrix γ γ ℝ) :
    Matrix (Fin m → γ) (Fin m → γ) ℝ :=
  fun u v => ∏ i : Fin m, Ms i (u i) (v i)

lemma mkTensor_mul {m : ℕ} {γ : Type*} [Fintype γ]
    (Ms Ns : Fin m → Matrix γ γ ℝ) :
    mkTensor Ms * mkTensor Ns = mkTensor (fun i => Ms i * Ns i) := by
  ext u v; rw [Matrix.mul_apply]; dsimp only [mkTensor]
  have hprod : (∏ i : Fin m, ∑ w : γ, Ms i (u i) w * Ns i w (v i)) =
      ∑ w : Fin m → γ, ∏ i : Fin m, (Ms i (u i) (w i) * Ns i (w i) (v i)) :=
    Fintype.prod_sum (fun i w => Ms i (u i) w * Ns i w (v i))
  simp_rw [Matrix.mul_apply]; rw [hprod]
  exact Finset.sum_congr rfl fun w _ => Finset.prod_mul_distrib.symm

lemma mkTensor_trace {m : ℕ} {γ : Type*} [Fintype γ] (Ms : Fin m → Matrix γ γ ℝ) :
    (mkTensor Ms).trace = ∏ i : Fin m, (Ms i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, mkTensor]
  exact (Fintype.prod_sum (fun i w => Ms i w w)).symm

lemma continuous_mkTensor {B : Type} [TopologicalSpace B] {m : ℕ} {γ : Type*}
    {Ms : Fin m → B → Matrix γ γ ℝ} (hMs : ∀ i, Continuous (Ms i)) :
    Continuous (fun b => mkTensor (fun i => Ms i b)) :=
  continuous_pi fun u => continuous_pi fun v =>
    continuous_finsetProd _ fun i _ =>
      (continuous_apply (v i)).comp ((continuous_apply (u i)).comp (hMs i))

/-- Slot-tensor multiplication helper: multiplies two matrices acting on `(β × (Fin m → γ))`
via `(A_slot)` on `(β, slot j₀)` (supported on `Sum.inl`) and `R i` on all other slots `i ≠ j₀`. -/
def slotMat {m : ℕ} {α1 α2 αη : Type*} {d : ℕ} (j₀ : Fin m)
    (A : Matrix (α1 × αη) (α2 × αη) ℝ)
    (R : Fin m → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ) :
    Matrix (α1 × (Fin m → αη ⊕ Fin d)) (α2 × (Fin m → αη ⊕ Fin d)) ℝ :=
  fun ⟨a, u⟩ ⟨b, v⟩ =>
    match u j₀, v j₀ with
    | Sum.inl x, Sum.inl y =>
      A (a, x) (b, y) * ∏ i ∈ Finset.univ.erase j₀, R i (u i) (v i)
    | _, _ => 0

lemma continuous_slotMat {B : Type} [TopologicalSpace B] {m d : ℕ} {α1 α2 αη : Type*}
    (j₀ : Fin m)
    {A : B → Matrix (α1 × αη) (α2 × αη) ℝ}
    {R : Fin m → B → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ}
    (hA : Continuous A) (hR : ∀ i, Continuous (R i)) :
    Continuous (fun b => slotMat j₀ (A b) (fun i => R i b)) := by
  refine continuous_pi fun ⟨a, u⟩ => continuous_pi fun ⟨c, v⟩ => ?_
  dsimp only [slotMat]
  cases hu : u j₀ <;> cases hv : v j₀
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hA)).mul
      (continuous_finsetProd _ fun i _ =>
        (continuous_apply (v i)).comp ((continuous_apply (u i)).comp (hR i)))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma slotMat_mul {m d : ℕ} {α1 α2 α3 αη : Type*}
    [Fintype α2] [Fintype αη] [Nonempty αη]
    (j₀ : Fin m)
    (A : Matrix (α1 × αη) (α2 × αη) ℝ)
    (C : Matrix (α2 × αη) (α3 × αη) ℝ)
    (R1 R2 : Fin m → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ) :
    slotMat j₀ A R1 * slotMat j₀ C R2 =
      slotMat j₀ (A * C) (fun i => R1 i * R2 i) := by
  let γ := αη ⊕ Fin d
  let splitE : (Fin m → γ) ≃ γ × ({ i : Fin m // i ≠ j₀ } → γ) :=
    { toFun := fun w => (w j₀, fun i => w i.1)
      invFun := fun p i => if h : i = j₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun w => by ext i; by_cases h : i = j₀ <;> simp [h]
      right_inv := fun ⟨g, r⟩ => Prod.ext (by simp) (by ext ⟨i, hi⟩; simp [hi]) }
  have hrest : ∀ (u1 u2 : Fin m → γ),
      (∑ r : { i : Fin m // i ≠ j₀ } → γ,
        (∏ i ∈ Finset.univ.erase j₀, R1 i (u1 i)
          (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩)) *
        (∏ i ∈ Finset.univ.erase j₀, R2 i
          (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩) (u2 i))) =
      ∏ i ∈ Finset.univ.erase j₀, (R1 i * R2 i) (u1 i) (u2 i) := by
    intro u1 u2
    have h1 : ∀ r : { i : Fin m // i ≠ j₀ } → γ,
        (∏ i ∈ Finset.univ.erase j₀, R1 i (u1 i)
          (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩)) *
        (∏ i ∈ Finset.univ.erase j₀, R2 i
          (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩) (u2 i)) =
        ∏ i : { i : Fin m // i ≠ j₀ },
          (R1 i.1 (u1 i.1) (r i) * R2 i.1 (r i) (u2 i.1)) := by
      intro r; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by simp [Finset.ne_of_mem_erase hi])
    simp_rw [h1]
    rw [← Fintype.prod_sum
      (fun (i : { i : Fin m // i ≠ j₀ }) (w : γ) => R1 i.1 (u1 i.1) w * R2 i.1 w (u2 i.1))]
    refine Finset.prod_bij (fun i _ => i.1)
      (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, Finset.ne_of_mem_erase hi⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by rw [Matrix.mul_apply])
  ext ⟨a1, u1⟩ ⟨a3, u3⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [show (∑ a2 : α2, ∑ w : Fin m → γ,
        slotMat j₀ A R1 (a1, u1) (a2, w) * slotMat j₀ C R2 (a2, w) (a3, u3)) =
      ∑ a2 : α2, ∑ q : γ × ({ i : Fin m // i ≠ j₀ } → γ),
        slotMat j₀ A R1 (a1, u1) (a2, splitE.symm q) *
        slotMat j₀ C R2 (a2, splitE.symm q) (a3, u3) by
    exact Finset.sum_congr rfl fun a2 _ => (Equiv.sum_comp splitE.symm _).symm]
  cases hu1 : u1 j₀ <;> cases hu3 : u3 j₀
  · rename_i x1 x3
    simp_rw [Fintype.sum_prod_type]
    let gVal : α2 → γ → ℝ := fun a2 g =>
      match g with
      | Sum.inl y => A (a1, x1) (a2, y) * C (a2, y) (a3, x3)
      | Sum.inr _ => 0
    have hstep : ∀ (a2 : α2) (g : γ),
        ∑ r : { i : Fin m // i ≠ j₀ } → γ,
          slotMat j₀ A R1 (a1, u1) (a2, splitE.symm (g, r)) *
          slotMat j₀ C R2 (a2, splitE.symm (g, r)) (a3, u3) =
        gVal a2 g * ∏ i ∈ Finset.univ.erase j₀, (R1 i * R2 i) (u1 i) (u3 i) := by
      intro a2 g
      cases g
      · rename_i y
        have hrw : ∀ r : { i : Fin m // i ≠ j₀ } → γ,
            slotMat j₀ A R1 (a1, u1) (a2, splitE.symm (Sum.inl y, r)) *
            slotMat j₀ C R2 (a2, splitE.symm (Sum.inl y, r)) (a3, u3) =
            gVal a2 (Sum.inl y) *
            ((∏ i ∈ Finset.univ.erase j₀, R1 i (u1 i)
                (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩)) *
             (∏ i ∈ Finset.univ.erase j₀, R2 i
                (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩) (u3 i))) := by
          intro r
          have h0 : splitE.symm (Sum.inl y, r) j₀ = Sum.inl y := by simp [splitE]
          dsimp only [slotMat]
          rw [hu1, hu3, h0]
          have hp1 : (∏ i ∈ Finset.univ.erase j₀, R1 i (u1 i) (splitE.symm (Sum.inl y, r) i)) =
              ∏ i ∈ Finset.univ.erase j₀, R1 i (u1 i)
                (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩) :=
            Finset.prod_congr rfl fun i hi => by simp [splitE, Finset.ne_of_mem_erase hi]
          have hp2 : (∏ i ∈ Finset.univ.erase j₀, R2 i (splitE.symm (Sum.inl y, r) i) (u3 i)) =
              ∏ i ∈ Finset.univ.erase j₀, R2 i
                (if h : i = j₀ then Sum.inl (Classical.arbitrary αη) else r ⟨i, h⟩) (u3 i) :=
            Finset.prod_congr rfl fun i hi => by simp [splitE, Finset.ne_of_mem_erase hi]
          rw [hp1, hp2]; dsimp only [gVal]; ring
        simp_rw [hrw, ← Finset.mul_sum, hrest u1 u3]
      · rename_i z
        dsimp only [gVal]; rw [zero_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        have h0 : splitE.symm (Sum.inr z, r) j₀ = Sum.inr z := by simp [splitE]
        dsimp only [slotMat]; rw [hu1, h0]; simp
    rw [Finset.sum_congr rfl fun a2 _ => by
      rw [Finset.sum_congr rfl fun g _ => hstep a2 g, ← Finset.sum_mul, Fintype.sum_sum_type]]
    rw [← Finset.sum_mul]
    dsimp only [gVal, slotMat]
    rw [hu1, hu3]
    simp_rw [Finset.sum_const_zero, add_zero]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
  · dsimp only [slotMat]; rw [hu1, hu3]
    refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun q _ => ?_
    cases splitE.symm q j₀ <;> simp
  · dsimp only [slotMat]; rw [hu1, hu3]
    refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun q _ => ?_
    cases splitE.symm q j₀ <;> simp
  · dsimp only [slotMat]; rw [hu1, hu3]
    refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun q _ => ?_
    cases splitE.symm q j₀ <;> simp

lemma kron_mkTensor_eq_slotMat {m d : ℕ} {α1 αη : Type*}
    (j₀ : Fin m)
    (P : Matrix α1 α1 ℝ) (Pη : Matrix αη αη ℝ)
    (R : Fin m → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ)
    (hRj₀ : R j₀ = Matrix.fromBlocks Pη 0 0 0) :
    kron P (mkTensor R) = slotMat j₀ (kron P Pη) R := by
  ext ⟨a1, u1⟩ ⟨a2, u2⟩
  dsimp only [kron, mkTensor, slotMat]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => R i (u1 i) (u2 i)) (Finset.mem_univ j₀), hRj₀]
  cases hu1 : u1 j₀ <;> cases hu2 : u2 j₀ <;> simp [mul_assoc]

/-- Abstract Clifford/Dirac Koszul cancellation theorem: if `Pη` of constant rank `d` is
locally trivialized by `φ_j` weighted by a partition of unity `ρ_j`, and `P1 ⊗ Pη ≅ P2 ⊗ Pη`,
then `d^m • [P1] = d^m • [P2]` in `KO(B)`. -/
lemma clifford_koszul_torsion {B : Type} [TopologicalSpace B]
    {m d r : ℕ} {α1 α2 αη : Type}
    [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Fintype αη] [DecidableEq αη] [Nonempty αη]
    (P1 : B → Matrix α1 α1 ℝ) (hP1c : Continuous P1) (hP1i : ∀ b, P1 b * P1 b = P1 b)
    (hP1t : ∀ b, (P1 b).trace = (r : ℝ))
    (P2 : B → Matrix α2 α2 ℝ) (hP2c : Continuous P2) (hP2i : ∀ b, P2 b * P2 b = P2 b)
    (hP2t : ∀ b, (P2 b).trace = (r : ℝ))
    (Pη : B → Matrix αη αη ℝ) (hPηc : Continuous Pη) (hPηi : ∀ b, Pη b * Pη b = Pη b)
    (hPηt : ∀ b, (Pη b).trace = (d : ℝ)) (hPηsymm : ∀ b, (Pη b)ᵀ = Pη b)
    (ρ : Fin m → B → ℝ) (hρ_sum : ∀ b, ∑ j : Fin m, ρ j b = 1)
    (φ : Fin m → B → Matrix (Fin d) αη ℝ) (hφc : ∀ j, Continuous (φ j))
    (hφ_φT : ∀ j b, φ j b * (φ j b)ᵀ = (ρ j b) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hφT_φ : ∀ j b, (φ j b)ᵀ * φ j b = (ρ j b) • Pη b)
    (hφ_Pη : ∀ j b, φ j b * Pη b = φ j b)
    (Mfwd : B → Matrix (α2 × αη) (α1 × αη) ℝ) (Mbwd : B → Matrix (α1 × αη) (α2 × αη) ℝ)
    (hMfwd_c : Continuous Mfwd) (hMbwd_c : Continuous Mbwd)
    (hUV : ∀ b, Mfwd b * Mbwd b = kron (P2 b) (Pη b))
    (hVU : ∀ b, Mbwd b * Mfwd b = kron (P1 b) (Pη b))
    (hQU : ∀ b, kron (P2 b) (Pη b) * Mfwd b = Mfwd b)
    (hPV : ∀ b, kron (P1 b) (Pη b) * Mbwd b = Mbwd b) :
    (d ^ m) • classOf (projBundle P1 hP1c hP1i r hP1t) =
    (d ^ m) • classOf (projBundle P2 hP2c hP2i r hP2t) := by
  let Ω := Fin m → αη ⊕ Fin d
  have hPη_φT : ∀ j b, Pη b * (φ j b)ᵀ = (φ j b)ᵀ := fun j b => by
    rw [← hPηsymm b, ← Matrix.transpose_mul, hφ_Pη j b]
  let Q1 : Bool → B → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ := fun flag b =>
    if flag then Matrix.fromBlocks (Pη b) 0 0 0
    else Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let Pi1 : B → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ := fun b => Matrix.fromBlocks (Pη b) 0 0 1
  let epsPi1 : B → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ := fun b =>
    Matrix.fromBlocks (Pη b) 0 0 (-1)
  let F1 : Fin m → B → Matrix (αη ⊕ Fin d) (αη ⊕ Fin d) ℝ := fun j b =>
    Matrix.fromBlocks 0 (φ j b)ᵀ (φ j b) 0
  have hQ1_sum : ∀ b, Q1 true b + Q1 false b = Pi1 b := fun b => by
    simp [Q1, Pi1, Matrix.fromBlocks_add]
  have hQ1_idem : ∀ flag b, Q1 flag b * Q1 flag b = Q1 flag b := fun flag b => by
    cases flag <;> simp [Q1, Matrix.fromBlocks_multiply, hPηi b]
  have hQ1_orth : ∀ f1 f2 b, f1 ≠ f2 → Q1 f1 b * Q1 f2 b = 0 := fun f1 f2 b hne => by
    cases f1 <;> cases f2
    · exact False.elim (hne rfl)
    · simp [Q1, Matrix.fromBlocks_multiply]
    · simp [Q1, Matrix.fromBlocks_multiply]
    · exact False.elim (hne rfl)
  have hQ1_tr : ∀ flag b, (Q1 flag b).trace = (d : ℝ) := fun flag b => by
    cases flag
    · simp [Q1, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type]
    · have hp := hPηt b; simp only [Matrix.trace, Matrix.diag_apply] at hp
      simp [Q1, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type, hp]
  have hPi1_sq : ∀ b, Pi1 b * Pi1 b = Pi1 b := fun b => by
    simp [Pi1, Matrix.fromBlocks_multiply, hPηi b]
  have hepsPi1_sq : ∀ b, epsPi1 b * epsPi1 b = Pi1 b := fun b => by
    simp [epsPi1, Pi1, Matrix.fromBlocks_multiply, hPηi b]
  have hepsPi1_Pi1 : ∀ b, epsPi1 b * Pi1 b = epsPi1 b := fun b => by
    simp [epsPi1, Pi1, Matrix.fromBlocks_multiply, hPηi b]
  have hPi1_epsPi1 : ∀ b, Pi1 b * epsPi1 b = epsPi1 b := fun b => by
    simp [epsPi1, Pi1, Matrix.fromBlocks_multiply, hPηi b]
  have hF1_sq : ∀ j b, F1 j b * F1 j b = (ρ j b) • Pi1 b := fun j b => by
    simp only [F1, Pi1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hφT_φ j b, hφ_φT j b, Matrix.fromBlocks_smul, smul_zero]
  have hF1_Pi1 : ∀ j b, F1 j b * Pi1 b = F1 j b := fun j b => by
    simp [F1, Pi1, Matrix.fromBlocks_multiply, hφ_Pη j b]
  have hPi1_F1 : ∀ j b, Pi1 b * F1 j b = F1 j b := fun j b => by
    simp [F1, Pi1, Matrix.fromBlocks_multiply, hPη_φT j b]
  have hF1_anti : ∀ j b, epsPi1 b * F1 j b + F1 j b * epsPi1 b = 0 := fun j b => by
    simp only [epsPi1, F1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, hPη_φT j b, hφ_Pη j b,
      add_neg_cancel, neg_add_cancel]
    exact Matrix.fromBlocks_zero
  have hF1_flip : ∀ j flag b, F1 j b * Q1 flag b = Q1 (!flag) b * F1 j b := fun j flag b => by
    cases flag <;>
      simp [F1, Q1, Matrix.fromBlocks_multiply, hφ_Pη j b, hPη_φT j b]
  have hepsPi1_Q1 : ∀ flag b, epsPi1 b * Q1 flag b = Q1 flag b * epsPi1 b := fun flag b => by
    cases flag <;> simp [epsPi1, Q1, Matrix.fromBlocks_multiply]
  have hPi1_Q1 : ∀ flag b, Pi1 b * Q1 flag b = Q1 flag b * Pi1 b := fun flag b => by
    cases flag <;> simp [Pi1, Q1, Matrix.fromBlocks_multiply]
  have hQ1_c : ∀ flag, Continuous (Q1 flag) := by
    intro flag; cases flag
    · exact continuous_pi fun _ => continuous_pi fun _ => continuous_const
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      cases i <;> cases j
      · simp only [Q1, ↓reduceIte, Matrix.fromBlocks_apply₁₁]
        exact (continuous_apply _).comp ((continuous_apply _).comp hPηc)
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
  have hPi1_c : Continuous Pi1 := by
    have : Pi1 = fun b => Q1 true b + Q1 false b := funext fun b => (hQ1_sum b).symm
    rw [this]; exact (hQ1_c true).add (hQ1_c false)
  have hepsPi1_c : Continuous epsPi1 := by
    have : epsPi1 = fun b => Q1 true b - Q1 false b := by
      ext b i j; cases i <;> cases j <;> simp [epsPi1, Q1]
    rw [this]; exact (hQ1_c true).sub (hQ1_c false)
  have hF1_c : ∀ j, Continuous (F1 j) := fun j =>
    continuous_pi fun i => continuous_pi fun k => by
      cases i <;> cases k
      · exact continuous_const
      · simp only [F1, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
        exact (continuous_apply _).comp ((continuous_apply _).comp (hφc j))
      · simp only [F1, Matrix.fromBlocks_apply₂₁]
        exact (continuous_apply _).comp ((continuous_apply _).comp (hφc j))
      · exact continuous_const
  let Qs : (Fin m → Bool) → B → Matrix Ω Ω ℝ := fun s b => mkTensor (fun i => Q1 (s i) b)
  have hQs_c : ∀ s, Continuous (Qs s) := fun s => continuous_mkTensor fun i => hQ1_c (s i)
  have hQs_i : ∀ s b, Qs s b * Qs s b = Qs s b := fun s b => by
    dsimp only [Qs]; rw [mkTensor_mul]; simp_rw [hQ1_idem]
  have hQs_orth : ∀ s1 s2, s1 ≠ s2 → ∀ b, Qs s1 b * Qs s2 b = 0 := by
    intro s1 s2 hne b
    have ⟨i0, hi0⟩ : ∃ i, s1 i ≠ s2 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    dsimp only [Qs]; rw [mkTensor_mul]
    ext u v; dsimp only [mkTensor]; rw [Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hQ1_orth (s1 i0) (s2 i0) b hi0]; rfl)
  have hQs_t : ∀ s b, (Qs s b).trace = ((d ^ m : ℕ) : ℝ) := fun s b => by
    dsimp only [Qs]; rw [mkTensor_trace]; simp_rw [hQ1_tr]; simp
  let isEven : (Fin m → Bool) → Bool := fun s =>
    ((Finset.univ.filter fun i : Fin m => s i = true).card % 2 == 0)
  let Seven := Finset.univ.filter fun s : Fin m → Bool => isEven s = true
  let Sodd := Finset.univ.filter fun s : Fin m → Bool => isEven s = false
  let Qeven : B → Matrix Ω Ω ℝ := fun b => ∑ s ∈ Seven, Qs s b
  let Qodd : B → Matrix Ω Ω ℝ := fun b => ∑ s ∈ Sodd, Qs s b
  have hQtotal : ∀ b, Qeven b + Qodd b = mkTensor (fun _ => Pi1 b) := by
    intro b
    have hdisj : Disjoint Seven Sodd :=
      Finset.disjoint_filter.mpr fun s _ h1 h2 => by simp [h1] at h2
    have hunion : Seven ∪ Sodd = Finset.univ := by
      ext s; simp only [Seven, Sodd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; cases isEven s <;> simp
    change (∑ s ∈ Seven, Qs s b) + (∑ s ∈ Sodd, Qs s b) = _
    rw [← Finset.sum_union hdisj, hunion]
    ext u v; simp only [Matrix.sum_apply, Qs, mkTensor]
    rw [← Fintype.prod_sum (fun (i : Fin m) (fl : Bool) => Q1 fl b (u i) (v i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (∑ fl : Bool, Q1 fl b (u i) (v i)) = (Q1 true b + Q1 false b) (u i) (v i) := by
      simp
    rw [this, hQ1_sum b]
  let Aterm : Fin m → B → Matrix Ω Ω ℝ := fun j b =>
    mkTensor (fun i => if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b)
  let D : B → Matrix Ω Ω ℝ := fun b => ∑ j : Fin m, Aterm j b
  have hAterm_c : ∀ j, Continuous (Aterm j) := fun j =>
    continuous_mkTensor fun i => by split_ifs <;> [exact hepsPi1_c; exact hF1_c j; exact hPi1_c]
  have hD_c : Continuous D := continuous_finsetSum _ fun j _ => hAterm_c j
  have hAterm_sq : ∀ j b, Aterm j b * Aterm j b = (ρ j b) • mkTensor (fun _ => Pi1 b) := by
    intro j b; dsimp only [Aterm]; rw [mkTensor_mul]
    ext u v; simp only [mkTensor, Matrix.smul_apply, smul_eq_mul]
    have hfac : ∀ i : Fin m,
        ((if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b) *
          (if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b)) (u i) (v i) =
        (if i = j then ρ j b else 1) * Pi1 b (u i) (v i) := by
      intro i
      by_cases hlt : i < j
      · simp [hlt, ne_of_lt hlt, hepsPi1_sq b]
      · by_cases heq : i = j
        · subst heq; simp [hF1_sq i b]
        · simp [hlt, heq, hPi1_sq b]
    simp_rw [hfac]; rw [Finset.prod_mul_distrib]; congr 1; simp [Finset.prod_ite_eq']
  have hAterm_anti : ∀ j k b, j < k → Aterm j b * Aterm k b + Aterm k b * Aterm j b = 0 := by
    intro j k b hjk; dsimp only [Aterm]; rw [mkTensor_mul, mkTensor_mul]
    ext u v; simp only [Matrix.add_apply, Matrix.zero_apply, mkTensor]
    have hsame : ∀ i : Fin m, i ≠ j →
        ((if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b) *
          (if i < k then epsPi1 b else if i = k then F1 k b else Pi1 b)) (u i) (v i) =
        ((if i < k then epsPi1 b else if i = k then F1 k b else Pi1 b) *
          (if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b)) (u i) (v i) := by
      intro i hij
      by_cases h1 : i < j
      · simp [h1, lt_trans h1 hjk]
      · by_cases h2 : i < k
        · simp [h1, hij, h2, hPi1_epsPi1 b, hepsPi1_Pi1 b]
        · by_cases h3 : i = k
          · subst h3; simp [h1, hij, hPi1_F1 i b, hF1_Pi1 i b]
          · simp [h1, hij, h2, h3]
    have hsp : ∀ f : Fin m → ℝ, (∏ i : Fin m, f i) = f j * ∏ i ∈ Finset.univ.erase j, f i :=
      fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)).symm
    rw [hsp, hsp]
    have hpe : (∏ i ∈ Finset.univ.erase j,
          ((if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b) *
            (if i < k then epsPi1 b else if i = k then F1 k b else Pi1 b)) (u i) (v i)) =
        ∏ i ∈ Finset.univ.erase j,
          ((if i < k then epsPi1 b else if i = k then F1 k b else Pi1 b) *
            (if i < j then epsPi1 b else if i = j then F1 j b else Pi1 b)) (u i) (v i) :=
      Finset.prod_congr rfl fun i hi => hsame i (Finset.ne_of_mem_erase hi)
    rw [← hpe, ← add_mul]
    have hj0 :
        ((if j < j then epsPi1 b else if j = j then F1 j b else Pi1 b) *
          (if j < k then epsPi1 b else if j = k then F1 k b else Pi1 b)) (u j) (v j) +
        ((if j < k then epsPi1 b else if j = k then F1 k b else Pi1 b) *
          (if j < j then epsPi1 b else if j = j then F1 j b else Pi1 b)) (u j) (v j) = 0 := by
      simp only [lt_irrefl, ↓reduceIte, hjk]
      simpa [add_comm] using congr_fun (congr_fun (hF1_anti j b) (u j)) (v j)
    rw [hj0, zero_mul]
  have hD_sq : ∀ b, D b * D b = mkTensor (fun _ => Pi1 b) := by
    intro b; dsimp only [D]; rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    have h1 : ∀ j : Fin m, ∑ k : Fin m, Aterm j b * Aterm k b =
        Aterm j b * Aterm j b +
        (∑ k ∈ Finset.univ.filter (fun k => j < k), Aterm j b * Aterm k b) +
        (∑ k ∈ Finset.univ.filter (fun k => k < j), Aterm j b * Aterm k b) := by
      intro j
      have hlt_eq : (Finset.univ : Finset (Fin m)) =
          insert j ((Finset.univ.filter (fun k => j < k)) ∪
            (Finset.univ.filter (fun k => k < j))) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy k j with h | rfl | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin m => j < k))
          (Finset.univ.filter (fun k => k < j)) :=
        Finset.disjoint_filter.mpr fun k _ h1 h2 => lt_asymm h1 h2
      conv_lhs => rw [hlt_eq]
      rw [Finset.sum_insert (by simp), Finset.sum_union hdisj, add_assoc]
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k => k < j),
        Aterm j b * Aterm k b) =
        ∑ k : Fin m, ∑ j ∈ Finset.univ.filter (fun j => k < j), Aterm j b * Aterm k b := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [add_assoc, hswap, ← Finset.sum_add_distrib]
    have hoff : ∑ x : Fin m, ((∑ k ∈ Finset.univ.filter (fun k => x < k), Aterm x b * Aterm k b) +
        ∑ j ∈ Finset.univ.filter (fun j => x < j), Aterm j b * Aterm x b) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun y hy => hAterm_anti x y b (Finset.mem_filter.mp hy).2
    rw [hoff, add_zero]
    simp_rw [hAterm_sq]; rw [← Finset.sum_smul, hρ_sum b, one_smul]
  have hAterm_flip : ∀ j s b,
      Aterm j b * Qs s b = Qs (Function.update s j (!(s j))) b * Aterm j b := by
    intro j s b; dsimp only [Aterm, Qs]; rw [mkTensor_mul, mkTensor_mul]
    congr 1; ext i
    by_cases hlt : i < j
    · simp [hlt, ne_of_lt hlt, hepsPi1_Q1]
    · by_cases heq : i = j
      · subst heq; simp [hF1_flip]
      · simp [hlt, heq, hPi1_Q1]
  have hflip_parity : ∀ j s, isEven (Function.update s j (!(s j))) = !(isEven s) := by
    intro j s; dsimp only [isEven]
    let S1 := Finset.univ.filter fun i : Fin m => s i = true
    let S2 := Finset.univ.filter fun i : Fin m => Function.update s j (!(s j)) i = true
    by_cases hsj : s j = true
    · have hS2 : S2 = S1.erase j := by
        ext i; simp only [S2, S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · subst hij; simp [hsj]
        · simp [hij]
      have hcard : S2.card = S1.card - 1 := by
        rw [hS2, Finset.card_erase_of_mem (by simp [S1, hsj])]
      have hpos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨j, by simp [S1, hsj]⟩
      change (S2.card % 2 == 0) = !(S1.card % 2 == 0)
      rw [hcard]; have : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases this with h | h <;> simp [show (S1.card - 1) % 2 = 1 - S1.card % 2 by omega, h]
    · have hsj_f : s j = false := Bool.eq_false_iff.mpr hsj
      have hS2 : S2 = insert j S1 := by
        ext i; simp only [S2, S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · subst hij; simp [hsj_f]
        · simp [hij]
      have hcard : S2.card = S1.card + 1 := by
        rw [hS2, Finset.card_insert_of_notMem (by simp [S1, hsj_f])]
      change (S2.card % 2 == 0) = !(S1.card % 2 == 0)
      rw [hcard]; have : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases this with h | h <;> simp [Nat.add_mod, h]
  have hD_flip_sets : ∀ (fl : Bool) (b : B),
      D b * (∑ s ∈ Finset.univ.filter (fun s => isEven s = fl), Qs s b) =
      (∑ s ∈ Finset.univ.filter (fun s => isEven s = !fl), Qs s b) * D b := by
    intro fl b; dsimp only [D]; rw [Matrix.sum_mul, Matrix.mul_sum]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hAterm_flip]
    refine Finset.sum_bij (fun s _ => Function.update s j (!(s j))) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [hflip_parity, hs]
    · intro s1 _ s2 _ h; ext i
      by_cases hij : i = j
      · subst hij; have := congr_fun h i; simp only [Function.update_self] at this
        cases h1 : s1 i <;> cases h2 : s2 i <;> simp [h1, h2] at this ⊢
      · have := congr_fun h i; simpa [Function.update_of_ne hij] using this
    · intro t ht
      refine ⟨Function.update t j (!(t j)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [hflip_parity, ht, Bool.not_not]
      · ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    · intro _ _; rfl
  have hD_even : ∀ b, D b * Qeven b = Qodd b * D b := fun b => hD_flip_sets true b
  have hD_odd : ∀ b, D b * Qodd b = Qeven b * D b := fun b => hD_flip_sets false b
  have hQeven_c : Continuous Qeven := continuous_finsetSum _ fun s _ => hQs_c s
  have hQodd_c : Continuous Qodd := continuous_finsetSum _ fun s _ => hQs_c s
  have hQeven_i : ∀ b, Qeven b * Qeven b = Qeven b := fun b => by
    dsimp only [Qeven]; rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_eq_single s]
    · exact hQs_i s b
    · intro t _ hts; exact hQs_orth s t (Ne.symm hts) b
    · intro h; exact False.elim (h hs)
  have hQodd_i : ∀ b, Qodd b * Qodd b = Qodd b := fun b => by
    dsimp only [Qodd]; rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_eq_single s]
    · exact hQs_i s b
    · intro t _ hts; exact hQs_orth s t (Ne.symm hts) b
    · intro h; exact False.elim (h hs)
  have hQeo : ∀ b, Qeven b * Qodd b = 0 := fun b => by
    dsimp only [Qeven, Qodd]; rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
    apply hQs_orth s t; intro heq; subst heq
    have h1 := (Finset.mem_filter.mp hs).2; have h2 := (Finset.mem_filter.mp ht).2
    simp [h1] at h2
  have hQoe : ∀ b, Qodd b * Qeven b = 0 := fun b => by
    dsimp only [Qeven, Qodd]; rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
    apply hQs_orth s t; intro heq; subst heq
    have h1 := (Finset.mem_filter.mp hs).2; have h2 := (Finset.mem_filter.mp ht).2
    simp [h1] at h2
  have hU_V : ∀ b, (Qodd b * D b) * (Qeven b * D b) = Qodd b := fun b => by
    calc (Qodd b * D b) * (Qeven b * D b)
        = Qodd b * (D b * Qeven b) * D b := by simp [Matrix.mul_assoc]
      _ = Qodd b * (Qodd b * D b) * D b := by rw [hD_even b]
      _ = (Qodd b * Qodd b) * (D b * D b) := by simp [Matrix.mul_assoc]
      _ = Qodd b * (Qeven b + Qodd b) := by rw [hQodd_i b, hD_sq b, ← hQtotal b]
      _ = Qodd b := by rw [Matrix.mul_add, hQoe b, zero_add, hQodd_i b]
  have hV_U : ∀ b, (Qeven b * D b) * (Qodd b * D b) = Qeven b := fun b => by
    calc (Qeven b * D b) * (Qodd b * D b)
        = Qeven b * (D b * Qodd b) * D b := by simp [Matrix.mul_assoc]
      _ = Qeven b * (Qeven b * D b) * D b := by rw [hD_odd b]
      _ = (Qeven b * Qeven b) * (D b * D b) := by simp [Matrix.mul_assoc]
      _ = Qeven b * (Qeven b + Qodd b) := by rw [hQeven_i b, hD_sq b, ← hQtotal b]
      _ = Qeven b := by rw [Matrix.mul_add, hQeo b, add_zero, hQeven_i b]
  have hKoszul : ∀ {β : Type} [Fintype β] [DecidableEq β]
      (P : B → Matrix β β ℝ) (hPc : Continuous P) (hPi : ∀ b, P b * P b = P b)
      (hPt : ∀ b, (P b).trace = (r : ℝ)),
      (∑ s ∈ Seven, classOf (projBundle (fun b => kron (P b) (Qs s b))
        (continuous_kron hPc (hQs_c s))
        (fun b => by rw [kron_mul, hPi b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl))) =
      (∑ s ∈ Sodd, classOf (projBundle (fun b => kron (P b) (Qs s b))
        (continuous_kron hPc (hQs_c s))
        (fun b => by rw [kron_mul, hPi b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl))) := by
    intro β _ _ P hPc hPi hPt
    obtain ⟨hEc, hEi, hEt, hEsum⟩ := classOf_projBundle_sum Seven
      (fun s b => kron (P b) (Qs s b))
      (fun s _ => continuous_kron hPc (hQs_c s))
      (fun s _ b => by rw [kron_mul, hPi b, hQs_i s b])
      (fun s1 _ s2 _ hne b => by rw [kron_mul, hPi b, hQs_orth s1 s2 hne b]; ext i j; simp [kron])
      (fun _ => r * d ^ m)
      (fun s _ b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl)
    obtain ⟨hOc, hOi, hOt, hOsum⟩ := classOf_projBundle_sum Sodd
      (fun s b => kron (P b) (Qs s b))
      (fun s _ => continuous_kron hPc (hQs_c s))
      (fun s _ b => by rw [kron_mul, hPi b, hQs_i s b])
      (fun s1 _ s2 _ hne b => by rw [kron_mul, hPi b, hQs_orth s1 s2 hne b]; ext i j; simp [kron])
      (fun _ => r * d ^ m)
      (fun s _ b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl)
    have hEeq : ∀ b, (∑ s ∈ Seven, kron (P b) (Qs s b)) = kron (P b) (Qeven b) := fun b => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.sum_apply, kron, Qeven, Finset.mul_sum]
    have hOeq : ∀ b, (∑ s ∈ Sodd, kron (P b) (Qs s b)) = kron (P b) (Qodd b) := fun b => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.sum_apply, kron, Qodd, Finset.mul_sum]
    have hEa : (∑ s ∈ Seven, classOf (projBundle (fun b => kron (P b) (Qs s b))
        (continuous_kron hPc (hQs_c s)) (fun b => by rw [kron_mul, hPi b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl))) =
        ∑ s ∈ Seven.attach, classOf (projBundle (fun b => kron (P b) (Qs s.1 b))
        (continuous_kron hPc (hQs_c s.1)) (fun b => by rw [kron_mul, hPi b, hQs_i s.1 b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s.1 b]; push_cast; rfl)) :=
      (Finset.sum_attach Seven _).symm
    have hOa : (∑ s ∈ Sodd, classOf (projBundle (fun b => kron (P b) (Qs s b))
        (continuous_kron hPc (hQs_c s)) (fun b => by rw [kron_mul, hPi b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s b]; push_cast; rfl))) =
        ∑ s ∈ Sodd.attach, classOf (projBundle (fun b => kron (P b) (Qs s.1 b))
        (continuous_kron hPc (hQs_c s.1)) (fun b => by rw [kron_mul, hPi b, hQs_i s.1 b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s.1 b]; push_cast; rfl)) :=
      (Finset.sum_attach Sodd _).symm
    rw [hEa, hOa, ← hEsum, ← hOsum]
    apply classOf_eq_of_iso
    refine bundleIso_projBundle
      (fun b => kron (P b) (Qodd b * D b)) (fun b => kron (P b) (Qeven b * D b))
      (continuous_kron hPc (continuous_matrix_mul hQodd_c hD_c))
      (continuous_kron hPc (continuous_matrix_mul hQeven_c hD_c))
      (fun b => by rw [kron_mul, hPi b, hU_V b, hOeq b])
      (fun b => by rw [kron_mul, hPi b, hV_U b, hEeq b])
      (fun b => by rw [hOeq b, kron_mul, hPi b, ← Matrix.mul_assoc, hQodd_i b])
      (fun b => by rw [hEeq b, kron_mul, hPi b, ← Matrix.mul_assoc, hQeven_i b])
  -- Using slotMat_mul, every s with ∃ j₀, s j₀ = true gives [P1 ⊗ Qs s] = [P2 ⊗ Qs s] in 6 lines!
  have hnonzero_eq : ∀ s : Fin m → Bool, (∃ j₀ : Fin m, s j₀ = true) →
      classOf (projBundle (fun b => kron (P1 b) (Qs s b))
        (continuous_kron hP1c (hQs_c s)) (fun b => by rw [kron_mul, hP1i b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hP1t b, hQs_t s b]; push_cast; rfl)) =
      classOf (projBundle (fun b => kron (P2 b) (Qs s b))
        (continuous_kron hP2c (hQs_c s)) (fun b => by rw [kron_mul, hP2i b, hQs_i s b])
        (r * d ^ m) (fun b => by rw [kron_trace, hP2t b, hQs_t s b]; push_cast; rfl)) := by
    intro s ⟨j₀, hj₀⟩
    apply classOf_eq_of_iso
    have hRj₀ : ∀ b, Q1 (s j₀) b = Matrix.fromBlocks (Pη b) 0 0 0 := fun b => by simp [hj₀, Q1]
    refine bundleIso_projBundle
      (fun b => slotMat j₀ (Mfwd b) (fun i => Q1 (s i) b))
      (fun b => slotMat j₀ (Mbwd b) (fun i => Q1 (s i) b))
      (continuous_slotMat j₀ hMfwd_c (fun i => hQ1_c (s i)))
      (continuous_slotMat j₀ hMbwd_c (fun i => hQ1_c (s i)))
      (fun b => by
        rw [slotMat_mul, hUV b]; simp_rw [hQ1_idem]
        exact (kron_mkTensor_eq_slotMat j₀ (P2 b) (Pη b) (fun i => Q1 (s i) b) (hRj₀ b)).symm)
      (fun b => by
        rw [slotMat_mul, hVU b]; simp_rw [hQ1_idem]
        exact (kron_mkTensor_eq_slotMat j₀ (P1 b) (Pη b) (fun i => Q1 (s i) b) (hRj₀ b)).symm)
      (fun b => by
        rw [kron_mkTensor_eq_slotMat j₀ (P2 b) (Pη b) (fun i => Q1 (s i) b) (hRj₀ b),
          slotMat_mul, hQU b]; simp_rw [hQ1_idem])
      (fun b => by
        rw [kron_mkTensor_eq_slotMat j₀ (P1 b) (Pη b) (fun i => Q1 (s i) b) (hRj₀ b),
          slotMat_mul, hPV b]; simp_rw [hQ1_idem])
  let s0 : Fin m → Bool := fun _ => false
  have hs0_even : s0 ∈ Seven := by simp [Seven, isEven, s0]
  have h1 := hKoszul P1 hP1c hP1i hP1t
  have h2 := hKoszul P2 hP2c hP2i hP2t
  let f1 : (Fin m → Bool) → KO B := fun s =>
    classOf (projBundle (fun b => kron (P1 b) (Qs s b))
      (continuous_kron hP1c (hQs_c s)) (fun b => by rw [kron_mul, hP1i b, hQs_i s b])
      (r * d ^ m) (fun b => by rw [kron_trace, hP1t b, hQs_t s b]; push_cast; rfl))
  let f2 : (Fin m → Bool) → KO B := fun s =>
    classOf (projBundle (fun b => kron (P2 b) (Qs s b))
      (continuous_kron hP2c (hQs_c s)) (fun b => by rw [kron_mul, hP2i b, hQs_i s b])
      (r * d ^ m) (fun b => by rw [kron_trace, hP2t b, hQs_t s b]; push_cast; rfl))
  have hOdd_eq : (∑ s ∈ Sodd, f1 s) = ∑ s ∈ Sodd, f2 s := by
    refine Finset.sum_congr rfl fun s hs => hnonzero_eq s ?_
    by_contra hall; push Not at hall
    have hsf : s = s0 := funext fun i => Bool.eq_false_iff.mpr (hall i)
    subst hsf; have hodd := (Finset.mem_filter.mp hs).2; simp [isEven, s0] at hodd
  have hEven_eq : (∑ s ∈ Seven.erase s0, f1 s) = ∑ s ∈ Seven.erase s0, f2 s := by
    refine Finset.sum_congr rfl fun s hs => hnonzero_eq s ?_
    by_contra hall; push Not at hall
    exact (Finset.ne_of_mem_erase hs) (funext fun i => Bool.eq_false_iff.mpr (hall i))
  have hs0_eq : f1 s0 = f2 s0 := by
    change (∑ s ∈ Seven, f1 s) = ∑ s ∈ Sodd, f1 s at h1
    change (∑ s ∈ Seven, f2 s) = ∑ s ∈ Sodd, f2 s at h2
    have hE1 := (Finset.add_sum_erase Seven f1 hs0_even).trans h1
    have hE2 := (Finset.add_sum_erase Seven f2 hs0_even).trans h2
    rw [hOdd_eq, ← hE2, ← hEven_eq] at hE1
    exact add_right_cancel hE1
  have hQs0_iso : ∀ {β : Type} [Fintype β] [DecidableEq β]
      (P : B → Matrix β β ℝ) (hPc : Continuous P) (hPi : ∀ b, P b * P b = P b)
      (hPt : ∀ b, (P b).trace = (r : ℝ)),
      classOf (projBundle (fun b => kron (P b) (Qs s0 b))
        (continuous_kron hPc (hQs_c s0)) (fun b => by rw [kron_mul, hPi b, hQs_i s0 b])
        (r * d ^ m) (fun b => by rw [kron_trace, hPt b, hQs_t s0 b]; push_cast; rfl)) =
      (d ^ m) • classOf (projBundle P hPc hPi r hPt) := by
    intro β _ _ P hPc hPi hPt
    rw [← classOf_kron_one_right P hPc hPi r hPt (d ^ m)]
    apply classOf_eq_of_iso
    let eIdx : Fin (d ^ m) ≃ (Fin m → Fin d) := (Fintype.equivFinOfCardEq (by simp)).symm
    let U : B → Matrix (β × Fin (d ^ m)) (β × Ω) ℝ := fun b ⟨x, t⟩ ⟨y, u⟩ =>
      P b x y * (if u = fun i => Sum.inr (eIdx t i) then 1 else 0)
    let Vm : B → Matrix (β × Ω) (β × Fin (d ^ m)) ℝ := fun b ⟨y, u⟩ ⟨x, t⟩ =>
      P b y x * (if u = fun i => Sum.inr (eIdx t i) then 1 else 0)
    have hQs0_apply : ∀ (b : B) (u v : Ω), Qs s0 b u v =
        if (∃ f : Fin m → Fin d, u = fun i => Sum.inr (f i)) ∧ u = v then 1 else 0 := by
      intro b u v; simp only [Qs, s0, mkTensor, Q1, Bool.false_eq_true, ↓reduceIte]
      by_cases h : (∃ f : Fin m → Fin d, u = fun i => Sum.inr (f i)) ∧ u = v
      · obtain ⟨⟨f, rfl⟩, rfl⟩ := h
        rw [if_pos ⟨⟨f, rfl⟩, rfl⟩]
        exact Finset.prod_eq_one fun i _ => by rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
      · simp only [h, ↓reduceIte]
        by_cases huv : u = v
        · subst huv
          have hnot : ¬ ∃ f : Fin m → Fin d, u = fun i => Sum.inr (f i) := fun hx => h ⟨hx, rfl⟩
          have ⟨i0, x0, hi0⟩ : ∃ i, ∃ x : αη, u i = Sum.inl x := by
            by_contra hall; push Not at hall; apply hnot
            refine ⟨fun i => match h' : u i with
              | Sum.inl x => False.elim (hall i x h') | Sum.inr k => k, ?_⟩
            ext i
            dsimp only
            split
            · rename_i x h'; exact False.elim (hall i x h')
            · rename_i k h'; exact h'
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        · have ⟨i0, hi0⟩ : ∃ i, u i ≠ v i := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          cases hu : u i0 <;> cases hv : v i0
          · simp
          · simp
          · simp
          · rename_i k1 k2
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            have hne : k1 ≠ k2 := fun heq => hi0 (by rw [hu, hv, heq])
            simp [hne]
    refine bundleIso_projBundle U Vm
      (continuous_pi fun _ => continuous_pi fun _ =>
        ((continuous_apply _).comp ((continuous_apply _).comp hPc)).mul continuous_const)
      (continuous_pi fun _ => continuous_pi fun _ =>
        ((continuous_apply _).comp ((continuous_apply _).comp hPc)).mul continuous_const)
      ?_ ?_ ?_ ?_
    · intro b; ext ⟨x1, t1⟩ ⟨x2, t2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [U, Vm, kron]; rw [Matrix.one_apply]
      have hstep : ∀ y : β, ∑ u : Ω,
          (P b x1 y * (if u = fun i => Sum.inr (eIdx t1 i) then (1 : ℝ) else 0)) *
          (P b y x2 * (if u = fun i => Sum.inr (eIdx t2 i) then 1 else 0)) =
          P b x1 y * P b y x2 * (if t1 = t2 then 1 else 0) := fun y => by
        rw [Finset.sum_eq_single (fun i => Sum.inr (eIdx t1 i))]
        · simp only [↓reduceIte, mul_one]
          by_cases ht : t1 = t2
          · subst ht; simp
          · have hne : (fun i => (Sum.inr (eIdx t1 i) : αη ⊕ Fin d)) ≠
                fun i => Sum.inr (eIdx t2 i) :=
              fun heq => ht (eIdx.injective (funext fun i => Sum.inr.inj (congr_fun heq i)))
            simp [ht, hne]
        · intro u _ hu; simp [hu]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hstep, ← Finset.sum_mul]
      have hp := congr_fun (congr_fun (hPi b) x1) x2; rw [Matrix.mul_apply] at hp; rw [hp]
    · intro b; ext ⟨y1, u1⟩ ⟨y2, u2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [U, Vm, kron]; rw [hQs0_apply]
      by_cases h : (∃ f : Fin m → Fin d, u1 = fun i => Sum.inr (f i)) ∧ u1 = u2
      · obtain ⟨⟨f, rfl⟩, rfl⟩ := h
        rw [if_pos ⟨⟨f, rfl⟩, rfl⟩, mul_one]
        have hstep : ∀ x : β, ∑ t : Fin (d ^ m),
            (P b y1 x * (if (fun i => (Sum.inr (f i) : αη ⊕ Fin d)) =
              fun i => Sum.inr (eIdx t i) then (1 : ℝ) else 0)) *
            (P b x y2 * (if (fun i => (Sum.inr (f i) : αη ⊕ Fin d)) =
              fun i => Sum.inr (eIdx t i) then 1 else 0)) = P b y1 x * P b x y2 := fun x => by
          rw [Finset.sum_eq_single (eIdx.symm f)]
          · simp
          · intro t _ ht
            have hne : (fun i => (Sum.inr (f i) : αη ⊕ Fin d)) ≠
                fun i => Sum.inr (eIdx t i) := fun heq =>
              ht (eIdx.injective (by
                rw [Equiv.apply_symm_apply]
                exact funext fun i => (Sum.inr.inj (congr_fun heq i)).symm))
            simp [hne]
          · intro h'; exact False.elim (h' (Finset.mem_univ _))
        simp_rw [hstep]; exact congr_fun (congr_fun (hPi b) y1) y2
      · simp only [h, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : u1 = fun i => Sum.inr (eIdx t i)
        · have h2 : u2 ≠ fun i => Sum.inr (eIdx t i) := fun h2 => h ⟨⟨eIdx t, h1⟩, h1.trans h2.symm⟩
          simp [h1, h2]
        · simp [h1]
    · intro b; ext ⟨x1, t1⟩ ⟨y2, u2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [kron, U]
      have hstep : ∀ x : β, ∑ t : Fin (d ^ m),
          P b x1 x * (1 : Matrix (Fin (d ^ m)) (Fin (d ^ m)) ℝ) t1 t *
          (P b x y2 * (if u2 = fun i => Sum.inr (eIdx t i) then (1 : ℝ) else 0)) =
          P b x1 x * P b x y2 * (if u2 = fun i => Sum.inr (eIdx t1 i) then 1 else 0) := fun x => by
        rw [Finset.sum_eq_single t1]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hstep, ← Finset.sum_mul]
      have hp := congr_fun (congr_fun (hPi b) x1) y2; rw [Matrix.mul_apply] at hp; rw [hp]
    · intro b; ext ⟨y1, u1⟩ ⟨x2, t2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [kron, Vm]; simp_rw [hQs0_apply]
      by_cases h1 : u1 = fun i => Sum.inr (eIdx t2 i)
      · simp only [h1, ↓reduceIte, mul_one]
        have hstep : ∀ y : β, ∑ u : Ω,
            P b y1 y * (if (∃ f : Fin m → Fin d, (fun i => (Sum.inr (eIdx t2 i) : αη ⊕ Fin d)) =
                fun i => Sum.inr (f i)) ∧ (fun i => (Sum.inr (eIdx t2 i) : αη ⊕ Fin d)) = u
              then (1 : ℝ) else 0) *
            (P b y x2 * (if u = fun i => Sum.inr (eIdx t2 i) then 1 else 0)) =
            P b y1 y * P b y x2 := fun y => by
          rw [Finset.sum_eq_single (fun i => Sum.inr (eIdx t2 i))]
          · rw [if_pos ⟨⟨eIdx t2, rfl⟩, rfl⟩, if_pos rfl, mul_one, mul_one]
          · intro u _ hu; simp [hu]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp_rw [hstep]; exact congr_fun (congr_fun (hPi b) y1) x2
      · simp only [h1, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases h2 : u = fun i => Sum.inr (eIdx t2 i)
        · subst h2; simp [h1]
        · simp [h2]
  rw [← hQs0_iso P1 hP1c hP1i hP1t, ← hQs0_iso P2 hP2c hP2i hP2t]
  exact hs0_eq

/-! ### Section 5: Part A — Every Σ_n-bundle over a finite CW-complex has finite order -/

lemma permLinearEquiv_injective {n : ℕ} :
    Function.Injective (@permLinearEquiv n) := by
  intro σ τ h
  refine Equiv.ext fun k => ?_
  have hk := congr_fun (LinearEquiv.congr_fun h (Pi.single k 1)) (σ k)
  simp only [permLinearEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply, Pi.single_eq_same] at hk
  by_contra hne
  have hne' : τ.symm (σ k) ≠ k := fun heq => hne (by simpa using congr_arg τ heq)
  rw [Pi.single_eq_of_ne hne'] at hk
  exact one_ne_zero hk

lemma permLinearEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permLinearEquiv (σ * τ) v = permLinearEquiv σ (permLinearEquiv τ v) := by
  ext k
  change v ((σ * τ).symm k) = v (τ.symm (σ.symm k))
  rfl

lemma permLinearEquiv_one {n : ℕ} (v : Fin n → ℝ) :
    permLinearEquiv (1 : Equiv.Perm (Fin n)) v = v := by
  ext k; rfl

lemma continuous_piecewise_tsupport {B : Type} [TopologicalSpace B]
    {W : Set B} (hW : IsOpen W)
    {f : B → ℝ} (hf : Continuous f) (hsupp : tsupport f ⊆ W)
    {h : B → ℝ} (hh : ContinuousOn h W) :
    Continuous (fun b => f b * h b) := by
  rw [continuous_iff_continuousAt]; intro b
  by_cases hb : b ∈ W
  · exact hf.continuousAt.mul (hh.continuousAt (hW.mem_nhds hb))
  · have hb_not : b ∉ tsupport f := fun hm => hb (hsupp hm)
    have hev : (fun x => f x * h x) =ᶠ[nhds b] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hb_not] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    exact continuousAt_const.congr hev.symm

private lemma partA_bundleIso_PE
    {B : Type} [TopologicalSpace B] {n m : ℕ} (E : RealVectorBundle B)
    (V : Fin m → Set B)
    (LV : (i : Fin m) → (b : V i) →
      @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
        (E.Fiber b.1) (Fin n → ℝ)
        (E.addCommGroup b.1).toAddCommMonoid inferInstance
        (E.module b.1) inferInstance)
    (hVopen : ∀ i, IsOpen (V i))
    (hVcov : (Set.univ : Set B) ⊆ ⋃ i : Fin m, V i)
    (hLVcont : ∀ i,
      let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
      Continuous (fun x : { x : Σ b : B, E.Fiber b // x.1 ∈ V i } =>
        ((⟨x.1.1, x.2⟩ : V i), LV i ⟨x.1.1, x.2⟩ x.1.2)) ∧
      Continuous (fun y : V i × (Fin n → ℝ) =>
        (⟨y.1.1, (LV i y.1).symm y.2⟩ : Σ b : B, E.Fiber b)))
    (ρ : Fin m → B → ℝ)
    (gRaw : (i j : Fin m) → { b : B // b ∈ V i ∩ V j } → Equiv.Perm (Fin n))
    (hgRaw_eq : ∀ i j b (hi : b ∈ V i) (hj : b ∈ V j) (v : E.Fiber b),
      LV i ⟨b, hi⟩ v = permLinearEquiv (gRaw i j ⟨b, hi, hj⟩) (LV j ⟨b, hj⟩ v))
    (gV : Fin m → Fin m → B → Equiv.Perm (Fin n))
    (hgV_def : ∀ i j b, gV i j b = if h : b ∈ V i ∩ V j then gRaw i j ⟨b, h⟩ else 1)
    (hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1)
    (hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0)
    (sρ : Fin m → B → ℝ)
    (hsρ_cont : ∀ i, Continuous (sρ i))
    (hsρ_sq : ∀ i b, sρ i b * sρ i b = ρ i b)
    (hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b)
    (hsρ_supp : ∀ i, tsupport (sρ i) ⊆ V i)
    (hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0)
    (hcond_cont : ∀ (i j : Fin m) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P],
      ContinuousOn (fun b => if P (gV i j b) then (1 : ℝ) else 0) (V i ∩ V j))
    (PE : B → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (hPE_def : PE = fun b p q => sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b q.2 = p.2 then 1 else 0))
    (hPE_c : Continuous PE)
    (hPE_i : ∀ b, PE b * PE b = PE b)
    (hPE_t : ∀ b, (PE b).trace = (n : ℝ)) :
    BundleIso E (projBundle PE hPE_c hPE_i n hPE_t) := by
  let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
  dsimp only at hLVcont
  have hPE_at : ∀ b p q,
      PE b p q = sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b q.2 = p.2 then 1 else 0) :=
    fun b p q => congr_fun (congr_fun (congr_fun hPE_def b) p) q
  let tPE := (projBundle PE hPE_c hPE_i n hPE_t).totalTop
  let Φ : (b : B) → E.Fiber b →ₗ[ℝ] projFiber (PE b) := fun b =>
    { toFun := fun v =>
        ⟨fun p => if hp : b ∈ V p.1 then sρ p.1 b * (LV p.1 ⟨b, hp⟩ v) p.2 else 0, by
          ext ⟨i, a⟩; rw [Matrix.mulVec]; dsimp only [dotProduct]
          simp_rw [hPE_at]; rw [Fintype.sum_prod_type]
          by_cases hi : b ∈ V i
          · simp only [hi, ↓reduceDIte]
            have hstep : ∀ j : Fin m, ∑ c : Fin n,
                sρ i b * sρ j b * (if gV i j b c = a then (1 : ℝ) else 0) *
                (if hj : b ∈ V j then sρ j b * (LV j ⟨b, hj⟩ v) c else 0) =
                ρ j b * (sρ i b * (LV i ⟨b, hi⟩ v) a) := fun j => by
              by_cases hj : b ∈ V j
              · simp only [hj, ↓reduceDIte]
                rw [Finset.sum_eq_single ((gV i j b).symm a)]
                · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
                  have hlv := congr_fun (hgRaw_eq i j b hi hj v) a
                  simp only [permLinearEquiv, LinearEquiv.funCongrLeft_apply,
                    LinearMap.funLeft_apply] at hlv
                  have hgij : gV i j b = gRaw i j ⟨b, hi, hj⟩ := by simp [hgV_def, hi, hj]
                  rw [hgij, ← hlv]; ring_nf; rw [hsρ_sq' j b]; ring
                · intro c _ hc
                  have hne : gV i j b c ≠ a := fun heq =>
                    hc (by rw [← heq, Equiv.symm_apply_apply])
                  simp [hne]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · simp [hsρ_zero j b hj, hρ_zero j b hj]
            simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
          · simp [hi, hsρ_zero i b hi]⟩
      map_add' := fun u v => Subtype.ext (by
        ext ⟨i, a⟩
        change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (u + v)) a else 0) =
          (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ u) a else 0) +
          (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ v) a else 0)
        by_cases hi : b ∈ V i <;> simp [hi, map_add, mul_add])
      map_smul' := fun c u => Subtype.ext (by
        ext ⟨i, a⟩
        change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (c • u)) a else 0) =
          c * (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ u) a else 0)
        by_cases hi : b ∈ V i <;> simp [hi, map_smul, mul_left_comm]) }
  let Ψ : (b : B) → projFiber (PE b) →ₗ[ℝ] E.Fiber b := fun b =>
    { toFun := fun z =>
        ∑ i : Fin m,
          if hi : b ∈ V i then sρ i b • (LV i ⟨b, hi⟩).symm (fun a => z.1 (i, a)) else 0
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : b ∈ V i
        · simp only [hi, ↓reduceDIte]
          have : (fun a => (u + v).1 (i, a)) =
              (fun a => u.1 (i, a)) + (fun a => v.1 (i, a)) := rfl
          rw [this, map_add, smul_add]
        · simp [hi]
      map_smul' := fun c u => by
        change ∑ i : Fin m, (if hi : b ∈ V i then
            sρ i b • (LV i ⟨b, hi⟩).symm (fun a => (c • u).1 (i, a)) else (0 : E.Fiber b)) =
          c • ∑ i : Fin m, (if hi : b ∈ V i then
            sρ i b • (LV i ⟨b, hi⟩).symm (fun a => u.1 (i, a)) else (0 : E.Fiber b))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : b ∈ V i
        · simp only [hi, ↓reduceDIte]
          have : (fun a => (c • u).1 (i, a)) = c • (fun a => u.1 (i, a)) := rfl
          rw [this, map_smul, smul_comm]
        · simp [hi] }
  have hΨΦ : ∀ b v, Ψ b (Φ b v) = v := by
    intro b v
    have hstep : ∀ i : Fin m,
        (if hi : b ∈ V i then sρ i b • (LV i ⟨b, hi⟩).symm
          (fun a => if hi' : b ∈ V i then sρ i b * (LV i ⟨b, hi'⟩ v) a else 0) else 0) =
        ρ i b • v := fun i => by
      by_cases hi : b ∈ V i
      · simp only [hi, ↓reduceDIte]
        change sρ i b • (LV i ⟨b, hi⟩).symm (sρ i b • LV i ⟨b, hi⟩ v) = ρ i b • v
        rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, hsρ_sq i b]
      · simp [hi, hρ_zero i b hi]
    change ∑ i : Fin m, (if hi : b ∈ V i then sρ i b • (LV i ⟨b, hi⟩).symm
      (fun a => if hi' : b ∈ V i then sρ i b * (LV i ⟨b, hi'⟩ v) a else 0) else 0) = v
    simp_rw [hstep]; rw [← Finset.sum_smul, hρ_sum b, one_smul]
  have hΦΨ : ∀ b z, Φ b (Ψ b z) = z := by
    intro b z; apply Subtype.ext; ext ⟨i, a⟩
    have hz := congr_fun z.2 (i, a); rw [← hz, Matrix.mulVec]
    dsimp only [dotProduct]; simp_rw [hPE_at]; rw [Fintype.sum_prod_type]
    change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (Ψ b z)) a else 0) = _
    by_cases hi : b ∈ V i
    · simp only [hi, ↓reduceDIte]
      change sρ i b * (LV i ⟨b, hi⟩ (∑ j : Fin m,
        if hj : b ∈ V j then sρ j b • (LV j ⟨b, hj⟩).symm (fun c => z.1 (j, c)) else 0)) a = _
      rw [map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : b ∈ V j
      · simp only [hj, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
        have hlv := congr_fun
          (hgRaw_eq i j b hi hj ((LV j ⟨b, hj⟩).symm (fun c => z.1 (j, c)))) a
        simp only [LinearEquiv.apply_symm_apply, permLinearEquiv,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] at hlv
        rw [hlv]
        have hgij : gV i j b = gRaw i j ⟨b, hi, hj⟩ := by simp [hgV_def, hi, hj]
        rw [Finset.sum_eq_single ((gRaw i j ⟨b, hi, hj⟩).symm a)]
        · simp only [hgij, Equiv.apply_symm_apply, ↓reduceIte, mul_one]; ring
        · intro c _ hc
          have hne : gV i j b c ≠ a := fun heq => hc (by rw [← heq, hgij, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp [hj, hsρ_zero j b hj]
    · simp [hi, hsρ_zero i b hi]
  let Leqv : (b : B) → E.Fiber b ≃ₗ[ℝ] projFiber (PE b) := fun b =>
    LinearEquiv.ofLinearMap (Φ b) (Ψ b) (LinearMap.ext (hΦΨ b)) (LinearMap.ext (hΨΦ b))
  refine ⟨Leqv, ?_, ?_⟩
  · change @Continuous _ _ E.totalTop
      (TopologicalSpace.induced (fun y : Σ b : B, projFiber (PE b) => (y.1, y.2.1))
        inferInstance) _
    refine continuous_induced_rng.mpr (continuous_prodMk.mpr ⟨E.projContinuous, ?_⟩)
    refine continuous_pi fun ⟨i, a⟩ => ?_
    rw [continuous_iff_continuousAt]; intro x
    by_cases hi : x.1 ∈ V i
    · have hopen : IsOpen { p : Σ b : B, E.Fiber b | p.1 ∈ V i } :=
        (hVopen i).preimage E.projContinuous
      have hcontL := (hLVcont i).1
      have hsub : ContinuousAt (fun p : { q : Σ b : B, E.Fiber b // q.1 ∈ V i } =>
          sρ i p.1.1 * (LV i ⟨p.1.1, p.2⟩ p.1.2) a) ⟨x, hi⟩ :=
        (((hsρ_cont i).comp (E.projContinuous.comp continuous_subtype_val)).mul
          ((continuous_apply a).comp (continuous_snd.comp hcontL))).continuousAt
      rw [ContinuousAt]
      have hnhds : nhds x = Filter.map Subtype.val (nhds (⟨x, hi⟩ : { q // q.1 ∈ V i })) :=
        (hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hi⟩).symm
      rw [hnhds, Filter.tendsto_map'_iff]
      exact hsub.congr (Filter.Eventually.of_forall fun p => by
        change sρ i p.1.1 * (LV i ⟨p.1.1, p.2⟩ p.1.2) a =
          if hp : p.1.1 ∈ V i then sρ i p.1.1 * (LV i ⟨p.1.1, hp⟩ p.1.2) a else 0
        simp [p.2])
    · have hx_not : x.1 ∉ tsupport (sρ i) := fun hm => hi (hsρ_supp i hm)
      have hopen : IsOpen { p : Σ b : B, E.Fiber b | p.1 ∉ tsupport (sρ i) } :=
        (isClosed_tsupport (sρ i)).isOpen_compl.preimage E.projContinuous
      have hev : (fun p : Σ b : B, E.Fiber b => (Leqv p.1 p.2).1 (i, a)) =ᶠ[nhds x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hx_not] with p hp
        have hs0 : sρ i p.1 = 0 := image_eq_zero_of_notMem_tsupport hp
        dsimp only [Leqv, LinearEquiv.coe_ofLinearMap, Φ]
        by_cases hpi : p.1 ∈ V i <;> simp [hpi, hs0]
      exact continuousAt_const.congr hev.symm
  · have hdom : @Continuous _ _ tPE _ (fun y : Σ b : B, projFiber (PE b) => (y.1, y.2.1)) :=
      continuous_induced_dom
    rw [continuous_iff_continuousAt]; intro y
    have hy_cov := hVcov (Set.mem_univ y.1); simp only [Set.mem_iUnion] at hy_cov
    obtain ⟨j₀, hj₀⟩ := hy_cov
    let chartFn : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ } → V j₀ × (Fin n → ℝ) :=
      fun w => (⟨w.1.1, w.2⟩, fun a : Fin n => ∑ i : Fin m, ∑ c : Fin n,
        (sρ i w.1.1 * (if gV j₀ i w.1.1 c = a then (1 : ℝ) else 0)) * w.1.2.1 (i, c))
    have hf1 : ∀ (a c : Fin n) (i : Fin m), Continuous (fun b : V j₀ =>
        sρ i b.1 * (if gV j₀ i b.1 c = a then (1 : ℝ) else 0)) := by
      intro a c i
      rw [continuous_iff_continuousAt]; intro b
      by_cases hi : b.1 ∈ V i
      · have hopen : IsOpen { x : V j₀ | x.1 ∈ V i } :=
          (hVopen i).preimage continuous_subtype_val
        have hnhds : Filter.Tendsto Subtype.val (nhds b) (nhdsWithin b.1 (V j₀ ∩ V i)) := by
          rw [nhdsWithin]
          refine Filter.tendsto_inf.mpr ⟨continuous_subtype_val.continuousAt, ?_⟩
          rw [Filter.tendsto_principal]
          filter_upwards [hopen.mem_nhds hi] with x hx; exact ⟨x.2, hx⟩
        exact ((hsρ_cont i).comp continuous_subtype_val).continuousAt.mul
          (Filter.Tendsto.comp (hcond_cont j₀ i (fun σ => σ c = a) b.1 ⟨b.2, hi⟩) hnhds)
      · have hb_not : b.1 ∉ tsupport (sρ i) := fun hm => hi (hsρ_supp i hm)
        have hopen : IsOpen { x : V j₀ | x.1 ∉ tsupport (sρ i) } :=
          (isClosed_tsupport (sρ i)).isOpen_compl.preimage continuous_subtype_val
        have hev : (fun x : V j₀ => sρ i x.1 *
            (if gV j₀ i x.1 c = a then (1 : ℝ) else 0)) =ᶠ[nhds b] (fun _ => 0) := by
          filter_upwards [hopen.mem_nhds hb_not] with x hx
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
        exact continuousAt_const.congr hev.symm
    let _ : TopologicalSpace (Σ b : B, projFiber (PE b)) := tPE
    have hsub_dom : Continuous (fun w : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ } =>
        (w.1.1, w.1.2.1)) := hdom.comp continuous_subtype_val
    have hcont_chart : Continuous chartFn :=
      continuous_prodMk.mpr
        ⟨(continuous_fst.comp hsub_dom).subtype_mk (fun w => w.2),
         continuous_pi fun a => continuous_finsetSum _ fun i _ =>
           continuous_finsetSum _ fun c _ =>
             ((hf1 a c i).comp ((continuous_fst.comp hsub_dom).subtype_mk (fun w => w.2))).mul
               ((continuous_apply (i, c)).comp (continuous_snd.comp hsub_dom))⟩
    have hcomp := (((hLVcont j₀).2).comp hcont_chart).continuousAt
      (x := (⟨y, hj₀⟩ : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ }))
    have hopen : @IsOpen (Σ b : B, projFiber (PE b)) tPE
        { q : Σ b : B, projFiber (PE b) | q.1 ∈ V j₀ } :=
      (hVopen j₀).preimage (projBundle PE hPE_c hPE_i n hPE_t).projContinuous
    rw [ContinuousAt]
    have hnhds : @nhds _ tPE y =
        Filter.map Subtype.val (@nhds _ (@instTopologicalSpaceSubtype _ _ tPE)
          (⟨y, hj₀⟩ : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ })) :=
      (hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hj₀⟩).symm
    rw [hnhds, Filter.tendsto_map'_iff]
    refine hcomp.congr (Filter.Eventually.of_forall fun w => ?_)
    change (⟨w.1.1, (LV j₀ ⟨w.1.1, w.2⟩).symm (chartFn w).2⟩ : Σ b, E.Fiber b) =
      ⟨w.1.1, Ψ w.1.1 w.1.2⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (LV j₀ ⟨w.1.1, w.2⟩).injective
    rw [LinearEquiv.apply_symm_apply]; ext a
    change ∑ i : Fin m, _ = (LV j₀ ⟨w.1.1, w.2⟩ (∑ i : Fin m, _)) a
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.1.1 ∈ V i
    · simp only [hi, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
      have hlv := congr_fun
        (hgRaw_eq j₀ i w.1.1 w.2 hi ((LV i ⟨w.1.1, hi⟩).symm (fun c => w.1.2.1 (i, c)))) a
      simp only [LinearEquiv.apply_symm_apply, permLinearEquiv,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] at hlv
      rw [hlv]
      have hg1 : gV j₀ i w.1.1 = gRaw j₀ i ⟨w.1.1, w.2, hi⟩ := by simp [hgV_def, w.2, hi]
      rw [Finset.sum_eq_single ((gRaw j₀ i ⟨w.1.1, w.2, hi⟩).symm a)]
      · simp [hg1]
      · intro c _ hc
        have hne : gV j₀ i w.1.1 c ≠ a := fun heq =>
          hc (by rw [← heq, hg1, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [hi, hsρ_zero i w.1.1 hi]

private lemma partA_Mfwd_Mbwd
    {B : Type} {n m : ℕ}
    (V : Fin m → Set B) (ρ sρ : Fin m → B → ℝ)
    (gV : Fin m → Fin m → B → Equiv.Perm (Fin n))
    (hg_self : ∀ i b (_hi : b ∈ V i), gV i i b = 1)
    (hg_cocycle : ∀ i j k b (_hi : b ∈ V i) (_hj : b ∈ V j) (_hk : b ∈ V k),
      gV i j b * gV j k b = gV i k b)
    (hg_inv : ∀ i j b (_hi : b ∈ V i) (_hj : b ∈ V j), (gV i j b)⁻¹ = gV j i b)
    (hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1)
    (hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0)
    (hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b)
    (hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0) :
    let G := Equiv.Perm (Fin n)
    let In : B → Matrix (Fin n) (Fin n) ℝ := fun _ => 1
    let Pη : B → Matrix (Fin m × G) (Fin m × G) ℝ := fun b p q =>
      sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b * q.2 = p.2 then 1 else 0)
    let Mfwd : B → Matrix (Fin n × (Fin m × G)) ((Fin m × Fin n) × (Fin m × G)) ℝ := fun b r c =>
      sρ c.1.1 b * sρ r.2.1 b * sρ c.2.1 b *
        (if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
            gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then 1 else 0)
    let Mbwd : B → Matrix ((Fin m × Fin n) × (Fin m × G)) (Fin n × (Fin m × G)) ℝ :=
      fun b c r => Mfwd b r c
    ∀ b, Mfwd b * Mbwd b = kron (In b) (Pη b) := by
  intro G In Pη Mfwd Mbwd b; ext ⟨a1, k1, σ1⟩ ⟨a2, k2, σ2⟩
  rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type]
  dsimp only [Mfwd, Mbwd, kron, In, Pη]; rw [Matrix.one_apply]
  by_cases hk1 : b ∈ V k1
  · by_cases hk2 : b ∈ V k2
    · have hstep : ∀ i : Fin m, ∑ x : Fin n, ∑ j : Fin m, ∑ τ : G,
          sρ i b * sρ k1 b * sρ j b *
            (if gV k1 j b * τ = σ1 ∧ gV i k1 b (σ1 a1) = x then (1 : ℝ) else 0) *
          (sρ i b * sρ k2 b * sρ j b *
            (if gV k2 j b * τ = σ2 ∧ gV i k2 b (σ2 a2) = x then 1 else 0)) =
          ρ i b * ((if a1 = a2 then 1 else 0) *
            (sρ k1 b * sρ k2 b * (if gV k1 k2 b * σ2 = σ1 then 1 else 0))) := fun i => by
        by_cases hi : b ∈ V i
        · rw [Finset.sum_eq_single (gV i k1 b (σ1 a1))]
          · have hstep2 : ∀ j : Fin m, ∑ τ : G,
                sρ i b * sρ k1 b * sρ j b *
                  (if gV k1 j b * τ = σ1 ∧ gV i k1 b (σ1 a1) = gV i k1 b (σ1 a1)
                    then (1 : ℝ) else 0) *
                (sρ i b * sρ k2 b * sρ j b *
                  (if gV k2 j b * τ = σ2 ∧ gV i k2 b (σ2 a2) = gV i k1 b (σ1 a1)
                    then 1 else 0)) =
                ρ j b * (ρ i b * ((if a1 = a2 then 1 else 0) *
                  (sρ k1 b * sρ k2 b * (if gV k1 k2 b * σ2 = σ1 then 1 else 0)))) := fun j => by
              by_cases hj : b ∈ V j
              · rw [Finset.sum_eq_single ((gV k1 j b)⁻¹ * σ1)]
                · simp only [mul_inv_cancel_left, and_self, ↓reduceIte, mul_one]
                  have hcond1 : (gV k2 j b * ((gV k1 j b)⁻¹ * σ1) = σ2) ↔
                      (gV k1 k2 b * σ2 = σ1) := by
                    rw [← mul_assoc, hg_inv k1 j b hk1 hj, hg_cocycle k2 j k1 b hk2 hj hk1]
                    constructor
                    · intro h; rw [← h, ← mul_assoc, hg_cocycle k1 k2 k1 b hk1 hk2 hk1,
                        hg_self k1 b hk1, one_mul]
                    · intro h; rw [← h, ← mul_assoc, hg_cocycle k2 k1 k2 b hk2 hk1 hk2,
                        hg_self k2 b hk2, one_mul]
                  by_cases hσ : gV k1 k2 b * σ2 = σ1
                  · simp only [hσ, hcond1.mpr hσ, true_and, ↓reduceIte, mul_one]
                    have hcond2 : (gV i k2 b (σ2 a2) = gV i k1 b (σ1 a1)) ↔ a1 = a2 := by
                      have hsub : gV i k1 b (σ1 a1) = gV i k2 b (σ2 a1) := by
                        rw [← hσ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
                          hg_cocycle i k1 k2 b hi hk1 hk2]
                      rw [hsub]
                      exact ⟨fun h => (σ2.injective ((gV i k2 b).injective h)).symm,
                             fun h => by rw [h]⟩
                    by_cases ha : a1 = a2
                    · simp only [ha, hcond2.mpr ha, ↓reduceIte, mul_one, one_mul]
                      ring_nf; rw [hsρ_sq' i b, hsρ_sq' j b]; ring
                    · simp [ha, mt hcond2.mp ha]
                  · simp [hσ, mt hcond1.mp hσ]
                · intro τ _ hτ
                  have hne : gV k1 j b * τ ≠ σ1 := fun heq =>
                    hτ (by rw [← heq, inv_mul_cancel_left])
                  simp [hne]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · simp [hsρ_zero j b hj, hρ_zero j b hj]
            rw [Finset.sum_congr rfl fun j _ => hstep2 j, ← Finset.sum_mul, hρ_sum b, one_mul]
          · intro x _ hx
            exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun τ _ => by simp [Ne.symm hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp [hsρ_zero i b hi, hρ_zero i b hi]
      simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
    · simp [hsρ_zero k2 b hk2]
  · simp [hsρ_zero k1 b hk1]

private lemma partA_Mbwd_Mfwd
    {B : Type} {n m : ℕ}
    (V : Fin m → Set B) (ρ sρ : Fin m → B → ℝ)
    (gV : Fin m → Fin m → B → Equiv.Perm (Fin n))
    (hg_self : ∀ i b (_hi : b ∈ V i), gV i i b = 1)
    (hg_cocycle : ∀ i j k b (_hi : b ∈ V i) (_hj : b ∈ V j) (_hk : b ∈ V k),
      gV i j b * gV j k b = gV i k b)
    (hg_inv : ∀ i j b (_hi : b ∈ V i) (_hj : b ∈ V j), (gV i j b)⁻¹ = gV j i b)
    (hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1)
    (hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0)
    (hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b)
    (hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0) :
    let G := Equiv.Perm (Fin n)
    let PE : B → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := fun b p q =>
      sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b q.2 = p.2 then 1 else 0)
    let Pη : B → Matrix (Fin m × G) (Fin m × G) ℝ := fun b p q =>
      sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b * q.2 = p.2 then 1 else 0)
    let Mfwd : B → Matrix (Fin n × (Fin m × G)) ((Fin m × Fin n) × (Fin m × G)) ℝ := fun b r c =>
      sρ c.1.1 b * sρ r.2.1 b * sρ c.2.1 b *
        (if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
            gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then 1 else 0)
    let Mbwd : B → Matrix ((Fin m × Fin n) × (Fin m × G)) (Fin n × (Fin m × G)) ℝ :=
      fun b c r => Mfwd b r c
    ∀ b, Mbwd b * Mfwd b = kron (PE b) (Pη b) := by
  intro G PE Pη Mfwd Mbwd b; ext ⟨⟨i1, c1⟩, ⟨j1, τ1⟩⟩ ⟨⟨i2, c2⟩, ⟨j2, τ2⟩⟩
  rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type]
  dsimp only [Mbwd, Mfwd, kron, PE, Pη]
  by_cases hi1 : b ∈ V i1
  · by_cases hi2 : b ∈ V i2
    · by_cases hj1 : b ∈ V j1
      · by_cases hj2 : b ∈ V j2
        · have hstep : ∀ k : Fin m, ∑ σ : G, ∑ a : Fin n,
              sρ i1 b * sρ k b * sρ j1 b *
                (if gV k j1 b * τ1 = σ ∧ gV i1 k b (σ a) = c1 then (1 : ℝ) else 0) *
              (sρ i2 b * sρ k b * sρ j2 b *
                (if gV k j2 b * τ2 = σ ∧ gV i2 k b (σ a) = c2 then 1 else 0)) =
              ρ k b * ((sρ i1 b * sρ i2 b * (if gV i1 i2 b c2 = c1 then 1 else 0)) *
                (sρ j1 b * sρ j2 b * (if gV j1 j2 b * τ2 = τ1 then 1 else 0))) := fun k => by
            by_cases hk : b ∈ V k
            · rw [Finset.sum_eq_single (gV k j1 b * τ1)]
              · rw [Finset.sum_eq_single ((gV k j1 b * τ1).symm ((gV i1 k b).symm c1))]
                · have hcancel : (gV k j1 b * τ1) ((gV k j1 b * τ1).symm ((gV i1 k b).symm c1)) =
                      (gV i1 k b).symm c1 := Equiv.apply_symm_apply _ _
                  rw [hcancel, Equiv.apply_symm_apply]
                  simp only [and_self, ↓reduceIte, mul_one]
                  have hcond1 : (gV k j2 b * τ2 = gV k j1 b * τ1) ↔
                      (gV j1 j2 b * τ2 = τ1) := by
                    constructor
                    · intro h; have h' := congr_arg (fun x => gV j1 k b * x) h
                      simp only [← mul_assoc, hg_cocycle j1 k j2 b hj1 hk hj2,
                        hg_cocycle j1 k j1 b hj1 hk hj1, hg_self j1 b hj1, one_mul] at h'
                      exact h'
                    · intro h; rw [← h, ← mul_assoc, hg_cocycle k j1 j2 b hk hj1 hj2]
                  have hcond2 : (gV i2 k b ((gV i1 k b).symm c1) = c2) ↔
                      (gV i1 i2 b c2 = c1) := by
                    have hinv : (gV i1 k b).symm = gV k i1 b := by
                      rw [← Equiv.Perm.inv_def, hg_inv i1 k b hi1 hk]
                    rw [hinv, ← Equiv.Perm.mul_apply, hg_cocycle i2 k i1 b hi2 hk hi1]
                    constructor
                    · intro h; rw [← h, ← Equiv.Perm.mul_apply, hg_cocycle i1 i2 i1 b hi1 hi2 hi1,
                        hg_self i1 b hi1, Equiv.Perm.one_apply]
                    · intro h; rw [← h, ← Equiv.Perm.mul_apply, hg_cocycle i2 i1 i2 b hi2 hi1 hi2,
                        hg_self i2 b hi2, Equiv.Perm.one_apply]
                  by_cases h1 : gV j1 j2 b * τ2 = τ1
                  · by_cases h2 : gV i1 i2 b c2 = c1
                    · simp only [h1, h2, hcond1.mpr h1, hcond2.mpr h2, and_self,
                        ↓reduceIte, mul_one]
                      ring_nf; rw [hsρ_sq' k b]; ring
                    · simp [h1, h2, mt hcond2.mp h2]
                  · simp [h1, mt hcond1.mp h1]
                · intro a _ ha
                  have hne : gV i1 k b ((gV k j1 b * τ1) a) ≠ c1 := fun heq => ha (by
                    rw [← heq, Equiv.symm_apply_apply, Equiv.symm_apply_apply])
                  simp [hne]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · intro σ _ hσ; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hσ]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp [hsρ_zero k b hk, hρ_zero k b hk]
          have hswap : (∑ a : Fin n, ∑ k : Fin m, ∑ σ : G,
              sρ i1 b * sρ k b * sρ j1 b *
                (if gV k j1 b * τ1 = σ ∧ gV i1 k b (σ a) = c1 then (1 : ℝ) else 0) *
              (sρ i2 b * sρ k b * sρ j2 b *
                (if gV k j2 b * τ2 = σ ∧ gV i2 k b (σ a) = c2 then 1 else 0))) =
              ∑ k : Fin m, ∑ σ : G, ∑ a : Fin n,
              sρ i1 b * sρ k b * sρ j1 b *
                (if gV k j1 b * τ1 = σ ∧ gV i1 k b (σ a) = c1 then (1 : ℝ) else 0) *
              (sρ i2 b * sρ k b * sρ j2 b *
                (if gV k j2 b * τ2 = σ ∧ gV i2 k b (σ a) = c2 then 1 else 0)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
          rw [hswap]; simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
        · simp [hsρ_zero j2 b hj2]
      · simp [hsρ_zero j1 b hj1]
    · simp [hsρ_zero i2 b hi2]
  · simp [hsρ_zero i1 b hi1]

private lemma partA_Q_Mfwd
    {B : Type} {n m : ℕ}
    (V : Fin m → Set B) (ρ sρ : Fin m → B → ℝ)
    (gV : Fin m → Fin m → B → Equiv.Perm (Fin n))
    (hg_cocycle : ∀ i j k b (_hi : b ∈ V i) (_hj : b ∈ V j) (_hk : b ∈ V k),
      gV i j b * gV j k b = gV i k b)
    (hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1)
    (hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0)
    (hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b)
    (hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0) :
    let G := Equiv.Perm (Fin n)
    let In : B → Matrix (Fin n) (Fin n) ℝ := fun _ => 1
    let Pη : B → Matrix (Fin m × G) (Fin m × G) ℝ := fun b p q =>
      sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b * q.2 = p.2 then 1 else 0)
    let Mfwd : B → Matrix (Fin n × (Fin m × G)) ((Fin m × Fin n) × (Fin m × G)) ℝ := fun b r c =>
      sρ c.1.1 b * sρ r.2.1 b * sρ c.2.1 b *
        (if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
            gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then 1 else 0)
    ∀ b, kron (In b) (Pη b) * Mfwd b = Mfwd b := by
  intro G In Pη Mfwd b; ext ⟨a, k, σ⟩ ⟨⟨i, c⟩, ⟨j, τ⟩⟩
  rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type]
  dsimp only [kron, In, Pη, Mfwd]; simp_rw [Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    by_cases hk : b ∈ V k
    · by_cases hi : b ∈ V i
      · by_cases hj : b ∈ V j
        · have hstep : ∀ l : Fin m, ∑ μ : G,
              sρ k b * sρ l b * (if gV k l b * μ = σ then (1 : ℝ) else 0) *
              (sρ i b * sρ l b * sρ j b *
                (if gV l j b * τ = μ ∧ gV i l b (μ a) = c then 1 else 0)) =
              ρ l b * (sρ i b * sρ k b * sρ j b *
                (if gV k j b * τ = σ ∧ gV i k b (σ a) = c then 1 else 0)) := fun l => by
            by_cases hl : b ∈ V l
            · rw [Finset.sum_eq_single (gV l j b * τ)]
              · have hcoc : gV k l b * (gV l j b * τ) = gV k j b * τ := by
                  rw [← mul_assoc, hg_cocycle k l j b hk hl hj]
                rw [hcoc]
                simp only [true_and]
                by_cases hσ : gV k j b * τ = σ
                · simp only [hσ, true_and, ↓reduceIte, mul_one]
                  have hc : gV i l b ((gV l j b * τ) a) = gV i k b (σ a) := by
                    rw [← hσ, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
                      ← mul_assoc, ← mul_assoc, hg_cocycle i l j b hi hl hj,
                      hg_cocycle i k j b hi hk hj]
                  rw [hc]
                  by_cases hc' : gV i k b (σ a) = c
                  · simp only [hc', ↓reduceIte, mul_one]; ring_nf; rw [hsρ_sq' l b]; ring
                  · simp [hc']
                · simp [hσ]
              · intro μ _ hμ; simp [Ne.symm hμ]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp [hsρ_zero l b hl, hρ_zero l b hl]
          simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
        · simp [hsρ_zero j b hj]
      · simp [hsρ_zero i b hi]
    · simp [hsρ_zero k b hk]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun μ _ => by
      simp [Ne.symm ha']
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma partA_symm_finite_order
    (B : Type) [TopologicalSpace B] [T2Space B]
    [CWComplex (Set.univ : Set B)] [RelCWComplex.Finite (Set.univ : Set B)]
    (n : ℕ) (E : RealVectorBundle B) (hE : HasSymmStructureGroup n E) :
    ∃ k : ℕ, 0 < k ∧ k • reducedClass E = 0 := by
  have : CompactSpace B := compactSpace_of_finite_cw B
  have : NormalSpace B := T4Space.toNormalSpace
  have : ParacompactSpace B := inferInstance
  let _ := E.addCommGroup; let _ := E.module; let _ := E.totalTop
  obtain ⟨hrk, ι, U, L, hUopen, hUcov, hLcont, hg⟩ := hE
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen (by rw [hUcov])
  let m := t.card
  let eIdx : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let V : Fin m → Set B := fun i => U (eIdx i).1
  let LV : (i : Fin m) → (b : V i) → E.Fiber b.1 ≃ₗ[ℝ] (Fin n → ℝ) := fun i => L (eIdx i).1
  have hVopen : ∀ i, IsOpen (V i) := fun i => hUopen (eIdx i).1
  have hVcov : (Set.univ : Set B) ⊆ ⋃ i : Fin m, V i := by
    intro b _
    have hb := ht (Set.mem_univ b)
    simp only [Set.mem_iUnion] at hb ⊢
    obtain ⟨idx, hidx, hbi⟩ := hb
    exact ⟨eIdx.symm ⟨idx, hidx⟩, by simpa [V] using hbi⟩
  by_cases hm : m = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [one_smul, reducedClass, sub_eq_zero]
    apply classOf_eq_of_iso
    have hEmpty : IsEmpty B := ⟨fun b => by
      have hb := hVcov (Set.mem_univ b); simp only [Set.mem_iUnion] at hb
      obtain ⟨i, _⟩ := hb; exact (hm ▸ i).elim0⟩
    let _ := (TrivialBundle B E.rank).addCommGroup
    let _ := (TrivialBundle B E.rank).module
    let _ := (TrivialBundle B E.rank).totalTop
    have hEmptyE : IsEmpty (Σ b : B, E.Fiber b) := ⟨fun x => hEmpty.false x.1⟩
    have hEmptyT : IsEmpty (Σ b : B, (TrivialBundle B E.rank).Fiber b) :=
      ⟨fun x => hEmpty.false x.1⟩
    exact ⟨fun b => (hEmpty.false b).elim,
      continuous_iff_continuousAt.mpr fun x => (hEmptyE.false x).elim,
      continuous_iff_continuousAt.mpr fun y => (hEmptyT.false y).elim⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hNonemptyFinM : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVopen hVcov
  let gRaw : (i j : Fin m) → { b : B // b ∈ V i ∩ V j } → Equiv.Perm (Fin n) :=
    fun i j => (hg (eIdx i).1 (eIdx j).1).choose
  have hgRaw_open : ∀ i j σ, IsOpen { b : B | ∃ h : b ∈ V i ∩ V j, gRaw i j ⟨b, h⟩ = σ } :=
    fun i j => (hg (eIdx i).1 (eIdx j).1).choose_spec.1
  have hgRaw_eq : ∀ i j b (hi : b ∈ V i) (hj : b ∈ V j) (v : E.Fiber b),
      LV i ⟨b, hi⟩ v = permLinearEquiv (gRaw i j ⟨b, hi, hj⟩) (LV j ⟨b, hj⟩ v) :=
    fun i j => (hg (eIdx i).1 (eIdx j).1).choose_spec.2
  let gV : Fin m → Fin m → B → Equiv.Perm (Fin n) := fun i j b =>
    if h : b ∈ V i ∩ V j then gRaw i j ⟨b, h⟩ else 1
  have hg_self : ∀ i b (hi : b ∈ V i), gV i i b = 1 := by
    intro i b hi; simp only [gV, show b ∈ V i ∩ V i from ⟨hi, hi⟩, ↓reduceDIte]
    apply permLinearEquiv_injective; apply LinearEquiv.ext; intro v
    have h := hgRaw_eq i i b hi hi ((LV i ⟨b, hi⟩).symm v)
    simp only [LinearEquiv.apply_symm_apply] at h; rw [permLinearEquiv_one]; exact h.symm
  have hg_cocycle : ∀ i j k b (hi : b ∈ V i) (hj : b ∈ V j) (hk : b ∈ V k),
      gV i j b * gV j k b = gV i k b := by
    intro i j k b hi hj hk
    simp only [gV, show b ∈ V i ∩ V j from ⟨hi, hj⟩,
      show b ∈ V j ∩ V k from ⟨hj, hk⟩, show b ∈ V i ∩ V k from ⟨hi, hk⟩, ↓reduceDIte]
    apply permLinearEquiv_injective; apply LinearEquiv.ext; intro v
    have h1 := hgRaw_eq i j b hi hj ((LV k ⟨b, hk⟩).symm v)
    have h2 := hgRaw_eq j k b hj hk ((LV k ⟨b, hk⟩).symm v)
    have h3 := hgRaw_eq i k b hi hk ((LV k ⟨b, hk⟩).symm v)
    simp only [LinearEquiv.apply_symm_apply] at h2 h3
    rw [h2, ← permLinearEquiv_mul] at h1; exact h1.symm.trans h3
  have hg_inv : ∀ i j b (hi : b ∈ V i) (hj : b ∈ V j), (gV i j b)⁻¹ = gV j i b := by
    intro i j b hi hj; apply inv_eq_of_mul_eq_one_right
    rw [hg_cocycle i j i b hi hj hi, hg_self i b hi]
  have hρ_nonneg : ∀ i b, 0 ≤ ρ i b := fun i b => ρ.nonneg i b
  have hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1 := fun b => by
    have h := ρ.sum_eq_one (Set.mem_univ b); rwa [finsum_eq_sum_of_fintype] at h
  have hρ_cont : ∀ i, Continuous (fun b => ρ i b) := fun i => (ρ i).continuous
  have hρ_supp : ∀ i, tsupport (fun b => ρ i b) ⊆ V i := fun i => hρ_sub i
  have hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0 := fun i b hb =>
    image_eq_zero_of_notMem_tsupport (fun hm => hb (hρ_supp i hm))
  let sρ : Fin m → B → ℝ := fun i b => Real.sqrt (ρ i b)
  have hsρ_cont : ∀ i, Continuous (sρ i) := fun i => Real.continuous_sqrt.comp (hρ_cont i)
  have hsρ_sq : ∀ i b, sρ i b * sρ i b = ρ i b := fun i b => Real.mul_self_sqrt (hρ_nonneg i b)
  have hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b := fun i b => by rw [sq, hsρ_sq i b]
  have hsρ_supp : ∀ i, tsupport (sρ i) ⊆ V i := fun i b hb =>
    hρ_supp i (closure_mono (fun x hx => Function.mem_support.mpr
      (fun h0 => Function.mem_support.mp hx (by simp [sρ, h0]))) hb)
  have hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0 := fun i b hb => by simp [sρ, hρ_zero i b hb]
  have hcond_cont : ∀ (i j : Fin m) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P],
      ContinuousOn (fun b => if P (gV i j b) then (1 : ℝ) else 0) (V i ∩ V j) := by
    intro i j P _ b hb; refine ContinuousAt.continuousWithinAt ?_
    let σ₀ := gRaw i j ⟨b, hb⟩
    have hev : (fun x => if P (gV i j x) then (1 : ℝ) else 0) =ᶠ[nhds b]
        (fun _ => if P σ₀ then (1 : ℝ) else 0) := by
      filter_upwards [(hgRaw_open i j σ₀).mem_nhds ⟨hb, rfl⟩] with x ⟨hx, hgx⟩
      have hgv : gV i j x = σ₀ := by dsimp only [gV]; rw [dif_pos hx, hgx]
      simp only [hgv]
    exact continuousAt_const.congr hev.symm
  have hprod_supp : ∀ (i j : Fin m), tsupport (fun b => sρ i b * sρ j b) ⊆ V i ∩ V j := by
    intro i j b hb
    exact ⟨hsρ_supp i (closure_mono (fun x hx => Function.mem_support.mpr
             (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb),
           hsρ_supp j (closure_mono (fun x hx => Function.mem_support.mpr
             (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb)⟩
  -- Build PE, Pη, Mfwd, Mbwd, φ
  let G := Equiv.Perm (Fin n)
  let d := Fintype.card G
  have hd_pos : 0 < d := Fintype.card_pos
  let eG : Fin d ≃ G := (Fintype.equivFin G).symm
  let PE : B → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := fun b p q =>
    sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b q.2 = p.2 then 1 else 0)
  have hPE_c : Continuous PE := continuous_pi fun p => continuous_pi fun q =>
    continuous_piecewise_tsupport ((hVopen p.1).inter (hVopen q.1))
      ((hsρ_cont p.1).mul (hsρ_cont q.1)) (hprod_supp p.1 q.1)
      (hcond_cont p.1 q.1 (fun σ => σ q.2 = p.2))
  have hPE_i : ∀ b, PE b * PE b = PE b := by
    intro b; ext ⟨i, a⟩ ⟨j, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [PE]
    by_cases hi : b ∈ V i
    · by_cases hj : b ∈ V j
      · have hstep : ∀ k : Fin m, ∑ x : Fin n,
            (sρ i b * sρ k b * (if gV i k b x = a then (1 : ℝ) else 0)) *
            (sρ k b * sρ j b * (if gV k j b c = x then 1 else 0)) =
            ρ k b * (sρ i b * sρ j b * (if gV i j b c = a then 1 else 0)) := fun k => by
          by_cases hk : b ∈ V k
          · rw [Finset.sum_eq_single (gV k j b c)]
            · simp only [↓reduceIte, mul_one]
              rw [← Equiv.Perm.mul_apply, hg_cocycle i k j b hi hk hj]
              ring_nf; rw [hsρ_sq' k b]; ring
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp [hsρ_zero k b hk, hρ_zero k b hk]
        simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
      · simp [hsρ_zero j b hj]
    · simp [hsρ_zero i b hi]
  have hPE_t : ∀ b, (PE b).trace = (n : ℝ) := by
    intro b; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]; dsimp only [PE]
    have hstep : ∀ i : Fin m, ∑ a : Fin n,
        sρ i b * sρ i b * (if gV i i b a = a then (1 : ℝ) else 0) = (n : ℝ) * ρ i b := fun i => by
      by_cases hi : b ∈ V i
      · simp [hg_self i b hi, hsρ_sq i b, mul_comm]
      · simp [hsρ_zero i b hi, hρ_zero i b hi]
    simp_rw [hstep]; rw [← Finset.mul_sum, hρ_sum b, mul_one]
  -- BundleIso E (projBundle PE)
  have hE_iso : BundleIso E (projBundle PE hPE_c hPE_i n hPE_t) :=
    partA_bundleIso_PE E V LV hVopen hVcov (fun i => hLcont (eIdx i).1) (fun j b => ρ j b)
      gRaw hgRaw_eq gV (fun _ _ _ => rfl) hρ_sum hρ_zero sρ hsρ_cont hsρ_sq hsρ_sq'
      hsρ_supp hsρ_zero hcond_cont PE rfl hPE_c hPE_i hPE_t
  -- Regular-representation bundle Pη
  have hNonemptyαη : Nonempty (Fin m × G) := ⟨(⟨0, hm_pos⟩, 1)⟩
  let Pη : B → Matrix (Fin m × G) (Fin m × G) ℝ := fun b p q =>
    sρ p.1 b * sρ q.1 b * (if gV p.1 q.1 b * q.2 = p.2 then 1 else 0)
  have hPη_c : Continuous Pη := continuous_pi fun p => continuous_pi fun q =>
    continuous_piecewise_tsupport ((hVopen p.1).inter (hVopen q.1))
      ((hsρ_cont p.1).mul (hsρ_cont q.1)) (hprod_supp p.1 q.1)
      (hcond_cont p.1 q.1 (fun σ => σ * q.2 = p.2))
  have hPη_i : ∀ b, Pη b * Pη b = Pη b := by
    intro b; ext ⟨i, σ⟩ ⟨j, τ⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [Pη]
    by_cases hi : b ∈ V i
    · by_cases hj : b ∈ V j
      · have hstep : ∀ k : Fin m, ∑ μ : G,
            (sρ i b * sρ k b * (if gV i k b * μ = σ then (1 : ℝ) else 0)) *
            (sρ k b * sρ j b * (if gV k j b * τ = μ then 1 else 0)) =
            ρ k b * (sρ i b * sρ j b * (if gV i j b * τ = σ then 1 else 0)) := fun k => by
          by_cases hk : b ∈ V k
          · rw [Finset.sum_eq_single (gV k j b * τ)]
            · simp only [↓reduceIte, mul_one]
              have hc : gV i k b * (gV k j b * τ) = gV i j b * τ := by
                rw [← mul_assoc, hg_cocycle i k j b hi hk hj]
              rw [hc]; ring_nf; rw [hsρ_sq' k b]; ring
            · intro μ _ hμ; simp [Ne.symm hμ]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp [hsρ_zero k b hk, hρ_zero k b hk]
        simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
      · simp [hsρ_zero j b hj]
    · simp [hsρ_zero i b hi]
  have hPη_t : ∀ b, (Pη b).trace = (d : ℝ) := by
    intro b; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]; dsimp only [Pη]
    have hstep : ∀ i : Fin m, ∑ σ : G,
        sρ i b * sρ i b * (if gV i i b * σ = σ then (1 : ℝ) else 0) = (d : ℝ) * ρ i b := fun i => by
      by_cases hi : b ∈ V i
      · simp [hg_self i b hi, hsρ_sq i b, d, mul_comm]
      · simp [hsρ_zero i b hi, hρ_zero i b hi]
    simp_rw [hstep]; rw [← Finset.mul_sum, hρ_sum b, mul_one]
  have hPη_symm : ∀ b, (Pη b)ᵀ = Pη b := by
    intro b; ext ⟨i, σ⟩ ⟨j, τ⟩; rw [Matrix.transpose_apply]; dsimp only [Pη]
    by_cases hi : b ∈ V i
    · by_cases hj : b ∈ V j
      · have hcond : (gV j i b * σ = τ) ↔ (gV i j b * τ = σ) := by
          constructor
          · intro h; rw [← h, ← mul_assoc, hg_cocycle i j i b hi hj hi, hg_self i b hi, one_mul]
          · intro h; rw [← h, ← mul_assoc, hg_cocycle j i j b hj hi hj, hg_self j b hj, one_mul]
        by_cases h : gV i j b * τ = σ
        · simp [h, hcond.mpr h, mul_comm]
        · simp [h, mt hcond.mp h]
      · simp [hsρ_zero j b hj]
    · simp [hsρ_zero i b hi]
  -- Explicit Mfwd / Mbwd intertwining PE ⊗ Pη and I_n ⊗ Pη
  let In : B → Matrix (Fin n) (Fin n) ℝ := fun _ => 1
  let Mfwd : B → Matrix (Fin n × (Fin m × G)) ((Fin m × Fin n) × (Fin m × G)) ℝ := fun b r c =>
    sρ c.1.1 b * sρ r.2.1 b * sρ c.2.1 b *
      (if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
          gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then 1 else 0)
  let Mbwd : B → Matrix ((Fin m × Fin n) × (Fin m × G)) (Fin n × (Fin m × G)) ℝ :=
    fun b c r => Mfwd b r c
  have hMfwd_c : Continuous Mfwd := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    have hWopen : IsOpen ((V c.1.1 ∩ V r.2.1) ∩ V c.2.1) :=
      ((hVopen c.1.1).inter (hVopen r.2.1)).inter (hVopen c.2.1)
    have hsupp : tsupport (fun b => sρ c.1.1 b * sρ r.2.1 b * sρ c.2.1 b) ⊆
        (V c.1.1 ∩ V r.2.1) ∩ V c.2.1 := fun b hb =>
      ⟨⟨hsρ_supp c.1.1 (closure_mono (fun x hx => Function.mem_support.mpr
          (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb),
        hsρ_supp r.2.1 (closure_mono (fun x hx => Function.mem_support.mpr
          (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb)⟩,
       hsρ_supp c.2.1 (closure_mono (fun x hx => Function.mem_support.mpr
          (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb)⟩
    have hcond : ContinuousOn (fun b =>
        if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
           gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then (1 : ℝ) else 0)
        ((V c.1.1 ∩ V r.2.1) ∩ V c.2.1) := by
      have h1 := (hcond_cont r.2.1 c.2.1 (fun σ => σ * c.2.2 = r.2.2)).mono
        (fun (x : B) (hx : x ∈ (V c.1.1 ∩ V r.2.1) ∩ V c.2.1) => ⟨hx.1.2, hx.2⟩)
      have h2 := (hcond_cont c.1.1 r.2.1 (fun σ => σ (r.2.2 r.1) = c.1.2)).mono
        (fun (x : B) (hx : x ∈ (V c.1.1 ∩ V r.2.1) ∩ V c.2.1) => ⟨hx.1.1, hx.1.2⟩)
      have heq : (fun b => if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 ∧
          gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then (1 : ℝ) else 0) =
          fun b => (if gV r.2.1 c.2.1 b * c.2.2 = r.2.2 then (1 : ℝ) else 0) *
            (if gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 then 1 else 0) := by
        ext b; by_cases hA : gV r.2.1 c.2.1 b * c.2.2 = r.2.2 <;>
          by_cases hB : gV c.1.1 r.2.1 b (r.2.2 r.1) = c.1.2 <;> simp [hA, hB]
      rw [heq]; exact h1.mul h2
    exact continuous_piecewise_tsupport hWopen
      (((hsρ_cont c.1.1).mul (hsρ_cont r.2.1)).mul (hsρ_cont c.2.1)) hsupp hcond
  have hMbwd_c : Continuous Mbwd :=
    continuous_pi fun c => continuous_pi fun r =>
      (continuous_apply c).comp ((continuous_apply r).comp hMfwd_c)
  have hMfwd_Mbwd : ∀ b, Mfwd b * Mbwd b = kron (In b) (Pη b) :=
    partA_Mfwd_Mbwd V (fun j b => ρ j b) sρ gV hg_self hg_cocycle hg_inv hρ_sum hρ_zero
      hsρ_sq' hsρ_zero
  have hMbwd_Mfwd : ∀ b, Mbwd b * Mfwd b = kron (PE b) (Pη b) :=
    partA_Mbwd_Mfwd V (fun j b => ρ j b) sρ gV hg_self hg_cocycle hg_inv hρ_sum hρ_zero
      hsρ_sq' hsρ_zero
  have hQ_Mfwd : ∀ b, kron (In b) (Pη b) * Mfwd b = Mfwd b :=
    partA_Q_Mfwd V (fun j b => ρ j b) sρ gV hg_cocycle hρ_sum hρ_zero hsρ_sq' hsρ_zero
  have hP_Mbwd : ∀ b, kron (PE b) (Pη b) * Mbwd b = Mbwd b := by
    intro b
    have hsymm : (kron (In b) (Pη b))ᵀ = kron (In b) (Pη b) := by
      ext ⟨a1, p1⟩ ⟨a2, p2⟩; rw [Matrix.transpose_apply]; dsimp only [kron, In]
      rw [Matrix.one_apply, Matrix.one_apply]
      have hp := congr_fun (congr_fun (hPη_symm b) p1) p2; rw [Matrix.transpose_apply] at hp
      rw [hp]; by_cases ha : a1 = a2 <;> simp [ha, Ne.symm]
    have hRHS : Mbwd b * kron (In b) (Pη b) = Mbwd b := by
      calc Mbwd b * kron (In b) (Pη b)
          = (Mfwd b)ᵀ * (kron (In b) (Pη b))ᵀ := by rw [hsymm]; rfl
        _ = (kron (In b) (Pη b) * Mfwd b)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (Mfwd b)ᵀ := by rw [hQ_Mfwd b]
        _ = Mbwd b := rfl
    rw [← hMbwd_Mfwd b, Matrix.mul_assoc, hMfwd_Mbwd b, hRHS]
  -- Local trivialization maps φ j b for Pη
  let φ : Fin m → B → Matrix (Fin d) (Fin m × G) ℝ := fun j b r p =>
    sρ j b * sρ p.1 b * (if gV j p.1 b * p.2 = eG r then 1 else 0)
  have hφ_c : ∀ j, Continuous (φ j) := fun j =>
    continuous_pi fun r => continuous_pi fun p =>
      continuous_piecewise_tsupport ((hVopen j).inter (hVopen p.1))
        ((hsρ_cont j).mul (hsρ_cont p.1)) (hprod_supp j p.1)
        (hcond_cont j p.1 (fun σ => σ * p.2 = eG r))
  have hφ_φT : ∀ j b, φ j b * (φ j b)ᵀ = (ρ j b) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro j b; ext r1 r2; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    dsimp only [φ]
    by_cases hj : b ∈ V j
    · have hstep : ∀ k : Fin m, ∑ σ : G,
          sρ j b * sρ k b * (if gV j k b * σ = eG r1 then (1 : ℝ) else 0) *
          (sρ j b * sρ k b * (if gV j k b * σ = eG r2 then 1 else 0)) =
          ρ k b * (ρ j b * (if r1 = r2 then 1 else 0)) := fun k => by
        by_cases hk : b ∈ V k
        · rw [Finset.sum_eq_single ((gV j k b)⁻¹ * eG r1)]
          · simp only [mul_inv_cancel_left, ↓reduceIte, mul_one]
            by_cases hr : r1 = r2
            · subst hr; simp only [↓reduceIte, mul_one]; ring_nf
              rw [hsρ_sq' j b, hsρ_sq' k b]; ring
            · have hne : eG r1 ≠ eG r2 := fun heq => hr (eG.injective heq)
              simp [hr, hne]
          · intro σ _ hσ
            have hne : gV j k b * σ ≠ eG r1 := fun heq => hσ (by rw [← heq, inv_mul_cancel_left])
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp [hsρ_zero k b hk, hρ_zero k b hk]
      simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
    · simp [hsρ_zero j b hj, hρ_zero j b hj]
  have hφT_φ : ∀ j b, (φ j b)ᵀ * φ j b = (ρ j b) • Pη b := by
    intro j b; ext ⟨i1, σ1⟩ ⟨i2, σ2⟩; rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]; dsimp only [φ, Pη]
    by_cases hj : b ∈ V j
    · by_cases hi1 : b ∈ V i1
      · by_cases hi2 : b ∈ V i2
        · rw [Finset.sum_eq_single (eG.symm (gV j i1 b * σ1))]
          · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
            have hcond : (gV j i2 b * σ2 = gV j i1 b * σ1) ↔ (gV i1 i2 b * σ2 = σ1) := by
              constructor
              · intro h; have h' := congr_arg (fun x => gV i1 j b * x) h
                simp only [← mul_assoc, hg_cocycle i1 j i2 b hi1 hj hi2,
                  hg_cocycle i1 j i1 b hi1 hj hi1, hg_self i1 b hi1, one_mul] at h'
                exact h'
              · intro h; rw [← h, ← mul_assoc, hg_cocycle j i1 i2 b hj hi1 hi2]
            by_cases h : gV i1 i2 b * σ2 = σ1
            · simp only [h, hcond.mpr h, ↓reduceIte, mul_one]; ring_nf; rw [hsρ_sq' j b]; ring
            · simp [h, mt hcond.mp h]
          · intro r _ hr
            have hne : gV j i1 b * σ1 ≠ eG r := fun heq => hr (by rw [heq, Equiv.symm_apply_apply])
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp [hsρ_zero i2 b hi2]
      · simp [hsρ_zero i1 b hi1]
    · simp [hsρ_zero j b hj, hρ_zero j b hj]
  have hφ_Pη : ∀ j b, φ j b * Pη b = φ j b := by
    intro j b; ext r ⟨i, σ⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [φ, Pη]
    by_cases hj : b ∈ V j
    · by_cases hi : b ∈ V i
      · have hstep : ∀ k : Fin m, ∑ τ : G,
            sρ j b * sρ k b * (if gV j k b * τ = eG r then (1 : ℝ) else 0) *
            (sρ k b * sρ i b * (if gV k i b * σ = τ then 1 else 0)) =
            ρ k b * (sρ j b * sρ i b * (if gV j i b * σ = eG r then 1 else 0)) := fun k => by
          by_cases hk : b ∈ V k
          · rw [Finset.sum_eq_single (gV k i b * σ)]
            · simp only [↓reduceIte, mul_one, ← mul_assoc, hg_cocycle j k i b hj hk hi]
              ring_nf; rw [hsρ_sq' k b]; ring
            · intro τ _ hτ; simp [Ne.symm hτ]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp [hsρ_zero k b hk, hρ_zero k b hk]
        simp_rw [hstep]; rw [← Finset.sum_mul, hρ_sum b, one_mul]
      · simp [hsρ_zero i b hi]
    · simp [hsρ_zero j b hj]
  -- Apply abstract Clifford/Dirac Koszul cancellation!
  have hIn_c : Continuous In := continuous_const
  have hIn_i : ∀ b, In b * In b = In b := fun _ => one_mul 1
  have hIn_t : ∀ b, (In b).trace = (n : ℝ) := fun _ => by simp [In, Matrix.trace]
  have hCanc := clifford_koszul_torsion PE hPE_c hPE_i hPE_t In hIn_c hIn_i hIn_t
    Pη hPη_c hPη_i hPη_t hPη_symm (fun j b => ρ j b) hρ_sum φ hφ_c hφ_φT hφT_φ hφ_Pη
    Mfwd Mbwd hMfwd_c hMbwd_c hMfwd_Mbwd hMbwd_Mfwd hQ_Mfwd hP_Mbwd
  refine ⟨d ^ m, pow_pos hd_pos m, ?_⟩
  rw [reducedClass, smul_sub, hrk, classOf_eq_of_iso hE_iso,
    classOf_eq_of_iso (bundleIso_projBundle_one B n), hCanc, sub_self]


/-! ### Part B1: S⁴ as a finite CW-complex -/

abbrev S4 : Type := { x : Fin 5 → ℝ // ∑ i : Fin 5, (x i) ^ 2 = 1 }

def s4Basepoint : S4 :=
  ⟨fun i => if i = 0 then -1 else 0, by simp⟩

noncomputable def euclNorm4 (v : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (v i) ^ 2)

lemma euclNorm4_sq (v : Fin 4 → ℝ) : euclNorm4 v ^ 2 = ∑ i : Fin 4, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma euclNorm4_nonneg (v : Fin 4 → ℝ) : 0 ≤ euclNorm4 v := Real.sqrt_nonneg _

lemma continuous_euclNorm4 : Continuous euclNorm4 :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

lemma norm_le_euclNorm4 (v : Fin 4 → ℝ) : ‖v‖ ≤ euclNorm4 v := by
  rw [pi_norm_le_iff_of_nonneg (euclNorm4_nonneg v)]
  intro i
  have hle : (v i) ^ 2 ≤ ∑ j : Fin 4, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h1 : |v i| = Real.sqrt ((v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  change |v i| ≤ Real.sqrt (∑ j : Fin 4, (v j) ^ 2)
  rw [h1]
  exact Real.sqrt_le_sqrt hle

lemma euclNorm4_le_two_norm (v : Fin 4 → ℝ) : euclNorm4 v ≤ 2 * ‖v‖ := by
  have hsum : ∑ i : Fin 4, (v i) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have hle : ∀ i : Fin 4, (v i) ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
      have h1 : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v i)]) h1
    calc ∑ i : Fin 4, (v i) ^ 2
        ≤ ∑ _i : Fin 4, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hle i
      _ = (2 * ‖v‖) ^ 2 := by simp; ring
  have h1 : Real.sqrt ((2 * ‖v‖) ^ 2) = 2 * ‖v‖ := Real.sqrt_sq (by positivity)
  rw [← h1]
  exact Real.sqrt_le_sqrt hsum

lemma euclNorm4_pos_of_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < euclNorm4 v :=
  lt_of_lt_of_le (norm_pos_iff.mpr hv) (norm_le_euclNorm4 v)

lemma euclNorm4_smul {c : ℝ} (hc : 0 ≤ c) (v : Fin 4 → ℝ) :
    euclNorm4 (c • v) = c * euclNorm4 v := by
  dsimp only [euclNorm4]
  have h : ∑ i : Fin 4, (c * v i) ^ 2 = c ^ 2 * ∑ i : Fin 4, (v i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  change Real.sqrt (∑ i : Fin 4, (c * v i) ^ 2) = _
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

noncomputable def cubeToBall (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if v = 0 then 0 else (‖v‖ / euclNorm4 v) • v

noncomputable def ballToCube (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if w = 0 then 0 else (euclNorm4 w / ‖w‖) • w

lemma euclNorm4_cubeToBall (v : Fin 4 → ℝ) : euclNorm4 (cubeToBall v) = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [cubeToBall, euclNorm4]
  · simp only [cubeToBall, hv, ↓reduceIte]
    have hpos : 0 < euclNorm4 v := euclNorm4_pos_of_ne_zero hv
    rw [euclNorm4_smul (div_nonneg (norm_nonneg v) (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma norm_ballToCube (w : Fin 4 → ℝ) : ‖ballToCube w‖ = euclNorm4 w := by
  by_cases hw : w = 0
  · subst hw; simp [ballToCube, euclNorm4]
  · simp only [ballToCube, hw, ↓reduceIte]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (euclNorm4_nonneg w) (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma ballToCube_cubeToBall (v : Fin 4 → ℝ) : ballToCube (cubeToBall v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [cubeToBall, ballToCube]
  · have hpos_n : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpos_e : 0 < euclNorm4 v := euclNorm4_pos_of_ne_zero hv
    have hne : cubeToBall v ≠ 0 := by
      intro h0; have := euclNorm4_cubeToBall v; rw [h0] at this
      simp [euclNorm4] at this; exact hv (norm_eq_zero.mp this.symm)
    simp only [ballToCube, hne, ↓reduceIte]
    rw [euclNorm4_cubeToBall v]
    simp only [cubeToBall, hv, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg v) (le_of_lt hpos_e)), smul_smul]
    have h1 : ‖v‖ / (‖v‖ / euclNorm4 v * ‖v‖) * (‖v‖ / euclNorm4 v) = 1 := by
      field_simp [ne_of_gt hpos_n, ne_of_gt hpos_e]
    rw [h1, one_smul]

lemma cubeToBall_ballToCube (w : Fin 4 → ℝ) : cubeToBall (ballToCube w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [cubeToBall, ballToCube]
  · have hpos_n : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hpos_e : 0 < euclNorm4 w := euclNorm4_pos_of_ne_zero hw
    have hne : ballToCube w ≠ 0 := by
      intro h0; have := norm_ballToCube w; rw [h0, norm_zero] at this
      linarith
    simp only [cubeToBall, hne, ↓reduceIte]
    rw [norm_ballToCube w]
    simp only [ballToCube, hw, ↓reduceIte,
      euclNorm4_smul (div_nonneg (euclNorm4_nonneg w) (le_of_lt hpos_n)), smul_smul]
    have h1 : euclNorm4 w / (euclNorm4 w / ‖w‖ * euclNorm4 w) * (euclNorm4 w / ‖w‖) = 1 := by
      field_simp [ne_of_gt hpos_n, ne_of_gt hpos_e]
    rw [h1, one_smul]

lemma continuous_cubeToBall : Continuous cubeToBall := by
  rw [continuous_iff_continuousAt]; intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    simp only [cubeToBall, ↓reduceIte, dist_zero_right] at hx ⊢
    have h1 : ‖cubeToBall x‖ ≤ euclNorm4 (cubeToBall x) := norm_le_euclNorm4 _
    rw [euclNorm4_cubeToBall] at h1
    exact lt_of_le_of_lt (by simpa [cubeToBall] using h1) hx
  · have hcont : ContinuousAt (fun x : Fin 4 → ℝ => (‖x‖ / euclNorm4 x) • x) v :=
      ((continuous_norm.continuousAt.div continuous_euclNorm4.continuousAt
        (ne_of_gt (euclNorm4_pos_of_ne_zero hv))).smul continuousAt_id)
    have hev : cubeToBall =ᶠ[nhds v] fun x => (‖x‖ / euclNorm4 x) • x := by
      filter_upwards [isOpen_ne.mem_nhds hv] with x hx
      simp [cubeToBall, hx]
    exact hcont.congr hev.symm

lemma continuous_ballToCube : Continuous ballToCube := by
  rw [continuous_iff_continuousAt]; intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
    simp only [ballToCube, ↓reduceIte, dist_zero_right] at hx ⊢
    have h1 : ‖ballToCube x‖ = euclNorm4 x := norm_ballToCube x
    have h2 : euclNorm4 x ≤ 2 * ‖x‖ := euclNorm4_le_two_norm x
    have h3 : ‖if x = 0 then (0 : Fin 4 → ℝ) else (euclNorm4 x / ‖x‖) • x‖ = ‖ballToCube x‖ := rfl
    rw [h3, h1]; linarith
  · have hcont : ContinuousAt (fun x : Fin 4 → ℝ => (euclNorm4 x / ‖x‖) • x) w :=
      ((continuous_euclNorm4.continuousAt.div continuous_norm.continuousAt
        (ne_of_gt (norm_pos_iff.mpr hw))).smul continuousAt_id)
    have hev : ballToCube =ᶠ[nhds w] fun x => (euclNorm4 x / ‖x‖) • x := by
      filter_upwards [isOpen_ne.mem_nhds hw] with x hx
      simp [ballToCube, hx]
    exact hcont.congr hev.symm

noncomputable def ballToS4 (w : Fin 4 → ℝ) : S4 :=
  let r2 := min 1 (∑ i : Fin 4, (w i) ^ 2)
  ⟨fun i => if h : i = 0 then 1 - 2 * r2
            else 2 * Real.sqrt (1 - r2) * w ⟨i.1 - 1, by omega⟩, by
    have hr2_le : r2 ≤ 1 := min_le_left _ _
    have hr2_nn : 0 ≤ r2 := le_min zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1mr2 : 0 ≤ 1 - r2 := sub_nonneg.mpr hr2_le
    simp only [Fin.sum_univ_five, ↓reduceDIte, show (1 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
      show (4 : Fin 5) ≠ 0 by decide]
    by_cases hle : ∑ i : Fin 4, (w i) ^ 2 ≤ 1
    · have hr : r2 = ∑ i : Fin 4, (w i) ^ 2 := min_eq_right hle
      have hsq : Real.sqrt (1 - r2) ^ 2 = 1 - r2 := Real.sq_sqrt h1mr2
      have hsum4 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = r2 := by
        rw [hr]; simp [Fin.sum_univ_four]
      have hring : (1 - 2 * r2) ^ 2 +
          (2 * Real.sqrt (1 - r2) * w 0) ^ 2 +
          (2 * Real.sqrt (1 - r2) * w 1) ^ 2 +
          (2 * Real.sqrt (1 - r2) * w 2) ^ 2 +
          (2 * Real.sqrt (1 - r2) * w 3) ^ 2 =
          (1 - 2 * r2) ^ 2 + 4 * Real.sqrt (1 - r2) ^ 2 *
            (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by ring
      change (1 - 2 * r2) ^ 2 + (2 * Real.sqrt (1 - r2) * w 0) ^ 2 +
        (2 * Real.sqrt (1 - r2) * w 1) ^ 2 + (2 * Real.sqrt (1 - r2) * w 2) ^ 2 +
        (2 * Real.sqrt (1 - r2) * w 3) ^ 2 = 1
      rw [hring, hsq, hsum4]; ring
    · have hr : r2 = 1 := min_eq_left (le_of_not_ge hle)
      rw [hr]; norm_num⟩

lemma continuous_ballToS4 : Continuous ballToS4 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hr2 : Continuous (fun w : Fin 4 → ℝ => min (1 : ℝ) (∑ j : Fin 4, (w j) ^ 2)) :=
    continuous_const.min (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceDIte]; exact continuous_const.sub (continuous_const.mul hr2)
  · simp only [hi, ↓reduceDIte]
    exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub hr2))).mul
      (continuous_apply _)

lemma ballToS4_eq_basepoint_of_ge {w : Fin 4 → ℝ} (hw : 1 ≤ ∑ i : Fin 4, (w i) ^ 2) :
    ballToS4 w = s4Basepoint := by
  apply Subtype.ext; ext i
  have hr : min 1 (∑ j : Fin 4, (w j) ^ 2) = 1 := min_eq_left hw
  by_cases hi : i = 0
  · subst hi; simp [ballToS4, s4Basepoint, hr]; norm_num
  · simp [ballToS4, s4Basepoint, hi, hr]

noncomputable def s4ToBall (x : S4) : Fin 4 → ℝ :=
  fun j => x.1 j.succ / (2 * Real.sqrt ((1 + x.1 0) / 2))

lemma s4_coord0_ge_neg_one (x : S4) : -1 ≤ x.1 0 := by
  have hle : (x.1 0) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x.1 j)) (Finset.mem_univ 0)).trans_eq x.2
  nlinarith [sq_nonneg (x.1 0 + 1)]

lemma s4_coord0_gt_neg_one_of_ne (x : S4) (hx : x ≠ s4Basepoint) : -1 < x.1 0 := by
  rcases lt_or_eq_of_le (s4_coord0_ge_neg_one x) with h | h
  · exact h
  · exfalso; apply hx; apply Subtype.ext; ext i
    by_cases hi : i = 0
    · subst hi; simp [s4Basepoint, ← h]
    · simp only [s4Basepoint, hi, ↓reduceIte]
      have hsum := x.2
      rw [Fin.sum_univ_five, ← h] at hsum
      have h0 : x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 + x.1 4 ^ 2 = 0 := by linarith
      fin_cases i
      · exact False.elim (hi rfl)
      · change x.1 1 = 0
        nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3), sq_nonneg (x.1 4)]
      · change x.1 2 = 0
        nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3), sq_nonneg (x.1 4)]
      · change x.1 3 = 0
        nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3), sq_nonneg (x.1 4)]
      · change x.1 4 = 0
        nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3), sq_nonneg (x.1 4)]

lemma continuousOn_s4ToBall : ContinuousOn s4ToBall { x : S4 | x ≠ s4Basepoint } := by
  refine continuousOn_pi.mpr fun j => ?_
  refine ContinuousOn.div ((continuous_apply j.succ).comp continuous_subtype_val).continuousOn
    (continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)).div_const
        2))).continuousOn ?_
  intro x hx
  have hgt : 0 < (1 + x.1 0) / 2 := by linarith [s4_coord0_gt_neg_one_of_ne x hx]
  exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hgt))

lemma euclNorm4_s4ToBall_lt_one {x : S4} (hx : x ≠ s4Basepoint) :
    euclNorm4 (s4ToBall x) < 1 := by
  have hgt : 0 < 1 + x.1 0 := by linarith [s4_coord0_gt_neg_one_of_ne x hx]
  have hsum_succ : ∑ j : Fin 4, (x.1 j.succ) ^ 2 = 1 - (x.1 0) ^ 2 := by
    have h := x.2; rw [Fin.sum_univ_succ] at h; linarith
  have hden : (2 * Real.sqrt ((1 + x.1 0) / 2)) ^ 2 = 2 * (1 + x.1 0) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsq : ∑ j : Fin 4, (s4ToBall x j) ^ 2 = (1 - x.1 0) / 2 := by
    dsimp only [s4ToBall]
    simp_rw [div_pow, hden]
    rw [← Finset.sum_div, hsum_succ]
    have hfac : 1 - (x.1 0) ^ 2 = (1 - x.1 0) * (1 + x.1 0) := by ring
    rw [hfac]; field_simp [ne_of_gt hgt]
  dsimp only [euclNorm4]; rw [hsq]
  have hlt : (1 - x.1 0) / 2 < 1 := by linarith
  have hle1 : x.1 0 ≤ 1 := by
    have hsq1 : (x.1 0) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x.1 j)) (Finset.mem_univ 0)).trans_eq x.2
    nlinarith [sq_nonneg (x.1 0 - 1)]
  exact (Real.sqrt_lt_sqrt (by linarith) hlt).trans_eq Real.sqrt_one

lemma ballToS4_s4ToBall {x : S4} (hx : x ≠ s4Basepoint) : ballToS4 (s4ToBall x) = x := by
  have hgt : 0 < 1 + x.1 0 := by linarith [s4_coord0_gt_neg_one_of_ne x hx]
  have hsum_succ : ∑ j : Fin 4, (x.1 j.succ) ^ 2 = 1 - (x.1 0) ^ 2 := by
    have h := x.2; rw [Fin.sum_univ_succ] at h; linarith
  have hden : (2 * Real.sqrt ((1 + x.1 0) / 2)) ^ 2 = 2 * (1 + x.1 0) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsq : ∑ j : Fin 4, (s4ToBall x j) ^ 2 = (1 - x.1 0) / 2 := by
    dsimp only [s4ToBall]
    simp_rw [div_pow, hden]
    rw [← Finset.sum_div, hsum_succ]
    have hfac : 1 - (x.1 0) ^ 2 = (1 - x.1 0) * (1 + x.1 0) := by ring
    rw [hfac]; field_simp [ne_of_gt hgt]
  have hlt : (1 - x.1 0) / 2 ≤ 1 := by linarith
  have hr : min 1 (∑ j : Fin 4, (s4ToBall x j) ^ 2) = (1 - x.1 0) / 2 := by
    rw [hsq, min_eq_right hlt]
  apply Subtype.ext; ext i
  by_cases hi : i = 0
  · subst hi; simp [ballToS4, hr]; ring
  · simp only [ballToS4, hi, ↓reduceDIte, hr]
    dsimp only [s4ToBall]
    have h1mr : 1 - (1 - x.1 0) / 2 = (1 + x.1 0) / 2 := by ring
    rw [h1mr]
    have hne : 2 * Real.sqrt ((1 + x.1 0) / 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
    rw [mul_div_cancel₀ _ hne]
    exact congr_arg x.1 (Fin.ext (by simp [Fin.succ]; omega))

lemma s4ToBall_ballToS4 {w : Fin 4 → ℝ} (hw : ∑ i : Fin 4, (w i) ^ 2 < 1) :
    s4ToBall (ballToS4 w) = w := by
  have hr : min 1 (∑ i : Fin 4, (w i) ^ 2) = ∑ i : Fin 4, (w i) ^ 2 := min_eq_right (le_of_lt hw)
  have h1mr : 0 < 1 - ∑ i : Fin 4, (w i) ^ 2 := sub_pos.mpr hw
  ext j
  simp only [s4ToBall, ballToS4, ↓reduceDIte, Fin.succ_ne_zero, hr]
  have harg : (1 + (1 - 2 * ∑ i : Fin 4, (w i) ^ 2)) / 2 = 1 - ∑ i : Fin 4, (w i) ^ 2 := by ring
  rw [harg]
  have hne : 2 * Real.sqrt (1 - ∑ i : Fin 4, (w i) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h1mr))
  rw [mul_div_cancel_left₀ _ hne]
  exact congr_arg w (Fin.ext (by simp [Fin.succ]))

lemma ballToS4_ne_basepoint {w : Fin 4 → ℝ} (hw : ∑ i : Fin 4, (w i) ^ 2 < 1) :
    ballToS4 w ≠ s4Basepoint := by
  intro heq
  have h0 := congr_fun (congr_arg Subtype.val heq) 0
  have hr : min 1 (∑ i : Fin 4, (w i) ^ 2) = ∑ i : Fin 4, (w i) ^ 2 := min_eq_right (le_of_lt hw)
  simp only [ballToS4, s4Basepoint, ↓reduceDIte, ↓reduceIte, hr] at h0
  linarith

def s4Cell : ℕ → Type
  | 0 => Unit
  | 4 => Unit
  | _ => Empty

noncomputable def s4Map : (n : ℕ) → s4Cell n → PartialEquiv (Fin n → ℝ) S4
  | 0, () =>
    { toFun := fun _ => s4Basepoint
      invFun := fun _ => 0
      source := Metric.ball 0 1
      target := {s4Basepoint}
      map_source' := fun _ _ => Set.mem_singleton _
      map_target' := fun _ _ => by simp
      left_inv' := fun x _ => by ext i; exact Fin.elim0 i
      right_inv' := fun x hx => (Set.mem_singleton_iff.mp hx).symm }
  | 4, () =>
    { toFun := fun v => ballToS4 (cubeToBall v)
      invFun := fun x => ballToCube (s4ToBall x)
      source := Metric.ball 0 1
      target := {s4Basepoint}ᶜ
      map_source' := fun v hv => by
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hsq : ∑ i : Fin 4, (cubeToBall v i) ^ 2 < 1 := by
          rw [← euclNorm4_sq, euclNorm4_cubeToBall]; nlinarith [norm_nonneg v]
        exact ballToS4_ne_basepoint hsq
      map_target' := fun x hx => by
        rw [Metric.mem_ball, dist_zero_right, norm_ballToCube]
        exact euclNorm4_s4ToBall_lt_one hx
      left_inv' := fun v hv => by
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hsq : ∑ i : Fin 4, (cubeToBall v i) ^ 2 < 1 := by
          rw [← euclNorm4_sq, euclNorm4_cubeToBall]; nlinarith [norm_nonneg v]
        rw [s4ToBall_ballToS4 hsq, ballToCube_cubeToBall]
      right_inv' := fun x hx => by
        rw [cubeToBall_ballToCube, ballToS4_s4ToBall hx] }
  | 1, e => e.elim
  | 2, e => e.elim
  | 3, e => e.elim
  | n + 5, e => e.elim

lemma s4Map4_surj : (s4Map 4 () : (Fin 4 → ℝ) → S4) '' Metric.closedBall 0 1 = Set.univ := by
  ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
  by_cases hx : x = s4Basepoint
  · subst hx
    refine ⟨fun _ => 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
    · change ballToS4 (cubeToBall (fun _ => 1)) = s4Basepoint
      apply ballToS4_eq_basepoint_of_ge
      rw [← euclNorm4_sq, euclNorm4_cubeToBall]
      have h1 : ‖(fun _ : Fin 4 => (1 : ℝ))‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; simp
        · exact (by simp : (1 : ℝ) ≤ ‖(fun _ : Fin 4 => (1 : ℝ))‖)
      rw [h1]; norm_num
  · refine ⟨ballToCube (s4ToBall x), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_ballToCube]
      exact le_of_lt (euclNorm4_s4ToBall_lt_one hx)
    · change ballToS4 (cubeToBall (ballToCube (s4ToBall x))) = x
      rw [cubeToBall_ballToCube, ballToS4_s4ToBall hx]

noncomputable instance instCWComplexS4 : Topology.CWComplex (Set.univ : Set S4) where
  cell := s4Cell
  map := s4Map
  source_eq := fun n i => by
    match n, i with
    | 0, () => rfl
    | 4, () => rfl
  continuousOn := fun n i => by
    match n, i with
    | 0, () => exact continuousOn_const
    | 4, () => exact (continuous_ballToS4.comp continuous_cubeToBall).continuousOn
  continuousOn_symm := fun n i => by
    match n, i with
    | 0, () => exact continuousOn_const
    | 4, () => exact continuous_ballToCube.comp_continuousOn continuousOn_s4ToBall
  pairwiseDisjoint' := by
    intro ⟨n1, i1⟩ _ ⟨n2, i2⟩ _ hne
    match n1, i1, n2, i2 with
    | 0, (), 0, () => exact False.elim (hne rfl)
    | 4, (), 4, () => exact False.elim (hne rfl)
    | 0, (), 4, () =>
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro x ⟨_, _, rfl⟩ ⟨v, hv, hfv⟩
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hsq : ∑ i : Fin 4, (cubeToBall v i) ^ 2 < 1 := by
        rw [← euclNorm4_sq, euclNorm4_cubeToBall]; nlinarith [norm_nonneg v]
      exact ballToS4_ne_basepoint hsq hfv
    | 4, (), 0, () =>
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro x ⟨v, hv, rfl⟩ ⟨_, _, hfv⟩
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hsq : ∑ i : Fin 4, (cubeToBall v i) ^ 2 < 1 := by
        rw [← euclNorm4_sq, euclNorm4_cubeToBall]; nlinarith [norm_nonneg v]
      exact ballToS4_ne_basepoint hsq hfv.symm
  mapsTo' := fun n i => by
    match n, i with
    | 0, () =>
      refine ⟨fun _ => ∅, fun v hv => ?_⟩
      exfalso
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have h0 : ‖v‖ = 0 := by
        have : v = 0 := by ext i; exact Fin.elim0 i
        rw [this, norm_zero]
      linarith
    | 4, () =>
      refine ⟨fun m => match m with | 0 => {()} | _ => ∅, fun v hv => ?_⟩
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have hsq : 1 ≤ ∑ i : Fin 4, (cubeToBall v i) ^ 2 := by
        rw [← euclNorm4_sq, euclNorm4_cubeToBall, hv]; norm_num
      have hbp : (s4Map 4 () : (Fin 4 → ℝ) → S4) v = s4Basepoint :=
        ballToS4_eq_basepoint_of_ge hsq
      rw [hbp]
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by omega,
        Set.mem_iUnion.mpr ⟨(),
          Set.mem_iUnion.mpr ⟨Finset.mem_singleton_self (), ⟨0, by simp, rfl⟩⟩⟩⟩⟩
  closed' := fun A _ hA => by
    have h4 := hA 4 ()
    rw [s4Map4_surj, Set.inter_univ] at h4
    exact h4
  union' := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← s4Map4_surj]
    exact Set.subset_iUnion_of_subset 4 (Set.subset_iUnion_of_subset () (Set.Subset.refl _))

instance instFiniteCWS4 : Topology.RelCWComplex.Finite (Set.univ : Set S4) where
  eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨5, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : 5 + k = k + 5 := by omega
    rw [this]; exact ⟨fun e => e.elim⟩⟩
  finite_cell := fun n => by
    match n with
    | 0 => exact inferInstanceAs (Finite Unit)
    | 4 => exact inferInstanceAs (Finite Unit)
    | 1 => exact inferInstanceAs (Finite Empty)
    | 2 => exact inferInstanceAs (Finite Empty)
    | 3 => exact inferInstanceAs (Finite Empty)
    | n + 5 => exact inferInstanceAs (Finite Empty)

/-! ### Part B2: Projection-monoid Grothendieck cancellation and reduction -/

/-- Converse of `bundleIso_projBundle`: every bundle isomorphism between projection bundles
is given by continuous intertwining matrices `U`, `V`. -/
lemma bundleIso_projBundle_extract {B : Type} [TopologicalSpace B]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : B → Matrix α α ℝ} {hPc hPi r hPt}
    {Q : B → Matrix β β ℝ} {hQc hQi s hQt}
    (hiso : BundleIso (projBundle P hPc hPi r hPt) (projBundle Q hQc hQi s hQt)) :
    ∃ (U : B → Matrix β α ℝ) (V : B → Matrix α β ℝ),
      Continuous U ∧ Continuous V ∧
      (∀ b, U b * V b = Q b) ∧ (∀ b, V b * U b = P b) ∧
      (∀ b, Q b * U b = U b) ∧ (∀ b, P b * V b = V b) := by
  dsimp only [BundleIso, projBundle] at hiso
  obtain ⟨L, hLf, hLb⟩ := hiso
  let tP : TopologicalSpace (Σ b : B, projFiber (P b)) :=
    TopologicalSpace.induced (fun x => (x.1, x.2.1)) inferInstance
  let tQ : TopologicalSpace (Σ b : B, projFiber (Q b)) :=
    TopologicalSpace.induced (fun x => (x.1, x.2.1)) inferInstance
  let colP : α → (b : B) → projFiber (P b) := fun i b =>
    ⟨P b *ᵥ Pi.single i 1, by rw [Matrix.mulVec_mulVec, hPi b]⟩
  let colQ : β → (b : B) → projFiber (Q b) := fun j b =>
    ⟨Q b *ᵥ Pi.single j 1, by rw [Matrix.mulVec_mulVec, hQi b]⟩
  let U : B → Matrix β α ℝ := fun b j i => (L b (colP i b)).1 j
  let V : B → Matrix α β ℝ := fun b i j => ((L b).symm (colQ j b)).1 i
  have hUc : Continuous U := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    have hsec : @Continuous B (Σ b : B, projFiber (P b)) _ tP (fun b => ⟨b, colP i b⟩) :=
      continuous_induced_rng.mpr (continuous_prodMk.mpr
        ⟨continuous_id, continuous_matrix_mulVec hPc continuous_const⟩)
    have hdomQ : @Continuous _ _ tQ _ (fun y : Σ b : B, projFiber (Q b) => (y.1, y.2.1)) :=
      continuous_induced_dom
    exact (continuous_apply j).comp (continuous_snd.comp (hdomQ.comp (hLf.comp hsec)))
  have hVc : Continuous V := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hsec : @Continuous B (Σ b : B, projFiber (Q b)) _ tQ (fun b => ⟨b, colQ j b⟩) :=
      continuous_induced_rng.mpr (continuous_prodMk.mpr
        ⟨continuous_id, continuous_matrix_mulVec hQc continuous_const⟩)
    have hdomP : @Continuous _ _ tP _ (fun x : Σ b : B, projFiber (P b) => (x.1, x.2.1)) :=
      continuous_induced_dom
    exact (continuous_apply i).comp (continuous_snd.comp (hdomP.comp (hLb.comp hsec)))
  have hsum_val : ∀ {γ ι : Type} [Fintype γ] {M : Matrix γ γ ℝ}
      (S : Finset ι) (g : ι → projFiber M), (∑ i ∈ S, g i).1 = ∑ i ∈ S, (g i).1 := by
    intro γ ι _ M S g
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg ((g a).1 + ·) ih
  have hU_act : ∀ (b : B) (v : projFiber (P b)), U b *ᵥ v.1 = (L b v).1 := by
    intro b v
    have hv_sum : v = ∑ i : α, v.1 i • colP i b := by
      apply Subtype.ext; ext k
      rw [hsum_val Finset.univ (fun i => v.1 i • colP i b)]
      have hsmul : ∀ (c : ℝ) (u : projFiber (P b)), (c • u).1 k = c * u.1 k := fun _ _ => rfl
      rw [Finset.sum_apply]
      simp_rw [hsmul]
      have h2 : ∀ i : α, (colP i b).1 k = P b k i := fun i => by
        change (P b *ᵥ Pi.single i 1) k = P b k i
        simp [Matrix.mulVec_single]
      simp_rw [h2, mul_comm (v.1 _)]
      exact (congr_fun v.2 k).symm
    have hL : (L b v).1 = ∑ i : α, v.1 i • (L b (colP i b)).1 := by
      conv_lhs => rw [hv_sum, map_sum]
      rw [hsum_val Finset.univ (fun i => L b (v.1 i • colP i b))]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    ext j
    rw [hL, Finset.sum_apply, Matrix.mulVec]
    dsimp only [dotProduct, U]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hV_act : ∀ (b : B) (w : projFiber (Q b)), V b *ᵥ w.1 = ((L b).symm w).1 := by
    intro b w
    have hw_sum : w = ∑ j : β, w.1 j • colQ j b := by
      apply Subtype.ext; ext k
      rw [hsum_val Finset.univ (fun j => w.1 j • colQ j b)]
      have hsmul : ∀ (c : ℝ) (u : projFiber (Q b)), (c • u).1 k = c * u.1 k := fun _ _ => rfl
      rw [Finset.sum_apply]
      simp_rw [hsmul]
      have h2 : ∀ j : β, (colQ j b).1 k = Q b k j := fun j => by
        change (Q b *ᵥ Pi.single j 1) k = Q b k j
        simp [Matrix.mulVec_single]
      simp_rw [h2, mul_comm (w.1 _)]
      exact (congr_fun w.2 k).symm
    have hL : ((L b).symm w).1 = ∑ j : β, w.1 j • ((L b).symm (colQ j b)).1 := by
      conv_lhs => rw [hw_sum, map_sum]
      rw [hsum_val Finset.univ (fun j => (L b).symm (w.1 j • colQ j b))]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
    ext i
    rw [hL, Finset.sum_apply, Matrix.mulVec]
    dsimp only [dotProduct, V]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hQU : ∀ b, Q b * U b = U b := fun b => by
    ext j i
    have hcol : (Q b * U b) *ᵥ Pi.single i 1 = U b *ᵥ Pi.single i 1 := by
      rw [← Matrix.mulVec_mulVec]
      have hUcol : U b *ᵥ Pi.single i 1 = (L b (colP i b)).1 := by
        ext k; simp [Matrix.mulVec_single]; rfl
      rw [hUcol, (L b (colP i b)).2]
    have hj := congr_fun hcol j
    simpa [Matrix.mulVec_single] using hj
  have hPV : ∀ b, P b * V b = V b := fun b => by
    ext i j
    have hcol : (P b * V b) *ᵥ Pi.single j 1 = V b *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec]
      have hVcol : V b *ᵥ Pi.single j 1 = ((L b).symm (colQ j b)).1 := by
        ext k; simp [Matrix.mulVec_single]; rfl
      rw [hVcol, ((L b).symm (colQ j b)).2]
    have hi := congr_fun hcol i
    simpa [Matrix.mulVec_single] using hi
  have hUV : ∀ b, U b * V b = Q b := fun b => by
    ext j1 j2
    have hcol : (U b * V b) *ᵥ Pi.single j2 1 = Q b *ᵥ Pi.single j2 1 := by
      rw [← Matrix.mulVec_mulVec]
      have hVcol : V b *ᵥ Pi.single j2 1 = ((L b).symm (colQ j2 b)).1 := by
        ext k; simp [Matrix.mulVec_single]; rfl
      rw [hVcol, hU_act b ((L b).symm (colQ j2 b)), LinearEquiv.apply_symm_apply]
    have hj := congr_fun hcol j1
    simpa [Matrix.mulVec_single] using hj
  have hVU : ∀ b, V b * U b = P b := fun b => by
    ext i1 i2
    have hcol : (V b * U b) *ᵥ Pi.single i2 1 = P b *ᵥ Pi.single i2 1 := by
      rw [← Matrix.mulVec_mulVec]
      have hUcol : U b *ᵥ Pi.single i2 1 = (L b (colP i2 b)).1 := by
        ext k; simp [Matrix.mulVec_single]; rfl
      rw [hUcol, hV_act b (L b (colP i2 b)), LinearEquiv.symm_apply_apply]
    have hi := congr_fun hcol i1
    simpa [Matrix.mulVec_single] using hi
  exact ⟨U, V, hUc, hVc, hUV, hVU, hQU, hPV⟩

/-- Every real vector bundle over a compact Hausdorff space is isomorphic to a projection bundle
on `Fin N` for some `N : ℕ`. -/
lemma exists_projBundle_iso {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (E : RealVectorBundle B) :
    ∃ (N : ℕ) (P : B → Matrix (Fin N) (Fin N) ℝ)
      (hPc : Continuous P) (hPi : ∀ b, P b * P b = P b)
      (hPt : ∀ b, (P b).trace = (E.rank : ℝ)),
      BundleIso E (projBundle P hPc hPi E.rank hPt) := by
  let _ : NormalSpace B := T4Space.toNormalSpace
  let _ : ParacompactSpace B := inferInstance
  let _ := E.addCommGroup
  let _ := E.module
  let _ := E.totalTop
  let r := E.rank
  choose U hUopen hbU L hLcont using E.locallyTrivial
  have hcov : (Set.univ : Set B) ⊆ ⋃ b₀ : B, U b₀ := fun b _ =>
    Set.mem_iUnion.mpr ⟨b, hbU b⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcov
  let m := t.card
  let eT : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let V : Fin m → Set B := fun i => U (eT i).1
  let LV : (i : Fin m) → (b : V i) → E.Fiber b.1 ≃ₗ[ℝ] (Fin r → ℝ) := fun i => L (eT i).1
  have hVopen : ∀ i, IsOpen (V i) := fun i => hUopen (eT i).1
  have hVcov : (Set.univ : Set B) ⊆ ⋃ i : Fin m, V i := fun b hb => by
    obtain ⟨b₀, hb₀t, hbb₀⟩ := Set.mem_iUnion₂.mp (ht hb)
    exact Set.mem_iUnion.mpr ⟨eT.symm ⟨b₀, hb₀t⟩, by simpa [V] using hbb₀⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVopen hVcov
  have hρ_nn : ∀ i b, 0 ≤ ρ i b := fun i b => ρ.nonneg i b
  have hρ_sum : ∀ b, ∑ i : Fin m, ρ i b = 1 := fun b => by
    have h := ρ.sum_eq_one (Set.mem_univ b); rwa [finsum_eq_sum_of_fintype] at h
  have hρ_c : ∀ i, Continuous (fun b => ρ i b) := fun i => (ρ i).continuous
  have hρ_supp : ∀ i, tsupport (fun b => ρ i b) ⊆ V i := fun i => hρ_sub i
  have hρ_zero : ∀ i b, b ∉ V i → ρ i b = 0 := fun i b hb =>
    image_eq_zero_of_notMem_tsupport (fun hm => hb (hρ_supp i hm))
  let sρ : Fin m → B → ℝ := fun i b => Real.sqrt (ρ i b)
  have hsρ_c : ∀ i, Continuous (sρ i) := fun i => Real.continuous_sqrt.comp (hρ_c i)
  have hsρ_sq : ∀ i b, sρ i b * sρ i b = ρ i b := fun i b => Real.mul_self_sqrt (hρ_nn i b)
  have hsρ_sq' : ∀ i b, sρ i b ^ 2 = ρ i b := fun i b => by rw [sq, hsρ_sq i b]
  have hsρ_supp : ∀ i, tsupport (sρ i) ⊆ V i := fun i b hb =>
    hρ_supp i (closure_mono (fun x hx => Function.mem_support.mpr
      (fun h0 => Function.mem_support.mp hx (by simp [sρ, h0]))) hb)
  have hsρ_zero : ∀ i b, b ∉ V i → sρ i b = 0 := fun i b hb => by simp [sρ, hρ_zero i b hb]
  have hprod_supp : ∀ i j, tsupport (fun b => sρ i b * sρ j b) ⊆ V i ∩ V j := fun i j b hb =>
    ⟨hsρ_supp i (closure_mono (fun x hx => Function.mem_support.mpr
        (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb),
     hsρ_supp j (closure_mono (fun x hx => Function.mem_support.mpr
        (fun h0 => Function.mem_support.mp hx (by simp [h0]))) hb)⟩
  -- Transition matrix entries gM i j b a c = (LV i b ((LV j b)⁻¹ e_c)) a on V i ∩ V j
  let gM : Fin m → Fin m → B → Matrix (Fin r) (Fin r) ℝ := fun i j b a c =>
    if h : b ∈ V i ∩ V j then (LV i ⟨b, h.1⟩ ((LV j ⟨b, h.2⟩).symm (Pi.single c 1))) a else 0
  have hgM_cont : ∀ i j a c, ContinuousOn (fun b => gM i j b a c) (V i ∩ V j) := by
    intro i j a c b hb
    refine ContinuousAt.continuousWithinAt ?_
    have hopen : IsOpen (V i ∩ V j) := (hVopen i).inter (hVopen j)
    let fSub : { x : B // x ∈ V i ∩ V j } → ℝ := fun x =>
      (LV i ⟨x.1, x.2.1⟩ ((LV j ⟨x.1, x.2.2⟩).symm (Pi.single c 1))) a
    have hfSub_c : Continuous fSub := by
      have hsec : Continuous (fun x : { x : B // x ∈ V i ∩ V j } =>
          ((⟨x.1, x.2.2⟩ : V j), (Pi.single c 1 : Fin r → ℝ))) :=
        continuous_prodMk.mpr ⟨continuous_subtype_val.subtype_mk (fun x => x.2.2), continuous_const⟩
      have htot : Continuous (fun x : { x : B // x ∈ V i ∩ V j } =>
          (⟨x.1, (LV j ⟨x.1, x.2.2⟩).symm (Pi.single c 1)⟩ : Σ b : B, E.Fiber b)) :=
        (hLcont (eT j).1).2.comp hsec
      have hsubi : Continuous (fun x : { x : B // x ∈ V i ∩ V j } =>
          (⟨⟨x.1, (LV j ⟨x.1, x.2.2⟩).symm (Pi.single c 1)⟩, x.2.1⟩ :
            { p : Σ b : B, E.Fiber b // p.1 ∈ V i })) :=
        htot.subtype_mk (fun x => x.2.1)
      exact (continuous_apply a).comp (continuous_snd.comp ((hLcont (eT i).1).1.comp hsubi))
    rw [ContinuousAt]
    have hnhds : nhds b = Filter.map Subtype.val (nhds (⟨b, hb⟩ : { x // x ∈ V i ∩ V j })) :=
      (hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨b, hb⟩).symm
    rw [hnhds, Filter.tendsto_map'_iff]
    exact hfSub_c.continuousAt.congr (Filter.Eventually.of_forall fun x => by
      change (LV i ⟨x.1, x.2.1⟩ ((LV j ⟨x.1, x.2.2⟩).symm (Pi.single c 1))) a =
        if h : x.1 ∈ V i ∩ V j then (LV i ⟨x.1, h.1⟩ ((LV j ⟨x.1, h.2⟩).symm (Pi.single c 1))) a
        else 0
      rw [dif_pos x.2])
  have hgM_mul : ∀ i j k b, b ∈ V i → b ∈ V j → b ∈ V k →
      gM i j b * gM j k b = gM i k b := by
    intro i j k b hi hj hk
    ext a c; rw [Matrix.mul_apply]; dsimp only [gM]
    rw [dif_pos ⟨hi, hk⟩]
    have hstep : ∀ d : Fin r,
        (if h : b ∈ V i ∩ V j then
          (LV i ⟨b, h.1⟩ ((LV j ⟨b, h.2⟩).symm (Pi.single d 1))) a else 0) *
        (if h : b ∈ V j ∩ V k then
          (LV j ⟨b, h.1⟩ ((LV k ⟨b, h.2⟩).symm (Pi.single c 1))) d else 0) =
        ((LV j ⟨b, hj⟩ ((LV k ⟨b, hk⟩).symm (Pi.single c 1))) d •
          LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm (Pi.single d 1))) a := fun d => by
      rw [dif_pos ⟨hi, hj⟩, dif_pos ⟨hj, hk⟩, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [hstep]
    rw [← Finset.sum_apply]
    have hstep2 : ∀ d : Fin r,
        (LV j ⟨b, hj⟩ ((LV k ⟨b, hk⟩).symm (Pi.single c 1))) d •
          LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm (Pi.single d 1)) =
        LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm
          ((LV j ⟨b, hj⟩ ((LV k ⟨b, hk⟩).symm (Pi.single c 1))) d • Pi.single d 1)) :=
      fun d => by rw [map_smul, map_smul]
    simp_rw [hstep2, ← map_sum]
    have hvec : (∑ d : Fin r, (LV j ⟨b, hj⟩ ((LV k ⟨b, hk⟩).symm (Pi.single c 1))) d •
        Pi.single d (1 : ℝ)) = LV j ⟨b, hj⟩ ((LV k ⟨b, hk⟩).symm (Pi.single c 1)) := by
      ext d; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, LinearEquiv.symm_apply_apply]
  have hgM_self : ∀ i b, b ∈ V i → gM i i b = 1 := by
    intro i b hi; ext a c; dsimp only [gM]; rw [dif_pos ⟨hi, hi⟩, LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply]
  let PE : B → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ := fun b p q =>
    sρ p.1 b * sρ q.1 b * gM p.1 q.1 b p.2 q.2
  have hPE_c : Continuous PE := continuous_pi fun p => continuous_pi fun q =>
    continuous_piecewise_tsupport ((hVopen p.1).inter (hVopen q.1))
      ((hsρ_c p.1).mul (hsρ_c q.1)) (hprod_supp p.1 q.1) (hgM_cont p.1 q.1 p.2 q.2)
  have hPE_i : ∀ b, PE b * PE b = PE b := by
    intro b; ext ⟨i, a⟩ ⟨j, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [PE]
    by_cases hi : b ∈ V i
    · by_cases hj : b ∈ V j
      · have hstep : ∀ k : Fin m, ∑ d : Fin r,
            (sρ i b * sρ k b * gM i k b a d) * (sρ k b * sρ j b * gM k j b d c) =
            ρ k b * (sρ i b * sρ j b * gM i j b a c) := fun k => by
          by_cases hk : b ∈ V k
          · have hfac : ∀ d : Fin r,
                (sρ i b * sρ k b * gM i k b a d) * (sρ k b * sρ j b * gM k j b d c) =
                (ρ k b * (sρ i b * sρ j b)) * (gM i k b a d * gM k j b d c) := fun d => by
              rw [← hsρ_sq k b]; ring
            simp_rw [hfac, ← Finset.mul_sum]
            have hm := congr_fun (congr_fun (hgM_mul i k j b hi hk hj) a) c
            rw [Matrix.mul_apply] at hm; rw [hm]; ring
          · simp [hsρ_zero k b hk, hρ_zero k b hk]
        simp_rw [hstep, ← Finset.sum_mul, hρ_sum b, one_mul]
      · simp [hsρ_zero j b hj]
    · simp [hsρ_zero i b hi]
  have hPE_t : ∀ b, (PE b).trace = (r : ℝ) := by
    intro b; simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]; dsimp only [PE]
    have hstep : ∀ i : Fin m, ∑ a : Fin r, sρ i b * sρ i b * gM i i b a a = (r : ℝ) * ρ i b :=
      fun i => by
        by_cases hi : b ∈ V i
        · simp [hgM_self i b hi, hsρ_sq i b, mul_comm]
        · simp [hsρ_zero i b hi, hρ_zero i b hi]
    simp_rw [hstep, ← Finset.mul_sum, hρ_sum b, mul_one]
  -- BundleIso E (projBundle PE ...)
  have hisoPE : BundleIso E (projBundle PE hPE_c hPE_i r hPE_t) := by
    let tPE : TopologicalSpace (Σ b : B, projFiber (PE b)) :=
      (projBundle PE hPE_c hPE_i r hPE_t).totalTop
    let Φ : (b : B) → E.Fiber b →ₗ[ℝ] projFiber (PE b) := fun b =>
      { toFun := fun v =>
          ⟨fun ⟨i, a⟩ => if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ v) a else 0, by
            ext ⟨i, a⟩; rw [Matrix.mulVec]; dsimp only [dotProduct, PE]; rw [Fintype.sum_prod_type]
            by_cases hi : b ∈ V i
            · simp only [hi, ↓reduceDIte]
              have hstep : ∀ j : Fin m, ∑ c : Fin r,
                  (sρ i b * sρ j b * gM i j b a c) *
                    (if hj : b ∈ V j then sρ j b * (LV j ⟨b, hj⟩ v) c else 0) =
                  ρ j b * (sρ i b * (LV i ⟨b, hi⟩ v) a) := fun j => by
                by_cases hj : b ∈ V j
                · simp only [hj, ↓reduceDIte]
                  have hfac : ∀ c : Fin r,
                      (sρ i b * sρ j b * gM i j b a c) * (sρ j b * (LV j ⟨b, hj⟩ v) c) =
                      (ρ j b * sρ i b) * (((LV j ⟨b, hj⟩ v) c •
                        LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm (Pi.single c 1))) a) := fun c => by
                    have hij : b ∈ V i ∩ V j := ⟨hi, hj⟩
                    simp only [gM, hij, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
                    rw [← hsρ_sq j b]; ring
                  simp_rw [hfac, ← Finset.mul_sum]
                  rw [← Finset.sum_apply]
                  have hstep2 : ∀ c : Fin r,
                      (LV j ⟨b, hj⟩ v) c • LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm (Pi.single c 1)) =
                      LV i ⟨b, hi⟩ ((LV j ⟨b, hj⟩).symm ((LV j ⟨b, hj⟩ v) c • Pi.single c 1)) :=
                    fun c => by rw [map_smul, map_smul]
                  simp_rw [hstep2, ← map_sum]
                  have hvec : (∑ c : Fin r, (LV j ⟨b, hj⟩ v) c • Pi.single c (1 : ℝ)) =
                      LV j ⟨b, hj⟩ v := by ext c; simp [Finset.sum_apply, Pi.single_apply]
                  rw [hvec, LinearEquiv.symm_apply_apply]; ring
                · simp [hsρ_zero j b hj, hρ_zero j b hj]
              simp_rw [hstep, ← Finset.sum_mul, hρ_sum b, one_mul]
            · simp [hi, hsρ_zero i b hi]⟩
        map_add' := fun u v => Subtype.ext (by
          ext ⟨i, a⟩
          change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (u + v)) a else 0) =
            (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ u) a else 0) +
            (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ v) a else 0)
          by_cases hi : b ∈ V i <;> simp [hi, map_add, mul_add])
        map_smul' := fun c u => Subtype.ext (by
          ext ⟨i, a⟩
          change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (c • u)) a else 0) =
            c * (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ u) a else 0)
          by_cases hi : b ∈ V i <;> simp [hi, map_smul, mul_left_comm]) }
    let Ψ : (b : B) → projFiber (PE b) →ₗ[ℝ] E.Fiber b := fun b =>
      { toFun := fun z =>
          ∑ i : Fin m,
            if hi : b ∈ V i then sρ i b • (LV i ⟨b, hi⟩).symm (fun a => z.1 (i, a)) else 0
        map_add' := fun u v => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : b ∈ V i
          · simp only [hi, ↓reduceDIte]
            have : (fun a => (u + v).1 (i, a)) =
                (fun a => u.1 (i, a)) + (fun a => v.1 (i, a)) := rfl
            rw [this, map_add, smul_add]
          · simp [hi]
        map_smul' := fun c u => by
          change ∑ i : Fin m, (if hi : b ∈ V i then
              sρ i b • (LV i ⟨b, hi⟩).symm (fun a => (c • u).1 (i, a)) else (0 : E.Fiber b)) =
            c • ∑ i : Fin m, (if hi : b ∈ V i then
              sρ i b • (LV i ⟨b, hi⟩).symm (fun a => u.1 (i, a)) else (0 : E.Fiber b))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : b ∈ V i
          · simp only [hi, ↓reduceDIte]
            have : (fun a => (c • u).1 (i, a)) = c • (fun a => u.1 (i, a)) := rfl
            rw [this, map_smul, smul_comm]
          · simp [hi] }
    have hΨΦ : ∀ b v, Ψ b (Φ b v) = v := by
      intro b v
      have hstep : ∀ i : Fin m,
          (if hi : b ∈ V i then sρ i b • (LV i ⟨b, hi⟩).symm
            (fun a => if hi' : b ∈ V i then sρ i b * (LV i ⟨b, hi'⟩ v) a else 0) else 0) =
          ρ i b • v := fun i => by
        by_cases hi : b ∈ V i
        · simp only [hi, ↓reduceDIte]
          change sρ i b • (LV i ⟨b, hi⟩).symm (sρ i b • LV i ⟨b, hi⟩ v) = ρ i b • v
          rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, hsρ_sq i b]
        · simp [hi, hρ_zero i b hi]
      dsimp only [Ψ, Φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hstep]
      rw [← Finset.sum_smul, hρ_sum b, one_smul]
    have hΦΨ : ∀ b z, Φ b (Ψ b z) = z := by
      intro b z; apply Subtype.ext; ext ⟨i, a⟩
      have hz := congr_fun z.2 (i, a); rw [← hz, Matrix.mulVec]
      dsimp only [dotProduct, PE]; rw [Fintype.sum_prod_type]
      change (if hi : b ∈ V i then sρ i b * (LV i ⟨b, hi⟩ (Ψ b z)) a else 0) = _
      by_cases hi : b ∈ V i
      · simp only [hi, ↓reduceDIte]
        change sρ i b * (LV i ⟨b, hi⟩ (∑ j : Fin m,
          if hj : b ∈ V j then sρ j b • (LV j ⟨b, hj⟩).symm (fun c => z.1 (j, c)) else 0)) a = _
        rw [map_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : b ∈ V j
        · simp only [hj, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
          have hvec : (fun c => z.1 (j, c)) = ∑ c : Fin r, z.1 (j, c) • Pi.single c (1 : ℝ) := by
            ext c; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hvec, map_sum, map_sum, Finset.sum_apply]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hij : b ∈ V i ∩ V j := ⟨hi, hj⟩
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, gM, hij, ↓reduceDIte]; ring
        · simp [hj, hsρ_zero j b hj]
      · simp [hi, hsρ_zero i b hi]
    let Leqv : (b : B) → E.Fiber b ≃ₗ[ℝ] projFiber (PE b) := fun b =>
      LinearEquiv.ofLinearMap (Φ b) (Ψ b) (LinearMap.ext (hΦΨ b)) (LinearMap.ext (hΨΦ b))
    refine ⟨Leqv, ?_, ?_⟩
    · change @Continuous _ _ E.totalTop
        (TopologicalSpace.induced (fun y : Σ b : B, projFiber (PE b) => (y.1, y.2.1))
          inferInstance) _
      refine continuous_induced_rng.mpr (continuous_prodMk.mpr ⟨E.projContinuous, ?_⟩)
      refine continuous_pi fun ⟨i, a⟩ => ?_
      rw [continuous_iff_continuousAt]; intro x
      by_cases hi : x.1 ∈ V i
      · have hopen : IsOpen { p : Σ b : B, E.Fiber b | p.1 ∈ V i } :=
          (hVopen i).preimage E.projContinuous
        have hsub : ContinuousAt (fun p : { q : Σ b : B, E.Fiber b // q.1 ∈ V i } =>
            sρ i p.1.1 * (LV i ⟨p.1.1, p.2⟩ p.1.2) a) ⟨x, hi⟩ :=
          (((hsρ_c i).comp (E.projContinuous.comp continuous_subtype_val)).mul
            ((continuous_apply a).comp (continuous_snd.comp (hLcont (eT i).1).1))).continuousAt
        rw [ContinuousAt]
        have hnhds : nhds x = Filter.map Subtype.val (nhds (⟨x, hi⟩ : { q // q.1 ∈ V i })) :=
          (hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hi⟩).symm
        rw [hnhds, Filter.tendsto_map'_iff]
        exact hsub.congr (Filter.Eventually.of_forall fun p => by
          change sρ i p.1.1 * (LV i ⟨p.1.1, p.2⟩ p.1.2) a =
            if hp : p.1.1 ∈ V i then sρ i p.1.1 * (LV i ⟨p.1.1, hp⟩ p.1.2) a else 0
          simp [p.2])
      · have hx_not : x.1 ∉ tsupport (sρ i) := fun hm => hi (hsρ_supp i hm)
        have hopen : IsOpen { p : Σ b : B, E.Fiber b | p.1 ∉ tsupport (sρ i) } :=
          (isClosed_tsupport (sρ i)).isOpen_compl.preimage E.projContinuous
        have hev : (fun p : Σ b : B, E.Fiber b => (Leqv p.1 p.2).1 (i, a)) =ᶠ[nhds x]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hopen.mem_nhds hx_not] with p hp
          have hs0 : sρ i p.1 = 0 := image_eq_zero_of_notMem_tsupport hp
          dsimp only [Leqv, LinearEquiv.coe_ofLinearMap, Φ]
          by_cases hpi : p.1 ∈ V i <;> simp [hpi, hs0]
        exact continuousAt_const.congr hev.symm
    · let _ : TopologicalSpace (Σ b : B, (projBundle PE hPE_c hPE_i r hPE_t).Fiber b) := tPE
      have hdom : @Continuous _ _ tPE _ (fun y : Σ b : B, projFiber (PE b) => (y.1, y.2.1)) :=
        continuous_induced_dom
      rw [continuous_iff_continuousAt]; intro y
      have hy_cov := hVcov (Set.mem_univ y.1); simp only [Set.mem_iUnion] at hy_cov
      obtain ⟨j₀, hj₀⟩ := hy_cov
      let chartFn : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ } → V j₀ × (Fin r → ℝ) :=
        fun w => (⟨w.1.1, w.2⟩, fun a : Fin r => ∑ i : Fin m, ∑ c : Fin r,
          (sρ i w.1.1 * gM j₀ i w.1.1 a c) * w.1.2.1 (i, c))
      have hf1 : ∀ (a c : Fin r) (i : Fin m), Continuous (fun b : V j₀ =>
          sρ i b.1 * gM j₀ i b.1 a c) := fun a c i => by
        rw [continuous_iff_continuousAt]; intro b
        by_cases hi : b.1 ∈ V i
        · have hopen : IsOpen { x : V j₀ | x.1 ∈ V i } :=
            (hVopen i).preimage continuous_subtype_val
          have hnhds : Filter.Tendsto Subtype.val (nhds b) (nhdsWithin b.1 (V j₀ ∩ V i)) := by
            rw [nhdsWithin]
            refine Filter.tendsto_inf.mpr ⟨continuous_subtype_val.continuousAt, ?_⟩
            rw [Filter.tendsto_principal]
            filter_upwards [hopen.mem_nhds hi] with x hx; exact ⟨x.2, hx⟩
          exact ((hsρ_c i).comp continuous_subtype_val).continuousAt.mul
            (Filter.Tendsto.comp (hgM_cont j₀ i a c b.1 ⟨b.2, hi⟩) hnhds)
        · have hb_not : b.1 ∉ tsupport (sρ i) := fun hm => hi (hsρ_supp i hm)
          have hopen : IsOpen { x : V j₀ | x.1 ∉ tsupport (sρ i) } :=
            (isClosed_tsupport (sρ i)).isOpen_compl.preimage continuous_subtype_val
          have hev : (fun x : V j₀ => sρ i x.1 * gM j₀ i x.1 a c) =ᶠ[nhds b] (fun _ => 0) := by
            filter_upwards [hopen.mem_nhds hb_not] with x hx
            rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
          exact continuousAt_const.congr hev.symm
      have hsub_dom : Continuous (fun w : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ } =>
          (w.1.1, w.1.2.1)) := hdom.comp continuous_subtype_val
      have hcont_chart : Continuous chartFn :=
        continuous_prodMk.mpr
          ⟨(continuous_fst.comp hsub_dom).subtype_mk (fun w => w.2),
           continuous_pi fun a => continuous_finsetSum _ fun i _ =>
             continuous_finsetSum _ fun c _ =>
               ((hf1 a c i).comp ((continuous_fst.comp hsub_dom).subtype_mk (fun w => w.2))).mul
                 ((continuous_apply (i, c)).comp (continuous_snd.comp hsub_dom))⟩
      have hcomp := (((hLcont (eT j₀).1).2).comp hcont_chart).continuousAt
        (x := (⟨y, hj₀⟩ : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ }))
      have hopen : IsOpen { q : Σ b : B, projFiber (PE b) | q.1 ∈ V j₀ } :=
        (hVopen j₀).preimage (projBundle PE hPE_c hPE_i r hPE_t).projContinuous
      rw [ContinuousAt]
      have hnhds : nhds y =
          Filter.map Subtype.val
            (nhds (⟨y, hj₀⟩ : { q : Σ b : B, projFiber (PE b) // q.1 ∈ V j₀ })) :=
        (hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hj₀⟩).symm
      rw [hnhds]
      refine Filter.tendsto_map'_iff.mpr (hcomp.congr (Filter.Eventually.of_forall fun w => ?_))
      change (⟨w.1.1, (LV j₀ ⟨w.1.1, w.2⟩).symm (chartFn w).2⟩ : Σ b, E.Fiber b) =
        ⟨w.1.1, Ψ w.1.1 w.1.2⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply (LV j₀ ⟨w.1.1, w.2⟩).injective
      rw [LinearEquiv.apply_symm_apply]; ext a
      change ∑ i : Fin m, _ = (LV j₀ ⟨w.1.1, w.2⟩ (∑ i : Fin m, _)) a
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : w.1.1 ∈ V i
      · simp only [hi, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
        have hvec : (fun c => w.1.2.1 (i, c)) =
            ∑ c : Fin r, w.1.2.1 (i, c) • Pi.single c (1 : ℝ) := by
          ext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hvec, map_sum, map_sum, Finset.sum_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hwi : w.1.1 ∈ V j₀ ∩ V i := ⟨w.2, hi⟩
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, gM, hwi, ↓reduceDIte]; ring
      · simp [hi, hsρ_zero i w.1.1 hi]
  -- Reindex Fin m × Fin r ≃ Fin (m * r)
  let eFin : Fin m × Fin r ≃ Fin (m * r) := finProdFinEquiv
  let PFin : B → Matrix (Fin (m * r)) (Fin (m * r)) ℝ :=
    fun b i j => PE b (eFin.symm i) (eFin.symm j)
  have hPFin_c : Continuous PFin :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (eFin.symm j)).comp ((continuous_apply (eFin.symm i)).comp hPE_c)
  have hPFin_i : ∀ b, PFin b * PFin b = PFin b := fun b => by
    ext i j; rw [Matrix.mul_apply]; dsimp only [PFin]
    rw [Equiv.sum_comp eFin.symm (fun k => PE b (eFin.symm i) k * PE b k (eFin.symm j))]
    exact congr_fun (congr_fun (hPE_i b) (eFin.symm i)) (eFin.symm j)
  have hPFin_t : ∀ b, (PFin b).trace = (r : ℝ) := fun b => by
    dsimp only [Matrix.trace, Matrix.diag, PFin]
    rw [Equiv.sum_comp eFin.symm (fun k => PE b k k)]
    exact hPE_t b
  have hisoFin : BundleIso (projBundle PE hPE_c hPE_i r hPE_t)
      (projBundle PFin hPFin_c hPFin_i r hPFin_t) := by
    let Uf : B → Matrix (Fin (m * r)) (Fin m × Fin r) ℝ := fun b i p => PE b (eFin.symm i) p
    let Vf : B → Matrix (Fin m × Fin r) (Fin (m * r)) ℝ := fun b p i => PE b p (eFin.symm i)
    refine bundleIso_projBundle Uf Vf
      (continuous_pi fun i => continuous_pi fun p =>
        (continuous_apply p).comp ((continuous_apply (eFin.symm i)).comp hPE_c))
      (continuous_pi fun p => continuous_pi fun i =>
        (continuous_apply (eFin.symm i)).comp ((continuous_apply p).comp hPE_c))
      ?_ ?_ ?_ ?_
    · intro b; ext i j; rw [Matrix.mul_apply]; exact congr_fun (congr_fun (hPE_i b) _) _
    · intro b; ext p q; rw [Matrix.mul_apply]
      rw [Equiv.sum_comp eFin.symm (fun k => PE b p k * PE b k q)]
      exact congr_fun (congr_fun (hPE_i b) p) q
    · intro b; ext i p; rw [Matrix.mul_apply]
      rw [Equiv.sum_comp eFin.symm (fun k => PE b (eFin.symm i) k * PE b k p)]
      exact congr_fun (congr_fun (hPE_i b) _) _
    · intro b; ext p i; rw [Matrix.mul_apply]; exact congr_fun (congr_fun (hPE_i b) _) _
  exact ⟨m * r, PFin, hPFin_c, hPFin_i, hPFin_t, bundleIso_trans hisoPE hisoFin⟩

/-- Projection-bundle objects indexed by `Fin N` (in `Type 0`). -/
structure ProjObj (B : Type) [TopologicalSpace B] : Type where
  N : ℕ
  r : ℕ
  P : B → Matrix (Fin N) (Fin N) ℝ
  hPc : Continuous P
  hPi : ∀ b, P b * P b = P b
  hPt : ∀ b, (P b).trace = (r : ℝ)

def ProjObj.toBundle {B : Type} [TopologicalSpace B] (X : ProjObj B) : RealVectorBundle B :=
  projBundle X.P X.hPc X.hPi X.r X.hPt

lemma bundleIso_reindex {B : Type} [TopologicalSpace B]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : B → Matrix α α ℝ) (hPc : Continuous P) (hPi : ∀ b, P b * P b = P b)
    (r : ℕ) (hPt : ∀ b, (P b).trace = (r : ℝ)) :
    let Q : B → Matrix β β ℝ := fun b i j => P b (e.symm i) (e.symm j)
    ∃ (hQc : Continuous Q) (hQi : ∀ b, Q b * Q b = Q b) (hQt : ∀ b, (Q b).trace = (r : ℝ)),
      BundleIso (projBundle P hPc hPi r hPt) (projBundle Q hQc hQi r hQt) := by
  intro Q
  have hQc : Continuous Q := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hPc)
  have hQi : ∀ b, Q b * Q b = Q b := fun b => by
    ext i j; rw [Matrix.mul_apply]; dsimp only [Q]
    rw [Equiv.sum_comp e.symm (fun k => P b (e.symm i) k * P b k (e.symm j))]
    exact congr_fun (congr_fun (hPi b) _) _
  have hQt : ∀ b, (Q b).trace = (r : ℝ) := fun b => by
    change ∑ i : β, P b (e.symm i) (e.symm i) = (r : ℝ)
    rw [Equiv.sum_comp e.symm (fun k => P b k k)]; exact hPt b
  let Uf : B → Matrix β α ℝ := fun b i a => P b (e.symm i) a
  let Vf : B → Matrix α β ℝ := fun b a i => P b a (e.symm i)
  refine ⟨hQc, hQi, hQt, ?_⟩
  refine bundleIso_projBundle Uf Vf
    (continuous_pi fun i => continuous_pi fun a =>
      (continuous_apply a).comp ((continuous_apply (e.symm i)).comp hPc))
    (continuous_pi fun a => continuous_pi fun i =>
      (continuous_apply (e.symm i)).comp ((continuous_apply a).comp hPc))
    (fun b => by ext i j; rw [Matrix.mul_apply]; exact congr_fun (congr_fun (hPi b) _) _)
    (fun b => by ext a1 a2; rw [Matrix.mul_apply]; dsimp only [Uf, Vf]
                 rw [Equiv.sum_comp e.symm (fun k => P b a1 k * P b k a2)]
                 exact congr_fun (congr_fun (hPi b) a1) a2)
    (fun b => by ext i a; rw [Matrix.mul_apply]; dsimp only [Q, Uf]
                 rw [Equiv.sum_comp e.symm (fun k => P b (e.symm i) k * P b k a)]
                 exact congr_fun (congr_fun (hPi b) _) _)
    (fun b => by ext a i; rw [Matrix.mul_apply]; exact congr_fun (congr_fun (hPi b) _) _)

def ProjObj.zero (B : Type) [TopologicalSpace B] : ProjObj B where
  N := 0
  r := 0
  P := fun _ => 0
  hPc := continuous_const
  hPi := fun _ => by ext i; exact Fin.elim0 i
  hPt := fun _ => by simp [Matrix.trace]

def ProjObj.add {B : Type} [TopologicalSpace B] (X Y : ProjObj B) : ProjObj B where
  N := X.N + Y.N
  r := X.r + Y.r
  P := fun b i j => Matrix.fromBlocks (X.P b) 0 0 (Y.P b)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  hPc := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply _).comp ((continuous_apply _).comp X.hPc)
    · exact continuous_const
    · exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply _).comp ((continuous_apply _).comp Y.hPc)
  hPi := fun b => by
    let Q : Matrix (Fin (X.N + Y.N)) (Fin (X.N + Y.N)) ℝ := fun i j =>
      Matrix.fromBlocks (X.P b) 0 0 (Y.P b) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    change Q * Q = Q
    ext i j; rw [Matrix.mul_apply]; dsimp only [Q]
    rw [Equiv.sum_comp finSumFinEquiv.symm
      (fun k => Matrix.fromBlocks (X.P b) 0 0 (Y.P b) (finSumFinEquiv.symm i) k *
                Matrix.fromBlocks (X.P b) 0 0 (Y.P b) k (finSumFinEquiv.symm j))]
    have hm : Matrix.fromBlocks (X.P b) 0 0 (Y.P b) * Matrix.fromBlocks (X.P b) 0 0 (Y.P b) =
        Matrix.fromBlocks (X.P b) 0 0 (Y.P b) := by
      simp [Matrix.fromBlocks_multiply, X.hPi b, Y.hPi b]
    exact congr_fun (congr_fun hm _) _
  hPt := fun b => by
    change ∑ i : Fin (X.N + Y.N),
      Matrix.fromBlocks (X.P b) 0 0 (Y.P b) (finSumFinEquiv.symm i) (finSumFinEquiv.symm i) =
      ((X.r + Y.r : ℕ) : ℝ)
    rw [Equiv.sum_comp finSumFinEquiv.symm
      (fun k => Matrix.fromBlocks (X.P b) 0 0 (Y.P b) k k)]
    have hx := X.hPt b; have hy := Y.hPt b
    simp only [Matrix.trace, Matrix.diag_apply] at hx hy
    simp [Matrix.fromBlocks, Fintype.sum_sum_type, hx, hy]

lemma continuous_sigma_prod_map {B : Type} {F1 F2 G1 G2 : B → Type}
    {tF1 : TopologicalSpace (Σ b, F1 b)} {tF2 : TopologicalSpace (Σ b, F2 b)}
    {tG1 : TopologicalSpace (Σ b, G1 b)} {tG2 : TopologicalSpace (Σ b, G2 b)}
    (φ1 : ∀ b, F1 b → G1 b) (φ2 : ∀ b, F2 b → G2 b)
    (h1 : @Continuous _ _ tF1 tG1 (fun x => ⟨x.1, φ1 x.1 x.2⟩))
    (h2 : @Continuous _ _ tF2 tG2 (fun x => ⟨x.1, φ2 x.1 x.2⟩)) :
    @Continuous (Σ b, F1 b × F2 b) (Σ b, G1 b × G2 b)
      (TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) tF1 ⊓
       TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) tF2)
      (TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) tG1 ⊓
       TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) tG2)
      (fun x => ⟨x.1, (φ1 x.1 x.2.1, φ2 x.1 x.2.2)⟩) := by
  let tF : TopologicalSpace (Σ b, F1 b × F2 b) :=
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) tF1 ⊓
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) tF2
  let _ : TopologicalSpace (Σ b, F1 b × F2 b) := tF
  refine continuous_inf_rng.mpr ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
  · exact @Continuous.comp _ _ _ tF tF1 tG1 _ _ h1
      ((@continuous_def _ _ tF tF1 _).mpr fun s hs => (inf_le_left : tF ≤ _) _ ⟨s, hs, rfl⟩)
  · exact @Continuous.comp _ _ _ tF tF2 tG2 _ _ h2
      ((@continuous_def _ _ tF tF2 _).mpr fun s hs => (inf_le_right : tF ≤ _) _ ⟨s, hs, rfl⟩)

lemma isDirectSum_projObj_add {B : Type} [TopologicalSpace B] (X Y : ProjObj B) :
    IsDirectSum X.toBundle Y.toBundle (X.add Y).toBundle := by
  let P1 : B → Matrix (Fin X.N ⊕ Fin Y.N) (Fin X.N ⊕ Fin Y.N) ℝ :=
    fun b => Matrix.fromBlocks (X.P b) 0 0 0
  let P2 : B → Matrix (Fin X.N ⊕ Fin Y.N) (Fin X.N ⊕ Fin Y.N) ℝ :=
    fun b => Matrix.fromBlocks 0 0 0 (Y.P b)
  have hP1c : Continuous P1 := continuous_pi fun i => continuous_pi fun j => by
    cases i <;> cases j
    · simp only [P1, Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply _).comp ((continuous_apply _).comp X.hPc)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hP2c : Continuous P2 := continuous_pi fun i => continuous_pi fun j => by
    cases i <;> cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · simp only [P2, Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply _).comp ((continuous_apply _).comp Y.hPc)
  have hP1i : ∀ b, P1 b * P1 b = P1 b := fun b => by
    simp [P1, Matrix.fromBlocks_multiply, X.hPi b]
  have hP2i : ∀ b, P2 b * P2 b = P2 b := fun b => by
    simp [P2, Matrix.fromBlocks_multiply, Y.hPi b]
  have hP1t : ∀ b, (P1 b).trace = (X.r : ℝ) := fun b => by
    have hx := X.hPt b; simp only [Matrix.trace, Matrix.diag_apply] at hx
    simp [P1, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type, hx]
  have hP2t : ∀ b, (P2 b).trace = (Y.r : ℝ) := fun b => by
    have hy := Y.hPt b; simp only [Matrix.trace, Matrix.diag_apply] at hy
    simp [P2, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type, hy]
  have hds := isDirectSum_projBundle_add (P := P1) (hPc := hP1c) (hPi := hP1i) (r := X.r)
    (hPt := hP1t) (Q := P2) (hQc := hP2c) (hQi := hP2i) (s := Y.r) (hQt := hP2t)
    (fun b => by simp [P1, P2, Matrix.fromBlocks_multiply])
    (fun b => by simp [P1, P2, Matrix.fromBlocks_multiply])
    (hP1c.add hP2c)
    (fun b => by simp [P1, P2, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, X.hPi b, Y.hPi b])
    (fun b => by rw [Matrix.trace_add, hP1t b, hP2t b]; push_cast; rfl)
  have hiso1 : BundleIso X.toBundle (projBundle P1 hP1c hP1i X.r hP1t) := by
    let U1 : B → Matrix (Fin X.N ⊕ Fin Y.N) (Fin X.N) ℝ :=
      fun b i j => match i with | Sum.inl a => X.P b a j | Sum.inr _ => 0
    let V1 : B → Matrix (Fin X.N) (Fin X.N ⊕ Fin Y.N) ℝ :=
      fun b j i => match i with | Sum.inl a => X.P b j a | Sum.inr _ => 0
    refine bundleIso_projBundle U1 V1
      (continuous_pi fun i => continuous_pi fun j => by
        cases i
        · exact (continuous_apply j).comp ((continuous_apply _).comp X.hPc)
        · exact continuous_const)
      (continuous_pi fun j => continuous_pi fun i => by
        cases i
        · exact (continuous_apply _).comp ((continuous_apply j).comp X.hPc)
        · exact continuous_const)
      (fun b => by
        ext i1 i2; rw [Matrix.mul_apply]; dsimp only [U1, V1]
        cases i1 <;> cases i2
        · simp only [P1, Matrix.fromBlocks_apply₁₁]; exact congr_fun (congr_fun (X.hPi b) _) _
        · simp [P1]
        · simp [P1]
        · simp [P1])
      (fun b => by
        ext j1 j2; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [U1, V1]; simp
        exact congr_fun (congr_fun (X.hPi b) j1) j2)
      (fun b => by
        ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [U1]; cases i
        · simp [P1, Matrix.fromBlocks_apply₁₁]; exact congr_fun (congr_fun (X.hPi b) _) j
        · simp [P1])
      (fun b => by
        ext j i; rw [Matrix.mul_apply]; dsimp only [V1]; cases i
        · exact congr_fun (congr_fun (X.hPi b) j) _
        · simp)
  have hiso2 : BundleIso Y.toBundle (projBundle P2 hP2c hP2i Y.r hP2t) := by
    let U2 : B → Matrix (Fin X.N ⊕ Fin Y.N) (Fin Y.N) ℝ :=
      fun b i j => match i with | Sum.inl _ => 0 | Sum.inr a => Y.P b a j
    let V2 : B → Matrix (Fin Y.N) (Fin X.N ⊕ Fin Y.N) ℝ :=
      fun b j i => match i with | Sum.inl _ => 0 | Sum.inr a => Y.P b j a
    refine bundleIso_projBundle U2 V2
      (continuous_pi fun i => continuous_pi fun j => by
        cases i
        · exact continuous_const
        · exact (continuous_apply j).comp ((continuous_apply _).comp Y.hPc))
      (continuous_pi fun j => continuous_pi fun i => by
        cases i
        · exact continuous_const
        · exact (continuous_apply _).comp ((continuous_apply j).comp Y.hPc))
      (fun b => by
        ext i1 i2; rw [Matrix.mul_apply]; dsimp only [U2, V2]
        cases i1 <;> cases i2
        · simp [P2]
        · simp [P2]
        · simp [P2]
        · simp only [P2, Matrix.fromBlocks_apply₂₂]; exact congr_fun (congr_fun (Y.hPi b) _) _)
      (fun b => by
        ext j1 j2; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [U2, V2]; simp
        exact congr_fun (congr_fun (Y.hPi b) j1) j2)
      (fun b => by
        ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [U2]; cases i
        · simp [P2]
        · simp [P2, Matrix.fromBlocks_apply₂₂]; exact congr_fun (congr_fun (Y.hPi b) _) j)
      (fun b => by
        ext j i; rw [Matrix.mul_apply]; dsimp only [V2]; cases i
        · simp
        · exact congr_fun (congr_fun (Y.hPi b) j) _)
  have hisoS : BundleIso (projBundle (fun b => P1 b + P2 b) (hP1c.add hP2c)
      (fun b => by
        simp [P1, P2, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, X.hPi b, Y.hPi b])
      (X.r + Y.r) (fun b => by rw [Matrix.trace_add, hP1t b, hP2t b]; push_cast; rfl))
      (X.add Y).toBundle := by
    have hEq : ∀ b, P1 b + P2 b = Matrix.fromBlocks (X.P b) 0 0 (Y.P b) := fun b => by
      simp [P1, P2, Matrix.fromBlocks_add]
    obtain ⟨hQc, hQi, hQt, hr⟩ := bundleIso_reindex finSumFinEquiv (fun b => P1 b + P2 b)
      (hP1c.add hP2c) _ (X.r + Y.r) _
    refine bundleIso_trans hr ?_
    have h1 : ∀ b, (fun i j => (P1 b + P2 b) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
        (X.add Y).P b := fun b => by rw [hEq b]; rfl
    refine bundleIso_projBundle (X.add Y).P (X.add Y).P (X.add Y).hPc (X.add Y).hPc
      (fun b => (X.add Y).hPi b)
      (fun b => by rw [h1 b]; exact (X.add Y).hPi b)
      (fun b => (X.add Y).hPi b)
      (fun b => by rw [h1 b]; exact (X.add Y).hPi b)
  -- Transport IsDirectSum along BundleIso on all 3 bundles!
  dsimp only [BundleIso, IsDirectSum] at hiso1 hiso2 hisoS hds ⊢
  obtain ⟨L1, h1f, h1b⟩ := hiso1
  obtain ⟨L2, h2f, h2b⟩ := hiso2
  obtain ⟨LS, hSf, hSb⟩ := hisoS
  obtain ⟨LD, hDf, hDb⟩ := hds
  let _ := X.toBundle.addCommGroup; let _ := X.toBundle.module
  let _ := Y.toBundle.addCommGroup; let _ := Y.toBundle.module
  let _ := (X.add Y).toBundle.addCommGroup; let _ := (X.add Y).toBundle.module
  let B1 := projBundle P1 hP1c hP1i X.r hP1t
  let B2 := projBundle P2 hP2c hP2i Y.r hP2t
  let BS := projBundle (fun b => P1 b + P2 b) (hP1c.add hP2c)
    (fun b => by simp [P1, P2, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, X.hPi b, Y.hPi b])
    (X.r + Y.r) (fun b => by rw [Matrix.trace_add, hP1t b, hP2t b]; push_cast; rfl)
  let _ := B1.addCommGroup; let _ := B1.module
  let _ := B2.addCommGroup; let _ := B2.module
  let _ := BS.addCommGroup; let _ := BS.module
  let tXY : TopologicalSpace (Σ b : B, X.toBundle.Fiber b × Y.toBundle.Fiber b) :=
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) X.toBundle.totalTop ⊓
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) Y.toBundle.totalTop
  let tP12 : TopologicalSpace (Σ b : B, B1.Fiber b × B2.Fiber b) :=
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) B1.totalTop ⊓
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) B2.totalTop
  refine ⟨fun b => (L1 b).prodCongr (L2 b) |>.trans (LD b) |>.trans (LS b), ?_, ?_⟩
  · have hprod_f := continuous_sigma_prod_map
      (tF1 := X.toBundle.totalTop) (tF2 := Y.toBundle.totalTop)
      (tG1 := B1.totalTop) (tG2 := B2.totalTop) (fun b => L1 b) (fun b => L2 b) h1f h2f
    exact @Continuous.comp _ _ _ tXY BS.totalTop (X.add Y).toBundle.totalTop _ _ hSf
      (@Continuous.comp _ _ _ tXY tP12 BS.totalTop _ _ hDf hprod_f)
  · have hprod_b := continuous_sigma_prod_map (tF1 := B1.totalTop) (tF2 := B2.totalTop)
      (tG1 := X.toBundle.totalTop) (tG2 := Y.toBundle.totalTop)
      (fun b => (L1 b).symm) (fun b => (L2 b).symm) h1b h2b
    exact @Continuous.comp _ _ _ (X.add Y).toBundle.totalTop tP12 tXY _ _ hprod_b
      (@Continuous.comp _ _ _ (X.add Y).toBundle.totalTop BS.totalTop tP12 _ _ hDb hSb)

lemma isDirectSum_unique_iso {B : Type} [TopologicalSpace B]
    {E1 E2 F1 F2 S1 S2 : RealVectorBundle B}
    (h1 : BundleIso E1 F1) (h2 : BundleIso E2 F2)
    (hS1 : IsDirectSum E1 E2 S1) (hS2 : IsDirectSum F1 F2 S2) :
    BundleIso S1 S2 := by
  dsimp only [BundleIso, IsDirectSum] at h1 h2 hS1 hS2 ⊢
  obtain ⟨L1, h1f, h1b⟩ := h1
  obtain ⟨L2, h2f, h2b⟩ := h2
  obtain ⟨D1, hD1f, hD1b⟩ := hS1
  obtain ⟨D2, hD2f, hD2b⟩ := hS2
  let _ := E1.addCommGroup; let _ := E1.module
  let _ := E2.addCommGroup; let _ := E2.module
  let _ := F1.addCommGroup; let _ := F1.module
  let _ := F2.addCommGroup; let _ := F2.module
  let _ := S1.addCommGroup; let _ := S1.module
  let _ := S2.addCommGroup; let _ := S2.module
  let tE : TopologicalSpace (Σ b : B, E1.Fiber b × E2.Fiber b) :=
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) E1.totalTop ⊓
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) E2.totalTop
  let tF : TopologicalSpace (Σ b : B, F1.Fiber b × F2.Fiber b) :=
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.1⟩) F1.totalTop ⊓
    TopologicalSpace.induced (fun x => ⟨x.1, x.2.2⟩) F2.totalTop
  refine ⟨fun b => (D1 b).symm.trans ((L1 b).prodCongr (L2 b)) |>.trans (D2 b), ?_, ?_⟩
  · have hpf := continuous_sigma_prod_map (tF1 := E1.totalTop) (tF2 := E2.totalTop)
      (tG1 := F1.totalTop) (tG2 := F2.totalTop) (fun b => L1 b) (fun b => L2 b) h1f h2f
    exact @Continuous.comp _ _ _ S1.totalTop tF S2.totalTop _ _ hD2f
      (@Continuous.comp _ _ _ S1.totalTop tE tF _ _ hpf hD1b)
  · have hpb := continuous_sigma_prod_map (tF1 := F1.totalTop) (tF2 := F2.totalTop)
      (tG1 := E1.totalTop) (tG2 := E2.totalTop)
      (fun b => (L1 b).symm) (fun b => (L2 b).symm) h1b h2b
    exact @Continuous.comp _ _ _ S2.totalTop tE S1.totalTop _ _ hD1f
      (@Continuous.comp _ _ _ S2.totalTop tF tE _ _ hpb hD2b)

lemma bundleIso_projObj_of_equiv {B : Type} [TopologicalSpace B]
    (X Y : ProjObj B) (e : Fin X.N ≃ Fin Y.N)
    (hP : ∀ b i j, X.P b i j = Y.P b (e i) (e j)) :
    BundleIso X.toBundle Y.toBundle := by
  obtain ⟨hQc, hQi, hQt, hr⟩ := bundleIso_reindex e X.P X.hPc X.hPi X.r X.hPt
  refine bundleIso_trans hr ?_
  have hEq : ∀ b, (fun i j => X.P b (e.symm i) (e.symm j)) = Y.P b := fun b => by
    ext i j
    rw [hP b (e.symm i) (e.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact bundleIso_projBundle Y.P Y.P Y.hPc Y.hPc Y.hPi
    (fun b => by rw [hEq b]; exact Y.hPi b) Y.hPi
    (fun b => by rw [hEq b]; exact Y.hPi b)

def projObjSetoid (B : Type) [TopologicalSpace B] : Setoid (ProjObj B) where
  r X Y := BundleIso X.toBundle Y.toBundle
  iseqv := ⟨fun X => bundleIso_refl X.toBundle,
    fun h => bundleIso_symm h, fun h1 h2 => bundleIso_trans h1 h2⟩

abbrev ProjMonoid (B : Type) [TopologicalSpace B] : Type := Quotient (projObjSetoid B)

instance instZeroProjMonoid (B : Type) [TopologicalSpace B] : Zero (ProjMonoid B) :=
  ⟨Quotient.mk (projObjSetoid B) (ProjObj.zero B)⟩

instance instAddProjMonoid (B : Type) [TopologicalSpace B] : Add (ProjMonoid B) :=
  ⟨Quotient.map₂ ProjObj.add fun X1 X2 hX Y1 Y2 hY =>
    isDirectSum_unique_iso hX hY (isDirectSum_projObj_add X1 Y1) (isDirectSum_projObj_add X2 Y2)⟩

instance instAddCommMonoidProjMonoid (B : Type) [TopologicalSpace B] :
    AddCommMonoid (ProjMonoid B) where
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun X Y Z =>
    @Quotient.sound _ (projObjSetoid B) ((X.add Y).add Z) (X.add (Y.add Z)) (by
      let eAssoc : (Fin X.N ⊕ Fin Y.N) ⊕ Fin Z.N ≃ Fin X.N ⊕ (Fin Y.N ⊕ Fin Z.N) :=
        Equiv.sumAssoc _ _ _
      let eL : (Fin X.N ⊕ Fin Y.N) ⊕ Fin Z.N ≃ Fin (X.N + Y.N + Z.N) :=
        (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
      let eR : Fin X.N ⊕ (Fin Y.N ⊕ Fin Z.N) ≃ Fin (X.N + (Y.N + Z.N)) :=
        ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
      let e : Fin (X.N + Y.N + Z.N) ≃ Fin (X.N + (Y.N + Z.N)) :=
        (eL.symm.trans eAssoc).trans eR
      refine bundleIso_projObj_of_equiv ((X.add Y).add Z) (X.add (Y.add Z)) e fun b i j => ?_
      have h1 : ∀ k : Fin (X.N + Y.N + Z.N), eR.symm (e k) = eAssoc (eL.symm k) := fun k => by
        dsimp only [e]; simp
      let PXY : Matrix (Fin (X.N + Y.N)) (Fin (X.N + Y.N)) ℝ := (X.add Y).P b
      let PYZ : Matrix (Fin (Y.N + Z.N)) (Fin (Y.N + Z.N)) ℝ := (Y.add Z).P b
      have hPXY : ∀ p q : Fin (X.N + Y.N), PXY p q =
          Matrix.fromBlocks (X.P b) 0 0 (Y.P b) (finSumFinEquiv.symm p) (finSumFinEquiv.symm q) :=
        fun _ _ => rfl
      have hPYZ : ∀ p q : Fin (Y.N + Z.N), PYZ p q =
          Matrix.fromBlocks (Y.P b) 0 0 (Z.P b) (finSumFinEquiv.symm p) (finSumFinEquiv.symm q) :=
        fun _ _ => rfl
      have hPXYZ_L : ∀ x y : Fin (X.N + Y.N + Z.N), ((X.add Y).add Z).P b x y =
          Matrix.fromBlocks PXY 0 0 (Z.P b) (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) :=
        fun _ _ => rfl
      have hPXYZ_R : ∀ x y : Fin (X.N + (Y.N + Z.N)), (X.add (Y.add Z)).P b x y =
          Matrix.fromBlocks (X.P b) 0 0 PYZ (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) :=
        fun _ _ => rfl
      have hEL : ∀ z : Fin (X.N + Y.N + Z.N), eL.symm z =
          match finSumFinEquiv.symm z with
          | Sum.inl p => Sum.inl (finSumFinEquiv.symm p)
          | Sum.inr q => Sum.inr q := fun z => by
        dsimp only [eL]; rw [Equiv.symm_trans_apply]
        cases finSumFinEquiv.symm z <;> simp
      have hER : ∀ z : Fin (X.N + (Y.N + Z.N)), eR.symm z =
          match finSumFinEquiv.symm z with
          | Sum.inl p => Sum.inl p
          | Sum.inr q => Sum.inr (finSumFinEquiv.symm q) := fun z => by
        dsimp only [eR]; rw [Equiv.symm_trans_apply]
        cases finSumFinEquiv.symm z <;> simp
      have hL : ∀ x y : Fin (X.N + Y.N + Z.N),
          ((X.add Y).add Z).P b x y =
          match eL.symm x, eL.symm y with
          | Sum.inl (Sum.inl a), Sum.inl (Sum.inl c) => X.P b a c
          | Sum.inl (Sum.inr a), Sum.inl (Sum.inr c) => Y.P b a c
          | Sum.inr a, Sum.inr c => Z.P b a c
          | _, _ => 0 := fun x y => by
        rw [hPXYZ_L x y, hEL x, hEL y]
        cases finSumFinEquiv.symm x with
        | inl p =>
          cases finSumFinEquiv.symm y with
          | inl q =>
            rw [Matrix.fromBlocks_apply₁₁, hPXY p q]
            dsimp only
            cases finSumFinEquiv.symm p <;> cases finSumFinEquiv.symm q <;> rfl
          | inr q =>
            rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            dsimp only
            cases finSumFinEquiv.symm p <;> rfl
        | inr p =>
          cases finSumFinEquiv.symm y with
          | inl q =>
            rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          | inr q =>
            rw [Matrix.fromBlocks_apply₂₂]
      have hR : ∀ x y : Fin (X.N + (Y.N + Z.N)),
          (X.add (Y.add Z)).P b x y =
          match eR.symm x, eR.symm y with
          | Sum.inl a, Sum.inl c => X.P b a c
          | Sum.inr (Sum.inl a), Sum.inr (Sum.inl c) => Y.P b a c
          | Sum.inr (Sum.inr a), Sum.inr (Sum.inr c) => Z.P b a c
          | _, _ => 0 := fun x y => by
        rw [hPXYZ_R x y, hER x, hER y]
        cases finSumFinEquiv.symm x with
        | inl p =>
          cases finSumFinEquiv.symm y with
          | inl q =>
            rw [Matrix.fromBlocks_apply₁₁]
          | inr q =>
            rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        | inr p =>
          cases finSumFinEquiv.symm y with
          | inl q =>
            rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            dsimp only
            cases finSumFinEquiv.symm p <;> rfl
          | inr q =>
            rw [Matrix.fromBlocks_apply₂₂, hPYZ p q]
            dsimp only
            cases finSumFinEquiv.symm p <;> cases finSumFinEquiv.symm q <;> rfl
      let i' : Fin (X.N + Y.N + Z.N) := i
      let j' : Fin (X.N + Y.N + Z.N) := j
      change ((X.add Y).add Z).P b i' j' = (X.add (Y.add Z)).P b (e i') (e j')
      rw [hL i' j', hR (e i') (e j'), h1 i', h1 j']
      rcases eL.symm i' with (a | a) | a <;> rcases eL.symm j' with (c | c) | c <;> rfl)
  zero_add := fun a => Quotient.inductionOn a fun X =>
    @Quotient.sound _ (projObjSetoid B) ((ProjObj.zero B).add X) X (by
      let e : Fin (0 + X.N) ≃ Fin X.N := finCongr (Nat.zero_add X.N)
      refine bundleIso_projObj_of_equiv ((ProjObj.zero B).add X) X e fun b i j => ?_
      dsimp only [ProjObj.add, ProjObj.zero]
      have h1 : ∀ k : Fin (0 + X.N), finSumFinEquiv.symm k = Sum.inr (e k) := fun k => by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        apply Fin.ext; simp [e]
      rw [h1 i, h1 j]; rfl)
  add_zero := fun a => Quotient.inductionOn a fun X =>
    @Quotient.sound _ (projObjSetoid B) (X.add (ProjObj.zero B)) X (by
      let e : Fin (X.N + 0) ≃ Fin X.N := finCongr (Nat.add_zero X.N)
      refine bundleIso_projObj_of_equiv (X.add (ProjObj.zero B)) X e fun b i j => ?_
      dsimp only [ProjObj.add, ProjObj.zero]
      have h1 : ∀ k : Fin (X.N + 0), finSumFinEquiv.symm k = Sum.inl (e k) := fun k => by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
        apply Fin.ext; simp [e]
      rw [h1 i, h1 j]; rfl)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun X Y =>
    @Quotient.sound _ (projObjSetoid B) (X.add Y) (Y.add X) (by
      let e : Fin (X.N + Y.N) ≃ Fin (Y.N + X.N) :=
        (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans finSumFinEquiv
      refine bundleIso_projObj_of_equiv (X.add Y) (Y.add X) e fun b i j => ?_
      have he : ∀ k : Fin (X.N + Y.N), finSumFinEquiv.symm (e k) =
          (Equiv.sumComm (Fin X.N) (Fin Y.N)) (finSumFinEquiv.symm k) := fun k => by
        dsimp only [e]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change Matrix.fromBlocks (X.P b) 0 0 (Y.P b) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
        Matrix.fromBlocks (Y.P b) 0 0 (X.P b)
          (finSumFinEquiv.symm (e i)) (finSumFinEquiv.symm (e j))
      rw [he i, he j]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl)
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

/-- Grothendieck group of an additive commutative monoid `M`. -/
def grothSetoid (M : Type*) [AddCommMonoid M] : Setoid (M × M) where
  r p q := ∃ c : M, p.1 + q.2 + c = q.1 + p.2 + c
  iseqv :=
    ⟨fun _ => ⟨0, rfl⟩,
     fun ⟨c, h⟩ => ⟨c, h.symm⟩,
     fun {p q r} ⟨c1, h1⟩ ⟨c2, h2⟩ => ⟨q.2 + q.1 + c1 + c2, by
       calc p.1 + r.2 + (q.2 + q.1 + c1 + c2)
           = (p.1 + q.2 + c1) + (q.1 + r.2 + c2) := by abel
         _ = (q.1 + p.2 + c1) + (r.1 + q.2 + c2) := by rw [h1, h2]
         _ = r.1 + p.2 + (q.2 + q.1 + c1 + c2) := by abel⟩⟩

abbrev Groth (M : Type*) [AddCommMonoid M] : Type _ := Quotient (grothSetoid M)

instance instZeroGroth (M : Type*) [AddCommMonoid M] : Zero (Groth M) :=
  ⟨Quotient.mk (grothSetoid M) (0, 0)⟩

instance instAddGroth (M : Type*) [AddCommMonoid M] : Add (Groth M) :=
  ⟨Quotient.map₂ (fun p q => (p.1 + q.1, p.2 + q.2)) fun p1 p2 ⟨c1, h1⟩ q1 q2 ⟨c2, h2⟩ =>
    ⟨c1 + c2, by
      calc (p1.1 + q1.1) + (p2.2 + q2.2) + (c1 + c2)
          = (p1.1 + p2.2 + c1) + (q1.1 + q2.2 + c2) := by abel
        _ = (p2.1 + p1.2 + c1) + (q2.1 + q1.2 + c2) := by rw [h1, h2]
        _ = (p2.1 + q2.1) + (p1.2 + q1.2) + (c1 + c2) := by abel⟩⟩

instance instNegGroth (M : Type*) [AddCommMonoid M] : Neg (Groth M) :=
  ⟨Quotient.map (fun p => (p.2, p.1)) fun p q ⟨c, h⟩ => ⟨c, by
    calc p.2 + q.1 + c = q.1 + p.2 + c := by abel
      _ = p.1 + q.2 + c := h.symm
      _ = q.2 + p.1 + c := by abel⟩⟩

instance instAddCommGroupGroth (M : Type*) [AddCommMonoid M] : AddCommGroup (Groth M) where
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r =>
    @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by simp [add_assoc]⟩
  zero_add := fun a => Quotient.inductionOn a fun p =>
    @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by simp⟩
  add_zero := fun a => Quotient.inductionOn a fun p =>
    @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by simp⟩
  add_comm := fun a b => Quotient.inductionOn₂ a b fun p q =>
    @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by abel_nf⟩
  neg_add_cancel := fun a => Quotient.inductionOn a fun p =>
    @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by abel_nf⟩
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

def grothOf {M : Type*} [AddCommMonoid M] : M →+ Groth M where
  toFun m := Quotient.mk (grothSetoid M) (m, 0)
  map_zero' := rfl
  map_add' _ _ := @Quotient.sound _ (grothSetoid M) _ _ ⟨0, by simp⟩

lemma grothOf_eq_iff {M : Type*} [AddCommMonoid M] (a b : M) :
    grothOf a = grothOf b ↔ ∃ c : M, a + c = b + c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := @Quotient.exact _ (grothSetoid M) _ _ h
    exact ⟨c, by simpa using hc⟩
  · rintro ⟨c, hc⟩
    exact @Quotient.sound _ (grothSetoid M) _ _ ⟨c, by simpa using hc⟩

private noncomputable def koToObj {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (E : RealVectorBundle B) : ProjObj B :=
  ⟨(exists_projBundle_iso E).choose, E.rank,
   (exists_projBundle_iso E).choose_spec.choose,
   (exists_projBundle_iso E).choose_spec.choose_spec.choose,
   (exists_projBundle_iso E).choose_spec.choose_spec.choose_spec.choose,
   (exists_projBundle_iso E).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩

private lemma koToObj_iso {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (E : RealVectorBundle B) : BundleIso E (koToObj E).toBundle :=
  (exists_projBundle_iso E).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private noncomputable abbrev koFreeMap
    {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    FreeAbelianGroup (RealVectorBundle B) →+ Groth (ProjMonoid B) :=
  FreeAbelianGroup.lift fun E => grothOf (Quotient.mk (projObjSetoid B) (koToObj E))

private lemma koFreeMap_ker {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    KOKernel B ≤ (koFreeMap (B := B)).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker]
  refine AddSubgroup.closure_induction ?_ (by show koFreeMap 0 = 0; exact map_zero koFreeMap)
    (fun a b _ _ h1 h2 => by
      show koFreeMap (a + b) = 0; rw [map_add, h1, h2, add_zero])
    (fun a _ h1 => by show koFreeMap (-a) = 0; rw [map_neg, h1, neg_zero]) hx
  rintro y (⟨E, F, hiso, rfl⟩ | ⟨E, F, S, hds, rfl⟩)
  · show koFreeMap (FreeAbelianGroup.of E - FreeAbelianGroup.of F) = 0
    simp [koFreeMap]
    have hEF : Quotient.mk (projObjSetoid B) (koToObj E) =
        Quotient.mk (projObjSetoid B) (koToObj F) :=
      @Quotient.sound _ (projObjSetoid B) _ _ (bundleIso_trans (bundleIso_symm (koToObj_iso E))
        (bundleIso_trans hiso (koToObj_iso F)))
    rw [hEF, sub_self]
  · show koFreeMap (FreeAbelianGroup.of S - FreeAbelianGroup.of E - FreeAbelianGroup.of F) = 0
    simp [koFreeMap]
    have hS : Quotient.mk (projObjSetoid B) (koToObj S) =
        Quotient.mk (projObjSetoid B) (koToObj E) + Quotient.mk (projObjSetoid B) (koToObj F) := by
      change Quotient.mk (projObjSetoid B) (koToObj S) =
        Quotient.mk (projObjSetoid B) ((koToObj E).add (koToObj F))
      exact @Quotient.sound _ (projObjSetoid B) _ _
        (bundleIso_trans (bundleIso_symm (koToObj_iso S))
          (isDirectSum_unique_iso (koToObj_iso E) (koToObj_iso F) hds
            (isDirectSum_projObj_add (koToObj E) (koToObj F))))
    rw [hS, map_add]; abel

/-- Canonical additive homomorphism `KO(B) →+ Groth (ProjMonoid B)` for compact Hausdorff `B`. -/
noncomputable def koToGroth {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    KO B →+ Groth (ProjMonoid B) :=
  QuotientAddGroup.lift (KOKernel B) koFreeMap koFreeMap_ker

lemma koToGroth_classOf {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (X : ProjObj B) :
    koToGroth (classOf X.toBundle) = grothOf (Quotient.mk (projObjSetoid B) X) := by
  dsimp only [koToGroth, koFreeMap, classOf]
  simp only [QuotientAddGroup.lift_mk]
  have hlift : ∀ (f : RealVectorBundle B → Groth (ProjMonoid B)) (E : RealVectorBundle B),
      FreeAbelianGroup.lift f (FreeAbelianGroup.of E) = f E := fun _ _ => by simp
  rw [hlift]
  congr 1
  let h := exists_projBundle_iso X.toBundle
  let Y : ProjObj B :=
    ⟨h.choose, X.toBundle.rank, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
  have hiso : BundleIso Y.toBundle X.toBundle :=
    bundleIso_symm h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact @Quotient.sound _ (projObjSetoid B) Y X hiso

/-- Complementary projection `I_N - P` of a projection object `X`. -/
def ProjObj.compl {B : Type} [TopologicalSpace B] (X : ProjObj B) : ProjObj B where
  N := X.N
  r := X.N - X.r
  P := fun b => 1 - X.P b
  hPc := continuous_const.sub X.hPc
  hPi := fun b => by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, X.hPi b]; abel
  hPt := fun b => by
    have hr_le : X.r ≤ X.N := by
      have h1 := idempotent_finrank_eq_trace (1 - X.P b) (by
        simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, X.hPi b]; abel)
      have h2 : ((1 : Matrix (Fin X.N) (Fin X.N) ℝ) - X.P b).trace = (X.N : ℝ) - (X.r : ℝ) := by
        rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, X.hPt b]
      have hnn : (0 : ℝ) ≤ (X.N : ℝ) - (X.r : ℝ) := by rw [← h2, ← h1]; positivity
      exact Nat.cast_le.mp (by linarith : (X.r : ℝ) ≤ (X.N : ℝ))
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, X.hPt b, Nat.cast_sub hr_le]

def ProjObj.triv (B : Type) [TopologicalSpace B] (r : ℕ) : ProjObj B where
  N := r
  r := r
  P := fun _ => 1
  hPc := continuous_const
  hPi := fun _ => one_mul 1
  hPt := fun _ => by simp [Matrix.trace]

lemma projObj_add_compl_iso {B : Type} [TopologicalSpace B] (X : ProjObj B) :
    BundleIso (X.add X.compl).toBundle (ProjObj.triv B X.N).toBundle := by
  let Q : B → Matrix (Fin X.N) (Fin X.N) ℝ := fun b => 1 - X.P b
  have hQc : Continuous Q := X.compl.hPc
  have hQi : ∀ b, Q b * Q b = Q b := X.compl.hPi
  have hQt : ∀ b, (Q b).trace = ((X.N - X.r : ℕ) : ℝ) := X.compl.hPt
  have hPQ : ∀ b, X.P b * Q b = 0 := fun b => by
    simp [Q, Matrix.mul_sub, X.hPi b]
  have hQP : ∀ b, Q b * X.P b = 0 := fun b => by
    simp [Q, Matrix.sub_mul, X.hPi b]
  have hsum_eq : ∀ b, X.P b + Q b = 1 := fun b => by simp [Q]
  have hds1 := isDirectSum_projObj_add X X.compl
  have hds2 : IsDirectSum X.toBundle X.compl.toBundle
      (projBundle (fun b => X.P b + Q b) (X.hPc.add hQc)
        (fun b => by rw [hsum_eq b, one_mul]) (X.r + (X.N - X.r))
        (fun b => by rw [Matrix.trace_add, X.hPt b, hQt b]; push_cast; rfl)) :=
    isDirectSum_projBundle_add (P := X.P) (hPc := X.hPc) (hPi := X.hPi) (r := X.r) (hPt := X.hPt)
      (Q := Q) (hQc := hQc) (hQi := hQi) (s := X.N - X.r) (hQt := hQt)
      hPQ hQP (X.hPc.add hQc) (fun b => by rw [hsum_eq b, one_mul])
      (fun b => by rw [Matrix.trace_add, X.hPt b, hQt b]; push_cast; rfl)
  have hiso1 := isDirectSum_unique_iso (bundleIso_refl _) (bundleIso_refl _) hds1 hds2
  refine bundleIso_trans hiso1 ?_
  dsimp only [ProjObj.triv, ProjObj.toBundle]
  refine bundleIso_projBundle (fun _ => 1) (fun _ => 1) continuous_const continuous_const
    (fun _ => Matrix.one_mul 1)
    (fun b => (Matrix.one_mul 1).trans (hsum_eq b).symm)
    (fun _ => Matrix.one_mul 1)
    (fun b => (congr_arg (· * (1 : Matrix (Fin X.N) (Fin X.N) ℝ)) (hsum_eq b)).trans
      (Matrix.one_mul 1))

/-- Reduction: if `k • reducedClass (projBundle P) = 0` for a rank-4 projection `P` on `S4`
(with `0 < k`), then there exists `M : ℕ` and continuous `(U, V)` trivializing
`fromBlocks (kron I_k P) 0 0 I_M` against `I_{4*k+M}`. -/
lemma reducedClass_torsion_gives_trivialization
    (P : S4 → Matrix (Fin 8) (Fin 8) ℝ) (hPc : Continuous P)
    (hPi : ∀ x, P x * P x = P x) (hPt : ∀ x, (P x).trace = (4 : ℝ))
    (k : ℕ) (_hk : 0 < k)
    (htor : k • reducedClass (projBundle P hPc hPi 4 hPt) = 0) :
    ∃ (M : ℕ)
      (U : S4 → Matrix (Fin (4 * k + M)) (Fin k × Fin 8 ⊕ Fin M) ℝ)
      (V : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin (4 * k + M)) ℝ),
      Continuous U ∧ Continuous V ∧
      (∀ x, U x * V x = 1) ∧
      (∀ x, V x * U x =
        Matrix.fromBlocks (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)) 0 0 1) ∧
      (∀ x, Matrix.fromBlocks (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)) 0 0 1 * V x = V x) := by
  let _ : CompactSpace S4 := compactSpace_of_finite_cw S4
  let X : ProjObj S4 := ⟨8, 4, P, hPc, hPi, hPt⟩
  let T4 : ProjObj S4 := ProjObj.triv S4 4
  have hred : reducedClass X.toBundle = classOf X.toBundle - classOf T4.toBundle := by
    dsimp only [reducedClass, X, ProjObj.toBundle, T4, ProjObj.triv]
    congr 1
    exact classOf_eq_of_iso (bundleIso_projBundle_one S4 4)
  have hgroth0 : koToGroth (k • (classOf X.toBundle - classOf T4.toBundle)) = 0 := by
    rw [← hred]
    change koToGroth (k • reducedClass (projBundle P hPc hPi 4 hPt)) = 0
    rw [htor, map_zero]
  rw [map_nsmul, map_sub, koToGroth_classOf X, koToGroth_classOf T4,
    nsmul_sub, sub_eq_zero, ← map_nsmul, ← map_nsmul, grothOf_eq_iff] at hgroth0
  obtain ⟨c, hc⟩ := hgroth0
  -- Choose a representative G : ProjObj S4 for c, and compute k • [X] and k • [T4]
  refine Quotient.inductionOn c (fun G hc => ?_) hc
  -- Add G.compl to both sides: k • [X] + [G] + [Gᶜ] = k • [T4] + [G] + [Gᶜ]
  have haddC :
      k • Quotient.mk (projObjSetoid S4) X +
        Quotient.mk (projObjSetoid S4) (ProjObj.triv S4 G.N) =
      k • Quotient.mk (projObjSetoid S4) T4 +
        Quotient.mk (projObjSetoid S4) (ProjObj.triv S4 G.N) := by
    have hGGc : Quotient.mk (projObjSetoid S4) G + Quotient.mk (projObjSetoid S4) G.compl =
        Quotient.mk (projObjSetoid S4) (ProjObj.triv S4 G.N) := by
      change Quotient.mk (projObjSetoid S4) (G.add G.compl) =
        Quotient.mk (projObjSetoid S4) (ProjObj.triv S4 G.N)
      exact @Quotient.sound _ (projObjSetoid S4) _ _ (projObj_add_compl_iso G)
    rw [← hGGc, ← add_assoc, ← add_assoc, hc]
  -- Helper: n • [Y] = [kron I_n Y] (reindexed to Fin (n * Y.N))
  have hnsmul_kron : ∀ (Y : ProjObj S4) (n : ℕ),
      ∃ (Q : ProjObj S4),
        n • Quotient.mk (projObjSetoid S4) Y = Quotient.mk (projObjSetoid S4) Q ∧
        BundleIso Q.toBundle (projBundle (fun x => kron (1 : Matrix (Fin n) (Fin n) ℝ) (Y.P x))
          (continuous_kron continuous_const Y.hPc)
          (fun x => by rw [kron_mul, one_mul, Y.hPi x])
          (n * Y.r)
          (fun x => by rw [kron_trace, Y.hPt x]; simp [Matrix.trace])) := by
    intro Y n
    induction n with
    | zero =>
      refine ⟨ProjObj.zero S4, rfl, ?_⟩
      refine bundleIso_projBundle (fun _ => 0) (fun _ => 0) continuous_const continuous_const
        (fun _ => by ext ⟨i, _⟩; exact Fin.elim0 i)
        (fun _ => by ext i; exact Fin.elim0 i)
        (fun _ => by ext ⟨i, _⟩; exact Fin.elim0 i)
        (fun _ => by ext i; exact Fin.elim0 i)
    | succ n ih =>
      obtain ⟨Qn, hQn_eq, hQn_iso⟩ := ih
      refine ⟨Qn.add Y, by rw [succ_nsmul, hQn_eq]; rfl, ?_⟩
      -- Qn.add Y ≅ (I_n ⊗ Y) ⊕ Y ≅ I_{n+1} ⊗ Y
      let eSplit : Fin n × Fin Y.N ⊕ Fin Y.N ≃ Fin (n + 1) × Fin Y.N :=
        { toFun := fun s => match s with
            | Sum.inl ⟨i, a⟩ => (i.castSucc, a)
            | Sum.inr a => (Fin.last n, a)
          invFun := fun ⟨i, a⟩ =>
            if h : i.1 < n then Sum.inl (⟨i.1, h⟩, a) else Sum.inr a
          left_inv := fun s => by
            cases s with
            | inl p => simp [p.1.2]
            | inr a => simp
          right_inv := fun ⟨i, a⟩ => by
            by_cases h : i.1 < n
            · simp [h, Fin.castSucc]
            · have hlast : i = Fin.last n := Fin.ext (by simp [Fin.last]; have := i.2; omega)
              subst hlast; simp }
      have hds_lhs := isDirectSum_projObj_add Qn Y
      let P1 : S4 → Matrix (Fin (n + 1) × Fin Y.N) (Fin (n + 1) × Fin Y.N) ℝ :=
        fun x p q => if p.1.1 < n ∧ q.1.1 < n then
          kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x) p q else 0
      let P2 : S4 → Matrix (Fin (n + 1) × Fin Y.N) (Fin (n + 1) × Fin Y.N) ℝ :=
        fun x p q => if p.1 = Fin.last n ∧ q.1 = Fin.last n then
          kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x) p q else 0
      have hsumP : ∀ x, P1 x + P2 x = kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x) := by
        intro x; ext ⟨i1, a1⟩ ⟨i2, a2⟩
        rw [Matrix.add_apply]
        dsimp only [P1, P2, kron]
        rw [Matrix.one_apply]
        by_cases h1 : i1.1 < n
        · by_cases h2 : i2.1 < n
          · have hn1 : i1 ≠ Fin.last n := fun h => by rw [h] at h1; simp at h1
            simp [h1, h2, hn1]
          · have hne : i1 ≠ i2 := fun h => by subst h; exact h2 h1
            have hn1 : i1 ≠ Fin.last n := fun h => by rw [h] at h1; simp at h1
            simp [h1, h2, hne, hn1]
        · have hl1 : i1 = Fin.last n := Fin.ext (by simp [Fin.last]; have := i1.2; omega)
          subst hl1
          by_cases h2 : i2 = Fin.last n
          · subst h2; simp
          · have hlt2 : i2.1 < n := by
              have := i2.2
              have : i2.1 ≠ n := fun h => h2 (Fin.ext (by simp [Fin.last]; exact h))
              omega
            simp [h2, Ne.symm h2]
      have hP1c : Continuous P1 := continuous_pi fun p => continuous_pi fun q => by
        by_cases h : p.1.1 < n ∧ q.1.1 < n
        · simp only [P1, h]
          exact (continuous_apply q).comp ((continuous_apply p).comp
            (continuous_kron continuous_const Y.hPc))
        · simp only [P1, h]; exact continuous_const
      have hP2c : Continuous P2 := continuous_pi fun p => continuous_pi fun q => by
        by_cases h : p.1 = Fin.last n ∧ q.1 = Fin.last n
        · simp only [P2, h]
          exact (continuous_apply q).comp ((continuous_apply p).comp
            (continuous_kron continuous_const Y.hPc))
        · simp only [P2, h]; exact continuous_const
      have hP1i : ∀ x, P1 x * P1 x = P1 x := fun x => by
        ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [P1, kron]
        by_cases h1 : i1.1 < n
        · by_cases h2 : i2.1 < n
          · simp only [h1, h2, and_self, ↓reduceIte]
            rw [Finset.sum_eq_single i1]
            · simp only [h1, and_self, ↓reduceIte, Matrix.one_apply_eq, one_mul]
              have hfac : ∀ a : Fin Y.N,
                  Y.P x a1 a * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i1 i2 * Y.P x a a2) =
                  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i1 i2 * (Y.P x a1 a * Y.P x a a2) :=
                fun _ => by ring
              simp_rw [hfac, ← Finset.mul_sum]
              have hy := congr_fun (congr_fun (Y.hPi x) a1) a2; rw [Matrix.mul_apply] at hy; rw [hy]
            · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by
                by_cases h : i.1 < n <;> simp [h, Matrix.one_apply, Ne.symm hi]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp [h2]
        · simp [h1]
      have hP2i : ∀ x, P2 x * P2 x = P2 x := fun x => by
        ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [P2, kron]
        by_cases h1 : i1 = Fin.last n
        · by_cases h2 : i2 = Fin.last n
          · subst h1; subst h2; simp only [and_self, ↓reduceIte]
            rw [Finset.sum_eq_single (Fin.last n)]
            · simp only [and_self, ↓reduceIte, Matrix.one_apply_eq, one_mul]
              exact congr_fun (congr_fun (Y.hPi x) a1) a2
            · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp [h2]
        · simp [h1]
      have hP1t : ∀ x, (P1 x).trace = ((n * Y.r : ℕ) : ℝ) := fun x => by
        change ∑ p : Fin (n + 1) × Fin Y.N, P1 x p p = _
        rw [Fintype.sum_prod_type]
        have hdiag : ∀ (i : Fin (n + 1)) (a : Fin Y.N),
            P1 x (i, a) (i, a) = if i.1 < n then Y.P x a a else 0 := fun i a => by
          dsimp only [P1, kron]; simp [Matrix.one_apply_eq]
        simp_rw [hdiag]
        rw [Fin.sum_univ_castSucc]
        have hl : ¬(Fin.last n).1 < n := by simp
        simp only [hl, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have hstep : ∀ i : Fin n, ∑ a : Fin Y.N, (if (i.castSucc).1 < n then Y.P x a a else 0) =
            (Y.r : ℝ) := fun i => by
          simp only [Fin.val_castSucc, i.2, ↓reduceIte]; exact Y.hPt x
        simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      have hP2t : ∀ x, (P2 x).trace = (Y.r : ℝ) := fun x => by
        change ∑ p : Fin (n + 1) × Fin Y.N, P2 x p p = _
        rw [Fintype.sum_prod_type]
        have hdiag : ∀ (i : Fin (n + 1)) (a : Fin Y.N),
            P2 x (i, a) (i, a) = if i = Fin.last n then Y.P x a a else 0 := fun i a => by
          dsimp only [P2, kron]; simp [Matrix.one_apply_eq]
        simp_rw [hdiag]
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp only [↓reduceIte]; exact Y.hPt x
        · intro i _ hi; simp [hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hds_rhs := isDirectSum_projBundle_add (P := P1) (hPc := hP1c) (hPi := hP1i)
        (r := n * Y.r) (hPt := hP1t) (Q := P2) (hQc := hP2c) (hQi := hP2i) (s := Y.r) (hQt := hP2t)
        (fun x => by ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
                     exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => by
                       by_cases h : i.1 < n
                       · have hn : i ≠ Fin.last n := fun hc => by rw [hc] at h; simp at h
                         simp [P1, P2, hn]
                       · simp [P1, P2, h])
        (fun x => by ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
                     exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => by
                       by_cases h : i.1 < n
                       · have hn : i ≠ Fin.last n := fun hc => by rw [hc] at h; simp at h
                         simp [P1, P2, hn]
                       · simp [P1, P2, h])
        (hP1c.add hP2c)
        (fun x => by rw [hsumP x, kron_mul, one_mul, Y.hPi x])
        (fun x => by rw [Matrix.trace_add, hP1t x, hP2t x]; push_cast; rfl)
      have hisoP1 : BundleIso
          (projBundle (fun x => kron (1 : Matrix (Fin n) (Fin n) ℝ) (Y.P x))
            (continuous_kron continuous_const Y.hPc)
            (fun x => by rw [kron_mul, one_mul, Y.hPi x])
            (n * Y.r) (fun x => by rw [kron_trace, Y.hPt x]; simp [Matrix.trace]))
          (projBundle P1 hP1c hP1i (n * Y.r) hP1t) := by
        let U1 : S4 → Matrix (Fin (n + 1) × Fin Y.N) (Fin n × Fin Y.N) ℝ :=
          fun x p q => if p.1 = q.1.castSucc then Y.P x p.2 q.2 else 0
        let V1 : S4 → Matrix (Fin n × Fin Y.N) (Fin (n + 1) × Fin Y.N) ℝ :=
          fun x q p => if p.1 = q.1.castSucc then Y.P x q.2 p.2 else 0
        refine bundleIso_projBundle U1 V1
          (continuous_pi fun p => continuous_pi fun q => by
            by_cases h : p.1 = q.1.castSucc
            · simp only [U1, h, ↓reduceIte]
              exact (continuous_apply q.2).comp ((continuous_apply p.2).comp Y.hPc)
            · simp only [U1, h, ↓reduceIte]; exact continuous_const)
          (continuous_pi fun q => continuous_pi fun p => by
            by_cases h : p.1 = q.1.castSucc
            · simp only [V1, h, ↓reduceIte]
              exact (continuous_apply p.2).comp ((continuous_apply q.2).comp Y.hPc)
            · simp only [V1, h, ↓reduceIte]; exact continuous_const)
          (fun x => by
            ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
            dsimp only [U1, V1, P1, kron]
            by_cases h1 : i1.1 < n
            · let j1 : Fin n := ⟨i1.1, h1⟩
              have hj1 : i1 = j1.castSucc := Fin.ext rfl
              rw [Finset.sum_eq_single j1]
              · simp only [hj1, ↓reduceIte]
                by_cases h2 : i2 = j1.castSucc
                · subst h2; simp only [↓reduceIte, Fin.val_castSucc, j1.2, and_self]
                  change ∑ a : Fin Y.N, Y.P x a1 a * Y.P x a a2 =
                    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i1 j1.castSucc * Y.P x a1 a2
                  rw [hj1, Matrix.one_apply_eq, one_mul]
                  exact congr_fun (congr_fun (Y.hPi x) a1) a2
                · by_cases h2lt : i2.1 < n
                  · simp only [h2, h2lt, Fin.val_castSucc, j1.2, and_self, ↓reduceIte,
                      mul_zero, Finset.sum_const_zero]
                    change (0 : ℝ) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i1 i2 * Y.P x a1 a2
                    rw [hj1, Matrix.one_apply_ne (Ne.symm h2), zero_mul]
                  · simp [h2, h2lt]
              · intro j _ hj
                have hne : i1 ≠ j.castSucc := fun hc => hj (Fin.ext (by
                  have := congr_arg Fin.val hc; simpa [j1] using this.symm))
                exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp only [h1, false_and, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun _ _ => ?_
              have hne : i1 ≠ j.castSucc := fun hc => h1 (by rw [hc]; exact j.2)
              simp [hne])
          (fun x => by
            ext ⟨j1, a1⟩ ⟨j2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
            dsimp only [U1, V1, kron]
            rw [Finset.sum_eq_single j1.castSucc]
            · simp only [↓reduceIte]
              by_cases h : j1 = j2
              · subst h; simp only [↓reduceIte, Matrix.one_apply_eq, one_mul]
                exact congr_fun (congr_fun (Y.hPi x) a1) a2
              · have hne : j1.castSucc ≠ j2.castSucc := fun hc => h (Fin.castSucc_injective _ hc)
                simp [h, hne]
            · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
            · intro h; exact False.elim (h (Finset.mem_univ _)))
          (fun x => by
            ext ⟨i1, a1⟩ ⟨j2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
            dsimp only [P1, kron, U1]
            by_cases h : i1 = j2.castSucc
            · subst h
              rw [Finset.sum_eq_single j2.castSucc]
              · simp only [Fin.val_castSucc, j2.2, and_self, ↓reduceIte,
                  Matrix.one_apply_eq, one_mul]
                exact congr_fun (congr_fun (Y.hPi x) a1) a2
              · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
              · intro h'; exact False.elim (h' (Finset.mem_univ _))
            · simp only [h, ↓reduceIte]
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => ?_
              by_cases hi : i = j2.castSucc
              · subst hi; simp [h]
              · simp [hi])
          (fun x => by
            ext ⟨j1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
            dsimp only [kron, V1]
            rw [Finset.sum_eq_single j1]
            · simp only [Matrix.one_apply_eq, one_mul]
              by_cases h : i2 = j1.castSucc
              · simp only [h, ↓reduceIte]; exact congr_fun (congr_fun (Y.hPi x) a1) a2
              · simp [h]
            · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj]
            · intro h; exact False.elim (h (Finset.mem_univ _)))
      have hisoP2 : BundleIso Y.toBundle (projBundle P2 hP2c hP2i Y.r hP2t) := by
        let U2 : S4 → Matrix (Fin (n + 1) × Fin Y.N) (Fin Y.N) ℝ :=
          fun x p a => if p.1 = Fin.last n then Y.P x p.2 a else 0
        let V2 : S4 → Matrix (Fin Y.N) (Fin (n + 1) × Fin Y.N) ℝ :=
          fun x a p => if p.1 = Fin.last n then Y.P x a p.2 else 0
        refine bundleIso_projBundle U2 V2
          (continuous_pi fun p => continuous_pi fun a => by
            by_cases h : p.1 = Fin.last n
            · simp only [U2, h, ↓reduceIte]
              exact (continuous_apply a).comp ((continuous_apply p.2).comp Y.hPc)
            · simp only [U2, h, ↓reduceIte]; exact continuous_const)
          (continuous_pi fun a => continuous_pi fun p => by
            by_cases h : p.1 = Fin.last n
            · simp only [V2, h, ↓reduceIte]
              exact (continuous_apply p.2).comp ((continuous_apply a).comp Y.hPc)
            · simp only [V2, h, ↓reduceIte]; exact continuous_const)
          (fun x => by
            ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply]; dsimp only [U2, V2, P2, kron]
            by_cases h1 : i1 = Fin.last n
            · by_cases h2 : i2 = Fin.last n
              · subst h1; subst h2; simp only [and_self, ↓reduceIte, Matrix.one_apply_eq, one_mul]
                exact congr_fun (congr_fun (Y.hPi x) a1) a2
              · simp [h1, h2]
            · simp [h1])
          (fun x => by
            ext a1 a2; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [U2, V2]
            rw [Finset.sum_eq_single (Fin.last n)]
            · simp only [↓reduceIte]; exact congr_fun (congr_fun (Y.hPi x) a1) a2
            · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
            · intro h; exact False.elim (h (Finset.mem_univ _)))
          (fun x => by
            ext ⟨i1, a1⟩ a2; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [P2, kron, U2]
            by_cases h1 : i1 = Fin.last n
            · subst h1
              rw [Finset.sum_eq_single (Fin.last n)]
              · simp only [and_self, ↓reduceIte, Matrix.one_apply_eq, one_mul]
                exact congr_fun (congr_fun (Y.hPi x) a1) a2
              · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp [h1])
          (fun x => by
            ext a1 ⟨i2, a2⟩; rw [Matrix.mul_apply]; dsimp only [V2]
            by_cases h2 : i2 = Fin.last n
            · simp only [h2, ↓reduceIte]; exact congr_fun (congr_fun (Y.hPi x) a1) a2
            · simp [h2])
      have hisoSum : BundleIso
          (projBundle (fun x => P1 x + P2 x) (hP1c.add hP2c)
            (fun x => by rw [hsumP x, kron_mul, one_mul, Y.hPi x]) (n * Y.r + Y.r)
            (fun x => by rw [Matrix.trace_add, hP1t x, hP2t x]; push_cast; rfl))
          (projBundle (fun x => kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x))
            (continuous_kron continuous_const Y.hPc)
            (fun x => by rw [kron_mul, one_mul, Y.hPi x]) ((n + 1) * Y.r)
            (fun x => by rw [kron_trace, Y.hPt x]; simp [Matrix.trace])) := by
        refine bundleIso_projBundle
          (fun x => kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x))
          (fun x => kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Y.P x))
          (continuous_kron continuous_const Y.hPc) (continuous_kron continuous_const Y.hPc)
          (fun x => by rw [kron_mul, one_mul, Y.hPi x])
          (fun x => by rw [kron_mul, one_mul, Y.hPi x, hsumP x])
          (fun x => by rw [kron_mul, one_mul, Y.hPi x])
          (fun x => by rw [hsumP x, kron_mul, one_mul, Y.hPi x])
      exact bundleIso_trans
        (isDirectSum_unique_iso (bundleIso_trans hQn_iso hisoP1) hisoP2 hds_lhs hds_rhs)
        hisoSum
  obtain ⟨QX, hQX_eq, hQX_iso⟩ := hnsmul_kron X k
  obtain ⟨QT, hQT_eq, hQT_iso⟩ := hnsmul_kron T4 k
  rw [hQX_eq, hQT_eq] at haddC
  have hiso_add : BundleIso (QX.add (ProjObj.triv S4 G.N)).toBundle
      (QT.add (ProjObj.triv S4 G.N)).toBundle :=
    @Quotient.exact _ (projObjSetoid S4) (QX.add (ProjObj.triv S4 G.N))
      (QT.add (ProjObj.triv S4 G.N)) haddC
  -- Build isomorphism from fromBlocks (kron I_k P) 0 0 I_M to (QX.add I_M) and (QT.add I_M) to I
  let M := G.N
  let P1 : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ :=
    fun x => Matrix.fromBlocks (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)) 0 0 1
  have hP1c : Continuous P1 := continuous_pi fun i => continuous_pi fun j => by
    cases i <;> cases j
    · simp only [P1, Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply _).comp ((continuous_apply _).comp
        (continuous_kron continuous_const hPc))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hP1i : ∀ x, P1 x * P1 x = P1 x := fun x => by
    simp [P1, Matrix.fromBlocks_multiply, kron_mul, hPi x]
  have hP1t : ∀ x, (P1 x).trace = ((4 * k + M : ℕ) : ℝ) := fun x => by
    have hk4 : (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)).trace = (k : ℝ) * 4 := by
      rw [kron_trace, hPt x]; simp [Matrix.trace]
    simp only [Matrix.trace, Matrix.diag_apply] at hk4
    simp only [P1, Matrix.trace, Matrix.diag_apply, Matrix.fromBlocks, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, hk4, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hiso_lhs : BundleIso (projBundle P1 hP1c hP1i (4 * k + M) hP1t)
      (QX.add (ProjObj.triv S4 M)).toBundle := by
    let PA : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ :=
      fun x => Matrix.fromBlocks (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)) 0 0 0
    let PB : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ :=
      fun _ => Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin M) (Fin M) ℝ)
    have hPAc : Continuous PA := continuous_pi fun i => continuous_pi fun j => by
      cases i <;> cases j
      · simp only [PA, Matrix.fromBlocks_apply₁₁]
        exact (continuous_apply _).comp ((continuous_apply _).comp
          (continuous_kron continuous_const hPc))
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hPAi : ∀ x, PA x * PA x = PA x := fun x => by
      simp [PA, Matrix.fromBlocks_multiply, kron_mul, hPi x]
    have hPAt : ∀ x, (PA x).trace = ((k * 4 : ℕ) : ℝ) := fun x => by
      have hk4 : (kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x)).trace = (k : ℝ) * 4 := by
        rw [kron_trace, hPt x]; simp [Matrix.trace]
      simp only [Matrix.trace, Matrix.diag_apply] at hk4
      simp [PA, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type, hk4]
    have hPBi : ∀ x, PB x * PB x = PB x := fun _ => by simp [PB, Matrix.fromBlocks_multiply]
    have hPBt : ∀ x, (PB x).trace = (M : ℝ) := fun _ => by
      simp [PB, Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type]
    have hsumAB : ∀ x, PA x + PB x = P1 x := fun x => by simp [PA, PB, P1, Matrix.fromBlocks_add]
    have hds1 := isDirectSum_projBundle_add (P := PA) (hPc := hPAc) (hPi := hPAi) (r := k * 4)
      (hPt := hPAt) (Q := PB) (hQc := continuous_const) (hQi := hPBi) (s := M) (hQt := hPBt)
      (fun _ => by simp [PA, PB, Matrix.fromBlocks_multiply])
      (fun _ => by simp [PA, PB, Matrix.fromBlocks_multiply])
      (hPAc.add continuous_const) (fun x => by rw [hsumAB x, hP1i x])
      (fun x => by rw [Matrix.trace_add, hPAt x, hPBt x]; push_cast; rfl)
    have hisoA : BundleIso (projBundle PA hPAc hPAi (k * 4) hPAt) QX.toBundle := by
      refine bundleIso_trans ?_ (bundleIso_symm hQX_iso)
      let UA : S4 → Matrix (Fin k × Fin 8) (Fin k × Fin 8 ⊕ Fin M) ℝ :=
        fun x p q => match q with
          | Sum.inl r => kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x) p r
          | Sum.inr _ => 0
      let VA : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8) ℝ :=
        fun x q p => match q with
          | Sum.inl r => kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x) r p
          | Sum.inr _ => 0
      refine bundleIso_projBundle UA VA
        (continuous_pi fun p => continuous_pi fun q => by
          cases q
          · exact (continuous_apply _).comp ((continuous_apply p).comp
              (continuous_kron continuous_const hPc))
          · exact continuous_const)
        (continuous_pi fun q => continuous_pi fun p => by
          cases q
          · exact (continuous_apply p).comp ((continuous_apply _).comp
              (continuous_kron continuous_const hPc))
          · exact continuous_const)
        (fun x => by
          ext p1 p2; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp only [UA, VA, mul_zero,
            Finset.sum_const_zero, add_zero]
          have h := congr_fun (congr_fun (by rw [kron_mul, one_mul, hPi x] :
            kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x) * kron 1 (P x) = kron 1 (P x)) p1) p2
          exact h)
        (fun x => by
          ext q1 q2; rw [Matrix.mul_apply]; dsimp only [UA, VA, PA]
          cases q1 <;> cases q2 <;>
            simp [Matrix.fromBlocks_apply₁₁, ← Matrix.mul_apply, kron_mul, hPi x])
        (fun x => by
          ext p q; rw [Matrix.mul_apply]; dsimp only [UA]
          cases q
          · rename_i r
            have h := congr_fun (congr_fun (by rw [kron_mul, one_mul, hPi x] :
              kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x) * kron 1 (P x) = kron 1 (P x)) p) r
            exact h
          · simp)
        (fun x => by
          ext q p; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [PA, VA]
          cases q
          · rename_i r
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, add_zero]
            have h := congr_fun (congr_fun (by rw [kron_mul, one_mul, hPi x] :
              kron (1 : Matrix (Fin k) (Fin k) ℝ) (P x) * kron 1 (P x) = kron 1 (P x)) r) p
            exact h
          · simp)
    have hisoB : BundleIso (projBundle PB continuous_const hPBi M hPBt)
        (ProjObj.triv S4 M).toBundle := by
      dsimp only [ProjObj.triv, ProjObj.toBundle]
      let UB : S4 → Matrix (Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ :=
        fun _ m q => match q with
          | Sum.inl _ => 0 | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℝ) m m'
      let VB : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin M) ℝ :=
        fun _ q m => match q with
          | Sum.inl _ => 0 | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℝ) m' m
      refine bundleIso_projBundle UB VB continuous_const continuous_const
        (fun _ => by
          ext m1 m2; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [UB, VB, Matrix.one_apply])
        (fun _ => by ext q1 q2; rw [Matrix.mul_apply]; dsimp only [UB, VB, PB]
                     cases q1 <;> cases q2 <;> simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply])
        (fun _ => by ext m q; rw [Matrix.mul_apply]; dsimp only [UB]
                     cases q <;> simp [Matrix.one_apply])
        (fun _ => by ext q m; rw [Matrix.mul_apply, Fintype.sum_sum_type]; dsimp only [PB, VB]
                     cases q <;> simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply])
    have hisoP1 : BundleIso (projBundle P1 hP1c hP1i (4 * k + M) hP1t)
        (projBundle (fun x => PA x + PB x) (hPAc.add continuous_const)
          (fun x => by rw [hsumAB x, hP1i x]) (k * 4 + M)
          (fun x => by rw [Matrix.trace_add, hPAt x, hPBt x]; push_cast; rfl)) :=
      bundleIso_projBundle P1 P1 hP1c hP1c (fun x => by rw [hP1i x, hsumAB x]) hP1i
        (fun x => by rw [hsumAB x, hP1i x]) hP1i
    exact bundleIso_trans hisoP1
      (isDirectSum_unique_iso hisoA hisoB hds1 (isDirectSum_projObj_add QX (ProjObj.triv S4 M)))
  have hiso_rhs : BundleIso (QT.add (ProjObj.triv S4 M)).toBundle
      (ProjObj.triv S4 (4 * k + M)).toBundle := by
    -- QT ≅ kron I_k I_4 ≅ I_{4k}, so QT ⊕ I_M ≅ I_{4k+M}!
    let e4k : Fin k × Fin 4 ≃ Fin (4 * k) :=
      (Equiv.prodComm (Fin k) (Fin 4)).trans finProdFinEquiv
    have hiso_k4 : BundleIso
        (projBundle
          (fun _ : S4 => kron (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ))
          (continuous_kron continuous_const continuous_const)
          (fun _ => by rw [kron_mul, one_mul, one_mul]) (k * 4)
          (fun _ => by rw [kron_trace]; simp [Matrix.trace]))
        (ProjObj.triv S4 (4 * k)).toBundle := by
      obtain ⟨hQc, hQi, hQt, hr⟩ := bundleIso_reindex e4k
        (fun _ : S4 => kron (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ))
        (continuous_kron continuous_const continuous_const)
        (fun _ => by rw [kron_mul, one_mul, one_mul]) (k * 4)
        (fun _ => by rw [kron_trace]; simp [Matrix.trace])
      have h1 : ∀ i j : Fin (4 * k),
          kron (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ)
            (e4k.symm i) (e4k.symm j) = (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ) i j :=
        fun i j => by
        dsimp only [kron]; rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e4k.symm i ≠ e4k.symm j := e4k.symm.injective.ne hij
          by_cases h1 : (e4k.symm i).1 = (e4k.symm j).1
          · have h2 : (e4k.symm i).2 ≠ (e4k.symm j).2 := fun h2 => hne (Prod.ext h1 h2)
            simp [hij, h1, h2]
          · simp [hij, h1]
      refine bundleIso_trans hr ?_
      dsimp only [ProjObj.triv, ProjObj.toBundle]
      have h1m : ((fun i j : Fin (4 * k) =>
            kron (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ)
              (e4k.symm i) (e4k.symm j)) : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ) =
          (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ) := by
        ext i j; exact h1 i j
      refine bundleIso_projBundle (fun _ => 1) (fun _ => 1) continuous_const continuous_const
        (fun _ => Matrix.one_mul 1)
        (fun _ => (Matrix.one_mul 1).trans h1m.symm)
        (fun _ => Matrix.one_mul 1)
        (fun _ => (congr_arg (fun A : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ => A * 1) h1m).trans
          (Matrix.one_mul 1))
    have hiso_QT : BundleIso QT.toBundle (ProjObj.triv S4 (4 * k)).toBundle :=
      bundleIso_trans hQT_iso hiso_k4
    have hiso_sum : BundleIso (QT.add (ProjObj.triv S4 M)).toBundle
        ((ProjObj.triv S4 (4 * k)).add (ProjObj.triv S4 M)).toBundle :=
      isDirectSum_unique_iso hiso_QT (bundleIso_refl _)
        (isDirectSum_projObj_add QT (ProjObj.triv S4 M))
        (isDirectSum_projObj_add (ProjObj.triv S4 (4 * k)) (ProjObj.triv S4 M))
    refine bundleIso_trans hiso_sum ?_
    dsimp only [ProjObj.add, ProjObj.triv, ProjObj.toBundle]
    have htriv_eq : ((fun i j : Fin (4 * k + M) =>
          Matrix.fromBlocks (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ) 0 0
            (1 : Matrix (Fin M) (Fin M) ℝ) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) :
          Matrix (Fin (4 * k + M)) (Fin (4 * k + M)) ℝ) =
        (1 : Matrix (Fin (4 * k + M)) (Fin (4 * k + M)) ℝ) := by
      ext i j
      rw [show (1 : Matrix (Fin (4 * k + M)) (Fin (4 * k + M)) ℝ) i j = if i = j then 1 else 0 from
        Matrix.one_apply]
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
      · rename_i a b; simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        have hiff : a = b ↔ i = j := by
          constructor
          · rintro rfl; exact finSumFinEquiv.symm.injective (by rw [hi, hj])
          · rintro rfl; rw [hi] at hj; exact Sum.inl.inj hj
        by_cases h : a = b <;> simp [h, hiff.mp, mt hiff.mpr]
      · rename_i a b; simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hne : i ≠ j := fun hc => by subst hc; rw [hi] at hj; cases hj
        simp [hne]
      · rename_i a b; simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hne : i ≠ j := fun hc => by subst hc; rw [hi] at hj; cases hj
        simp [hne]
      · rename_i a b; simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        have hiff : a = b ↔ i = j := by
          constructor
          · rintro rfl; exact finSumFinEquiv.symm.injective (by rw [hi, hj])
          · rintro rfl; rw [hi] at hj; exact Sum.inr.inj hj
        by_cases h : a = b <;> simp [h, hiff.mp, mt hiff.mpr]
    refine bundleIso_projBundle (fun _ => 1) (fun _ => 1) continuous_const continuous_const
      (fun _ => Matrix.one_mul 1)
      (fun _ => (Matrix.one_mul 1).trans htriv_eq.symm)
      (fun _ => Matrix.one_mul 1)
      (fun _ =>
        (congr_arg (fun A : Matrix (Fin (4 * k + M)) (Fin (4 * k + M)) ℝ => A * 1) htriv_eq).trans
        (Matrix.one_mul 1))
  have hiso_final : BundleIso (projBundle P1 hP1c hP1i (4 * k + M) hP1t)
      (ProjObj.triv S4 (4 * k + M)).toBundle :=
    bundleIso_trans hiso_lhs (bundleIso_trans hiso_add hiso_rhs)
  obtain ⟨U, V, hUc, hVc, hUV, hVU, _, hPV⟩ := bundleIso_projBundle_extract hiso_final
  exact ⟨M, U, V, hUc, hVc, hUV, hVU, hPV⟩

end Mo223404

namespace Mo223404B

open Topology Matrix Real MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Part B3: Smooth rational Chern-Weil obstruction for the quaternionic Hopf bundle on S⁴ -/

abbrev S4 : Type := { x : Fin 5 → ℝ // ∑ i : Fin 5, (x i) ^ 2 = 1 }

lemma compactSpace_S4 : CompactSpace S4 := by
  have hcl : IsClosed { x : Fin 5 → ℝ | ∑ i : Fin 5, (x i) ^ 2 = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have hsub : { x : Fin 5 → ℝ | ∑ i : Fin 5, (x i) ^ 2 = 1 } ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : (x i) ^ 2 ≤ ∑ j : Fin 5, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hx] at hle
    have habs : |x i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hle
    exact le_of_sq_le_sq habs zero_le_one
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Fin 5 → ℝ) 1).of_isClosed_subset hcl hsub)

def kronB {α β : Type*} (A : Matrix α α ℝ) (C : Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  fun i j => A i.1 j.1 * C i.2 j.2

lemma idempotent_zero_of_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (E : Matrix α α ℝ) (hEi : E * E = E) (hEt : E.trace = 0) : E = 0 := by
  let f : (α → ℝ) →ₗ[ℝ] (α → ℝ) := Matrix.toLin' E
  have hf_idem : ∀ v, f (f v) = f v := fun v => by
    change E *ᵥ (E *ᵥ v) = E *ᵥ v; rw [Matrix.mulVec_mulVec, hEi]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]; ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨w, rfl⟩, hv⟩; rw [← hf_idem w, hv]
      · rintro rfl; exact ⟨⟨0, map_zero f⟩, map_zero f⟩
    · rw [codisjoint_iff, eq_top_iff]; intro v _
      have h1 : f v ∈ LinearMap.range f := ⟨v, rfl⟩
      have h2 : v - f v ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, hf_idem v, sub_self]
      have : f v + (v - f v) = v := add_sub_cancel _ _
      rw [← this]; exact Submodule.add_mem_sup h1 h2
  have htr : LinearMap.trace ℝ (α → ℝ) f = (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
    let bR := Module.finBasis ℝ (LinearMap.range f)
    let bK := Module.finBasis ℝ (LinearMap.ker f)
    let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
    let b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range f)) ⊕
        Fin (Module.finrank ℝ (LinearMap.ker f))) ℝ (α → ℝ) :=
      (bR.prod bK).map e
    rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]
    simp only [Matrix.diag_apply, Fintype.sum_sum_type]
    have hR : ∀ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := by
      intro i; rw [LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (bR i : α → ℝ) := by simp [b, e]
      have hfb : f (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [hbi]; obtain ⟨w, hw⟩ := (bR i).2; rw [← hw, hf_idem w]
      rw [hfb, b.repr_self, Finsupp.single_eq_same]
    have hK : ∀ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := by
      intro j; rw [LinearMap.toMatrix_apply]
      have hbj : b (Sum.inr j) = (bK j : α → ℝ) := by simp [b, e]
      have hfb : f (b (Sum.inr j)) = 0 := by rw [hbj]; exact (bK j).2
      rw [hfb, map_zero, Finsupp.zero_apply]
    simp [hR, hK]
  have hfr0 : Module.finrank ℝ (LinearMap.range f) = 0 := by
    have h1 : (Module.finrank ℝ (LinearMap.range f) : ℝ) = 0 := by
      rw [← htr, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ α) f]
      simpa [f, LinearMap.toMatrix_eq_toMatrix'] using hEt
    exact Nat.cast_eq_zero.mp h1
  have hrange : LinearMap.range f = ⊥ :=
    Submodule.finrank_eq_zero.mp hfr0
  have hf0 : f = 0 := LinearMap.range_eq_bot.mp hrange
  exact Matrix.toLin'.injective (by simpa [f] using hf0)

/-! #### Explicit 8×8 real Clifford matrices Γ₀..Γ₄ and the quaternionic Hopf projection -/

def gammaZ : Fin 5 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![1,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0; 0,0,1,0,0,0,0,0; 0,0,0,1,0,0,0,0;
            0,0,0,0,-1,0,0,0; 0,0,0,0,0,-1,0,0; 0,0,0,0,0,0,-1,0; 0,0,0,0,0,0,0,-1]
  | 1 => !![0,0,0,0,1,0,0,0; 0,0,0,0,0,1,0,0; 0,0,0,0,0,0,1,0; 0,0,0,0,0,0,0,1;
            1,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0; 0,0,1,0,0,0,0,0; 0,0,0,1,0,0,0,0]
  | 2 => !![0,0,0,0,0,-1,0,0; 0,0,0,0,1,0,0,0; 0,0,0,0,0,0,0,-1; 0,0,0,0,0,0,1,0;
            0,1,0,0,0,0,0,0; -1,0,0,0,0,0,0,0; 0,0,0,1,0,0,0,0; 0,0,-1,0,0,0,0,0]
  | 3 => !![0,0,0,0,0,0,-1,0; 0,0,0,0,0,0,0,1; 0,0,0,0,1,0,0,0; 0,0,0,0,0,-1,0,0;
            0,0,1,0,0,0,0,0; 0,0,0,-1,0,0,0,0; -1,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0]
  | 4 => !![0,0,0,0,0,0,0,-1; 0,0,0,0,0,0,-1,0; 0,0,0,0,0,1,0,0; 0,0,0,0,1,0,0,0;
            0,0,0,1,0,0,0,0; 0,0,1,0,0,0,0,0; 0,-1,0,0,0,0,0,0; -1,0,0,0,0,0,0,0]

private def gammaZPerm : Fin 5 → Fin 8 → Fin 8
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => ![4, 5, 6, 7, 0, 1, 2, 3]
  | 2 => ![5, 4, 7, 6, 1, 0, 3, 2]
  | 3 => ![6, 7, 4, 5, 2, 3, 0, 1]
  | 4 => ![7, 6, 5, 4, 3, 2, 1, 0]

private def gammaZSign : Fin 5 → Fin 8 → ℤ
  | 0 => ![1, 1, 1, 1, -1, -1, -1, -1]
  | 1 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 2 => ![-1, 1, -1, 1, 1, -1, 1, -1]
  | 3 => ![-1, 1, 1, -1, 1, -1, -1, 1]
  | 4 => ![-1, -1, 1, 1, 1, 1, -1, -1]

private lemma gammaZ_apply_0 (r c : Fin 8) :
    gammaZ 0 r c = if c = gammaZPerm 0 r then gammaZSign 0 r else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma gammaZ_apply_1 (r c : Fin 8) :
    gammaZ 1 r c = if c = gammaZPerm 1 r then gammaZSign 1 r else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma gammaZ_apply_2 (r c : Fin 8) :
    gammaZ 2 r c = if c = gammaZPerm 2 r then gammaZSign 2 r else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma gammaZ_apply_3 (r c : Fin 8) :
    gammaZ 3 r c = if c = gammaZPerm 3 r then gammaZSign 3 r else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma gammaZ_apply_4 (r c : Fin 8) :
    gammaZ 4 r c = if c = gammaZPerm 4 r then gammaZSign 4 r else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma gammaZ_apply (i : Fin 5) (r c : Fin 8) :
    gammaZ i r c = if c = gammaZPerm i r then gammaZSign i r else 0 := by
  fin_cases i
  · exact gammaZ_apply_0 r c
  · exact gammaZ_apply_1 r c
  · exact gammaZ_apply_2 r c
  · exact gammaZ_apply_3 r c
  · exact gammaZ_apply_4 r c

private lemma signedPerm_mul (p q : Fin 8 → Fin 8) (s t : Fin 8 → ℤ)
    (A B : Matrix (Fin 8) (Fin 8) ℤ)
    (hA : ∀ r c, A r c = if c = p r then s r else 0)
    (hB : ∀ r c, B r c = if c = q r then t r else 0) (r c : Fin 8) :
    (A * B) r c = if c = q (p r) then s r * t (p r) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p r)]
  · rw [hA r (p r), if_pos rfl, hB (p r) c]; split_ifs <;> ring
  · intro k _ hk; rw [hA r k, if_neg hk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma gammaZ_sq : ∀ i : Fin 5, gammaZ i * gammaZ i = 1 := by
  have hp : ∀ i : Fin 5, ∀ r : Fin 8, gammaZPerm i (gammaZPerm i r) = r := by decide
  have hs : ∀ i : Fin 5, ∀ r : Fin 8, gammaZSign i r * gammaZSign i (gammaZPerm i r) = 1 := by
    decide
  intro i; ext r c
  rw [signedPerm_mul _ _ _ _ _ _ (gammaZ_apply i) (gammaZ_apply i) r c, hp i r, hs i r,
    Matrix.one_apply]
  by_cases h : r = c <;> simp [h, eq_comm]

lemma gammaZ_anti : ∀ i j : Fin 5, i ≠ j → gammaZ i * gammaZ j + gammaZ j * gammaZ i = 0 := by
  have hp : ∀ i j : Fin 5, i ≠ j → ∀ r : Fin 8,
      gammaZPerm j (gammaZPerm i r) = gammaZPerm i (gammaZPerm j r) := by decide
  have hs : ∀ i j : Fin 5, i ≠ j → ∀ r : Fin 8,
      gammaZSign i r * gammaZSign j (gammaZPerm i r) +
        gammaZSign j r * gammaZSign i (gammaZPerm j r) = 0 := by decide
  intro i j hij; ext r c
  rw [Matrix.add_apply, Matrix.zero_apply,
    signedPerm_mul _ _ _ _ _ _ (gammaZ_apply i) (gammaZ_apply j) r c,
    signedPerm_mul _ _ _ _ _ _ (gammaZ_apply j) (gammaZ_apply i) r c, hp i j hij r]
  split_ifs
  · exact hs i j hij r
  · rfl

lemma gammaZ_tr : ∀ i : Fin 5, (gammaZ i).trace = 0 := by
  have ht : ∀ i : Fin 5,
      ∑ r : Fin 8, (if r = gammaZPerm i r then gammaZSign i r else 0) = 0 := by decide
  intro i; simp only [Matrix.trace, Matrix.diag_apply, gammaZ_apply]; exact ht i

lemma gammaZ_prod5 : gammaZ 0 * gammaZ 1 * gammaZ 2 * gammaZ 3 * gammaZ 4 = -1 := by
  have h01 := signedPerm_mul _ _ _ _ _ _ (gammaZ_apply 0) (gammaZ_apply 1)
  have h02 := signedPerm_mul _ _ _ _ _ _ h01 (gammaZ_apply 2)
  have h03 := signedPerm_mul _ _ _ _ _ _ h02 (gammaZ_apply 3)
  have h04 := signedPerm_mul _ _ _ _ _ _ h03 (gammaZ_apply 4)
  have hp : ∀ r : Fin 8,
      gammaZPerm 4 (gammaZPerm 3 (gammaZPerm 2 (gammaZPerm 1 (gammaZPerm 0 r)))) = r := by decide
  have hs : ∀ r : Fin 8,
      gammaZSign 0 r * gammaZSign 1 (gammaZPerm 0 r) *
        gammaZSign 2 (gammaZPerm 1 (gammaZPerm 0 r)) *
        gammaZSign 3 (gammaZPerm 2 (gammaZPerm 1 (gammaZPerm 0 r))) *
        gammaZSign 4 (gammaZPerm 3 (gammaZPerm 2 (gammaZPerm 1 (gammaZPerm 0 r)))) = -1 := by
    decide
  ext r c; rw [h04 r c, hp r, hs r, Matrix.neg_apply, Matrix.one_apply]
  by_cases h : r = c <;> simp [h, eq_comm]

def gammaR (i : Fin 5) : Matrix (Fin 8) (Fin 8) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (gammaZ i)

lemma gammaR_sq (i : Fin 5) : gammaR i * gammaR i = 1 := by
  change (Int.castRingHom ℝ).mapMatrix (gammaZ i) * (Int.castRingHom ℝ).mapMatrix (gammaZ i) = 1
  rw [← map_mul, gammaZ_sq i, map_one]

lemma gammaR_anti {i j : Fin 5} (hij : i ≠ j) : gammaR i * gammaR j = -(gammaR j * gammaR i) := by
  have h' : gammaR i * gammaR j + gammaR j * gammaR i = 0 := by
    change (Int.castRingHom ℝ).mapMatrix (gammaZ i) * (Int.castRingHom ℝ).mapMatrix (gammaZ j) +
      (Int.castRingHom ℝ).mapMatrix (gammaZ j) * (Int.castRingHom ℝ).mapMatrix (gammaZ i) = 0
    rw [← map_mul, ← map_mul, ← map_add, gammaZ_anti i j hij, map_zero]
  exact eq_neg_of_add_eq_zero_left h'

lemma gammaR_tr (i : Fin 5) : (gammaR i).trace = 0 := by
  have h := congr_arg (Int.castRingHom ℝ) (gammaZ_tr i)
  simpa [gammaR, Matrix.trace] using h

lemma gammaR_prod5 : gammaR 0 * gammaR 1 * gammaR 2 * gammaR 3 * gammaR 4 = -1 := by
  change (Int.castRingHom ℝ).mapMatrix (gammaZ 0) * (Int.castRingHom ℝ).mapMatrix (gammaZ 1) *
    (Int.castRingHom ℝ).mapMatrix (gammaZ 2) * (Int.castRingHom ℝ).mapMatrix (gammaZ 3) *
    (Int.castRingHom ℝ).mapMatrix (gammaZ 4) = -1
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, gammaZ_prod5, map_neg, map_one]

lemma trace_gammaR_mul2 {i j : Fin 5} (hij : i ≠ j) : (gammaR i * gammaR j).trace = 0 := by
  have h := Matrix.trace_mul_comm (gammaR i) (gammaR j)
  rw [gammaR_anti hij, Matrix.trace_neg] at h
  rw [gammaR_anti hij, Matrix.trace_neg]
  linarith

lemma trace_gammaR_mul3 (a b c : Fin 5) : (gammaR a * gammaR b * gammaR c).trace = 0 := by
  by_cases hab : a = b
  · subst hab; rw [gammaR_sq, one_mul, gammaR_tr]
  · by_cases hbc : b = c
    · subst hbc; rw [Matrix.mul_assoc, gammaR_sq, mul_one, gammaR_tr]
    · by_cases hac : a = c
      · subst hac
        rw [Matrix.mul_assoc, gammaR_anti hbc, Matrix.mul_neg, ← Matrix.mul_assoc,
          gammaR_sq, one_mul, Matrix.trace_neg, gammaR_tr, neg_zero]
      · have hex : ∃ d : Fin 5, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
          have hlt : ({a, b, c} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
            have hle : ({a, b, c} : Finset (Fin 5)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))
            have hu : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
            omega
          obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
          exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
        obtain ⟨d, hda, hdb, hdc⟩ := hex
        have h1 : gammaR d * (gammaR a * gammaR b * gammaR c) * gammaR d =
            -(gammaR a * gammaR b * gammaR c) := by
          calc gammaR d * (gammaR a * gammaR b * gammaR c) * gammaR d
              = (gammaR d * gammaR a) * gammaR b * gammaR c * gammaR d := by
                simp only [Matrix.mul_assoc]
            _ = (-(gammaR a * gammaR d)) * gammaR b * gammaR c * gammaR d := by
                rw [gammaR_anti hda]
            _ = -(gammaR a * (gammaR d * gammaR b) * gammaR c * gammaR d) := by
                simp only [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(gammaR a * (-(gammaR b * gammaR d)) * gammaR c * gammaR d) := by
                rw [gammaR_anti hdb]
            _ = gammaR a * gammaR b * (gammaR d * gammaR c) * gammaR d := by
                simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
            _ = gammaR a * gammaR b * (-(gammaR c * gammaR d)) * gammaR d := by
                rw [gammaR_anti hdc]
            _ = -(gammaR a * gammaR b * gammaR c * (gammaR d * gammaR d)) := by
                simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(gammaR a * gammaR b * gammaR c) := by rw [gammaR_sq, mul_one]
        have htr := Matrix.trace_mul_comm (gammaR d * (gammaR a * gammaR b * gammaR c)) (gammaR d)
        rw [h1, Matrix.trace_neg, ← Matrix.mul_assoc, gammaR_sq, one_mul] at htr
        linarith

lemma gammaR_perm_prod (τ : Equiv.Perm (Fin 5)) :
    gammaR (τ 0) * gammaR (τ 1) * gammaR (τ 2) * gammaR (τ 3) * gammaR (τ 4) =
      -((Equiv.Perm.sign τ : ℤ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have hswap01 : ∀ (f : Fin 5 → Fin 5), Function.Injective f →
      gammaR (f 1) * gammaR (f 0) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4) =
      -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := fun f hf => by
    rw [gammaR_anti (hf.ne (by decide : (1 : Fin 5) ≠ 0))]
    simp only [Matrix.neg_mul]
  have hswap12 : ∀ (f : Fin 5 → Fin 5), Function.Injective f →
      gammaR (f 0) * gammaR (f 2) * gammaR (f 1) * gammaR (f 3) * gammaR (f 4) =
      -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := fun f hf => by
    have hanti := gammaR_anti (hf.ne (by decide : (2 : Fin 5) ≠ 1))
    calc gammaR (f 0) * gammaR (f 2) * gammaR (f 1) * gammaR (f 3) * gammaR (f 4)
        = gammaR (f 0) * (gammaR (f 2) * gammaR (f 1)) * gammaR (f 3) * gammaR (f 4) := by
          simp only [Matrix.mul_assoc]
      _ = gammaR (f 0) * (-(gammaR (f 1) * gammaR (f 2))) * gammaR (f 3) * gammaR (f 4) := by
          rw [hanti]
      _ = -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hswap23 : ∀ (f : Fin 5 → Fin 5), Function.Injective f →
      gammaR (f 0) * gammaR (f 1) * gammaR (f 3) * gammaR (f 2) * gammaR (f 4) =
      -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := fun f hf => by
    have hanti := gammaR_anti (hf.ne (by decide : (3 : Fin 5) ≠ 2))
    calc gammaR (f 0) * gammaR (f 1) * gammaR (f 3) * gammaR (f 2) * gammaR (f 4)
        = gammaR (f 0) * gammaR (f 1) * (gammaR (f 3) * gammaR (f 2)) * gammaR (f 4) := by
          simp only [Matrix.mul_assoc]
      _ = gammaR (f 0) * gammaR (f 1) * (-(gammaR (f 2) * gammaR (f 3))) * gammaR (f 4) := by
          rw [hanti]
      _ = -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hswap34 : ∀ (f : Fin 5 → Fin 5), Function.Injective f →
      gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 4) * gammaR (f 3) =
      -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := fun f hf => by
    have hanti := gammaR_anti (hf.ne (by decide : (4 : Fin 5) ≠ 3))
    calc gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 4) * gammaR (f 3)
        = gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * (gammaR (f 4) * gammaR (f 3)) := by
          simp only [Matrix.mul_assoc]
      _ = gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * (-(gammaR (f 3) * gammaR (f 4))) := by
          rw [hanti]
      _ = -(gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hconj : ∀ (p q r s : Fin 5),
      (∀ g : Fin 5 → Fin 5, Function.Injective g →
        gammaR (g (Equiv.swap p q 0)) * gammaR (g (Equiv.swap p q 1)) *
        gammaR (g (Equiv.swap p q 2)) * gammaR (g (Equiv.swap p q 3)) *
        gammaR (g (Equiv.swap p q 4)) =
        -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4))) →
      (∀ g : Fin 5 → Fin 5, Function.Injective g →
        gammaR (g (Equiv.swap r s 0)) * gammaR (g (Equiv.swap r s 1)) *
        gammaR (g (Equiv.swap r s 2)) * gammaR (g (Equiv.swap r s 3)) *
        gammaR (g (Equiv.swap r s 4)) =
        -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4))) →
      ∀ g : Fin 5 → Fin 5, Function.Injective g →
        gammaR (g (Equiv.swap (Equiv.swap r s p) (Equiv.swap r s q) 0)) *
        gammaR (g (Equiv.swap (Equiv.swap r s p) (Equiv.swap r s q) 1)) *
        gammaR (g (Equiv.swap (Equiv.swap r s p) (Equiv.swap r s q) 2)) *
        gammaR (g (Equiv.swap (Equiv.swap r s p) (Equiv.swap r s q) 3)) *
        gammaR (g (Equiv.swap (Equiv.swap r s p) (Equiv.swap r s q) 4)) =
        -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := by
    intro p q r s hpq hrs g hg
    let e1 := Equiv.swap r s
    let e2 := Equiv.swap p q
    have heq : ∀ x : Fin 5, Equiv.swap (e1 p) (e1 q) x = e1 (e2 (e1 x)) := fun x => by
      have h1 : e1 * e2 * e1 = Equiv.swap (e1 p) (e1 q) := by
        ext y; simp only [e1, e2, Equiv.Perm.mul_apply]
        by_cases h1 : y = Equiv.swap r s p
        · subst h1; simp
        · by_cases h2 : y = Equiv.swap r s q
          · subst h2; simp
          · have h1' : Equiv.swap r s y ≠ p := fun hc => h1 (by rw [← hc, Equiv.swap_apply_self])
            have h2' : Equiv.swap r s y ≠ q := fun hc => h2 (by rw [← hc, Equiv.swap_apply_self])
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      rw [← h1]; rfl
    change gammaR (g (Equiv.swap (e1 p) (e1 q) 0)) * gammaR (g (Equiv.swap (e1 p) (e1 q) 1)) *
      gammaR (g (Equiv.swap (e1 p) (e1 q) 2)) * gammaR (g (Equiv.swap (e1 p) (e1 q) 3)) *
      gammaR (g (Equiv.swap (e1 p) (e1 q) 4)) = _
    simp_rw [heq]
    have h1 := hrs (fun x => g (e1 (e2 x))) (hg.comp (e1.injective.comp e2.injective))
    have h2 := hpq (fun x => g (e1 x)) (hg.comp e1.injective)
    have h3 := hrs g hg
    rw [h1, h2, h3, neg_neg]
  have h01 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 0 1 0)) * gammaR (g (Equiv.swap 0 1 1)) *
      gammaR (g (Equiv.swap 0 1 2)) * gammaR (g (Equiv.swap 0 1 3)) *
      gammaR (g (Equiv.swap 0 1 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    simpa only [show Equiv.swap (0 : Fin 5) 1 0 = 1 by decide,
      show Equiv.swap (0 : Fin 5) 1 1 = 0 by decide, show Equiv.swap (0 : Fin 5) 1 2 = 2 by decide,
      show Equiv.swap (0 : Fin 5) 1 3 = 3 by decide, show Equiv.swap (0 : Fin 5) 1 4 = 4 by decide]
      using hswap01 g hg
  have h12 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 1 2 0)) * gammaR (g (Equiv.swap 1 2 1)) *
      gammaR (g (Equiv.swap 1 2 2)) * gammaR (g (Equiv.swap 1 2 3)) *
      gammaR (g (Equiv.swap 1 2 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    simpa only [show Equiv.swap (1 : Fin 5) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 5) 2 1 = 2 by decide, show Equiv.swap (1 : Fin 5) 2 2 = 1 by decide,
      show Equiv.swap (1 : Fin 5) 2 3 = 3 by decide, show Equiv.swap (1 : Fin 5) 2 4 = 4 by decide]
      using hswap12 g hg
  have h23 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 2 3 0)) * gammaR (g (Equiv.swap 2 3 1)) *
      gammaR (g (Equiv.swap 2 3 2)) * gammaR (g (Equiv.swap 2 3 3)) *
      gammaR (g (Equiv.swap 2 3 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    simpa only [show Equiv.swap (2 : Fin 5) 3 0 = 0 by decide,
      show Equiv.swap (2 : Fin 5) 3 1 = 1 by decide, show Equiv.swap (2 : Fin 5) 3 2 = 3 by decide,
      show Equiv.swap (2 : Fin 5) 3 3 = 2 by decide, show Equiv.swap (2 : Fin 5) 3 4 = 4 by decide]
      using hswap23 g hg
  have h34 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 3 4 0)) * gammaR (g (Equiv.swap 3 4 1)) *
      gammaR (g (Equiv.swap 3 4 2)) * gammaR (g (Equiv.swap 3 4 3)) *
      gammaR (g (Equiv.swap 3 4 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    simpa only [show Equiv.swap (3 : Fin 5) 4 0 = 0 by decide,
      show Equiv.swap (3 : Fin 5) 4 1 = 1 by decide, show Equiv.swap (3 : Fin 5) 4 2 = 2 by decide,
      show Equiv.swap (3 : Fin 5) 4 3 = 4 by decide, show Equiv.swap (3 : Fin 5) 4 4 = 3 by decide]
      using hswap34 g hg
  have h02 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 0 2 0)) * gammaR (g (Equiv.swap 0 2 1)) *
      gammaR (g (Equiv.swap 0 2 2)) * gammaR (g (Equiv.swap 0 2 3)) *
      gammaR (g (Equiv.swap 0 2 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 0 1 1 2 h01 h12 g hg
    rwa [show Equiv.swap (1 : Fin 5) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 5) 2 1 = 2 by decide] at h
  have h13 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 1 3 0)) * gammaR (g (Equiv.swap 1 3 1)) *
      gammaR (g (Equiv.swap 1 3 2)) * gammaR (g (Equiv.swap 1 3 3)) *
      gammaR (g (Equiv.swap 1 3 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 1 2 2 3 h12 h23 g hg
    rwa [show Equiv.swap (2 : Fin 5) 3 1 = 1 by decide,
      show Equiv.swap (2 : Fin 5) 3 2 = 3 by decide] at h
  have h24 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 2 4 0)) * gammaR (g (Equiv.swap 2 4 1)) *
      gammaR (g (Equiv.swap 2 4 2)) * gammaR (g (Equiv.swap 2 4 3)) *
      gammaR (g (Equiv.swap 2 4 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 2 3 3 4 h23 h34 g hg
    rwa [show Equiv.swap (3 : Fin 5) 4 2 = 2 by decide,
      show Equiv.swap (3 : Fin 5) 4 3 = 4 by decide] at h
  have h03 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 0 3 0)) * gammaR (g (Equiv.swap 0 3 1)) *
      gammaR (g (Equiv.swap 0 3 2)) * gammaR (g (Equiv.swap 0 3 3)) *
      gammaR (g (Equiv.swap 0 3 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 0 2 2 3 h02 h23 g hg
    rwa [show Equiv.swap (2 : Fin 5) 3 0 = 0 by decide,
      show Equiv.swap (2 : Fin 5) 3 2 = 3 by decide] at h
  have h14 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 1 4 0)) * gammaR (g (Equiv.swap 1 4 1)) *
      gammaR (g (Equiv.swap 1 4 2)) * gammaR (g (Equiv.swap 1 4 3)) *
      gammaR (g (Equiv.swap 1 4 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 1 3 3 4 h13 h34 g hg
    rwa [show Equiv.swap (3 : Fin 5) 4 1 = 1 by decide,
      show Equiv.swap (3 : Fin 5) 4 3 = 4 by decide] at h
  have h04 : ∀ g : Fin 5 → Fin 5, Function.Injective g →
      gammaR (g (Equiv.swap 0 4 0)) * gammaR (g (Equiv.swap 0 4 1)) *
      gammaR (g (Equiv.swap 0 4 2)) * gammaR (g (Equiv.swap 0 4 3)) *
      gammaR (g (Equiv.swap 0 4 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := fun g hg => by
    have h := hconj 0 3 3 4 h03 h34 g hg
    rwa [show Equiv.swap (3 : Fin 5) 4 0 = 0 by decide,
      show Equiv.swap (3 : Fin 5) 4 3 = 4 by decide] at h
  have hsw_any : ∀ (i j : Fin 5), i ≠ j → ∀ (g : Fin 5 → Fin 5), Function.Injective g →
      gammaR (g (Equiv.swap i j 0)) * gammaR (g (Equiv.swap i j 1)) *
      gammaR (g (Equiv.swap i j 2)) * gammaR (g (Equiv.swap i j 3)) *
      gammaR (g (Equiv.swap i j 4)) =
      -(gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3) * gammaR (g 4)) := by
    intro i j hij g hg
    wlog hlt : i < j generalizing i j
    · rw [Equiv.swap_comm]
      exact this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    rw [Fin.lt_def] at hlt; dsimp only at hlt
    have hi03 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi03 with rfl | rfl | rfl | rfl
    · have hj14 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj14 with rfl | rfl | rfl | rfl
      · exact h01 g hg
      · exact h02 g hg
      · exact h03 g hg
      · exact h04 g hg
    · have hj24 : j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj24 with rfl | rfl | rfl
      · exact h12 g hg
      · exact h13 g hg
      · exact h14 g hg
    · have hj34 : j = 3 ∨ j = 4 := by omega
      rcases hj34 with rfl | rfl
      · exact h23 g hg
      · exact h24 g hg
    · have hj4 : j = 4 := by omega
      subst hj4; exact h34 g hg
  let P : Equiv.Perm (Fin 5) → Prop := fun σ =>
    gammaR (σ 0) * gammaR (σ 1) * gammaR (σ 2) * gammaR (σ 3) * gammaR (σ 4) =
      -((Equiv.Perm.sign σ : ℤ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
  have h1 : P 1 := by simp [P, gammaR_prod5]
  refine Equiv.Perm.swap_induction_on τ h1 fun σ i j hij hσ => ?_
  have heq : Equiv.swap i j * σ = σ * Equiv.swap (σ.symm i) (σ.symm j) := by
    ext x; simp only [Equiv.Perm.mul_apply]
    by_cases h1 : x = σ.symm i
    · subst h1; simp
    · by_cases h2 : x = σ.symm j
      · subst h2; simp
      · have h1' : σ x ≠ i := fun hc => h1 (by rw [← hc, Equiv.symm_apply_apply])
        have h2' : σ x ≠ j := fun hc => h2 (by rw [← hc, Equiv.symm_apply_apply])
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  rw [heq]
  have hij' : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij',
    Units.val_neg, mul_neg, mul_one, Int.cast_neg, neg_neg]
  rw [hsw_any (σ.symm i) (σ.symm j) hij' σ σ.injective, hσ, neg_smul, neg_neg]

lemma trace_gammaR_mul5_eq (f : Fin 5 → Fin 5) :
    (gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)).trace =
      if h : Function.Bijective f then
        -8 * ((Equiv.Perm.sign (Equiv.ofBijective f h) : ℤ) : ℝ)
      else 0 := by
  by_cases h : Function.Bijective f
  · rw [dif_pos h]
    let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f h
    have hτ : ∀ k, τ k = f k := fun _ => rfl
    simp_rw [← hτ]
    rw [gammaR_perm_prod τ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  · rw [dif_neg h]
    have hninj : ¬Function.Injective f := fun hi => h (Finite.injective_iff_bijective.mp hi)
    have hex : ∃ a b : Fin 5, a < b ∧ f a = f b := by
      by_contra hall; push Not at hall
      apply hninj; intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hall a b hlt hab)
      · rfl
      · exact False.elim (hall b a hgt hab.symm)
    obtain ⟨a, b, hab, hfab⟩ := hex
    have hcyc : ∀ A B C D E : Matrix (Fin 8) (Fin 8) ℝ,
        (A * B * C * D * E).trace = (B * C * D * E * A).trace := fun A B C D E => by
      calc (A * B * C * D * E).trace
          = (A * (B * C * D * E)).trace := by simp only [Matrix.mul_assoc]
        _ = (B * C * D * E * A).trace := Matrix.trace_mul_comm A _
    have hcancel_adj : ∀ x y z w : Fin 5,
        (gammaR x * gammaR x * gammaR y * gammaR z * gammaR w).trace = 0 := fun x y z w => by
      rw [gammaR_sq, one_mul]; exact trace_gammaR_mul3 y z w
    have hcancel_gap1 : ∀ x y z w : Fin 5,
        (gammaR x * gammaR y * gammaR x * gammaR z * gammaR w).trace = 0 := fun x y z w => by
      by_cases hxy : x = y
      · subst hxy; exact hcancel_adj x x z w
      · rw [Matrix.mul_assoc (gammaR x), gammaR_anti (Ne.symm hxy)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, ← Matrix.mul_assoc]
        rw [hcancel_adj, neg_zero]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    rw [Fin.lt_def] at hab; dsimp only at hab
    have ha03 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha03 with rfl | rfl | rfl | rfl
    · have hb14 : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases hb14 with rfl | rfl | rfl | rfl
      · change f 0 = f 1 at hfab; rw [← hfab]; exact hcancel_adj _ _ _ _
      · change f 0 = f 2 at hfab; rw [← hfab]; exact hcancel_gap1 _ _ _ _
      · change f 0 = f 3 at hfab; rw [hcyc, hcyc, hcyc, ← hfab]; exact hcancel_gap1 _ _ _ _
      · change f 0 = f 4 at hfab; rw [hcyc, hcyc, hcyc, hcyc, ← hfab]; exact hcancel_adj _ _ _ _
    · have hb24 : b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases hb24 with rfl | rfl | rfl
      · change f 1 = f 2 at hfab; rw [hcyc, ← hfab]; exact hcancel_adj _ _ _ _
      · change f 1 = f 3 at hfab; rw [hcyc, ← hfab]; exact hcancel_gap1 _ _ _ _
      · change f 1 = f 4 at hfab; rw [hcyc, hcyc, hcyc, hcyc, ← hfab]; exact hcancel_gap1 _ _ _ _
    · have hb34 : b = 3 ∨ b = 4 := by omega
      rcases hb34 with rfl | rfl
      · change f 2 = f 3 at hfab; rw [hcyc, hcyc, ← hfab]; exact hcancel_adj _ _ _ _
      · change f 2 = f 4 at hfab; rw [hcyc, hcyc, ← hfab]; exact hcancel_gap1 _ _ _ _
    · have hb4 : b = 4 := by omega
      subst hb4; change f 3 = f 4 at hfab; rw [hcyc, hcyc, hcyc, ← hfab]; exact hcancel_adj _ _ _ _

lemma trace_gammaR_mul4_alt (M : Fin 4 → Fin 5 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∑ i, M (σ 0) i • gammaR i) * (∑ i, M (σ 1) i • gammaR i) *
       (∑ i, M (σ 2) i • gammaR i) * (∑ i, M (σ 3) i • gammaR i)).trace) = 0 := by
  -- Every 4-tuple of distinct indices has trace 0, and repeated indices cancel by σ.
  have htr4_dist : ∀ i0 i1 i2 i3 : Fin 5,
      i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      (gammaR i0 * gammaR i1 * gammaR i2 * gammaR i3).trace = 0 := by
    intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
    have hlt : ({i0, i1, i2, i3} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      have hle : ({i0, i1, i2, i3} : Finset (Fin 5)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      have hu : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
      omega
    obtain ⟨i4, _, hi4⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi4
    let f : Fin 5 → Fin 5 := ![i0, i1, i2, i3, i4]
    have hbij : Function.Bijective f := by
      rw [← Finite.injective_iff_bijective]
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
    let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f hbij
    have hprod := gammaR_perm_prod τ
    have h4 : gammaR i0 * gammaR i1 * gammaR i2 * gammaR i3 =
        -((Equiv.Perm.sign τ : ℤ) : ℝ) • gammaR i4 := by
      have hm := congr_arg (· * gammaR i4) hprod
      have hτ0 : τ 0 = i0 := rfl; have hτ1 : τ 1 = i1 := rfl; have hτ2 : τ 2 = i2 := rfl
      have hτ3 : τ 3 = i3 := rfl; have hτ4 : τ 4 = i4 := rfl
      rw [hτ0, hτ1, hτ2, hτ3, hτ4, Matrix.mul_assoc _ (gammaR i4), gammaR_sq, mul_one] at hm
      simpa [Matrix.neg_mul, Matrix.smul_mul] using hm
    rw [h4, Matrix.trace_smul, gammaR_tr, smul_zero]
  -- Expand into ∑ g : Fin 4 → Fin 5 and commute sums
  have h4 : ∀ F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ i3 : Fin 5, ∑ i2 : Fin 5, ∑ i1 : Fin 5, ∑ i0 : Fin 5, F i0 i1 i2 i3) =
      ∑ g : Fin 4 → Fin 5, F (g 0) (g 1) (g 2) (g 3) := by
    intro F
    let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
      { toFun := fun ⟨d, c, b, a⟩ => ![a, b, c, d]
        invFun := fun g => (g 3, g 2, g 1, g 0)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun g => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    rfl
  have hexp : ∀ σ : Equiv.Perm (Fin 4),
      ((∑ i, M (σ 0) i • gammaR i) * (∑ i, M (σ 1) i • gammaR i) *
       (∑ i, M (σ 2) i • gammaR i) * (∑ i, M (σ 3) i • gammaR i)).trace =
      ∑ g : Fin 4 → Fin 5,
        (M (σ 0) (g 0) * (M (σ 1) (g 1) * (M (σ 2) (g 2) * (M (σ 3) (g 3) *
          (gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3)).trace)))) := by
    intro σ
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i3 _ => Finset.sum_congr rfl fun i2 _ =>
      Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i0 _ => by ring).trans
      (h4 fun i0 i1 i2 i3 => M (σ 0) i0 * (M (σ 1) i1 * (M (σ 2) i2 * (M (σ 3) i3 *
        (gammaR i0 * gammaR i1 * gammaR i2 * gammaR i3).trace))))
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hinj : Function.Injective g
  · refine Finset.sum_eq_zero fun σ _ => ?_
    rw [htr4_dist (g 0) (g 1) (g 2) (g 3)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
    ring
  · have hex : ∃ a b : Fin 4, a ≠ b ∧ g a = g b := by
      by_contra hall; push Not at hall
      exact hinj fun a b hab => by by_contra hne; exact hall a b hne hab
    obtain ⟨a, b, hab, hgab⟩ := hex
    let sw : Equiv.Perm (Fin 4) := Equiv.swap a b
    have hneg : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M (σ 0) (g 0) * (M (σ 1) (g 1) * (M (σ 2) (g 2) * (M (σ 3) (g 3) *
          (gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3)).trace))))) =
        -(∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M (σ 0) (g 0) * (M (σ 1) (g 1) * (M (σ 2) (g 2) * (M (σ 3) (g 3) *
          (gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3)).trace))))) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulRight sw)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, sw, Equiv.Perm.sign_swap hab,
        Units.val_neg, mul_neg, mul_one, Int.cast_neg]
      have hprod : M ((σ * Equiv.swap a b) 0) (g 0) * (M ((σ * Equiv.swap a b) 1) (g 1) *
          (M ((σ * Equiv.swap a b) 2) (g 2) * M ((σ * Equiv.swap a b) 3) (g 3))) =
          M (σ 0) (g 0) * (M (σ 1) (g 1) * (M (σ 2) (g 2) * M (σ 3) (g 3))) := by
        have hp1 : (∏ r : Fin 4, M (σ (Equiv.swap a b r)) (g r)) =
            ∏ r : Fin 4, M (σ r) (g r) := by
          have h1 : ∀ r : Fin 4, g (Equiv.swap a b r) = g r := fun r => by
            by_cases hra : r = a
            · subst hra; simp [hgab]
            · by_cases hrb : r = b
              · subst hrb; simp [hgab]
              · simp [Equiv.swap_apply_of_ne_of_ne hra hrb]
          conv_lhs =>
            arg 2; ext r; rw [← h1 r]
          exact Equiv.prod_comp (Equiv.swap a b) (fun r => M (σ r) (g r))
        simpa [Fin.prod_univ_four, Equiv.Perm.mul_apply, mul_assoc] using hp1
      have h1 : M ((σ * Equiv.swap a b) 0) (g 0) * (M ((σ * Equiv.swap a b) 1) (g 1) *
          (M ((σ * Equiv.swap a b) 2) (g 2) * (M ((σ * Equiv.swap a b) 3) (g 3) *
            (gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3)).trace))) =
          (M ((σ * Equiv.swap a b) 0) (g 0) * (M ((σ * Equiv.swap a b) 1) (g 1) *
            (M ((σ * Equiv.swap a b) 2) (g 2) * M ((σ * Equiv.swap a b) 3) (g 3)))) *
            (gammaR (g 0) * gammaR (g 1) * gammaR (g 2) * gammaR (g 3)).trace := by ring
      rw [h1, hprod]; ring
    linarith

lemma trace_five_linear_gammaR (M : Matrix (Fin 5) (Fin 5) ℝ) :
    ((∑ j, M 0 j • gammaR j) * (∑ j, M 1 j • gammaR j) * (∑ j, M 2 j • gammaR j) *
     (∑ j, M 3 j • gammaR j) * (∑ j, M 4 j • gammaR j)).trace = -8 * M.det := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have h5 : ∀ F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ i4 : Fin 5, ∑ i3 : Fin 5, ∑ i2 : Fin 5, ∑ i1 : Fin 5, ∑ i0 : Fin 5, F i0 i1 i2 i3 i4) =
      ∑ f : Fin 5 → Fin 5, F (f 0) (f 1) (f 2) (f 3) (f 4) := by
    intro F
    let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 → Fin 5) :=
      { toFun := fun ⟨e, d, c, b, a⟩ => ![a, b, c, d, e]
        invFun := fun f => (f 4, f 3, f 2, f 1, f 0)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    rfl
  have hrew : (∑ x : Fin 5, ∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, ∑ x_4 : Fin 5,
      M 4 x * (M 3 x_1 * (M 2 x_2 * (M 1 x_3 * (M 0 x_4 *
        (gammaR x_4 * gammaR x_3 * gammaR x_2 * gammaR x_1 * gammaR x).trace))))) =
      ∑ f : Fin 5 → Fin 5,
        M 0 (f 0) * (M 1 (f 1) * (M 2 (f 2) * (M 3 (f 3) * (M 4 (f 4) *
          (gammaR (f 0) * gammaR (f 1) * gammaR (f 2) * gammaR (f 3) * gammaR (f 4)).trace)))) :=
    (Finset.sum_congr rfl fun i4 _ => Finset.sum_congr rfl fun i3 _ =>
      Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i1 _ =>
      Finset.sum_congr rfl fun i0 _ => by ring).trans
      (h5 fun i0 i1 i2 i3 i4 => M 0 i0 * (M 1 i1 * (M 2 i2 * (M 3 i3 * (M 4 i4 *
        (gammaR i0 * gammaR i1 * gammaR i2 * gammaR i3 * gammaR i4).trace)))))
  rw [hrew]
  simp_rw [trace_gammaR_mul5_eq]
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := Function.Bijective) (fun f _ hne => by
    by_contra hnb; apply hne; rw [dif_neg hnb]; ring)]
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ => Finset.mem_univ _)
    (fun f1 hf1 f2 hf2 heq => funext fun i => congr_arg (fun σ : Equiv.Perm (Fin 5) => σ i) heq)
    (fun τ _ => ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩,
      Equiv.ext fun _ => rfl⟩)
    (fun f hf => ?_)
  have hbij := (Finset.mem_filter.mp hf).2
  rw [dif_pos hbij]
  have hprod : (∏ i : Fin 5, Mᵀ ((Equiv.ofBijective f hbij) i) i) =
      M 0 (f 0) * (M 1 (f 1) * (M 2 (f 2) * (M 3 (f 3) * M 4 (f 4)))) := by
    simp [Fin.prod_univ_five, Matrix.transpose_apply, mul_assoc]
  rw [hprod]; ring

/-- The quaternionic Hopf projection `P_H(x) = (1/2) (I_8 + ∑ x_i Γ_i)`. -/
noncomputable def hopfProj (x : Fin 5 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 8) (Fin 8) ℝ) + ∑ i : Fin 5, x i • gammaR i)

lemma hopfProj_idem {x : Fin 5 → ℝ} (hx : ∑ i : Fin 5, (x i) ^ 2 = 1) :
    hopfProj x * hopfProj x = hopfProj x := by
  let S : Matrix (Fin 8) (Fin 8) ℝ := ∑ i : Fin 5, x i • gammaR i
  have hSsq : S * S = 1 := by
    dsimp only [S]; rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    have hsplit : ∀ i : Fin 5, ∑ j : Fin 5, (x i • gammaR i) * (x j • gammaR j) =
        (x i ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
        (∑ j ∈ Finset.univ.filter (fun j => i < j), (x i * x j) • (gammaR i * gammaR j)) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), (x i * x j) • (gammaR i * gammaR j)) := by
      intro i
      have hlt_eq : (Finset.univ : Finset (Fin 5)) =
          insert i ((Finset.univ.filter (fun j => i < j)) ∪
            (Finset.univ.filter (fun j => j < i))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 5 => i < j))
          (Finset.univ.filter (fun j => j < i)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
      conv_lhs => rw [hlt_eq]
      rw [Finset.sum_insert (by simp), Finset.sum_union hdisj, add_assoc]
      have hmul : ∀ a b : Fin 5, (x a • gammaR a) * (x b • gammaR b) =
          (x a * x b) • (gammaR a * gammaR b) := fun a b => by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp_rw [hmul, gammaR_sq, ← sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j => j < i),
        (x i * x j) • (gammaR i * gammaR j)) =
        ∑ j : Fin 5, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          (x i * x j) • (gammaR i * gammaR j) := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [add_assoc, hswap, ← Finset.sum_add_distrib]
    have hoff : (∑ i : Fin 5,
        ((∑ j ∈ Finset.univ.filter (fun j => i < j), (x i * x j) • (gammaR i * gammaR j)) +
         (∑ j ∈ Finset.univ.filter (fun j => i < j),
           (x j * x i) • (gammaR j * gammaR i)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [gammaR_anti (ne_of_lt hij), mul_comm (x j) (x i), smul_neg, neg_add_cancel]
    rw [hoff, add_zero, ← Finset.sum_smul, hx, one_smul]
  dsimp only [hopfProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 + S) * (1 + S) = (2 : ℝ) • (1 + S) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hSsq, smul_add, two_smul, two_smul]
    abel
  change ((1 / 2 : ℝ) * (1 / 2)) • ((1 + S) * (1 + S)) = (1 / 2 : ℝ) • (1 + S)
  rw [h1, smul_smul]; norm_num

lemma hopfProj_trace (x : Fin 5 → ℝ) : (hopfProj x).trace = 4 := by
  simp only [hopfProj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_sum, gammaR_tr, Fintype.card_fin, smul_eq_mul]
  norm_num

def matrixLE (α β : Type*) : Matrix α β ℝ ≃ₗ[ℝ] (α → β → ℝ) where
  toFun M := M
  invFun M := M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def matrixCLE (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℝ ≃L[ℝ] (α → β → ℝ) :=
  (matrixLE α β).toContinuousLinearEquiv

lemma contDiffAt_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {A : E → Matrix α β ℝ} {x : E} :
    ContDiffAt ℝ ⊤ A x ↔ ∀ i j, ContDiffAt ℝ ⊤ (fun y => A y i j) x := by
  constructor
  · intro h i j
    have h1 : ContDiffAt ℝ ⊤ (fun y => matrixCLE α β (A y)) x :=
      (matrixCLE α β).contDiff.contDiffAt.comp x h
    exact (contDiffAt_pi.mp ((contDiffAt_pi.mp h1) i)) j
  · intro h
    have h1 : ContDiffAt ℝ ⊤ (fun y => (matrixCLE α β) (A y)) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j
    have h2 := (matrixCLE α β).symm.contDiff.contDiffAt.comp x h1
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

lemma contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {A : E → Matrix α β ℝ} :
    ContDiff ℝ ⊤ A ↔ ∀ i j, ContDiff ℝ ⊤ (fun y => A y i j) := by
  simp only [contDiff_iff_contDiffAt, contDiffAt_matrix_iff]
  exact ⟨fun h i j x => h x i j, fun h x i j => h i j x⟩

lemma contDiff_hopfProj : ContDiff ℝ ⊤ hopfProj := by
  unfold hopfProj
  refine (contDiff_const (c := (1 / 2 : ℝ))).smul
    ((contDiff_const (c := (1 : Matrix (Fin 8) (Fin 8) ℝ))).add ?_)
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul (contDiff_const (c := gammaR i))

/-! #### Stone-Weierstrass smooth approximation on S⁴ -/

lemma exists_smooth_approx_S4 (f : S4 → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : (Fin 5 → ℝ) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ x : S4, |F x.1 - f x| < ε := by
  let _ : CompactSpace S4 := compactSpace_S4
  let gen : Set C(S4, ℝ) := Set.range fun i : Fin 5 =>
    ⟨fun x : S4 => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(S4, ℝ) := Algebra.adjoin ℝ gen
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have ⟨i, hi⟩ : ∃ i : Fin 5, x.1 i ≠ y.1 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    refine ⟨_, ⟨⟨fun z : S4 => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩,
      Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fC : C(S4, ℝ) := ⟨f, hf⟩
  have hmem : fC ∈ A.topologicalClosure := by rw [hdense]; trivial
  have hball : ∃ g ∈ A, dist g fC < ε := by
    change fC ∈ closure (A : Set C(S4, ℝ)) at hmem
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hgA, hdist⟩ := hmem ε hε
    exact ⟨g, hgA, by rwa [dist_comm]⟩
  obtain ⟨g, hgA, hgdist⟩ := hball
  have hlift : ∀ h ∈ A, ∃ F : (Fin 5 → ℝ) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ x : S4, F x.1 = h x := by
    intro h hh
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩; exact ⟨fun y => y i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩
    · intro r; exact ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
    · rintro _ _ _ _ ⟨F1, hF1, heq1⟩ ⟨F2, hF2, heq2⟩
      exact ⟨fun y => F1 y + F2 y, hF1.add hF2, fun x => by simp [heq1 x, heq2 x]⟩
    · rintro _ _ _ _ ⟨F1, hF1, heq1⟩ ⟨F2, hF2, heq2⟩
      exact ⟨fun y => F1 y * F2 y, hF1.mul hF2, fun x => by simp [heq1 x, heq2 x]⟩
  obtain ⟨F, hF, hFeq⟩ := hlift g hgA
  refine ⟨F, hF, fun x => ?_⟩
  rw [hFeq x]
  have hle : dist (g x) (fC x) ≤ dist g fC := ContinuousMap.dist_apply_le_dist x
  exact lt_of_le_of_lt (by simpa [Real.dist_eq, fC] using hle) hgdist

lemma exists_smooth_approx_matrix_S4 {α β : Type*} [Fintype α] [Fintype β]
    (M : S4 → Matrix α β ℝ) (hMc : Continuous M) {ε : ℝ} (hε : 0 < ε) :
    ∃ Mt : (Fin 5 → ℝ) → Matrix α β ℝ, ContDiff ℝ ⊤ Mt ∧
      ∀ x : S4, ∀ i j, |Mt x.1 i j - M x i j| < ε := by
  have hex : ∀ i j, ∃ F : (Fin 5 → ℝ) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ x : S4, |F x.1 - M x i j| < ε :=
    fun i j => exists_smooth_approx_S4 (fun x => M x i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hMc)) hε
  choose F hFc hFb using hex
  refine ⟨fun y i j => F i j y, contDiff_matrix_iff.mpr hFc, fun x i j => hFb i j x⟩

lemma contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : E → Matrix α β ℝ} {B : E → Matrix β γ ℝ} {x : E}
    (hA : ContDiffAt ℝ ⊤ A x) (hB : ContDiffAt ℝ ⊤ B x) :
    ContDiffAt ℝ ⊤ (fun y => A y * B y) x := by
  rw [contDiffAt_matrix_iff]; intro i j
  have hEq : (fun y => (A y * B y) i j) = fun y => ∑ k : β, A y i k * B y k j := by
    ext y; exact Matrix.mul_apply
  rw [hEq]
  exact ContDiffAt.sum fun k _ =>
    (contDiffAt_matrix_iff.mp hA i k).mul (contDiffAt_matrix_iff.mp hB k j)

lemma contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] [DecidableEq α] {A : E → Matrix α α ℝ} {x : E}
    (hA : ContDiffAt ℝ ⊤ A x) :
    ContDiffAt ℝ ⊤ (fun y => (A y).det) x := by
  have hEq : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, A y (σ i) i := by
    ext y; exact Matrix.det_apply' (A y)
  rw [hEq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ s : Finset α, ContDiffAt ℝ ⊤ (fun y => ∏ i ∈ s, A y (σ i) i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a S ha ih =>
      have heq : (fun y => ∏ i ∈ insert a S, A y (σ i) i) =
          fun y => A y (σ a) a * ∏ i ∈ S, A y (σ i) i := by
        ext y; exact Finset.prod_insert ha
      rw [heq]
      exact (contDiffAt_matrix_iff.mp hA (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffAt_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] [DecidableEq α] {A : E → Matrix α α ℝ} {x : E}
    (hA : ContDiffAt ℝ ⊤ A x) :
    ContDiffAt ℝ ⊤ (fun y => (A y).adjugate) x := by
  rw [contDiffAt_matrix_iff]; intro i j
  have hEq : (fun y => (A y).adjugate i j) =
      fun y => ((A y).updateRow j (Pi.single i 1)).det := by
    ext y; exact Matrix.adjugate_apply (A y) i j
  rw [hEq]
  refine contDiffAt_matrix_det ?_
  rw [contDiffAt_matrix_iff]; intro r c
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hr]
    exact contDiffAt_matrix_iff.mp hA r c

/-! #### 5-axis partial derivatives and Chern-Weil 4-form divergence identity -/

noncomputable def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin 5 → ℝ) → E) (k : Fin 5) (u : Fin 5 → ℝ) : E :=
  fderiv ℝ F u (Pi.single k 1)

lemma contDiff_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 5 → ℝ) → E} (hF : ContDiff ℝ ⊤ F) (k : Fin 5) :
    ContDiff ℝ ⊤ (pd F k) :=
  (hF.fderiv_right le_top).clm_apply contDiff_const

lemma pd_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 5 → ℝ) → E} (hF : ContDiff ℝ ⊤ F) (i j : Fin 5) (u : Fin 5 → ℝ) :
    pd (pd F i) j u = pd (pd F j) i u := by
  dsimp only [pd]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (hF.fderiv_right (m := (⊤ : WithTop ℕ∞)) le_top).differentiable (by simp) u
  have h1 : fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) u (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ F) u (Pi.single j 1) (Pi.single i 1) := by
    have hev : (fun y => fderiv ℝ F y (Pi.single i 1)) =
        (ContinuousLinearMap.apply ℝ E (Pi.single i 1)) ∘ (fderiv ℝ F) := rfl
    rw [hev, fderiv_comp u (ContinuousLinearMap.differentiableAt _) hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have h2 : fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1)) u (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ F) u (Pi.single i 1) (Pi.single j 1) := by
    have hev : (fun y => fderiv ℝ F y (Pi.single j 1)) =
        (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ (fderiv ℝ F) := rfl
    rw [hev, fderiv_comp u (ContinuousLinearMap.differentiableAt _) hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have heq : ∀ k, pd F k = fun y => fderiv ℝ F y (Pi.single k 1) := fun _ => rfl
  rw [heq i, heq j, h1, h2]
  have hsym := (hF.contDiffAt (x := u)).isSymmSndFDerivAt (n := (⊤ : WithTop ℕ∞)) (by simp)
  exact hsym.eq (Pi.single j 1) (Pi.single i 1)

lemma hasDerivAt_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 5 → ℝ) → E} (hF : ContDiff ℝ ⊤ F) (u : Fin 5 → ℝ) (k : Fin 5) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (Function.update u k s)) (pd F k (Function.update u k t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => Function.update u k s) (Pi.single k 1) t := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id t
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]; exact hasDerivAt_const t _
  have hf : HasFDerivAt F (fderiv ℝ F (Function.update u k t)) (Function.update u k t) :=
    (hF.differentiable (by simp) (Function.update u k t)).hasFDerivAt
  simpa [pd, Function.comp_def] using hf.comp_hasDerivAt t hlin

lemma pd_apply {ι : Type*} [Fintype ι] {F : (Fin 5 → ℝ) → (ι → ℝ)}
    (hF : ContDiff ℝ ⊤ F) (k : Fin 5) (u : Fin 5 → ℝ) (i : ι) :
    pd F k u i = pd (fun y => F y i) k u := by
  dsimp only [pd]
  have h1 := fderiv_pi (fun j => ((contDiff_pi.mp hF) j).differentiable (by simp) u)
  rw [h1]; rfl

lemma pd_matrix_entry {α β : Type*} [Fintype α] [Fintype β]
    {F : (Fin 5 → ℝ) → Matrix α β ℝ} (hF : ContDiff ℝ ⊤ F) (k : Fin 5) (u : Fin 5 → ℝ)
    (i : α) (j : β) :
    pd F k u i j = pd (fun y => F y i j) k u := by
  let L : Matrix α β ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp (matrixCLE α β).toContinuousLinearMap)
  have h1 : (fun y => F y i j) = L ∘ F := rfl
  dsimp only [pd]
  have hd : HasFDerivAt (L ∘ F) (L.comp (fderiv ℝ F u)) u :=
    L.hasFDerivAt.comp u (hF.differentiable (by simp) u).hasFDerivAt
  rw [h1, hd.fderiv]
  rfl

lemma pd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : (Fin 5 → ℝ) → E} (hF : ContDiff ℝ ⊤ F) (hG : ContDiff ℝ ⊤ G)
    (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => F y + G y) k u = pd F k u + pd G k u := by
  dsimp only [pd]
  have h := ((hF.differentiable (by simp) u).hasFDerivAt.add
    (hG.differentiable (by simp) u).hasFDerivAt).fderiv
  change fderiv ℝ (F + G) u (Pi.single k 1) = _
  rw [h]; rfl

lemma pd_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : (Fin 5 → ℝ) → E} (hF : ContDiff ℝ ⊤ F) (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => c • F y) k u = c • pd F k u := by
  dsimp only [pd]
  have h := ((hF.differentiable (by simp) u).hasFDerivAt.const_smul c).fderiv
  change fderiv ℝ (c • F) u (Pi.single k 1) = _
  rw [h]; rfl

lemma pd_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → (Fin 5 → ℝ) → E} (hF : ∀ i ∈ s, ContDiff ℝ ⊤ (F i))
    (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => ∑ i ∈ s, F i y) k u = ∑ i ∈ s, pd (F i) k u := by
  dsimp only [pd]
  rw [fderiv_fun_sum fun i hi => (hF i hi).differentiable (by simp) u]
  simp

lemma pd_mul_real {f g : (Fin 5 → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => f y * g y) k u = pd f k u * g u + f u * pd g k u := by
  dsimp only [pd]
  have h := ((hf.differentiable (by simp) u).hasFDerivAt.mul
    (hg.differentiable (by simp) u).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) u (Pi.single k 1) = _
  rw [h]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma pd_matrix_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : (Fin 5 → ℝ) → Matrix α β ℝ} {B : (Fin 5 → ℝ) → Matrix β γ ℝ}
    (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => A y * B y) k u = pd A k u * B u + A u * pd B k u := by
  have hAB : ContDiff ℝ ⊤ (fun y => A y * B y) :=
    contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hA.contDiffAt hB.contDiffAt
  ext i j
  rw [pd_matrix_entry hAB k u i j, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hEq : (fun y => (A y * B y) i j) = fun y => ∑ l : β, A y i l * B y l j := by
    ext y; exact Matrix.mul_apply
  rw [hEq, pd_sum Finset.univ (fun l _ =>
    (contDiff_matrix_iff.mp hA i l).mul (contDiff_matrix_iff.mp hB l j))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_mul_real (contDiff_matrix_iff.mp hA i l) (contDiff_matrix_iff.mp hB l j),
    pd_matrix_entry hA, pd_matrix_entry hB]

lemma pd_matrix_trace {α : Type*} [Fintype α]
    {A : (Fin 5 → ℝ) → Matrix α α ℝ} (hA : ContDiff ℝ ⊤ A) (k : Fin 5) (u : Fin 5 → ℝ) :
    pd (fun y => (A y).trace) k u = (pd A k u).trace := by
  have hEq : (fun y => (A y).trace) = fun y => ∑ i : α, A y i i := by
    ext y; rfl
  rw [hEq, pd_sum Finset.univ (fun i _ => contDiff_matrix_iff.mp hA i i)]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun i _ => (pd_matrix_entry hA k u i i).symm

lemma trace_five_idem_derivs {α : Type*} [Fintype α] [DecidableEq α]
    (H A0 A1 A2 A3 A4 : Matrix α α ℝ)
    (hHi : H * H = H)
    (h0 : H * A0 + A0 * H = A0) (h1 : H * A1 + A1 * H = A1)
    (h2 : H * A2 + A2 * H = A2) (h3 : H * A3 + A3 * H = A3)
    (h4 : H * A4 + A4 * H = A4) :
    (A0 * A1 * A2 * A3 * A4).trace = 0 := by
  have hflip1 : ∀ A, H * A + A * H = A → H * A = A * (1 - H) := fun A hA => by
    rw [Matrix.mul_sub, mul_one]; exact eq_sub_of_add_eq hA
  have hflip2 : ∀ A, H * A + A * H = A → (1 - H) * A = A * H := fun A hA => by
    rw [Matrix.sub_mul, one_mul]; exact (eq_sub_of_add_eq' hA).symm
  have hmove : H * (A0 * A1 * A2 * A3 * A4) = (A0 * A1 * A2 * A3 * A4) * (1 - H) := by
    calc H * (A0 * A1 * A2 * A3 * A4)
        = (H * A0) * A1 * A2 * A3 * A4 := by simp only [Matrix.mul_assoc]
      _ = A0 * ((1 - H) * A1) * A2 * A3 * A4 := by rw [hflip1 A0 h0]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * (H * A2) * A3 * A4 := by rw [hflip2 A1 h1]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * A2 * ((1 - H) * A3) * A4 := by rw [hflip1 A2 h2]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * A2 * A3 * (H * A4) := by rw [hflip2 A3 h3]; simp only [Matrix.mul_assoc]
      _ = (A0 * A1 * A2 * A3 * A4) * (1 - H) := by rw [hflip1 A4 h4]; simp only [Matrix.mul_assoc]
  have hmove2 : (1 - H) * (A0 * A1 * A2 * A3 * A4) = (A0 * A1 * A2 * A3 * A4) * H := by
    calc (1 - H) * (A0 * A1 * A2 * A3 * A4)
        = ((1 - H) * A0) * A1 * A2 * A3 * A4 := by simp only [Matrix.mul_assoc]
      _ = A0 * (H * A1) * A2 * A3 * A4 := by rw [hflip2 A0 h0]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * ((1 - H) * A2) * A3 * A4 := by rw [hflip1 A1 h1]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * A2 * (H * A3) * A4 := by rw [hflip2 A2 h2]; simp only [Matrix.mul_assoc]
      _ = A0 * A1 * A2 * A3 * ((1 - H) * A4) := by rw [hflip1 A3 h3]; simp only [Matrix.mul_assoc]
      _ = (A0 * A1 * A2 * A3 * A4) * H := by rw [hflip2 A4 h4]; simp only [Matrix.mul_assoc]
  have hH0 : (H * (A0 * A1 * A2 * A3 * A4)).trace = 0 := by
    have h1' : H * (A0 * A1 * A2 * A3 * A4) = H * ((A0 * A1 * A2 * A3 * A4) * (1 - H)) := by
      calc H * (A0 * A1 * A2 * A3 * A4)
          = (H * H) * (A0 * A1 * A2 * A3 * A4) := by rw [hHi]
        _ = H * (H * (A0 * A1 * A2 * A3 * A4)) := by rw [Matrix.mul_assoc]
        _ = H * ((A0 * A1 * A2 * A3 * A4) * (1 - H)) := by rw [hmove]
    rw [h1', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have h0' : (1 - H) * H = 0 := by rw [Matrix.sub_mul, one_mul, hHi, sub_self]
    rw [h0', Matrix.zero_mul, Matrix.trace_zero]
  have h1H0 : ((1 - H) * (A0 * A1 * A2 * A3 * A4)).trace = 0 := by
    have h1i : (1 - H) * (1 - H) = 1 - H := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hHi]; abel
    have h1' : (1 - H) * (A0 * A1 * A2 * A3 * A4) = (1 - H) * ((A0 * A1 * A2 * A3 * A4) * H) := by
      calc (1 - H) * (A0 * A1 * A2 * A3 * A4)
          = ((1 - H) * (1 - H)) * (A0 * A1 * A2 * A3 * A4) := by rw [h1i]
        _ = (1 - H) * ((1 - H) * (A0 * A1 * A2 * A3 * A4)) := by rw [Matrix.mul_assoc]
        _ = (1 - H) * ((A0 * A1 * A2 * A3 * A4) * H) := by rw [hmove2]
    rw [h1', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have h0' : H * (1 - H) = 0 := by rw [Matrix.mul_sub, mul_one, hHi, sub_self]
    rw [h0', Matrix.zero_mul, Matrix.trace_zero]
  have hsum : H * (A0 * A1 * A2 * A3 * A4) + (1 - H) * (A0 * A1 * A2 * A3 * A4) =
      A0 * A1 * A2 * A3 * A4 := by
    rw [← Matrix.add_mul, add_sub_cancel, one_mul]
  rw [← hsum, Matrix.trace_add, hH0, h1H0, add_zero]

/-- The Chern-Weil 4-form `Ω₄(H)` evaluated along 4 coordinate axes `a : Fin 4 → Fin 5`. -/
noncomputable def chern4 {α : Type*} [Fintype α] [DecidableEq α]
    (H : (Fin 5 → ℝ) → Matrix α α ℝ) (a : Fin 4 → Fin 5) (u : Fin 5 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    (H u * pd H (a (σ 0)) u * pd H (a (σ 1)) u * pd H (a (σ 2)) u * pd H (a (σ 3)) u).trace

lemma contDiff_chern4 {α : Type*} [Fintype α] [DecidableEq α]
    {H : (Fin 5 → ℝ) → Matrix α α ℝ} (hH : ContDiff ℝ ⊤ H) (a : Fin 4 → Fin 5) :
    ContDiff ℝ ⊤ (chern4 H a) := by
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hm : ContDiff ℝ ⊤ (fun u =>
      H u * pd H (a (σ 0)) u * pd H (a (σ 1)) u * pd H (a (σ 2)) u * pd H (a (σ 3)) u) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    refine contDiffAt_matrix_mul ?_ (contDiff_pd hH (a (σ 3))).contDiffAt
    refine contDiffAt_matrix_mul ?_ (contDiff_pd hH (a (σ 2))).contDiffAt
    refine contDiffAt_matrix_mul ?_ (contDiff_pd hH (a (σ 1))).contDiffAt
    exact contDiffAt_matrix_mul hH.contDiffAt (contDiff_pd hH (a (σ 0))).contDiffAt
  exact ContDiff.sum fun i _ => contDiff_matrix_iff.mp hm i i

/-- Explicit inverse to `p.succAbove` on `Fin 5`. -/
def predAbove5 (p j : Fin 5) (h : j ≠ p) : Fin 4 :=
  if hj : j.1 < p.1 then ⟨j.1, by omega⟩
  else ⟨j.1 - 1, by
    have h1 := j.2; have h2 := p.2; have h3 : j.1 ≠ p.1 := fun hc => h (Fin.ext hc); omega⟩

lemma predAbove5_succAbove : ∀ (p : Fin 5) (k : Fin 4),
    predAbove5 p (p.succAbove k) (p.succAbove_ne k) = k := by decide

lemma succAbove_predAbove5 : ∀ (p j : Fin 5) (h : j ≠ p),
    p.succAbove (predAbove5 p j h) = j := by decide

/-- Explicit bijection `Fin 5 × Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 5)` sending `(p, σ)` to the
permutation `0 ↦ p`, `j.succ ↦ p.succAbove (σ j)`. -/
def perm5Of (p : Fin 5) (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun i := if h : i = 0 then p else p.succAbove (σ (i.pred h))
  invFun j := if h : j = p then 0 else (σ.symm (predAbove5 p j h)).succ
  left_inv i := by
    by_cases h : i = 0
    · subst h; simp
    · simp only [h, ↓reduceDIte, p.succAbove_ne, predAbove5_succAbove, Equiv.symm_apply_apply,
        Fin.succ_pred]
  right_inv j := by
    by_cases h : j = p
    · subst h; simp
    · simp only [h, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, Equiv.apply_symm_apply,
        succAbove_predAbove5]

lemma perm5Of_zero (p : Fin 5) (σ : Equiv.Perm (Fin 4)) : perm5Of p σ 0 = p := rfl

lemma perm5Of_succ (p : Fin 5) (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    perm5Of p σ j.succ = p.succAbove (σ j) := by
  simp [perm5Of]

def perm5Equiv : Fin 5 × Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 5) where
  toFun := fun ⟨p, σ⟩ => perm5Of p σ
  invFun τ :=
    (τ 0,
     { toFun := fun j => predAbove5 (τ 0) (τ j.succ) (τ.injective.ne (Fin.succ_ne_zero j))
       invFun := fun k => (τ.symm ((τ 0).succAbove k)).pred (fun h => by
         have h' := congr_arg τ h; rw [Equiv.apply_symm_apply] at h'
         exact (τ 0).succAbove_ne k h')
       left_inv := fun j => by
         simp only [succAbove_predAbove5, Equiv.symm_apply_apply, Fin.pred_succ]
       right_inv := fun k => by
         simp only [Fin.succ_pred, Equiv.apply_symm_apply, predAbove5_succAbove] })
  left_inv := fun ⟨p, σ⟩ => by
    apply Prod.ext
    · rfl
    · ext j; simp [perm5Of, predAbove5_succAbove]
  right_inv := fun τ => by
    ext i; by_cases h : i = 0
    · subst h; rfl
    · simp [perm5Of, h, succAbove_predAbove5]

lemma sign_perm5Of : ∀ (p : Fin 5) (σ : Equiv.Perm (Fin 4)),
    (Equiv.Perm.sign (perm5Of p σ) : ℤ) = (-1 : ℤ) ^ p.1 * (Equiv.Perm.sign σ : ℤ) := by
  decide

lemma chern4_div_zero {α : Type*} [Fintype α] [DecidableEq α]
    {H : (Fin 5 → ℝ) → Matrix α α ℝ} (hH : ContDiff ℝ ⊤ H)
    (hHi : ∀ u, H u * H u = H u) (u : Fin 5 → ℝ) :
    ∑ p : Fin 5, (-1 : ℝ) ^ p.1 * pd (chern4 H p.succAbove) p u = 0 := by
  have hpd_idem : ∀ k, H u * pd H k u + pd H k u * H u = pd H k u := fun k => by
    have h := pd_matrix_mul hH hH k u
    have heq : (fun y => H y * H y) = H := funext hHi
    rw [heq] at h; rw [add_comm]; exact h.symm
  have hpd_term : ∀ (p : Fin 5) (σ : Equiv.Perm (Fin 4)),
      pd (fun y => (H y * pd H (p.succAbove (σ 0)) y * pd H (p.succAbove (σ 1)) y *
          pd H (p.succAbove (σ 2)) y * pd H (p.succAbove (σ 3)) y).trace) p u =
      (H u * pd (pd H (p.succAbove (σ 0))) p u * pd H (p.succAbove (σ 1)) u *
          pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
      (H u * pd H (p.succAbove (σ 0)) u * pd (pd H (p.succAbove (σ 1))) p u *
          pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
      (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
          pd (pd H (p.succAbove (σ 2))) p u * pd H (p.succAbove (σ 3)) u).trace +
      (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
          pd H (p.succAbove (σ 2)) u * pd (pd H (p.succAbove (σ 3))) p u).trace := by
    intro p σ
    have h0 := contDiff_pd hH (p.succAbove (σ 0))
    have h1 := contDiff_pd hH (p.succAbove (σ 1))
    have h2 := contDiff_pd hH (p.succAbove (σ 2))
    have h3 := contDiff_pd hH (p.succAbove (σ 3))
    have hm1 : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y) :=
      contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hH.contDiffAt h0.contDiffAt
    have hm2 : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y *
        pd H (p.succAbove (σ 1)) y) :=
      contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hm1.contDiffAt h1.contDiffAt
    have hm3 : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y *
        pd H (p.succAbove (σ 1)) y * pd H (p.succAbove (σ 2)) y) :=
      contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hm2.contDiffAt h2.contDiffAt
    have hm4 : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y *
        pd H (p.succAbove (σ 1)) y * pd H (p.succAbove (σ 2)) y *
        pd H (p.succAbove (σ 3)) y) :=
      contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hm3.contDiffAt h3.contDiffAt
    rw [pd_matrix_trace hm4 p u, pd_matrix_mul hm3 h3 p u, pd_matrix_mul hm2 h2 p u,
      pd_matrix_mul hm1 h1 p u, pd_matrix_mul hH h0 p u]
    simp only [Matrix.add_mul, Matrix.trace_add]
    have hzero : (pd H p u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
        pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace = 0 :=
      trace_five_idem_derivs (H u) _ _ _ _ _ (hHi u)
        (hpd_idem p) (hpd_idem _) (hpd_idem _) (hpd_idem _) (hpd_idem _)
    rw [hzero, zero_add]
  have hpd_chern : ∀ p : Fin 5, pd (chern4 H p.succAbove) p u =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((H u * pd (pd H (p.succAbove (σ 0))) p u * pd H (p.succAbove (σ 1)) u *
            pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
         (H u * pd H (p.succAbove (σ 0)) u * pd (pd H (p.succAbove (σ 1))) p u *
            pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
         (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
            pd (pd H (p.succAbove (σ 2))) p u * pd H (p.succAbove (σ 3)) u).trace +
         (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
            pd H (p.succAbove (σ 2)) u * pd (pd H (p.succAbove (σ 3))) p u).trace) := by
    intro p
    change pd (fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (H y * pd H (p.succAbove (σ 0)) y * pd H (p.succAbove (σ 1)) y *
        pd H (p.succAbove (σ 2)) y * pd H (p.succAbove (σ 3)) y).trace) p u = _
    rw [pd_sum Finset.univ]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have htr : ContDiff ℝ ⊤ (fun y => (H y * pd H (p.succAbove (σ 0)) y *
          pd H (p.succAbove (σ 1)) y * pd H (p.succAbove (σ 2)) y *
          pd H (p.succAbove (σ 3)) y).trace) := by
        have hm : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y *
            pd H (p.succAbove (σ 1)) y * pd H (p.succAbove (σ 2)) y *
            pd H (p.succAbove (σ 3)) y) :=
          contDiff_iff_contDiffAt.mpr fun y =>
            contDiffAt_matrix_mul
              (contDiffAt_matrix_mul
                (contDiffAt_matrix_mul
                  (contDiffAt_matrix_mul hH.contDiffAt (contDiff_pd hH _).contDiffAt)
                  (contDiff_pd hH _).contDiffAt)
                (contDiff_pd hH _).contDiffAt)
              (contDiff_pd hH _).contDiffAt
        exact ContDiff.sum fun i _ => contDiff_matrix_iff.mp hm i i
      have hsc := pd_const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ) htr p u
      simpa [smul_eq_mul, hpd_term p σ] using hsc
    · intro σ _
      refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
      have hm : ContDiff ℝ ⊤ (fun y => H y * pd H (p.succAbove (σ 0)) y *
          pd H (p.succAbove (σ 1)) y * pd H (p.succAbove (σ 2)) y *
          pd H (p.succAbove (σ 3)) y) :=
        contDiff_iff_contDiffAt.mpr fun y =>
          contDiffAt_matrix_mul
            (contDiffAt_matrix_mul
              (contDiffAt_matrix_mul
                (contDiffAt_matrix_mul hH.contDiffAt (contDiff_pd hH _).contDiffAt)
                (contDiff_pd hH _).contDiffAt)
              (contDiff_pd hH _).contDiffAt)
            (contDiff_pd hH _).contDiffAt
      exact contDiff_matrix_iff.mp hm i i
  -- Rewrite the double sum over (p, σ) as a single sum over τ ∈ Equiv.Perm (Fin 5)!
  have hsum_vanish : ∀ (F : Equiv.Perm (Fin 5) → ℝ) (k : Fin 5), k ≠ 0 →
      (∀ τ, F (τ * Equiv.swap 0 k) = F τ) →
      (∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℝ) * F τ) = 0 := by
    intro F k hk hinv
    have hneg : (∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℝ) * F τ) =
        -(∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℝ) * F τ) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 k))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hk.symm,
        Units.val_neg, mul_neg, mul_one, Int.cast_neg, hinv τ]
      ring
    linarith
  let G : Equiv.Perm (Fin 5) → ℝ := fun τ =>
    (H u * pd (pd H (τ 1)) (τ 0) u * pd H (τ 2) u * pd H (τ 3) u * pd H (τ 4) u).trace +
    (H u * pd H (τ 1) u * pd (pd H (τ 2)) (τ 0) u * pd H (τ 3) u * pd H (τ 4) u).trace +
    (H u * pd H (τ 1) u * pd H (τ 2) u * pd (pd H (τ 3)) (τ 0) u * pd H (τ 4) u).trace +
    (H u * pd H (τ 1) u * pd H (τ 2) u * pd H (τ 3) u * pd (pd H (τ 4)) (τ 0) u).trace
  have hrew : (∑ p : Fin 5, (-1 : ℝ) ^ p.1 * pd (chern4 H p.succAbove) p u) =
      ∑ τ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign τ : ℤ) : ℝ) * G τ := by
    rw [← Equiv.sum_comp perm5Equiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hpd_chern p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign : ((Equiv.Perm.sign (perm5Of p σ) : ℤ) : ℝ) =
        (-1 : ℝ) ^ p.1 * ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      have h := congr_arg (Int.cast : ℤ → ℝ) (sign_perm5Of p σ)
      simpa using h
    have h0 : perm5Of p σ 0 = p := perm5Of_zero p σ
    have h1 : perm5Of p σ 1 = p.succAbove (σ 0) := perm5Of_succ p σ 0
    have h2 : perm5Of p σ 2 = p.succAbove (σ 1) := perm5Of_succ p σ 1
    have h3 : perm5Of p σ 3 = p.succAbove (σ 2) := perm5Of_succ p σ 2
    have h4 : perm5Of p σ 4 = p.succAbove (σ 3) := perm5Of_succ p σ 3
    have hG : G (perm5Of p σ) =
        (H u * pd (pd H (p.succAbove (σ 0))) p u * pd H (p.succAbove (σ 1)) u *
            pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
        (H u * pd H (p.succAbove (σ 0)) u * pd (pd H (p.succAbove (σ 1))) p u *
            pd H (p.succAbove (σ 2)) u * pd H (p.succAbove (σ 3)) u).trace +
        (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
            pd (pd H (p.succAbove (σ 2))) p u * pd H (p.succAbove (σ 3)) u).trace +
        (H u * pd H (p.succAbove (σ 0)) u * pd H (p.succAbove (σ 1)) u *
            pd H (p.succAbove (σ 2)) u * pd (pd H (p.succAbove (σ 3))) p u).trace := by
      dsimp only [G]; rw [h0, h1, h2, h3, h4]
    change (-1 : ℝ) ^ p.1 * (((Equiv.Perm.sign σ : ℤ) : ℝ) * _) =
      ((Equiv.Perm.sign (perm5Of p σ) : ℤ) : ℝ) * G (perm5Of p σ)
    rw [hsign, hG]; ring
  rw [hrew]
  simp only [G, mul_add, Finset.sum_add_distrib]
  have hz1 := hsum_vanish (fun τ => (H u * pd (pd H (τ 1)) (τ 0) u * pd H (τ 2) u *
      pd H (τ 3) u * pd H (τ 4) u).trace) 1 (by decide) (fun τ => by
    simp only [Equiv.Perm.mul_apply,
      show Equiv.swap (0 : Fin 5) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 5) 1 1 = 0 by decide,
      show Equiv.swap (0 : Fin 5) 1 2 = 2 by decide, show Equiv.swap (0 : Fin 5) 1 3 = 3 by decide,
      show Equiv.swap (0 : Fin 5) 1 4 = 4 by decide, pd_symm hH (τ 0) (τ 1) u])
  have hz2 := hsum_vanish (fun τ => (H u * pd H (τ 1) u * pd (pd H (τ 2)) (τ 0) u *
      pd H (τ 3) u * pd H (τ 4) u).trace) 2 (by decide) (fun τ => by
    simp only [Equiv.Perm.mul_apply,
      show Equiv.swap (0 : Fin 5) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 5) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 5) 2 2 = 0 by decide, show Equiv.swap (0 : Fin 5) 2 3 = 3 by decide,
      show Equiv.swap (0 : Fin 5) 2 4 = 4 by decide, pd_symm hH (τ 0) (τ 2) u])
  have hz3 := hsum_vanish (fun τ => (H u * pd H (τ 1) u * pd H (τ 2) u *
      pd (pd H (τ 3)) (τ 0) u * pd H (τ 4) u).trace) 3 (by decide) (fun τ => by
    simp only [Equiv.Perm.mul_apply,
      show Equiv.swap (0 : Fin 5) 3 0 = 3 by decide, show Equiv.swap (0 : Fin 5) 3 1 = 1 by decide,
      show Equiv.swap (0 : Fin 5) 3 2 = 2 by decide, show Equiv.swap (0 : Fin 5) 3 3 = 0 by decide,
      show Equiv.swap (0 : Fin 5) 3 4 = 4 by decide, pd_symm hH (τ 0) (τ 3) u])
  have hz4 := hsum_vanish (fun τ => (H u * pd H (τ 1) u * pd H (τ 2) u *
      pd H (τ 3) u * pd (pd H (τ 4)) (τ 0) u).trace) 4 (by decide) (fun τ => by
    simp only [Equiv.Perm.mul_apply,
      show Equiv.swap (0 : Fin 5) 4 0 = 4 by decide, show Equiv.swap (0 : Fin 5) 4 1 = 1 by decide,
      show Equiv.swap (0 : Fin 5) 4 2 = 2 by decide, show Equiv.swap (0 : Fin 5) 4 3 = 3 by decide,
      show Equiv.swap (0 : Fin 5) 4 4 = 0 by decide, pd_symm hH (τ 0) (τ 4) u])
  linarith

/-! #### 5-box iterated Fubini + 1D FTC and hyperspherical evaluation on S⁴ -/

lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma continuous_intervalIntegral {a b : ℝ} {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y in a..b, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

noncomputable def box4Int (g : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
    g ![t0, t1, t2, t3]

noncomputable def box5Int (f : (Fin 5 → ℝ) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(π / 2), box4Int (fun θ => f ![s, θ 0, θ 1, θ 2, θ 3])

lemma box5Int_pd0 {g : (Fin 5 → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g) :
    box5Int (pd g 0) =
      box4Int (fun θ => g ![π / 2, θ 0, θ 1, θ 2, θ 3]) -
      box4Int (fun θ => g ![0, θ 0, θ 1, θ 2, θ 3]) := by
  have hpi : (0 : ℝ) ≤ π := le_of_lt Real.pi_pos
  have hpi2 : (0 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have h2pi : (0 : ℝ) ≤ 2 * π := by linarith [Real.pi_pos]
  have hpg : Continuous (pd g 0) := (contDiff_pd hg 0).continuous
  have hmk : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    · exact continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  -- Helper for continuity of inner integrals
  have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![p.1, p.2.1, p.2.2.1, p.2.2.2, t3]) :=
    continuous_intervalIntegral (hpg.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
      · exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
      · exact continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
      · exact continuous_snd))
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![p.1, p.2.1, p.2.2, t2, t3]) :=
    continuous_intervalIntegral (hc4.comp (continuous_prodMk.mpr
      ⟨continuous_fst.comp continuous_fst, continuous_prodMk.mpr
        ⟨continuous_fst.comp (continuous_snd.comp continuous_fst),
         continuous_prodMk.mpr ⟨continuous_snd.comp (continuous_snd.comp continuous_fst),
           continuous_snd⟩⟩⟩))
  have hc2 : Continuous (fun p : ℝ × ℝ =>
      ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
        pd g 0 ![p.1, p.2, t1, t2, t3]) :=
    continuous_intervalIntegral (hc3.comp (continuous_prodMk.mpr
      ⟨continuous_fst.comp continuous_fst,
       continuous_prodMk.mpr ⟨continuous_snd.comp continuous_fst, continuous_snd⟩⟩))
  dsimp only [box5Int, box4Int]
  have hvec4 : ∀ s t0 t1 t2 t3 : ℝ,
      ![s, (![t0, t1, t2, t3] : Fin 4 → ℝ) 0, (![t0, t1, t2, t3] : Fin 4 → ℝ) 1,
        (![t0, t1, t2, t3] : Fin 4 → ℝ) 2, (![t0, t1, t2, t3] : Fin 4 → ℝ) 3] =
      ![s, t0, t1, t2, t3] := fun _ _ _ _ _ => rfl
  simp_rw [hvec4]
  rw [intervalIntegral_swap hpi2 hpi (f := fun s t0 => ∫ t1 in (0 : ℝ)..π,
    ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![s, t0, t1, t2, t3]) hc2]
  have hs1 : ∀ t0, (∫ s in (0 : ℝ)..(π / 2), ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
      ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![s, t0, t1, t2, t3]) =
      ∫ t1 in (0 : ℝ)..π, ∫ s in (0 : ℝ)..(π / 2), ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![s, t0, t1, t2, t3] := fun t0 =>
    intervalIntegral_swap hpi2 hpi (hc3.comp (continuous_prodMk.mpr
      ⟨continuous_fst, continuous_prodMk.mpr ⟨continuous_const, continuous_snd⟩⟩))
  simp_rw [hs1]
  have hs2 : ∀ t0 t1, (∫ s in (0 : ℝ)..(π / 2), ∫ t2 in (0 : ℝ)..π,
      ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![s, t0, t1, t2, t3]) =
      ∫ t2 in (0 : ℝ)..π, ∫ s in (0 : ℝ)..(π / 2),
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 0 ![s, t0, t1, t2, t3] := fun t0 t1 =>
    intervalIntegral_swap hpi2 hpi (hc4.comp (continuous_prodMk.mpr
      ⟨continuous_fst, continuous_prodMk.mpr ⟨continuous_const,
        continuous_prodMk.mpr ⟨continuous_const, continuous_snd⟩⟩⟩))
  simp_rw [hs2]
  have hs3 : ∀ t0 t1 t2, (∫ s in (0 : ℝ)..(π / 2), ∫ t3 in (0 : ℝ)..(2 * π),
      pd g 0 ![s, t0, t1, t2, t3]) =
      ∫ t3 in (0 : ℝ)..(2 * π), ∫ s in (0 : ℝ)..(π / 2), pd g 0 ![s, t0, t1, t2, t3] :=
    fun t0 t1 t2 => intervalIntegral_swap hpi2 h2pi (hpg.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_snd))
  simp_rw [hs3]
  have hftc : ∀ t0 t1 t2 t3,
      (∫ s in (0 : ℝ)..(π / 2), pd g 0 ![s, t0, t1, t2, t3]) =
      g ![π / 2, t0, t1, t2, t3] - g ![0, t0, t1, t2, t3] := fun t0 t1 t2 t3 => by
    have hupd : ∀ s : ℝ, Function.update (![0, t0, t1, t2, t3] : Fin 5 → ℝ) 0 s =
        ![s, t0, t1, t2, t3] := fun s => by ext i; fin_cases i <;> simp
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (π / 2),
        HasDerivAt (fun x => g ![x, t0, t1, t2, t3]) (pd g 0 ![s, t0, t1, t2, t3]) s :=
      fun s _ => by
      have hd := hasDerivAt_update hg ![0, t0, t1, t2, t3] 0 s
      simpa [hupd] using hd
    have hint : IntervalIntegrable (fun s => pd g 0 ![s, t0, t1, t2, t3]) volume 0 (π / 2) :=
      (hpg.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)).intervalIntegrable 0 (π / 2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp_rw [hftc]
  have hsub_cont : ∀ c : ℝ,
      Continuous (fun p : ℝ × ℝ × ℝ × ℝ => g ![c, p.1, p.2.1, p.2.2.1, p.2.2.2]) :=
    fun c => hg.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
      · exact continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hsplit3 : ∀ t0 t1 t2,
      (∫ t3 in (0 : ℝ)..(2 * π), (g ![π / 2, t0, t1, t2, t3] - g ![0, t0, t1, t2, t3])) =
      (∫ t3 in (0 : ℝ)..(2 * π), g ![π / 2, t0, t1, t2, t3]) -
      (∫ t3 in (0 : ℝ)..(2 * π), g ![0, t0, t1, t2, t3]) := fun t0 t1 t2 =>
    intervalIntegral.integral_sub
      ((hsub_cont (π / 2)).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
        ⟨continuous_const, continuous_prodMk.mpr
          ⟨continuous_const, continuous_id⟩⟩⟩) |>.intervalIntegrable _ _)
      ((hsub_cont 0).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
        ⟨continuous_const, continuous_prodMk.mpr
          ⟨continuous_const, continuous_id⟩⟩⟩) |>.intervalIntegrable _ _)
  simp_rw [hsplit3]
  have hc_g3 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ t3 in (0 : ℝ)..(2 * π), g ![c, p.1, p.2.1, p.2.2, t3]) := fun c =>
    continuous_intervalIntegral ((hsub_cont c).comp (continuous_prodMk.mpr
      ⟨continuous_fst.comp continuous_fst, continuous_prodMk.mpr
        ⟨continuous_fst.comp (continuous_snd.comp continuous_fst),
         continuous_prodMk.mpr ⟨continuous_snd.comp (continuous_snd.comp continuous_fst),
           continuous_snd⟩⟩⟩))
  have hsplit2 : ∀ t0 t1,
      (∫ t2 in (0 : ℝ)..π, ((∫ t3 in (0 : ℝ)..(2 * π), g ![π / 2, t0, t1, t2, t3]) -
        (∫ t3 in (0 : ℝ)..(2 * π), g ![0, t0, t1, t2, t3]))) =
      (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![π / 2, t0, t1, t2, t3]) -
      (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![0, t0, t1, t2, t3]) := fun t0 t1 =>
    intervalIntegral.integral_sub
      (((hc_g3 (π / 2)).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
        ⟨continuous_const, continuous_id⟩⟩)).intervalIntegrable _ _)
      (((hc_g3 0).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
        ⟨continuous_const, continuous_id⟩⟩)).intervalIntegrable _ _)
  simp_rw [hsplit2]
  have hc_g2 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ =>
      ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![c, p.1, p.2, t2, t3]) := fun c =>
    continuous_intervalIntegral ((hc_g3 c).comp (continuous_prodMk.mpr
      ⟨continuous_fst.comp continuous_fst,
       continuous_prodMk.mpr ⟨continuous_snd.comp continuous_fst, continuous_snd⟩⟩))
  have hsplit1 : ∀ t0,
      (∫ t1 in (0 : ℝ)..π,
        ((∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![π / 2, t0, t1, t2, t3]) -
        (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![0, t0, t1, t2, t3]))) =
      (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), g ![π / 2, t0, t1, t2, t3]) -
      (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![0, t0, t1, t2, t3]) :=
    fun t0 => intervalIntegral.integral_sub
      (((hc_g2 (π / 2)).comp
        (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)).intervalIntegrable _ _)
      (((hc_g2 0).comp
        (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)).intervalIntegrable _ _)
  simp_rw [hsplit1]
  have hc_g1 : ∀ c : ℝ, Continuous (fun t0 : ℝ =>
      ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![c, t0, t1, t2, t3]) :=
    fun c => continuous_intervalIntegral (hc_g2 c)
  exact intervalIntegral.integral_sub
    ((hc_g1 (π / 2)).intervalIntegrable _ _) ((hc_g1 0).intervalIntegrable _ _)

lemma box5Int_pd_zero_of_bdry {g : (Fin 5 → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g)
    (k : Fin 5) (hk : k ≠ 0)
    (hbdry : ∀ u : Fin 5 → ℝ,
      g (Function.update u k (if k = 4 then 2 * π else π)) = g (Function.update u k 0)) :
    box5Int (pd g k) = 0 := by
  have hpi : (0 : ℝ) ≤ π := le_of_lt Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * π := by linarith [Real.pi_pos]
  have hpg : Continuous (pd g k) := (contDiff_pd hg k).continuous
  have hftc : ∀ (u : Fin 5 → ℝ),
      (∫ t in (0 : ℝ)..(if k = 4 then 2 * π else π), pd g k (Function.update u k t)) = 0 := by
    intro u
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (if k = 4 then 2 * π else π),
        HasDerivAt (fun x => g (Function.update u k x)) (pd g k (Function.update u k t)) t :=
      fun t _ => hasDerivAt_update hg u k t
    have hint : IntervalIntegrable (fun t => pd g k (Function.update u k t)) volume 0
        (if k = 4 then 2 * π else π) :=
      (hpg.comp (continuous_pi fun i => by
        by_cases hi : i = k
        · subst hi; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hi]; exact continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hbdry u, sub_self]
  dsimp only [box5Int, box4Int]
  have hvec4 : ∀ s t0 t1 t2 t3 : ℝ,
      ![s, (![t0, t1, t2, t3] : Fin 4 → ℝ) 0, (![t0, t1, t2, t3] : Fin 4 → ℝ) 1,
        (![t0, t1, t2, t3] : Fin 4 → ℝ) 2, (![t0, t1, t2, t3] : Fin 4 → ℝ) 3] =
      ![s, t0, t1, t2, t3] := fun _ _ _ _ _ => rfl
  simp_rw [hvec4]
  fin_cases k
  · exact False.elim (hk rfl)
  · -- k = 1: swap t0 across t1, t2, t3
    change (∫ s in (0 : ℝ)..(π / 2), ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, t0, t1, t2, t3]) = 0
    have hinner : ∀ s : ℝ, (∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, t0, t1, t2, t3]) = 0 := by
      intro s
      have hc4 : Continuous (fun p : ℝ × ℝ × ℝ =>
          ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, p.1, p.2.1, p.2.2, t3]) :=
        continuous_intervalIntegral (hpg.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_fst.comp continuous_fst
          · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
          · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
          · exact continuous_snd))
      have hc3 : Continuous (fun p : ℝ × ℝ =>
          ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, p.1, p.2, t2, t3]) :=
        continuous_intervalIntegral (hc4.comp (continuous_prodMk.mpr
          ⟨continuous_fst.comp continuous_fst,
           continuous_prodMk.mpr ⟨continuous_snd.comp continuous_fst, continuous_snd⟩⟩))
      rw [intervalIntegral_swap hpi hpi (f := fun t0 t1 => ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, t0, t1, t2, t3]) hc3]
      have h1 : ∀ t1 : ℝ, (∫ t0 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
          ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, t0, t1, t2, t3]) = 0 := fun t1 => by
        rw [intervalIntegral_swap hpi hpi (f := fun t0 t2 =>
          ∫ t3 in (0 : ℝ)..(2 * π), pd g 1 ![s, t0, t1, t2, t3])
          (hc4.comp (continuous_prodMk.mpr ⟨continuous_fst, continuous_prodMk.mpr
            ⟨continuous_const, continuous_snd⟩⟩))]
        have h2 : ∀ t2 : ℝ, (∫ t0 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
            pd g 1 ![s, t0, t1, t2, t3]) = 0 := fun t2 => by
          rw [intervalIntegral_swap hpi h2pi (f := fun t0 t3 => pd g 1 ![s, t0, t1, t2, t3])
            (hpg.comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const
              · exact continuous_fst
              · exact continuous_const
              · exact continuous_const
              · exact continuous_snd))]
          have h3 : ∀ t3 : ℝ, (∫ t0 in (0 : ℝ)..π, pd g 1 ![s, t0, t1, t2, t3]) = 0 := fun t3 => by
            have hupd : ∀ t0 : ℝ, Function.update (![s, 0, t1, t2, t3] : Fin 5 → ℝ) 1 t0 =
                ![s, t0, t1, t2, t3] := fun t0 => by ext i; fin_cases i <;> rfl
            have h0 := hftc ![s, 0, t1, t2, t3]
            simpa [hupd] using h0
          simp_rw [h3, intervalIntegral.integral_zero]
        simp_rw [h2, intervalIntegral.integral_zero]
      simp_rw [h1, intervalIntegral.integral_zero]
    simp_rw [hinner, intervalIntegral.integral_zero]
  · -- k = 2: swap t1 across t2, t3
    change (∫ s in (0 : ℝ)..(π / 2), ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 2 ![s, t0, t1, t2, t3]) = 0
    have hinner : ∀ s t0 : ℝ, (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 2 ![s, t0, t1, t2, t3]) = 0 := fun s t0 => by
      have hc4 : Continuous (fun p : ℝ × ℝ =>
          ∫ t3 in (0 : ℝ)..(2 * π), pd g 2 ![s, t0, p.1, p.2, t3]) :=
        continuous_intervalIntegral (hpg.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd))
      rw [intervalIntegral_swap hpi hpi (f := fun t1 t2 =>
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 2 ![s, t0, t1, t2, t3]) hc4]
      have h2 : ∀ t2 : ℝ, (∫ t1 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
          pd g 2 ![s, t0, t1, t2, t3]) = 0 := fun t2 => by
        rw [intervalIntegral_swap hpi h2pi (f := fun t1 t3 => pd g 2 ![s, t0, t1, t2, t3])
          (hpg.comp (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact continuous_fst
            · exact continuous_const
            · exact continuous_snd))]
        have h3 : ∀ t3 : ℝ, (∫ t1 in (0 : ℝ)..π, pd g 2 ![s, t0, t1, t2, t3]) = 0 := fun t3 => by
          have hupd : ∀ t1 : ℝ, Function.update (![s, t0, 0, t2, t3] : Fin 5 → ℝ) 2 t1 =
              ![s, t0, t1, t2, t3] := fun t1 => by ext i; fin_cases i <;> rfl
          have h0 := hftc ![s, t0, 0, t2, t3]
          simpa [hupd] using h0
        simp_rw [h3, intervalIntegral.integral_zero]
      simp_rw [h2, intervalIntegral.integral_zero]
    simp_rw [hinner, intervalIntegral.integral_zero]
  · -- k = 3: swap t2 across t3
    change (∫ s in (0 : ℝ)..(π / 2), ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 3 ![s, t0, t1, t2, t3]) = 0
    have hinner : ∀ s t0 t1 : ℝ, (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
        pd g 3 ![s, t0, t1, t2, t3]) = 0 := fun s t0 t1 => by
      rw [intervalIntegral_swap hpi h2pi (f := fun t2 t3 => pd g 3 ![s, t0, t1, t2, t3])
        (hpg.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
          · exact continuous_fst
          · exact continuous_snd))]
      have h3 : ∀ t3 : ℝ, (∫ t2 in (0 : ℝ)..π, pd g 3 ![s, t0, t1, t2, t3]) = 0 := fun t3 => by
        have hupd : ∀ t2 : ℝ, Function.update (![s, t0, t1, 0, t3] : Fin 5 → ℝ) 3 t2 =
            ![s, t0, t1, t2, t3] := fun t2 => by ext i; fin_cases i <;> rfl
        have h0 := hftc ![s, t0, t1, 0, t3]
        simpa [hupd] using h0
      simp_rw [h3, intervalIntegral.integral_zero]
    simp_rw [hinner, intervalIntegral.integral_zero]
  · -- k = 4: t3 is ALREADY innermost!
    change (∫ s in (0 : ℝ)..(π / 2), ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
        ∫ t3 in (0 : ℝ)..(2 * π), pd g 4 ![s, t0, t1, t2, t3]) = 0
    have hinner : ∀ s t0 t1 t2 : ℝ,
        (∫ t3 in (0 : ℝ)..(2 * π), pd g 4 ![s, t0, t1, t2, t3]) = 0 := fun s t0 t1 t2 => by
      have hupd : ∀ t3 : ℝ, Function.update (![s, t0, t1, t2, 0] : Fin 5 → ℝ) 4 t3 =
          ![s, t0, t1, t2, t3] := fun t3 => by ext i; fin_cases i <;> rfl
      have h0 := hftc ![s, t0, t1, t2, 0]
      simpa [hupd] using h0
    simp_rw [hinner, intervalIntegral.integral_zero]

lemma box5Int_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 5 → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    box5Int (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, box5Int (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box5Int, box4Int]
  | @insert a S ha ih =>
    have hfS : Continuous (fun u => ∑ i ∈ S, f i u) :=
      continuous_finsetSum S fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a S)
    have hadd : ∀ {g1 g2 : (Fin 5 → ℝ) → ℝ}, Continuous g1 → Continuous g2 →
        box5Int (fun u => g1 u + g2 u) = box5Int g1 + box5Int g2 := by
      intro g1 g2 hg1 hg2
      have hc4 : ∀ g : (Fin 5 → ℝ) → ℝ, Continuous g →
          Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
            ∫ t3 in (0 : ℝ)..(2 * π), g ![p.1, p.2.1, p.2.2.1, p.2.2.2, t3]) := fun g hg =>
        continuous_intervalIntegral (hg.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst.comp continuous_fst
          · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
          · exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
          · exact continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
          · exact continuous_snd))
      have hc3 : ∀ g : (Fin 5 → ℝ) → ℝ, Continuous g →
          Continuous (fun p : ℝ × ℝ × ℝ =>
            ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g ![p.1, p.2.1, p.2.2, t2, t3]) :=
        fun g hg => continuous_intervalIntegral ((hc4 g hg).comp (continuous_prodMk.mpr
          ⟨continuous_fst.comp continuous_fst, continuous_prodMk.mpr
            ⟨continuous_fst.comp (continuous_snd.comp continuous_fst),
             continuous_prodMk.mpr ⟨continuous_snd.comp (continuous_snd.comp continuous_fst),
               continuous_snd⟩⟩⟩))
      have hc2 : ∀ g : (Fin 5 → ℝ) → ℝ, Continuous g →
          Continuous (fun p : ℝ × ℝ =>
            ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g ![p.1, p.2, t1, t2, t3]) :=
        fun g hg => continuous_intervalIntegral ((hc3 g hg).comp (continuous_prodMk.mpr
          ⟨continuous_fst.comp continuous_fst,
           continuous_prodMk.mpr ⟨continuous_snd.comp continuous_fst, continuous_snd⟩⟩))
      have hc1 : ∀ g : (Fin 5 → ℝ) → ℝ, Continuous g →
          Continuous (fun s : ℝ =>
            ∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g ![s, t0, t1, t2, t3]) :=
        fun g hg => continuous_intervalIntegral (hc2 g hg)
      dsimp only [box5Int, box4Int]
      have hvec4 : ∀ s t0 t1 t2 t3 : ℝ,
          ![s, (![t0, t1, t2, t3] : Fin 4 → ℝ) 0, (![t0, t1, t2, t3] : Fin 4 → ℝ) 1,
            (![t0, t1, t2, t3] : Fin 4 → ℝ) 2, (![t0, t1, t2, t3] : Fin 4 → ℝ) 3] =
          ![s, t0, t1, t2, t3] := fun _ _ _ _ _ => rfl
      simp_rw [hvec4]
      have h4 : ∀ s t0 t1 t2,
          (∫ t3 in (0 : ℝ)..(2 * π), (g1 ![s, t0, t1, t2, t3] + g2 ![s, t0, t1, t2, t3])) =
          (∫ t3 in (0 : ℝ)..(2 * π), g1 ![s, t0, t1, t2, t3]) +
          (∫ t3 in (0 : ℝ)..(2 * π), g2 ![s, t0, t1, t2, t3]) := fun s t0 t1 t2 =>
        intervalIntegral.integral_add
          ((hg1.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const;
            exact continuous_const; exact continuous_const; exact continuous_const;
            exact continuous_id])).intervalIntegrable _ _)
          ((hg2.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const;
            exact continuous_const; exact continuous_const; exact continuous_const;
            exact continuous_id])).intervalIntegrable _ _)
      simp_rw [h4]
      have h3 : ∀ s t0 t1,
          (∫ t2 in (0 : ℝ)..π, ((∫ t3 in (0 : ℝ)..(2 * π), g1 ![s, t0, t1, t2, t3]) +
            (∫ t3 in (0 : ℝ)..(2 * π), g2 ![s, t0, t1, t2, t3]))) =
          (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g1 ![s, t0, t1, t2, t3]) +
          (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g2 ![s, t0, t1, t2, t3]) := fun s t0 t1 =>
        intervalIntegral.integral_add
          (((hc4 g1 hg1).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
            ⟨continuous_const, continuous_prodMk.mpr
              ⟨continuous_const, continuous_id⟩⟩⟩)).intervalIntegrable _ _)
          (((hc4 g2 hg2).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
            ⟨continuous_const, continuous_prodMk.mpr
              ⟨continuous_const, continuous_id⟩⟩⟩)).intervalIntegrable _ _)
      simp_rw [h3]
      have h2 : ∀ s t0,
          (∫ t1 in (0 : ℝ)..π,
            ((∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g1 ![s, t0, t1, t2, t3]) +
            (∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π), g2 ![s, t0, t1, t2, t3]))) =
          (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
            ∫ t3 in (0 : ℝ)..(2 * π), g1 ![s, t0, t1, t2, t3]) +
          (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π,
            ∫ t3 in (0 : ℝ)..(2 * π), g2 ![s, t0, t1, t2, t3]) :=
        fun s t0 => intervalIntegral.integral_add
          (((hc3 g1 hg1).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
            ⟨continuous_const, continuous_id⟩⟩)).intervalIntegrable _ _)
          (((hc3 g2 hg2).comp (continuous_prodMk.mpr ⟨continuous_const, continuous_prodMk.mpr
            ⟨continuous_const, continuous_id⟩⟩)).intervalIntegrable _ _)
      simp_rw [h2]
      have h1 : ∀ s,
          (∫ t0 in (0 : ℝ)..π, ((∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g1 ![s, t0, t1, t2, t3]) +
            (∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g2 ![s, t0, t1, t2, t3]))) =
          (∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g1 ![s, t0, t1, t2, t3]) +
          (∫ t0 in (0 : ℝ)..π, ∫ t1 in (0 : ℝ)..π, ∫ t2 in (0 : ℝ)..π, ∫ t3 in (0 : ℝ)..(2 * π),
              g2 ![s, t0, t1, t2, t3]) := fun s => intervalIntegral.integral_add
        (((hc2 g1 hg1).comp
          (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)).intervalIntegrable _ _)
        (((hc2 g2 hg2).comp
          (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)).intervalIntegrable _ _)
      simp_rw [h1]
      exact intervalIntegral.integral_add
        ((hc1 g1 hg1).intervalIntegrable _ _) ((hc1 g2 hg2).intervalIntegrable _ _)
    have heq : (fun u => ∑ i ∈ insert a S, f i u) = fun u => f a u + ∑ i ∈ S, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [heq, hadd hfa hfS, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma box5Int_const_mul (c : ℝ) (f : (Fin 5 → ℝ) → ℝ) :
    box5Int (fun u => c * f u) = c * box5Int f := by
  dsimp only [box5Int, box4Int]
  simp only [intervalIntegral.integral_const_mul]

/-- Hyperspherical parametrization `Φ : (Fin 4 → ℝ) → (Fin 5 → ℝ)` of `S⁴`. -/
noncomputable def spherePhi (θ : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![Real.cos (θ 0),
    Real.sin (θ 0) * Real.cos (θ 1),
    Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2),
    Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
    Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)]

lemma spherePhi_mem_S4 (θ : Fin 4 → ℝ) : ∑ i : Fin 5, (spherePhi θ i) ^ 2 = 1 := by
  simp only [Fin.sum_univ_five, spherePhi, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  have h3 : Real.cos (θ 3) ^ 2 + Real.sin (θ 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ 3)
  have h2 : Real.cos (θ 2) ^ 2 + Real.sin (θ 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ 2)
  have h1 : Real.cos (θ 1) ^ 2 + Real.sin (θ 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ 1)
  have h0 : Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ 0)
  calc Real.cos (θ 0) ^ 2 + (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)) ^ 2
      = Real.cos (θ 0) ^ 2 + (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) ^ 2 *
          (Real.cos (θ 3) ^ 2 + Real.sin (θ 3) ^ 2) := by ring
    _ = Real.cos (θ 0) ^ 2 + (Real.sin (θ 0) * Real.cos (θ 1)) ^ 2 +
        (Real.sin (θ 0) * Real.sin (θ 1)) ^ 2 * (Real.cos (θ 2) ^ 2 + Real.sin (θ 2) ^ 2) := by
          rw [h3]; ring
    _ = Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2 * (Real.cos (θ 1) ^ 2 + Real.sin (θ 1) ^ 2) := by
          rw [h2]; ring
    _ = 1 := by rw [h1, mul_one, h0]

lemma contDiff_spherePhi : ContDiff ℝ ⊤ spherePhi := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 0)
  · exact (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)).mul
      (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 1))
  · exact ((Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 1))).mul
      (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 2))
  · exact (((Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 1))).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 2))).mul
      (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 3))
  · exact (((Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 1))).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 2))).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 3))

lemma spherePhi_periodic (θ : Fin 4 → ℝ) :
    spherePhi (fun i => if i = 3 then θ 3 + 2 * π else θ i) = spherePhi θ := by
  ext j; fin_cases j <;> simp [spherePhi, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Purely algebraic 5×5 determinant for hyperspherical Jacobian factored via 4 Givens rotations. -/
lemma det_spherePhi_aux (c0 s0 c1 s1 c2 s2 c3 s3 : ℝ)
    (h0 : c0 ^ 2 + s0 ^ 2 = 1) (h1 : c1 ^ 2 + s1 ^ 2 = 1)
    (h2 : c2 ^ 2 + s2 ^ 2 = 1) (h3 : c3 ^ 2 + s3 ^ 2 = 1) :
    (Matrix.of ![
      ![c0, s0 * c1, s0 * s1 * c2, s0 * s1 * s2 * c3, s0 * s1 * s2 * s3],
      ![-s0, c0 * c1, c0 * s1 * c2, c0 * s1 * s2 * c3, c0 * s1 * s2 * s3],
      ![0, -s0 * s1, s0 * c1 * c2, s0 * c1 * s2 * c3, s0 * c1 * s2 * s3],
      ![0, 0, -s0 * s1 * s2, s0 * s1 * c2 * c3, s0 * s1 * c2 * s3],
      ![0, 0, 0, -s0 * s1 * s2 * s3, s0 * s1 * s2 * c3]]).det =
      s0 ^ 3 * s1 ^ 2 * s2 := by
  let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, s0, s0 * s1, s0 * s1 * s2]
  let R01 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![c0, s0, 0, 0, 0], ![-s0, c0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
  let R12 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0], ![0, c1, s1, 0, 0], ![0, -s1, c1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
  let R23 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, c2, s2, 0], ![0, 0, -s2, c2, 0], ![0, 0, 0, 0, 1]]
  let R34 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, c3, s3], ![0, 0, 0, -s3, c3]]
  let M1 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![c0, s0, 0, 0, 0], ![-s0, c0, 0, 0, 0], ![0, 0, s0, 0, 0],
      ![0, 0, 0, s0 * s1, 0], ![0, 0, 0, 0, s0 * s1 * s2]]
  let M2 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![c0, s0 * c1, s0 * s1, 0, 0], ![-s0, c0 * c1, c0 * s1, 0, 0],
      ![0, -s0 * s1, s0 * c1, 0, 0], ![0, 0, 0, s0 * s1, 0], ![0, 0, 0, 0, s0 * s1 * s2]]
  let M3 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![c0, s0 * c1, s0 * s1 * c2, s0 * s1 * s2, 0],
      ![-s0, c0 * c1, c0 * s1 * c2, c0 * s1 * s2, 0],
      ![0, -s0 * s1, s0 * c1 * c2, s0 * c1 * s2, 0],
      ![0, 0, -s0 * s1 * s2, s0 * s1 * c2, 0],
      ![0, 0, 0, 0, s0 * s1 * s2]]
  have hM1 : D * R01 = M1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [D, R01, M1, Matrix.mul_apply, Matrix.diagonal]
  have hM2 : M1 * R12 = M2 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [M1, R12, M2, Matrix.mul_apply, Fin.sum_univ_five]
  have hM3 : M2 * R23 = M3 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [M2, R23, M3, Matrix.mul_apply, Fin.sum_univ_five]
  have hM4 : M3 * R34 = Matrix.of ![
      ![c0, s0 * c1, s0 * s1 * c2, s0 * s1 * s2 * c3, s0 * s1 * s2 * s3],
      ![-s0, c0 * c1, c0 * s1 * c2, c0 * s1 * s2 * c3, c0 * s1 * s2 * s3],
      ![0, -s0 * s1, s0 * c1 * c2, s0 * c1 * s2 * c3, s0 * c1 * s2 * s3],
      ![0, 0, -s0 * s1 * s2, s0 * s1 * c2 * c3, s0 * s1 * c2 * s3],
      ![0, 0, 0, -s0 * s1 * s2 * s3, s0 * s1 * s2 * c3]] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [M3, R34, Matrix.mul_apply, Fin.sum_univ_five]
  have hdet_D : D.det = s0 ^ 3 * s1 ^ 2 * s2 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_five]; dsimp; ring
  have hdet_blk : ∀ (e : Fin 2 ⊕ Fin 3 ≃ Fin 5) (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      (Matrix.reindex e e (Matrix.fromBlocks (Matrix.of ![![a, b], ![-b, a]]) 0 0
        (1 : Matrix (Fin 3) (Fin 3) ℝ))).det = 1 := fun e a b hab => by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_one]
    dsimp; nlinarith
  let e01 : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
    { toFun := fun
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3 | Sum.inr 2 => 4
      invFun := fun
        | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1 | 4 => Sum.inr 2
      left_inv := by decide
      right_inv := by decide }
  let e12 : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
    { toFun := fun
        | Sum.inl 0 => 1 | Sum.inl 1 => 2 | Sum.inr 0 => 0 | Sum.inr 1 => 3 | Sum.inr 2 => 4
      invFun := fun
        | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1 | 4 => Sum.inr 2
      left_inv := by decide
      right_inv := by decide }
  let e23 : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
    { toFun := fun
        | Sum.inl 0 => 2 | Sum.inl 1 => 3 | Sum.inr 0 => 0 | Sum.inr 1 => 1 | Sum.inr 2 => 4
      invFun := fun
        | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inl 0 | 3 => Sum.inl 1 | 4 => Sum.inr 2
      left_inv := by decide
      right_inv := by decide }
  let e34 : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
    { toFun := fun
        | Sum.inl 0 => 3 | Sum.inl 1 => 4 | Sum.inr 0 => 0 | Sum.inr 1 => 1 | Sum.inr 2 => 2
      invFun := fun
        | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2 | 3 => Sum.inl 0 | 4 => Sum.inl 1
      left_inv := by decide
      right_inv := by decide }
  have hdet_R01 : R01.det = 1 := by
    have h : R01 = Matrix.reindex e01 e01
        (Matrix.fromBlocks (Matrix.of ![![c0, s0], ![-s0, c0]]) 0 0 1) := by
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [h]; exact hdet_blk e01 c0 s0 h0
  have hdet_R12 : R12.det = 1 := by
    have h : R12 = Matrix.reindex e12 e12
        (Matrix.fromBlocks (Matrix.of ![![c1, s1], ![-s1, c1]]) 0 0 1) := by
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [h]; exact hdet_blk e12 c1 s1 h1
  have hdet_R23 : R23.det = 1 := by
    have h : R23 = Matrix.reindex e23 e23
        (Matrix.fromBlocks (Matrix.of ![![c2, s2], ![-s2, c2]]) 0 0 1) := by
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [h]; exact hdet_blk e23 c2 s2 h2
  have hdet_R34 : R34.det = 1 := by
    have h : R34 = Matrix.reindex e34 e34
        (Matrix.fromBlocks (Matrix.of ![![c3, s3], ![-s3, c3]]) 0 0 1) := by
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [h]; exact hdet_blk e34 c3 s3 h3
  rw [← hM4, ← hM3, ← hM2, ← hM1, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    hdet_D, hdet_R01, hdet_R12, hdet_R23, hdet_R34]
  ring

/-- Explicit 5×5 determinant of `[Φ, ∂₀Φ, ∂₁Φ, ∂₂Φ, ∂₃Φ]`. -/
lemma det_spherePhi_jac (θ : Fin 4 → ℝ) :
    (Matrix.of (fun r : Fin 5 => match r with
      | 0 => spherePhi θ
      | 1 => pd (fun u : Fin 5 → ℝ => spherePhi (fun i => u i.succ)) 1
          ![0, θ 0, θ 1, θ 2, θ 3]
      | 2 => pd (fun u : Fin 5 → ℝ => spherePhi (fun i => u i.succ)) 2
          ![0, θ 0, θ 1, θ 2, θ 3]
      | 3 => pd (fun u : Fin 5 → ℝ => spherePhi (fun i => u i.succ)) 3
          ![0, θ 0, θ 1, θ 2, θ 3]
      | 4 => pd (fun u : Fin 5 → ℝ => spherePhi (fun i => u i.succ)) 4
          ![0, θ 0, θ 1, θ 2, θ 3])).det =
      Real.sin (θ 0) ^ 3 * Real.sin (θ 1) ^ 2 * Real.sin (θ 2) := by
  let Φ5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun u => spherePhi (fun i => u i.succ)
  have hΦ5 : ContDiff ℝ ⊤ Φ5 :=
    contDiff_spherePhi.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ)
  let u0 : Fin 5 → ℝ := ![0, θ 0, θ 1, θ 2, θ 3]
  have hpd_entry : ∀ (k : Fin 5) (j : Fin 5) (v : ℝ),
      HasDerivAt (fun t => Φ5 (Function.update u0 k t) j) v (u0 k) →
      pd Φ5 k u0 j = v := fun k j v hv => by
    have hd := hasDerivAt_update ((contDiff_pi.mp hΦ5) j) u0 k (u0 k)
    simp only [Function.update_eq_self] at hd
    rw [pd_apply hΦ5 k u0 j]
    exact hd.unique hv
  have hupd1 : ∀ t : ℝ, (fun i : Fin 4 => Function.update u0 1 t i.succ) = ![t, θ 1, θ 2, θ 3] :=
    fun t => by ext i; fin_cases i <;> rfl
  have hupd2 : ∀ t : ℝ, (fun i : Fin 4 => Function.update u0 2 t i.succ) = ![θ 0, t, θ 2, θ 3] :=
    fun t => by ext i; fin_cases i <;> rfl
  have hupd3 : ∀ t : ℝ, (fun i : Fin 4 => Function.update u0 3 t i.succ) = ![θ 0, θ 1, t, θ 3] :=
    fun t => by ext i; fin_cases i <;> rfl
  have hupd4 : ∀ t : ℝ, (fun i : Fin 4 => Function.update u0 4 t i.succ) = ![θ 0, θ 1, θ 2, t] :=
    fun t => by ext i; fin_cases i <;> rfl
  have hrow1 : pd Φ5 1 u0 =
      ![-Real.sin (θ 0),
        Real.cos (θ 0) * Real.cos (θ 1),
        Real.cos (θ 0) * Real.sin (θ 1) * Real.cos (θ 2),
        Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
        Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)] := by
    ext j; apply hpd_entry 1 j
    dsimp only [Φ5]; simp_rw [hupd1]
    change HasDerivAt (fun t => spherePhi ![t, θ 1, θ 2, θ 3] j) _ (θ 0)
    fin_cases j <;> dsimp only [spherePhi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    · exact Real.hasDerivAt_cos (θ 0)
    · exact (Real.hasDerivAt_sin (θ 0)).mul_const (Real.cos (θ 1))
    · exact ((Real.hasDerivAt_sin (θ 0)).mul_const (Real.sin (θ 1))).mul_const (Real.cos (θ 2))
    · exact (((Real.hasDerivAt_sin (θ 0)).mul_const (Real.sin (θ 1))).mul_const
        (Real.sin (θ 2))).mul_const (Real.cos (θ 3))
    · exact (((Real.hasDerivAt_sin (θ 0)).mul_const (Real.sin (θ 1))).mul_const
        (Real.sin (θ 2))).mul_const (Real.sin (θ 3))
  have hrow2 : pd Φ5 2 u0 =
      ![0,
        -Real.sin (θ 0) * Real.sin (θ 1),
        Real.sin (θ 0) * Real.cos (θ 1) * Real.cos (θ 2),
        Real.sin (θ 0) * Real.cos (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
        Real.sin (θ 0) * Real.cos (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)] := by
    ext j; apply hpd_entry 2 j
    dsimp only [Φ5]; simp_rw [hupd2]
    change HasDerivAt (fun t => spherePhi ![θ 0, t, θ 2, θ 3] j) _ (θ 1)
    fin_cases j <;> dsimp only [spherePhi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    · exact hasDerivAt_const (θ 1) _
    · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (θ 1)).const_mul (Real.sin (θ 0))
    · exact ((Real.hasDerivAt_sin (θ 1)).const_mul (Real.sin (θ 0))).mul_const (Real.cos (θ 2))
    · exact (((Real.hasDerivAt_sin (θ 1)).const_mul (Real.sin (θ 0))).mul_const
        (Real.sin (θ 2))).mul_const (Real.cos (θ 3))
    · exact (((Real.hasDerivAt_sin (θ 1)).const_mul (Real.sin (θ 0))).mul_const
        (Real.sin (θ 2))).mul_const (Real.sin (θ 3))
  have hrow3 : pd Φ5 3 u0 =
      ![0, 0,
        -Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2),
        Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2) * Real.cos (θ 3),
        Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2) * Real.sin (θ 3)] := by
    ext j; apply hpd_entry 3 j
    dsimp only [Φ5]; simp_rw [hupd3]
    change HasDerivAt (fun t => spherePhi ![θ 0, θ 1, t, θ 3] j) _ (θ 2)
    fin_cases j <;> dsimp only [spherePhi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    · exact hasDerivAt_const (θ 2) _
    · exact hasDerivAt_const (θ 2) _
    · simpa [mul_neg, neg_mul] using
        (Real.hasDerivAt_cos (θ 2)).const_mul (Real.sin (θ 0) * Real.sin (θ 1))
    · exact ((Real.hasDerivAt_sin (θ 2)).const_mul
        (Real.sin (θ 0) * Real.sin (θ 1))).mul_const (Real.cos (θ 3))
    · exact ((Real.hasDerivAt_sin (θ 2)).const_mul
        (Real.sin (θ 0) * Real.sin (θ 1))).mul_const (Real.sin (θ 3))
  have hrow4 : pd Φ5 4 u0 =
      ![0, 0, 0,
        -Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3),
        Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3)] := by
    ext j; apply hpd_entry 4 j
    dsimp only [Φ5]; simp_rw [hupd4]
    change HasDerivAt (fun t => spherePhi ![θ 0, θ 1, θ 2, t] j) _ (θ 3)
    fin_cases j
    · change HasDerivAt (fun _ => Real.cos (θ 0)) 0 (θ 3)
      exact hasDerivAt_const (θ 3) _
    · change HasDerivAt (fun _ => Real.sin (θ 0) * Real.cos (θ 1)) 0 (θ 3)
      exact hasDerivAt_const (θ 3) _
    · change HasDerivAt (fun _ => Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2)) 0 (θ 3)
      exact hasDerivAt_const (θ 3) _
    · change HasDerivAt
        (fun t => Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos t) _ (θ 3)
      simpa [mul_neg, neg_mul] using
        (Real.hasDerivAt_cos (θ 3)).const_mul (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2))
    · change HasDerivAt
        (fun t => Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin t) _ (θ 3)
      exact (Real.hasDerivAt_sin (θ 3)).const_mul
        (Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2))
  have hJ : Matrix.of (fun r : Fin 5 => match r with
      | 0 => spherePhi θ | 1 => pd Φ5 1 u0 | 2 => pd Φ5 2 u0
      | 3 => pd Φ5 3 u0 | 4 => pd Φ5 4 u0) =
      Matrix.of ![
        ![Real.cos (θ 0), Real.sin (θ 0) * Real.cos (θ 1),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)],
        ![-Real.sin (θ 0), Real.cos (θ 0) * Real.cos (θ 1),
          Real.cos (θ 0) * Real.sin (θ 1) * Real.cos (θ 2),
          Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
          Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)],
        ![0, -Real.sin (θ 0) * Real.sin (θ 1),
          Real.sin (θ 0) * Real.cos (θ 1) * Real.cos (θ 2),
          Real.sin (θ 0) * Real.cos (θ 1) * Real.sin (θ 2) * Real.cos (θ 3),
          Real.sin (θ 0) * Real.cos (θ 1) * Real.sin (θ 2) * Real.sin (θ 3)],
        ![0, 0, -Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2) * Real.cos (θ 3),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.cos (θ 2) * Real.sin (θ 3)],
        ![0, 0, 0,
          -Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.sin (θ 3),
          Real.sin (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 3)]] := by
    ext r c; fin_cases r <;> simp [hrow1, hrow2, hrow3, hrow4, spherePhi]
  change (Matrix.of (fun r : Fin 5 => match r with
      | 0 => spherePhi θ | 1 => pd Φ5 1 u0 | 2 => pd Φ5 2 u0
      | 3 => pd Φ5 3 u0 | 4 => pd Φ5 4 u0)).det = _
  rw [hJ]
  exact det_spherePhi_aux _ _ _ _ _ _ _ _
    (Real.cos_sq_add_sin_sq (θ 0)) (Real.cos_sq_add_sin_sq (θ 1))
    (Real.cos_sq_add_sin_sq (θ 2)) (Real.cos_sq_add_sin_sq (θ 3))

lemma chern4_hopf_spherePhi (θ : Fin 4 → ℝ) :
    chern4 (fun u : Fin 5 → ℝ => hopfProj (spherePhi (fun i => u i.succ))) Fin.succ
      ![0, θ 0, θ 1, θ 2, θ 3] =
      -6 * (Real.sin (θ 0) ^ 3 * Real.sin (θ 1) ^ 2 * Real.sin (θ 2)) := by
  let Φ5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun u => spherePhi (fun i => u i.succ)
  have hΦ5 : ContDiff ℝ ⊤ Φ5 :=
    contDiff_spherePhi.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ)
  let u0 : Fin 5 → ℝ := ![0, θ 0, θ 1, θ 2, θ 3]
  have hpd_hopf : ∀ r : Fin 4,
      pd (fun u => hopfProj (Φ5 u)) r.succ u0 =
      (1 / 2 : ℝ) • ∑ i : Fin 5, pd Φ5 r.succ u0 i • gammaR i := by
    intro r
    have hterm_cd : ∀ i : Fin 5, ContDiff ℝ ⊤ (fun u => Φ5 u i • gammaR i) := fun i =>
      ((contDiff_pi.mp hΦ5) i).smul (contDiff_const (c := gammaR i))
    have hsum_cd : ContDiff ℝ ⊤ (fun u => ∑ i : Fin 5, Φ5 u i • gammaR i) :=
      ContDiff.sum fun i _ => hterm_cd i
    have h1sum_cd : ContDiff ℝ ⊤ (fun u => (1 : Matrix (Fin 8) (Fin 8) ℝ) +
        ∑ i : Fin 5, Φ5 u i • gammaR i) :=
      (contDiff_const (c := (1 : Matrix (Fin 8) (Fin 8) ℝ))).add hsum_cd
    have hEq : (fun u => hopfProj (Φ5 u)) =
        fun u => (1 / 2 : ℝ) • ((1 : Matrix (Fin 8) (Fin 8) ℝ) +
          ∑ i : Fin 5, Φ5 u i • gammaR i) := rfl
    rw [hEq, pd_const_smul (1 / 2) h1sum_cd]
    congr 1
    rw [pd_add (contDiff_const (c := (1 : Matrix (Fin 8) (Fin 8) ℝ))) hsum_cd]
    have hc0 : pd (fun _ : Fin 5 → ℝ => (1 : Matrix (Fin 8) (Fin 8) ℝ)) r.succ u0 = 0 := by
      simp [pd]
    rw [hc0, zero_add, pd_sum Finset.univ (fun i _ => hterm_cd i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm : pd (fun y => Φ5 y i • gammaR i) r.succ u0 =
        pd (fun y => Φ5 y i) r.succ u0 • gammaR i := by
      dsimp only [pd]
      rw [fderiv_smul_const (((contDiff_pi.mp hΦ5) i).differentiable (by simp) u0)]
      rfl
    rw [hsm, ← pd_apply hΦ5 r.succ u0 i]
  change chern4 (fun u => hopfProj (Φ5 u)) Fin.succ u0 = _
  dsimp only [chern4]
  simp_rw [hpd_hopf]
  have hΦ5_u0 : Φ5 u0 = spherePhi θ := by
    ext j; dsimp only [Φ5, u0]; congr 1; ext i; fin_cases i <;> rfl
  -- Split hopfProj (Φ5 u0) = (1/2)•1 + (1/2)•(∑ Φ5 u0 i • Γ_i)
  let M4 : Fin 4 → Fin 5 → ℝ := fun r i => pd Φ5 r.succ u0 i
  have hsplit : ∀ σ : Equiv.Perm (Fin 4),
      (hopfProj (Φ5 u0) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 0) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 1) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 2) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 3) i • gammaR i)).trace =
      (1 / 32 : ℝ) * (((∑ i, M4 (σ 0) i • gammaR i) * (∑ i, M4 (σ 1) i • gammaR i) *
        (∑ i, M4 (σ 2) i • gammaR i) * (∑ i, M4 (σ 3) i • gammaR i)).trace +
        ((∑ i, spherePhi θ i • gammaR i) * (∑ i, M4 (σ 0) i • gammaR i) *
          (∑ i, M4 (σ 1) i • gammaR i) * (∑ i, M4 (σ 2) i • gammaR i) *
          (∑ i, M4 (σ 3) i • gammaR i)).trace) := by
    intro σ
    dsimp only [hopfProj]; rw [hΦ5_u0]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, one_mul,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    ring
  change (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (hopfProj (Φ5 u0) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 0) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 1) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 2) i • gammaR i) *
        ((1 / 2 : ℝ) • ∑ i, M4 (σ 3) i • gammaR i)).trace) = _
  simp_rw [hsplit]
  have hsum_split : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((1 / 32 : ℝ) * (((∑ i, M4 (σ 0) i • gammaR i) * (∑ i, M4 (σ 1) i • gammaR i) *
        (∑ i, M4 (σ 2) i • gammaR i) * (∑ i, M4 (σ 3) i • gammaR i)).trace +
        ((∑ i, spherePhi θ i • gammaR i) * (∑ i, M4 (σ 0) i • gammaR i) *
          (∑ i, M4 (σ 1) i • gammaR i) * (∑ i, M4 (σ 2) i • gammaR i) *
          (∑ i, M4 (σ 3) i • gammaR i)).trace))) =
      (1 / 32 : ℝ) * (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∑ i, M4 (σ 0) i • gammaR i) * (∑ i, M4 (σ 1) i • gammaR i) *
          (∑ i, M4 (σ 2) i • gammaR i) * (∑ i, M4 (σ 3) i • gammaR i)).trace) +
      (1 / 32 : ℝ) * (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∑ i, spherePhi θ i • gammaR i) * (∑ i, M4 (σ 0) i • gammaR i) *
          (∑ i, M4 (σ 1) i • gammaR i) * (∑ i, M4 (σ 2) i • gammaR i) *
          (∑ i, M4 (σ 3) i • gammaR i)).trace) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum_split, trace_gammaR_mul4_alt M4, mul_zero, zero_add]
  let J : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun r : Fin 5 => match r with
    | 0 => spherePhi θ
    | 1 => pd Φ5 1 u0
    | 2 => pd Φ5 2 u0
    | 3 => pd Φ5 3 u0
    | 4 => pd Φ5 4 u0
  have h5_eq : ∀ σ : Equiv.Perm (Fin 4),
      ((∑ i, spherePhi θ i • gammaR i) * (∑ i, M4 (σ 0) i • gammaR i) *
        (∑ i, M4 (σ 1) i • gammaR i) * (∑ i, M4 (σ 2) i • gammaR i) *
        (∑ i, M4 (σ 3) i • gammaR i)).trace =
      -8 * ((Equiv.Perm.sign σ : ℤ) : ℝ) * J.det := by
    intro σ
    let τ : Equiv.Perm (Fin 5) := perm5Of 0 σ
    have hJσ : Matrix.of (fun r : Fin 5 => match r with
        | 0 => spherePhi θ
        | 1 => M4 (σ 0)
        | 2 => M4 (σ 1)
        | 3 => M4 (σ 2)
        | 4 => M4 (σ 3)) = J.submatrix τ id := by
      have hJsucc : ∀ m : Fin 4, J m.succ = M4 m := fun m => by fin_cases m <;> rfl
      have hτ0 : τ 0 = 0 := perm5Of_zero 0 σ
      have hτ1 : τ 1 = (σ 0).succ := perm5Of_succ 0 σ 0
      have hτ2 : τ 2 = (σ 1).succ := perm5Of_succ 0 σ 1
      have hτ3 : τ 3 = (σ 2).succ := perm5Of_succ 0 σ 2
      have hτ4 : τ 4 = (σ 3).succ := perm5Of_succ 0 σ 3
      ext r c
      fin_cases r
      · change spherePhi θ c = J (τ 0) c; rw [hτ0]; rfl
      · change M4 (σ 0) c = J (τ 1) c; rw [hτ1, hJsucc]
      · change M4 (σ 1) c = J (τ 2) c; rw [hτ2, hJsucc]
      · change M4 (σ 2) c = J (τ 3) c; rw [hτ3, hJsucc]
      · change M4 (σ 3) c = J (τ 4) c; rw [hτ4, hJsucc]
    have htr := trace_five_linear_gammaR (J.submatrix τ id)
    rw [← hJσ] at htr
    simp only [Matrix.of_apply] at htr
    rw [htr, hJσ, Matrix.det_permute, show (Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign σ : ℤ) by
      simpa [τ] using sign_perm5Of 0 σ]
    ring
  simp_rw [h5_eq]
  have hsq : ∀ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-8 * ((Equiv.Perm.sign σ : ℤ) : ℝ) * J.det) =
      -8 * J.det := fun σ => by
    have h : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-8 * ((Equiv.Perm.sign σ : ℤ) : ℝ) * J.det)
        = -8 * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * J.det := by ring
      _ = -8 * J.det := by rw [h]; ring
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hdet := det_spherePhi_jac θ
  change (1 / 32 : ℝ) * (Nat.factorial 4 • (-8 * J.det)) = _
  rw [nsmul_eq_mul, show (Nat.factorial 4 : ℝ) = 24 by norm_num, hdet]
  ring

lemma box4Int_chern4_hopf_neg :
    box4Int (fun θ => chern4 (fun u : Fin 5 → ℝ => hopfProj (spherePhi (fun i => u i.succ)))
      Fin.succ ![0, θ 0, θ 1, θ 2, θ 3]) < 0 := by
  have heq : box4Int (fun θ => chern4 (fun u : Fin 5 → ℝ =>
        hopfProj (spherePhi (fun i => u i.succ))) Fin.succ ![0, θ 0, θ 1, θ 2, θ 3]) =
      -6 * (∫ t0 in (0 : ℝ)..π, Real.sin t0 ^ 3) *
        (∫ t1 in (0 : ℝ)..π, Real.sin t1 ^ 2) *
        (∫ t2 in (0 : ℝ)..π, Real.sin t2) *
        (∫ _t3 in (0 : ℝ)..(2 * π), (1 : ℝ)) := by
    dsimp only [box4Int]
    simp_rw [chern4_hopf_spherePhi]
    have hvec4_0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ => rfl
    have hvec4_1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ => rfl
    have hvec4_2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
    simp_rw [hvec4_0, hvec4_1, hvec4_2]
    have hinner : ∀ t0 t1 t2 : ℝ,
        (∫ _t3 in (0 : ℝ)..(2 * π), -6 * (Real.sin t0 ^ 3 * Real.sin t1 ^ 2 * Real.sin t2)) =
        -6 * (Real.sin t0 ^ 3 * Real.sin t1 ^ 2 * Real.sin t2) *
          (∫ _t3 in (0 : ℝ)..(2 * π), (1 : ℝ)) := fun t0 t1 t2 => by
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
        smul_eq_mul, mul_one, mul_comm]
    simp_rw [hinner]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  rw [heq]
  have hpos_pow : ∀ m : ℕ, 0 < ∫ t in (0 : ℝ)..π, Real.sin t ^ m := fun m =>
    intervalIntegral.integral_pos Real.pi_pos
      (Real.continuous_sin.pow m).continuousOn
      (fun t ht => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) ht.2) m)
      ⟨π / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
  have h3 := hpos_pow 3
  have h2 := hpos_pow 2
  have h1 : 0 < ∫ t in (0 : ℝ)..π, Real.sin t := by
    have h := hpos_pow 1; simp only [pow_one] at h; exact h
  have h4 : 0 < ∫ _t in (0 : ℝ)..(2 * π), (1 : ℝ) := by
    rw [intervalIntegral.integral_const]; simp [Real.pi_pos]
  have hprod : 0 < (∫ t0 in (0 : ℝ)..π, Real.sin t0 ^ 3) *
      (∫ t1 in (0 : ℝ)..π, Real.sin t1 ^ 2) *
      (∫ t2 in (0 : ℝ)..π, Real.sin t2) *
      (∫ _t3 in (0 : ℝ)..(2 * π), (1 : ℝ)) :=
    mul_pos (mul_pos (mul_pos h3 h2) h1) h4
  linarith

/-! #### Main analytical obstruction: no continuous trivialization of `hopfProj^{⊕k} ⊕ I_M` -/

lemma no_continuous_trivialization_hopf (k M : ℕ) (hk : 0 < k)
    (U : S4 → Matrix (Fin (4 * k + M)) (Fin k × Fin 8 ⊕ Fin M) ℝ)
    (V : S4 → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin (4 * k + M)) ℝ)
    (hUc : Continuous U) (hVc : Continuous V)
    (hUV : ∀ x, U x * V x = 1)
    (hVU : ∀ x, V x * U x =
      Matrix.fromBlocks (kronB (1 : Matrix (Fin k) (Fin k) ℝ) (hopfProj x.1)) 0 0 1)
    (_hPV : ∀ x, Matrix.fromBlocks (kronB (1 : Matrix (Fin k) (Fin k) ℝ) (hopfProj x.1)) 0 0 1 *
      V x = V x) :
    False := by
  let _ : CompactSpace S4 := compactSpace_S4
  let α2 := Fin (4 * k + M)
  let P1 : (Fin 5 → ℝ) → Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ := fun y =>
    Matrix.fromBlocks (kronB (1 : Matrix (Fin k) (Fin k) ℝ) (hopfProj y)) 0 0 1
  have hP1_cd : ContDiff ℝ ⊤ P1 := by
    rw [contDiff_matrix_iff]; intro i j
    cases i <;> cases j
    · rename_i p q
      simp only [P1, Matrix.fromBlocks_apply₁₁, kronB]
      exact contDiff_const.mul (contDiff_matrix_iff.mp contDiff_hopfProj p.2 q.2)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hP1_idem : ∀ x : S4, P1 x.1 * P1 x.1 = P1 x.1 := fun x => by
    simp only [P1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, one_mul]
    congr 1
    ext ⟨i1, a1⟩ ⟨i2, a2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [kronB]
    rw [Finset.sum_eq_single i1]
    · simp only [Matrix.one_apply_eq, one_mul]
      have hfac : ∀ a : Fin 8,
          hopfProj x.1 a1 a * ((1 : Matrix (Fin k) (Fin k) ℝ) i1 i2 * hopfProj x.1 a a2) =
          (1 : Matrix (Fin k) (Fin k) ℝ) i1 i2 * (hopfProj x.1 a1 a * hopfProj x.1 a a2) :=
        fun _ => by ring
      simp_rw [hfac, ← Finset.mul_sum]
      have hh := congr_fun (congr_fun (hopfProj_idem x.2) a1) a2
      rw [Matrix.mul_apply] at hh; rw [hh]
    · intro i _ hi; exact Finset.sum_eq_zero fun a _ => by simp [Matrix.one_apply, Ne.symm hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hP1_tr : ∀ x : S4, (P1 x.1).trace = ((4 * k + M : ℕ) : ℝ) := fun x => by
    change ∑ p : Fin k × Fin 8 ⊕ Fin M, P1 x.1 p p = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hd1 : ∀ (i : Fin k) (a : Fin 8),
        P1 x.1 (Sum.inl (i, a)) (Sum.inl (i, a)) = hopfProj x.1 a a :=
      fun i a => by
        dsimp only [P1]; rw [Matrix.fromBlocks_apply₁₁]; dsimp only [kronB]
        rw [Matrix.one_apply_eq, one_mul]
    have hd2 : ∀ m : Fin M, P1 x.1 (Sum.inr m) (Sum.inr m) = 1 := fun m => by
      dsimp only [P1]; rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
    simp_rw [hd1, hd2]
    have htr : ∑ a : Fin 8, hopfProj x.1 a a = 4 := hopfProj_trace x.1
    rw [htr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- Step 1: Smooth approximation of U and V on S4 so det((Ut * P1) * (P1 * Vt)) ≠ 0 on S4
  have hdet_open : IsOpen { A : Matrix α2 α2 ℝ | A.det ≠ 0 } :=
    isOpen_ne.preimage (Continuous.matrix_det continuous_id)
  have h1_mem : (1 : Matrix α2 α2 ℝ) ∈ { A : Matrix α2 α2 ℝ | A.det ≠ 0 } := by simp
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hdet_open 1 h1_mem
  -- Bound |P1|, |U|, |V| on compact S4
  have hbound : ∃ C : ℝ, 1 ≤ C ∧
      (∀ x : S4, ∀ i j, |P1 x.1 i j| ≤ C) ∧
      (∀ x : S4, ∀ i j, |U x i j| ≤ C) ∧
      (∀ x : S4, ∀ i j, |V x i j| ≤ C) := by
    have hP1c : Continuous (fun x : S4 => P1 x.1) := hP1_cd.continuous.comp continuous_subtype_val
    have hcont_norm : Continuous (fun x : S4 =>
        (∑ i : Fin k × Fin 8 ⊕ Fin M, ∑ j : Fin k × Fin 8 ⊕ Fin M, |P1 x.1 i j|) +
        (∑ i : α2, ∑ j : Fin k × Fin 8 ⊕ Fin M, |U x i j|) +
        (∑ i : Fin k × Fin 8 ⊕ Fin M, ∑ j : α2, |V x i j|)) :=
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp
            ((matrixCLE _ _).continuous.comp hP1c))).abs).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp
            ((matrixCLE _ _).continuous.comp hUc))).abs)).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp
            ((matrixCLE _ _).continuous.comp hVc))).abs)
    obtain ⟨x₀, _, hx₀⟩ := IsCompact.exists_isMaxOn isCompact_univ
      ⟨⟨fun i => if i = 0 then 1 else 0, by simp⟩, Set.mem_univ _⟩
      hcont_norm.continuousOn
    let C := max 1 ((∑ i : Fin k × Fin 8 ⊕ Fin M, ∑ j : Fin k × Fin 8 ⊕ Fin M, |P1 x₀.1 i j|) +
      (∑ i : α2, ∑ j : Fin k × Fin 8 ⊕ Fin M, |U x₀ i j|) +
      (∑ i : Fin k × Fin 8 ⊕ Fin M, ∑ j : α2, |V x₀ i j|))
    have hle_sum2 : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (f : γ → δ → ℝ) (i : γ) (j : δ),
        (∀ a b, 0 ≤ f a b) → f i j ≤ ∑ a, ∑ b, f a b := fun f i j hf =>
      (Finset.single_le_sum (f := fun b => f i b) (fun b _ => hf i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, f a b)
          (fun a _ => Finset.sum_nonneg fun b _ => hf a b) (Finset.mem_univ i))
    refine ⟨C, le_max_left _ _, ?_, ?_, ?_⟩
    · intro x i j
      have h1 := hle_sum2 (fun a b => |P1 x.1 a b|) i j (fun _ _ => abs_nonneg _)
      have h2 := hx₀ (Set.mem_univ x)
      have hnn1 : 0 ≤ ∑ i' : α2, ∑ j' : Fin k × Fin 8 ⊕ Fin M, |U x i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ ∑ i' : Fin k × Fin 8 ⊕ Fin M, ∑ j' : α2, |V x i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact h1.trans ((by linarith : _ ≤ _).trans (h2.trans (le_max_right _ _)))
    · intro x i j
      have h1 := hle_sum2 (fun a b => |U x a b|) i j (fun _ _ => abs_nonneg _)
      have h2 := hx₀ (Set.mem_univ x)
      have hnn1 : 0 ≤ ∑ i' : Fin k × Fin 8 ⊕ Fin M, ∑ j' : Fin k × Fin 8 ⊕ Fin M, |P1 x.1 i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ ∑ i' : Fin k × Fin 8 ⊕ Fin M, ∑ j' : α2, |V x i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact h1.trans ((by linarith : _ ≤ _).trans (h2.trans (le_max_right _ _)))
    · intro x i j
      have h1 := hle_sum2 (fun a b => |V x a b|) i j (fun _ _ => abs_nonneg _)
      have h2 := hx₀ (Set.mem_univ x)
      have hnn1 : 0 ≤ ∑ i' : Fin k × Fin 8 ⊕ Fin M, ∑ j' : Fin k × Fin 8 ⊕ Fin M, |P1 x.1 i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ ∑ i' : α2, ∑ j' : Fin k × Fin 8 ⊕ Fin M, |U x i' j'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact h1.trans ((by linarith : _ ≤ _).trans (h2.trans (le_max_right _ _)))
  obtain ⟨C, hC1, hP1b, hUb, hVb⟩ := hbound
  let K : ℝ := ((Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) + 1) ^ 2 * (C + 1) ^ 2
  have hKpos : 0 < K := by positivity
  let ε : ℝ := min 1 (δ / (4 * K))
  have hεpos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  obtain ⟨Ut, hUt_cd, hUt_b⟩ := exists_smooth_approx_matrix_S4 U hUc hεpos
  obtain ⟨Vt, hVt_cd, hVt_b⟩ := exists_smooth_approx_matrix_S4 V hVc hεpos
  let U1 : (Fin 5 → ℝ) → Matrix α2 (Fin k × Fin 8 ⊕ Fin M) ℝ := fun y => Ut y * P1 y
  let V1 : (Fin 5 → ℝ) → Matrix (Fin k × Fin 8 ⊕ Fin M) α2 ℝ := fun y => P1 y * Vt y
  let A : (Fin 5 → ℝ) → Matrix α2 α2 ℝ := fun y => U1 y * V1 y
  have hU1_cd : ContDiff ℝ ⊤ U1 :=
    contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hUt_cd.contDiffAt hP1_cd.contDiffAt
  have hV1_cd : ContDiff ℝ ⊤ V1 :=
    contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hP1_cd.contDiffAt hVt_cd.contDiffAt
  have hA_cd : ContDiff ℝ ⊤ A :=
    contDiff_iff_contDiffAt.mpr fun y => contDiffAt_matrix_mul hU1_cd.contDiffAt hV1_cd.contDiffAt
  have hU_P1 : ∀ x : S4, U x * P1 x.1 = U x := fun x => by
    dsimp only [P1]; rw [← hVU x, ← Matrix.mul_assoc, hUV x, Matrix.one_mul]
  have hA_det_ne : ∀ x : S4, (A x.1).det ≠ 0 := by
    intro x
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm, Matrix.norm_lt_iff hδ_pos]
    intro i j
    -- A x = Ut * P1 * P1 * Vt = Ut * P1 * Vt; U * V = (U * P1) * (P1 * V)
    have hA_eq : A x.1 = Ut x.1 * P1 x.1 * Vt x.1 := by
      dsimp only [A, U1, V1]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P1 x.1), hP1_idem x, ← Matrix.mul_assoc]
    have h1_eq : (1 : Matrix α2 α2 ℝ) = U x * P1 x.1 * V x := by
      rw [hU_P1 x, hUV x]
    have hdiff : A x.1 - 1 =
        (Ut x.1 - U x) * P1 x.1 * Vt x.1 + U x * P1 x.1 * (Vt x.1 - V x) := by
      rw [hA_eq, h1_eq, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hVt_le : ∀ r c, |Vt x.1 r c| ≤ C + 1 := fun r c => by
      have h1 := hVt_b x r c
      have h2 := hVb x r c
      have h3 : ε ≤ 1 := min_le_left _ _
      linarith [abs_sub_abs_le_abs_sub (Vt x.1 r c) (V x r c)]
    have htri : ∀ (X : Matrix α2 (Fin k × Fin 8 ⊕ Fin M) ℝ)
        (Y : Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ)
        (Z : Matrix (Fin k × Fin 8 ⊕ Fin M) α2 ℝ) (bX bY bZ : ℝ),
        0 ≤ bX → 0 ≤ bY → 0 ≤ bZ →
        (∀ r c, |X r c| ≤ bX) → (∀ r c, |Y r c| ≤ bY) → (∀ r c, |Z r c| ≤ bZ) →
        |(X * Y * Z) i j| ≤ (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 * (bX * bY * bZ) := by
      intro X Y Z bX bY bZ hbX hbY hbZ hXb hYb hZb
      rw [Matrix.mul_apply]
      calc |∑ l : Fin k × Fin 8 ⊕ Fin M, (X * Y) i l * Z l j|
          ≤ ∑ l : Fin k × Fin 8 ⊕ Fin M, |(X * Y) i l * Z l j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin k × Fin 8 ⊕ Fin M,
              ((Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) * (bX * bY)) * bZ := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, Matrix.mul_apply]
            refine mul_le_mul ?_ (hZb l j) (abs_nonneg _) (by positivity)
            calc |∑ m : Fin k × Fin 8 ⊕ Fin M, X i m * Y m l|
                ≤ ∑ m : Fin k × Fin 8 ⊕ Fin M, |X i m * Y m l| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m : Fin k × Fin 8 ⊕ Fin M, bX * bY := Finset.sum_le_sum fun m _ => by
                  rw [abs_mul]; exact mul_le_mul (hXb i m) (hYb m l) (abs_nonneg _) hbX
              _ = (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) * (bX * bY) := by simp
        _ = (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 * (bX * bY * bZ) := by simp; ring
    have ht1 := htri (Ut x.1 - U x) (P1 x.1) (Vt x.1) ε C (C + 1) (le_of_lt hεpos) (by linarith)
      (by linarith) (fun r c => le_of_lt (hUt_b x r c)) (hP1b x) hVt_le
    have ht2 := htri (U x) (P1 x.1) (Vt x.1 - V x) C C ε (by linarith) (by linarith)
      (le_of_lt hεpos) (hUb x) (hP1b x) (fun r c => le_of_lt (hVt_b x r c))
    have hnorm : ‖(A x.1 - 1) i j‖ = |(A x.1 - 1) i j| := rfl
    rw [hnorm, hdiff, Matrix.add_apply]
    have hcard : (0 : ℝ) ≤ (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) := Nat.cast_nonneg _
    have hle1 : (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 * (ε * C * (C + 1)) ≤ ε * K := by
      dsimp only [K]
      have h1 : (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 ≤
          ((Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : C * (C + 1) ≤ (C + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hle2 : (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 * (C * C * ε) ≤ ε * K := by
      dsimp only [K]
      have h1 : (Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) ^ 2 ≤
          ((Fintype.card (Fin k × Fin 8 ⊕ Fin M) : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : C * C ≤ (C + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hεK : ε * K ≤ δ / 4 := by
      have h1 : ε ≤ δ / (4 * K) := min_le_right _ _
      calc ε * K ≤ (δ / (4 * K)) * K := mul_le_mul_of_nonneg_right h1 (le_of_lt hKpos)
        _ = δ / 4 := by field_simp
    calc |((Ut x.1 - U x) * P1 x.1 * Vt x.1) i j + (U x * P1 x.1 * (Vt x.1 - V x)) i j|
        ≤ |((Ut x.1 - U x) * P1 x.1 * Vt x.1) i j| + |(U x * P1 x.1 * (Vt x.1 - V x)) i j| :=
          abs_add_le _ _
      _ ≤ ε * K + ε * K := add_le_add (ht1.trans hle1) (ht2.trans hle2)
      _ ≤ δ / 4 + δ / 4 := add_le_add hεK hεK
      _ < δ := by linarith
  -- Step 2: Exact smooth inverse V2 = V1 * A⁻¹ on S4!
  let V2 : (Fin 5 → ℝ) → Matrix (Fin k × Fin 8 ⊕ Fin M) α2 ℝ := fun y =>
    V1 y * ((A y).det⁻¹ • (A y).adjugate)
  have hV2_cdAt : ∀ x : S4, ContDiffAt ℝ ⊤ V2 x.1 := fun x =>
    contDiffAt_matrix_mul hV1_cd.contDiffAt
      (((contDiffAt_matrix_det hA_cd.contDiffAt).inv (hA_det_ne x)).smul
        (contDiffAt_matrix_adjugate hA_cd.contDiffAt))
  have hU1_V2 : ∀ x : S4, U1 x.1 * V2 x.1 = 1 := fun x => by
    dsimp only [V2]; rw [← Matrix.mul_assoc]
    change A x.1 * ((A x.1).det⁻¹ • (A x.1).adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hA_det_ne x), one_smul]
  have hP1_V2 : ∀ x : S4, P1 x.1 * V2 x.1 = V2 x.1 := fun x => by
    dsimp only [V2, V1]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP1_idem x]
  have hU1_P1 : ∀ x : S4, U1 x.1 * P1 x.1 = U1 x.1 := fun x => by
    dsimp only [U1]; rw [Matrix.mul_assoc, hP1_idem x]
  have hV2_U1 : ∀ x : S4, V2 x.1 * U1 x.1 = P1 x.1 := fun x => by
    let E := P1 x.1 - V2 x.1 * U1 x.1
    have hV2U1_sq : (V2 x.1 * U1 x.1) * (V2 x.1 * U1 x.1) = V2 x.1 * U1 x.1 := by
      calc (V2 x.1 * U1 x.1) * (V2 x.1 * U1 x.1)
          = V2 x.1 * (U1 x.1 * V2 x.1) * U1 x.1 := by simp only [Matrix.mul_assoc]
        _ = V2 x.1 * U1 x.1 := by rw [hU1_V2 x, Matrix.mul_one]
    have hE_idem : E * E = E := by
      dsimp only [E]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP1_idem x, hV2U1_sq,
        ← Matrix.mul_assoc (P1 x.1), hP1_V2 x, Matrix.mul_assoc (V2 x.1), hU1_P1 x]
      abel
    have hE_tr : E.trace = 0 := by
      dsimp only [E]
      rw [Matrix.trace_sub, hP1_tr x, Matrix.trace_mul_comm, hU1_V2 x, Matrix.trace_one,
        Fintype.card_fin, sub_self]
    have hE0 := idempotent_zero_of_trace_zero E hE_idem hE_tr
    exact (sub_eq_zero.mp hE0).symm
  -- Step 3: Smooth idempotent homotopy H : (Fin 5 → ℝ) → Matrix (α1 ⊕ α2) (α1 ⊕ α2) ℝ
  let Φ5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun u => spherePhi (fun i => u i.succ)
  have hΦ5_cd : ContDiff ℝ ⊤ Φ5 :=
    contDiff_spherePhi.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ)
  let H : (Fin 5 → ℝ) →
      Matrix ((Fin k × Fin 8 ⊕ Fin M) ⊕ α2) ((Fin k × Fin 8 ⊕ Fin M) ⊕ α2) ℝ := fun u =>
    Matrix.fromBlocks
      ((Real.cos (u 0) ^ 2) • P1 (Φ5 u))
      ((Real.cos (u 0) * Real.sin (u 0)) • V2 (Φ5 u))
      ((Real.cos (u 0) * Real.sin (u 0)) • U1 (Φ5 u))
      ((Real.sin (u 0) ^ 2) • (1 : Matrix α2 α2 ℝ))
  have hH_cd : ContDiff ℝ ⊤ H := by
    have hP1Φ : ContDiff ℝ ⊤ (fun u => P1 (Φ5 u)) := hP1_cd.comp hΦ5_cd
    have hU1Φ : ContDiff ℝ ⊤ (fun u => U1 (Φ5 u)) := hU1_cd.comp hΦ5_cd
    have hV2Φ : ContDiff ℝ ⊤ (fun u => V2 (Φ5 u)) :=
      contDiff_iff_contDiffAt.mpr fun u => by
        change ContDiffAt ℝ ⊤ (V2 ∘ Φ5) u
        exact (hV2_cdAt ⟨Φ5 u, spherePhi_mem_S4 _⟩).comp u hΦ5_cd.contDiffAt
    have hcos : ContDiff ℝ ⊤ (fun u : Fin 5 → ℝ => Real.cos (u 0)) :=
      Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 0)
    have hsin : ContDiff ℝ ⊤ (fun u : Fin 5 → ℝ => Real.sin (u 0)) :=
      Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)
    rw [contDiff_matrix_iff]; intro i j
    cases i <;> cases j
    · rename_i r c; simp only [H, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      exact (hcos.pow 2).mul (contDiff_matrix_iff.mp hP1Φ r c)
    · rename_i r c; simp only [H, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      exact (hcos.mul hsin).mul (contDiff_matrix_iff.mp hV2Φ r c)
    · rename_i r c; simp only [H, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact (hcos.mul hsin).mul (contDiff_matrix_iff.mp hU1Φ r c)
    · rename_i r c; simp only [H, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      exact (hsin.pow 2).mul contDiff_const
  have hH_idem : ∀ u, H u * H u = H u := fun u => by
    have hp1 := hP1_idem ⟨Φ5 u, spherePhi_mem_S4 _⟩
    have hv2u1 := hV2_U1 ⟨Φ5 u, spherePhi_mem_S4 _⟩
    have hp1v2 := hP1_V2 ⟨Φ5 u, spherePhi_mem_S4 _⟩
    have hu1p1 := hU1_P1 ⟨Φ5 u, spherePhi_mem_S4 _⟩
    have hu1v2 := hU1_V2 ⟨Φ5 u, spherePhi_mem_S4 _⟩
    have hcs := Real.sin_sq_add_cos_sq (u 0)
    have h11 : Real.cos (u 0) ^ 2 * Real.cos (u 0) ^ 2 +
        Real.cos (u 0) * Real.sin (u 0) * (Real.cos (u 0) * Real.sin (u 0)) =
        Real.cos (u 0) ^ 2 := by
      calc _ = Real.cos (u 0) ^ 2 * (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) := by ring
        _ = Real.cos (u 0) ^ 2 := by rw [hcs, mul_one]
    have h12 : Real.cos (u 0) ^ 2 * (Real.cos (u 0) * Real.sin (u 0)) +
        Real.cos (u 0) * Real.sin (u 0) * Real.sin (u 0) ^ 2 =
        Real.cos (u 0) * Real.sin (u 0) := by
      calc _ = Real.cos (u 0) * Real.sin (u 0) *
            (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) := by ring
        _ = Real.cos (u 0) * Real.sin (u 0) := by rw [hcs, mul_one]
    have h21 : Real.cos (u 0) * Real.sin (u 0) * Real.cos (u 0) ^ 2 +
        Real.sin (u 0) ^ 2 * (Real.cos (u 0) * Real.sin (u 0)) =
        Real.cos (u 0) * Real.sin (u 0) := by
      calc _ = Real.cos (u 0) * Real.sin (u 0) *
            (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) := by ring
        _ = Real.cos (u 0) * Real.sin (u 0) := by rw [hcs, mul_one]
    have h22 : Real.cos (u 0) * Real.sin (u 0) * (Real.cos (u 0) * Real.sin (u 0)) +
        Real.sin (u 0) ^ 2 * Real.sin (u 0) ^ 2 = Real.sin (u 0) ^ 2 := by
      calc _ = Real.sin (u 0) ^ 2 * (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) := by ring
        _ = Real.sin (u 0) ^ 2 := by rw [hcs, mul_one]
    simp only [H, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hp1, hv2u1, hp1v2, hu1p1, hu1v2, Matrix.mul_one, Matrix.one_mul, ← add_smul,
      h11, h12, h21, h22]
  -- Step 4: Apply 5-axis divergence identity and integrate over the 5-box!
  have hdiv0 :
      box5Int (fun u => ∑ p : Fin 5, (-1 : ℝ) ^ p.1 * pd (chern4 H p.succAbove) p u) = 0 := by
    have : (fun u => ∑ p : Fin 5, (-1 : ℝ) ^ p.1 * pd (chern4 H p.succAbove) p u) = fun _ => 0 :=
      funext (chern4_div_zero hH_cd hH_idem)
    rw [this]; dsimp only [box5Int, box4Int]; simp
  have hfc : ∀ p ∈ (Finset.univ : Finset (Fin 5)),
      Continuous (fun u => (-1 : ℝ) ^ p.1 * pd (chern4 H p.succAbove) p u) := fun p _ =>
    continuous_const.mul (contDiff_pd (contDiff_chern4 hH_cd p.succAbove) p).continuous
  rw [box5Int_sum Finset.univ hfc] at hdiv0
  simp_rw [box5Int_const_mul] at hdiv0
  -- Show boundary terms p = 1, 2, 3, 4 vanish!
  have hbdry_p123 : ∀ (p : Fin 5), p = 1 ∨ p = 2 ∨ p = 3 →
      ∀ (u : Fin 5 → ℝ) (t : ℝ), (t = 0 ∨ t = π) →
      chern4 H p.succAbove (Function.update u p t) = 0 := by
    intro p hp u t ht
    -- At u_p ∈ {0, π}, Φ5 (Function.update (Function.update u p t) 4 s) is independent of s,
    -- so pd H 4 (Function.update u p t) = 0!
    have hsin0 : Real.sin t = 0 := by rcases ht with rfl | rfl <;> simp
    have hconst4 : ∀ s : ℝ, H (Function.update (Function.update u p t) 4 s) =
        H (Function.update u p t) := by
      intro s
      have hΦeq :
          Φ5 (Function.update (Function.update u p t) 4 s) = Φ5 (Function.update u p t) := by
        ext j
        rcases hp with rfl | rfl | rfl <;>
          (fin_cases j <;> simp [Φ5, spherePhi, hsin0])
      have h0eq : (Function.update (Function.update u p t) 4 s) 0 = (Function.update u p t) 0 := by
        simp
      simp only [H, hΦeq, h0eq]
    have hpd4 : pd H 4 (Function.update u p t) = 0 := by
      have hd1 := hasDerivAt_update hH_cd (Function.update u p t) 4 ((Function.update u p t) 4)
      simp only [Function.update_eq_self] at hd1
      have hd2 : HasDerivAt (fun s => H (Function.update (Function.update u p t) 4 s)) 0
          ((Function.update u p t) 4) := by
        simp_rw [hconst4]; exact hasDerivAt_const _ _
      exact hd1.unique hd2
    have h4mem : ∃ m : Fin 4, p.succAbove m = 4 := by
      rcases hp with rfl | rfl | rfl <;> exact ⟨3, by decide⟩
    obtain ⟨m, hm⟩ := h4mem
    dsimp only [chern4]
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨j, hj'⟩ : ∃ j : Fin 4, σ j = m := ⟨σ.symm m, σ.apply_symm_apply m⟩
    have hj : p.succAbove (σ j) = 4 := by rw [hj', hm]
    fin_cases j
    · change p.succAbove (σ 0) = 4 at hj; rw [hj, hpd4]; simp
    · change p.succAbove (σ 1) = 4 at hj; rw [hj, hpd4]; simp
    · change p.succAbove (σ 2) = 4 at hj; rw [hj, hpd4]; simp
    · change p.succAbove (σ 3) = 4 at hj; rw [hj, hpd4]; simp
  have hbdry_p4 : ∀ u : Fin 5 → ℝ,
      chern4 H (4 : Fin 5).succAbove (Function.update u 4 (2 * π)) =
      chern4 H (4 : Fin 5).succAbove (Function.update u 4 0) := by
    intro u
    let v4 : Fin 5 → ℝ := (2 * π) • Pi.single (4 : Fin 5) (1 : ℝ)
    let shift : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun y => y + v4
    have hH_shift : ∀ y, H (shift y) = H y := fun y => by
      have hΦs : Φ5 (shift y) = Φ5 y := by
        have : (fun i : Fin 4 => shift y i.succ) =
            fun i : Fin 4 => if i = 3 then y (3 : Fin 4).succ + 2 * π else y i.succ := by
          ext i; fin_cases i <;> simp [shift, v4]
        dsimp only [Φ5]; rw [this]; exact spherePhi_periodic _
      have h0s : shift y 0 = y 0 := by simp [shift, v4]
      simp only [H, hΦs, h0s]
    have hpd_shift : ∀ k y, pd H k (shift y) = pd H k y := fun k y => by
      have h1 : H ∘ shift = H := funext hH_shift
      have hds : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Fin 5 → ℝ)) y := by
        change HasFDerivAt (fun x => id x + v4) (ContinuousLinearMap.id ℝ (Fin 5 → ℝ)) y
        exact (hasFDerivAt_id (𝕜 := ℝ) y).add_const v4
      have hdH := (hH_cd.differentiable (by simp) (shift y)).hasFDerivAt.comp y hds
      have heq := hdH.fderiv
      rw [h1] at heq
      dsimp only [pd]
      rw [heq]; rfl
    have hup : Function.update u 4 (2 * π) = shift (Function.update u 4 0) := by
      ext i; fin_cases i <;> simp [shift, v4]
    rw [hup]
    dsimp only [chern4]
    simp_rw [hH_shift, hpd_shift]
  have hbox_p1 : box5Int (pd (chern4 H (1 : Fin 5).succAbove) 1) = 0 :=
    box5Int_pd_zero_of_bdry (contDiff_chern4 hH_cd _) 1 (by decide) fun u => by
      simp [hbdry_p123 1 (Or.inl rfl) u π (Or.inr rfl),
        hbdry_p123 1 (Or.inl rfl) u 0 (Or.inl rfl)]
  have hbox_p2 : box5Int (pd (chern4 H (2 : Fin 5).succAbove) 2) = 0 :=
    box5Int_pd_zero_of_bdry (contDiff_chern4 hH_cd _) 2 (by decide) fun u => by
      simp [hbdry_p123 2 (Or.inr (Or.inl rfl)) u π (Or.inr rfl),
        hbdry_p123 2 (Or.inr (Or.inl rfl)) u 0 (Or.inl rfl)]
  have hbox_p3 : box5Int (pd (chern4 H (3 : Fin 5).succAbove) 3) = 0 :=
    box5Int_pd_zero_of_bdry (contDiff_chern4 hH_cd _) 3 (by decide) fun u => by
      simp [hbdry_p123 3 (Or.inr (Or.inr rfl)) u π (Or.inr rfl),
        hbdry_p123 3 (Or.inr (Or.inr rfl)) u 0 (Or.inl rfl)]
  have hbox_p4 : box5Int (pd (chern4 H (4 : Fin 5).succAbove) 4) = 0 :=
    box5Int_pd_zero_of_bdry (contDiff_chern4 hH_cd _) 4 (by decide) fun u => by
      simpa using hbdry_p4 u
  simp only [Fin.sum_univ_five, hbox_p1, hbox_p2, hbox_p3, hbox_p4, mul_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul] at hdiv0
  rw [box5Int_pd0 (contDiff_chern4 hH_cd (0 : Fin 5).succAbove)] at hdiv0
  -- Step 5: Evaluate s = π/2 (zero!) and s = 0 (k * chern4 hopfProj < 0!)
  have h_pi2 : ∀ θ : Fin 4 → ℝ,
      chern4 H (0 : Fin 5).succAbove ![π / 2, θ 0, θ 1, θ 2, θ 3] = 0 := by
    intro θ
    have hpd_zero : ∀ r : Fin 4, pd H r.succ ![π / 2, θ 0, θ 1, θ 2, θ 3] = 0 := fun r => by
      have hconst : ∀ s : ℝ, H (Function.update ![π / 2, θ 0, θ 1, θ 2, θ 3] r.succ s) =
          Matrix.fromBlocks 0 0 0 (1 : Matrix α2 α2 ℝ) := fun s => by
        have h0 :
            Function.update (![π / 2, θ 0, θ 1, θ 2, θ 3] : Fin 5 → ℝ) r.succ s 0 = π / 2 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]; rfl
        simp [H, h0, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hd1 := hasDerivAt_update hH_cd ![π / 2, θ 0, θ 1, θ 2, θ 3] r.succ
        ((![π / 2, θ 0, θ 1, θ 2, θ 3] : Fin 5 → ℝ) r.succ)
      simp only [Function.update_eq_self] at hd1
      have hd2 : HasDerivAt
          (fun s => H (Function.update ![π / 2, θ 0, θ 1, θ 2, θ 3] r.succ s)) 0
          ((![π / 2, θ 0, θ 1, θ 2, θ 3] : Fin 5 → ℝ) r.succ) := by
        simp_rw [hconst]; exact hasDerivAt_const _ _
      exact hd1.unique hd2
    dsimp only [chern4]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : (0 : Fin 5).succAbove (σ 0) = (σ 0).succ := rfl
    rw [h0, hpd_zero (σ 0)]; simp
  have h_s0 : ∀ θ : Fin 4 → ℝ,
      chern4 H (0 : Fin 5).succAbove ![0, θ 0, θ 1, θ 2, θ 3] =
      (k : ℝ) * chern4 (fun u => hopfProj (Φ5 u)) Fin.succ ![0, θ 0, θ 1, θ 2, θ 3] := by
    intro θ
    let u0 : Fin 5 → ℝ := ![0, θ 0, θ 1, θ 2, θ 3]
    have hH0 : H u0 = Matrix.fromBlocks (P1 (Φ5 u0)) 0 0 0 := by
      simp [H, u0]
    have hpd0 : ∀ r : Fin 4,
        pd H r.succ u0 = Matrix.fromBlocks (pd (fun u => P1 (Φ5 u)) r.succ u0) 0 0 0 := by
      intro r
      have hEq : ∀ s : ℝ, H (Function.update u0 r.succ s) =
          Matrix.fromBlocks (P1 (Φ5 (Function.update u0 r.succ s))) 0 0 0 := fun s => by
        have h0 : Function.update u0 r.succ s 0 = 0 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]; rfl
        simp [H, h0]
      have hP1Φ : ContDiff ℝ ⊤ (fun u => P1 (Φ5 u)) := hP1_cd.comp hΦ5_cd
      ext i j
      have hd1 := hasDerivAt_update (contDiff_matrix_iff.mp hH_cd i j) u0 r.succ (u0 r.succ)
      simp only [Function.update_eq_self] at hd1
      rw [pd_matrix_entry hH_cd]
      cases i <;> cases j
      · rename_i a b
        have hd2 := hasDerivAt_update (contDiff_matrix_iff.mp hP1Φ a b) u0 r.succ (u0 r.succ)
        simp only [Function.update_eq_self] at hd2
        have hfun : (fun s => H (Function.update u0 r.succ s) (Sum.inl a) (Sum.inl b)) =
            fun s => P1 (Φ5 (Function.update u0 r.succ s)) a b := by
          ext s; rw [hEq s]; rfl
        rw [hfun] at hd1
        rw [Matrix.fromBlocks_apply₁₁, pd_matrix_entry hP1Φ]
        exact hd1.unique hd2
      · rename_i a b
        have hfun :
            (fun s => H (Function.update u0 r.succ s) (Sum.inl a) (Sum.inr b)) = fun _ => 0 := by
          ext s; rw [hEq s]; rfl
        rw [hfun] at hd1; exact hd1.unique (hasDerivAt_const _ _)
      · rename_i a b
        have hfun :
            (fun s => H (Function.update u0 r.succ s) (Sum.inr a) (Sum.inl b)) = fun _ => 0 := by
          ext s; rw [hEq s]; rfl
        rw [hfun] at hd1; exact hd1.unique (hasDerivAt_const _ _)
      · rename_i a b
        have hfun :
            (fun s => H (Function.update u0 r.succ s) (Sum.inr a) (Sum.inr b)) = fun _ => 0 := by
          ext s; rw [hEq s]; rfl
        rw [hfun] at hd1; exact hd1.unique (hasDerivAt_const _ _)
    have hpdP1 : ∀ r : Fin 4, pd (fun u => P1 (Φ5 u)) r.succ u0 =
        Matrix.fromBlocks (kronB (1 : Matrix (Fin k) (Fin k) ℝ)
          (pd (fun u => hopfProj (Φ5 u)) r.succ u0)) 0 0 0 := by
      intro r
      have hP1Φ : ContDiff ℝ ⊤ (fun u => P1 (Φ5 u)) := hP1_cd.comp hΦ5_cd
      have hhΦ : ContDiff ℝ ⊤ (fun u => hopfProj (Φ5 u)) := contDiff_hopfProj.comp hΦ5_cd
      ext i j
      rw [pd_matrix_entry hP1Φ]
      cases i <;> cases j
      · rename_i p q
        simp only [P1, Matrix.fromBlocks_apply₁₁, kronB]
        have hsc := pd_const_smul ((1 : Matrix (Fin k) (Fin k) ℝ) p.1 q.1)
          (contDiff_matrix_iff.mp hhΦ p.2 q.2) r.succ u0
        simpa only [smul_eq_mul, pd_matrix_entry hhΦ] using hsc
      · simp [P1, pd]
      · simp [P1, pd]
      · simp [P1, pd]
    change chern4 H (0 : Fin 5).succAbove u0 =
      (k : ℝ) * chern4 (fun u => hopfProj (Φ5 u)) Fin.succ u0
    dsimp only [chern4]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsucc : ∀ m : Fin 4, (0 : Fin 5).succAbove m = m.succ := fun _ => rfl
    simp_rw [hsucc, hH0, hpd0, hpdP1]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have htr_blk : ∀ (X : Matrix (Fin k × Fin 8 ⊕ Fin M) (Fin k × Fin 8 ⊕ Fin M) ℝ),
        (Matrix.fromBlocks X (0 : Matrix (Fin k × Fin 8 ⊕ Fin M) α2 ℝ) 0 0).trace = X.trace :=
      fun X => by simp [Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type]
    rw [htr_blk]
    simp only [P1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have htr_blk2 : ∀ (Y : Matrix (Fin k × Fin 8) (Fin k × Fin 8) ℝ),
        (Matrix.fromBlocks Y (0 : Matrix (Fin k × Fin 8) (Fin M) ℝ) 0 0).trace = Y.trace :=
      fun Y => by
      simp [Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type]
    rw [htr_blk2]
    have hkm : ∀ (B1 B2 : Matrix (Fin 8) (Fin 8) ℝ),
        kronB (1 : Matrix (Fin k) (Fin k) ℝ) B1 * kronB (1 : Matrix (Fin k) (Fin k) ℝ) B2 =
        kronB (1 : Matrix (Fin k) (Fin k) ℝ) (B1 * B2) := fun B1 B2 => by
      ext ⟨i1, a1⟩ ⟨i2, a2⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; dsimp only [kronB]
      rw [Finset.sum_eq_single i1]
      · simp only [Matrix.one_apply_eq, one_mul]
        have hfac : ∀ a : Fin 8,
            B1 a1 a * ((1 : Matrix (Fin k) (Fin k) ℝ) i1 i2 * B2 a a2) =
            (1 : Matrix (Fin k) (Fin k) ℝ) i1 i2 * (B1 a1 a * B2 a a2) := fun _ => by ring
        simp_rw [hfac, ← Finset.mul_sum, ← Matrix.mul_apply]
      · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.one_apply, Ne.symm hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hkm, hkm, hkm, hkm]
    have hktr : ∀ (B : Matrix (Fin 8) (Fin 8) ℝ),
        (kronB (1 : Matrix (Fin k) (Fin k) ℝ) B).trace = (k : ℝ) * B.trace := fun B => by
      rw [Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, kronB, Matrix.one_apply_eq, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [hktr]; ring
  have hbox_pi2 :
      box4Int (fun θ => chern4 H (0 : Fin 5).succAbove ![π / 2, θ 0, θ 1, θ 2, θ 3]) = 0 := by
    simp_rw [h_pi2]; dsimp only [box4Int]; simp
  have hbox_s0 : box4Int (fun θ => chern4 H (0 : Fin 5).succAbove ![0, θ 0, θ 1, θ 2, θ 3]) =
      (k : ℝ) * box4Int (fun θ => chern4 (fun u => hopfProj (Φ5 u)) Fin.succ
        ![0, θ 0, θ 1, θ 2, θ 3]) := by
    dsimp only [box4Int]
    simp_rw [h_s0]
    simp only [intervalIntegral.integral_const_mul]
  rw [hbox_pi2, hbox_s0, zero_sub, neg_eq_zero] at hdiv0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hneg := box4Int_chern4_hopf_neg
  have : (k : ℝ) * box4Int (fun θ => chern4 (fun u => hopfProj (Φ5 u)) Fin.succ
      ![0, θ 0, θ 1, θ 2, θ 3]) < 0 := mul_neg_of_pos_of_neg hk_pos hneg
  linarith

end Mo223404B

namespace Mo223404

open OMA.S_mo_223404

lemma partB_S4_infinite_order :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : T2Space B)
      (_ : Topology.CWComplex (Set.univ : Set B))
      (_ : Topology.RelCWComplex.Finite (Set.univ : Set B))
      (g : KO B),
      g ∈ ReducedKO B ∧ ∀ k : ℕ, 0 < k → k • g ≠ 0 := by
  let P : S4 → Matrix (Fin 8) (Fin 8) ℝ := fun x => Mo223404B.hopfProj x.1
  have hPc : Continuous P :=
    continuous_pi fun i => continuous_pi fun j =>
      ((Mo223404B.contDiff_matrix_iff.mp Mo223404B.contDiff_hopfProj i j).continuous).comp
        continuous_subtype_val
  have hPi : ∀ x : S4, P x * P x = P x := fun x => Mo223404B.hopfProj_idem x.2
  have hPt : ∀ x : S4, (P x).trace = (4 : ℝ) := fun x => Mo223404B.hopfProj_trace x.1
  let E : RealVectorBundle S4 := projBundle P hPc hPi 4 hPt
  refine ⟨S4, inferInstance, inferInstance, instCWComplexS4, instFiniteCWS4,
    reducedClass E, AddSubgroup.subset_closure ⟨E, rfl⟩, fun k hk htor => ?_⟩
  obtain ⟨M, U, V, hUc, hVc, hUV, hVU, hPV⟩ :=
    reducedClass_torsion_gives_trivialization P hPc hPi hPt k hk htor
  exact Mo223404B.no_continuous_trivialization_hopf k M hk U V
    ((Mo223404B.matrixCLE _ _).symm.continuous.comp hUc)
    ((Mo223404B.matrixCLE _ _).symm.continuous.comp hVc)
    hUV hVU hPV

end Mo223404

theorem OMA.solution : type_of% @OMA.S_mo_223404.main :=
  ⟨Mo223404.partA_symm_finite_order, Mo223404.partB_S4_infinite_order⟩
