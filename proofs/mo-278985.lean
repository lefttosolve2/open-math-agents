import OMAStatements.S_mo_278985
import Mathlib

namespace OMA.P_mo_278985

open OMA.S_mo_278985
open scoped Matrix

private lemma proj_add_proj_eq_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (h : IsCompl P Q) (x : V) :
    (P.projectionOnto Q h x : V) + (Q.projectionOnto P h.symm x : V) = x := by
  have hx : x ∈ P ⊔ Q := by rw [h.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  have h1 : P.projectionOnto Q h (a + b) = ⟨a, ha⟩ := by
    rw [map_add, Submodule.projectionOnto_apply_left h ⟨a, ha⟩,
      Submodule.projectionOnto_apply_right h ⟨b, hb⟩, add_zero]
  have h2 : Q.projectionOnto P h.symm (a + b) = ⟨b, hb⟩ := by
    rw [map_add, Submodule.projectionOnto_apply_right h.symm ⟨a, ha⟩,
      Submodule.projectionOnto_apply_left h.symm ⟨b, hb⟩, zero_add]
  rw [h1, h2]

private def IsAltNondeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ x, ω x x = 0) ∧ (∀ x, (∀ y, ω x y = 0) → x = 0)

private lemma skew_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (halt : ∀ x, ω x x = 0) (x y : V) :
    ω x y = -ω y x := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
  linarith

private def symplOrth {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (S : Submodule ℝ V) : Submodule ℝ V where
  carrier := { x | ∀ y ∈ S, ω x y = 0 }
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' y _ := by simp
  smul_mem' c x hx y hy := by simp [hx y hy]

private lemma finrank_symplOrth {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : IsAltNondeg ω) (S : Submodule ℝ V) :
    Module.finrank ℝ (symplOrth ω S) + Module.finrank ℝ S = Module.finrank ℝ V := by
  let Φ : V →ₗ[ℝ] Module.Dual ℝ S :=
    { toFun := fun v => (ω v).comp S.subtype
      map_add' := fun u v => by ext ⟨x, _⟩; simp
      map_smul' := fun c v => by ext ⟨x, _⟩; simp }
  have hker : LinearMap.ker Φ = symplOrth ω S := by
    ext v
    simp only [LinearMap.mem_ker, symplOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk]
    constructor
    · intro hv y hy
      exact LinearMap.congr_fun hv ⟨y, hy⟩
    · intro hv
      ext ⟨y, hy⟩
      exact hv y hy
  have hsurj_ω : Function.Surjective (ω : V →ₗ[ℝ] Module.Dual ℝ V) := by
    have hinj : Function.Injective (ω : V →ₗ[ℝ] Module.Dual ℝ V) := by
      intro u v huv
      apply sub_eq_zero.mp
      apply hω.2
      intro y
      have h1 := LinearMap.congr_fun huv y
      simp only [map_sub, LinearMap.sub_apply]
      linarith
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm |>.mp hinj
  have hsurj : Function.Surjective Φ := by
    intro φ
    obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
    let p : V →ₗ[ℝ] S := S.projectionOnto S' hS'
    let ψ : Module.Dual ℝ V := φ.comp p
    obtain ⟨v, hv⟩ := hsurj_ω ψ
    refine ⟨v, ?_⟩
    ext ⟨y, hy⟩
    have h1 := LinearMap.congr_fun hv y
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
      ψ, p] at h1 ⊢
    rw [h1]
    have hp : S.projectionOnto S' hS' y = ⟨y, hy⟩ :=
      Submodule.projectionOnto_apply_left hS' ⟨y, hy⟩
    rw [hp]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker, add_comm] at hrn
  exact hrn

private lemma restrict_altNondeg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (halt : ∀ x, ω x x = 0) (W : Submodule ℝ V) :
    IsAltNondeg (ω.restrict W) ↔ W ⊓ symplOrth ω W = ⊥ := by
  constructor
  · intro ⟨_, hnd⟩
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxO⟩
    have h0 : (⟨x, hxW⟩ : W) = 0 := hnd ⟨x, hxW⟩ fun y => hxO y.1 y.2
    exact congrArg Subtype.val h0
  · intro hdisj
    refine ⟨fun x => halt x.1, fun x hx => ?_⟩
    have hmem : x.1 ∈ W ⊓ symplOrth ω W := ⟨x.2, fun y hy => hx ⟨y, hy⟩⟩
    rw [hdisj] at hmem
    exact Subtype.ext hmem

private lemma sympl_isCompl_of_altNondeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (hω : IsAltNondeg ω)
    (W : Submodule ℝ V) (hW : IsAltNondeg (ω.restrict W)) :
    IsCompl W (symplOrth ω W) := by
  have hdisj : Disjoint W (symplOrth ω W) := by
    rw [disjoint_iff]
    exact (restrict_altNondeg_iff hω.1 W).mp hW
  have hcodisj : Codisjoint W (symplOrth ω W) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (symplOrth ω W)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
    rw [h1, add_comm]
    exact finrank_symplOrth hω W
  exact ⟨hdisj, hcodisj⟩

private lemma exists_hyperbolic_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : IsAltNondeg ω) {v : V} (hv : v ≠ 0) :
    ∃ f : V, ω v f = 1 := by
  have hex : ∃ y, ω v y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (hω.2 v hall)
  rcases hex with ⟨y, hy⟩
  exact ⟨(ω v y)⁻¹ • y, by simp [inv_mul_cancel₀ hy]⟩

private lemma exists_dual_isotropic_aux :
    ∀ (p : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ω : LinearMap.BilinForm ℝ V), IsAltNondeg ω →
      ∀ (U : Submodule ℝ V), Module.finrank ℝ U = p →
      (∀ x ∈ U, ∀ y ∈ U, ω x y = 0) →
      ∃ U' : Submodule ℝ V, Module.finrank ℝ U' = p ∧
        (∀ x ∈ U', ∀ y ∈ U', ω x y = 0) ∧
        U ⊓ U' = ⊥ ∧ IsAltNondeg (ω.restrict (U ⊔ U'))
  | 0, V, _, _, _, ω, hω, U, hUdim, _ => by
    have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp hUdim
    refine ⟨⊥, finrank_bot ℝ V, fun x hx _ _ => by have hx0 : x = 0 := hx; simp [hx0],
      by simp [hUbot], ?_⟩
    rw [hUbot, sup_bot_eq]
    exact ⟨fun x => hω.1 x.1, fun x _ => Subtype.ext (show x.1 = 0 from x.2)⟩
  | p + 1, V, _, _, _, ω, hω, U, hUdim, hUiso => by
    have hUpos : 0 < Module.finrank ℝ U := by omega
    obtain ⟨⟨u₀, hu₀U⟩, hu₀ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hUpos
    let L₀ : Submodule ℝ U := Submodule.span ℝ {(⟨u₀, hu₀U⟩ : U)}
    obtain ⟨U₁_sub, hU₁_compl⟩ := Submodule.exists_isCompl L₀
    let U₁ : Submodule ℝ V := U₁_sub.map U.subtype
    have hU₁_le : U₁ ≤ U := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have hU_eq : Submodule.span ℝ {u₀} ⊔ U₁ = U := by
      apply le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀U)) hU₁_le)
      intro x hx
      have hmem : (⟨x, hx⟩ : U) ∈ L₀ ⊔ U₁_sub := by rw [hU₁_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
      have hval : a.1 + b.1 = x := congrArg Subtype.val hab
      rw [← hval]
      refine Submodule.add_mem_sup ?_ ⟨b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp ha with ⟨c, hc⟩
      rw [← congrArg Subtype.val hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u₀))
    have hL₀_dim : Module.finrank ℝ L₀ = 1 := finrank_span_singleton hu₀ne
    have hU₁_dim : Module.finrank ℝ U₁ = p := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq L₀ U₁_sub
      rw [hU₁_compl.sup_eq_top, hU₁_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        hL₀_dim] at h1
      have h2 : Module.finrank ℝ U₁ = Module.finrank ℝ U₁_sub :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype U₁_sub).symm
      omega
    have hlt_orth : Module.finrank ℝ (symplOrth ω U) < Module.finrank ℝ (symplOrth ω U₁) := by
      have h1 := finrank_symplOrth hω U
      have h2 := finrank_symplOrth hω U₁
      omega
    have hnot_le : ¬ symplOrth ω U₁ ≤ symplOrth ω U := fun hle =>
      not_le_of_gt hlt_orth (Submodule.finrank_mono hle)
    obtain ⟨v₀, hv₀1, hv₀not⟩ := SetLike.not_le_iff_exists.mp hnot_le
    have hωu₀v₀ : ω u₀ v₀ ≠ 0 := by
      intro h0
      apply hv₀not
      intro y hy
      rw [← hU_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [map_add, map_smul, smul_eq_mul, skew_symm hω.1 v₀ u₀, h0, neg_zero, mul_zero,
        zero_add, hv₀1 b hb]
    let v : V := (ω u₀ v₀)⁻¹ • v₀
    have hωu₀v : ω u₀ v = 1 := by simp [v, inv_mul_cancel₀ hωu₀v₀]
    have hv_orth_U₁ : v ∈ symplOrth ω U₁ := Submodule.smul_mem _ _ hv₀1
    let P : Submodule ℝ V := Submodule.span ℝ {u₀, v}
    have hP_nd : IsAltNondeg (ω.restrict P) := by
      refine ⟨fun x => hω.1 x.1, fun x hx => ?_⟩
      rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
      have hu0_mem : u₀ ∈ P := Submodule.subset_span (by simp)
      have hv_mem : v ∈ P := Submodule.subset_span (by simp)
      have h1 : ω x.1 v = 0 := hx ⟨v, hv_mem⟩
      have h2 : ω x.1 u₀ = 0 := hx ⟨u₀, hu0_mem⟩
      rw [← hab] at h1 h2
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hω.1 v, hω.1 u₀, hωu₀v, mul_zero, add_zero, zero_add, mul_one] at h1 h2
      rw [skew_symm hω.1 v u₀, hωu₀v] at h2
      have ha0 : a = 0 := h1
      have hb0 : b = 0 := by linarith
      apply Subtype.ext
      rw [← hab, ha0, hb0]
      simp
    let H : Submodule ℝ V := symplOrth ω P
    have hP_compl : IsCompl P H := sympl_isCompl_of_altNondeg hω P hP_nd
    have hH_nd : IsAltNondeg (ω.restrict H) := by
      refine ⟨fun x => hω.1 x.1, fun x hx => ?_⟩
      apply Subtype.ext
      apply hω.2 x.1
      intro y
      have hy : y ∈ P ⊔ H := by rw [hP_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hy with ⟨yp, hyp, yh, hyh, rfl⟩
      rw [map_add, x.2 yp hyp, zero_add]
      exact hx ⟨yh, hyh⟩
    have hU₁_le_H : U₁ ≤ H := by
      intro x hx y hy
      rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : ω x u₀ = 0 := hUiso x (hU₁_le hx) u₀ hu₀U
      have h2 : ω x v = 0 := by rw [skew_symm hω.1 x v, hv_orth_U₁ x hx, neg_zero]
      rw [h1, h2]; ring
    let U₁H : Submodule ℝ H := U₁.comap H.subtype
    have hU₁H_dim : Module.finrank ℝ U₁H = p := by
      have heq : U₁H.map H.subtype = U₁ := Submodule.map_comap_eq_self (by simpa using hU₁_le_H)
      have h1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H.subtype H.injective_subtype U₁H)
      rw [heq, hU₁_dim] at h1
      exact h1
    have hU₁H_iso : ∀ x ∈ U₁H, ∀ y ∈ U₁H, (ω.restrict H) x y = 0 :=
      fun x hx y hy => hUiso x.1 (hU₁_le hx) y.1 (hU₁_le hy)
    obtain ⟨U₁'H, hU₁'H_dim, hU₁'H_iso, hU₁'H_disj, hU₁'H_nd⟩ :=
      exists_dual_isotropic_aux p (ω.restrict H) hH_nd U₁H hU₁H_dim hU₁H_iso
    let U₁' : Submodule ℝ V := U₁'H.map H.subtype
    have hU₁'_le_H : U₁' ≤ H := by rintro x ⟨y, _, rfl⟩; exact y.2
    let U' : Submodule ℝ V := Submodule.span ℝ {v} ⊔ U₁'
    have hU'_iso : ∀ x ∈ U', ∀ y ∈ U', ω x y = 0 := by
      intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, y2, hy2, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨c1, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy1 with ⟨c2, rfl⟩
      have hx2H : x2 ∈ H := hU₁'_le_H hx2
      have hy2H : y2 ∈ H := hU₁'_le_H hy2
      have hvP : v ∈ P := Submodule.subset_span (by simp)
      have h12 : ω v y2 = 0 := by rw [skew_symm hω.1 v y2, hy2H v hvP, neg_zero]
      have h21 : ω x2 v = 0 := hx2H v hvP
      have h22 : ω x2 y2 = 0 := by
        rcases hx2 with ⟨ax, hax, rfl⟩
        rcases hy2 with ⟨ay, hay, rfl⟩
        exact hU₁'H_iso ax hax ay hay
      simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hω.1 v, h12, h21, h22]
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero] at hωu₀v
      norm_num at hωu₀v
    have hU'_dim : Module.finrank ℝ U' = p + 1 := by
      have hdisj : Submodule.span ℝ {v} ⊓ U₁' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        have hxP : x ∈ P := (Submodule.span_mono (by simp : ({v} : Set V) ⊆ {u₀, v})) hx1
        have hxH : x ∈ H := hU₁'_le_H hx2
        have hbot : x ∈ P ⊓ H := ⟨hxP, hxH⟩
        rw [hP_compl.inf_eq_bot] at hbot
        exact hbot
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {v}) U₁'
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv_ne0] at h1
      change Module.finrank ℝ U' = 1 + Module.finrank ℝ U₁' at h1
      have h2 : Module.finrank ℝ U₁' = p := by
        rw [← hU₁'H_dim]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H.subtype H.injective_subtype U₁'H).symm
      omega
    have hUU'_disj : U ⊓ U' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxU, hxU'⟩
      rw [← hU_eq] at hxU
      rcases Submodule.mem_sup.mp hxU with ⟨a1, ha1, a2, ha2, ha⟩
      rcases Submodule.mem_sup.mp hxU' with ⟨b1, hb1, b2, hb2, hb⟩
      have ha1P : a1 ∈ P := (Submodule.span_mono (by simp : ({u₀} : Set V) ⊆ {u₀, v})) ha1
      have hb1P : b1 ∈ P := (Submodule.span_mono (by simp : ({v} : Set V) ⊆ {u₀, v})) hb1
      have hdiffP : a1 - b1 ∈ P := P.sub_mem ha1P hb1P
      have hdiffH : b2 - a2 ∈ H := H.sub_mem (hU₁'_le_H hb2) (hU₁_le_H ha2)
      have heq : a1 - b1 = b2 - a2 := by
        have : a1 + a2 = b1 + b2 := ha.trans hb.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b2, ← this, add_comm])
      have h0 : a1 - b1 = 0 := by
        have hmem : a1 - b1 ∈ P ⊓ H := ⟨hdiffP, heq ▸ hdiffH⟩
        rw [hP_compl.inf_eq_bot] at hmem
        exact hmem
      have ha1b1 : a1 = b1 := sub_eq_zero.mp h0
      have ha2b2 : a2 = b2 := (sub_eq_zero.mp (heq.symm.trans h0)).symm
      rcases Submodule.mem_span_singleton.mp ha1 with ⟨c1, hc1⟩
      rcases Submodule.mem_span_singleton.mp hb1 with ⟨c2, hc2⟩
      have hc10 : c1 = 0 := by
        have h1 : ω (c1 • u₀) v = ω (c2 • v) v := by rw [hc1, hc2, ha1b1]
        simp [hωu₀v, hω.1 v] at h1
        exact h1
      have ha1_0 : a1 = 0 := by rw [← hc1, hc10, zero_smul]
      have ha2_0 : a2 = 0 := by
        rcases hb2 with ⟨y, hy, hy_eq⟩
        change y.1 = b2 at hy_eq
        have hy1 : y ∈ U₁H := by
          change y.1 ∈ U₁
          rw [hy_eq, ← ha2b2]
          exact ha2
        have hmem : y ∈ U₁H ⊓ U₁'H := ⟨hy1, hy⟩
        rw [hU₁'H_disj] at hmem
        have hy0 : y = 0 := hmem
        rw [ha2b2, ← hy_eq, hy0]
        rfl
      rw [← ha, ha1_0, ha2_0, add_zero]
    have hUU'_nd : IsAltNondeg (ω.restrict (U ⊔ U')) := by
      refine ⟨fun x => hω.1 x.1, fun x hx => ?_⟩
      have hx_sup : x.1 ∈ P ⊔ (U₁ ⊔ U₁') := by
        have h1 : U ⊔ U' = P ⊔ (U₁ ⊔ U₁') := by
          rw [← hU_eq]
          change (Submodule.span ℝ {u₀} ⊔ U₁) ⊔ (Submodule.span ℝ {v} ⊔ U₁') =
            Submodule.span ℝ {u₀, v} ⊔ (U₁ ⊔ U₁')
          have hP_eq : Submodule.span ℝ {u₀, v} = Submodule.span ℝ {u₀} ⊔ Submodule.span ℝ {v} := by
            rw [← Submodule.span_union, Set.singleton_union]
          rw [hP_eq]
          ac_rfl
        rw [← h1]; exact x.2
      rcases Submodule.mem_sup.mp hx_sup with ⟨xp, hxp, xh, hxh, hxeq⟩
      have hxhH : xh ∈ H := (sup_le hU₁_le_H hU₁'_le_H) hxh
      have hxp0 : xp = 0 := by
        have hxp_sub : (⟨xp, hxp⟩ : P) = 0 := hP_nd.2 ⟨xp, hxp⟩ fun y => by
          have hy_mem : y.1 ∈ U ⊔ U' := by
            have hPle : P ≤ U ⊔ U' := by
              refine Submodule.span_le.mpr ?_
              rintro z (rfl | rfl)
              · exact Submodule.mem_sup_left hu₀U
              · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span rfl))
            exact hPle y.2
          have h0 := hx ⟨y.1, hy_mem⟩
          change ω x.1 y.1 = 0 at h0
          rw [← hxeq, map_add, LinearMap.add_apply, hxhH y.1 y.2, add_zero] at h0
          exact h0
        exact congrArg Subtype.val hxp_sub
      have hxh0 : xh = 0 := by
        have hxh_mem : (⟨xh, hxhH⟩ : H) ∈ U₁H ⊔ U₁'H := by
          rcases Submodule.mem_sup.mp hxh with ⟨z1, hz1, z2, hz2, hzeq⟩
          rcases hz2 with ⟨z2', hz2', rfl⟩
          have hz1H : z1 ∈ H := hU₁_le_H hz1
          have heqH : (⟨xh, hxhH⟩ : H) = ⟨z1, hz1H⟩ + z2' := Subtype.ext hzeq.symm
          rw [heqH]
          exact Submodule.add_mem_sup hz1 hz2'
        have h0 : (⟨⟨xh, hxhH⟩, hxh_mem⟩ : ↥(U₁H ⊔ U₁'H)) = 0 := hU₁'H_nd.2 _ fun y => by
          have hy_mem : y.1.1 ∈ U ⊔ U' := by
            rcases Submodule.mem_sup.mp y.2 with ⟨z1, hz1, z2, hz2, hzeq⟩
            have hval : z1.1 + z2.1 = y.1.1 := congrArg (fun a : H => a.1) hzeq
            rw [← hval]
            exact Submodule.add_mem_sup (hU₁_le hz1) (Submodule.mem_sup_right ⟨z2, hz2, rfl⟩)
          have h0 := hx ⟨y.1.1, hy_mem⟩
          change ω x.1 y.1.1 = 0 at h0
          rw [← hxeq, hxp0, zero_add] at h0
          exact h0
        exact congrArg (fun a : ↥(U₁H ⊔ U₁'H) => a.1.1) h0
      apply Subtype.ext
      rw [← hxeq, hxp0, hxh0, add_zero]
      rfl
    exact ⟨U', hU'_dim, hU'_iso, hUU'_disj, hUU'_nd⟩

private lemma exists_anti_symplectomorphism :
    ∀ (d : ℕ) {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
      [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
      (ω₁ : LinearMap.BilinForm ℝ V₁) (ω₂ : LinearMap.BilinForm ℝ V₂),
      IsAltNondeg ω₁ → IsAltNondeg ω₂ →
      Module.finrank ℝ V₁ = d → Module.finrank ℝ V₂ = d →
      ∃ ψ : V₁ ≃ₗ[ℝ] V₂, ∀ x y, ω₂ (ψ x) (ψ y) = -ω₁ x y := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro V₁ V₂ _ _ _ _ _ _ ω₁ ω₂ hω₁ hω₂ hd₁ hd₂
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V₁ := Module.finrank_zero_iff.mp hd₁
      have : Subsingleton V₂ := Module.finrank_zero_iff.mp hd₂
      refine ⟨LinearEquiv.ofLinearMap (0 : V₁ →ₗ[ℝ] V₂) (0 : V₂ →ₗ[ℝ] V₁)
        (by ext x; exact Subsingleton.elim _ _) (by ext x; exact Subsingleton.elim _ _),
        fun x y => ?_⟩
      simp [Subsingleton.elim x 0]
    · have hpos₁ : 0 < Module.finrank ℝ V₁ := by omega
      have hpos₂ : 0 < Module.finrank ℝ V₂ := by omega
      obtain ⟨e₁, he₁⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos₁
      obtain ⟨e₂, he₂⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos₂
      obtain ⟨f₁, hf₁⟩ := exists_hyperbolic_pair hω₁ he₁
      obtain ⟨f₂, hf₂⟩ := exists_hyperbolic_pair hω₂ he₂
      let P₁ : Submodule ℝ V₁ := Submodule.span ℝ {e₁, f₁}
      let P₂ : Submodule ℝ V₂ := Submodule.span ℝ {e₂, f₂}
      have hP₁_nd : IsAltNondeg (ω₁.restrict P₁) := by
        refine ⟨fun x => hω₁.1 x.1, fun x hx => ?_⟩
        rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
        have h1 : ω₁ x.1 f₁ = 0 := hx ⟨f₁, Submodule.subset_span (by simp)⟩
        have h2 : ω₁ x.1 e₁ = 0 := hx ⟨e₁, Submodule.subset_span (by simp)⟩
        rw [← hab] at h1 h2
        simp [hω₁.1 e₁, hω₁.1 f₁, hf₁, skew_symm hω₁.1 f₁ e₁] at h1 h2
        apply Subtype.ext; rw [← hab, h1, h2]; simp
      have hP₂_nd : IsAltNondeg (ω₂.restrict P₂) := by
        refine ⟨fun x => hω₂.1 x.1, fun x hx => ?_⟩
        rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
        have h1 : ω₂ x.1 f₂ = 0 := hx ⟨f₂, Submodule.subset_span (by simp)⟩
        have h2 : ω₂ x.1 e₂ = 0 := hx ⟨e₂, Submodule.subset_span (by simp)⟩
        rw [← hab] at h1 h2
        simp [hω₂.1 e₂, hω₂.1 f₂, hf₂, skew_symm hω₂.1 f₂ e₂] at h1 h2
        apply Subtype.ext; rw [← hab, h1, h2]; simp
      let H₁ := symplOrth ω₁ P₁
      let H₂ := symplOrth ω₂ P₂
      have hC₁ : IsCompl P₁ H₁ := sympl_isCompl_of_altNondeg hω₁ P₁ hP₁_nd
      have hC₂ : IsCompl P₂ H₂ := sympl_isCompl_of_altNondeg hω₂ P₂ hP₂_nd
      have hP₁_dim : Module.finrank ℝ P₁ = 2 := by
        have hli : LinearIndependent ℝ ![e₁, f₁] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hsum : g 0 • e₁ + g 1 • f₁ = 0 := by simpa [Fin.sum_univ_two] using hg
          have h1 : ω₁ (g 0 • e₁ + g 1 • f₁) f₁ = 0 := by rw [hsum, map_zero]; rfl
          have h2 : ω₁ (g 0 • e₁ + g 1 • f₁) e₁ = 0 := by rw [hsum, map_zero]; rfl
          simp [hω₁.1 e₁, hω₁.1 f₁, hf₁, skew_symm hω₁.1 f₁ e₁] at h1 h2
          fin_cases i <;> assumption
        have hsp : Submodule.span ℝ (Set.range ![e₁, f₁]) = P₁ := by
          congr 1; ext x; simp; tauto
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
      have hP₂_dim : Module.finrank ℝ P₂ = 2 := by
        have hli : LinearIndependent ℝ ![e₂, f₂] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hsum : g 0 • e₂ + g 1 • f₂ = 0 := by simpa [Fin.sum_univ_two] using hg
          have h1 : ω₂ (g 0 • e₂ + g 1 • f₂) f₂ = 0 := by rw [hsum, map_zero]; rfl
          have h2 : ω₂ (g 0 • e₂ + g 1 • f₂) e₂ = 0 := by rw [hsum, map_zero]; rfl
          simp [hω₂.1 e₂, hω₂.1 f₂, hf₂, skew_symm hω₂.1 f₂ e₂] at h1 h2
          fin_cases i <;> assumption
        have hsp : Submodule.span ℝ (Set.range ![e₂, f₂]) = P₂ := by
          congr 1; ext x; simp; tauto
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
      have hH₁_dim : Module.finrank ℝ H₁ = d - 2 := by
        have h1 := finrank_symplOrth hω₁ P₁
        change Module.finrank ℝ H₁ + Module.finrank ℝ P₁ = Module.finrank ℝ V₁ at h1
        omega
      have hH₂_dim : Module.finrank ℝ H₂ = d - 2 := by
        have h2 := finrank_symplOrth hω₂ P₂
        change Module.finrank ℝ H₂ + Module.finrank ℝ P₂ = Module.finrank ℝ V₂ at h2
        omega
      have hd_ge2 : 2 ≤ d := by
        have h1 := finrank_symplOrth hω₁ P₁
        omega
      have hH₁_nd : IsAltNondeg (ω₁.restrict H₁) := by
        refine ⟨fun x => hω₁.1 x.1, fun x hx => Subtype.ext (hω₁.2 x.1 fun y => ?_)⟩
        have hy : y ∈ P₁ ⊔ H₁ := by rw [hC₁.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨yp, hyp, yh, hyh, rfl⟩
        rw [map_add, x.2 yp hyp, zero_add]; exact hx ⟨yh, hyh⟩
      have hH₂_nd : IsAltNondeg (ω₂.restrict H₂) := by
        refine ⟨fun x => hω₂.1 x.1, fun x hx => Subtype.ext (hω₂.2 x.1 fun y => ?_)⟩
        have hy : y ∈ P₂ ⊔ H₂ := by rw [hC₂.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨yp, hyp, yh, hyh, rfl⟩
        rw [map_add, x.2 yp hyp, zero_add]; exact hx ⟨yh, hyh⟩
      obtain ⟨ψH, hψH⟩ := ih (d - 2) (by omega) (ω₁.restrict H₁) (ω₂.restrict H₂) hH₁_nd hH₂_nd
        hH₁_dim hH₂_dim
      let decomp₁ : V₁ ≃ₗ[ℝ] (P₁ × H₁) := (Submodule.prodEquivOfIsCompl P₁ H₁ hC₁).symm
      let decomp₂ : (P₂ × H₂) ≃ₗ[ℝ] V₂ := Submodule.prodEquivOfIsCompl P₂ H₂ hC₂
      let ψP_fun : P₁ →ₗ[ℝ] P₂ :=
        { toFun := fun x => ⟨ω₁ x.1 f₁ • e₂ + ω₁ x.1 e₁ • f₂,
            Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' := fun x y => by apply Subtype.ext; simp [add_smul]; abel
          map_smul' := fun c x => by apply Subtype.ext; simp [mul_smul, smul_add] }
      let ψP_inv : P₂ →ₗ[ℝ] P₁ :=
        { toFun := fun y => ⟨ω₂ y.1 f₂ • e₁ + ω₂ y.1 e₂ • f₁,
            Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' := fun x y => by apply Subtype.ext; simp [add_smul]; abel
          map_smul' := fun c x => by apply Subtype.ext; simp [mul_smul, smul_add] }
      have hψP_left : ∀ x : P₁, ψP_inv (ψP_fun x) = x := by
        intro x
        rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
        apply Subtype.ext
        simp only [ψP_inv, ψP_fun, LinearMap.coe_mk, AddHom.coe_mk, ← hab]
        simp [hω₁.1 e₁, hω₁.1 f₁, hf₁, skew_symm hω₁.1 f₁ e₁,
          hω₂.1 e₂, hω₂.1 f₂, hf₂, skew_symm hω₂.1 f₂ e₂]
      have hψP_right : ∀ y : P₂, ψP_fun (ψP_inv y) = y := by
        intro y
        rcases Submodule.mem_span_pair.mp y.2 with ⟨a, b, hab⟩
        apply Subtype.ext
        simp only [ψP_inv, ψP_fun, LinearMap.coe_mk, AddHom.coe_mk, ← hab]
        simp [hω₁.1 e₁, hω₁.1 f₁, hf₁, skew_symm hω₁.1 f₁ e₁,
          hω₂.1 e₂, hω₂.1 f₂, hf₂, skew_symm hω₂.1 f₂ e₂]
      let ψP : P₁ ≃ₗ[ℝ] P₂ := LinearEquiv.ofLinearMap ψP_fun ψP_inv
        (LinearMap.ext hψP_right) (LinearMap.ext hψP_left)
      have hψP_anti : ∀ x y : P₁, ω₂ (ψP x).1 (ψP y).1 = -ω₁ x.1 y.1 := by
        intro x y
        rcases Submodule.mem_span_pair.mp x.2 with ⟨ax, bx, hax⟩
        rcases Submodule.mem_span_pair.mp y.2 with ⟨ay, by_, hay⟩
        change ω₂ (ω₁ x.1 f₁ • e₂ + ω₁ x.1 e₁ • f₂) (ω₁ y.1 f₁ • e₂ + ω₁ y.1 e₁ • f₂) = -ω₁ x.1 y.1
        rw [← hax, ← hay]
        simp [hω₁.1 e₁, hω₁.1 f₁, hf₁, skew_symm hω₁.1 f₁ e₁,
          hω₂.1 e₂, hω₂.1 f₂, hf₂, skew_symm hω₂.1 f₂ e₂]
        ring
      let ψ : V₁ ≃ₗ[ℝ] V₂ := decomp₁.trans ((ψP.prodCongr ψH).trans decomp₂)
      refine ⟨ψ, fun x y => ?_⟩
      obtain ⟨⟨xp, xh⟩, rfl⟩ := decomp₁.symm.surjective x
      obtain ⟨⟨yp, yh⟩, rfl⟩ := decomp₁.symm.surjective y
      have hdecomp_eq : ∀ (p : P₁) (h : H₁), decomp₁.symm (p, h) = p.1 + h.1 := fun _ _ => rfl
      have hψ_eq : ∀ (p : P₁) (h : H₁), ψ (decomp₁.symm (p, h)) = (ψP p).1 + (ψH h).1 := by
        intro p h; simp [ψ, decomp₂]
      rw [hψ_eq, hψ_eq, hdecomp_eq, hdecomp_eq]
      have h1 : ω₂ (ψP xp).1 (ψH yh).1 = 0 := by
        rw [skew_symm hω₂.1, (ψH yh).2 (ψP xp).1 (ψP xp).2, neg_zero]
      have h2 : ω₂ (ψH xh).1 (ψP yp).1 = 0 := (ψH xh).2 (ψP yp).1 (ψP yp).2
      have h3 : ω₁ xp.1 yh.1 = 0 := by rw [skew_symm hω₁.1, yh.2 xp.1 xp.2, neg_zero]
      have h4 : ω₁ xh.1 yp.1 = 0 := xh.2 yp.1 yp.2
      simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, add_zero, zero_add]
      have hH : ω₂ (ψH xh).1 (ψH yh).1 = -ω₁ xh.1 yh.1 := hψH xh yh
      rw [hψP_anti xp yp, hH]
      ring

private lemma nonempty_transverseLagrangians {n : ℕ}
    (ω : LinearMap.BilinForm ℝ (SymplSpace n)) (K : Submodule ℝ (SymplSpace n))
    (hω : IsSymplecticForm ω) (hK : Module.finrank ℝ K = n) :
    (transverseLagrangians ω K).Nonempty := by
  have hnd : IsAltNondeg ω := hω
  let U : Submodule ℝ (SymplSpace n) := K ⊓ symplOrth ω K
  let UK : Submodule ℝ K := U.comap K.subtype
  obtain ⟨WK, hWK⟩ := Submodule.exists_isCompl UK
  let W : Submodule ℝ (SymplSpace n) := WK.map K.subtype
  have hW_le_K : W ≤ K := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hU_le_K : U ≤ K := inf_le_left
  have hK_eq : U ⊔ W = K := by
    apply le_antisymm (sup_le hU_le_K hW_le_K)
    intro x hx
    have hmem : (⟨x, hx⟩ : K) ∈ UK ⊔ WK := by rw [hWK.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hval : a.1 + b.1 = x := congrArg Subtype.val hab
    rw [← hval]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hUW_disj : U ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    rcases hxW with ⟨y, hy, rfl⟩
    have hmem : y ∈ UK ⊓ WK := ⟨hxU, hy⟩
    rw [hWK.inf_eq_bot] at hmem
    exact congrArg Subtype.val hmem
  have hW_nd : IsAltNondeg (ω.restrict W) := by
    rw [restrict_altNondeg_iff hnd.1 W, Submodule.eq_bot_iff]
    intro x ⟨hxW, hxOW⟩
    have hxU : x ∈ U := by
      refine ⟨hW_le_K hxW, fun y hy => ?_⟩
      rw [← hK_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨yu, hyu, yw, hyw, rfl⟩
      rw [map_add, skew_symm hnd.1 x yu, hyu.2 x (hW_le_K hxW), neg_zero, zero_add, hxOW yw hyw]
    have hbot : x ∈ U ⊓ W := ⟨hxU, hxW⟩
    rw [hUW_disj] at hbot
    exact hbot
  let W' : Submodule ℝ (SymplSpace n) := symplOrth ω W
  have hW_compl : IsCompl W W' := sympl_isCompl_of_altNondeg hnd W hW_nd
  have hW'_nd : IsAltNondeg (ω.restrict W') := by
    refine ⟨fun x => hnd.1 x.1, fun x hx => Subtype.ext (hnd.2 x.1 fun y => ?_)⟩
    have hy : y ∈ W ⊔ W' := by rw [hW_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨yw, hyw, yw', hyw', rfl⟩
    rw [map_add, x.2 yw hyw, zero_add]; exact hx ⟨yw', hyw'⟩
  have hU_le_W' : U ≤ W' := fun x hx y hy => hx.2 y (hW_le_K hy)
  let UW' : Submodule ℝ W' := U.comap W'.subtype
  have hUW'_iso : ∀ x ∈ UW', ∀ y ∈ UW', (ω.restrict W') x y = 0 :=
    fun x hx y hy => hx.2 y.1 (hU_le_K hy)
  obtain ⟨U'W', hU'W'_dim, hU'W'_iso, hU'W'_disj, hU'W'_nd⟩ :=
    exists_dual_isotropic_aux (Module.finrank ℝ UW') (ω.restrict W') hW'_nd UW' rfl hUW'_iso
  let U' : Submodule ℝ (SymplSpace n) := U'W'.map W'.subtype
  have hU'_le_W' : U' ≤ W' := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hUW'_dim : Module.finrank ℝ UW' = Module.finrank ℝ U := by
    have heq : UW'.map W'.subtype = U := Submodule.map_comap_eq_self (by simpa using hU_le_W')
    rw [← heq]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W'.subtype W'.injective_subtype UW')
  have hU'_dim : Module.finrank ℝ U' = Module.finrank ℝ U := by
    rw [← hUW'_dim, ← hU'W'_dim]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W'.subtype W'.injective_subtype U'W').symm
  let Z : Submodule ℝ (SymplSpace n) := symplOrth ω (W ⊔ (U ⊔ U'))
  have hWUU'_nd : IsAltNondeg (ω.restrict (W ⊔ (U ⊔ U'))) := by
    rw [restrict_altNondeg_iff hnd.1, Submodule.eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨xw, hxw, xu, hxu, rfl⟩
    have hxuW' : xu ∈ W' := (sup_le hU_le_W' hU'_le_W') hxu
    have hxw0 : xw = 0 := by
      have : (⟨xw, hxw⟩ : W) = 0 := hW_nd.2 _ fun y => by
        have h0 := hx2 y.1 (Submodule.mem_sup_left y.2)
        rw [map_add, LinearMap.add_apply, hxuW' y.1 y.2, add_zero] at h0
        exact h0
      exact congrArg Subtype.val this
    have hxu0 : xu = 0 := by
      have hxu_mem : (⟨xu, hxuW'⟩ : W') ∈ UW' ⊔ U'W' := by
        rcases Submodule.mem_sup.mp hxu with ⟨a, ha, b, hb, hab⟩
        rcases hb with ⟨b', hb', rfl⟩
        have heq : (⟨xu, hxuW'⟩ : W') = ⟨a, hU_le_W' ha⟩ + b' := Subtype.ext hab.symm
        rw [heq]; exact Submodule.add_mem_sup ha hb'
      have : (⟨⟨xu, hxuW'⟩, hxu_mem⟩ : ↥(UW' ⊔ U'W')) = 0 := hU'W'_nd.2 _ fun y => by
        have hy_mem : y.1.1 ∈ U ⊔ U' := by
          rcases Submodule.mem_sup.mp y.2 with ⟨a, ha, b, hb, hab⟩
          have hval : a.1 + b.1 = y.1.1 := congrArg (fun z : W' => z.1) hab
          rw [← hval]
          exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
        have h0 := hx2 y.1.1 (Submodule.mem_sup_right hy_mem)
        rw [hxw0, zero_add] at h0
        exact h0
      exact congrArg (fun z : ↥(UW' ⊔ U'W') => z.1.1) this
    rw [hxw0, hxu0, add_zero]
  have hZ_compl : IsCompl (W ⊔ (U ⊔ U')) Z := sympl_isCompl_of_altNondeg hnd _ hWUU'_nd
  have hZ_nd : IsAltNondeg (ω.restrict Z) := by
    refine ⟨fun x => hnd.1 x.1, fun x hx => Subtype.ext (hnd.2 x.1 fun y => ?_)⟩
    have hy : y ∈ (W ⊔ (U ⊔ U')) ⊔ Z := by rw [hZ_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, y2, hy2, rfl⟩
    rw [map_add, x.2 y1 hy1, zero_add]; exact hx ⟨y2, hy2⟩
  have hUW_sum : Module.finrank ℝ U + Module.finrank ℝ W = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hK_eq, hUW_disj, finrank_bot, add_zero, hK] at h1
    exact h1.symm
  have hUU'_disj : U ⊓ U' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxU'⟩
    rcases hxU' with ⟨y, hy, rfl⟩
    have hmem : y ∈ UW' ⊓ U'W' := ⟨hxU, hy⟩
    rw [hU'W'_disj] at hmem
    exact congrArg Subtype.val hmem
  have hUU'_dim : Module.finrank ℝ ↥(U ⊔ U') = 2 * Module.finrank ℝ U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
    rw [hUU'_disj, finrank_bot, add_zero, hU'_dim] at h1
    omega
  have hW_UU'_disj : W ⊓ (U ⊔ U') = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxUU'⟩
    have hxW' : x ∈ W' := (sup_le hU_le_W' hU'_le_W') hxUU'
    have hbot : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
    rw [hW_compl.inf_eq_bot] at hbot
    exact hbot
  have hWUU'_dim : Module.finrank ℝ ↥(W ⊔ (U ⊔ U')) = Module.finrank ℝ W + 2 * Module.finrank ℝ U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (U ⊔ U')
    rw [hW_UU'_disj, finrank_bot, add_zero, hUU'_dim] at h1
    exact h1
  have hZ_dim : Module.finrank ℝ Z = Module.finrank ℝ W := by
    have h1 := finrank_symplOrth hnd (W ⊔ (U ⊔ U'))
    have h2 : Module.finrank ℝ (SymplSpace n) = 2 * n := by simp [SymplSpace]
    change Module.finrank ℝ Z + Module.finrank ℝ ↥(W ⊔ (U ⊔ U')) = Module.finrank ℝ (SymplSpace n) at h1
    omega
  obtain ⟨ψ, hψ⟩ := exists_anti_symplectomorphism (Module.finrank ℝ W) (ω.restrict W) (ω.restrict Z)
    hW_nd hZ_nd rfl hZ_dim
  let Γ : Submodule ℝ (SymplSpace n) :=
    LinearMap.range (W.subtype + Z.subtype.comp ψ.toLinearMap)
  let L : Submodule ℝ (SymplSpace n) := U' ⊔ Γ
  have hL_iso : ∀ x ∈ L, ∀ y ∈ L, ω x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, y2, hy2, rfl⟩
    rcases hx2 with ⟨wx, rfl⟩
    rcases hy2 with ⟨wy, rfl⟩
    have h11 : ω x1 y1 = 0 := by
      rcases hx1 with ⟨ax, hax, rfl⟩
      rcases hy1 with ⟨ay, hay, rfl⟩
      exact hU'W'_iso ax hax ay hay
    have h1w : ω x1 wy.1 = 0 := hU'_le_W' hx1 wy.1 wy.2
    have h1z : ω x1 (ψ wy).1 = 0 := by
      rw [skew_symm hnd.1, (ψ wy).2 x1 (Submodule.mem_sup_right (Submodule.mem_sup_right hx1)), neg_zero]
    have hw1 : ω wx.1 y1 = 0 := by
      rw [skew_symm hnd.1, hU'_le_W' hy1 wx.1 wx.2, neg_zero]
    have hz1 : ω (ψ wx).1 y1 = 0 :=
      (ψ wx).2 y1 (Submodule.mem_sup_right (Submodule.mem_sup_right hy1))
    have hwz : ω wx.1 (ψ wy).1 = 0 := by
      rw [skew_symm hnd.1, (ψ wy).2 wx.1 (Submodule.mem_sup_left wx.2), neg_zero]
    have hzw : ω (ψ wx).1 wy.1 = 0 := (ψ wx).2 wy.1 (Submodule.mem_sup_left wy.2)
    have hzz : ω (ψ wx).1 (ψ wy).1 = -ω wx.1 wy.1 := hψ wx wy
    simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_add, h11, h1w, h1z, hw1, hz1, hwz, hzw, hzz]
    ring
  have hL_disj_K : L ⊓ K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxL, hxK⟩
    rcases Submodule.mem_sup.mp hxL with ⟨u', hu', g, hg, hxg⟩
    rcases hg with ⟨w, rfl⟩
    rw [← hK_eq] at hxK
    rcases Submodule.mem_sup.mp hxK with ⟨u, hu, w', hw', hxk⟩
    have heq : (u' + w.1) - (u + w') = -(ψ w).1 := by
      have h1 : u' + (w.1 + (ψ w).1) = u + w' := hxg.trans hxk.symm
      have h3 : (ψ w).1 = (u + w') - (u' + w.1) := by
        have := congrArg (fun z => z - (u' + w.1)) h1
        abel_nf at this ⊢
        exact this
      rw [h3]; abel
    have hZ_mem : (ψ w).1 ∈ (W ⊔ (U ⊔ U')) ⊓ Z := by
      refine ⟨?_, (ψ w).2⟩
      have hneg : -(ψ w).1 ∈ W ⊔ (U ⊔ U') := by
        rw [← heq]
        refine Submodule.sub_mem _ ?_ ?_
        · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right hu'))
            (Submodule.mem_sup_left w.2)
        · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_left hu))
            (Submodule.mem_sup_left hw')
      simpa using Submodule.neg_mem _ hneg
    rw [hZ_compl.inf_eq_bot] at hZ_mem
    have hψw0 : ψ w = 0 := Subtype.ext (show (ψ w).1 = 0 from hZ_mem)
    have hw0 : w = 0 := ψ.injective (by simpa using hψw0)
    have h2 : u' - u = w' := by
      have h1 : u' + (w.1 + (ψ w).1) = u + w' := hxg.trans hxk.symm
      rw [hw0, map_zero] at h1
      simp only [Submodule.coe_zero, add_zero] at h1
      exact sub_eq_of_eq_add' h1
    have hw'0 : w' = 0 := by
      have hmem : w' ∈ W ⊓ (U ⊔ U') :=
        ⟨hw', h2 ▸ Submodule.sub_mem _ (Submodule.mem_sup_right hu') (Submodule.mem_sup_left hu)⟩
      rw [hW_UU'_disj] at hmem
      exact hmem
    have hu'u : u' = u := sub_eq_zero.mp (h2.trans hw'0)
    have hu0 : u = 0 := by
      have hmem : u ∈ U ⊓ U' := ⟨hu, hu'u ▸ hu'⟩
      rw [hUU'_disj] at hmem
      exact hmem
    rw [← hxk, hu0, hw'0, add_zero]
  have hL_dim : Module.finrank ℝ L = n := by
    have hΓ_inj : Function.Injective (W.subtype + Z.subtype.comp ψ.toLinearMap) := by
      intro w₁ w₂ hw
      have hsub : (w₁.1 - w₂.1) + ((ψ w₁).1 - (ψ w₂).1) = 0 := by
        have h1 : w₁.1 + (ψ w₁).1 = w₂.1 + (ψ w₂).1 := hw
        have := sub_eq_zero.mpr h1
        abel_nf at this ⊢; exact this
      have heq : (ψ w₁).1 - (ψ w₂).1 = -(w₁.1 - w₂.1) := eq_neg_of_add_eq_zero_right hsub
      have hmem : (ψ (w₁ - w₂)).1 ∈ (W ⊔ (U ⊔ U')) ⊓ Z := by
        refine ⟨?_, (ψ (w₁ - w₂)).2⟩
        rw [map_sub, Submodule.coe_sub, heq]
        exact Submodule.neg_mem _ (Submodule.mem_sup_left (W.sub_mem w₁.2 w₂.2))
      rw [hZ_compl.inf_eq_bot] at hmem
      have hψ0 : ψ (w₁ - w₂) = 0 := Subtype.ext (show (ψ (w₁ - w₂)).1 = 0 from hmem)
      exact sub_eq_zero.mp (ψ.injective (by simpa using hψ0))
    have hΓ_dim : Module.finrank ℝ Γ = Module.finrank ℝ W :=
      LinearMap.finrank_range_of_inj hΓ_inj
    have hU'Γ_disj : U' ⊓ Γ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxU', hxΓ⟩
      rcases hxΓ with ⟨w, hwx⟩
      have hmem : (ψ w).1 ∈ (W ⊔ (U ⊔ U')) ⊓ Z := by
        refine ⟨?_, (ψ w).2⟩
        have h1 : (ψ w).1 = x - w.1 := eq_sub_of_add_eq' hwx
        rw [h1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right hxU'))
          (Submodule.mem_sup_left w.2)
      rw [hZ_compl.inf_eq_bot] at hmem
      have hψw0 : ψ w = 0 := Subtype.ext (show (ψ w).1 = 0 from hmem)
      have hw0 : w = 0 := ψ.injective (by simpa using hψw0)
      change x = 0
      rw [← hwx]
      simp [hw0]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U' Γ
    rw [hU'Γ_disj, finrank_bot, add_zero, hU'_dim, hΓ_dim] at h1
    change Module.finrank ℝ L = Module.finrank ℝ U + Module.finrank ℝ W at h1
    omega
  exact ⟨orthProj L, L, ⟨hL_dim, hL_iso⟩, hL_disj_K, rfl⟩

private def SymplPath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (M : V →L[ℝ] V) : Prop :=
  ∃ γ : ℝ → (V →L[ℝ] V), Continuous γ ∧ γ 0 = ContinuousLinearMap.id ℝ V ∧ γ 1 = M ∧
    ∀ t x y, ω (γ t x) (γ t y) = ω x y

private lemma symplPath_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : LinearMap.BilinForm ℝ V) : SymplPath ω (ContinuousLinearMap.id ℝ V) :=
  ⟨fun _ => ContinuousLinearMap.id ℝ V, continuous_const, rfl, rfl, fun _ _ _ => rfl⟩

private lemma symplPath_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : LinearMap.BilinForm ℝ V} {M₁ M₂ : V →L[ℝ] V}
    (h₁ : SymplPath ω M₁) (h₂ : SymplPath ω M₂) : SymplPath ω (M₁.comp M₂) := by
  rcases h₁ with ⟨γ₁, hc₁, h0₁, h1₁, hω₁⟩
  rcases h₂ with ⟨γ₂, hc₂, h0₂, h1₂, hω₂⟩
  refine ⟨fun t => (γ₁ t).comp (γ₂ t), ?_, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.compL ℝ V V V).continuous₂.comp (hc₁.prodMk hc₂)
  · simp [h0₁, h0₂]
  · simp [h1₁, h1₂]
  · intro t x y
    simp only [ContinuousLinearMap.comp_apply, hω₁, hω₂]

private noncomputable def transvection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : LinearMap.BilinForm ℝ V) (v : V) (c : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V +
    c • (LinearMap.smulRight (ω.flip v) v).toContinuousLinearMap

private lemma transvection_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : LinearMap.BilinForm ℝ V) (v : V) (c : ℝ) (x : V) :
    transvection ω v c x = x + (c * ω x v) • v := by
  simp [transvection, mul_smul]

private lemma transvection_comp_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (halt : ∀ x, ω x x = 0)
    (v : V) (c : ℝ) :
    (transvection ω v (-c)).comp (transvection ω v c) = ContinuousLinearMap.id ℝ V := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, transvection_apply,
    map_add, map_smul, halt v, mul_zero, neg_mul, neg_smul, zero_smul, add_zero]
  abel

private lemma transvection_sympl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (halt : ∀ x, ω x x = 0)
    (v : V) (c : ℝ) (x y : V) :
    ω (transvection ω v c x) (transvection ω v c y) = ω x y := by
  simp only [transvection_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, halt v, mul_zero, add_zero]
  rw [skew_symm halt v y]
  ring

private lemma transvection_symplPath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (halt : ∀ x, ω x x = 0)
    (v : V) (c : ℝ) : SymplPath ω (transvection ω v c) := by
  refine ⟨fun t => transvection ω v (t * c), ?_, ?_, ?_, ?_⟩
  · unfold transvection
    fun_prop
  · ext x; simp [transvection_apply]
  · ext x; simp [transvection_apply]
  · intro t x y; exact transvection_sympl halt v (t * c) x y

private lemma exists_transvection_send_with_inv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} (hω : IsAltNondeg ω)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ T Tinv : V →L[ℝ] V, SymplPath ω T ∧ SymplPath ω Tinv ∧
      Tinv.comp T = ContinuousLinearMap.id ℝ V ∧ T u = v := by
  by_cases huv : ω u v ≠ 0
  · refine ⟨transvection ω (v - u) (ω u v)⁻¹, transvection ω (v - u) (-(ω u v)⁻¹),
      transvection_symplPath hω.1 _ _, transvection_symplPath hω.1 _ _,
      transvection_comp_neg hω.1 _ _, ?_⟩
    rw [transvection_apply, map_sub, hω.1 u, sub_zero, inv_mul_cancel₀ huv, one_smul]
    abel
  · push Not at huv
    have hex_a : ∃ a, ω u a ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (hω.2 u hall)
    have hex_b : ∃ b, ω v b ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (hω.2 v hall)
    rcases hex_a with ⟨a, ha⟩
    rcases hex_b with ⟨b, hb⟩
    have hex_z : ∃ z, ω u z ≠ 0 ∧ ω z v ≠ 0 := by
      by_cases hav : ω a v ≠ 0
      · exact ⟨a, ha, hav⟩
      · push Not at hav
        by_cases hbu : ω u b ≠ 0
        · exact ⟨b, hbu, by rw [skew_symm hω.1 b v]; exact neg_ne_zero.mpr hb⟩
        · push Not at hbu
          refine ⟨a + b, ?_, ?_⟩
          · rw [map_add, hbu, add_zero]; exact ha
          · rw [map_add, LinearMap.add_apply, hav, zero_add, skew_symm hω.1 b v]
            exact neg_ne_zero.mpr hb
    rcases hex_z with ⟨z, huz, hzv⟩
    let T₁ := transvection ω (z - u) (ω u z)⁻¹
    let T₁i := transvection ω (z - u) (-(ω u z)⁻¹)
    let T₂ := transvection ω (v - z) (ω z v)⁻¹
    let T₂i := transvection ω (v - z) (-(ω z v)⁻¹)
    refine ⟨T₂.comp T₁, T₁i.comp T₂i,
      symplPath_comp (transvection_symplPath hω.1 _ _) (transvection_symplPath hω.1 _ _),
      symplPath_comp (transvection_symplPath hω.1 _ _) (transvection_symplPath hω.1 _ _), ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc T₂i T₂ T₁,
        transvection_comp_neg hω.1, ContinuousLinearMap.id_comp, transvection_comp_neg hω.1]
    · have h1 : T₁ u = z := by
        simp only [T₁, transvection_apply, map_sub, hω.1 u, sub_zero, inv_mul_cancel₀ huz, one_smul]
        abel
      have h2 : T₂ z = v := by
        simp only [T₂, transvection_apply, map_sub, hω.1 z, sub_zero, inv_mul_cancel₀ hzv, one_smul]
        abel
      simp [h1, h2]

private lemma symplPath_of_preserves_aux :
    ∀ (d : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ω : LinearMap.BilinForm ℝ V), IsAltNondeg ω →
      Module.finrank ℝ V = d →
      ∀ M : V →L[ℝ] V, (∀ x y, ω (M x) (M y) = ω x y) → SymplPath ω M := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro V _ _ _ ω hω hd M hM
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      have hMid : M = ContinuousLinearMap.id ℝ V := by ext x; exact Subsingleton.elim _ _
      rw [hMid]; exact symplPath_id ω
    · have hpos : 0 < Module.finrank ℝ V := by omega
      obtain ⟨e, he⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      obtain ⟨f, hf⟩ := exists_hyperbolic_pair hω he
      have hMe_ne0 : M e ≠ 0 := by
        intro h0
        have := hM e f
        rw [h0, map_zero, LinearMap.zero_apply, hf] at this
        norm_num at this
      obtain ⟨T₁, T₁i, hT₁_path, hT₁i_path, hT₁_inv, hT₁_eq⟩ :=
        exists_transvection_send_with_inv hω hMe_ne0 he
      have hT₁_pres : ∀ x y, ω (T₁ x) (T₁ y) = ω x y := by
        rcases hT₁_path with ⟨γ, _, _, h1, hpres⟩
        rw [← h1]; exact hpres 1
      let M₁ : V →L[ℝ] V := T₁.comp M
      have hM₁_pres : ∀ x y, ω (M₁ x) (M₁ y) = ω x y := fun x y => by
        simp [M₁, hT₁_pres, hM]
      have hM₁_e : M₁ e = e := by simp [M₁, hT₁_eq]
      let f' := M₁ f
      have hωef' : ω e f' = 1 := by
        have := hM₁_pres e f
        rwa [hM₁_e, hf] at this
      have hex_T₂ : ∃ T₂ T₂i : V →L[ℝ] V, SymplPath ω T₂ ∧ SymplPath ω T₂i ∧
          T₂i.comp T₂ = ContinuousLinearMap.id ℝ V ∧ T₂ e = e ∧ T₂ f' = f := by
        by_cases hff : ω f' f ≠ 0
        · refine ⟨transvection ω (f - f') (ω f' f)⁻¹, transvection ω (f - f') (-(ω f' f)⁻¹),
            transvection_symplPath hω.1 _ _, transvection_symplPath hω.1 _ _,
            transvection_comp_neg hω.1 _ _, ?_, ?_⟩
          · rw [transvection_apply, map_sub, hf, hωef', sub_self, mul_zero, zero_smul, add_zero]
          · rw [transvection_apply, map_sub, hω.1 f', sub_zero, inv_mul_cancel₀ hff, one_smul]
            abel
        · push Not at hff
          let Ta := transvection ω e (-1)
          let Tai := transvection ω e (-(-1))
          have hTa_e : Ta e = e := by simp [Ta, transvection_apply, hω.1 e]
          have hTa_f' : Ta f' = f' + e := by
            simp [Ta, transvection_apply, skew_symm hω.1 f' e, hωef']
          have hω_fe : ω (f' + e) f = 1 := by
            rw [map_add, LinearMap.add_apply, hff, hf, zero_add]
          let Tb := transvection ω (f - (f' + e)) 1
          let Tbi := transvection ω (f - (f' + e)) (-1)
          have hTb_e : Tb e = e := by
            rw [transvection_apply, map_sub, map_add, hf, hωef', hω.1 e, add_zero, sub_self,
              mul_zero, zero_smul, add_zero]
          have hTb_f' : Tb (f' + e) = f := by
            rw [transvection_apply, map_sub, hω.1 (f' + e), sub_zero, hω_fe, mul_one, one_smul]
            abel
          refine ⟨Tb.comp Ta, Tai.comp Tbi,
            symplPath_comp (transvection_symplPath hω.1 _ _) (transvection_symplPath hω.1 _ _),
            symplPath_comp (transvection_symplPath hω.1 _ _) (transvection_symplPath hω.1 _ _),
            ?_, ?_, ?_⟩
          · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc Tbi Tb Ta,
              transvection_comp_neg hω.1, ContinuousLinearMap.id_comp, transvection_comp_neg hω.1]
          · simp [hTa_e, hTb_e]
          · simp [hTa_f', hTb_f']
      rcases hex_T₂ with ⟨T₂, T₂i, hT₂_path, hT₂i_path, hT₂_inv, hT₂_e, hT₂_f'⟩
      have hT₂_pres : ∀ x y, ω (T₂ x) (T₂ y) = ω x y := by
        rcases hT₂_path with ⟨γ, _, _, h1, hpres⟩
        rw [← h1]; exact hpres 1
      let M₂ : V →L[ℝ] V := T₂.comp M₁
      have hM₂_pres : ∀ x y, ω (M₂ x) (M₂ y) = ω x y := fun x y => by
        simp [M₂, hT₂_pres, hM₁_pres]
      have hM₂_e : M₂ e = e := by simp [M₂, hM₁_e, hT₂_e]
      have hM₂_f : M₂ f = f := by simp [M₂, f', hT₂_f']
      let P : Submodule ℝ V := Submodule.span ℝ {e, f}
      let H : Submodule ℝ V := symplOrth ω P
      have hP_nd : IsAltNondeg (ω.restrict P) := by
        refine ⟨fun x => hω.1 x.1, fun x hx => ?_⟩
        rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
        have h1 : ω x.1 f = 0 := hx ⟨f, Submodule.subset_span (by simp)⟩
        have h2 : ω x.1 e = 0 := hx ⟨e, Submodule.subset_span (by simp)⟩
        rw [← hab] at h1 h2
        simp [hω.1 e, hω.1 f, hf, skew_symm hω.1 f e] at h1 h2
        apply Subtype.ext; rw [← hab, h1, h2]; simp
      have hC : IsCompl P H := sympl_isCompl_of_altNondeg hω P hP_nd
      have hH_nd : IsAltNondeg (ω.restrict H) := by
        refine ⟨fun x => hω.1 x.1, fun x hx => Subtype.ext (hω.2 x.1 fun y => ?_)⟩
        have hy : y ∈ P ⊔ H := by rw [hC.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨yp, hyp, yh, hyh, rfl⟩
        rw [map_add, x.2 yp hyp, zero_add]; exact hx ⟨yh, hyh⟩
      have hP_dim : 0 < Module.finrank ℝ P :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨e, Submodule.subset_span (by simp)⟩,
          fun h => he (congrArg Subtype.val h)⟩
      have hH_lt : Module.finrank ℝ H < d := by
        have h1 := finrank_symplOrth hω P
        change Module.finrank ℝ H + Module.finrank ℝ P = Module.finrank ℝ V at h1
        omega
      have hM₂_H : ∀ x ∈ H, M₂ x ∈ H := by
        intro x hx y hy
        rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
        have he_mem : e ∈ P := Submodule.subset_span (by simp)
        have hf_mem : f ∈ P := Submodule.subset_span (by simp)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← hM₂_e, ← hM₂_f, hM₂_pres, hM₂_pres, hx e he_mem, hx f hf_mem]
        ring
      let M₂H : H →L[ℝ] H := (M₂.toLinearMap.restrict hM₂_H).toContinuousLinearMap
      have hM₂H_pres : ∀ x y : H, (ω.restrict H) (M₂H x) (M₂H y) = (ω.restrict H) x y :=
        fun x y => hM₂_pres x.1 y.1
      obtain ⟨γH, hγH_cont, hγH_0, hγH_1, hγH_pres⟩ :=
        ih (Module.finrank ℝ H) hH_lt (ω.restrict H) hH_nd rfl M₂H hM₂H_pres
      let pP : V →L[ℝ] P := (P.projectionOnto H hC).toContinuousLinearMap
      let pH : V →L[ℝ] H := (H.projectionOnto P hC.symm).toContinuousLinearMap
      have hdecomp : ∀ x : V, (pP x).1 + (pH x).1 = x := fun x =>
        proj_add_proj_eq_self hC x
      let γ₂ : ℝ → (V →L[ℝ] V) := fun t => P.subtypeL.comp pP + H.subtypeL.comp ((γH t).comp pH)
      have hM₂_path : SymplPath ω M₂ := by
        refine ⟨γ₂, ?_, ?_, ?_, ?_⟩
        · have hc1 : Continuous (fun t => (γH t).comp pH) :=
            ((ContinuousLinearMap.compL ℝ V H H).flip pH).continuous.comp hγH_cont
          have hc2 : Continuous (fun t => H.subtypeL.comp ((γH t).comp pH)) :=
            (ContinuousLinearMap.compL ℝ V H V H.subtypeL).continuous.comp hc1
          exact continuous_const.add hc2
        · ext x
          simp only [γ₂, add_apply, ContinuousLinearMap.comp_apply,
            Submodule.coe_subtypeL, Submodule.coe_subtype, hγH_0, ContinuousLinearMap.id_apply]
          exact hdecomp x
        · ext x
          simp only [γ₂, add_apply, ContinuousLinearMap.comp_apply,
            Submodule.coe_subtypeL, Submodule.coe_subtype, hγH_1]
          have hP_fix : ∀ y : P, M₂ y.1 = y.1 := by
            intro y
            rcases Submodule.mem_span_pair.mp y.2 with ⟨a, b, hab⟩
            rw [← hab, map_add, map_smul, map_smul, hM₂_e, hM₂_f]
          have hx_eq := hdecomp x
          conv_rhs => rw [← hx_eq, map_add, hP_fix (pP x)]
          rfl
        · intro t x y
          have h1 : ∀ u : V, γ₂ t u = (pP u).1 + (γH t (pH u)).1 := fun _ => rfl
          rw [h1 x, h1 y]
          have hx_eq := hdecomp x
          have hy_eq := hdecomp y
          conv_rhs => rw [← hx_eq, ← hy_eq]
          have ho1 : ω (pP x).1 (γH t (pH y)).1 = 0 := by
            rw [skew_symm hω.1, (γH t (pH y)).2 (pP x).1 (pP x).2, neg_zero]
          have ho2 : ω (γH t (pH x)).1 (pP y).1 = 0 := (γH t (pH x)).2 (pP y).1 (pP y).2
          have ho3 : ω (pP x).1 (pH y).1 = 0 := by
            rw [skew_symm hω.1, (pH y).2 (pP x).1 (pP x).2, neg_zero]
          have ho4 : ω (pH x).1 (pP y).1 = 0 := (pH x).2 (pP y).1 (pP y).2
          simp only [map_add, LinearMap.add_apply, ho1, ho2, ho3, ho4, add_zero, zero_add]
          congr 1
          exact hγH_pres t (pH x) (pH y)
      have hM_eq : M = T₁i.comp (T₂i.comp M₂) := by
        simp only [M₂, M₁, ← ContinuousLinearMap.comp_assoc, hT₂_inv, ContinuousLinearMap.id_comp,
          hT₁_inv]
      rw [hM_eq]
      exact symplPath_comp hT₁i_path (symplPath_comp hT₂i_path hM₂_path)

private def graphSubmodule {n : ℕ} {L₁ K : Submodule ℝ (SymplSpace n)}
    (T : L₁ →ₗ[ℝ] K) : Submodule ℝ (SymplSpace n) :=
  LinearMap.range (L₁.subtype + K.subtype.comp T)

private lemma continuous_orthProj_graph {n : ℕ} {L₁ K : Submodule ℝ (SymplSpace n)}
    (hL₁ : Module.finrank ℝ L₁ = n) (hdisj : L₁ ⊓ K = ⊥)
    (T : ℝ → (L₁ →L[ℝ] K)) (hT : Continuous T) :
    Continuous (fun s : ℝ => orthProj (graphSubmodule (T s).toLinearMap)) := by
  let b : Module.Basis (Fin n) ℝ L₁ := Module.finBasisOfFinrankEq ℝ L₁ hL₁
  let G : ℝ → Matrix (Fin (2 * n)) (Fin n) ℝ := fun s =>
    Matrix.of fun i j => ((b j : SymplSpace n) + (T s (b j) : SymplSpace n)) i
  have hG_cont : Continuous G := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : Continuous (fun s => (T s (b j) : SymplSpace n)) :=
      K.subtypeL.continuous.comp ((ContinuousLinearMap.apply ℝ K (b j)).continuous.comp hT)
    exact (EuclideanSpace.proj i).continuous.comp (continuous_const.add h1)
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (G s)ᵀ * G s
  have hM_cont : Continuous M := (hG_cont.matrix_transpose).matrix_mul hG_cont
  have hM_det_ne : ∀ s, (M s).det ≠ 0 := by
    intro s hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : dotProduct (G s *ᵥ v) (G s *ᵥ v) = 0 := by
      have h1 : dotProduct v (M s *ᵥ v) = 0 := by rw [hv_mul, dotProduct_zero]
      rw [← h1]
      dsimp only [M]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm,
        ← Matrix.mulVec_transpose]
    have hGv0 : G s *ᵥ v = 0 := by
      ext i
      have hsum : ∑ k : Fin (2 * n), (G s *ᵥ v) k * (G s *ᵥ v) k = 0 := hdot
      have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ (G s *ᵥ v) k * (G s *ᵥ v) k :=
        fun k _ => mul_self_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    let u : L₁ := ∑ j : Fin n, v j • b j
    have hu_eq : (u : SymplSpace n) + (T s u : SymplSpace n) = 0 := by
      ext i
      have hcomp : (G s *ᵥ v) i = 0 := congrFun hGv0 i
      rw [Matrix.mulVec, dotProduct] at hcomp
      have h1 : ((u : SymplSpace n) + (T s u : SymplSpace n)) i =
          ∑ j : Fin n, ((b j : SymplSpace n) + (T s (b j) : SymplSpace n)) i * v j := by
        simp only [u, map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
          WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [← Finset.sum_add_distrib, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1]
      simpa [G] using hcomp
    have hu0 : u = 0 := by
      have hmem : (u : SymplSpace n) ∈ L₁ ⊓ K := by
        refine ⟨u.2, ?_⟩
        have : (u : SymplSpace n) = -(T s u : SymplSpace n) := eq_neg_of_add_eq_zero_left hu_eq
        rw [this]
        exact K.neg_mem (T s u).2
      rw [hdisj] at hmem
      exact Subtype.ext hmem
    apply hv_ne
    ext j
    have hrepr := congrArg (fun x => b.repr x j) hu0
    simpa [u, Finsupp.finsetSum_apply, Finsupp.single_apply] using hrepr
  let Pmat : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun s =>
    G s * ((M s).det⁻¹ • (M s).adjugate) * (G s)ᵀ
  have hPmat_cont : Continuous Pmat := by
    have hdet_cont : Continuous (fun s => (M s).det) := hM_cont.matrix_det
    have hadj_cont : Continuous (fun s => (M s).adjugate) := hM_cont.matrix_adjugate
    have hinv_cont : Continuous (fun s => (M s).det⁻¹ • (M s).adjugate) :=
      (hdet_cont.inv₀ hM_det_ne).smul hadj_cont
    exact (hG_cont.matrix_mul hinv_cont).matrix_mul hG_cont.matrix_transpose
  let matToCLM : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ →ₗ[ℝ] (SymplSpace n →L[ℝ] SymplSpace n) :=
    { toFun := fun A =>
        ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm.toLinearMap.comp
          ((Matrix.toLin' A).comp (EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearMap)).toContinuousLinearMap
      map_add' := fun A B => by
        ext x i; simp [Matrix.toLin'_apply]
      map_smul' := fun c A => by
        ext x i; simp [Matrix.toLin'_apply] }
  have hmatToCLM_cont : Continuous matToCLM := LinearMap.continuous_of_finiteDimensional matToCLM
  have hP_eq : ∀ s : ℝ, matToCLM (Pmat s) = orthProj (graphSubmodule (T s).toLinearMap) := by
    intro s
    have hMinv : ((M s).det⁻¹ • (M s).adjugate) * M s = 1 := by
      rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hM_det_ne s), one_smul]
    have hP_symm : (Pmat s)ᵀ = Pmat s := by
      have hM_symm : (M s)ᵀ = M s := by simp [M, Matrix.transpose_mul]
      have hadj_symm : (M s).adjugateᵀ = (M s).adjugate := by
        calc (M s).adjugateᵀ = (M s)ᵀ.adjugate := Matrix.adjugate_transpose (M s)
          _ = (M s).adjugate := by rw [hM_symm]
      simp [Pmat, Matrix.transpose_mul, Matrix.transpose_smul, hadj_symm, Matrix.mul_assoc]
    have hPG : Pmat s * G s = G s := by
      simp only [Pmat, Matrix.mul_assoc]
      change G s * (((M s).det⁻¹ • (M s).adjugate) * M s) = G s
      rw [hMinv, Matrix.mul_one]
    apply ContinuousLinearMap.ext
    intro x
    have hmem_graph : matToCLM (Pmat s) x ∈ graphSubmodule (T s).toLinearMap := by
      let w : Fin n → ℝ := (((M s).det⁻¹ • (M s).adjugate) * (G s)ᵀ) *ᵥ (EuclideanSpace.equiv (Fin (2 * n)) ℝ x)
      refine ⟨∑ j : Fin n, w j • b j, ?_⟩
      ext i
      symm
      have hlhs : (matToCLM (Pmat s) x).ofLp i = (G s *ᵥ w) i := by
        change (Pmat s *ᵥ (EuclideanSpace.equiv (Fin (2 * n)) ℝ x)) i = (G s *ᵥ w) i
        dsimp only [Pmat, w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hlhs, Matrix.mulVec, dotProduct]
      simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.comp_apply, map_sum,
        map_smul, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [G]; ring
    have hfix_graph : ∀ y ∈ graphSubmodule (T s).toLinearMap, matToCLM (Pmat s) y = y := by
      rintro y ⟨u, rfl⟩
      let v : Fin n → ℝ := b.repr u
      have hu_eq : u = ∑ j : Fin n, v j • b j := (b.sum_repr u).symm
      have hy_eq : EuclideanSpace.equiv (Fin (2 * n)) ℝ ((u : SymplSpace n) + (T s u : SymplSpace n)) =
          G s *ᵥ v := by
        ext i
        rw [Matrix.mulVec, dotProduct]
        change ((u : SymplSpace n) + (T s u : SymplSpace n)).ofLp i = _
        conv_lhs => rw [hu_eq]
        simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
          WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [← Finset.sum_add_distrib, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [G, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add]
        ring
      ext i
      change (Pmat s *ᵥ EuclideanSpace.equiv (Fin (2 * n)) ℝ ((u : SymplSpace n) + (T s u : SymplSpace n))) i = _
      rw [hy_eq, Matrix.mulVec_mulVec, hPG, ← hy_eq]
      rfl
    have horth : x - matToCLM (Pmat s) x ∈ (graphSubmodule (T s).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hinner_eq : ∀ u v : SymplSpace n, inner ℝ (matToCLM (Pmat s) u) v =
          inner ℝ u (matToCLM (Pmat s) v) := by
        intro u v
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change dotProduct (EuclideanSpace.equiv (Fin (2 * n)) ℝ v)
            (Pmat s *ᵥ EuclideanSpace.equiv (Fin (2 * n)) ℝ u) =
          dotProduct (Pmat s *ᵥ EuclideanSpace.equiv (Fin (2 * n)) ℝ v)
            (EuclideanSpace.equiv (Fin (2 * n)) ℝ u)
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hP_symm,
          dotProduct_comm]
      rw [inner_sub_right, ← hinner_eq y x, hfix_graph y hy, sub_self]
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨matToCLM (Pmat s) x, hmem_graph⟩ : graphSubmodule (T s).toLinearMap)
    have hdiff_proj : (graphSubmodule (T s).toLinearMap).orthogonalProjectionOnto
        (x - matToCLM (Pmat s) x) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
    rw [map_sub, hproj, sub_eq_zero] at hdiff_proj
    exact congrArg Subtype.val hdiff_proj.symm
  have hfun_eq : (fun s : ℝ => orthProj (graphSubmodule (T s).toLinearMap)) =
      fun s => matToCLM (Pmat s) := funext fun s => (hP_eq s).symm
  rw [hfun_eq]
  exact hmatToCLM_cont.comp hPmat_cont

set_option maxHeartbeats 800000 in
private lemma joinedIn_transverseLagrangians {n : ℕ}
    (ω : LinearMap.BilinForm ℝ (SymplSpace n)) (K : Submodule ℝ (SymplSpace n))
    (hω : IsSymplecticForm ω) (hK : Module.finrank ℝ K = n)
    {L₁ L₂ : Submodule ℝ (SymplSpace n)}
    (hL₁ : IsLagrangian ω L₁) (hL₁K : L₁ ⊓ K = ⊥)
    (hL₂ : IsLagrangian ω L₂) (hL₂K : L₂ ⊓ K = ⊥) :
    JoinedIn (transverseLagrangians ω K) (orthProj L₁) (orthProj L₂) := by
  have hnd : IsAltNondeg ω := hω
  have hL₁_compl : IsCompl L₁ K := by
    refine ⟨disjoint_iff.mpr hL₁K, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L₁ K
    rw [hL₁K, finrank_bot, add_zero, hL₁.1, hK] at h1
    have h2 : Module.finrank ℝ (SymplSpace n) = 2 * n := by simp [SymplSpace]
    omega
  let pL₁ : SymplSpace n →ₗ[ℝ] L₁ := L₁.projectionOnto K hL₁_compl
  let pK : SymplSpace n →ₗ[ℝ] K := K.projectionOnto L₁ hL₁_compl.symm
  have hdecomp : ∀ x : SymplSpace n, (pL₁ x : SymplSpace n) + (pK x : SymplSpace n) = x :=
    proj_add_proj_eq_self hL₁_compl
  let q : L₂ →ₗ[ℝ] L₁ := pL₁.comp L₂.subtype
  have hq_inj : Function.Injective q := by
    intro x y hxy
    have hsub : pL₁ (x.1 - y.1) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hxy
    have hK_mem : x.1 - y.1 ∈ K := by
      have := hdecomp (x.1 - y.1)
      rw [hsub, Submodule.coe_zero, zero_add] at this
      rw [← this]; exact (pK _).2
    have hmem : x.1 - y.1 ∈ L₂ ⊓ K := ⟨L₂.sub_mem x.2 y.2, hK_mem⟩
    rw [hL₂K] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hq_bij : Function.Bijective q :=
    ⟨hq_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hL₂.1, hL₁.1])).mp hq_inj⟩
  let qEquiv : L₂ ≃ₗ[ℝ] L₁ := LinearEquiv.ofBijective q hq_bij
  let T : L₁ →ₗ[ℝ] K := pK.comp (L₂.subtype.comp qEquiv.symm.toLinearMap)
  have hL₂_graph : graphSubmodule T = L₂ := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      let y : L₂ := qEquiv.symm u
      have hy_pL₁ : pL₁ y.1 = u := qEquiv.apply_symm_apply u
      have hy_pK : pK y.1 = T u := rfl
      have hsum : (u : SymplSpace n) + (T u : SymplSpace n) = y.1 := by
        rw [← hy_pK, ← hy_pL₁, hdecomp y.1]
      change (u : SymplSpace n) + (T u : SymplSpace n) ∈ L₂
      rw [hsum]; exact y.2
    · intro hx
      refine ⟨pL₁ x, ?_⟩
      have hq_eq : qEquiv.symm (pL₁ x) = ⟨x, hx⟩ := by
        apply qEquiv.injective
        simp [qEquiv, q]
      change (pL₁ x : SymplSpace n) + (pK (qEquiv.symm (pL₁ x)).1 : SymplSpace n) = x
      rw [hq_eq]
      exact hdecomp x
  let U : Submodule ℝ (SymplSpace n) := K ⊓ symplOrth ω K
  let UK : Submodule ℝ K := U.comap K.subtype
  obtain ⟨WK, hWK⟩ := Submodule.exists_isCompl UK
  let W : Submodule ℝ (SymplSpace n) := WK.map K.subtype
  have hW_le_K : W ≤ K := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hU_le_K : U ≤ K := inf_le_left
  have hK_eq : U ⊔ W = K := by
    apply le_antisymm (sup_le hU_le_K hW_le_K)
    intro x hx
    have hmem : (⟨x, hx⟩ : K) ∈ UK ⊔ WK := by rw [hWK.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hval : a.1 + b.1 = x := congrArg Subtype.val hab
    rw [← hval]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hUW_disj : U ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    rcases hxW with ⟨y, hy, rfl⟩
    have hmem : y ∈ UK ⊓ WK := ⟨hxU, hy⟩
    rw [hWK.inf_eq_bot] at hmem
    exact congrArg Subtype.val hmem
  have hW_nd : IsAltNondeg (ω.restrict W) := by
    rw [restrict_altNondeg_iff hnd.1 W, Submodule.eq_bot_iff]
    intro x ⟨hxW, hxOW⟩
    have hxU : x ∈ U := by
      refine ⟨hW_le_K hxW, fun y hy => ?_⟩
      rw [← hK_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨yu, hyu, yw, hyw, rfl⟩
      rw [map_add, skew_symm hnd.1 x yu, hyu.2 x (hW_le_K hxW), neg_zero, zero_add, hxOW yw hyw]
    have hbot : x ∈ U ⊓ W := ⟨hxU, hxW⟩
    rw [hUW_disj] at hbot
    exact hbot
  let ωW_lin : W →ₗ[ℝ] Module.Dual ℝ W := ω.restrict W
  have hωW_bij : Function.Bijective ωW_lin := by
    have hinj : Function.Injective ωW_lin := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hW_nd.2
      intro z
      have h1 := LinearMap.congr_fun hxy z
      simp only [ωW_lin, LinearMap.BilinForm.restrict_apply, map_sub, LinearMap.sub_apply] at h1 ⊢
      linarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  let ωW_equiv : W ≃ₗ[ℝ] Module.Dual ℝ W := LinearEquiv.ofBijective ωW_lin hωW_bij
  let ΦU : L₁ →ₗ[ℝ] Module.Dual ℝ U :=
    { toFun := fun u => (ω u.1).comp U.subtype
      map_add' := fun u v => by ext x; simp
      map_smul' := fun c u => by ext x; simp }
  let ΦW_dual : L₁ →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u => (ω u.1).comp W.subtype
      map_add' := fun u v => by ext x; simp
      map_smul' := fun c u => by ext x; simp }
  let ΦW : L₁ →ₗ[ℝ] W := ωW_equiv.symm.toLinearMap.comp ΦW_dual
  let Φ : L₁ →ₗ[ℝ] (Module.Dual ℝ U × W) := ΦU.prod ΦW
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    have hU_eq : ΦU (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst huv)
    have hW_eq : ΦW (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd huv)
    have hK_orth : ∀ k ∈ K, ω (u.1 - v.1) k = 0 := by
      intro k hk
      rw [← hK_eq] at hk
      rcases Submodule.mem_sup.mp hk with ⟨ku, hku, kw, hkw, rfl⟩
      rw [map_add]
      have h1 : ω (u.1 - v.1) ku = 0 := LinearMap.congr_fun hU_eq ⟨ku, hku⟩
      have h2 : ω (u.1 - v.1) kw = 0 := by
        have h3 := congrArg (fun z => (ωW_equiv z) ⟨kw, hkw⟩) hW_eq
        simp only [ΦW, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          map_zero, LinearMap.zero_apply] at h3
        exact h3
      rw [h1, h2, add_zero]
    have h0 : u.1 - v.1 = 0 := by
      apply hnd.2
      intro y
      have hy := hdecomp y
      rw [← hy, map_add, hL₁.2 (u.1 - v.1) (L₁.sub_mem u.2 v.2) (pL₁ y).1 (pL₁ y).2, zero_add]
      exact hK_orth (pK y).1 (pK y).2
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hΦ_dim : Module.finrank ℝ L₁ = Module.finrank ℝ (Module.Dual ℝ U × W) := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, hL₁.1]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hK_eq, hUW_disj, finrank_bot, add_zero, hK] at h1
    exact h1
  let ΦEquiv : L₁ ≃ₗ[ℝ] (Module.Dual ℝ U × W) :=
    LinearEquiv.ofBijective Φ
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hΦ_dim).mp hΦ_inj⟩
  have hω_Φ : ∀ (u : L₁) (x : U) (z : W),
      ω u.1 (x.1 + z.1) = (ΦEquiv u).1 x + ω (ΦEquiv u).2.1 z.1 := by
    intro u x z
    rw [map_add]
    congr 1
    have h1 : ωW_equiv (ΦEquiv u).2 z = ω u.1 z.1 := by
      change ωW_equiv (ΦW u) z = ω u.1 z.1
      simp only [ΦW, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rfl
    exact h1.symm
  let qU : K →ₗ[ℝ] U :=
    { toFun := fun k => ⟨(UK.projectionOnto WK hWK k).1.1, (UK.projectionOnto WK hWK k).2⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  let qW : K →ₗ[ℝ] W :=
    (Submodule.equivMapOfInjective K.subtype K.injective_subtype WK).toLinearMap.comp
      (WK.projectionOnto UK hWK.symm)
  have hK_decomp : ∀ k : K, (qU k).1 + (qW k).1 = k.1 := by
    intro k
    have h1 := proj_add_proj_eq_self hWK k
    exact congrArg Subtype.val h1
  let A : (Module.Dual ℝ U × W) →ₗ[ℝ] U := qU.comp (T.comp ΦEquiv.symm.toLinearMap)
  let B : (Module.Dual ℝ U × W) →ₗ[ℝ] W := qW.comp (T.comp ΦEquiv.symm.toLinearMap)
  let A₁ : Module.Dual ℝ U →ₗ[ℝ] U := A.comp (LinearMap.inl ℝ (Module.Dual ℝ U) W)
  let A₂ : W →ₗ[ℝ] U := A.comp (LinearMap.inr ℝ (Module.Dual ℝ U) W)
  let B₁ : Module.Dual ℝ U →ₗ[ℝ] W := B.comp (LinearMap.inl ℝ (Module.Dual ℝ U) W)
  let B₂ : W →ₗ[ℝ] W := B.comp (LinearMap.inr ℝ (Module.Dual ℝ U) W)
  have hT_decomp : ∀ (u : L₁), (T u : SymplSpace n) =
      (A₁ (ΦEquiv u).1 + A₂ (ΦEquiv u).2 : U).1 + (B₁ (ΦEquiv u).1 + B₂ (ΦEquiv u).2 : W).1 := by
    intro u
    have h1 := hK_decomp (T u)
    have hA : qU (T u) = A₁ (ΦEquiv u).1 + A₂ (ΦEquiv u).2 := by
      have : A (ΦEquiv u) = qU (T u) := by simp [A]
      rw [← this]
      have hpair : ΦEquiv u = ((ΦEquiv u).1, 0) + (0, (ΦEquiv u).2) := by ext <;> simp
      conv_lhs => rw [hpair, map_add]
      rfl
    have hB : qW (T u) = B₁ (ΦEquiv u).1 + B₂ (ΦEquiv u).2 := by
      have : B (ΦEquiv u) = qW (T u) := by simp [B]
      rw [← this]
      have hpair : ΦEquiv u = ((ΦEquiv u).1, 0) + (0, (ΦEquiv u).2) := by ext <;> simp
      conv_lhs => rw [hpair, map_add]
      rfl
    rw [← hA, ← hB, h1]
  have hlag_gen : ∀ (A' : (Module.Dual ℝ U × W) →ₗ[ℝ] U) (B' : (Module.Dual ℝ U × W) →ₗ[ℝ] W),
      let T' : L₁ →ₗ[ℝ] K :=
        { toFun := fun u => ⟨(A' (ΦEquiv u)).1 + (B' (ΦEquiv u)).1,
            K.add_mem (hU_le_K (A' (ΦEquiv u)).2) (hW_le_K (B' (ΦEquiv u)).2)⟩
          map_add' := fun u v => Subtype.ext (by simp; abel)
          map_smul' := fun c u => Subtype.ext (by simp [smul_add]) }
      (∀ (ξ₁ ξ₂ : Module.Dual ℝ U) (y₁ y₂ : W),
        ξ₁ (A' (ξ₂, y₂)) - ξ₂ (A' (ξ₁, y₁)) +
          ω (y₁.1 + (B' (ξ₁, y₁)).1) (y₂.1 + (B' (ξ₂, y₂)).1) = ω y₁.1 y₂.1) ↔
      (∀ u₁ u₂ : L₁, ω (u₁.1 + (T' u₁).1) (u₂.1 + (T' u₂).1) = 0) := by
    intro A' B' T'
    have hcalc : ∀ u₁ u₂ : L₁,
        ω (u₁.1 + (T' u₁).1) (u₂.1 + (T' u₂).1) =
          (ΦEquiv u₁).1 (A' (ΦEquiv u₂)) - (ΦEquiv u₂).1 (A' (ΦEquiv u₁)) +
          ω ((ΦEquiv u₁).2.1 + (B' (ΦEquiv u₁)).1) ((ΦEquiv u₂).2.1 + (B' (ΦEquiv u₂)).1) -
          ω (ΦEquiv u₁).2.1 (ΦEquiv u₂).2.1 := by
      intro u₁ u₂
      have hT1 : (T' u₁).1 = (A' (ΦEquiv u₁)).1 + (B' (ΦEquiv u₁)).1 := rfl
      have hT2 : (T' u₂).1 = (A' (ΦEquiv u₂)).1 + (B' (ΦEquiv u₂)).1 := rfl
      have h12 : ω u₁.1 (T' u₂).1 = (ΦEquiv u₁).1 (A' (ΦEquiv u₂)) + ω (ΦEquiv u₁).2.1 (B' (ΦEquiv u₂)).1 := by
        rw [hT2]; exact hω_Φ u₁ (A' (ΦEquiv u₂)) (B' (ΦEquiv u₂))
      have h21 : ω (T' u₁).1 u₂.1 = -(ΦEquiv u₂).1 (A' (ΦEquiv u₁)) - ω (ΦEquiv u₂).2.1 (B' (ΦEquiv u₁)).1 := by
        rw [skew_symm hnd.1, hT1, hω_Φ u₂ (A' (ΦEquiv u₁)) (B' (ΦEquiv u₁))]; ring
      have hTT : ω (T' u₁).1 (T' u₂).1 = ω (B' (ΦEquiv u₁)).1 (B' (ΦEquiv u₂)).1 := by
        rw [hT1, hT2]
        have hu1 : ω (A' (ΦEquiv u₁)).1 (A' (ΦEquiv u₂)).1 = 0 :=
          (A' (ΦEquiv u₁)).2.2 _ (hU_le_K (A' (ΦEquiv u₂)).2)
        have hu2 : ω (A' (ΦEquiv u₁)).1 (B' (ΦEquiv u₂)).1 = 0 :=
          (A' (ΦEquiv u₁)).2.2 _ (hW_le_K (B' (ΦEquiv u₂)).2)
        have hu3 : ω (B' (ΦEquiv u₁)).1 (A' (ΦEquiv u₂)).1 = 0 := by
          rw [skew_symm hnd.1, (A' (ΦEquiv u₂)).2.2 _ (hW_le_K (B' (ΦEquiv u₁)).2), neg_zero]
        simp [map_add, LinearMap.add_apply, hu1, hu2, hu3]
      simp only [map_add, LinearMap.add_apply, hL₁.2 u₁.1 u₁.2 u₂.1 u₂.2, zero_add,
        h12, h21, hTT]
      rw [skew_symm hnd.1 (B' (ΦEquiv u₁)).1 (ΦEquiv u₂).2.1]
      ring
    constructor
    · intro h u₁ u₂
      rw [hcalc u₁ u₂]
      have := h (ΦEquiv u₁).1 (ΦEquiv u₂).1 (ΦEquiv u₁).2 (ΦEquiv u₂).2
      linarith
    · intro h ξ₁ ξ₂ y₁ y₂
      have h0 := h (ΦEquiv.symm (ξ₁, y₁)) (ΦEquiv.symm (ξ₂, y₂))
      rw [hcalc, ΦEquiv.apply_symm_apply, ΦEquiv.apply_symm_apply] at h0
      linarith
  have hT_eq_T' : ∀ u : L₁, (T u).1 = (A (ΦEquiv u)).1 + (B (ΦEquiv u)).1 := by
    intro u
    have h1 := hK_decomp (T u)
    simpa [A, B] using h1.symm
  have hAB_eq : ∀ (ξ₁ ξ₂ : Module.Dual ℝ U) (y₁ y₂ : W),
      ξ₁ (A (ξ₂, y₂)) - ξ₂ (A (ξ₁, y₁)) +
        ω (y₁.1 + (B (ξ₁, y₁)).1) (y₂.1 + (B (ξ₂, y₂)).1) = ω y₁.1 y₂.1 := by
    refine (hlag_gen A B).mpr ?_
    intro u₁ u₂
    have hm1 : u₁.1 + (A (ΦEquiv u₁)).1 + (B (ΦEquiv u₁)).1 ∈ L₂ := by
      rw [← hL₂_graph]; refine ⟨u₁, ?_⟩; simp [hT_eq_T', add_assoc]
    have hm2 : u₂.1 + (A (ΦEquiv u₂)).1 + (B (ΦEquiv u₂)).1 ∈ L₂ := by
      rw [← hL₂_graph]; refine ⟨u₂, ?_⟩; simp [hT_eq_T', add_assoc]
    have h1 : u₁.1 + ((A (ΦEquiv u₁)).1 + (B (ΦEquiv u₁)).1) =
        u₁.1 + (A (ΦEquiv u₁)).1 + (B (ΦEquiv u₁)).1 := by abel
    have h2 : u₂.1 + ((A (ΦEquiv u₂)).1 + (B (ΦEquiv u₂)).1) =
        u₂.1 + (A (ΦEquiv u₂)).1 + (B (ΦEquiv u₂)).1 := by abel
    change ω (u₁.1 + ((A (ΦEquiv u₁)).1 + (B (ΦEquiv u₁)).1))
      (u₂.1 + ((A (ΦEquiv u₂)).1 + (B (ΦEquiv u₂)).1)) = 0
    rw [h1, h2]
    exact hL₂.2 _ hm1 _ hm2
  let M : W →L[ℝ] W := (LinearMap.id + B₂).toContinuousLinearMap
  have hM_pres : ∀ y₁ y₂ : W, (ω.restrict W) (M y₁) (M y₂) = (ω.restrict W) y₁ y₂ := by
    intro y₁ y₂
    have h := hAB_eq 0 0 y₁ y₂
    simpa [M, B₂, B] using h
  have hA₂_eq : ∀ (ξ : Module.Dual ℝ U) (y : W),
      ξ (A₂ y) + ω (B₁ ξ).1 (M y).1 = 0 := by
    intro ξ y
    have h := hAB_eq ξ 0 0 y
    simpa [A₂, B₁, B₂, M] using h
  have hA₁_eq : ∀ (ξ₁ ξ₂ : Module.Dual ℝ U),
      ξ₁ (A₁ ξ₂) - ξ₂ (A₁ ξ₁) + ω (B₁ ξ₁).1 (B₁ ξ₂).1 = 0 := by
    intro ξ₁ ξ₂
    have h := hAB_eq ξ₁ ξ₂ 0 0
    simpa [A₁, B₁] using h
  let A₁t : Module.Dual ℝ U →ₗ[ℝ] U :=
    (Module.evalEquiv ℝ U).symm.toLinearMap.comp A₁.dualMap
  have hA₁t : ∀ ξ₁ ξ₂ : Module.Dual ℝ U, ξ₁ (A₁t ξ₂) = ξ₂ (A₁ ξ₁) := by
    intro ξ₁ ξ₂
    change (Module.evalEquiv ℝ U (A₁t ξ₂)) ξ₁ = ξ₂ (A₁ ξ₁)
    simp [A₁t]
  let A₁_sym : Module.Dual ℝ U →ₗ[ℝ] U := ((1 / 2 : ℝ) • (A₁ + A₁t))
  let A₁_skew : Module.Dual ℝ U →ₗ[ℝ] U := ((1 / 2 : ℝ) • (A₁ - A₁t))
  have hA₁_split : ∀ ξ : Module.Dual ℝ U, A₁_sym ξ + A₁_skew ξ = A₁ ξ := by
    intro ξ
    simp only [A₁_sym, A₁_skew, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [← smul_add]
    have : A₁ ξ + A₁t ξ + (A₁ ξ - A₁t ξ) = (2 : ℝ) • A₁ ξ := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hA₁_sym_eq : ∀ ξ₁ ξ₂ : Module.Dual ℝ U, ξ₁ (A₁_sym ξ₂) - ξ₂ (A₁_sym ξ₁) = 0 := by
    intro ξ₁ ξ₂
    simp only [A₁_sym, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul,
      hA₁t]
    ring
  have hA₁_skew_eq : ∀ ξ₁ ξ₂ : Module.Dual ℝ U, ξ₁ (A₁_skew ξ₂) - ξ₂ (A₁_skew ξ₁) = -ω (B₁ ξ₁).1 (B₁ ξ₂).1 := by
    intro ξ₁ ξ₂
    have h1 := hA₁_eq ξ₁ ξ₂
    simp only [A₁_skew, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, smul_eq_mul,
      hA₁t]
    linarith
  obtain ⟨γM, hγM_cont, hγM_0, hγM_1, hγM_pres⟩ :=
    symplPath_of_preserves_aux (Module.finrank ℝ W) (ω.restrict W) hW_nd rfl M hM_pres
  let mkT : ((Module.Dual ℝ U × W) →ₗ[ℝ] U) → ((Module.Dual ℝ U × W) →ₗ[ℝ] W) → (L₁ →L[ℝ] K) :=
    fun A' B' =>
      ({ toFun := fun u => ⟨(A' (ΦEquiv u)).1 + (B' (ΦEquiv u)).1,
            K.add_mem (hU_le_K (A' (ΦEquiv u)).2) (hW_le_K (B' (ΦEquiv u)).2)⟩,
         map_add' := fun u v => Subtype.ext (by simp; abel),
         map_smul' := fun c u => Subtype.ext (by simp [smul_add]) } : L₁ →ₗ[ℝ] K).toContinuousLinearMap
  have hgraph_mem : ∀ (A' : (Module.Dual ℝ U × W) →ₗ[ℝ] U) (B' : (Module.Dual ℝ U × W) →ₗ[ℝ] W),
      (∀ (ξ₁ ξ₂ : Module.Dual ℝ U) (y₁ y₂ : W),
        ξ₁ (A' (ξ₂, y₂)) - ξ₂ (A' (ξ₁, y₁)) +
          ω (y₁.1 + (B' (ξ₁, y₁)).1) (y₂.1 + (B' (ξ₂, y₂)).1) = ω y₁.1 y₂.1) →
      orthProj (graphSubmodule (mkT A' B').toLinearMap) ∈ transverseLagrangians ω K := by
    intro A' B' hcond
    refine ⟨graphSubmodule (mkT A' B').toLinearMap, ⟨?_, ?_⟩, ?_, rfl⟩
    · have hinj : Function.Injective (L₁.subtype + K.subtype.comp (mkT A' B').toLinearMap) := by
        intro u₁ u₂ heq
        have h1 : (u₁.1 - u₂.1) + ((mkT A' B' u₁).1 - (mkT A' B' u₂).1) = 0 := by
          have : u₁.1 + (mkT A' B' u₁).1 = u₂.1 + (mkT A' B' u₂).1 := heq
          have := sub_eq_zero.mpr this; abel_nf at this ⊢; exact this
        have hmem : u₁.1 - u₂.1 ∈ L₁ ⊓ K := by
          refine ⟨L₁.sub_mem u₁.2 u₂.2, ?_⟩
          have : u₁.1 - u₂.1 = -((mkT A' B' u₁).1 - (mkT A' B' u₂).1) :=
            eq_neg_of_add_eq_zero_left h1
          rw [this]; exact K.neg_mem (K.sub_mem (mkT A' B' u₁).2 (mkT A' B' u₂).2)
        rw [hL₁K] at hmem
        exact Subtype.ext (sub_eq_zero.mp hmem)
      rw [graphSubmodule, LinearMap.finrank_range_of_inj hinj, hL₁.1]
    · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
      exact (hlag_gen A' B').mp hcond u₁ u₂
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨u, rfl⟩, hxK⟩
      have huK : u.1 ∈ K := by
        have h1 : u.1 = (u.1 + (mkT A' B' u).1) - (mkT A' B' u).1 := by abel
        rw [h1]; exact K.sub_mem hxK (mkT A' B' u).2
      have hu0 : u = 0 := by
        have hmem : u.1 ∈ L₁ ⊓ K := ⟨u.2, huK⟩
        rw [hL₁K] at hmem; exact Subtype.ext hmem
      rw [hu0, map_zero]
  -- Stage 1 path (from L₁ to graph(0, M - id)):
  let T_stage1 : ℝ → (L₁ →L[ℝ] K) := fun s =>
    mkT 0 (((γM s).toLinearMap - LinearMap.id).comp (LinearMap.snd ℝ (Module.Dual ℝ U) W))
  have hT_stage1_cont : Continuous T_stage1 := by
    let liftW : (W →L[ℝ] W) →ₗ[ℝ] (L₁ →L[ℝ] K) :=
      { toFun := fun f => mkT 0 (f.toLinearMap.comp (LinearMap.snd ℝ (Module.Dual ℝ U) W))
        map_add' := fun f g => by
          apply ContinuousLinearMap.ext; intro u; apply Subtype.ext
          change (0 : SymplSpace n) + ((f + g) (ΦEquiv u).2).1 =
            ((0 : SymplSpace n) + (f (ΦEquiv u).2).1) + ((0 : SymplSpace n) + (g (ΦEquiv u).2).1)
          rw [zero_add, zero_add, zero_add]
          rfl
        map_smul' := fun c f => by
          apply ContinuousLinearMap.ext; intro u; apply Subtype.ext
          change (0 : SymplSpace n) + ((c • f) (ΦEquiv u).2).1 =
            c • ((0 : SymplSpace n) + (f (ΦEquiv u).2).1)
          rw [zero_add, zero_add]
          rfl }
    have hcont_lift : Continuous liftW := LinearMap.continuous_of_finiteDimensional liftW
    let f₀ : L₁ →L[ℝ] K := liftW (ContinuousLinearMap.id ℝ W)
    have hEq : T_stage1 = fun s => liftW (γM s) - f₀ := by
      funext s; apply ContinuousLinearMap.ext; intro u; apply Subtype.ext
      change (0 : SymplSpace n) + ((γM s (ΦEquiv u).2 - (ΦEquiv u).2 : W).1) =
        ((0 : SymplSpace n) + (γM s (ΦEquiv u).2).1) - ((0 : SymplSpace n) + ((ΦEquiv u).2).1)
      rw [zero_add, zero_add, zero_add]
      rfl
    rw [hEq]
    exact (continuous_sub_right f₀).comp (hcont_lift.comp hγM_cont)
  -- Stage 2 path (from graph(0, M - id) to L₂ = graph(A, B)):
  let T_stage2 : ℝ → (L₁ →L[ℝ] K) := fun s =>
    mkT
      ((s • A₁_sym + (s ^ 2) • A₁_skew).comp (LinearMap.fst ℝ (Module.Dual ℝ U) W) +
        (s • A₂).comp (LinearMap.snd ℝ (Module.Dual ℝ U) W))
      ((s • B₁).comp (LinearMap.fst ℝ (Module.Dual ℝ U) W) +
        B₂.comp (LinearMap.snd ℝ (Module.Dual ℝ U) W))
  have hT_stage2_cont : Continuous T_stage2 := by
    let term1 : L₁ →L[ℝ] K :=
      mkT (A₁_sym.comp (LinearMap.fst ℝ _ _) + A₂.comp (LinearMap.snd ℝ _ _))
        (B₁.comp (LinearMap.fst ℝ _ _))
    let term2 : L₁ →L[ℝ] K := mkT (A₁_skew.comp (LinearMap.fst ℝ _ _)) 0
    let term0 : L₁ →L[ℝ] K := mkT 0 (B₂.comp (LinearMap.snd ℝ _ _))
    have hEq : T_stage2 = fun s => term0 + s • term1 + (s ^ 2) • term2 := by
      funext s
      apply ContinuousLinearMap.ext
      intro u
      apply Subtype.ext
      change (s • A₁_sym (ΦEquiv u).1 + (s ^ 2) • A₁_skew (ΦEquiv u).1 + s • A₂ (ΦEquiv u).2 : U).1 +
          (s • B₁ (ΦEquiv u).1 + B₂ (ΦEquiv u).2 : W).1 =
        ((0 : SymplSpace n) + (B₂ (ΦEquiv u).2).1) +
          s • (((A₁_sym (ΦEquiv u).1 + A₂ (ΦEquiv u).2 : U).1) + (B₁ (ΦEquiv u).1).1) +
          (s ^ 2) • ((A₁_skew (ΦEquiv u).1).1 + (0 : SymplSpace n))
      simp only [Submodule.coe_add, SetLike.val_smul, zero_add, add_zero, smul_add]
      abel
    rw [hEq]
    fun_prop
  have hstage1_mem : ∀ s : ℝ, orthProj (graphSubmodule (T_stage1 s).toLinearMap) ∈
      transverseLagrangians ω K := by
    intro s
    refine hgraph_mem _ _ fun ξ₁ ξ₂ y₁ y₂ => ?_
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
      Submodule.coe_sub, add_sub_cancel]
    exact hγM_pres s y₁ y₂
  have hstage2_mem : ∀ s : ℝ, orthProj (graphSubmodule (T_stage2 s).toLinearMap) ∈
      transverseLagrangians ω K := by
    intro s
    refine hgraph_mem _ _ fun ξ₁ ξ₂ y₁ y₂ => ?_
    have hy1 : y₁.1 + (s • B₁ ξ₁ + B₂ y₁ : W).1 = s • (B₁ ξ₁).1 + (M y₁).1 := by
      simp only [M, B₂, LinearMap.coe_toContinuousLinearMap',
        LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add, SetLike.val_smul]
      abel
    have hy2 : y₂.1 + (s • B₁ ξ₂ + B₂ y₂ : W).1 = s • (B₁ ξ₂).1 + (M y₂).1 := by
      simp only [M, B₂, LinearMap.coe_toContinuousLinearMap',
        LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add, SetLike.val_smul]
      abel
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.smul_apply]
    rw [hy1, hy2]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hMM : ω (M y₁).1 (M y₂).1 = ω y₁.1 y₂.1 := hM_pres y₁ y₂
    have h12 : ξ₁ (A₂ y₂) + ω (B₁ ξ₁).1 (M y₂).1 = 0 := hA₂_eq ξ₁ y₂
    have h21 : ξ₂ (A₂ y₁) + ω (B₁ ξ₂).1 (M y₁).1 = 0 := hA₂_eq ξ₂ y₁
    have hskew21 : ω (M y₁).1 (B₁ ξ₂).1 = -ω (B₁ ξ₂).1 (M y₁).1 := skew_symm hnd.1 _ _
    have hsym := hA₁_sym_eq ξ₁ ξ₂
    have hskew := hA₁_skew_eq ξ₁ ξ₂
    rw [hMM, hskew21]
    linear_combination s * hsym + s ^ 2 * hskew + s * h12 - s * h21
  have h1_0 : orthProj (graphSubmodule (T_stage1 0).toLinearMap) = orthProj L₁ := by
    congr 1
    have hT0 : (T_stage1 0).toLinearMap = 0 := by
      apply LinearMap.ext; intro u; apply Subtype.ext
      change (0 : SymplSpace n) + (γM 0 (ΦEquiv u).2 - (ΦEquiv u).2 : W).1 = 0
      rw [hγM_0]
      simp
    rw [hT0]
    ext x
    simp only [graphSubmodule, LinearMap.comp_zero, add_zero, LinearMap.mem_range,
      Submodule.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have h1_1 : orthProj (graphSubmodule (T_stage1 1).toLinearMap) =
      orthProj (graphSubmodule (T_stage2 0).toLinearMap) := by
    congr 2
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (0 : SymplSpace n) + ((γM 1 (ΦEquiv u).2 - (ΦEquiv u).2 : W).1) =
      ((0 : ℝ) • A₁_sym (ΦEquiv u).1 + ((0 : ℝ) ^ 2) • A₁_skew (ΦEquiv u).1 +
        (0 : ℝ) • A₂ (ΦEquiv u).2 : U).1 +
      ((0 : ℝ) • B₁ (ΦEquiv u).1 + B₂ (ΦEquiv u).2 : W).1
    rw [hγM_1]
    have hM_sub : (M (ΦEquiv u).2 - (ΦEquiv u).2 : W) = B₂ (ΦEquiv u).2 := by
      change ((ΦEquiv u).2 + B₂ (ΦEquiv u).2) - (ΦEquiv u).2 = B₂ (ΦEquiv u).2
      abel
    rw [hM_sub]
    simp
  have h2_1 : orthProj (graphSubmodule (T_stage2 1).toLinearMap) = orthProj L₂ := by
    rw [← hL₂_graph]
    congr 2
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    have h1 := hT_decomp u
    change ((1 : ℝ) • A₁_sym (ΦEquiv u).1 + ((1 : ℝ) ^ 2) • A₁_skew (ΦEquiv u).1 +
        (1 : ℝ) • A₂ (ΦEquiv u).2 : U).1 +
        ((1 : ℝ) • B₁ (ΦEquiv u).1 + B₂ (ΦEquiv u).2 : W).1 = (T u).1
    rw [h1]
    simp [hA₁_split]
  have hJ1 : JoinedIn (transverseLagrangians ω K) (orthProj L₁)
      (orthProj (graphSubmodule (T_stage1 1).toLinearMap)) := by
    refine ⟨{ toFun := fun t => orthProj (graphSubmodule (T_stage1 t.1).toLinearMap)
              continuous_toFun := (continuous_orthProj_graph hL₁.1 hL₁K T_stage1 hT_stage1_cont).comp
                continuous_subtype_val
              source' := h1_0
              target' := rfl }, fun t => hstage1_mem t.1⟩
  have hJ2 : JoinedIn (transverseLagrangians ω K)
      (orthProj (graphSubmodule (T_stage2 0).toLinearMap)) (orthProj L₂) := by
    refine ⟨{ toFun := fun t => orthProj (graphSubmodule (T_stage2 t.1).toLinearMap)
              continuous_toFun := (continuous_orthProj_graph hL₁.1 hL₁K T_stage2 hT_stage2_cont).comp
                continuous_subtype_val
              source' := rfl
              target' := h2_1 }, fun t => hstage2_mem t.1⟩
  exact hJ1.trans (h1_1 ▸ hJ2)

end OMA.P_mo_278985

theorem OMA.solution : type_of% @OMA.S_mo_278985.main := by
  intro n ω K hω hK
  obtain ⟨P₀, hP₀⟩ := OMA.P_mo_278985.nonempty_transverseLagrangians ω K hω hK
  have hpc : IsPathConnected (OMA.S_mo_278985.transverseLagrangians ω K) := by
    refine ⟨P₀, hP₀, fun P hP => ?_⟩
    rcases hP₀ with ⟨L₁, hL₁, hL₁K, rfl⟩
    rcases hP with ⟨L₂, hL₂, hL₂K, rfl⟩
    exact OMA.P_mo_278985.joinedIn_transverseLagrangians ω K hω hK hL₁ hL₁K hL₂ hL₂K
  exact hpc.isConnected
