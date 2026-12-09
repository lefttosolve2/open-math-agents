import OMAStatements.S_mo_235346
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Mo235346Proof

open MulOpposite OMA.S_mo_235346

/-! ## Section 1: Mapping cone and products of finite f.g. projective resolutions -/

private def zeroResObj (M : Type) : ℕ → Type
  | 0 => M
  | _ + 1 => PUnit

private instance instAddZeroResObj (M : Type) [AddCommGroup M] :
    ∀ i, AddCommGroup (zeroResObj M i)
  | 0 => inferInstanceAs (AddCommGroup M)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

private instance instModZeroResObj (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    ∀ i, Module Rᵐᵒᵖ (zeroResObj M i)
  | 0 => inferInstanceAs (Module Rᵐᵒᵖ M)
  | _ + 1 => inferInstanceAs (Module Rᵐᵒᵖ PUnit)

private instance instFinZeroResObj (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.Finite Rᵐᵒᵖ M] :
    ∀ i, Module.Finite Rᵐᵒᵖ (zeroResObj M i)
  | 0 => inferInstanceAs (Module.Finite Rᵐᵒᵖ M)
  | _ + 1 => inferInstanceAs (Module.Finite Rᵐᵒᵖ PUnit)

private instance instProjZeroResObj (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.Projective Rᵐᵒᵖ M] :
    ∀ i, Module.Projective Rᵐᵒᵖ (zeroResObj M i)
  | 0 => inferInstanceAs (Module.Projective Rᵐᵒᵖ M)
  | _ + 1 => inferInstanceAs (Module.Projective Rᵐᵒᵖ PUnit)

private noncomputable def fgProjResolutionOfProj {R : Type} [Ring R]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M] :
    FGProjResolution R M where
  length := 0
  obj := zeroResObj M
  vanish i hi := by
    cases i with
    | zero => exact absurd hi (Nat.not_lt_zero 0)
    | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  d _ := 0
  aug := (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M)
  aug_surjective := Function.surjective_id
  exact_zero x := ⟨fun hx => ⟨PUnit.unit, hx.symm⟩, fun ⟨_, hy⟩ => hy.symm⟩
  exact_succ i x := by
    cases i <;> exact ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim (0 : PUnit) x⟩, fun _ => rfl⟩

private noncomputable def fgProjResolutionOfEquiv {R : Type} [Ring R]
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (r : FGProjResolution R M) (e : M ≃ₗ[Rᵐᵒᵖ] N) :
    FGProjResolution R N :=
  let _ := r.instAdd; let _ := r.instMod; let _ := r.instFinite; let _ := r.instProj
  { length := r.length
    obj := r.obj
    vanish := r.vanish
    d := r.d
    aug := e.toLinearMap.comp r.aug
    aug_surjective := e.surjective.comp r.aug_surjective
    exact_zero := fun x => by
      change e (r.aug x) = 0 ↔ x ∈ Set.range (r.d 0)
      rw [map_eq_zero_iff e e.injective]
      exact r.exact_zero x
    exact_succ := r.exact_succ }

private lemma moduleFiniteProd {R M N : Type} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N] :
    Module.Finite Rᵐᵒᵖ (M × N) := by
  classical
  obtain ⟨sM, hsM⟩ := ‹Module.Finite Rᵐᵒᵖ M›
  obtain ⟨sN, hsN⟩ := ‹Module.Finite Rᵐᵒᵖ N›
  let S : Finset (M × N) :=
    sM.image (fun m => (m, (0 : N))) ∪ sN.image (fun n => ((0 : M), n))
  refine ⟨S, eq_top_iff.mpr ?_⟩
  rintro ⟨m, n⟩ _
  have hm : (m, (0 : N)) ∈ Submodule.span Rᵐᵒᵖ (S : Set (M × N)) := by
    have hmap := Submodule.mem_map_of_mem (f := LinearMap.inl Rᵐᵒᵖ M N)
      (hsM ▸ Submodule.mem_top : m ∈ Submodule.span Rᵐᵒᵖ (sM : Set M))
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have hn : ((0 : M), n) ∈ Submodule.span Rᵐᵒᵖ (S : Set (M × N)) := by
    have hmap := Submodule.mem_map_of_mem (f := LinearMap.inr Rᵐᵒᵖ M N)
      (hsN ▸ Submodule.mem_top : n ∈ Submodule.span Rᵐᵒᵖ (sN : Set N))
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  simpa using Submodule.add_mem _ hm hn

private noncomputable def fgProjResolutionProd {R : Type} [Ring R]
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (rM : FGProjResolution R M) (rN : FGProjResolution R N) :
    FGProjResolution R (M × N) :=
  let _ := rM.instAdd; let _ := rM.instMod; let _ := rM.instFinite; let _ := rM.instProj
  let _ := rN.instAdd; let _ := rN.instMod; let _ := rN.instFinite; let _ := rN.instProj
  { length := max rM.length rN.length
    obj := fun i => rM.obj i × rN.obj i
    instFinite := fun _ => moduleFiniteProd
    instProj := fun _ => inferInstance
    vanish := fun i hi => by
      have _ : Subsingleton (rM.obj i) := rM.vanish i (lt_of_le_of_lt (le_max_left _ _) hi)
      have _ : Subsingleton (rN.obj i) := rN.vanish i (lt_of_le_of_lt (le_max_right _ _) hi)
      infer_instance
    d := fun i => (rM.d i).prodMap (rN.d i)
    aug := rM.aug.prodMap rN.aug
    aug_surjective := rM.aug_surjective.prodMap rN.aug_surjective
    exact_zero := fun ⟨x, y⟩ => by
      simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero, Set.mem_range, Prod.exists,
        Prod.mk.injEq]
      rw [rM.exact_zero x, rN.exact_zero y]
      simp only [Set.mem_range]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a, b, ha, hb⟩,
        fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
    exact_succ := fun i ⟨x, y⟩ => by
      simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero, Set.mem_range, Prod.exists,
        Prod.mk.injEq]
      rw [rM.exact_succ i x, rN.exact_succ i y]
      simp only [Set.mem_range]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a, b, ha, hb⟩,
        fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ }

private lemma lift_to_range {R : Type} [Ring R]
    {P Q₁ Q₀ : Type}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup Q₁] [Module Rᵐᵒᵖ Q₁]
    [AddCommGroup Q₀] [Module Rᵐᵒᵖ Q₀]
    (dQ : Q₁ →ₗ[Rᵐᵒᵖ] Q₀) (h : P →ₗ[Rᵐᵒᵖ] Q₀)
    (hmem : ∀ x : P, h x ∈ Set.range dQ) :
    ∃ ψ : P →ₗ[Rᵐᵒᵖ] Q₁, dQ.comp ψ = h := by
  let g : P →ₗ[Rᵐᵒᵖ] LinearMap.range dQ := h.codRestrict (LinearMap.range dQ) hmem
  obtain ⟨ψ, hψ⟩ :=
    Module.projective_lifting_property dQ.rangeRestrict g dQ.surjective_rangeRestrict
  exact ⟨ψ, LinearMap.ext fun x => congr_arg Subtype.val (LinearMap.congr_fun hψ x)⟩

private lemma exists_chain_map {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (f : A →ₗ[Rᵐᵒᵖ] B) (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    let _ := rA.instAdd; let _ := rA.instMod
    let _ := rB.instAdd; let _ := rB.instMod
    ∃ φ : ∀ k, rA.obj k →ₗ[Rᵐᵒᵖ] rB.obj k,
      (∀ x, rB.aug (φ 0 x) = f (rA.aug x)) ∧
      (∀ k x, rB.d k (φ (k + 1) x) = φ k (rA.d k x)) := by
  let _ := rA.instAdd; let _ := rA.instMod; let _ := rA.instProj
  let _ := rB.instAdd; let _ := rB.instMod
  obtain ⟨φ₀, hφ₀⟩ :=
    Module.projective_lifting_property rB.aug (f.comp rA.aug) rB.aug_surjective
  have h0 : ∀ x, rB.aug (φ₀ x) = f (rA.aug x) := fun x => LinearMap.congr_fun hφ₀ x
  have hmem0 : ∀ x, φ₀ (rA.d 0 x) ∈ Set.range (rB.d 0) := fun x =>
    (rB.exact_zero _).mp (by rw [h0, (rA.exact_zero _).mpr ⟨x, rfl⟩, map_zero])
  have hstep : ∀ (k : ℕ) (φk : rA.obj k →ₗ[Rᵐᵒᵖ] rB.obj k),
      (∀ x, φk (rA.d k x) ∈ Set.range (rB.d k)) →
      ∃ φs : rA.obj (k + 1) →ₗ[Rᵐᵒᵖ] rB.obj (k + 1),
        (∀ x, rB.d k (φs x) = φk (rA.d k x)) ∧
        (∀ y, φs (rA.d (k + 1) y) ∈ Set.range (rB.d (k + 1))) := by
    intro k φk hk
    obtain ⟨φs, hφs⟩ := lift_to_range (rB.d k) (φk.comp (rA.d k)) hk
    have hcomm : ∀ x, rB.d k (φs x) = φk (rA.d k x) := fun x => LinearMap.congr_fun hφs x
    refine ⟨φs, hcomm, fun y => (rB.exact_succ k _).mp ?_⟩
    rw [hcomm, (rA.exact_succ k _).mpr ⟨y, rfl⟩, map_zero]
  let seq : ∀ k : ℕ, { φk : rA.obj k →ₗ[Rᵐᵒᵖ] rB.obj k //
      ∀ x, φk (rA.d k x) ∈ Set.range (rB.d k) } :=
    Nat.rec ⟨φ₀, hmem0⟩ (fun k prev =>
      ⟨(hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec.2⟩)
  exact ⟨fun k => (seq k).1, h0, fun k x => (hstep k (seq k).1 (seq k).2).choose_spec.1 x⟩

private def coneObj {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) : ℕ → Type
  | 0 => rB.obj 0
  | k + 1 => rB.obj (k + 1) × rA.obj k

private instance instAddConeObj {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    ∀ i, AddCommGroup (coneObj rA rB i)
  | 0 => rB.instAdd 0
  | k + 1 =>
    let _ := rB.instAdd (k + 1); let _ := rA.instAdd k
    inferInstanceAs (AddCommGroup (rB.obj (k + 1) × rA.obj k))

private instance instModConeObj {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    ∀ i, Module Rᵐᵒᵖ (coneObj rA rB i)
  | 0 => rB.instMod 0
  | k + 1 =>
    let _ := rB.instAdd (k + 1); let _ := rA.instAdd k
    let _ := rB.instMod (k + 1); let _ := rA.instMod k
    inferInstanceAs (Module Rᵐᵒᵖ (rB.obj (k + 1) × rA.obj k))

private instance instFinConeObj {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    ∀ i, Module.Finite Rᵐᵒᵖ (coneObj rA rB i)
  | 0 => rB.instFinite 0
  | k + 1 =>
    let _ := rB.instAdd (k + 1); let _ := rA.instAdd k
    let _ := rB.instMod (k + 1); let _ := rA.instMod k
    let _ := rB.instFinite (k + 1); let _ := rA.instFinite k
    moduleFiniteProd

private instance instProjConeObj {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    ∀ i, Module.Projective Rᵐᵒᵖ (coneObj rA rB i)
  | 0 => rB.instProj 0
  | k + 1 =>
    let _ := rB.instAdd (k + 1); let _ := rA.instAdd k
    let _ := rB.instMod (k + 1); let _ := rA.instMod k
    let _ := rB.instProj (k + 1); let _ := rA.instProj k
    inferInstanceAs (Module.Projective Rᵐᵒᵖ (rB.obj (k + 1) × rA.obj k))

private noncomputable def coneDiff {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (rA : FGProjResolution R A) (rB : FGProjResolution R B)
    (φ : let _ := rA.instAdd; let _ := rA.instMod; let _ := rB.instAdd; let _ := rB.instMod
      ∀ k, rA.obj k →ₗ[Rᵐᵒᵖ] rB.obj k) :
    ∀ i, coneObj rA rB (i + 1) →ₗ[Rᵐᵒᵖ] coneObj rA rB i
  | 0 =>
    let _ := rA.instAdd; let _ := rA.instMod; let _ := rB.instAdd; let _ := rB.instMod
    (rB.d 0).coprod (φ 0)
  | k + 1 =>
    let _ := rA.instAdd; let _ := rA.instMod; let _ := rB.instAdd; let _ := rB.instMod
    ((rB.d (k + 1)).coprod (φ (k + 1))).prod (-(rA.d k).comp (LinearMap.snd _ _ _))

private lemma mapping_cone_resolution {R : Type} [Ring R]
    {A B C : Type}
    [AddCommGroup A] [Module Rᵐᵒᵖ A]
    [AddCommGroup B] [Module Rᵐᵒᵖ B]
    [AddCommGroup C] [Module Rᵐᵒᵖ C]
    (f : A →ₗ[Rᵐᵒᵖ] B) (g : B →ₗ[Rᵐᵒᵖ] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (rA : FGProjResolution R A) (rB : FGProjResolution R B) :
    Nonempty (FGProjResolution R C) := by
  let _ := rA.instAdd; let _ := rA.instMod; let _ := rA.instFinite; let _ := rA.instProj
  let _ := rB.instAdd; let _ := rB.instMod; let _ := rB.instFinite; let _ := rB.instProj
  obtain ⟨φ, hφ0, hφs⟩ := exists_chain_map f rA rB
  refine ⟨{
    length := max rB.length (rA.length + 1)
    obj := coneObj rA rB
    vanish := fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ k =>
        have _ : Subsingleton (rB.obj (k + 1)) :=
          rB.vanish (k + 1) (lt_of_le_of_lt (le_max_left _ _) hi)
        have _ : Subsingleton (rA.obj k) :=
          rA.vanish k (Nat.lt_of_succ_lt_succ (lt_of_le_of_lt (le_max_right _ _) hi))
        exact inferInstanceAs (Subsingleton (rB.obj (k + 1) × rA.obj k))
    d := coneDiff rA rB φ
    aug := g.comp rB.aug
    aug_surjective := hg.comp rB.aug_surjective
    exact_zero := fun (q0 : rB.obj 0) => by
      change g (rB.aug q0) = 0 ↔ ∃ x : rB.obj 1 × rA.obj 0, rB.d 0 x.1 + φ 0 x.2 = q0
      constructor
      · intro hq
        obtain ⟨a, ha⟩ := (hfg (rB.aug q0)).mp hq
        obtain ⟨p0, rfl⟩ := rA.aug_surjective a
        obtain ⟨q1, hq1⟩ := (rB.exact_zero (q0 - φ 0 p0)).mp
          (by rw [map_sub, hφ0, ha, sub_self])
        exact ⟨⟨q1, p0⟩, by rw [hq1, sub_add_cancel]⟩
      · rintro ⟨⟨q1, p0⟩, rfl⟩
        rw [map_add, (rB.exact_zero _).mpr ⟨q1, rfl⟩, zero_add, hφ0]
        exact (hfg _).mpr ⟨rA.aug p0, rfl⟩
    exact_succ := fun i => by
      cases i with
      | zero =>
        rintro ⟨q1, p0⟩
        change rB.d 0 q1 + φ 0 p0 = 0 ↔
          ∃ x : rB.obj 2 × rA.obj 1, (rB.d 1 x.1 + φ 1 x.2, -(rA.d 0 x.2)) = (q1, p0)
        constructor
        · intro h
          have hap : rA.aug p0 = 0 := hf <| by
            rw [map_zero, ← hφ0]
            have h1 := congr_arg rB.aug h
            rwa [map_add, (rB.exact_zero _).mpr ⟨q1, rfl⟩, zero_add, map_zero] at h1
          obtain ⟨p1, hp1⟩ := (rA.exact_zero p0).mp hap
          obtain ⟨q2, hq2⟩ := (rB.exact_succ 0 (q1 + φ 1 p1)).mp
            (by rw [map_add, hφs, hp1, h])
          exact ⟨⟨q2, -p1⟩, Prod.ext
            (by dsimp; rw [hq2, map_neg, add_neg_cancel_right])
            (by dsimp; rw [map_neg, neg_neg, hp1])⟩
        · rintro ⟨⟨q2, p1⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [map_add, (rB.exact_succ 0 _).mpr ⟨q2, rfl⟩, zero_add, hφs, map_neg, add_neg_cancel]
      | succ k =>
        rintro ⟨q2, p1⟩
        change (rB.d (k + 1) q2 + φ (k + 1) p1, -(rA.d k p1)) = (0, 0) ↔
          ∃ x : rB.obj (k + 3) × rA.obj (k + 2),
            (rB.d (k + 2) x.1 + φ (k + 2) x.2, -(rA.d (k + 1) x.2)) = (q2, p1)
        constructor
        · intro h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          obtain ⟨p2, hp2⟩ := (rA.exact_succ k p1).mp (neg_eq_zero.mp h2)
          obtain ⟨q3, hq3⟩ := (rB.exact_succ (k + 1) (q2 + φ (k + 2) p2)).mp
            (by rw [map_add, hφs, hp2, h1])
          exact ⟨⟨q3, -p2⟩, Prod.ext
            (by dsimp; rw [hq3, map_neg, add_neg_cancel_right])
            (by dsimp; rw [map_neg, neg_neg, hp2])⟩
        · rintro ⟨⟨q3, p2⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Prod.ext
            (by rw [map_add, (rB.exact_succ (k + 1) _).mpr ⟨q3, rfl⟩, zero_add, hφs, map_neg,
              add_neg_cancel])
            (by dsimp; rw [map_neg, (rA.exact_succ k _).mpr ⟨p2, rfl⟩, neg_neg]) }⟩

private lemma isNoetherianRing_mop_of_isRegularNoetherian {R : Type} [Ring R]
    (hR : IsRegularNoetherianRing R) : IsNoetherianRing Rᵐᵒᵖ := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  have _ : Module.FinitePresentation Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ I) := hR.2 (Rᵐᵒᵖ ⧸ I) inferInstance
  have hfg : (LinearMap.ker I.mkQ).FG :=
    Module.FinitePresentation.fg_ker I.mkQ I.mkQ_surjective
  rwa [Submodule.ker_mkQ] at hfg

/-! ## Section 2: Reduced words and Cayley-tree ball separation in `FreeGroup (Fin 2)` -/

private abbrev FG2 : Type := FreeGroup (Fin 2)

private def gen (i : Fin 2) : FG2 := FreeGroup.of i

private def genPow (i : Fin 2) (b : Bool) : FG2 := FreeGroup.mk [(i, b)]

private lemma genPow_true (i : Fin 2) : genPow i true = gen i := rfl

private lemma genPow_false (i : Fin 2) : genPow i false = (gen i)⁻¹ := rfl

private lemma genPow_inv (i : Fin 2) (b : Bool) : (genPow i b)⁻¹ = genPow i (!b) := by
  cases b <;> rfl

private lemma genPow_toWord (i : Fin 2) (b : Bool) : (genPow i b).toWord = [(i, b)] := rfl

private def wlen (g : FG2) : ℕ := g.toWord.length

private lemma wlen_one : wlen 1 = 0 := rfl

private lemma wlen_eq_zero_iff {g : FG2} : wlen g = 0 ↔ g = 1 := by
  simp [wlen, FreeGroup.toWord_eq_nil_iff]

private lemma isReduced_of_append_left {L₁ L₂ : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₁ := by
  rw [FreeGroup.isReduced_iff_not_step] at h ⊢
  exact fun L' hs => h (L' ++ L₂) (FreeGroup.Red.Step.append_right hs)

private lemma isReduced_of_append_right {L₁ L₂ : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (L₁ ++ L₂)) : FreeGroup.IsReduced L₂ := by
  rw [FreeGroup.isReduced_iff_not_step] at h ⊢
  exact fun L' hs => h (L₁ ++ L') (FreeGroup.Red.Step.append_left hs)

private lemma isReduced_of_cons {p : Fin 2 × Bool} {L : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (p :: L)) : FreeGroup.IsReduced L :=
  isReduced_of_append_right (L₁ := [p]) h

private lemma isReduced_append_of_no_cancel :
    ∀ {L₁ L₂ : List (Fin 2 × Bool)},
      FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      (∀ p ∈ L₁.getLast?, ∀ q ∈ L₂.head?, ¬ (p.1 = q.1 ∧ (!p.2) = q.2)) →
      FreeGroup.IsReduced (L₁ ++ L₂)
  | [], _, _, h₂, _ => h₂
  | [_], [], h₁, _, _ => h₁
  | [p], q :: rest, _, h₂, hnc => by
    change FreeGroup.IsReduced (p :: q :: rest)
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨fun h1 => ?_, h₂⟩
    by_contra h2
    refine hnc p (Option.mem_def.mpr rfl) q (Option.mem_def.mpr rfl) ⟨h1, ?_⟩
    rcases p with ⟨_, pb⟩; rcases q with ⟨_, qb⟩
    cases pb <;> cases qb <;> simp at h2 ⊢
  | p :: q :: rest, L₂, h₁, h₂, hnc => by
    change FreeGroup.IsReduced (p :: (q :: rest ++ L₂))
    rw [FreeGroup.isReduced_cons_cons] at h₁
    have ih : FreeGroup.IsReduced (q :: (rest ++ L₂)) :=
      isReduced_append_of_no_cancel h₁.2 h₂ (fun a ha b hb =>
        hnc a (by simpa [List.getLast?_cons_cons] using ha) b hb)
    change FreeGroup.IsReduced (p :: q :: (rest ++ L₂))
    rw [FreeGroup.isReduced_cons_cons]
    exact ⟨h₁.1, ih⟩

private lemma toWord_mul_eq_append {x y : FG2}
    (hnc : ∀ p ∈ x.toWord.getLast?, ∀ q ∈ y.toWord.head?, ¬ (p.1 = q.1 ∧ (!p.2) = q.2)) :
    (x * y).toWord = x.toWord ++ y.toWord := by
  rw [FreeGroup.toWord_mul, FreeGroup.isReduced_iff_reduce_eq.mp
    (isReduced_append_of_no_cancel FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord hnc)]

private lemma wlen_mul_genPow_of_getLast_eq {w : FG2} {i : Fin 2} {b : Bool}
    (h : w.toWord.getLast? = some (i, !b)) :
    wlen (w * genPow i b) + 1 = wlen w := by
  let L := w.toWord.dropLast
  have hne : w.toWord ≠ [] := fun h0 => by simp [h0] at h
  have hsplit : w.toWord = L ++ [(i, !b)] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
    rw [Option.some.inj h] at h1
    exact h1
  have hred : FreeGroup.IsReduced L :=
    isReduced_of_append_left (hsplit ▸ FreeGroup.isReduced_toWord)
  have hw : w = FreeGroup.mk L * genPow i (!b) := by
    calc w = FreeGroup.mk w.toWord := FreeGroup.mk_toWord.symm
      _ = FreeGroup.mk (L ++ [(i, !b)]) := congr_arg FreeGroup.mk hsplit
      _ = FreeGroup.mk L * genPow i (!b) := FreeGroup.mul_mk.symm
  have hmul : w * genPow i b = FreeGroup.mk L := by
    rw [hw, mul_assoc, ← genPow_inv, inv_mul_cancel, mul_one]
  have htw : (w * genPow i b).toWord = L := by
    rw [hmul, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
  have hlen := congr_arg List.length hsplit
  simp only [List.length_append, List.length_singleton] at hlen
  rw [wlen, wlen, htw, hlen]

private lemma wlen_mul_genPow_of_getLast_ne {w : FG2} {i : Fin 2} {b : Bool}
    (h : w.toWord.getLast? ≠ some (i, !b)) :
    wlen (w * genPow i b) = wlen w + 1 := by
  have htw : (w * genPow i b).toWord = w.toWord ++ [(i, b)] := by
    refine toWord_mul_eq_append fun p hp q hq ⟨h1, h2⟩ => h ?_
    rw [genPow_toWord] at hq
    have hqe : q = (i, b) := Option.some.inj (Option.mem_def.mp hq).symm
    rw [Option.mem_def.mp hp]
    rcases p with ⟨pi, pb⟩
    rw [hqe] at h1 h2
    dsimp only at h1 h2
    have hpb : pb = !b := by rw [← h2, Bool.not_not]
    rw [h1, hpb]
  simp [wlen, htw]

private lemma wlen_genPow_mul_of_head_ne {w : FG2} {i : Fin 2} {b : Bool}
    (h : w.toWord.head? ≠ some (i, !b)) :
    wlen (genPow i b * w) = wlen w + 1 := by
  have htw : (genPow i b * w).toWord = [(i, b)] ++ w.toWord := by
    refine toWord_mul_eq_append fun p hp q hq ⟨h1, h2⟩ => h ?_
    rw [genPow_toWord] at hp
    have hpe : p = (i, b) := Option.some.inj (Option.mem_def.mp hp).symm
    rw [Option.mem_def.mp hq]
    rcases q with ⟨qi, qb⟩
    rw [hpe] at h1 h2
    dsimp only at h1 h2
    rw [← h1, ← h2]
  simp [wlen, htw, Nat.add_comm]

private lemma tree_ball_sep {h₀ g h : FG2} {i : Fin 2} {b : Bool} {r : ℕ}
    (hside : (h * h₀⁻¹).toWord.getLast? = some (i, b))
    (hg0 : wlen (g * h₀⁻¹) ≤ r) (hgh : wlen (g * h⁻¹) ≤ r) :
    wlen (g * (genPow i b * h₀)⁻¹) ≤ r := by
  have hrw : g * (genPow i b * h₀)⁻¹ = (g * h₀⁻¹) * genPow i (!b) := by
    rw [mul_inv_rev, genPow_inv, mul_assoc]
  rw [hrw]
  by_cases hc : (g * h₀⁻¹).toWord.getLast? = some (i, b)
  · have heq := wlen_mul_genPow_of_getLast_eq (w := g * h₀⁻¹) (i := i) (b := !b)
      (by simpa using hc)
    omega
  · have heq := wlen_mul_genPow_of_getLast_ne (w := g * h₀⁻¹) (i := i) (b := !b)
      (by simpa using hc)
    let wh := h * h₀⁻¹
    let L := wh.toWord.dropLast
    have hne : wh.toWord ≠ [] := fun h0 => by simp [wh, h0] at hside
    have hsplit : wh.toWord = L ++ [(i, b)] := by
      have h1 := (List.dropLast_append_getLast hne).symm
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at hside
      rw [Option.some.inj hside] at h1
      exact h1
    have hinv_tw : wh⁻¹.toWord = (i, !b) :: FreeGroup.invRev L := by
      rw [FreeGroup.toWord_inv, hsplit, FreeGroup.invRev]
      simp [FreeGroup.invRev]
    have hprod : g * h⁻¹ = (g * h₀⁻¹) * wh⁻¹ := by simp [wh, mul_assoc]
    have htw : (g * h⁻¹).toWord = (g * h₀⁻¹).toWord ++ wh⁻¹.toWord := by
      rw [hprod]
      refine toWord_mul_eq_append fun p hp q hq ⟨h1, h2⟩ => hc ?_
      rw [hinv_tw] at hq
      have hqe : q = (i, !b) := Option.some.inj (Option.mem_def.mp hq).symm
      rw [Option.mem_def.mp hp]
      rcases p with ⟨pi, pb⟩
      rw [hqe] at h1 h2
      dsimp only at h1 h2
      have hpb : pb = b := by rw [← Bool.not_not pb, h2, Bool.not_not]
      rw [h1, hpb]
    have hlen : wlen (g * h⁻¹) = wlen (g * h₀⁻¹) + ((FreeGroup.invRev L).length + 1) := by
      simp [wlen, htw, hinv_tw]
    omega

private lemma getLast_mul_inv_of_wlen_le {h₀ h : FG2} {i : Fin 2} {b : Bool}
    (hne : h ≠ h₀) (hlen : wlen h ≤ wlen h₀)
    (hhead : h₀.toWord.head? = some (i, !b)) :
    (h * h₀⁻¹).toWord.getLast? = some (i, b) := by
  cases htw0 : h₀.toWord with
  | nil => simp [htw0] at hhead
  | cons p v =>
    rw [htw0] at hhead
    have hp : p = (i, !b) := Option.some.inj hhead
    subst hp
    let h₁ : FG2 := FreeGroup.mk v
    have hh₀ : h₀ = genPow i (!b) * h₁ := by
      calc h₀ = FreeGroup.mk h₀.toWord := FreeGroup.mk_toWord.symm
        _ = FreeGroup.mk ([(i, !b)] ++ v) := congr_arg FreeGroup.mk htw0
        _ = genPow i (!b) * h₁ := FreeGroup.mul_mk.symm
    have hrw : h * h₀⁻¹ = (h * h₁⁻¹) * genPow i b := by
      rw [hh₀, mul_inv_rev, genPow_inv, Bool.not_not, mul_assoc]
    by_cases hc : (h * h₁⁻¹).toWord.getLast? = some (i, !b)
    · exfalso
      let u := h * h₁⁻¹
      let L := u.toWord.dropLast
      have hune : u.toWord ≠ [] := fun h0 => by simp [u, h0] at hc
      have husplit : u.toWord = L ++ [(i, !b)] := by
        have h1 := (List.dropLast_append_getLast hune).symm
        rw [List.getLast?_eq_getLast_of_ne_nil hune] at hc
        rw [Option.some.inj hc] at h1
        exact h1
      have hdl_red : FreeGroup.IsReduced L :=
        isReduced_of_append_left (husplit ▸ FreeGroup.isReduced_toWord)
      have hu_eq : u = FreeGroup.mk L * genPow i (!b) := by
        calc u = FreeGroup.mk u.toWord := FreeGroup.mk_toWord.symm
          _ = FreeGroup.mk (L ++ [(i, !b)]) := congr_arg FreeGroup.mk husplit
          _ = FreeGroup.mk L * genPow i (!b) := FreeGroup.mul_mk.symm
      have hh_eq : h = FreeGroup.mk L * h₀ := by
        calc h = u * h₁ := by simp [u]
          _ = FreeGroup.mk L * (genPow i (!b) * h₁) := by rw [hu_eq, mul_assoc]
          _ = FreeGroup.mk L * h₀ := by rw [hh₀]
      have hdl_tw : (FreeGroup.mk L).toWord = L := by
        rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hdl_red]
      cases hdl : L with
      | nil =>
        exact hne (by rw [hh_eq, hdl]; exact one_mul h₀)
      | cons r rs =>
        have hlast_ne : (r :: rs).getLast? ≠ some (i, b) := by
          intro hbad
          have hred_u : FreeGroup.IsReduced ((r :: rs) ++ [(i, !b)]) := by
            have h0 : FreeGroup.IsReduced u.toWord := FreeGroup.isReduced_toWord
            rwa [husplit, hdl] at h0
          have hnempty : r :: rs ≠ [] := List.cons_ne_nil r rs
          have hsp2 : r :: rs = (r :: rs).dropLast ++ [(i, b)] := by
            have h1 := (List.dropLast_append_getLast hnempty).symm
            rw [List.getLast?_eq_getLast_of_ne_nil hnempty] at hbad
            rw [Option.some.inj hbad] at h1
            exact h1
          rw [hsp2, List.append_assoc] at hred_u
          have hpair : FreeGroup.IsReduced [(i, b), (i, !b)] :=
            isReduced_of_append_right hred_u
          rw [FreeGroup.isReduced_cons_cons] at hpair
          have hf : b = !b := hpair.1 rfl
          cases b <;> simp at hf
        have hhtw : h.toWord = (r :: rs) ++ h₀.toWord := by
          rw [hh_eq]
          have h1 := toWord_mul_eq_append (x := FreeGroup.mk L) (y := h₀) (by
            rw [hdl_tw, hdl, htw0]
            intro q1 hq1 q2 hq2 ⟨he1, he2⟩
            have hq2e : q2 = (i, !b) := Option.some.inj (Option.mem_def.mp hq2).symm
            apply hlast_ne
            rw [Option.mem_def.mp hq1]
            rcases q1 with ⟨qi, qb⟩
            rw [hq2e] at he1 he2
            dsimp only at he1 he2
            have hqb : qb = b := by rw [← Bool.not_not qb, he2, Bool.not_not]
            rw [he1, hqb])
          rw [hdl_tw, hdl] at h1
          rwa [hdl]
        have hlen2 : wlen h = rs.length + wlen h₀ + 1 := by
          simp only [wlen, hhtw, List.cons_append, List.length_cons, List.length_append]
        omega
    · rw [hrw]
      have htw : ((h * h₁⁻¹) * genPow i b).toWord = (h * h₁⁻¹).toWord ++ [(i, b)] := by
        refine toWord_mul_eq_append fun q1 hq1 q2 hq2 ⟨he1, he2⟩ => hc ?_
        rw [genPow_toWord] at hq2
        have hq2e : q2 = (i, b) := Option.some.inj (Option.mem_def.mp hq2).symm
        rw [Option.mem_def.mp hq1]
        rcases q1 with ⟨qi, qb⟩
        rw [hq2e] at he1 he2
        dsimp only at he1 he2
        have hqb : qb = !b := by rw [← he2, Bool.not_not]
        rw [he1, hqb]
      simp [htw]

private def ballFinset : ℕ → Finset FG2
  | 0 => {1}
  | r + 1 =>
    ballFinset r ∪
      (Finset.univ : Finset (Fin 2 × Bool)).biUnion fun p =>
        (ballFinset r).image fun g => genPow p.1 p.2 * g

private lemma mem_ballFinset_of_wlen_le : ∀ {r : ℕ} {g : FG2}, wlen g ≤ r → g ∈ ballFinset r
  | 0, g, h => by
    rw [Nat.le_zero, wlen_eq_zero_iff] at h
    simp [ballFinset, h]
  | r + 1, g, h => by
    cases htw : g.toWord with
    | nil =>
      have hg : g = 1 := FreeGroup.toWord_eq_nil_iff.mp htw
      exact Finset.mem_union_left _ (mem_ballFinset_of_wlen_le (by simp [hg, wlen_one]))
    | cons p rest =>
      have hrest_red : FreeGroup.IsReduced rest :=
        isReduced_of_cons (htw ▸ FreeGroup.isReduced_toWord)
      let g' : FG2 := FreeGroup.mk rest
      have hg : g = genPow p.1 p.2 * g' := by
        calc g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
          _ = FreeGroup.mk ([(p.1, p.2)] ++ rest) := congr_arg FreeGroup.mk htw
          _ = genPow p.1 p.2 * g' := FreeGroup.mul_mk.symm
      have hlen' : wlen g' ≤ r := by
        have htw' : g'.toWord = rest := by
          rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hrest_red]
        have hgw : wlen g = rest.length + 1 := by simp [wlen, htw]
        rw [wlen, htw']
        omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ?_⟩)
      exact Finset.mem_image.mpr ⟨g', mem_ballFinset_of_wlen_le hlen', hg.symm⟩

/-! ## Section 3: Helper facts on `MonoidAlgebra.coeff` and induced right modules -/

private lemma coeff_zero_eq {R G : Type} [Semiring R] :
    (0 : MonoidAlgebra R G).coeff = 0 := rfl

private lemma coeff_add_eq {R G : Type} [Semiring R] (a b : MonoidAlgebra R G) :
    (a + b).coeff = a.coeff + b.coeff := rfl

private lemma coeff_sub_eq {R G : Type} [Ring R] (a b : MonoidAlgebra R G) :
    (a - b).coeff = a.coeff - b.coeff := rfl

private lemma coeff_neg_eq {R G : Type} [Ring R] (a : MonoidAlgebra R G) :
    (-a).coeff = -a.coeff := rfl

private lemma coeff_single_eq {R G : Type} [Semiring R] (g : G) (r : R) :
    (MonoidAlgebra.single g r).coeff = Finsupp.single g r := rfl

private lemma coeff_ext {R G : Type} [Semiring R] {a b : MonoidAlgebra R G}
    (h : ∀ g, a.coeff g = b.coeff g) : a = b := by
  cases a; cases b; exact congr_arg MonoidAlgebra.ofCoeff (Finsupp.ext h)

private lemma coeff_finset_sum {R G ι : Type} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_eq, Finsupp.add_apply, ih]

private lemma coeff_mul_single_right {R G : Type} [Ring R] [Group G]
    (a : MonoidAlgebra R G) (h : G) (r : R) (g : G) :
    (a * MonoidAlgebra.single h r).coeff g = a.coeff (g * h⁻¹) * r := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single k c =>
    rw [MonoidAlgebra.single_mul_single, coeff_single_eq, coeff_single_eq,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : (k * h = g) ↔ (k = g * h⁻¹) := eq_mul_inv_iff_mul_eq.symm
    by_cases hk : k = g * h⁻¹
    · rw [if_pos (heq.mpr hk), if_pos hk]
    · rw [if_neg (mt heq.mp hk), if_neg hk, zero_mul]

private structure IndMod (R : Type) (L : Type) [Zero L] : Type where
  ofFinsupp ::
  toFinsupp : FG2 →₀ L

private theorem IndMod.ext {R L : Type} [Zero L] {x y : IndMod R L}
    (h : x.toFinsupp = y.toFinsupp) :
    x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance instAddCommGroupIndMod {R L : Type} [AddCommGroup L] :
    AddCommGroup (IndMod R L) where
  zero := ⟨0⟩
  add x y := ⟨x.1 + y.1⟩
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩
  zsmul n x := ⟨n • x.1⟩
  add_assoc a b c := IndMod.ext (add_assoc a.1 b.1 c.1)
  zero_add a := IndMod.ext (zero_add a.1)
  add_zero a := IndMod.ext (add_zero a.1)
  add_comm a b := IndMod.ext (add_comm a.1 b.1)
  neg_add_cancel a := IndMod.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := IndMod.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := IndMod.ext (zero_smul ℕ a.1)
  nsmul_succ n a := IndMod.ext (succ_nsmul a.1 n)
  zsmul_zero' a := IndMod.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := IndMod.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := IndMod.ext (SubNegMonoid.zsmul_neg' n a.1)

private instance instSubsingletonIndMod {R L : Type} [Zero L] [Subsingleton L] :
    Subsingleton (IndMod R L) :=
  ⟨fun a b => IndMod.ext (Subsingleton.elim a.1 b.1)⟩

private noncomputable def indActSingle {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r : R) (f : FG2 →₀ L) : FG2 →₀ L :=
  f.sum fun h u => Finsupp.single (h * g) (op r • u)

private lemma indActSingle_zero_right {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r : R) : indActSingle (R := R) (L := L) g r 0 = 0 :=
  Finsupp.sum_zero_index

private lemma indActSingle_add_right {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r : R) (f₁ f₂ : FG2 →₀ L) :
    indActSingle g r (f₁ + f₂) = indActSingle g r f₁ + indActSingle g r f₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [smul_add])

private lemma indActSingle_sub_right {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r : R) (f₁ f₂ : FG2 →₀ L) :
    indActSingle g r (f₁ - f₂) = indActSingle g r f₁ - indActSingle g r f₂ := by
  have h := indActSingle_add_right g r (f₁ - f₂) f₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma indActSingle_zero_coeff {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (f : FG2 →₀ L) : indActSingle g (0 : R) f = 0 := by
  simp [indActSingle]

private lemma indActSingle_add_coeff {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r₁ r₂ : R) (f : FG2 →₀ L) :
    indActSingle g (r₁ + r₂) f = indActSingle g r₁ f + indActSingle g r₂ f := by
  simp only [indActSingle, op_add, add_smul, Finsupp.single_add, Finsupp.sum_add]

private lemma indActSingle_single {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g h : FG2) (r : R) (u : L) :
    indActSingle g r (Finsupp.single h u) = Finsupp.single (h * g) (op r • u) :=
  Finsupp.sum_single_index (by simp)

private lemma indActSingle_comp {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g₁ g₂ : FG2) (r₁ r₂ : R) (f : FG2 →₀ L) :
    indActSingle g₂ r₂ (indActSingle g₁ r₁ f) = indActSingle (g₁ * g₂) (r₁ * r₂) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [indActSingle_zero_right]
  | add a b ha hb => simp [indActSingle_add_right, ha, hb]
  | single h u =>
    rw [indActSingle_single, indActSingle_single, indActSingle_single, mul_assoc,
      smul_smul, ← op_mul]

private noncomputable def indSmulFinsupp {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (s : MonoidAlgebra R FG2) (f : FG2 →₀ L) : FG2 →₀ L :=
  s.coeff.sum fun g r => indActSingle g r f

private lemma indSmulFinsupp_zero_left {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (f : FG2 →₀ L) : indSmulFinsupp (0 : MonoidAlgebra R FG2) f = 0 :=
  Finsupp.sum_zero_index

private lemma indSmulFinsupp_zero_right {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (s : MonoidAlgebra R FG2) : indSmulFinsupp s (0 : FG2 →₀ L) = 0 := by
  simp [indSmulFinsupp, indActSingle_zero_right]

private lemma indSmulFinsupp_add_left {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (s₁ s₂ : MonoidAlgebra R FG2) (f : FG2 →₀ L) :
    indSmulFinsupp (s₁ + s₂) f = indSmulFinsupp s₁ f + indSmulFinsupp s₂ f :=
  Finsupp.sum_add_index' (fun g => indActSingle_zero_coeff g f)
    (fun g r₁ r₂ => indActSingle_add_coeff g r₁ r₂ f)

private lemma indSmulFinsupp_add_right {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (s : MonoidAlgebra R FG2) (f₁ f₂ : FG2 →₀ L) :
    indSmulFinsupp s (f₁ + f₂) = indSmulFinsupp s f₁ + indSmulFinsupp s f₂ := by
  simp [indSmulFinsupp, indActSingle_add_right, Finsupp.sum_add]

private lemma indSmulFinsupp_single_left {R L : Type} [Ring R] [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (g : FG2) (r : R) (f : FG2 →₀ L) :
    indSmulFinsupp (MonoidAlgebra.single g r) f = indActSingle g r f :=
  Finsupp.sum_single_index (indActSingle_zero_coeff g f)

private noncomputable instance instModuleIndMod {R L : Type} [Ring R]
    [AddCommGroup L] [Module Rᵐᵒᵖ L] :
    Module (MonoidAlgebra R FG2)ᵐᵒᵖ (IndMod R L) where
  smul s x := ⟨indSmulFinsupp (unop s) x.1⟩
  one_smul x := IndMod.ext <| by
    change indSmulFinsupp (MonoidAlgebra.single (1 : FG2) (1 : R)) x.1 = x.1
    rw [indSmulFinsupp_single_left]
    simp [indActSingle]
  zero_smul x := IndMod.ext (indSmulFinsupp_zero_left (R := R) x.1)
  smul_zero s := IndMod.ext (indSmulFinsupp_zero_right (unop s))
  smul_add s x y := IndMod.ext (indSmulFinsupp_add_right (unop s) x.1 y.1)
  add_smul s t x := IndMod.ext (indSmulFinsupp_add_left (unop s) (unop t) x.1)
  mul_smul s t x := IndMod.ext <| by
    let a : MonoidAlgebra R FG2 := unop t
    let b : MonoidAlgebra R FG2 := unop s
    change indSmulFinsupp (a * b) x.1 = indSmulFinsupp b (indSmulFinsupp a x.1)
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [indSmulFinsupp_zero_left, indSmulFinsupp_zero_right]
    | add a₁ a₂ h₁ h₂ =>
      rw [add_mul, indSmulFinsupp_add_left, h₁, h₂, indSmulFinsupp_add_left,
        indSmulFinsupp_add_right]
    | single g₁ r₁ =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp [indSmulFinsupp_zero_left]
      | add b₁ b₂ h₁ h₂ =>
        rw [mul_add, indSmulFinsupp_add_left, h₁, h₂, indSmulFinsupp_add_left]
      | single g₂ r₂ =>
        rw [MonoidAlgebra.single_mul_single, indSmulFinsupp_single_left,
          indSmulFinsupp_single_left, indSmulFinsupp_single_left, indActSingle_comp]

private noncomputable def indMap {R L₁ L₂ : Type} [Ring R]
    [AddCommGroup L₁] [Module Rᵐᵒᵖ L₁] [AddCommGroup L₂] [Module Rᵐᵒᵖ L₂]
    (φ : L₁ →ₗ[Rᵐᵒᵖ] L₂) :
    IndMod R L₁ →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ] IndMod R L₂ where
  toFun x := ⟨x.1.mapRange φ (map_zero φ)⟩
  map_add' x y := IndMod.ext (Finsupp.ext fun g => map_add φ (x.1 g) (y.1 g))
  map_smul' s x := IndMod.ext <| by
    let mr : (FG2 →₀ L₁) →+ (FG2 →₀ L₂) := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom
    let f : FG2 →₀ L₁ := x.1
    change mr (indSmulFinsupp (unop s) f) = indSmulFinsupp (unop s) (mr f)
    rw [indSmulFinsupp, map_finsuppSum, indSmulFinsupp]
    refine Finsupp.sum_congr fun g r => ?_
    induction f using Finsupp.induction_linear with
    | zero => simp [indActSingle_zero_right]
    | add a b ha hb => simp [indActSingle_add_right, ha, hb]
    | single h u => simp [mr, indActSingle_single]

private lemma indMap_surjective {R L₁ L₂ : Type} [Ring R]
    [AddCommGroup L₁] [Module Rᵐᵒᵖ L₁] [AddCommGroup L₂] [Module Rᵐᵒᵖ L₂]
    {φ : L₁ →ₗ[Rᵐᵒᵖ] L₂} (hφ : Function.Surjective φ) :
    Function.Surjective (indMap (R := R) φ) := by
  rintro ⟨f⟩
  have hlift : ∀ u : L₂, ∃ v : L₁, φ v = u ∧ (u = 0 → v = 0) := fun u => by
    by_cases hu : u = 0
    · exact ⟨0, by rw [hu, map_zero], fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hφ u
      exact ⟨v, hv, fun h0 => absurd h0 hu⟩
  choose σ hσ1 hσ2 using hlift
  refine ⟨⟨f.mapRange σ (hσ2 0 rfl)⟩, IndMod.ext (Finsupp.ext fun g => ?_)⟩
  simpa [indMap] using hσ1 (f g)

private lemma indMap_exact {R L₁ L₂ L₃ : Type} [Ring R]
    [AddCommGroup L₁] [Module Rᵐᵒᵖ L₁]
    [AddCommGroup L₂] [Module Rᵐᵒᵖ L₂]
    [AddCommGroup L₃] [Module Rᵐᵒᵖ L₃]
    {φ : L₁ →ₗ[Rᵐᵒᵖ] L₂} {ψ : L₂ →ₗ[Rᵐᵒᵖ] L₃}
    (hex : Function.Exact φ ψ) :
    Function.Exact (indMap (R := R) φ) (indMap (R := R) ψ) := by
  rintro ⟨f⟩
  constructor
  · intro hf
    have hfg : ∀ g : FG2, ψ (f g) = 0 := fun g => by
      exact congr_arg (fun z : IndMod R L₃ => z.toFinsupp g) hf
    have hlift : ∀ g : FG2, ∃ v : L₁, φ v = f g ∧ (f g = 0 → v = 0) := fun g => by
      by_cases h0 : f g = 0
      · exact ⟨0, by rw [h0, map_zero], fun _ => rfl⟩
      · obtain ⟨v, hv⟩ := (hex (f g)).mp (hfg g)
        exact ⟨v, hv, fun hc => absurd hc h0⟩
    choose v hv1 hv2 using hlift
    let w : FG2 →₀ L₁ := Finsupp.onFinset f.support v (fun g hg =>
      Finsupp.mem_support_iff.mpr fun h0 => hg (hv2 g h0))
    exact ⟨⟨w⟩, IndMod.ext (Finsupp.ext fun g => by simpa [indMap, w] using hv1 g)⟩
  · rintro ⟨⟨w⟩, hw⟩
    refine IndMod.ext (Finsupp.ext fun g => ?_)
    exact (hex (f g)).mpr ⟨w g, by simpa [indMap] using congr_arg (fun z : IndMod R L₂ => z.1 g) hw⟩

private noncomputable def projCoeffFinsupp {R : Type} [Ring R] {k : ℕ}
    (f : FG2 →₀ (Fin k → Rᵐᵒᵖ)) (j : Fin k) : FG2 →₀ R :=
  Finsupp.onFinset f.support (fun g => unop (f g j)) fun g hg =>
    Finsupp.mem_support_iff.mpr fun h0 => hg (by rw [h0]; rfl)

private noncomputable def indFreeEquiv (R : Type) [Ring R] (k : ℕ) :
    IndMod R (Fin k → Rᵐᵒᵖ) ≃ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ]
      (Fin k → (MonoidAlgebra R FG2)ᵐᵒᵖ) where
  toFun x j := op (MonoidAlgebra.ofCoeff (projCoeffFinsupp x.1 j))
  invFun y := ⟨by
    classical
    exact Finsupp.onFinset (Finset.univ.biUnion fun j => (unop (y j)).coeff.support)
      (fun g j => op ((unop (y j)).coeff g)) fun g hg => by
      by_contra hns
      apply hg
      funext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hns
      rw [Finsupp.notMem_support_iff.mp (hns j), op_zero]; rfl⟩
  map_add' _ _ := funext fun _ => unop_injective (coeff_ext fun _ => rfl)
  map_smul' s x := by
    let a : MonoidAlgebra R FG2 := unop s
    let f : FG2 →₀ (Fin k → Rᵐᵒᵖ) := x.1
    funext j
    apply unop_injective
    refine coeff_ext fun g => ?_
    change unop ((indSmulFinsupp a f) g j) =
      (MonoidAlgebra.ofCoeff (projCoeffFinsupp f j) * a).coeff g
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [indSmulFinsupp_zero_left]
    | add a₁ a₂ h₁ h₂ =>
      rw [indSmulFinsupp_add_left, mul_add, coeff_add_eq, Finsupp.add_apply,
        Finsupp.add_apply, Pi.add_apply, unop_add, h₁, h₂]
    | single h r =>
      rw [indSmulFinsupp_single_left, coeff_mul_single_right]
      change unop ((indActSingle h r f) g j) = unop (f (g * h⁻¹) j) * r
      induction f using Finsupp.induction_linear with
      | zero => simp [indActSingle_zero_right]
      | add p q hp hq => simp [indActSingle_add_right, hp, hq, add_mul]
      | single m u =>
        classical
        rw [indActSingle_single, Finsupp.single_apply, Finsupp.single_apply]
        have heq : (m * h = g) ↔ (m = g * h⁻¹) := eq_mul_inv_iff_mul_eq.symm
        by_cases hm : m = g * h⁻¹
        · rw [if_pos (heq.mpr hm), if_pos hm]; rfl
        · rw [if_neg (mt heq.mp hm), if_neg hm]; simp
  left_inv x := IndMod.ext (Finsupp.ext fun _ => funext fun _ => op_unop _)
  right_inv y := funext fun _ => unop_injective (coeff_ext fun _ => by
    dsimp [projCoeffFinsupp]; exact unop_op _)

private lemma indMod_finite_projective {R Q : Type} [Ring R]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    [Module.Finite Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q] :
    Module.Finite (MonoidAlgebra R FG2)ᵐᵒᵖ (IndMod R Q) ∧
      Module.Projective (MonoidAlgebra R FG2)ᵐᵒᵖ (IndMod R Q) := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ Q
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e := indFreeEquiv R k
  let pS : (Fin k → (MonoidAlgebra R FG2)ᵐᵒᵖ) →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ] IndMod R Q :=
    (indMap p).comp e.symm.toLinearMap
  let σS : IndMod R Q →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ] (Fin k → (MonoidAlgebra R FG2)ᵐᵒᵖ) :=
    e.toLinearMap.comp (indMap σ)
  have hsplit : pS.comp σS = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change indMap p (e.symm (e (indMap σ x))) = x
    rw [LinearEquiv.symm_apply_apply]
    refine IndMod.ext (Finsupp.ext fun g => ?_)
    simpa [indMap] using LinearMap.congr_fun hσ (x.1 g)
  have hpS : Function.Surjective pS := fun x => ⟨σS x, LinearMap.congr_fun hsplit x⟩
  exact ⟨Module.Finite.of_surjective pS hpS, Module.Projective.of_split σS pS hsplit⟩

private noncomputable def indResolution {R L : Type} [Ring R]
    [AddCommGroup L] [Module Rᵐᵒᵖ L] (res : FGProjResolution R L) :
    FGProjResolution (MonoidAlgebra R FG2) (IndMod R L) :=
  let _ := res.instAdd; let _ := res.instMod; let _ := res.instFinite; let _ := res.instProj
  { length := res.length
    obj := fun i => IndMod R (res.obj i)
    instFinite := fun i => (indMod_finite_projective (R := R) (Q := res.obj i)).1
    instProj := fun i => (indMod_finite_projective (R := R) (Q := res.obj i)).2
    vanish := fun i hi =>
      let _ : Subsingleton (res.obj i) := res.vanish i hi
      inferInstance
    d := fun i => indMap (res.d i)
    aug := indMap res.aug
    aug_surjective := indMap_surjective res.aug_surjective
    exact_zero := indMap_exact res.exact_zero
    exact_succ := fun i => indMap_exact (res.exact_succ i) }

/-! ## Section 4: Waldhausen's Theorem 19.1(i) for `FreeGroup (Fin 2)` -/

private abbrev FreeVec (R : Type) [Ring R] (n : ℕ) : Type :=
  Fin n → (MonoidAlgebra R FG2)ᵐᵒᵖ

private noncomputable def actG {R : Type} [Ring R] {n : ℕ} (h : FG2)
    (u : FreeVec R n) : FreeVec R n :=
  op (MonoidAlgebra.single h (1 : R)) • u

private noncomputable def actR {R : Type} [Ring R] {n : ℕ} (r : R)
    (u : FreeVec R n) : FreeVec R n :=
  op (MonoidAlgebra.single (1 : FG2) r) • u

private lemma actR_coeff {R : Type} [Ring R] {n : ℕ} (r : R) (u : FreeVec R n)
    (j : Fin n) (g : FG2) :
    (unop (actR r u j)).coeff g = (unop (u j)).coeff g * r := by
  have h := coeff_mul_single_right (unop (u j)) (1 : FG2) r g
  rw [inv_one, mul_one] at h
  exact h

private lemma actG_coeff {R : Type} [Ring R] {n : ℕ} (h : FG2) (u : FreeVec R n)
    (j : Fin n) (g : FG2) :
    (unop (actG h u j)).coeff g = (unop (u j)).coeff (g * h⁻¹) := by
  have h1 := coeff_mul_single_right (unop (u j)) h (1 : R) g
  rw [mul_one] at h1
  exact h1

private lemma actG_one {R : Type} [Ring R] {n : ℕ} (u : FreeVec R n) :
    actG (1 : FG2) u = u := by
  simp [actG, ← MonoidAlgebra.one_def]

private lemma actG_mul {R : Type} [Ring R] {n : ℕ} (h₁ h₂ : FG2) (u : FreeVec R n) :
    actG h₂ (actG h₁ u) = actG (h₁ * h₂) u := by
  simp [actG, smul_smul, ← op_mul, MonoidAlgebra.single_mul_single]

private lemma actG_inj {R : Type} [Ring R] {n : ℕ} (h : FG2) {u : FreeVec R n}
    (hu : actG h u = 0) : u = 0 := by
  have h1 := congr_arg (actG h⁻¹) hu
  rwa [actG_mul, mul_inv_cancel, actG_one, actG, smul_zero] at h1

private lemma actG_actR_comm {R : Type} [Ring R] {n : ℕ} (h : FG2) (r : R) (u : FreeVec R n) :
    actG h (actR r u) = actR r (actG h u) := by
  simp [actG, actR, smul_smul, ← op_mul, MonoidAlgebra.single_mul_single]

private lemma actG_actR_eq_smul {R : Type} [Ring R] {n : ℕ} (h g : FG2) (r : R)
    (u : FreeVec R n) :
    actG (h * g) (actR r u) = op (MonoidAlgebra.single g r) • actG h u := by
  simp [actG, actR, smul_smul, ← op_mul, MonoidAlgebra.single_mul_single]

private structure BddSub (R : Type) [Ring R] (n : ℕ)
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (A : Set FG2) : Type where
  val : FreeVec R n
  mem_K : val ∈ K
  supp : ∀ j g, g ∉ A → (unop (val j)).coeff g = 0

private theorem BddSub.ext {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {A : Set FG2}
    {x y : BddSub R n K A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance instAddBddSub {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {A : Set FG2} :
    AddCommGroup (BddSub R n K A) where
  zero := ⟨0, K.zero_mem, fun _ _ _ => rfl⟩
  add x y := ⟨x.val + y.val, K.add_mem x.mem_K y.mem_K, fun j g hg => by
    change ((unop (x.val j)).coeff g) + ((unop (y.val j)).coeff g) = 0
    rw [x.supp j g hg, y.supp j g hg, add_zero]⟩
  neg x := ⟨-x.val, K.neg_mem x.mem_K, fun j g hg => by
    change -((unop (x.val j)).coeff g) = 0
    rw [x.supp j g hg, neg_zero]⟩
  sub x y := ⟨x.val - y.val, K.sub_mem x.mem_K y.mem_K, fun j g hg => by
    change ((unop (x.val j)).coeff g) - ((unop (y.val j)).coeff g) = 0
    rw [x.supp j g hg, y.supp j g hg, sub_zero]⟩
  nsmul m x := ⟨m • x.val, nsmul_mem x.mem_K m, fun j g hg => by
    change m • ((unop (x.val j)).coeff g) = 0
    rw [x.supp j g hg, smul_zero]⟩
  zsmul m x := ⟨m • x.val, zsmul_mem x.mem_K m, fun j g hg => by
    change m • ((unop (x.val j)).coeff g) = 0
    rw [x.supp j g hg, smul_zero]⟩
  add_assoc a b c := BddSub.ext (add_assoc a.val b.val c.val)
  zero_add a := BddSub.ext (zero_add a.val)
  add_zero a := BddSub.ext (add_zero a.val)
  add_comm a b := BddSub.ext (add_comm a.val b.val)
  neg_add_cancel a := BddSub.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := BddSub.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := BddSub.ext (zero_smul ℕ a.val)
  nsmul_succ m a := BddSub.ext (succ_nsmul a.val m)
  zsmul_zero' a := BddSub.ext (zero_smul ℤ a.val)
  zsmul_succ' m a := BddSub.ext (SubNegMonoid.zsmul_succ' m a.val)
  zsmul_neg' m a := BddSub.ext (SubNegMonoid.zsmul_neg' m a.val)

private noncomputable instance instModBddSub {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {A : Set FG2} :
    Module Rᵐᵒᵖ (BddSub R n K A) where
  smul r x := ⟨actR (unop r) x.val, K.smul_mem _ x.mem_K, fun j g hg => by
    rw [actR_coeff, x.supp j g hg, zero_mul]⟩
  one_smul x := BddSub.ext (by
    change actR (1 : R) x.val = x.val
    simp [actR, ← MonoidAlgebra.one_def])
  mul_smul r s x := BddSub.ext (by
    change actR (unop (r * s)) x.val = actR (unop r) (actR (unop s) x.val)
    rw [unop_mul]
    simp [actR, smul_smul, ← op_mul, MonoidAlgebra.single_mul_single])
  smul_zero r := BddSub.ext (smul_zero _)
  smul_add r x y := BddSub.ext (smul_add _ x.val y.val)
  add_smul r s x := BddSub.ext (by
    change actR (unop r + unop s) x.val = actR (unop r) x.val + actR (unop s) x.val
    simp [actR, MonoidAlgebra.single_add, op_add, add_smul])
  zero_smul x := BddSub.ext (by
    change actR (0 : R) x.val = 0
    simp [actR])

private lemma finite_bddSub {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    {n : ℕ} (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n))
    {A : Set FG2} (T : Finset FG2) (hAT : A ⊆ (T : Set FG2)) :
    Module.Finite Rᵐᵒᵖ (BddSub R n K A) := by
  let φ : BddSub R n K A →ₗ[Rᵐᵒᵖ] (Fin n × T → Rᵐᵒᵖ) :=
    { toFun := fun u p => op ((unop (u.val p.1)).coeff p.2.1)
      map_add' := fun _ _ => funext fun _ => op_add _ _
      map_smul' := fun r u => funext fun p =>
        congr_arg op (actR_coeff (unop r) u.val p.1 p.2.1) }
  have hφ : Function.Injective φ := fun u v huv => BddSub.ext <| funext fun j =>
    unop_injective <| coeff_ext fun g => by
      by_cases hg : g ∈ T
      · exact op_injective (congr_fun huv (j, ⟨g, hg⟩))
      · rw [u.supp j g (fun h => hg (hAT h)), v.supp j g (fun h => hg (hAT h))]
  have hfg : (LinearMap.range φ).FG := IsNoetherian.noetherian (LinearMap.range φ)
  have _ : Module.Finite Rᵐᵒᵖ (LinearMap.range φ) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv (LinearEquiv.ofInjective φ hφ).symm

private def ballSet (r : ℕ) : Set FG2 := { g | wlen g ≤ r }

private def edgeSet (r : ℕ) (i : Fin 2) : Set FG2 :=
  { g | wlen g ≤ r ∧ wlen (g * gen i) ≤ r }

private noncomputable def shiftMap {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} (i : Fin 2) :
    BddSub R n K (edgeSet r i) →ₗ[Rᵐᵒᵖ] BddSub R n K (ballSet r) where
  toFun u := ⟨actG (gen i) u.val, K.smul_mem _ u.mem_K, fun j g hg => by
    rw [actG_coeff]
    refine u.supp j (g * (gen i)⁻¹) fun hm => hg ?_
    have h2 := hm.2
    rwa [inv_mul_cancel_right] at h2⟩
  map_add' u v := BddSub.ext (smul_add _ u.val v.val)
  map_smul' c u := BddSub.ext (actG_actR_comm (gen i) (unop c) u.val)

private noncomputable def inclMap {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} (i : Fin 2) :
    BddSub R n K (edgeSet r i) →ₗ[Rᵐᵒᵖ] BddSub R n K (ballSet r) where
  toFun u := ⟨u.val, u.mem_K, fun j g hg => u.supp j g fun hm => hg hm.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def treeEval {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ}
    (w : FG2 →₀ BddSub R n K (ballSet r)) : FreeVec R n :=
  w.sum fun h u => actG h u.val

private lemma treeEval_zero {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} :
    treeEval (0 : FG2 →₀ BddSub R n K (ballSet r)) = 0 :=
  Finsupp.sum_zero_index

private lemma treeEval_add {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ}
    (w₁ w₂ : FG2 →₀ BddSub R n K (ballSet r)) :
    treeEval (w₁ + w₂) = treeEval w₁ + treeEval w₂ :=
  Finsupp.sum_add_index' (fun _ => smul_zero _)
    (fun _ (a b : BddSub R n K (ballSet r)) => smul_add _ a.val b.val)

private lemma treeEval_single {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ}
    (h : FG2) (u : BddSub R n K (ballSet r)) :
    treeEval (Finsupp.single h u) = actG h u.val :=
  Finsupp.sum_single_index (smul_zero _)

private noncomputable def treeMu {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ) :
    IndMod R (BddSub R n K (ballSet r)) →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ] K where
  toFun x := ⟨treeEval x.toFinsupp,
    Submodule.sum_mem K fun h _ => K.smul_mem _ (x.toFinsupp h).mem_K⟩
  map_add' x y := Subtype.ext (treeEval_add x.toFinsupp y.toFinsupp)
  map_smul' s x := Subtype.ext <| by
    let a : MonoidAlgebra R FG2 := unop s
    let f : FG2 →₀ BddSub R n K (ballSet r) := x.toFinsupp
    change treeEval (indSmulFinsupp a f) = op a • treeEval f
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [indSmulFinsupp_zero_left, treeEval_zero, op_zero, zero_smul]
    | add a₁ a₂ h₁ h₂ =>
      rw [indSmulFinsupp_add_left, treeEval_add, h₁, h₂, op_add, add_smul]
    | single g c =>
      rw [indSmulFinsupp_single_left]
      induction f using Finsupp.induction_linear with
      | zero => rw [indActSingle_zero_right, treeEval_zero, smul_zero]
      | add f₁ f₂ h₁ h₂ =>
        rw [indActSingle_add_right, treeEval_add, h₁, h₂, treeEval_add, smul_add]
      | single h u =>
        rw [indActSingle_single, treeEval_single, treeEval_single]
        exact actG_actR_eq_smul h g c u.val

private noncomputable def delTerm {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} (i : Fin 2)
    (h : FG2) (u : BddSub R n K (edgeSet r i)) :
    FG2 →₀ BddSub R n K (ballSet r) :=
  Finsupp.single h (shiftMap i u) - Finsupp.single (gen i * h) (inclMap i u)

private lemma delTerm_zero {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} (i : Fin 2) (h : FG2) :
    delTerm (K := K) (r := r) i h 0 = 0 := by
  rw [delTerm, map_zero, map_zero, Finsupp.single_zero, Finsupp.single_zero, sub_self]

private lemma delTerm_add {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ} (i : Fin 2) (h : FG2)
    (a b : BddSub R n K (edgeSet r i)) :
    delTerm i h (a + b) = delTerm i h a + delTerm i h b := by
  simp only [delTerm, map_add, Finsupp.single_add]; abel

private noncomputable def treeDelComp {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ) (i : Fin 2) :
    IndMod R (BddSub R n K (edgeSet r i)) →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ]
      IndMod R (BddSub R n K (ballSet r)) where
  toFun x := ⟨x.toFinsupp.sum (delTerm i)⟩
  map_add' x y := IndMod.ext <| Finsupp.sum_add_index' (delTerm_zero i) (delTerm_add i)
  map_smul' s x := IndMod.ext <| by
    let a : MonoidAlgebra R FG2 := unop s
    let f : FG2 →₀ BddSub R n K (edgeSet r i) := x.toFinsupp
    change (indSmulFinsupp a f).sum (delTerm i) = indSmulFinsupp a (f.sum (delTerm i))
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [indSmulFinsupp_zero_left, indSmulFinsupp_zero_left]
      exact Finsupp.sum_zero_index
    | add a₁ a₂ h₁ h₂ =>
      rw [indSmulFinsupp_add_left, Finsupp.sum_add_index' (delTerm_zero i) (delTerm_add i),
        h₁, h₂, indSmulFinsupp_add_left]
    | single g c =>
      rw [indSmulFinsupp_single_left, indSmulFinsupp_single_left]
      induction f using Finsupp.induction_linear with
      | zero => rw [indActSingle_zero_right, Finsupp.sum_zero_index, indActSingle_zero_right]
      | add f₁ f₂ h₁ h₂ =>
        rw [indActSingle_add_right, Finsupp.sum_add_index' (delTerm_zero i) (delTerm_add i),
          h₁, h₂, Finsupp.sum_add_index' (delTerm_zero i) (delTerm_add i),
          indActSingle_add_right]
      | single h u =>
        rw [indActSingle_single, Finsupp.sum_single_index (delTerm_zero i _),
          Finsupp.sum_single_index (delTerm_zero i _)]
        simp only [delTerm, indActSingle_sub_right, indActSingle_single, map_smul, mul_assoc]

private noncomputable def treeDel {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ) :
    IndMod R (BddSub R n K (edgeSet r 0)) × IndMod R (BddSub R n K (edgeSet r 1))
      →ₗ[(MonoidAlgebra R FG2)ᵐᵒᵖ] IndMod R (BddSub R n K (ballSet r)) :=
  (treeDelComp K r 0).coprod (treeDelComp K r 1)

private lemma delTerm_coeff {R : Type} [Ring R] {n : ℕ}
    {K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)} {r : ℕ}
    (i : Fin 2) (h k : FG2) (u : BddSub R n K (edgeSet r i)) :
    (delTerm i h u k).val =
      (if h = k then actG (gen i) u.val else 0) -
      (if h = (gen i)⁻¹ * k then u.val else 0) := by
  classical
  change (Finsupp.single h (shiftMap i u) k).val -
    (Finsupp.single (gen i * h) (inclMap i u) k).val = _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  have heq : (gen i * h = k) ↔ (h = (gen i)⁻¹ * k) := eq_inv_mul_iff_mul_eq.symm
  congr 1
  · by_cases hh : h = k
    · rw [if_pos hh, if_pos hh]; rfl
    · rw [if_neg hh, if_neg hh]; rfl
  · by_cases hh : h = (gen i)⁻¹ * k
    · rw [if_pos (heq.mpr hh), if_pos hh]; rfl
    · rw [if_neg (mt heq.mp hh), if_neg hh]; rfl

private lemma treeDelComp_coeff {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ)
    (i : Fin 2) (f : FG2 →₀ BddSub R n K (edgeSet r i)) (k : FG2) :
    ((f.sum (delTerm i)) k).val =
      actG (gen i) (f k).val - (f ((gen i)⁻¹ * k)).val := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    change (0 : FreeVec R n) = actG (gen i) 0 - 0
    rw [actG, smul_zero, sub_zero]
  | add p q hp hq =>
    rw [Finsupp.sum_add_index' (delTerm_zero i) (delTerm_add i)]
    change ((p.sum (delTerm i)) k).val + ((q.sum (delTerm i)) k).val =
      actG (gen i) ((p k).val + (q k).val) -
        ((p ((gen i)⁻¹ * k)).val + (q ((gen i)⁻¹ * k)).val)
    rw [hp, hq, show actG (gen i) ((p k).val + (q k).val) =
      actG (gen i) (p k).val + actG (gen i) (q k).val from smul_add _ _ _]
    change (actG (gen i) (p k).val - (p ((gen i)⁻¹ * k)).val) +
        (actG (gen i) (q k).val - (q ((gen i)⁻¹ * k)).val) =
      (actG (gen i) (p k).val + actG (gen i) (q k).val) -
        ((p ((gen i)⁻¹ * k)).val + (q ((gen i)⁻¹ * k)).val)
    abel
  | single h u =>
    rw [Finsupp.sum_single_index (delTerm_zero i h), delTerm_coeff,
      Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    · by_cases hh : h = k
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh]; exact (smul_zero _).symm
    · by_cases hh : h = (gen i)⁻¹ * k
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh]; rfl

private lemma treeDel_coeff {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ)
    (b₀ : IndMod R (BddSub R n K (edgeSet r 0)))
    (b₁ : IndMod R (BddSub R n K (edgeSet r 1))) (k : FG2) :
    ((treeDel K r (b₀, b₁)).toFinsupp k).val =
      (actG (gen 0) (b₀.toFinsupp k).val - (b₀.toFinsupp ((gen 0)⁻¹ * k)).val) +
      (actG (gen 1) (b₁.toFinsupp k).val - (b₁.toFinsupp ((gen 1)⁻¹ * k)).val) :=
  congr_arg₂ (· + ·) (treeDelComp_coeff K r 0 b₀.toFinsupp k)
    (treeDelComp_coeff K r 1 b₁.toFinsupp k)

private lemma treeDel_injective {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ) :
    Function.Injective (treeDel K r) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨b₀, b₁⟩ hzero
  by_contra hne
  let U : Finset FG2 := b₀.1.support ∪ b₁.1.support
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    have h0 : b₀.1.support = ∅ := (Finset.union_eq_empty.mp hemp).1
    have h1 : b₁.1.support = ∅ := (Finset.union_eq_empty.mp hemp).2
    exact Prod.ext (IndMod.ext (Finsupp.support_eq_empty.mp h0))
      (IndMod.ext (Finsupp.support_eq_empty.mp h1))
  let m : ℕ := U.sup' hUne wlen
  have hvan0 : ∀ g, m < wlen g → b₀.1 g = 0 := fun g hg => by
    by_contra hnz
    have hle : wlen g ≤ m :=
      Finset.le_sup' wlen (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hnz))
    omega
  have hvan1 : ∀ g, m < wlen g → b₁.1 g = 0 := fun g hg => by
    by_contra hnz
    have hle : wlen g ≤ m :=
      Finset.le_sup' wlen (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hnz))
    omega
  have hhead_gen : ∀ (i : Fin 2) (h : FG2), h.toWord.head? ≠ some (i, false) →
      (gen i * h).toWord.head? = some (i, true) := by
    intro i h hhd
    have htw : (gen i * h).toWord = [(i, true)] ++ h.toWord := by
      refine toWord_mul_eq_append fun p hp q hq ⟨h1, h2⟩ => hhd ?_
      have hpe : p = (i, true) := Option.some.inj (Option.mem_def.mp hp).symm
      rw [Option.mem_def.mp hq]
      rcases q with ⟨qi, qb⟩
      rw [hpe] at h1 h2
      dsimp only at h1 h2
      rw [← h1, ← h2]; rfl
    simp [htw]
  have hcaseA0 : ∀ h, wlen h = m → h.toWord.head? ≠ some (0, false) → b₀.1 h = 0 := by
    intro h hhm hhd
    let k := gen 0 * h
    have hwk : wlen k = m + 1 :=
      hhm ▸ wlen_genPow_mul_of_head_ne (w := h) (i := 0) (b := true) (by simpa using hhd)
    have hwk1 : wlen ((gen 1)⁻¹ * k) = m + 2 := by
      have h1 := wlen_genPow_mul_of_head_ne (w := k) (i := 1) (b := false)
        (by rw [hhead_gen 0 h hhd]; simp)
      change wlen ((gen 1)⁻¹ * k) = wlen k + 1 at h1
      omega
    have heq := treeDel_coeff K r b₀ b₁ k
    rw [hzero, hvan0 k (by omega), hvan1 k (by omega),
      hvan1 ((gen 1)⁻¹ * k) (by omega), inv_mul_cancel_left] at heq
    change (0 : FreeVec R n) = (actG (gen 0) 0 - (b₀.1 h).val) + (actG (gen 1) 0 - 0) at heq
    simp only [actG, smul_zero, sub_zero, zero_sub, add_zero, zero_eq_neg] at heq
    exact BddSub.ext heq
  have hcaseA1 : ∀ h, wlen h = m → h.toWord.head? ≠ some (1, false) → b₁.1 h = 0 := by
    intro h hhm hhd
    let k := gen 1 * h
    have hwk : wlen k = m + 1 :=
      hhm ▸ wlen_genPow_mul_of_head_ne (w := h) (i := 1) (b := true) (by simpa using hhd)
    have hwk0 : wlen ((gen 0)⁻¹ * k) = m + 2 := by
      have h1 := wlen_genPow_mul_of_head_ne (w := k) (i := 0) (b := false)
        (by rw [hhead_gen 1 h hhd]; simp)
      change wlen ((gen 0)⁻¹ * k) = wlen k + 1 at h1
      omega
    have heq := treeDel_coeff K r b₀ b₁ k
    rw [hzero, hvan0 k (by omega), hvan1 k (by omega),
      hvan0 ((gen 0)⁻¹ * k) (by omega), inv_mul_cancel_left] at heq
    change (0 : FreeVec R n) = (actG (gen 0) 0 - 0) + (actG (gen 1) 0 - (b₁.1 h).val) at heq
    simp only [actG, smul_zero, sub_zero, zero_sub, zero_add, zero_eq_neg] at heq
    exact BddSub.ext heq
  obtain ⟨h₀, hh₀U, hh₀m'⟩ := Finset.exists_mem_eq_sup' hUne wlen
  have hh₀m : wlen h₀ = m := hh₀m'.symm
  have hb0z : b₀.1 h₀ = 0 := by
    by_cases hhd : h₀.toWord.head? = some (0, false)
    · have hb1z : b₁.1 h₀ = 0 := hcaseA1 h₀ hh₀m (by rw [hhd]; simp)
      have hw0 : wlen ((gen 0)⁻¹ * h₀) = m + 1 :=
        by
        have h1 := wlen_genPow_mul_of_head_ne (w := h₀) (i := 0) (b := false) (by rw [hhd]; simp)
        change wlen ((gen 0)⁻¹ * h₀) = wlen h₀ + 1 at h1; omega
      have hw1 : wlen ((gen 1)⁻¹ * h₀) = m + 1 :=
        by
        have h1 := wlen_genPow_mul_of_head_ne (w := h₀) (i := 1) (b := false) (by rw [hhd]; simp)
        change wlen ((gen 1)⁻¹ * h₀) = wlen h₀ + 1 at h1; omega
      have heq := treeDel_coeff K r b₀ b₁ h₀
      rw [hzero, hb1z, hvan0 ((gen 0)⁻¹ * h₀) (by omega),
        hvan1 ((gen 1)⁻¹ * h₀) (by omega)] at heq
      change (0 : FreeVec R n) = (actG (gen 0) (b₀.1 h₀).val - 0) + (actG (gen 1) 0 - 0) at heq
      simp only [actG, smul_zero, sub_zero, add_zero] at heq
      exact BddSub.ext (actG_inj (gen 0) heq.symm)
    · exact hcaseA0 h₀ hh₀m hhd
  have hb1z : b₁.1 h₀ = 0 := by
    by_cases hhd : h₀.toWord.head? = some (1, false)
    · have hw0 : wlen ((gen 0)⁻¹ * h₀) = m + 1 :=
        by
        have h1 := wlen_genPow_mul_of_head_ne (w := h₀) (i := 0) (b := false) (by rw [hhd]; simp)
        change wlen ((gen 0)⁻¹ * h₀) = wlen h₀ + 1 at h1; omega
      have hw1 : wlen ((gen 1)⁻¹ * h₀) = m + 1 :=
        by
        have h1 := wlen_genPow_mul_of_head_ne (w := h₀) (i := 1) (b := false) (by rw [hhd]; simp)
        change wlen ((gen 1)⁻¹ * h₀) = wlen h₀ + 1 at h1; omega
      have heq := treeDel_coeff K r b₀ b₁ h₀
      rw [hzero, hb0z, hvan0 ((gen 0)⁻¹ * h₀) (by omega),
        hvan1 ((gen 1)⁻¹ * h₀) (by omega)] at heq
      change (0 : FreeVec R n) = (actG (gen 0) 0 - 0) + (actG (gen 1) (b₁.1 h₀).val - 0) at heq
      simp only [actG, smul_zero, sub_zero, zero_add] at heq
      exact BddSub.ext (actG_inj (gen 1) heq.symm)
    · exact hcaseA1 h₀ hh₀m hhd
  rcases Finset.mem_union.mp hh₀U with h0 | h1
  · exact Finsupp.mem_support_iff.mp h0 hb0z
  · exact Finsupp.mem_support_iff.mp h1 hb1z

private lemma treeMu_comp_treeDel {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ)
    (y : IndMod R (BddSub R n K (edgeSet r 0)) × IndMod R (BddSub R n K (edgeSet r 1))) :
    treeMu K r (treeDel K r y) = 0 := by
  have hc : ∀ (i : Fin 2) (f : FG2 →₀ BddSub R n K (edgeSet r i)),
      treeMu K r (treeDelComp K r i ⟨f⟩) = 0 := by
    intro i f
    induction f using Finsupp.induction_linear with
    | zero => exact map_zero (treeMu K r)
    | add a b ha hb =>
      change treeMu K r (treeDelComp K r i (⟨a⟩ + ⟨b⟩)) = 0
      rw [map_add, map_add, ha, hb, add_zero]
    | single h u =>
      apply Subtype.ext
      have hsub : ∀ p q : FG2 →₀ BddSub R n K (ballSet r),
          treeEval (p - q) = treeEval p - treeEval q := fun p q => by
        have h1 := treeEval_add (p - q) q
        rw [sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      have hsg : (treeDelComp K r i ⟨Finsupp.single h u⟩).toFinsupp = delTerm i h u :=
        Finsupp.sum_single_index (delTerm_zero i h)
      change treeEval (treeDelComp K r i ⟨Finsupp.single h u⟩).toFinsupp = 0
      rw [hsg, delTerm, hsub, treeEval_single, treeEval_single]
      change actG h (actG (gen i) u.val) - actG (gen i * h) u.val = 0
      rw [actG_mul, sub_self]
  change treeMu K r (treeDelComp K r 0 y.1 + treeDelComp K r 1 y.2) = 0
  rw [map_add, hc 0 y.1.1, hc 1 y.2.1, add_zero]

private lemma treeDel_single_mem {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ)
    (i : Fin 2) (h : FG2) (u : BddSub R n K (edgeSet r i)) :
    IndMod.ofFinsupp
      (Finsupp.single h (shiftMap i u) - Finsupp.single (gen i * h) (inclMap i u)) ∈
        Set.range (treeDel K r) := by
  fin_cases i
  · refine ⟨(⟨Finsupp.single h u⟩, 0), ?_⟩
    change treeDelComp K r 0 ⟨Finsupp.single h u⟩ + treeDelComp K r 1 0 = _
    rw [map_zero, add_zero]
    exact IndMod.ext (Finsupp.sum_single_index (delTerm_zero 0 h))
  · refine ⟨(0, ⟨Finsupp.single h u⟩), ?_⟩
    change treeDelComp K r 0 0 + treeDelComp K r 1 ⟨Finsupp.single h u⟩ = _
    rw [map_zero, zero_add]
    exact IndMod.ext (Finsupp.sum_single_index (delTerm_zero 1 h))

private lemma treeDel_exact {R : Type} [Ring R] {n : ℕ}
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (r : ℕ) :
    Function.Exact (treeDel K r) (treeMu K r) := by
  have hstep : ∀ (M cnt : ℕ) (x : IndMod R (BddSub R n K (ballSet r))),
      (∀ h ∈ x.toFinsupp.support, wlen h ≤ M) →
      (x.toFinsupp.support.filter fun h => wlen h = M).card = cnt →
      treeMu K r x = 0 → x ∈ Set.range (treeDel K r) := by
    intro M
    induction M with
    | zero =>
      intro _ x hle _ hmux
      have hx0 : x = 0 := IndMod.ext <| Finsupp.ext fun h => by
        by_cases hh : h ∈ x.1.support
        · have hh1 : h = 1 := wlen_eq_zero_iff.mp (Nat.le_zero.mp (hle h hh))
          subst hh1
          have hsub : x.1.support = {1} := Finset.Subset.antisymm
            (fun g hg => Finset.mem_singleton.mpr
              (wlen_eq_zero_iff.mp (Nat.le_zero.mp (hle g hg))))
            (Finset.singleton_subset_iff.mpr hh)
          have hval : (treeMu K r x).1 = actG 1 (x.1 1).val := by
            change (x.1.support.sum fun g => actG g (x.1 g).val) = _
            rw [hsub, Finset.sum_singleton]
          rw [hmux, actG_one] at hval
          exact BddSub.ext hval.symm
        · exact Finsupp.notMem_support_iff.mp hh
      exact ⟨0, by rw [hx0, map_zero]⟩
    | succ M ihM =>
      intro cnt
      induction cnt with
      | zero =>
        intro x hle hcnt hmux
        refine ihM _ x (fun h hh => ?_) rfl hmux
        have h1 := hle h hh
        have h2 : wlen h ≠ M + 1 := fun heq => by
          have hm : h ∈ x.1.support.filter (fun g => wlen g = M + 1) :=
            Finset.mem_filter.mpr ⟨hh, heq⟩
          rw [Finset.card_eq_zero.mp hcnt] at hm
          exact Finset.notMem_empty h hm
        omega
      | succ cnt ihC =>
        intro x hle hcnt hmux
        obtain ⟨h₀, hh₀f⟩ :=
          Finset.card_pos.mp (hcnt ▸ Nat.succ_pos cnt :
            0 < (x.1.support.filter fun h => wlen h = M + 1).card)
        obtain ⟨hh₀s, hh₀len⟩ := Finset.mem_filter.mp hh₀f
        cases htw0 : h₀.toWord with
        | nil => simp [wlen, htw0] at hh₀len
        | cons p rest =>
          rcases p with ⟨i, nb⟩
          let b : Bool := !nb
          have hhead : h₀.toWord.head? = some (i, !b) := by simp [htw0, b]
          let h₁ : FG2 := genPow i b * h₀
          have hh₁len : wlen h₁ = M := by
            have hrest_red : FreeGroup.IsReduced rest :=
              isReduced_of_cons (htw0 ▸ FreeGroup.isReduced_toWord)
            have hh₀eq : h₀ = genPow i nb * FreeGroup.mk rest := by
              calc h₀ = FreeGroup.mk h₀.toWord := FreeGroup.mk_toWord.symm
                _ = FreeGroup.mk ([(i, nb)] ++ rest) := congr_arg FreeGroup.mk htw0
                _ = genPow i nb * FreeGroup.mk rest := FreeGroup.mul_mk.symm
            have hh₁eq : h₁ = FreeGroup.mk rest := by
              simp only [h₁, hh₀eq, ← mul_assoc, b, ← genPow_inv, inv_mul_cancel, one_mul]
            have htw1 : h₁.toWord = rest := by
              rw [hh₁eq, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hrest_red]
            have hrl : rest.length + 1 = M + 1 := by simpa [wlen, htw0] using hh₀len
            rw [wlen, htw1]; omega
          let u₀ := x.1 h₀
          have hsep : ∀ j g, r < wlen (g * h₁⁻¹) → (unop (actG h₀ u₀.val j)).coeff g = 0 := by
            intro j g hgt
            by_cases hg0 : r < wlen (g * h₀⁻¹)
            · rw [actG_coeff]
              exact u₀.supp j (g * h₀⁻¹) (not_le_of_gt hg0)
            · have hg0' : wlen (g * h₀⁻¹) ≤ r := not_lt.mp hg0
              have hsum0 : x.1.support.sum (fun h => actG h (x.1 h).val) = 0 :=
                congr_arg Subtype.val hmux
              rw [← Finset.add_sum_erase _ _ hh₀s] at hsum0
              rw [eq_neg_of_add_eq_zero_left hsum0]
              have hunop_sum : ∀ (S : Finset FG2) (F : FG2 → (MonoidAlgebra R FG2)ᵐᵒᵖ),
                  unop (∑ a ∈ S, F a) = ∑ a ∈ S, unop (F a) :=
                fun S F => map_sum opAddEquiv.symm F S
              simp only [Pi.neg_apply, unop_neg, coeff_neg_eq, Finsupp.neg_apply, neg_eq_zero,
                Finset.sum_apply, hunop_sum, coeff_finset_sum]
              refine Finset.sum_eq_zero fun h hh => ?_
              have hside : (h * h₀⁻¹).toWord.getLast? = some (i, b) :=
                getLast_mul_inv_of_wlen_le (Finset.mem_erase.mp hh).1
                  (hh₀len ▸ hle h (Finset.mem_of_mem_erase hh)) hhead
              rw [actG_coeff]
              exact (x.1 h).supp j (g * h⁻¹) fun hgh =>
                not_le_of_gt hgt (tree_ball_sep hside hg0' hgh)
          have hex_z : ∃ (w : BddSub R n K (ballSet r))
              (z : IndMod R (BddSub R n K (ballSet r))),
              z ∈ Set.range (treeDel K r) ∧
              z.1 = Finsupp.single h₀ u₀ - Finsupp.single h₁ w := by
            cases hb : b with
            | true =>
              have hh₁eq : h₁ = gen i * h₀ := by simp [h₁, hb, genPow_true]
              let v : BddSub R n K (edgeSet r i) :=
                ⟨actG (gen i)⁻¹ u₀.val, K.smul_mem _ u₀.mem_K, fun j g hnot => by
                  by_cases h1 : wlen g ≤ r
                  · have h2 : ¬ wlen (g * gen i) ≤ r := fun hc => hnot ⟨h1, hc⟩
                    rw [actG_coeff, inv_inv]
                    exact u₀.supp j (g * gen i) h2
                  · have hrew : (unop (actG (gen i)⁻¹ u₀.val j)).coeff g =
                        (unop (actG h₀ u₀.val j)).coeff (g * h₁) := by
                      simp [hh₁eq, actG_coeff, mul_assoc]
                    rw [hrew]
                    refine hsep j (g * h₁) ?_
                    rw [mul_inv_cancel_right]
                    exact lt_of_not_ge h1⟩
              have hsv : shiftMap i v = u₀ := BddSub.ext <| by
                change actG (gen i) (actG (gen i)⁻¹ u₀.val) = u₀.val
                rw [actG_mul, inv_mul_cancel, actG_one]
              refine ⟨inclMap i v,
                ⟨Finsupp.single h₀ (shiftMap i v) - Finsupp.single (gen i * h₀) (inclMap i v)⟩,
                treeDel_single_mem K r i h₀ v, ?_⟩
              rw [hsv, hh₁eq]
            | false =>
              have hh₀eq : h₀ = gen i * h₁ := by simp [h₁, hb, genPow_false]
              let v : BddSub R n K (edgeSet r i) :=
                ⟨u₀.val, u₀.mem_K, fun j g hnot => by
                  by_cases h1 : wlen g ≤ r
                  · have h2 : r < wlen (g * gen i) :=
                      lt_of_not_ge fun hc => hnot ⟨h1, hc⟩
                    have hrew : (unop (u₀.val j)).coeff g =
                        (unop (actG h₀ u₀.val j)).coeff (g * h₀) := by
                      rw [actG_coeff, mul_inv_cancel_right]
                    rw [hrew]
                    refine hsep j (g * h₀) ?_
                    rwa [hh₀eq, mul_assoc, mul_inv_cancel_right]
                  · exact u₀.supp j g h1⟩
              obtain ⟨y, hy⟩ := treeDel_single_mem K r i h₁ v
              refine ⟨shiftMap i v,
                -⟨Finsupp.single h₁ (shiftMap i v) - Finsupp.single (gen i * h₁) (inclMap i v)⟩,
                ⟨-y, by rw [map_neg, hy]⟩, ?_⟩
              change -(Finsupp.single h₁ (shiftMap i v) -
                Finsupp.single (gen i * h₁) (inclMap i v)) = _
              rw [neg_sub, hh₀eq]
              rfl
          obtain ⟨w, z, ⟨yz, hyz⟩, hz_eq⟩ := hex_z
          let x' : IndMod R (BddSub R n K (ballSet r)) := x - z
          have hx'val : ∀ g, x'.toFinsupp g =
              x.toFinsupp g - (Finsupp.single h₀ u₀ g - Finsupp.single h₁ w g) := fun g => by
            change x.toFinsupp g - z.toFinsupp g = _
            rw [hz_eq]; rfl
          have hx'supp : x'.1.support ⊆ insert h₁ (x.1.support.erase h₀) := by
            intro g hg
            have hnz : x'.1 g ≠ 0 := Finsupp.mem_support_iff.mp hg
            by_cases hg1 : g = h₁
            · subst hg1; exact Finset.mem_insert_self _ _
            · have hg0 : g ≠ h₀ := fun heq => by
                subst heq
                apply hnz
                rw [hx'val, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg1,
                  sub_zero, sub_self]
              refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hg0,
                Finsupp.mem_support_iff.mpr fun h0 => hnz ?_⟩)
              rw [hx'val, h0, Finsupp.single_eq_of_ne hg0,
                Finsupp.single_eq_of_ne hg1, sub_zero, sub_zero]
          have hx'le : ∀ g ∈ x'.1.support, wlen g ≤ M + 1 := fun g hg => by
            rcases Finset.mem_insert.mp (hx'supp hg) with rfl | hge
            · omega
            · exact hle g (Finset.mem_of_mem_erase hge)
          have hfilt : (x'.1.support.filter fun g => wlen g = M + 1) =
              (x.1.support.filter fun g => wlen g = M + 1).erase h₀ := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hgs, hgw⟩
              rcases Finset.mem_insert.mp (hx'supp hgs) with rfl | hge
              · omega
              · exact ⟨(Finset.mem_erase.mp hge).1, Finset.mem_of_mem_erase hge, hgw⟩
            · rintro ⟨hne0, hgs, hgw⟩
              refine ⟨Finsupp.mem_support_iff.mpr ?_, hgw⟩
              have hne1 : g ≠ h₁ := fun heq => by subst heq; omega
              rw [hx'val, Finsupp.single_eq_of_ne hne0,
                Finsupp.single_eq_of_ne hne1, sub_zero, sub_zero]
              exact Finsupp.mem_support_iff.mp hgs
          have hx'cnt : (x'.1.support.filter fun g => wlen g = M + 1).card = cnt := by
            rw [hfilt, Finset.card_erase_of_mem hh₀f, hcnt, Nat.succ_sub_one]
          have hx'mu : treeMu K r x' = 0 := by
            change treeMu K r (x - z) = 0
            rw [map_sub, hmux, ← hyz, treeMu_comp_treeDel, sub_zero]
          obtain ⟨y', hy'⟩ := ihC x' hx'le hx'cnt hx'mu
          exact ⟨y' + yz, by rw [map_add, hy', hyz]; exact sub_add_cancel x z⟩
  exact fun x =>
    ⟨fun hx => hstep (x.1.support.sup wlen) _ x
        (fun _ hh => Finset.le_sup (f := wlen) hh) rfl hx,
      fun ⟨y, hy⟩ => hy ▸ treeMu_comp_treeDel K r y⟩

private lemma kernel_resolution_over_freeGroup {R : Type} [Ring R]
    (hR : IsRegularNoetherianRing R) (n : ℕ)
    (K : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n)) (hK : K.FG) :
    Nonempty (FGProjResolution (MonoidAlgebra R FG2) K) := by
  have _ : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_mop_of_isRegularNoetherian hR
  obtain ⟨gens, hgens⟩ := hK
  let allSupp : Finset FG2 :=
    gens.biUnion fun u => Finset.univ.biUnion fun j => (unop (u j)).coeff.support
  let r : ℕ := allSupp.sup wlen
  have _ : Module.Finite Rᵐᵒᵖ (BddSub R n K (ballSet r)) :=
    finite_bddSub K (ballFinset r) fun _ hg => mem_ballFinset_of_wlen_le hg
  have _ : ∀ i, Module.Finite Rᵐᵒᵖ (BddSub R n K (edgeSet r i)) := fun _ =>
    finite_bddSub K (ballFinset r) fun _ hg => mem_ballFinset_of_wlen_le hg.1
  obtain ⟨resL₀⟩ := hR.1 (BddSub R n K (ballSet r))
    (hR.2 (BddSub R n K (ballSet r)) inferInstance)
  obtain ⟨resL₁0⟩ := hR.1 (BddSub R n K (edgeSet r 0))
    (hR.2 (BddSub R n K (edgeSet r 0)) inferInstance)
  obtain ⟨resL₁1⟩ := hR.1 (BddSub R n K (edgeSet r 1))
    (hR.2 (BddSub R n K (edgeSet r 1)) inferInstance)
  have hmu_surj : Function.Surjective (treeMu K r) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨u, hu⟩ _
    let S' : Submodule (MonoidAlgebra R FG2)ᵐᵒᵖ (FreeVec R n) :=
      (LinearMap.range (treeMu K r)).map K.subtype
    have hKS : K ≤ S' := by
      rw [← hgens, Submodule.span_le]
      intro v hv
      have hvK : v ∈ K := hgens ▸ Submodule.subset_span hv
      let vB : BddSub R n K (ballSet r) := ⟨v, hvK, fun j g hg => by
        by_contra hnz
        refine hg (Finset.le_sup (f := wlen) ?_)
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hnz⟩⟩⟩
      refine ⟨⟨v, hvK⟩, ⟨⟨Finsupp.single 1 vB⟩, Subtype.ext ?_⟩, rfl⟩
      change treeEval (Finsupp.single (1 : FG2) vB) = v
      rw [treeEval_single, actG_one]
    obtain ⟨⟨_, _⟩, hwm, hweq⟩ := hKS hu
    cases hweq
    exact hwm
  exact mapping_cone_resolution (treeDel K r) (treeMu K r)
    (treeDel_injective K r) hmu_surj (treeDel_exact K r)
    (fgProjResolutionProd (indResolution resL₁0) (indResolution resL₁1))
    (indResolution resL₀)

private theorem isRegularCoherentGroup_freeGroup : IsRegularCoherentGroup FG2 := by
  intro R _ hR M _ _ hfp
  let S := MonoidAlgebra R FG2
  obtain ⟨n, K, e, hKfg⟩ := Module.FinitePresentation.exists_fin Sᵐᵒᵖ M
  obtain ⟨resK⟩ := kernel_resolution_over_freeGroup hR n K hKfg
  obtain ⟨resQ⟩ := mapping_cone_resolution K.subtype K.mkQ
    Subtype.val_injective K.mkQ_surjective
    (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
    resK (fgProjResolutionOfProj (Fin n → Sᵐᵒᵖ))
  exact ⟨fgProjResolutionOfEquiv resQ e.symm⟩

/-! ## Section 5: Stallings kernel and finite presentation over `ℚ[FG2 × FG2]` -/

private lemma isRegularNoetherianRing_rat : IsRegularNoetherianRing ℚ :=
  ⟨fun M _ _ _ => ⟨fgProjResolutionOfProj M⟩,
    fun M _ _ _ => Module.finitePresentation_of_finite ℚᵐᵒᵖ M⟩

private abbrev GG : Type := FG2 × FG2

private abbrev SQ : Type := MonoidAlgebra ℚ GG

private abbrev LZ : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

private noncomputable def psiF : FG2 →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

private noncomputable def phiG : GG →* Multiplicative ℤ where
  toFun p := psiF p.1 * psiF p.2
  map_one' := by simp
  map_mul' p q := by
    change psiF (p.1 * q.1) * psiF (p.2 * q.2) = (psiF p.1 * psiF p.2) * (psiF q.1 * psiF q.2)
    rw [map_mul, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm (psiF q.1) (psiF p.2), mul_assoc]

private lemma ofAdd_one_zpow (k : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
  apply Multiplicative.toAdd.injective
  simp

private def aGen (i : Fin 2) : GG := (gen i, 1)

private def bGen (j : Fin 2) : GG := (1, gen j)

private lemma phiG_aGen (i : Fin 2) : phiG (aGen i) = Multiplicative.ofAdd 1 := by
  simp [phiG, aGen, psiF, gen]

private lemma phiG_bGen (j : Fin 2) : phiG (bGen j) = Multiplicative.ofAdd 1 := by
  simp [phiG, bGen, psiF, gen]

private lemma phiG_bGen_zpow (k : ℤ) : phiG (bGen 0 ^ k) = Multiplicative.ofAdd k := by
  rw [map_zpow, phiG_bGen, ofAdd_one_zpow]

private def sGen : Fin 3 → GG
  | 0 => (gen 0, (gen 0)⁻¹)
  | 1 => (gen 1, (gen 0)⁻¹)
  | 2 => (1, gen 1 * (gen 0)⁻¹)

private lemma closure_sGen_eq_ker :
    Subgroup.closure (Set.range sGen) = phiG.ker := by
  let H := Subgroup.closure (Set.range sGen)
  have hs : ∀ k : Fin 3, sGen k ∈ H := fun k => Subgroup.subset_closure ⟨k, rfl⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [MonoidHom.mem_ker, phiG, sGen, psiF, gen]
  · have hleft : ∀ u : FG2, (u, (gen 0) ^ (-(Multiplicative.toAdd (psiF u)))) ∈ H := by
      let fL : FG2 →* GG :=
        { toFun := fun u => (u, (gen 0) ^ (-(Multiplicative.toAdd (psiF u))))
          map_one' := by simp
          map_mul' := fun u v => Prod.ext rfl <| by
            change (gen 0) ^ (-(Multiplicative.toAdd (psiF (u * v)))) =
              (gen 0) ^ (-(Multiplicative.toAdd (psiF u))) *
                (gen 0) ^ (-(Multiplicative.toAdd (psiF v)))
            have he : -(Multiplicative.toAdd (psiF (u * v))) =
                -(Multiplicative.toAdd (psiF u)) + -(Multiplicative.toAdd (psiF v)) := by
              simp only [map_mul, toAdd_mul]; omega
            rw [he, zpow_add] }
      have hle : (⊤ : Subgroup FG2) ≤ H.comap fL := by
        rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · have he : Multiplicative.toAdd (psiF (gen 0)) = 1 := by simp [psiF, gen]
          change (gen 0, (gen 0) ^ (-(Multiplicative.toAdd (psiF (gen 0))))) ∈ H
          rw [he, zpow_neg_one]; exact hs 0
        · have he : Multiplicative.toAdd (psiF (gen 1)) = 1 := by simp [psiF, gen]
          change (gen 1, (gen 0) ^ (-(Multiplicative.toAdd (psiF (gen 1))))) ∈ H
          rw [he, zpow_neg_one]; exact hs 1
      exact fun u => hle (Subgroup.mem_top u)
    have hs0_pow : ∀ k : ℤ, ((gen 0) ^ k, (gen 0) ^ (-k)) ∈ H := by
      intro k
      have h1 : (sGen 0) ^ k ∈ H := H.zpow_mem (hs 0) k
      have heq : (sGen 0) ^ k = ((gen 0) ^ k, (gen 0) ^ (-k)) :=
        Prod.ext rfl (by simp [sGen])
      rwa [heq] at h1
    have hconj : ∀ (k : ℤ) (w : FG2), (1, w) ∈ H →
        (1, (gen 0) ^ k * w * (gen 0) ^ (-k)) ∈ H := by
      intro k w hw
      have h1 := H.mul_mem (H.mul_mem (hs0_pow (-k)) hw) (hs0_pow k)
      have heq : ((gen 0) ^ (-k), (gen 0) ^ (-(-k))) * (1, w) * ((gen 0) ^ k, (gen 0) ^ (-k)) =
          (1, (gen 0) ^ k * w * (gen 0) ^ (-k)) :=
        Prod.ext (by simp) (by simp [mul_assoc])
      rwa [heq] at h1
    have hright : ∀ v : FG2, (1, v * (gen 0) ^ (-(Multiplicative.toAdd (psiF v)))) ∈ H := by
      let T : Subgroup FG2 :=
        { carrier := { v | (1, v * (gen 0) ^ (-(Multiplicative.toAdd (psiF v)))) ∈ H }
          one_mem' := by
            change (1, (1 : FG2) * (gen 0) ^ (-(Multiplicative.toAdd (psiF 1)))) ∈ H
            rw [map_one, toAdd_one, neg_zero, zpow_zero, mul_one]; exact H.one_mem
          mul_mem' := fun {v₁ v₂} h₁ h₂ => by
            let k₁ := Multiplicative.toAdd (psiF v₁)
            let k₂ := Multiplicative.toAdd (psiF v₂)
            have hm := H.mul_mem h₁ (hconj k₁ (v₂ * (gen 0) ^ (-k₂)) h₂)
            have heq : ((1 : FG2), v₁ * (gen 0) ^ (-k₁)) *
                (1, (gen 0) ^ k₁ * (v₂ * (gen 0) ^ (-k₂)) * (gen 0) ^ (-k₁)) =
                (1, v₁ * v₂ * (gen 0) ^ (-(Multiplicative.toAdd (psiF (v₁ * v₂))))) := by
              refine Prod.ext (one_mul 1) ?_
              have hk : -(Multiplicative.toAdd (psiF (v₁ * v₂))) = (-k₂) + (-k₁) := by
                simp only [map_mul, toAdd_mul, k₁, k₂]; omega
              rw [hk, zpow_add]
              simp [mul_assoc]
            rwa [heq] at hm
          inv_mem' := fun {v} hv => by
            let k := Multiplicative.toAdd (psiF v)
            have hinv : (1, (v * (gen 0) ^ (-k))⁻¹) ∈ H := by
              have h1 := H.inv_mem hv
              rwa [show ((1 : FG2), v * (gen 0) ^ (-k))⁻¹ = (1, (v * (gen 0) ^ (-k))⁻¹) from
                Prod.ext inv_one rfl] at h1
            have hc := hconj (-k) ((v * (gen 0) ^ (-k))⁻¹) hinv
            have heq : ((1 : FG2), (gen 0) ^ (-k) * (v * (gen 0) ^ (-k))⁻¹ * (gen 0) ^ (-(-k))) =
                (1, v⁻¹ * (gen 0) ^ (-(Multiplicative.toAdd (psiF v⁻¹)))) :=
              Prod.ext rfl (by simp [k, mul_inv_rev])
            rwa [heq] at hc }
      have hT : (⊤ : Subgroup FG2) ≤ T := by
        rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (1, gen 0 * (gen 0) ^ (-(1 : ℤ))) ∈ H
          rw [zpow_neg_one, mul_inv_cancel]
          exact H.one_mem
        · change (1, gen 1 * (gen 0) ^ (-(1 : ℤ))) ∈ H
          rw [zpow_neg_one]
          exact hs 2
      exact fun v => hT (Subgroup.mem_top v)
    rintro ⟨u, v⟩ huv
    have hsum : Multiplicative.toAdd (psiF u) + Multiplicative.toAdd (psiF v) = 0 := by
      have h1 : psiF u * psiF v = 1 := huv
      simpa using congr_arg Multiplicative.toAdd h1
    let k := Multiplicative.toAdd (psiF u)
    have hkv : -(Multiplicative.toAdd (psiF v)) = k := by omega
    have hm := H.mul_mem (hleft u)
      (hconj k (v * (gen 0) ^ (-(Multiplicative.toAdd (psiF v)))) (hright v))
    have heq : (u, (gen 0) ^ (-k)) *
        (1, (gen 0) ^ k * (v * (gen 0) ^ (-(Multiplicative.toAdd (psiF v)))) * (gen 0) ^ (-k)) =
        (u, v) :=
      Prod.ext (mul_one u) (by rw [hkv]; simp [mul_assoc])
    rwa [heq] at hm

private noncomputable def phiAlg : SQ →+* LZ :=
  MonoidAlgebra.mapDomainRingHom ℚ phiG

private lemma phiAlg_single (g : GG) (c : ℚ) :
    phiAlg (MonoidAlgebra.single g c) = MonoidAlgebra.single (phiG g) c :=
  MonoidAlgebra.mapDomain_single

private structure LZMod : Type where
  ofLZ ::
  val : LZ

private theorem LZMod.ext {x y : LZMod} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance instAddLZMod : AddCommGroup LZMod where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := LZMod.ext (add_assoc a.val b.val c.val)
  zero_add a := LZMod.ext (zero_add a.val)
  add_zero a := LZMod.ext (add_zero a.val)
  add_comm a b := LZMod.ext (add_comm a.val b.val)
  neg_add_cancel a := LZMod.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := LZMod.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := LZMod.ext (zero_smul ℕ a.val)
  nsmul_succ n a := LZMod.ext (succ_nsmul a.val n)
  zsmul_zero' a := LZMod.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := LZMod.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := LZMod.ext (SubNegMonoid.zsmul_neg' n a.val)

private noncomputable instance instModLZMod : Module SQᵐᵒᵖ LZMod where
  smul s x := ⟨x.val * phiAlg (unop s)⟩
  one_smul x := LZMod.ext (by change x.val * phiAlg 1 = x.val; rw [map_one, mul_one])
  mul_smul s t x := LZMod.ext (by
    change x.val * phiAlg (unop t * unop s) = x.val * phiAlg (unop t) * phiAlg (unop s)
    rw [map_mul, mul_assoc])
  smul_zero s := LZMod.ext (zero_mul _)
  smul_add s x y := LZMod.ext (add_mul x.val y.val _)
  add_smul s t x := LZMod.ext (by
    change x.val * phiAlg (unop s + unop t) = x.val * phiAlg (unop s) + x.val * phiAlg (unop t)
    rw [map_add, mul_add])
  zero_smul x := LZMod.ext (by change x.val * phiAlg 0 = 0; rw [map_zero, mul_zero])

private lemma finitePresentation_lzMod : Module.FinitePresentation SQᵐᵒᵖ LZMod := by
  let f : SQᵐᵒᵖ →ₗ[SQᵐᵒᵖ] LZMod :=
    { toFun := fun s => ⟨phiAlg (unop s)⟩
      map_add' := fun a b => LZMod.ext (map_add phiAlg (unop a) (unop b))
      map_smul' := fun r s => LZMod.ext (map_mul phiAlg (unop s) (unop r)) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y⟩
    refine ⟨op (y.coeff.sum fun z c =>
      MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd z) c), LZMod.ext ?_⟩
    change phiAlg (y.coeff.sum fun z c =>
      MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd z) c) = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [coeff_add_eq, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [MonoidAlgebra.single_add]), map_add, ha, hb]
    | single z c =>
      rw [coeff_single_eq, Finsupp.sum_single_index (by simp), phiAlg_single,
        phiG_bGen_zpow, ofAdd_toAdd]
  have hker_fg : (LinearMap.ker f).FG := by
    let gens : Finset SQᵐᵒᵖ :=
      Finset.univ.image fun k : Fin 3 => op (MonoidAlgebra.single (sGen k) (1 : ℚ) - 1)
    refine ⟨gens, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      apply LZMod.ext
      change phiAlg (MonoidAlgebra.single (sGen k) 1 - 1) = 0
      have hk : phiG (sGen k) = 1 := by
        rw [← MonoidHom.mem_ker, ← closure_sGen_eq_ker]
        exact Subgroup.subset_closure ⟨k, rfl⟩
      rw [map_sub, map_one, phiAlg_single, hk, MonoidAlgebra.one_def, sub_self]
    · let I := Submodule.span SQᵐᵒᵖ (gens : Set SQᵐᵒᵖ)
      have hmulI : ∀ s : SQ, op s ∈ I → ∀ t : SQ, op (s * t) ∈ I := fun s hs t =>
        I.smul_mem (op t) hs
      let H' : Subgroup GG :=
        { carrier := { h | op (MonoidAlgebra.single h (1 : ℚ) - 1) ∈ I }
          one_mem' := by
            change op (MonoidAlgebra.single (1 : GG) (1 : ℚ) - 1) ∈ I
            rw [← MonoidAlgebra.one_def, sub_self, op_zero]
            exact I.zero_mem
          mul_mem' := fun {h₁ h₂} hh₁ hh₂ => by
            have h2 := I.add_mem (hmulI _ hh₁ (MonoidAlgebra.single h₂ 1)) hh₂
            have heq : op ((MonoidAlgebra.single h₁ (1 : ℚ) - 1) * MonoidAlgebra.single h₂ 1) +
                op (MonoidAlgebra.single h₂ 1 - 1) =
                op (MonoidAlgebra.single (h₁ * h₂) 1 - 1) :=
              unop_injective (by simp [sub_mul, MonoidAlgebra.single_mul_single])
            rwa [heq] at h2
          inv_mem' := fun {h} hh => by
            have h1 := I.neg_mem (hmulI _ hh (MonoidAlgebra.single h⁻¹ 1))
            have heq : -op ((MonoidAlgebra.single h (1 : ℚ) - 1) * MonoidAlgebra.single h⁻¹ 1) =
                op (MonoidAlgebra.single h⁻¹ 1 - 1) :=
              unop_injective (by
                simp [sub_mul, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def])
            rwa [heq] at h1 }
      have hker_le : phiG.ker ≤ H' := by
        rw [← closure_sGen_eq_ker, Subgroup.closure_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      intro x hx
      let a : SQ := unop x
      have hfx : phiAlg a = 0 := congr_arg LZMod.val hx
      change op a ∈ I
      have hmod : ∀ (g : GG) (c : ℚ),
          op (MonoidAlgebra.single g c -
            MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g)) c) ∈ I := by
        intro g c
        let k := Multiplicative.toAdd (phiG g)
        let h := g * (bGen 0 ^ k)⁻¹
        have hh : h ∈ phiG.ker := by
          change phiG (g * (bGen 0 ^ k)⁻¹) = 1
          rw [map_mul, map_inv, phiG_bGen_zpow, ofAdd_toAdd, mul_inv_cancel]
        have h1 := hmulI _ (hker_le hh) (MonoidAlgebra.single (bGen 0 ^ k) c)
        have heq : (MonoidAlgebra.single h (1 : ℚ) - 1) * MonoidAlgebra.single (bGen 0 ^ k) c =
            MonoidAlgebra.single g c - MonoidAlgebra.single (bGen 0 ^ k) c := by
          simp [h, sub_mul, MonoidAlgebra.single_mul_single]
        rwa [heq] at h1
      let red : SQ := a.coeff.sum fun g c =>
        MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g)) c
      have ha_eq : a = a.coeff.sum fun g c => MonoidAlgebra.single g c := by
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          rw [coeff_add_eq, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => by simp [MonoidAlgebra.single_add]), ← hp, ← hq]
        | single g c => rw [coeff_single_eq, Finsupp.sum_single_index (by simp)]
      have hdiff : op (a - red) ∈ I := by
        have hsub : a - red = a.coeff.sum fun g c =>
            (MonoidAlgebra.single g c -
              MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g)) c) := by
          simp only [red, Finsupp.sum_sub]
          exact congr_arg (· - red) ha_eq
        rw [hsub, Finsupp.sum]
        change opAddEquiv (∑ g ∈ a.coeff.support,
          (MonoidAlgebra.single g (a.coeff g) -
            MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g)) (a.coeff g))) ∈ I
        rw [map_sum]
        exact Submodule.sum_mem I fun g _ => hmod g (a.coeff g)
      have hred0 : red = 0 := by
        have hbinj : ∀ k₁ k₂ : ℤ, bGen 0 ^ k₁ = bGen 0 ^ k₂ → k₁ = k₂ := fun k₁ k₂ heq => by
          have h1 := congr_arg (fun g => Multiplicative.toAdd (phiG g)) heq
          rwa [phiG_bGen_zpow, phiG_bGen_zpow, toAdd_ofAdd, toAdd_ofAdd] at h1
        have hphi_eq : ∀ b : SQ, ∀ k : ℤ,
            (phiAlg b).coeff (Multiplicative.ofAdd k) =
              (b.coeff.sum fun g c =>
                MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g)) c).coeff
                (bGen 0 ^ k) := by
          intro b k
          induction b using MonoidAlgebra.induction_linear with
          | zero => simp
          | add p q hp hq =>
            rw [map_add, coeff_add_eq, Finsupp.add_apply, hp, hq, coeff_add_eq,
              Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [MonoidAlgebra.single_add]),
              coeff_add_eq, Finsupp.add_apply]
          | single g c =>
            classical
            rw [phiAlg_single, coeff_single_eq, coeff_single_eq,
              Finsupp.sum_single_index (by simp), coeff_single_eq,
              Finsupp.single_apply, Finsupp.single_apply]
            have hiff : (phiG g = Multiplicative.ofAdd k) ↔
                (bGen 0 ^ Multiplicative.toAdd (phiG g) = bGen 0 ^ k) :=
              ⟨fun h => by rw [h, toAdd_ofAdd],
                fun h => by rw [← ofAdd_toAdd (phiG g), hbinj _ _ h]⟩
            by_cases hk : phiG g = Multiplicative.ofAdd k
            · rw [if_pos hk, if_pos (hiff.mp hk)]
            · rw [if_neg hk, if_neg (mt hiff.mpr hk)]
        refine coeff_ext fun g => ?_
        by_cases hg : ∃ k : ℤ, g = bGen 0 ^ k
        · obtain ⟨k, rfl⟩ := hg
          have h1 := hphi_eq a k
          rw [hfx, coeff_zero_eq, Finsupp.zero_apply] at h1
          exact h1.symm
        · change (a.coeff.support.sum fun g' =>
            MonoidAlgebra.single (bGen 0 ^ Multiplicative.toAdd (phiG g')) (a.coeff g')).coeff g = 0
          rw [coeff_finset_sum]
          refine Finset.sum_eq_zero fun g' _ => ?_
          classical
          rw [coeff_single_eq, Finsupp.single_apply]
          exact if_neg fun heq => hg ⟨_, heq.symm⟩
      rwa [hred0, sub_zero] at hdiff
  exact Module.finitePresentation_of_free_of_surjective f hf_surj hker_fg

/-! ## Section 6: Fox derivatives, Kunneth exactness, and disproof of `mo-235346` -/

private noncomputable def foxStep (i : Fin 2)
    (acc : FG2 × MonoidAlgebra ℚ FG2) (p : Fin 2 × Bool) :
    FG2 × MonoidAlgebra ℚ FG2 :=
  let g' := acc.1 * genPow p.1 p.2
  let d' :=
    if p.1 = i then
      if p.2 then acc.2 + MonoidAlgebra.single acc.1 1
      else acc.2 - MonoidAlgebra.single g' 1
    else acc.2
  (g', d')

private lemma foxStep_cancel (i : Fin 2) (acc : FG2 × MonoidAlgebra ℚ FG2)
    (j : Fin 2) (b : Bool) :
    foxStep i (foxStep i acc (j, b)) (j, !b) = acc := by
  rcases acc with ⟨g, d⟩
  have hg : g * genPow j b * genPow j (!b) = g := by
    rw [mul_assoc, ← genPow_inv, mul_inv_cancel, mul_one]
  by_cases hj : j = i
  · subst hj
    cases b <;> simp only [foxStep, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Prod.mk.injEq]
    · exact ⟨hg, by rw [sub_add_cancel]⟩
    · have hg' : g * genPow j true * genPow j false = g := hg
      exact ⟨hg', by rw [hg', add_sub_cancel_right]⟩
  · simp [foxStep, hj, hg]

private lemma foldl_foxStep_red (i : Fin 2) {L₁ L₂ : List (Fin 2 × Bool)}
    (hr : FreeGroup.Red L₁ L₂) (acc : FG2 × MonoidAlgebra ℚ FG2) :
    L₁.foldl (foxStep i) acc = L₂.foldl (foxStep i) acc := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    cases hstep with
    | not => simp [List.foldl_append, foxStep_cancel]

private lemma foldl_foxStep_fst (i : Fin 2) :
    ∀ (L : List (Fin 2 × Bool)) (acc : FG2 × MonoidAlgebra ℚ FG2),
      (L.foldl (foxStep i) acc).1 = acc.1 * FreeGroup.mk L
  | [], acc => (mul_one acc.1).symm
  | p :: L, acc => by
    simp only [List.foldl_cons, foldl_foxStep_fst i L]
    have hmk : FreeGroup.mk (p :: L) = genPow p.1 p.2 * FreeGroup.mk L := by
      change FreeGroup.mk ([(p.1, p.2)] ++ L) = _
      exact FreeGroup.mul_mk.symm
    rw [hmk, foxStep, mul_assoc]

private noncomputable def foxElem (i : Fin 2) (g : FG2) : MonoidAlgebra ℚ FG2 :=
  (g.toWord.foldl (foxStep i) (1, 0)).2

private lemma foxElem_mk (i : Fin 2) (L : List (Fin 2 × Bool)) :
    foxElem i (FreeGroup.mk L) = (L.foldl (foxStep i) (1, 0)).2 := by
  rw [foxElem, FreeGroup.toWord_mk]
  exact congr_arg Prod.snd (foldl_foxStep_red i FreeGroup.reduce.red (1, 0)).symm

private lemma foxElem_mul_gen (i j : Fin 2) (g : FG2) :
    foxElem i (g * gen j) =
      foxElem i g + if j = i then MonoidAlgebra.single g 1 else 0 := by
  have h1 : g * gen j = FreeGroup.mk (g.toWord ++ [(j, true)]) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]; rfl
  rw [h1, foxElem_mk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfst : (g.toWord.foldl (foxStep i) (1, 0)).1 = g := by
    rw [foldl_foxStep_fst, one_mul, FreeGroup.mk_toWord]
  simp only [foxStep, hfst, foxElem]
  split_ifs <;> simp

private lemma foxElem_sum (g : FG2) :
    foxElem 0 g * (MonoidAlgebra.single (gen 0) 1 - 1) +
      foxElem 1 g * (MonoidAlgebra.single (gen 1) 1 - 1) =
    MonoidAlgebra.single g 1 - 1 := by
  have hind : ∀ L : List (Fin 2 × Bool),
      (L.foldl (foxStep 0) (1, 0)).2 * (MonoidAlgebra.single (gen 0) 1 - 1) +
        (L.foldl (foxStep 1) (1, 0)).2 * (MonoidAlgebra.single (gen 1) 1 - 1) =
      MonoidAlgebra.single (FreeGroup.mk L) 1 - 1 := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      change (0 : MonoidAlgebra ℚ FG2) * _ + 0 * _ = MonoidAlgebra.single 1 1 - 1
      simp [← MonoidAlgebra.one_def]
    | append_singleton L p ih =>
      rcases p with ⟨j, b⟩
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hf0 : (L.foldl (foxStep 0) (1, 0)).1 = FreeGroup.mk L := by
        rw [foldl_foxStep_fst, one_mul]
      have hf1 : (L.foldl (foxStep 1) (1, 0)).1 = FreeGroup.mk L := by
        rw [foldl_foxStep_fst, one_mul]
      have hmk : FreeGroup.mk (L ++ [(j, b)]) = FreeGroup.mk L * genPow j b :=
        FreeGroup.mul_mk.symm
      rw [hmk]
      let d0 := (L.foldl (foxStep 0) (1, 0)).2
      let d1 := (L.foldl (foxStep 1) (1, 0)).2
      let e0 : MonoidAlgebra ℚ FG2 := MonoidAlgebra.single (gen 0) 1 - 1
      let e1 : MonoidAlgebra ℚ FG2 := MonoidAlgebra.single (gen 1) 1 - 1
      let gL := FreeGroup.mk L
      have hpos : ∀ k : Fin 2,
          MonoidAlgebra.single gL (1 : ℚ) * (MonoidAlgebra.single (gen k) 1 - 1) =
            MonoidAlgebra.single (gL * gen k) 1 - MonoidAlgebra.single gL 1 := by
        intro k; simp [mul_sub, MonoidAlgebra.single_mul_single]
      have hneg : ∀ k : Fin 2,
          MonoidAlgebra.single (gL * (gen k)⁻¹) (1 : ℚ) * (MonoidAlgebra.single (gen k) 1 - 1) =
            MonoidAlgebra.single gL 1 - MonoidAlgebra.single (gL * (gen k)⁻¹) 1 := by
        intro k; simp [mul_sub, MonoidAlgebra.single_mul_single]
      have hfs : ∀ (i k : Fin 2) (c : Bool) (acc : FG2 × MonoidAlgebra ℚ FG2),
          (foxStep i acc (k, c)).2 =
            if k = i then
              if c then acc.2 + MonoidAlgebra.single acc.1 1
              else acc.2 - MonoidAlgebra.single (acc.1 * genPow k c) 1
            else acc.2 := fun _ _ _ _ => rfl
      have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
      have h10 : (1 : Fin 2) ≠ 0 := h01.symm
      change (foxStep 0 (L.foldl (foxStep 0) (1, 0)) (j, b)).2 * e0 +
          (foxStep 1 (L.foldl (foxStep 1) (1, 0)) (j, b)).2 * e1 =
        MonoidAlgebra.single (gL * genPow j b) 1 - 1
      rw [hfs 0, hfs 1, hf0, hf1]
      change (if j = 0 then if b then d0 + MonoidAlgebra.single gL 1
            else d0 - MonoidAlgebra.single (gL * genPow j b) 1 else d0) * e0 +
          (if j = 1 then if b then d1 + MonoidAlgebra.single gL 1
            else d1 - MonoidAlgebra.single (gL * genPow j b) 1 else d1) * e1 =
        MonoidAlgebra.single (gL * genPow j b) 1 - 1
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hj with rfl | rfl <;> cases b
      · rw [if_pos rfl, if_neg h01, if_neg Bool.false_ne_true, genPow_false,
          sub_mul, hneg 0, sub_add_eq_add_sub, ih]; abel
      · rw [if_pos rfl, if_neg h01, if_pos rfl, genPow_true,
          add_mul, hpos 0, add_right_comm, ih]; abel
      · rw [if_neg h10, if_pos rfl, if_neg Bool.false_ne_true, genPow_false,
          sub_mul, hneg 1, ← add_sub_assoc, ih]; abel
      · rw [if_neg h10, if_pos rfl, if_pos rfl, genPow_true,
          add_mul, hpos 1, ← add_assoc, ih]; abel
  simpa [foxElem, FreeGroup.mk_toWord] using hind g.toWord

private noncomputable def liftSQ {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : GG → V) : SQ →ₗ[ℚ] V where
  toFun s := s.coeff.sum fun g c => c • f g
  map_add' a b := Finsupp.sum_add_index' (fun _ => zero_smul ℚ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r a := by
    change (r • a.coeff).sum (fun g c => c • f g) = r • a.coeff.sum (fun g c => c • f g)
    rw [Finsupp.sum_smul_index' (fun g => zero_smul ℚ (f g)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => mul_smul _ _ _

private lemma liftSQ_single {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : GG → V) (g : GG) (c : ℚ) :
    liftSQ f (MonoidAlgebra.single g c) = c • f g := by
  change (Finsupp.single g c).sum (fun x r => r • f x) = c • f g
  exact Finsupp.sum_single_index (zero_smul ℚ (f g))

private noncomputable def embL (g₂ : FG2) : MonoidAlgebra ℚ FG2 →ₗ[ℚ] SQ where
  toFun w := w.coeff.sum fun u c => MonoidAlgebra.single (u, g₂) c
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [MonoidAlgebra.single_add])
  map_smul' r w := by
    change (r • w.coeff).sum (fun u c => MonoidAlgebra.single (u, g₂) c) = _
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => by simp [MonoidAlgebra.smul_single]

private noncomputable def embR (g₁ : FG2) : MonoidAlgebra ℚ FG2 →ₗ[ℚ] SQ where
  toFun w := w.coeff.sum fun v c => MonoidAlgebra.single (g₁, v) c
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [MonoidAlgebra.single_add])
  map_smul' r w := by
    change (r • w.coeff).sum (fun v c => MonoidAlgebra.single (g₁, v) c) = _
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => by simp [MonoidAlgebra.smul_single]

private lemma embL_single (g₂ u : FG2) (c : ℚ) :
    embL g₂ (MonoidAlgebra.single u c) = MonoidAlgebra.single (u, g₂) c :=
  Finsupp.sum_single_index (by simp)

private lemma embR_single (g₁ v : FG2) (c : ℚ) :
    embR g₁ (MonoidAlgebra.single v c) = MonoidAlgebra.single (g₁, v) c :=
  Finsupp.sum_single_index (by simp)

private noncomputable def subOne (g : GG) : SQ :=
  MonoidAlgebra.single g 1 - 1

private lemma embL_mul_aGen (g₂ : FG2) (w : MonoidAlgebra ℚ FG2) (i : Fin 2) :
    embL g₂ w * subOne (aGen i) =
      embL g₂ (w * (MonoidAlgebra.single (gen i) 1 - 1)) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single u c =>
    simp [subOne, aGen, mul_sub, MonoidAlgebra.single_mul_single, embL_single]

private lemma embR_mul_bGen (g₁ : FG2) (w : MonoidAlgebra ℚ FG2) (j : Fin 2) :
    embR g₁ w * subOne (bGen j) =
      embR g₁ (w * (MonoidAlgebra.single (gen j) 1 - 1)) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single v c =>
    simp [subOne, bGen, mul_sub, MonoidAlgebra.single_mul_single, embR_single]

private noncomputable def foxA (i : Fin 2) : SQ →ₗ[ℚ] SQ :=
  liftSQ fun p => embL p.2 (foxElem i p.1)

private noncomputable def foxB (j : Fin 2) : SQ →ₗ[ℚ] SQ :=
  liftSQ fun p => embR p.1 (foxElem j p.2)

private noncomputable def piA : SQ →ₗ[ℚ] SQ :=
  liftSQ fun p => MonoidAlgebra.single (p.1, 1) 1

private noncomputable def augG : SQ →ₗ[ℚ] ℚ :=
  liftSQ fun _ => 1

private lemma foxA_mul_aGen (i j : Fin 2) (s : SQ) :
    foxA i (s * subOne (aGen j)) = if j = i then s else 0 := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy]; split_ifs <;> simp
  | single p c =>
    have hmul : MonoidAlgebra.single p c * subOne (aGen j) =
        MonoidAlgebra.single (p.1 * gen j, p.2) c - MonoidAlgebra.single p c := by
      rcases p with ⟨p1, p2⟩
      simp [subOne, aGen, mul_sub, MonoidAlgebra.single_mul_single]
    rw [hmul, map_sub]
    simp only [foxA, liftSQ_single, foxElem_mul_gen]
    split_ifs with hji
    · rw [map_add, embL_single, smul_add, add_sub_cancel_left,
        MonoidAlgebra.smul_single' c, mul_one]
    · simp

private lemma foxB_mul_bGen (i j : Fin 2) (s : SQ) :
    foxB i (s * subOne (bGen j)) = if j = i then s else 0 := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy]; split_ifs <;> simp
  | single p c =>
    have hmul : MonoidAlgebra.single p c * subOne (bGen j) =
        MonoidAlgebra.single (p.1, p.2 * gen j) c - MonoidAlgebra.single p c := by
      rcases p with ⟨p1, p2⟩
      simp [subOne, bGen, mul_sub, MonoidAlgebra.single_mul_single]
    rw [hmul, map_sub]
    simp only [foxB, liftSQ_single, foxElem_mul_gen]
    split_ifs with hji
    · rw [map_add, embR_single, smul_add, add_sub_cancel_left,
        MonoidAlgebra.smul_single' c, mul_one]
    · simp

private lemma foxB_identity (s : SQ) :
    foxB 0 s * subOne (bGen 0) + foxB 1 s * subOne (bGen 1) = s - piA s := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_mul]
    calc _ = (foxB 0 x * subOne (bGen 0) + foxB 1 x * subOne (bGen 1)) +
        (foxB 0 y * subOne (bGen 0) + foxB 1 y * subOne (bGen 1)) := by abel
      _ = (x - piA x) + (y - piA y) := by rw [hx, hy]
      _ = _ := by abel
  | single p c =>
    rw [foxB, foxB, piA, liftSQ_single, liftSQ_single, liftSQ_single,
      smul_mul_assoc, smul_mul_assoc, ← smul_add, embR_mul_bGen, embR_mul_bGen,
      ← map_add, foxElem_sum, map_sub, MonoidAlgebra.one_def, embR_single, embR_single,
      smul_sub, MonoidAlgebra.smul_single' c, mul_one]

private lemma foxA_piA_identity (s : SQ) :
    foxA 0 (piA s) * subOne (aGen 0) + foxA 1 (piA s) * subOne (aGen 1) =
      piA s - MonoidAlgebra.single 1 (augG s) := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_mul, MonoidAlgebra.single_add]
    calc _ = (foxA 0 (piA x) * subOne (aGen 0) + foxA 1 (piA x) * subOne (aGen 1)) +
        (foxA 0 (piA y) * subOne (aGen 0) + foxA 1 (piA y) * subOne (aGen 1)) := by abel
      _ = (piA x - MonoidAlgebra.single 1 (augG x)) +
          (piA y - MonoidAlgebra.single 1 (augG y)) := by rw [hx, hy]
      _ = _ := by abel
  | single p c =>
    have hpi_s : piA (MonoidAlgebra.single p c) = c • MonoidAlgebra.single (p.1, 1) 1 :=
      liftSQ_single _ p c
    have haug_s : augG (MonoidAlgebra.single p c) = c := by
      rw [augG, liftSQ_single, smul_eq_mul, mul_one]
    rw [hpi_s, haug_s, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, ← smul_add,
      foxA, foxA, liftSQ_single, liftSQ_single, one_smul, one_smul,
      embL_mul_aGen, embL_mul_aGen, ← map_add, foxElem_sum, map_sub,
      MonoidAlgebra.one_def, embL_single, embL_single, smul_sub,
      MonoidAlgebra.smul_single' c, MonoidAlgebra.smul_single' c, mul_one]
    rfl

private lemma piA_mul_bGen (j : Fin 2) (s : SQ) : piA (s * subOne (bGen j)) = 0 := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single p c =>
    simp [subOne, bGen, mul_sub, MonoidAlgebra.single_mul_single, piA, liftSQ_single]

private lemma piA_mul_aGen (i : Fin 2) (s : SQ) :
    piA (s * subOne (aGen i)) = piA s * subOne (aGen i) := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single p c =>
    simp [subOne, aGen, mul_sub, MonoidAlgebra.single_mul_single, piA, liftSQ_single,
      MonoidAlgebra.smul_single]

private lemma subOne_comm (i j : Fin 2) :
    subOne (bGen j) * subOne (aGen i) = subOne (aGen i) * subOne (bGen j) := by
  have hg : bGen j * aGen i = aGen i * bGen j :=
    Prod.ext (by simp [aGen, bGen]) (by simp [aGen, bGen])
  simp only [subOne, mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single, hg]
  abel

private noncomputable def qRat (c : ℚ) : SQᵐᵒᵖ :=
  op (MonoidAlgebra.single 1 c)

private lemma qRat_comm (c : ℚ) (s : SQᵐᵒᵖ) : qRat c * s = s * qRat c := by
  apply unop_injective
  simp only [qRat, unop_mul, unop_op]
  have hc : MonoidAlgebra.single (1 : GG) c = algebraMap ℚ SQ c := rfl
  rw [hc, Algebra.commutes]

private noncomputable def delta1 {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N]
    (v : Fin 4 → N) : N :=
  op (subOne (aGen 0)) • v 0 + op (subOne (aGen 1)) • v 1 +
    op (subOne (bGen 0)) • v 2 + op (subOne (bGen 1)) • v 3

private noncomputable def delta2 {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N]
    (w : Fin 4 → N) : Fin 4 → N
  | 0 => op (subOne (bGen 0)) • w 0 + op (subOne (bGen 1)) • w 1
  | 1 => op (subOne (bGen 0)) • w 2 + op (subOne (bGen 1)) • w 3
  | 2 => -(op (subOne (aGen 0)) • w 0 + op (subOne (aGen 1)) • w 2)
  | 3 => -(op (subOne (aGen 0)) • w 1 + op (subOne (aGen 1)) • w 3)

private lemma delta1_add {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N] (u v : Fin 4 → N) :
    delta1 (u + v) = delta1 u + delta1 v := by
  simp only [delta1, Pi.add_apply, smul_add]; abel

private lemma delta1_sub {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N] (u v : Fin 4 → N) :
    delta1 (u - v) = delta1 u - delta1 v := by
  simp only [delta1, Pi.sub_apply, smul_sub]; abel

private lemma delta2_sub {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N] (u v : Fin 4 → N) :
    delta2 (u - v) = delta2 u - delta2 v := by
  funext i; fin_cases i <;> simp only [delta2, Pi.sub_apply, smul_sub] <;> abel

private lemma delta1_qsmul {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N]
    (c : ℚ) (v : Fin 4 → N) :
    delta1 (fun i => qRat c • v i) = qRat c • delta1 v := by
  simp only [delta1, smul_add, smul_smul, qRat_comm]

private lemma delta1_map {N₁ N₂ : Type} [AddCommGroup N₁] [Module SQᵐᵒᵖ N₁]
    [AddCommGroup N₂] [Module SQᵐᵒᵖ N₂] (φ : N₁ →ₗ[SQᵐᵒᵖ] N₂) (v : Fin 4 → N₁) :
    φ (delta1 v) = delta1 (φ ∘ v) := by
  simp [delta1]

private lemma delta2_map {N₁ N₂ : Type} [AddCommGroup N₁] [Module SQᵐᵒᵖ N₁]
    [AddCommGroup N₂] [Module SQᵐᵒᵖ N₂] (φ : N₁ →ₗ[SQᵐᵒᵖ] N₂) (w : Fin 4 → N₁) :
    φ ∘ delta2 w = delta2 (φ ∘ w) := by
  funext i; fin_cases i <;> simp [delta2]

private lemma delta1_delta2 {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N] (w : Fin 4 → N) :
    delta1 (delta2 w) = 0 := by
  simp only [delta1, delta2, smul_add, smul_neg, smul_smul, ← op_mul, subOne_comm]
  abel

private lemma delta2_sq_injective {w : Fin 4 → SQᵐᵒᵖ} (hw : delta2 w = 0) : w = 0 := by
  have h0 : unop (w 0) * subOne (bGen 0) + unop (w 1) * subOne (bGen 1) = 0 :=
    congr_arg unop (congr_fun hw 0)
  have h1 : unop (w 2) * subOne (bGen 0) + unop (w 3) * subOne (bGen 1) = 0 :=
    congr_arg unop (congr_fun hw 1)
  funext k
  apply unop_injective
  fin_cases k
  · simpa [foxB_mul_bGen] using congr_arg (foxB 0) h0
  · simpa [foxB_mul_bGen] using congr_arg (foxB 1) h0
  · simpa [foxB_mul_bGen] using congr_arg (foxB 0) h1
  · simpa [foxB_mul_bGen] using congr_arg (foxB 1) h1

private lemma delta1_sq_exact {v : Fin 4 → SQᵐᵒᵖ} (hv : delta1 v = 0) :
    ∃ w : Fin 4 → SQᵐᵒᵖ, delta2 w = v ∧ (v = 0 → w = 0) := by
  by_cases hv0 : v = 0
  · exact ⟨0, by subst hv0; funext i; fin_cases i <;> simp [delta2], fun _ => rfl⟩
  have hsum : unop (v 0) * subOne (aGen 0) + unop (v 1) * subOne (aGen 1) +
      unop (v 2) * subOne (bGen 0) + unop (v 3) * subOne (bGen 1) = 0 :=
    congr_arg unop hv
  have hpi : piA (unop (v 0)) * subOne (aGen 0) + piA (unop (v 1)) * subOne (aGen 1) = 0 := by
    simpa [piA_mul_aGen, piA_mul_bGen] using congr_arg piA hsum
  have hpi0 : piA (unop (v 0)) = 0 := by simpa [foxA_mul_aGen] using congr_arg (foxA 0) hpi
  have hpi1 : piA (unop (v 1)) = 0 := by simpa [foxA_mul_aGen] using congr_arg (foxA 1) hpi
  let w : Fin 4 → SQᵐᵒᵖ
    | 0 => op (foxB 0 (unop (v 0)))
    | 1 => op (foxB 1 (unop (v 0)))
    | 2 => op (foxB 0 (unop (v 1)))
    | 3 => op (foxB 1 (unop (v 1)))
  refine ⟨w, ?_, fun hc => absurd hc hv0⟩
  have hw0 : delta2 w 0 = v 0 := unop_injective <| by
    change foxB 0 (unop (v 0)) * subOne (bGen 0) + foxB 1 (unop (v 0)) * subOne (bGen 1) = _
    rw [foxB_identity, hpi0, sub_zero]
  have hw1 : delta2 w 1 = v 1 := unop_injective <| by
    change foxB 0 (unop (v 1)) * subOne (bGen 0) + foxB 1 (unop (v 1)) * subOne (bGen 1) = _
    rw [foxB_identity, hpi1, sub_zero]
  have hrem : delta1 (v - delta2 w) = 0 := by rw [delta1_sub, hv, delta1_delta2, sub_zero]
  let d2 := unop ((v - delta2 w) 2)
  let d3 := unop ((v - delta2 w) 3)
  have hd : d2 * subOne (bGen 0) + d3 * subOne (bGen 1) = 0 := by
    simpa [delta1, Pi.sub_apply, hw0, hw1, d2, d3] using congr_arg unop hrem
  have hd2 : d2 = 0 := by simpa [foxB_mul_bGen] using congr_arg (foxB 0) hd
  have hd3 : d3 = 0 := by simpa [foxB_mul_bGen] using congr_arg (foxB 1) hd
  funext k
  fin_cases k
  · exact hw0
  · exact hw1
  · exact (sub_eq_zero.mp (unop_injective hd2)).symm
  · exact (sub_eq_zero.mp (unop_injective hd3)).symm

private lemma sq_decomp_aug (s : SQᵐᵒᵖ) :
    ∃ v : Fin 4 → SQᵐᵒᵖ, s = qRat (augG (unop s)) + delta1 v := by
  let a := unop s
  let v : Fin 4 → SQᵐᵒᵖ
    | 0 => op (foxA 0 (piA a))
    | 1 => op (foxA 1 (piA a))
    | 2 => op (foxB 0 a)
    | 3 => op (foxB 1 a)
  refine ⟨v, unop_injective ?_⟩
  change a = MonoidAlgebra.single 1 (augG a) +
    (foxA 0 (piA a) * subOne (aGen 0) + foxA 1 (piA a) * subOne (aGen 1) +
      foxB 0 a * subOne (bGen 0) + foxB 1 a * subOne (bGen 1))
  rw [add_assoc (foxA 0 _ * _ + _), foxA_piA_identity, foxB_identity]
  abel

private lemma delta2_proj_injective {P : Type} [AddCommGroup P] [Module SQᵐᵒᵖ P]
    [Module.Projective SQᵐᵒᵖ P] {w : Fin 4 → P} (hw : delta2 w = 0) : w = 0 := by
  let π : (P →₀ SQᵐᵒᵖ) →ₗ[SQᵐᵒᵖ] P := Finsupp.linearCombination SQᵐᵒᵖ id
  have hπ : Function.Surjective π := fun p => ⟨Finsupp.single p 1, by simp [π]⟩
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hιw : ι ∘ w = 0 := by
    funext k
    refine Finsupp.ext fun p => ?_
    let wk : Fin 4 → SQᵐᵒᵖ := fun j => ι (w j) p
    have hwk : delta2 wk = 0 := by
      funext j
      have h1 : (ι (delta2 w j)) p = (delta2 (ι ∘ w) j) p :=
        congr_arg (fun f : P →₀ SQᵐᵒᵖ => f p) (congr_fun (delta2_map ι w) j)
      have h0 : (ι (delta2 w j)) p = 0 := by
        rw [hw]; change (ι 0) p = 0; rw [map_zero]; rfl
      have h2 : (delta2 (ι ∘ w) j) p = delta2 wk j := by fin_cases j <;> rfl
      rw [← h2, ← h1, h0]; rfl
    exact congr_fun (delta2_sq_injective hwk) k
  funext k
  have h1 : π (ι (w k)) = w k := LinearMap.congr_fun hι (w k)
  have h2 : ι (w k) = 0 := congr_fun hιw k
  rw [← h1, h2, map_zero]; rfl

private lemma delta1_proj_exact {P : Type} [AddCommGroup P] [Module SQᵐᵒᵖ P]
    [Module.Projective SQᵐᵒᵖ P] {v : Fin 4 → P} (hv : delta1 v = 0) :
    ∃ w : Fin 4 → P, delta2 w = v := by
  let π : (P →₀ SQᵐᵒᵖ) →ₗ[SQᵐᵒᵖ] P := Finsupp.linearCombination SQᵐᵒᵖ id
  have hπ : Function.Surjective π := fun p => ⟨Finsupp.single p 1, by simp [π]⟩
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π LinearMap.id hπ
  classical
  let U : Finset P := Finset.univ.biUnion fun j : Fin 4 => (ι (v j)).support
  have hcoord : ∀ p : P, ∃ wp : Fin 4 → SQᵐᵒᵖ,
      delta2 wp = (fun j => ι (v j) p) ∧ ((fun j => ι (v j) p) = 0 → wp = 0) := fun p => by
    refine delta1_sq_exact ?_
    have h1 := congr_arg (fun f : P →₀ SQᵐᵒᵖ => f p) (delta1_map ι v).symm
    rw [hv, map_zero] at h1
    exact h1
  choose wp hwp1 hwp2 using hcoord
  let wF : Fin 4 → (P →₀ SQᵐᵒᵖ) := fun k =>
    Finsupp.onFinset U (fun p => wp p k) fun p hp => by
      by_contra hnU
      apply hp
      have h0 : (fun j : Fin 4 => ι (v j) p) = 0 := funext fun j => by
        have hnj : p ∉ (ι (v j)).support := fun hm =>
          hnU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩)
        exact Finsupp.notMem_support_iff.mp hnj
      exact congr_fun (hwp2 p h0) k
  have hwF : delta2 wF = ι ∘ v := by
    funext j
    refine Finsupp.ext fun p => ?_
    have h1 := congr_fun (hwp1 p) j
    fin_cases j <;> exact h1
  refine ⟨π ∘ wF, ?_⟩
  rw [← delta2_map π wF, hwF]
  exact funext fun j => LinearMap.congr_fun hι (v j)

private structure QWrap (N : Type) : Type where
  ofVal ::
  val : N

private theorem QWrap.ext {N : Type} {x y : QWrap N} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instAddQWrap {N : Type} [AddCommGroup N] : AddCommGroup (QWrap N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := QWrap.ext (add_assoc a.val b.val c.val)
  zero_add a := QWrap.ext (zero_add a.val)
  add_zero a := QWrap.ext (add_zero a.val)
  add_comm a b := QWrap.ext (add_comm a.val b.val)
  neg_add_cancel a := QWrap.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := QWrap.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := QWrap.ext (zero_smul ℕ a.val)
  nsmul_succ n a := QWrap.ext (succ_nsmul a.val n)
  zsmul_zero' a := QWrap.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := QWrap.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := QWrap.ext (SubNegMonoid.zsmul_neg' n a.val)

private noncomputable instance instModQWrap {N : Type} [AddCommGroup N] [Module SQᵐᵒᵖ N] :
    Module ℚ (QWrap N) where
  smul c x := ⟨qRat c • x.val⟩
  one_smul x := QWrap.ext (one_smul SQᵐᵒᵖ x.val)
  mul_smul a b x := QWrap.ext <| by
    change qRat (a * b) • x.val = qRat a • (qRat b • x.val)
    rw [smul_smul]
    congr 1
    simp [qRat, ← op_mul, MonoidAlgebra.single_mul_single, mul_comm]
  smul_zero c := QWrap.ext (smul_zero _)
  smul_add c x y := QWrap.ext (smul_add _ x.val y.val)
  add_smul a b x := QWrap.ext (by
    change qRat (a + b) • x.val = qRat a • x.val + qRat b • x.val
    simp [qRat, MonoidAlgebra.single_add, op_add, add_smul])
  zero_smul x := QWrap.ext (by
    change qRat 0 • x.val = 0
    simp [qRat])

private lemma qwrap_sum_val {N ι : Type} [AddCommGroup N] (s : Finset ι) (f : ι → QWrap N) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg ((f a).val + ·) ih

private lemma exists_nontrivial_rel_vec :
    ∀ (D : ℕ) (f : Fin (D + 1) → (Fin D → ℚ)),
      ∃ c : Fin (D + 1) → ℚ, (∑ m : Fin (D + 1), c m • f m = 0) ∧ ∃ m₀, c m₀ ≠ 0
  | 0, _ => ⟨fun _ => 1, funext fun j => Fin.elim0 j, ⟨0, one_ne_zero⟩⟩
  | D + 1, f => by
    by_cases h0 : ∀ m : Fin (D + 2), f m 0 = 0
    · obtain ⟨c', hc', m₀, hm₀⟩ :=
        exists_nontrivial_rel_vec D (fun (m : Fin (D + 1)) (j : Fin D) => f m.castSucc j.succ)
      let c : Fin (D + 2) → ℚ := Fin.lastCases 0 c'
      refine ⟨c, funext fun j => ?_, ⟨m₀.castSucc, by simpa [c] using hm₀⟩⟩
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul, add_zero,
        Finset.sum_apply, Pi.smul_apply]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [h0]
      · simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc' j'
    · push Not at h0
      obtain ⟨r, hr⟩ := h0
      let g : Fin (D + 1) → (Fin D → ℚ) := fun i j =>
        f (r.succAbove i) j.succ - (f (r.succAbove i) 0 / f r 0) * f r j.succ
      obtain ⟨d, hd, i₀, hi₀⟩ := exists_nontrivial_rel_vec D g
      let cr : ℚ := -∑ i : Fin (D + 1), d i * (f (r.succAbove i) 0 / f r 0)
      have hex_sa : ∀ m : Fin (D + 2), m ≠ r → ∃ i : Fin (D + 1), r.succAbove i = m :=
        fun _ hm => Fin.exists_succAbove_eq hm
      let c : Fin (D + 2) → ℚ := fun m =>
        if hm : m = r then cr else d (hex_sa m hm).choose
      have hcr : c r = cr := dif_pos rfl
      have hcs : ∀ i : Fin (D + 1), c (r.succAbove i) = d i := fun i => by
        have hne : r.succAbove i ≠ r := Fin.succAbove_ne r i
        change (if hm : r.succAbove i = r then cr else d (hex_sa _ hm).choose) = d i
        rw [dif_neg hne]
        exact congr_arg d (Fin.succAbove_right_injective (hex_sa _ hne).choose_spec)
      refine ⟨c, funext fun j => ?_, ⟨r.succAbove i₀, by rw [hcs]; exact hi₀⟩⟩
      rw [Fin.sum_univ_succAbove _ r, hcr]
      simp only [hcs, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Fin.cases ?_ (fun j' => ?_) j
      · have hmul : cr * f r 0 = -∑ i : Fin (D + 1), d i * f (r.succAbove i) 0 := by
          simp only [cr, neg_mul, Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hr]
        rw [hmul, neg_add_cancel]
      · have hgj : ∑ i : Fin (D + 1), d i * g i j' = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hd j'
        have hsplit : cr * f r j'.succ + ∑ i : Fin (D + 1), d i * f (r.succAbove i) j'.succ =
            ∑ i : Fin (D + 1), d i * g i j' := by
          simp only [g, cr, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
          abel
        rw [hsplit, hgj]

private theorem not_isRegularCoherentGroup_prod : ¬ IsRegularCoherentGroup GG := by
  intro hG
  obtain ⟨res⟩ := hG ℚ isRegularNoetherianRing_rat LZMod finitePresentation_lzMod
  let _ := res.instAdd; let _ := res.instMod; let _ := res.instFinite; let _ := res.instProj
  let d1L : (Fin 4 → QWrap (res.obj 2)) →ₗ[ℚ] QWrap (res.obj 2) :=
    { toFun := fun v => ⟨delta1 fun i => (v i).val⟩
      map_add' := fun u v => QWrap.ext (delta1_add (fun i => (u i).val) (fun i => (v i).val))
      map_smul' := fun c v => QWrap.ext (delta1_qsmul c (fun i => (v i).val)) }
  let d2Q : QWrap (res.obj 3) →ₗ[ℚ] QWrap (res.obj 2) :=
    { toFun := fun x => ⟨res.d 2 x.val⟩
      map_add' := fun x y => QWrap.ext (map_add (res.d 2) x.val y.val)
      map_smul' := fun c x => QWrap.ext ((res.d 2).map_smul (qRat c) x.val) }
  let W : Submodule ℚ (QWrap (res.obj 2)) := LinearMap.range d1L ⊔ LinearMap.range d2Q
  obtain ⟨D, σ, hσ⟩ := Module.Finite.exists_fin' SQᵐᵒᵖ (res.obj 2)
  have hspanW : ∀ p : res.obj 2, ∃ a : Fin D → ℚ,
      W.mkQ ⟨p⟩ = ∑ j : Fin D, a j • W.mkQ ⟨σ (Pi.single j 1)⟩ := by
    intro p
    obtain ⟨u, rfl⟩ := hσ p
    refine ⟨fun j => augG (unop (u j)), ?_⟩
    have hu : u = ∑ j : Fin D, u j • (Pi.single j (1 : SQᵐᵒᵖ) : Fin D → SQᵐᵒᵖ) := by
      ext j; simp [Pi.single_apply]
    have hqsum : (⟨σ u⟩ : QWrap (res.obj 2)) =
        ∑ j : Fin D, (⟨σ (u j • Pi.single j 1)⟩ : QWrap (res.obj 2)) :=
      QWrap.ext (by rw [qwrap_sum_val, ← map_sum, ← hu])
    rw [hqsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let ej : res.obj 2 := σ (Pi.single j 1)
    let qj : ℚ := augG (unop (u j))
    obtain ⟨vj, hvj⟩ := sq_decomp_aug (u j)
    have hsm : (⟨σ (u j • Pi.single j 1)⟩ : QWrap (res.obj 2)) =
        qj • (⟨ej⟩ : QWrap (res.obj 2)) + d1L (fun i => ⟨σ (vj i • Pi.single j 1)⟩) :=
      QWrap.ext <| by
        change σ (u j • Pi.single j 1) =
          qRat qj • ej + delta1 (fun i => σ (vj i • Pi.single j 1))
        have h1 : σ (u j • Pi.single j 1) = u j • ej := map_smul σ (u j) (Pi.single j 1)
        have h2 : ∀ i, σ (vj i • Pi.single j 1) = vj i • ej :=
          fun i => map_smul σ (vj i) (Pi.single j 1)
        rw [h1, hvj, add_smul]
        congr 1
        simp only [delta1, h2, add_smul, smul_smul]; rfl
    have hzd : W.mkQ (d1L fun i => ⟨σ (vj i • Pi.single j 1)⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_sup_left ⟨_, rfl⟩)
    rw [hsm, map_add, hzd, add_zero, map_smul]
  let tPow : ℕ → LZMod := fun m => ⟨MonoidAlgebra.single (Multiplicative.ofAdd (m : ℤ)) 1⟩
  let zVec : ℕ → (Fin 4 → LZMod) := fun m i =>
    match i with
    | 0 => tPow m
    | 1 => -tPow m
    | 2 => -tPow m
    | 3 => tPow m
  have hz_ker : ∀ m : ℕ, delta2 (zVec m) = 0 := by
    intro m
    let tau : LZ := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 - 1
    have hpa : ∀ i : Fin 2, phiAlg (subOne (aGen i)) = tau := fun i => by
      simp [subOne, map_sub, phiAlg_single, phiG_aGen, tau]
    have hpb : ∀ j : Fin 2, phiAlg (subOne (bGen j)) = tau := fun j => by
      simp [subOne, map_sub, phiAlg_single, phiG_bGen, tau]
    funext k
    apply LZMod.ext
    fin_cases k
    · change (tPow m).val * phiAlg (subOne (bGen 0)) +
        (-(tPow m).val) * phiAlg (subOne (bGen 1)) = 0
      simp [hpb]
    · change (-(tPow m).val) * phiAlg (subOne (bGen 0)) +
        (tPow m).val * phiAlg (subOne (bGen 1)) = 0
      simp [hpb]
    · change -((tPow m).val * phiAlg (subOne (aGen 0)) +
        (-(tPow m).val) * phiAlg (subOne (aGen 1))) = 0
      simp [hpa]
    · change -((-(tPow m).val) * phiAlg (subOne (aGen 0)) +
        (tPow m).val * phiAlg (subOne (aGen 1))) = 0
      simp [hpa]
  have hlift : ∀ m : Fin (D + 1), ∃ (p₀ : Fin 4 → res.obj 0) (p₁ : Fin 4 → res.obj 1)
      (p₂ : res.obj 2),
      res.aug ∘ p₀ = zVec m.1 ∧
      (res.d 0) ∘ p₁ = delta2 p₀ ∧
      res.d 1 p₂ = delta1 p₁ := by
    intro m
    choose p₀ hp₀ using fun k : Fin 4 => res.aug_surjective (zVec m.1 k)
    have hp1_ex : ∀ k : Fin 4, ∃ y : res.obj 1, res.d 0 y = delta2 p₀ k := fun k =>
      (res.exact_zero _).mp <| by
        have h1 := congr_fun (delta2_map res.aug p₀) k
        simp only [Function.comp_apply] at h1
        rw [h1, show res.aug ∘ p₀ = zVec m.1 from funext hp₀, hz_ker]; rfl
    choose p₁ hp₁ using hp1_ex
    obtain ⟨p₂, hp₂⟩ := (res.exact_succ 0 (delta1 p₁)).mp <| by
      rw [delta1_map, show res.d 0 ∘ p₁ = delta2 p₀ from funext hp₁, delta1_delta2]
    exact ⟨p₀, p₁, p₂, funext hp₀, funext hp₁, hp₂⟩
  choose p₀ p₁ p₂ hp₀ hp₁ hp₂ using hlift
  choose coords hcoords using fun m : Fin (D + 1) => hspanW (p₂ m)
  obtain ⟨c, hcrel, m₀, hcm₀⟩ := exists_nontrivial_rel_vec D coords
  have hcsum : ∑ m : Fin (D + 1), c m • W.mkQ ⟨p₂ m⟩ = 0 := by
    simp only [hcoords, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul]
    have hj : ∑ m : Fin (D + 1), c m * coords m j = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hcrel j
    rw [hj, zero_smul]
  have hmemW : (∑ m : Fin (D + 1), c m • (⟨p₂ m⟩ : QWrap (res.obj 2))) ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero W]
    change W.mkQ (∑ m : Fin (D + 1), c m • (⟨p₂ m⟩ : QWrap (res.obj 2))) = 0
    rw [map_sum]
    simpa only [map_smul] using hcsum
  obtain ⟨_, ⟨u₂w, rfl⟩, _, ⟨p₃w, rfl⟩, hP2w⟩ := Submodule.mem_sup.mp hmemW
  let u₂ : Fin 4 → res.obj 2 := fun i => (u₂w i).val
  let p₃ : res.obj 3 := p₃w.val
  let P₀ : Fin 4 → res.obj 0 := fun k => ∑ m : Fin (D + 1), qRat (c m) • p₀ m k
  let P₁ : Fin 4 → res.obj 1 := fun k => ∑ m : Fin (D + 1), qRat (c m) • p₁ m k
  let P₂ : res.obj 2 := ∑ m : Fin (D + 1), qRat (c m) • p₂ m
  let Z : Fin 4 → LZMod := fun k => ∑ m : Fin (D + 1), qRat (c m) • zVec m.1 k
  have hP2_eq : delta1 u₂ + res.d 2 p₃ = P₂ := by
    have h1 := congr_arg QWrap.val hP2w
    rw [qwrap_sum_val] at h1
    exact h1
  have hP0_aug : res.aug ∘ P₀ = Z := funext fun k => by
    simp only [Function.comp_apply, P₀, Z, map_sum, map_smul]
    exact Finset.sum_congr rfl fun m _ => congr_arg (qRat (c m) • ·) (congr_fun (hp₀ m) k)
  have hP1_d0 : res.d 0 ∘ P₁ = delta2 P₀ := funext fun k => by
    have h1 : res.d 0 (P₁ k) = ∑ m : Fin (D + 1), qRat (c m) • delta2 (p₀ m) k := by
      simp only [P₁, map_sum, map_smul]
      exact Finset.sum_congr rfl fun m _ => congr_arg (qRat (c m) • ·) (congr_fun (hp₁ m) k)
    change res.d 0 (P₁ k) = delta2 P₀ k
    rw [h1]
    fin_cases k <;>
      simp [delta2, P₀, Finset.smul_sum, smul_add, smul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, smul_smul, qRat_comm]
  have hP2_d1 : res.d 1 P₂ = delta1 P₁ := by
    have h1 : res.d 1 P₂ = ∑ m : Fin (D + 1), qRat (c m) • delta1 (p₁ m) := by
      simp only [P₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun m _ => congr_arg (qRat (c m) • ·) (hp₂ m)
    rw [h1]
    simp [delta1, P₁, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul, qRat_comm]
  have hker1 : delta1 (P₁ - res.d 1 ∘ u₂) = 0 := by
    rw [delta1_sub, ← delta1_map, ← hP2_d1, ← hP2_eq, map_add,
      (res.exact_succ 1 _).mpr ⟨p₃, rfl⟩, add_zero, sub_self]
  obtain ⟨v₁, hv₁⟩ := delta1_proj_exact hker1
  have hker0 : delta2 (P₀ - res.d 0 ∘ v₁) = 0 := by
    rw [delta2_sub, ← delta2_map, hv₁, ← hP1_d0]
    funext k
    simp only [Pi.sub_apply, Function.comp_apply, map_sub,
      (res.exact_succ 0 _).mpr ⟨u₂ k, rfl⟩, sub_zero, sub_self, Pi.zero_apply]
  have hP0_eq : P₀ = res.d 0 ∘ v₁ := sub_eq_zero.mp (delta2_proj_injective hker0)
  have hZ0 : Z 0 = 0 := by
    have h1 := congr_fun hP0_aug 0
    simp only [Function.comp_apply, hP0_eq] at h1
    rw [← h1]
    exact (res.exact_zero _).mpr ⟨v₁ 0, rfl⟩
  have hval_sum : ∀ (s : Finset (Fin (D + 1))) (f : Fin (D + 1) → LZMod),
      (∑ m ∈ s, f m).val = ∑ m ∈ s, (f m).val := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg ((f a).val + ·) ih
  have hcoeff : (Z 0).val.coeff (Multiplicative.ofAdd (m₀.1 : ℤ)) = c m₀ := by
    rw [hval_sum, coeff_finset_sum]
    have hterm : ∀ m : Fin (D + 1),
        (qRat (c m) • zVec m.1 0).val =
          MonoidAlgebra.single (Multiplicative.ofAdd (m.1 : ℤ)) (c m) := fun m => by
      change MonoidAlgebra.single (Multiplicative.ofAdd (m.1 : ℤ)) (1 : ℚ) *
          phiAlg (MonoidAlgebra.single 1 (c m)) = _
      rw [phiAlg_single, map_one, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    classical
    simp only [hterm, coeff_single_eq, Finsupp.single_apply]
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m _ hne
      exact if_neg fun heq => hne (Fin.ext (Int.ofNat.inj (Multiplicative.ofAdd.injective heq)))
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  rw [hZ0] at hcoeff
  exact hcm₀ hcoeff.symm

end Mo235346Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235346.main) :=
  fun h =>
    Mo235346Proof.not_isRegularCoherentGroup_prod
      (h (FreeGroup (Fin 2)) (FreeGroup (Fin 2))
        Mo235346Proof.isRegularCoherentGroup_freeGroup
        Mo235346Proof.isRegularCoherentGroup_freeGroup)
