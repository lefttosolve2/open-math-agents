import OMAStatements.S_mo_405364
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

open OMA.S_mo_405364 TopologicalSpace

noncomputable section

namespace Mathoverflow405364

/-! ### Section 1: Sheaves of `ℂ`-vector spaces, stalks, and Godement injective resolutions -/

section SheafGeneral

variable {Y : Type} [TopologicalSpace Y]

private theorem _root_.OMA.S_mo_405364.SheafHom.ext {F G : ComplexSheaf Y}
    {f g : SheafHom F G} (h : ∀ U, f.app U = g.app U) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem sheafHom_id_app (F : ComplexSheaf Y) (U : Opens Y) (s : F.obj U) :
    (SheafHom.id F).app U s = s := rfl

private theorem sheafHom_comp_app {F G H : ComplexSheaf Y}
    (g : SheafHom G H) (f : SheafHom F G) (U : Opens Y) (s : F.obj U) :
    (g.comp f).app U s = g.app U (f.app U s) := rfl

private theorem sheafHom_zero_app {F G : ComplexSheaf Y} (U : Opens Y) (s : F.obj U) :
    (0 : SheafHom F G).app U s = 0 := rfl

private theorem sheafHom_add_app {F G : ComplexSheaf Y}
    (f g : SheafHom F G) (U : Opens Y) (s : F.obj U) :
    (f + g).app U s = f.app U s + g.app U s := rfl

private theorem sheafHom_neg_app {F G : ComplexSheaf Y}
    (f : SheafHom F G) (U : Opens Y) (s : F.obj U) :
    (-f).app U s = -(f.app U s) := rfl

private theorem sheafHom_sub_app {F G : ComplexSheaf Y}
    (f g : SheafHom F G) (U : Opens Y) (s : F.obj U) :
    (f - g).app U s = f.app U s - g.app U s :=
  (sub_eq_add_neg _ _).symm

private theorem sheafHom_smul_app {F G : ComplexSheaf Y}
    (c : ℂ) (f : SheafHom F G) (U : Opens Y) (s : F.obj U) :
    (c • f).app U s = c • f.app U s := rfl

private theorem sheaf_res_self (F : ComplexSheaf Y) {U : Opens Y} (h : U ≤ U) (s : F.obj U) :
    F.res h s = s := F.res_id U s

private theorem sres_add (F : ComplexSheaf Y) {U V : Opens Y} (h : V ≤ U) (a b : F.obj U) :
    F.res h (a + b) = F.res h a + F.res h b := (F.res h).map_add' a b

private theorem sres_neg (F : ComplexSheaf Y) {U V : Opens Y} (h : V ≤ U) (a : F.obj U) :
    F.res h (-a) = -F.res h a := map_neg (F.res h) a

private theorem sres_zero (F : ComplexSheaf Y) {U V : Opens Y} (h : V ≤ U) :
    F.res h 0 = 0 := map_zero (F.res h)

private theorem sres_smul (F : ComplexSheaf Y) {U V : Opens Y} (h : V ≤ U) (c : ℂ) (a : F.obj U) :
    F.res h (c • a) = c • F.res h a := (F.res h).map_smul' c a

private theorem sapp_add {F G : ComplexSheaf Y} (f : SheafHom F G) (U : Opens Y) (a b : F.obj U) :
    f.app U (a + b) = f.app U a + f.app U b := (f.app U).map_add' a b

private theorem sapp_smul {F G : ComplexSheaf Y} (f : SheafHom F G) (U : Opens Y) (c : ℂ)
    (a : F.obj U) : f.app U (c • a) = c • f.app U a := (f.app U).map_smul' c a

private theorem sapp_zero {F G : ComplexSheaf Y} (f : SheafHom F G) (U : Opens Y) :
    f.app U 0 = 0 := map_zero (f.app U)

private theorem sapp_neg {F G : ComplexSheaf Y} (f : SheafHom F G) (U : Opens Y) (a : F.obj U) :
    f.app U (-a) = -(f.app U a) := map_neg (f.app U) a

private theorem sapp_sub {F G : ComplexSheaf Y} (f : SheafHom F G) (U : Opens Y)
    (a b : F.obj U) : f.app U (a - b) = f.app U a - f.app U b := map_sub (f.app U) a b

private theorem sheaf_locality (F : ComplexSheaf Y) {U : Opens Y} {ι : Type}
    (V : ι → Opens Y) (hcov : (⨆ i, V i) = U) {t₁ t₂ : F.obj U}
    (h : ∀ i, F.res (hcov ▸ le_iSup V i) t₁ = F.res (hcov ▸ le_iSup V i) t₂) :
    t₁ = t₂ := by
  have hcomp : ∀ i j, F.res inf_le_left (F.res (hcov ▸ le_iSup V i) t₂) =
      F.res inf_le_right (F.res (hcov ▸ le_iSup V j) t₂) := fun i j => by
    rw [F.res_comp, F.res_comp]
  obtain ⟨_, _, huniq⟩ := F.isSheaf U ι V hcov (fun i => F.res (hcov ▸ le_iSup V i) t₂) hcomp
  exact (huniq t₁ h).trans (huniq t₂ fun _ => rfl).symm

private theorem sheaf_eq_zero_of_locally_zero (F : ComplexSheaf Y) {U : Opens Y} {t : F.obj U}
    (h : ∀ x : Y, x ∈ U → ∃ (V : Opens Y) (hV : V ≤ U), x ∈ V ∧ F.res hV t = 0) :
    t = 0 := by
  choose V hV hxV hzero using fun p : ↥(U : Set Y) => h p.1 p.2
  have hcov : (⨆ p : ↥(U : Set Y), V p) = U :=
    le_antisymm (iSup_le hV) fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  refine sheaf_locality F V hcov fun p => ?_
  rw [map_zero]; exact hzero p

private theorem sheaf_glue_binary (F : ComplexSheaf Y) {U V₁ V₂ : Opens Y}
    (hcov : V₁ ⊔ V₂ = U) (s₁ : F.obj V₁) (s₂ : F.obj V₂)
    (h12 : F.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁) s₁ = F.res (inf_le_right : V₁ ⊓ V₂ ≤ V₂) s₂) :
    ∃ t : F.obj U,
      F.res (hcov ▸ le_sup_left : V₁ ≤ U) t = s₁ ∧
      F.res (hcov ▸ le_sup_right : V₂ ≤ U) t = s₂ := by
  let W : Bool → Opens Y := fun b => if b then V₂ else V₁
  have hW : (⨆ b : Bool, W b) = U := by
    rw [← hcov]; apply le_antisymm
    · exact iSup_le fun b => by cases b <;> [exact le_sup_left; exact le_sup_right]
    · exact sup_le (le_iSup W false) (le_iSup W true)
  let s : ∀ b : Bool, F.obj (W b) := fun b =>
    match b with | false => s₁ | true => s₂
  have hcomp : ∀ a b : Bool, F.res inf_le_left (s a) = F.res inf_le_right (s b) := by
    intro a b; cases a <;> cases b
    · rfl
    · exact h12
    · have h2 := congrArg (F.res (fun _ h => ⟨h.2, h.1⟩ : V₂ ⊓ V₁ ≤ V₁ ⊓ V₂)) h12.symm
      exact ((F.res_comp _ _ s₂).symm.trans h2).trans (F.res_comp _ _ s₁)
    · rfl
  obtain ⟨t, ht, _⟩ := F.isSheaf U Bool W hW s hcomp
  exact ⟨t, ht false, ht true⟩

private noncomputable def sheaf_surj_of_mono_stalkSurj {F G : ComplexSheaf Y} (f : SheafHom F G)
    (hmono : IsMono f)
    (hsurj : ∀ (x : Y) (U : Opens Y), x ∈ U → ∀ b : G.obj U,
      ∃ (V : Opens Y) (hV : V ≤ U), x ∈ V ∧ ∃ a : F.obj V, f.app V a = G.res hV b)
    (U : Opens Y) (b : G.obj U) : { a : F.obj U // f.app U a = b } := by
  have hloc : ∀ p : ↥(U : Set Y),
      ∃ (V : Opens Y) (hV : V ≤ U), p.1 ∈ V ∧ ∃ a : F.obj V, f.app V a = G.res hV b :=
    fun p => hsurj p.1 U p.2 b
  let V : ↥(U : Set Y) → Opens Y := fun p => (hloc p).choose
  have hV : ∀ p, V p ≤ U := fun p => (hloc p).choose_spec.choose
  have hxV : ∀ p, p.1 ∈ V p := fun p => (hloc p).choose_spec.choose_spec.1
  let a : ∀ p, F.obj (V p) := fun p => (hloc p).choose_spec.choose_spec.2.choose
  have ha : ∀ p, f.app (V p) (a p) = G.res (hV p) b :=
    fun p => (hloc p).choose_spec.choose_spec.2.choose_spec
  have hcov : (⨆ p, V p) = U :=
    le_antisymm (iSup_le hV) fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have hcomp : ∀ p q, F.res inf_le_left (a p) = F.res inf_le_right (a q) := fun p q =>
    hmono (V p ⊓ V q) <| by
      rw [← f.naturality, ← f.naturality, ha p, ha q, G.res_comp, G.res_comp]
  have hex := F.isSheaf U _ V hcov a hcomp
  refine ⟨hex.choose, ?_⟩
  refine sheaf_locality G V hcov fun p => ?_
  rw [f.naturality, hex.choose_spec.1 p, ha p]

private structure SheafIso (F G : ComplexSheaf Y) where
  hom : SheafHom F G
  inv : SheafHom G F
  hom_inv : inv.comp hom = SheafHom.id F
  inv_hom : hom.comp inv = SheafHom.id G

private def zeroSheaf (Y : Type) [TopologicalSpace Y] : ComplexSheaf Y where
  obj _ := PUnit
  res _ := 0
  res_id _ s := Subsingleton.elim _ s
  res_comp _ _ _ := rfl
  isSheaf _ _ _ _ _ _ :=
    ⟨PUnit.unit, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

private theorem zeroSheaf_isZero : IsZeroSheaf (zeroSheaf Y) :=
  fun _ s => match s with | PUnit.unit => rfl

private theorem isInjective_of_isZero {F : ComplexSheaf Y} (hF : IsZeroSheaf F) :
    IsInjective F := fun _ _ _ _ _ =>
  ⟨0, SheafHom.ext fun U => LinearMap.ext fun _ => hF U _⟩

private def prodSheaf (F G : ComplexSheaf Y) : ComplexSheaf Y where
  obj U := F.obj U × G.obj U
  res h := LinearMap.prodMap (F.res h) (G.res h)
  res_id U s := Prod.ext (F.res_id U s.1) (G.res_id U s.2)
  res_comp h1 h2 s := Prod.ext (F.res_comp h1 h2 s.1) (G.res_comp h1 h2 s.2)
  isSheaf U ι V hcov s hcomp := by
    obtain ⟨t₁, ht₁, hu₁⟩ := F.isSheaf U ι V hcov (fun i => (s i).1)
      fun i j => congrArg Prod.fst (hcomp i j)
    obtain ⟨t₂, ht₂, hu₂⟩ := G.isSheaf U ι V hcov (fun i => (s i).2)
      fun i j => congrArg Prod.snd (hcomp i j)
    refine ⟨(t₁, t₂), fun i => Prod.ext (ht₁ i) (ht₂ i), fun t ht => Prod.ext ?_ ?_⟩
    · exact hu₁ t.1 fun i => congrArg Prod.fst (ht i)
    · exact hu₂ t.2 fun i => congrArg Prod.snd (ht i)

private def prodFst (F G : ComplexSheaf Y) : SheafHom (prodSheaf F G) F where
  app U := LinearMap.fst ℂ (F.obj U) (G.obj U)
  naturality _ _ := rfl

private def prodSnd (F G : ComplexSheaf Y) : SheafHom (prodSheaf F G) G where
  app U := LinearMap.snd ℂ (F.obj U) (G.obj U)
  naturality _ _ := rfl

private def prodInl (F G : ComplexSheaf Y) : SheafHom F (prodSheaf F G) where
  app U := LinearMap.inl ℂ (F.obj U) (G.obj U)
  naturality h _ := Prod.ext rfl (map_zero (G.res h))

private def prodInr (F G : ComplexSheaf Y) : SheafHom G (prodSheaf F G) where
  app U := LinearMap.inr ℂ (F.obj U) (G.obj U)
  naturality h _ := Prod.ext (map_zero (F.res h)) rfl

private def prodMk {A F G : ComplexSheaf Y} (f : SheafHom A F) (g : SheafHom A G) :
    SheafHom A (prodSheaf F G) where
  app U := LinearMap.prod (f.app U) (g.app U)
  naturality h s := Prod.ext (f.naturality h s) (g.naturality h s)

private theorem prodSheaf_isInjective {F G : ComplexSheaf Y}
    (hF : IsInjective F) (hG : IsInjective G) : IsInjective (prodSheaf F G) := by
  intro A B i hi f
  obtain ⟨g₁, hg₁⟩ := hF A B i hi ((prodFst F G).comp f)
  obtain ⟨g₂, hg₂⟩ := hG A B i hi ((prodSnd F G).comp f)
  refine ⟨prodMk g₁ g₂, SheafHom.ext fun U => LinearMap.ext fun s => Prod.ext ?_ ?_⟩
  · exact congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) hg₁)) s
  · exact congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) hg₂)) s

private def kerSheaf {F G : ComplexSheaf Y} (f : SheafHom F G) : ComplexSheaf Y where
  obj U := LinearMap.ker (f.app U)
  res h :=
    { toFun := fun s => ⟨F.res h s.1, LinearMap.mem_ker.mpr <| by
        rw [← f.naturality, LinearMap.mem_ker.mp s.2, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add (F.res h) a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul (F.res h) c a.1) }
  res_id U s := Subtype.ext (F.res_id U s.1)
  res_comp h1 h2 s := Subtype.ext (F.res_comp h1 h2 s.1)
  isSheaf U ι V hcov s hcomp := by
    obtain ⟨t, ht, huniq⟩ := F.isSheaf U ι V hcov (fun i => (s i).1)
      fun i j => congrArg Subtype.val (hcomp i j)
    have hker : t ∈ LinearMap.ker (f.app U) := LinearMap.mem_ker.mpr <|
      sheaf_locality G V hcov fun i => by
        rw [f.naturality, ht i, LinearMap.mem_ker.mp (s i).2, map_zero]
    exact ⟨⟨t, hker⟩, fun i => Subtype.ext (ht i),
      fun t' ht' => Subtype.ext (huniq t'.1 fun i => congrArg Subtype.val (ht' i))⟩

private def kerSub {F G : ComplexSheaf Y} (f : SheafHom F G) : SheafHom (kerSheaf f) F where
  app U := (LinearMap.ker (f.app U)).subtype
  naturality _ _ := rfl

private theorem kerSub_isMono {F G : ComplexSheaf Y} (f : SheafHom F G) : IsMono (kerSub f) :=
  fun _ _ _ h => Subtype.ext h

/-- Key extension lemma: if `A →f B →g C` is stalk-exact, `I` is injective, and `k : B → I`
vanishes on `f`, then `k` factors as `h ∘ g` for some `h : C → I`. -/
private theorem extend_of_stalkExact {A B C I : ComplexSheaf Y}
    (f : SheafHom A B) (g : SheafHom B C) (D : ComplexSheaf Y) (e : SheafHom C D)
    (hfg : IsStalkExact f g) (hge : IsStalkExact g e)
    (hI : IsInjective I) (k : SheafHom B I) (hkf : k.comp f = 0) :
    ∃ h : SheafHom C I, h.comp g = k := by
  have hk_zero : ∀ (U : Opens Y) (b : B.obj U), g.app U b = 0 → k.app U b = 0 := by
    intro U b hb
    refine sheaf_eq_zero_of_locally_zero I fun x hx => ?_
    obtain ⟨V, hV, hxV, a, ha⟩ := hfg.2 x U hx b hb
    refine ⟨V, hV, hxV, ?_⟩
    rw [k.naturality, ← ha]
    exact congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app V) hkf)) a
  have hbar_ex : ∀ (U : Opens Y) (z : (kerSheaf e).obj U),
      ∃! y : I.obj U, ∀ (V : Opens Y) (hV : V ≤ U) (b : B.obj V),
        g.app V b = C.res hV (Subtype.val z) → I.res hV y = k.app V b := by
    intro U z
    have hloc : ∀ p : ↥(U : Set Y),
        ∃ (V : Opens Y) (hV : V ≤ U), p.1 ∈ V ∧
          ∃ b : B.obj V, g.app V b = C.res hV (Subtype.val z) :=
      fun p => hge.2 p.1 U p.2 (Subtype.val z) (LinearMap.mem_ker.mp (Subtype.property z))
    choose V hV hxV b hb using hloc
    have hcov : (⨆ p, V p) = U :=
      le_antisymm (iSup_le hV) fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    have hcomp : ∀ p q, I.res inf_le_left (k.app (V p) (b p)) =
        I.res inf_le_right (k.app (V q) (b q)) := fun p q => by
      rw [k.naturality, k.naturality, ← sub_eq_zero, ← map_sub]
      refine hk_zero (V p ⊓ V q) _ ?_
      rw [map_sub, ← g.naturality, ← g.naturality, hb p, hb q, C.res_comp, C.res_comp, sub_self]
    obtain ⟨y, hy, _⟩ := I.isSheaf U _ V hcov (fun p => k.app (V p) (b p)) hcomp
    have hprop : ∀ (W : Opens Y) (hW : W ≤ U) (b' : B.obj W),
        g.app W b' = C.res hW (Subtype.val z) → I.res hW y = k.app W b' := by
      intro W hW b' hb'
      let WV : ↥(U : Set Y) → Opens Y := fun p => W ⊓ V p
      have hWV : (⨆ p, WV p) = W := le_antisymm (iSup_le fun _ => inf_le_left) fun x hx => by
        have hxU : x ∈ U := hW hx
        exact Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx, hxV ⟨x, hxU⟩⟩
      refine sheaf_locality I WV hWV fun p => ?_
      have h1 : I.res (hWV ▸ le_iSup WV p : WV p ≤ W) (I.res hW y) =
          I.res (inf_le_right : W ⊓ V p ≤ V p) (k.app (V p) (b p)) := by
        rw [I.res_comp, ← hy p, I.res_comp]
      rw [h1, k.naturality, k.naturality, ← sub_eq_zero, ← map_sub]
      refine hk_zero (W ⊓ V p) _ ?_
      rw [map_sub, ← g.naturality, ← g.naturality, hb p, hb', C.res_comp, C.res_comp, sub_self]
    refine ⟨y, hprop, fun y' hy' => sheaf_locality I V hcov fun p => ?_⟩
    rw [hy p, hy' (V p) (hV p) (b p) (hb p)]
  let bar : SheafHom (kerSheaf e) I :=
    { app := fun U =>
        { toFun := fun z => (hbar_ex U z).choose
          map_add' := fun z₁ z₂ => (hbar_ex U (z₁ + z₂)).unique
            (hbar_ex U (z₁ + z₂)).choose_spec.1 fun V hV b hb => by
              change I.res hV ((hbar_ex U z₁).choose + (hbar_ex U z₂).choose) = k.app V b
              rw [map_add]
              refine eq_of_sub_eq_zero <| sheaf_eq_zero_of_locally_zero I fun x hx => ?_
              obtain ⟨W₁, hW₁, hx₁, b₁, hb₁⟩ :=
                hge.2 x V hx (C.res hV (Subtype.val z₁)) <| by
                  rw [← e.naturality, LinearMap.mem_ker.mp (Subtype.property z₁), map_zero]
              have hres2 : e.app W₁ (C.res (hW₁.trans hV) (Subtype.val z₂)) = 0 := by
                rw [← e.naturality, LinearMap.mem_ker.mp (Subtype.property z₂), map_zero]
              obtain ⟨W, hW, hxW, b₂, hb₂⟩ := hge.2 x W₁ hx₁ _ hres2
              refine ⟨W, hW.trans hW₁, hxW, ?_⟩
              have hWW : W ≤ U := (hW.trans hW₁).trans hV
              have h1 := (hbar_ex U z₁).choose_spec.1 W hWW (B.res hW b₁) (by
                rw [← g.naturality, hb₁, C.res_comp, C.res_comp])
              have h2 := (hbar_ex U z₂).choose_spec.1 W hWW b₂ (by rw [hb₂, C.res_comp])
              have hdiff : k.app W (B.res hW b₁ + b₂) = k.app W (B.res (hW.trans hW₁) b) := by
                rw [← sub_eq_zero, ← map_sub]
                refine hk_zero W _ ?_
                rw [map_sub, map_add, ← g.naturality, ← g.naturality, hb₁, hb₂, hb]
                change C.res hW (C.res hW₁ (C.res hV (Subtype.val z₁))) +
                    C.res hW (C.res (hW₁.trans hV) (Subtype.val z₂)) -
                    C.res (hW.trans hW₁) (C.res hV (Subtype.val z₁ + Subtype.val z₂)) = 0
                rw [C.res_comp, C.res_comp, C.res_comp, C.res_comp, map_add, sub_self]
              have htarget : I.res (hW.trans hW₁)
                  (I.res hV (hbar_ex U z₁).choose + I.res hV (hbar_ex U z₂).choose - k.app V b) =
                  0 := by
                rw [map_sub, map_add, I.res_comp, I.res_comp, h1, h2, ← map_add, hdiff,
                  k.naturality, sub_self]
              exact htarget
          map_smul' := fun c z => (hbar_ex U (c • z)).unique
            (hbar_ex U (c • z)).choose_spec.1 fun V hV b hb => by
              change I.res hV (c • (hbar_ex U z).choose) = k.app V b
              rw [map_smul]
              refine eq_of_sub_eq_zero <| sheaf_eq_zero_of_locally_zero I fun x hx => ?_
              obtain ⟨W, hW, hxW, b₁, hb₁⟩ := hge.2 x V hx (C.res hV (Subtype.val z)) <| by
                rw [← e.naturality, LinearMap.mem_ker.mp (Subtype.property z), map_zero]
              refine ⟨W, hW, hxW, ?_⟩
              have h1 := (hbar_ex U z).choose_spec.1 W (hW.trans hV) b₁
                (by rw [hb₁, C.res_comp])
              rw [map_sub, map_smul, I.res_comp, h1, ← map_smul, k.naturality, ← map_sub]
              refine hk_zero W _ ?_
              have hcs : C.res (hW.trans hV) (Subtype.val (c • z)) =
                  c • C.res (hW.trans hV) (Subtype.val z) :=
                sres_smul C (hW.trans hV) c (Subtype.val z)
              rw [map_sub, map_smul, hb₁, ← g.naturality, hb]
              exact sub_eq_zero.mpr (((C.res_comp hW hV _).trans
                (hcs.trans (congrArg (c • ·) (C.res_comp hW hV _).symm))).symm) }
      naturality := fun {U V} hUV z => ((hbar_ex V ((kerSheaf e).res hUV z)).unique
        (hbar_ex V _).choose_spec.1 fun W hW b hb => by
          rw [I.res_comp]
          exact (hbar_ex U z).choose_spec.1 W (hW.trans hUV) b
            (by rw [hb]; exact C.res_comp hW hUV (Subtype.val z))).symm }
  obtain ⟨h, hh⟩ := hI (kerSheaf e) C (kerSub e) (kerSub_isMono e) bar
  refine ⟨h, SheafHom.ext fun U => LinearMap.ext fun b => ?_⟩
  have hgb : g.app U b ∈ LinearMap.ker (e.app U) := LinearMap.mem_ker.mpr <|
    congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app U) hge.1)) b
  have h1 : h.app U (g.app U b) = bar.app U ⟨g.app U b, hgb⟩ :=
    (congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app U) hh)) ⟨g.app U b, hgb⟩).symm
  rw [sheafHom_comp_app, h1]
  have h2 := (hbar_ex U ⟨g.app U b, hgb⟩).choose_spec.1 U (le_refl U) b (C.res_id U _).symm
  rwa [I.res_id] at h2

private theorem extend_of_stalkSurj {A B C I : ComplexSheaf Y}
    (f : SheafHom A B) (g : SheafHom B C) (hfg : IsStalkExact f g)
    (hsurj : ∀ (x : Y) (U : Opens Y), x ∈ U → ∀ c : C.obj U,
      ∃ (V : Opens Y) (hV : V ≤ U), x ∈ V ∧ ∃ b : B.obj V, g.app V b = C.res hV c)
    (hI : IsInjective I) (k : SheafHom B I) (hkf : k.comp f = 0) :
    ∃ h : SheafHom C I, h.comp g = k :=
  extend_of_stalkExact f g (zeroSheaf Y) 0 hfg ⟨rfl, fun x U hx c _ => hsurj x U hx c⟩ hI k hkf

/-! #### Stalks and Godement injective/flasque resolutions -/

private structure GermPre (F : ComplexSheaf Y) (x : Y) where
  U : Opens Y
  hx : x ∈ U
  sec : F.obj U

private def GermRel (F : ComplexSheaf Y) (x : Y) (p q : GermPre F x) : Prop :=
  ∃ (W : Opens Y) (hWp : W ≤ p.U) (hWq : W ≤ q.U), x ∈ W ∧ F.res hWp p.sec = F.res hWq q.sec

private instance germSetoid (F : ComplexSheaf Y) (x : Y) : Setoid (GermPre F x) where
  r := GermRel F x
  iseqv :=
    { refl := fun p => ⟨p.U, le_refl _, le_refl _, p.hx, rfl⟩
      symm := fun ⟨W, hp, hq, hx, he⟩ => ⟨W, hq, hp, hx, he.symm⟩
      trans := fun ⟨W₁, hp, hq₁, hx₁, he₁⟩ ⟨W₂, hq₂, hr, hx₂, he₂⟩ =>
        ⟨W₁ ⊓ W₂, inf_le_left.trans hp, inf_le_right.trans hr, ⟨hx₁, hx₂⟩, by
          rw [← F.res_comp inf_le_left hp, he₁, F.res_comp,
            ← F.res_comp inf_le_right hr, ← he₂, F.res_comp]⟩ }

private abbrev Stalk (F : ComplexSheaf Y) (x : Y) : Type :=
  Quotient (germSetoid F x)

private def germAdd {F : ComplexSheaf Y} {x : Y} (p q : GermPre F x) : GermPre F x :=
  ⟨p.U ⊓ q.U, ⟨p.hx, q.hx⟩, F.res inf_le_left p.sec + F.res inf_le_right q.sec⟩

private def germNeg {F : ComplexSheaf Y} {x : Y} (p : GermPre F x) : GermPre F x :=
  ⟨p.U, p.hx, -p.sec⟩

private def germSmul {F : ComplexSheaf Y} {x : Y} (c : ℂ) (p : GermPre F x) : GermPre F x :=
  ⟨p.U, p.hx, c • p.sec⟩

private def germZero (F : ComplexSheaf Y) (x : Y) : GermPre F x :=
  ⟨⊤, trivial, 0⟩

private noncomputable instance instStalkAddCommGroup (F : ComplexSheaf Y) (x : Y) :
    AddCommGroup (Stalk F x) where
  zero := Quotient.mk _ (germZero F x)
  add := Quotient.lift₂ (fun p q => Quotient.mk _ (germAdd p q))
    fun p₁ q₁ p₂ q₂ ⟨W₁, hp₁, hp₂, hx₁, he₁⟩ ⟨W₂, hq₁, hq₂, hx₂, he₂⟩ =>
      Quotient.sound ⟨W₁ ⊓ W₂,
        fun _ h => ⟨hp₁ h.1, hq₁ h.2⟩, fun _ h => ⟨hp₂ h.1, hq₂ h.2⟩, ⟨hx₁, hx₂⟩, by
        let h1 : W₁ ⊓ W₂ ≤ W₁ := inf_le_left
        let h2 : W₁ ⊓ W₂ ≤ W₂ := inf_le_right
        have hL : F.res (h1.trans hp₁) p₁.sec = F.res (h1.trans hp₂) p₂.sec :=
          ((F.res_comp h1 hp₁ _).symm.trans (congrArg _ he₁)).trans (F.res_comp h1 hp₂ _)
        have hR : F.res (h2.trans hq₁) q₁.sec = F.res (h2.trans hq₂) q₂.sec :=
          ((F.res_comp h2 hq₁ _).symm.trans (congrArg _ he₂)).trans (F.res_comp h2 hq₂ _)
        exact (sres_add F _ _ _).trans
          ((congrArg₂ (· + ·) ((F.res_comp _ _ _).trans hL) ((F.res_comp _ _ _).trans hR)).trans
            ((congrArg₂ (· + ·) (F.res_comp _ _ _).symm (F.res_comp _ _ _).symm).trans
              (sres_add F _ _ _).symm))⟩
  neg := Quotient.lift (fun p => Quotient.mk _ (germNeg p))
    fun p q ⟨W, hp, hq, hx, he⟩ => Quotient.sound ⟨W, hp, hq, hx,
      (sres_neg F hp p.sec).trans ((congrArg Neg.neg he).trans (sres_neg F hq q.sec).symm)⟩
  nsmul n := Quotient.lift (fun p => Quotient.mk _ (germSmul (n : ℂ) p))
    fun p q ⟨W, hp, hq, hx, he⟩ => Quotient.sound ⟨W, hp, hq, hx,
      (sres_smul F hp _ p.sec).trans ((congrArg _ he).trans (sres_smul F hq _ q.sec).symm)⟩
  zsmul n := Quotient.lift (fun p => Quotient.mk _ (germSmul (n : ℂ) p))
    fun p q ⟨W, hp, hq, hx, he⟩ => Quotient.sound ⟨W, hp, hq, hx,
      (sres_smul F hp _ p.sec).trans ((congrArg _ he).trans (sres_smul F hq _ q.sec).symm)⟩
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound
    ⟨(p.U ⊓ q.U) ⊓ r.U, le_refl _,
      fun _ h => ⟨h.1.1, h.1.2, h.2⟩, ⟨⟨p.hx, q.hx⟩, r.hx⟩,
      (F.res_id _ _).trans
        ((congrArg (· + _) ((sres_add F _ _ _).trans
            (congrArg₂ (· + ·) (F.res_comp _ _ _) (F.res_comp _ _ _)))).trans
          ((add_assoc _ _ _).trans
            ((sres_add F _ _ _).trans
              (congrArg₂ (· + ·) (F.res_comp _ _ _)
                ((F.res_comp _ _ _).trans ((sres_add F _ _ _).trans
                  (congrArg₂ (· + ·) (F.res_comp _ _ _) (F.res_comp _ _ _)))))).symm))⟩
  zero_add a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, fun _ h => ⟨trivial, h⟩, le_refl _, p.hx,
      (sres_add F _ _ _).trans
        ((congrArg₂ (· + ·) ((F.res_comp _ _ _).trans (sres_zero F _)) (F.res_comp _ _ _)).trans
          (zero_add _))⟩
  add_zero a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, fun _ h => ⟨h, trivial⟩, le_refl _, p.hx,
      (sres_add F _ _ _).trans
        ((congrArg₂ (· + ·) (F.res_comp _ _ _) ((F.res_comp _ _ _).trans (sres_zero F _))).trans
          (add_zero _))⟩
  add_comm a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ⟨p.U ⊓ q.U, le_refl _, fun _ h => ⟨h.2, h.1⟩, ⟨p.hx, q.hx⟩,
      (F.res_id _ _).trans ((add_comm _ _).trans
        ((sres_add F _ _ _).trans
          (congrArg₂ (· + ·) (F.res_comp _ _ _) (F.res_comp _ _ _))).symm)⟩
  neg_add_cancel a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, fun _ h => ⟨h, h⟩, le_top, p.hx,
      (sres_add F _ _ _).trans
        ((congrArg₂ (· + ·) ((F.res_comp _ _ _).trans (F.res_id _ _))
            ((F.res_comp _ _ _).trans (F.res_id _ _))).trans
          ((neg_add_cancel p.sec).trans (sres_zero F _).symm))⟩
  nsmul_zero a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_top, p.hx,
      (F.res_id _ _).trans (((congrArg (· • p.sec) Nat.cast_zero).trans (zero_smul ℂ p.sec)).trans
        (sres_zero F _).symm)⟩
  nsmul_succ n a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, fun _ h => ⟨h, h⟩, p.hx,
      (F.res_id _ _).trans
        (((congrArg (· • p.sec) (Nat.cast_succ n)).trans
            ((add_smul (n : ℂ) 1 p.sec).trans (congrArg (_ + ·) (one_smul ℂ p.sec)))).trans
          ((sres_add F _ _ _).trans
            (congrArg₂ (· + ·) ((F.res_comp _ _ _).trans (F.res_id _ _))
              ((F.res_comp _ _ _).trans (F.res_id _ _)))).symm)⟩
  zsmul_zero' a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_top, p.hx,
      (F.res_id _ _).trans (((congrArg (· • p.sec) Int.cast_zero).trans (zero_smul ℂ p.sec)).trans
        (sres_zero F _).symm)⟩
  zsmul_succ' n a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, fun _ h => ⟨h, h⟩, p.hx,
      (F.res_id _ _).trans
        (((congrArg (· • p.sec) (Nat.cast_succ n)).trans
            ((add_smul (n : ℂ) 1 p.sec).trans (congrArg (_ + ·) (one_smul ℂ p.sec)))).trans
          ((sres_add F _ _ _).trans
            (congrArg₂ (· + ·) ((F.res_comp _ _ _).trans (F.res_id _ _))
              ((F.res_comp _ _ _).trans (F.res_id _ _)))).symm)⟩
  zsmul_neg' n a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_refl _, p.hx,
      congrArg (F.res (le_refl p.U))
        ((congrArg (· • p.sec) (Int.cast_negSucc n)).trans (neg_smul ((n + 1 : ℕ) : ℂ) p.sec))⟩

private noncomputable instance instStalkModule (F : ComplexSheaf Y) (x : Y) :
    Module ℂ (Stalk F x) where
  smul c := Quotient.lift (fun p => Quotient.mk _ (germSmul c p))
    fun p q ⟨W, hp, hq, hx, he⟩ => Quotient.sound ⟨W, hp, hq, hx,
      (sres_smul F hp c p.sec).trans ((congrArg (c • ·) he).trans (sres_smul F hq c q.sec).symm)⟩
  one_smul a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_refl _, p.hx, congrArg (F.res _) (one_smul ℂ p.sec)⟩
  mul_smul c₁ c₂ a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_refl _, p.hx, congrArg (F.res _) (mul_smul c₁ c₂ p.sec)⟩
  smul_zero c := Quotient.sound
    ⟨⊤, le_refl _, le_refl _, trivial, congrArg (F.res _) (smul_zero c : c • (0 : F.obj ⊤) = 0)⟩
  smul_add c a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ⟨p.U ⊓ q.U, le_refl _, le_refl _, ⟨p.hx, q.hx⟩,
      congrArg (F.res _) ((smul_add c _ _).trans
        (congrArg₂ (· + ·) (sres_smul F _ c p.sec).symm (sres_smul F _ c q.sec).symm))⟩
  add_smul c₁ c₂ a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, fun _ h => ⟨h, h⟩, p.hx,
      (F.res_id _ _).trans ((add_smul c₁ c₂ p.sec).trans
        ((sres_add F _ _ _).trans
          (congrArg₂ (· + ·) ((F.res_comp _ _ _).trans (F.res_id _ _))
            ((F.res_comp _ _ _).trans (F.res_id _ _)))).symm)⟩
  zero_smul a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_top, p.hx,
      (F.res_id _ _).trans ((zero_smul ℂ p.sec).trans (sres_zero F _).symm)⟩

private noncomputable def germ (F : ComplexSheaf Y) (U : Opens Y) (x : Y) (hx : x ∈ U) :
    F.obj U →ₗ[ℂ] Stalk F x where
  toFun s := Quotient.mk (germSetoid F x) ⟨U, hx, s⟩
  map_add' s₁ s₂ := Quotient.sound ⟨U, le_refl _, fun _ h => ⟨h, h⟩, hx,
    (F.res_id U (s₁ + s₂)).trans ((sres_add F _ _ _).trans
      (congrArg₂ (· + ·) ((F.res_comp _ _ s₁).trans (F.res_id U s₁))
        ((F.res_comp _ _ s₂).trans (F.res_id U s₂)))).symm⟩
  map_smul' _ _ := rfl

private theorem germ_res (F : ComplexSheaf Y) {U V : Opens Y} (h : V ≤ U) (x : Y) (hx : x ∈ V)
    (s : F.obj U) : germ F V x hx (F.res h s) = germ F U x (h hx) s :=
  Quotient.sound ⟨V, le_refl _, h, hx, F.res_id V _⟩

private theorem germ_eq_zero_iff (F : ComplexSheaf Y) (U : Opens Y) (x : Y) (hx : x ∈ U)
    (s : F.obj U) :
    germ F U x hx s = 0 ↔ ∃ (V : Opens Y) (hV : V ≤ U), x ∈ V ∧ F.res hV s = 0 := by
  constructor
  · intro h
    obtain ⟨W, hW, _, hxW, he⟩ := Quotient.exact h
    exact ⟨W, hW, hxW, he.trans (map_zero _)⟩
  · rintro ⟨V, hV, hxV, he⟩
    exact Quotient.sound ⟨V, hV, le_top, hxV, he.trans (map_zero _).symm⟩

private noncomputable def stalkMap {F G : ComplexSheaf Y} (f : SheafHom F G) (x : Y) :
    Stalk F x →ₗ[ℂ] Stalk G x where
  toFun := Quotient.lift (fun p => germ G p.U x p.hx (f.app p.U p.sec))
    fun p q ⟨W, hp, hq, hx, he⟩ => Quotient.sound ⟨W, hp, hq, hx, by
      rw [f.naturality, f.naturality, he]⟩
  map_add' a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ⟨p.U ⊓ q.U, le_refl _, le_refl _, ⟨p.hx, q.hx⟩,
      congrArg (G.res _) ((sapp_add f _ _ _).trans
        (congrArg₂ (· + ·) (f.naturality _ p.sec).symm (f.naturality _ q.sec).symm))⟩
  map_smul' c a := Quotient.inductionOn a fun p => Quotient.sound
    ⟨p.U, le_refl _, le_refl _, p.hx, congrArg (G.res _) (sapp_smul f p.U c p.sec)⟩

private theorem stalkMap_germ {F G : ComplexSheaf Y} (f : SheafHom F G)
    (U : Opens Y) (x : Y) (hx : x ∈ U) (s : F.obj U) :
    stalkMap f x (germ F U x hx s) = germ G U x hx (f.app U s) := rfl

private theorem stalkMap_injective {F G : ComplexSheaf Y} (f : SheafHom F G) (hf : IsMono f)
    (x : Y) : Function.Injective (stalkMap f x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using Quotient.inductionOn with
  | h p =>
    obtain ⟨V, hV, hxV, he⟩ := (germ_eq_zero_iff G p.U x p.hx _).mp ha
    rw [f.naturality] at he
    exact (germ_eq_zero_iff F p.U x p.hx p.sec).mpr
      ⟨V, hV, hxV, hf V (he.trans (map_zero _).symm)⟩

/-- Product of skyscraper sheaves `U ↦ ∀ x ∈ U, M x`: both injective and flasque. -/
private def skyProd (M : Y → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)] :
    ComplexSheaf Y where
  obj U := ∀ (x : Y), PLift (x ∈ U) → M x
  res h :=
    { toFun := fun s x hx => s x ⟨h hx.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  isSheaf U ι V hcov s hcomp := by
    have hmem : ∀ (x : Y), x ∈ U → ∃ i : ι, x ∈ V i := fun x hx =>
      Opens.mem_iSup.mp (hcov.symm ▸ hx)
    refine ⟨fun x hx => s (hmem x hx.down).choose x ⟨(hmem x hx.down).choose_spec⟩,
      fun i => funext fun x => funext fun hx => ?_,
      fun t ht => funext fun x => funext fun hx => ?_⟩
    · let j := (hmem x (hcov ▸ le_iSup V i hx.down)).choose
      have hj : x ∈ V j := (hmem x (hcov ▸ le_iSup V i hx.down)).choose_spec
      exact congrFun (congrFun (hcomp j i) x) ⟨⟨hj, hx.down⟩⟩
    · let j := (hmem x hx.down).choose
      have hj : x ∈ V j := (hmem x hx.down).choose_spec
      exact congrFun (congrFun (ht j) x) ⟨hj⟩

private theorem skyProd_isInjective (M : Y → Type)
    [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)] :
    IsInjective (skyProd M) := by
  intro A B i hi f
  have hfx : ∀ x : Y, ∃ gx : Stalk B x →ₗ[ℂ] M x,
      ∀ (U : Opens Y) (hx : x ∈ U) (a : A.obj U),
        gx (germ B U x hx (i.app U a)) = f.app U a x ⟨hx⟩ := by
    intro x
    let fx : Stalk A x →ₗ[ℂ] M x :=
      { toFun := Quotient.lift (fun p => f.app p.U p.sec x ⟨p.hx⟩)
          fun p q ⟨W, hp, hq, hxW, he⟩ => by
            have h1 := congrFun (congrFun (f.naturality hp p.sec) x) ⟨hxW⟩
            have h2 := congrFun (congrFun (f.naturality hq q.sec) x) ⟨hxW⟩
            have h3 : f.app W (A.res hp p.sec) x ⟨hxW⟩ = f.app W (A.res hq q.sec) x ⟨hxW⟩ := by
              rw [he]
            exact h1.trans (h3.trans h2.symm)
        map_add' := fun a b => Quotient.inductionOn₂ a b fun p q => by
          have h1 := congrFun (congrFun (f.naturality (inf_le_left : p.U ⊓ q.U ≤ p.U) p.sec) x)
            ⟨⟨p.hx, q.hx⟩⟩
          have h2 := congrFun (congrFun (f.naturality (inf_le_right : p.U ⊓ q.U ≤ q.U) q.sec) x)
            ⟨⟨p.hx, q.hx⟩⟩
          exact (congrFun (congrFun (sapp_add f (p.U ⊓ q.U) _ _) x) ⟨⟨p.hx, q.hx⟩⟩).trans
            (congrArg₂ (· + ·) h1.symm h2.symm)
        map_smul' := fun c a => Quotient.inductionOn a fun p =>
          congrFun (congrFun (sapp_smul f p.U c p.sec) x) ⟨p.hx⟩ }
    obtain ⟨ret, hret⟩ := (stalkMap i x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (stalkMap_injective i hi x))
    refine ⟨fx.comp ret, fun U hx a => ?_⟩
    have hr : ret (stalkMap i x (germ A U x hx a)) = germ A U x hx a :=
      LinearMap.congr_fun hret (germ A U x hx a)
    change fx (ret (stalkMap i x (germ A U x hx a))) = _
    rw [hr]; rfl
  choose gx hgx using hfx
  refine ⟨{ app := fun U =>
              { toFun := fun b x hx => gx x (germ B U x hx.down b)
                map_add' := fun b₁ b₂ => funext fun x => funext fun hx => by
                  simp only [map_add]; rfl
                map_smul' := fun c b => funext fun x => funext fun hx => by
                  simp only [map_smul]; rfl }
            naturality := fun h b => funext fun x => funext fun hx => by
              change gx x _ = gx x _; rw [germ_res] }, ?_⟩
  exact SheafHom.ext fun U => LinearMap.ext fun a => funext fun x => funext fun hx =>
    (hgx x U hx.down a).symm

private def IsFlasque (F : ComplexSheaf Y) : Prop :=
  ∀ {U V : Opens Y} (h : V ≤ U) (s : F.obj V), ∃ t : F.obj U, F.res h t = s

private theorem skyProd_isFlasque (M : Y → Type)
    [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)] :
    IsFlasque (skyProd M) := by
  classical
  intro U V h s
  refine ⟨fun x _ => if hx : x ∈ V then s x ⟨hx⟩ else 0,
    funext fun x => funext fun hx => dif_pos hx.down⟩

private structure GodementTriple (Y : Type) [TopologicalSpace Y] where
  A : ComplexSheaf Y
  B : ComplexSheaf Y
  f : SheafHom A B

private noncomputable def godementNext (t : GodementTriple Y) : GodementTriple Y :=
  let C : ComplexSheaf Y :=
    skyProd fun x => Stalk t.B x ⧸ LinearMap.range (stalkMap t.f x)
  let g : SheafHom t.B C :=
    { app := fun U =>
        { toFun := fun b x hx => Submodule.Quotient.mk (germ t.B U x hx.down b)
          map_add' := fun b₁ b₂ => funext fun x => funext fun hx => by
            rw [map_add, Submodule.Quotient.mk_add]; rfl
          map_smul' := fun c b => funext fun x => funext fun hx => by
            rw [map_smul, Submodule.Quotient.mk_smul]; rfl }
      naturality := fun h b => funext fun x => funext fun hx =>
        congrArg Submodule.Quotient.mk (germ_res t.B h x hx.down b).symm }
  ⟨t.B, C, g⟩

private theorem godementNext_exact (t : GodementTriple Y) :
    IsStalkExact t.f (godementNext t).f := by
  refine ⟨SheafHom.ext fun U => LinearMap.ext fun a => funext fun x => funext fun hx => ?_,
    fun x U hx b hb => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨germ t.A U x hx.down a, rfl⟩
  · have h0 : Submodule.Quotient.mk (p := LinearMap.range (stalkMap t.f x))
        (germ t.B U x hx b) = 0 := congrFun (congrFun hb x) ⟨hx⟩
    obtain ⟨ga, hga⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    induction ga using Quotient.inductionOn with
    | h p =>
      obtain ⟨W, hWp, hWU, hxW, he⟩ := Quotient.exact hga
      exact ⟨W, hWU, hxW, t.A.res hWp p.sec, by rw [← t.f.naturality, he]⟩

private noncomputable def godementBase (F : ComplexSheaf Y) : GodementTriple Y where
  A := F
  B := skyProd (Stalk F)
  f :=
    { app := fun U =>
        { toFun := fun s x hx => germ F U x hx.down s
          map_add' := fun s₁ s₂ => funext fun _ => funext fun _ => map_add _ s₁ s₂
          map_smul' := fun c s => funext fun _ => funext fun _ => map_smul _ c s }
      naturality := fun h s => funext fun x => funext fun hx => (germ_res F h x hx.down s).symm }

private theorem godementBase_mono (F : ComplexSheaf Y) : IsMono (godementBase F).f := by
  intro U s₁ s₂ h
  refine eq_of_sub_eq_zero <| sheaf_eq_zero_of_locally_zero F fun x hx => ?_
  have h0 : germ F U x hx (s₁ - s₂) = 0 :=
    (map_sub (germ F U x hx) s₁ s₂).trans
      (sub_eq_zero.mpr (congrFun (congrFun h x) ⟨hx⟩))
  exact (germ_eq_zero_iff F U x hx _).mp h0

private noncomputable def godementIter (F : ComplexSheaf Y) : ℕ → GodementTriple Y
  | 0 => godementNext (godementBase F)
  | n + 1 => godementNext (godementIter F n)

private noncomputable def godObj (F : ComplexSheaf Y) (n : ℕ) : ComplexSheaf Y :=
  (godementIter F n).A

private noncomputable def godD (F : ComplexSheaf Y) (n : ℕ) :
    SheafHom (godObj F n) (godObj F (n + 1)) :=
  (godementIter F n).f

private noncomputable def godEta (F : ComplexSheaf Y) : SheafHom F (godObj F 0) :=
  (godementBase F).f

private theorem godementNext_B_inj (t : GodementTriple Y) : IsInjective (godementNext t).B :=
  skyProd_isInjective fun x => Stalk t.B x ⧸ LinearMap.range (stalkMap t.f x)

private theorem godementNext_B_flasque (t : GodementTriple Y) : IsFlasque (godementNext t).B :=
  skyProd_isFlasque fun x => Stalk t.B x ⧸ LinearMap.range (stalkMap t.f x)

private theorem godObj_isInjective (F : ComplexSheaf Y) (n : ℕ) : IsInjective (godObj F n) := by
  cases n with
  | zero => exact skyProd_isInjective (Stalk F)
  | succ k =>
    cases k with
    | zero => exact godementNext_B_inj (godementBase F)
    | succ r => exact godementNext_B_inj (godementIter F r)

private theorem godObj_isFlasque (F : ComplexSheaf Y) (n : ℕ) : IsFlasque (godObj F n) := by
  cases n with
  | zero => exact skyProd_isFlasque (Stalk F)
  | succ k =>
    cases k with
    | zero => exact godementNext_B_flasque (godementBase F)
    | succ r => exact godementNext_B_flasque (godementIter F r)

private theorem godEta_isMono (F : ComplexSheaf Y) : IsMono (godEta F) :=
  godementBase_mono F

private theorem godEta_exact (F : ComplexSheaf Y) : IsStalkExact (godEta F) (godD F 0) :=
  godementNext_exact (godementBase F)

private theorem godD_exact (F : ComplexSheaf Y) (n : ℕ) :
    IsStalkExact (godD F n) (godD F (n + 1)) :=
  godementNext_exact (godementIter F n)

private theorem godD0_ker (F : ComplexSheaf Y) (U : Opens Y) (s : (godObj F 0).obj U)
    (hs : (godD F 0).app U s = 0) : ∃ a : F.obj U, (godEta F).app U a = s := by
  let f : SheafHom F (kerSheaf (godD F 0)) :=
    { app := fun V =>
        { toFun := fun a => ⟨(godEta F).app V a, LinearMap.mem_ker.mpr <|
            congrFun (congrArg DFunLike.coe
              (congrArg (fun m => m.app V) (godEta_exact F).1)) a⟩
          map_add' := fun a b => Subtype.ext (map_add _ a b)
          map_smul' := fun c a => Subtype.ext (map_smul _ c a) }
      naturality := fun h a => Subtype.ext ((godEta F).naturality h a) }
  have hmono : IsMono f := fun V a b h => godEta_isMono F V (congrArg Subtype.val h)
  have hsurj : ∀ (x : Y) (V : Opens Y), x ∈ V → ∀ b : (kerSheaf (godD F 0)).obj V,
      ∃ (W : Opens Y) (hW : W ≤ V), x ∈ W ∧ ∃ a : F.obj W,
        f.app W a = (kerSheaf (godD F 0)).res hW b := fun x V hx b => by
    obtain ⟨W, hW, hxW, a, ha⟩ :=
      (godEta_exact F).2 x V hx (Subtype.val b) (LinearMap.mem_ker.mp (Subtype.property b))
    exact ⟨W, hW, hxW, a, Subtype.ext ha⟩
  obtain ⟨a, ha⟩ := sheaf_surj_of_mono_stalkSurj f hmono hsurj U ⟨s, LinearMap.mem_ker.mpr hs⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-! #### Constant sheaf supported on a subspace `Z ⊆ Y` -/

private def lcRestrict {Z : Set Y} {U V : Opens Y} (h : V ≤ U)
    (f : ↥((U : Set Y) ∩ Z) → ℂ) : ↥((V : Set Y) ∩ Z) → ℂ :=
  fun y => f ⟨y.1, h y.2.1, y.2.2⟩

private theorem lcRestrict_isLC {Z : Set Y} {U V : Opens Y} (h : V ≤ U)
    {f : ↥((U : Set Y) ∩ Z) → ℂ} (hf : IsLocallyConstant f) :
    IsLocallyConstant (lcRestrict h f) :=
  hf.comp_continuous (continuous_subtype_val.subtype_mk fun y => ⟨h y.2.1, y.2.2⟩)

private instance lcAddGroup (α : Type) [TopologicalSpace α] :
    AddCommGroup { f : α → ℂ // IsLocallyConstant f } where
  zero := ⟨0, IsLocallyConstant.const 0⟩
  add f g := ⟨f.1 + g.1, f.2.add g.2⟩
  neg f := ⟨-f.1, f.2.neg⟩
  sub f g := ⟨f.1 - g.1, f.2.sub g.2⟩
  nsmul n f := ⟨n • f.1, f.2.comp (n • ·)⟩
  zsmul n f := ⟨n • f.1, f.2.comp (n • ·)⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

private instance lcModule (α : Type) [TopologicalSpace α] :
    Module ℂ { f : α → ℂ // IsLocallyConstant f } where
  smul c f := ⟨c • f.1, f.2.comp (c • ·)⟩
  one_smul a := Subtype.ext (one_smul ℂ a.1)
  mul_smul c₁ c₂ a := Subtype.ext (mul_smul c₁ c₂ a.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c a b := Subtype.ext (smul_add c a.1 b.1)
  add_smul c₁ c₂ a := Subtype.ext (add_smul c₁ c₂ a.1)
  zero_smul a := Subtype.ext (zero_smul ℂ a.1)

private def constSheafOn (Y : Type) [TopologicalSpace Y] (Z : Set Y) : ComplexSheaf Y where
  obj U := { f : ↥((U : Set Y) ∩ Z) → ℂ // IsLocallyConstant f }
  res h :=
    { toFun := fun f => ⟨lcRestrict h f.1, lcRestrict_isLC h f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  isSheaf U ι V hcov s hcomp := by
    have hmem : ∀ y : ↥((U : Set Y) ∩ Z), ∃ i : ι, y.1 ∈ V i := fun y =>
      Opens.mem_iSup.mp (hcov.symm ▸ y.2.1)
    let tf : ↥((U : Set Y) ∩ Z) → ℂ := fun y =>
      (s (hmem y).choose).1 ⟨y.1, (hmem y).choose_spec, y.2.2⟩
    have htf_eq : ∀ (i : ι) (y : ↥(((V i : Set Y) ∩ Z))),
        tf ⟨y.1, (hcov ▸ le_iSup V i) y.2.1, y.2.2⟩ = (s i).1 y := fun i y => by
      let j := (hmem ⟨y.1, (hcov ▸ le_iSup V i) y.2.1, y.2.2⟩).choose
      have hj : y.1 ∈ V j := (hmem ⟨y.1, (hcov ▸ le_iSup V i) y.2.1, y.2.2⟩).choose_spec
      exact congrFun (congrArg Subtype.val (hcomp j i)) ⟨y.1, ⟨hj, y.2.1⟩, y.2.2⟩
    have htf_lc : IsLocallyConstant tf := by
      rw [IsLocallyConstant.iff_exists_open]
      intro y
      obtain ⟨i, hyi⟩ := hmem y
      obtain ⟨W', hW'o, hyW, hWc⟩ := (s i).2.exists_open ⟨y.1, hyi, y.2.2⟩
      obtain ⟨T, hTo, rfl⟩ := isOpen_induced_iff.mp hW'o
      refine ⟨{ z : ↥((U : Set Y) ∩ Z) | z.1 ∈ (V i : Set Y) ∩ T },
        ((V i).2.inter hTo).preimage continuous_subtype_val, ⟨hyi, hyW⟩, fun z ⟨hzi, hzT⟩ => ?_⟩
      exact (htf_eq i ⟨z.1, hzi, z.2.2⟩).trans
        ((hWc ⟨z.1, hzi, z.2.2⟩ hzT).trans (htf_eq i ⟨y.1, hyi, y.2.2⟩).symm)
    refine ⟨⟨tf, htf_lc⟩, fun i => Subtype.ext (funext (htf_eq i)),
      fun t ht => Subtype.ext (funext fun y => ?_)⟩
    let i := (hmem y).choose
    have hi : y.1 ∈ V i := (hmem y).choose_spec
    exact (congrFun (congrArg Subtype.val (ht i)) ⟨y.1, hi, y.2.2⟩).trans
      (htf_eq i ⟨y.1, hi, y.2.2⟩).symm

private theorem constSheafOn_isConstant (Z : Set Y) :
    IsConstantSheafOn (constSheafOn Y Z) Z :=
  ⟨fun _ => { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun _ _ _ h => Subtype.ext h,
    fun _ f => ⟨fun hf => ⟨Subtype.mk f hf, rfl⟩, fun ⟨s, hs⟩ => hs ▸ Subtype.property s⟩,
    fun _ _ _ => rfl⟩

private noncomputable def isoOfIsConstantSheafOn {F : ComplexSheaf Y} {Z : Set Y}
    (hF : IsConstantSheafOn F Z) : SheafIso F (constSheafOn Y Z) := by
  let φ := hF.choose
  have hinj := hF.choose_spec.1
  have hsurj := hF.choose_spec.2.1
  have hnat : ∀ {U V : Opens Y} (h : V ≤ U) (s : F.obj U) (y : ↥((V : Set Y) ∩ Z)),
      φ V (F.res h s) y = φ U s ⟨y.1, h y.2.1, y.2.2⟩ := hF.choose_spec.2.2
  let hom : SheafHom F (constSheafOn Y Z) :=
    { app := fun U =>
        { toFun := fun s =>
            (⟨φ U s, (hsurj U (φ U s)).mpr ⟨s, rfl⟩⟩ :
              { f : ↥((U : Set Y) ∩ Z) → ℂ // IsLocallyConstant f })
          map_add' := fun a b => Subtype.ext (map_add (φ U) a b)
          map_smul' := fun c a => Subtype.ext (map_smul (φ U) c a) }
      naturality := fun h s => Subtype.ext (funext fun y => (hnat h s y).symm) }
  have hinv_ex : ∀ (U : Opens Y) (g : (constSheafOn Y Z).obj U),
      ∃ s : F.obj U, φ U s = Subtype.val g :=
    fun U g => (hsurj U (Subtype.val g)).mp (Subtype.property g)
  let inv : SheafHom (constSheafOn Y Z) F :=
    { app := fun U =>
        { toFun := fun g => (hinv_ex U g).choose
          map_add' := fun g₁ g₂ => hinj U <| by
            rw [map_add, (hinv_ex U _).choose_spec, (hinv_ex U g₁).choose_spec,
              (hinv_ex U g₂).choose_spec]; rfl
          map_smul' := fun c g => hinj U <| by
            rw [map_smul, (hinv_ex U _).choose_spec, (hinv_ex U g).choose_spec]; rfl }
      naturality := fun {U V} h g => hinj V <| by
        ext y
        have h1 := hnat h (hinv_ex U g).choose y
        have h2 := congrFun (hinv_ex U g).choose_spec ⟨y.1, h y.2.1, y.2.2⟩
        have h3 := congrFun (hinv_ex V ((constSheafOn Y Z).res h g)).choose_spec y
        exact h1.trans (h2.trans h3.symm) }
  refine ⟨hom, inv, SheafHom.ext fun U => LinearMap.ext fun s => hinj U ?_,
    SheafHom.ext fun U => LinearMap.ext fun g => Subtype.ext ?_⟩
  · exact (hinv_ex U (hom.app U s)).choose_spec
  · exact (hinv_ex U g).choose_spec

end SheafGeneral

/-! ### Section 2: Open-interval acyclicity `H^q((u, v); ℂ) = 0` (`q ≥ 1`) -/

private abbrev I01 : Type := ↥(Set.Ioo (0 : ℝ) 1)

private def constI : ComplexSheaf I01 := constSheafOn I01 Set.univ

private noncomputable abbrev EI (n : ℕ) : ComplexSheaf I01 := godObj constI n
private noncomputable abbrev dI (n : ℕ) : SheafHom (EI n) (EI (n + 1)) := godD constI n
private noncomputable abbrev etaI : SheafHom constI (EI 0) := godEta constI

private def subIoo (u v : ℝ) : Opens I01 where
  carrier := { t : I01 | u < t.1 ∧ t.1 < v }
  is_open' := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private def constISec (U : Opens I01) (c : ℂ) : constI.obj U :=
  Subtype.mk (fun _ => c) (IsLocallyConstant.const c)

private theorem subIoo_eq_top : subIoo 0 1 = (⊤ : Opens I01) := by
  ext t; exact ⟨fun _ => trivial, fun _ => t.2⟩

private theorem subIoo_le {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    subIoo u₁ v₁ ≤ subIoo u₂ v₂ :=
  fun _ h => ⟨lt_of_le_of_lt hu h.1, lt_of_lt_of_le h.2 hv⟩

private theorem subIoo_inf (u₁ v₁ u₂ v₂ : ℝ) :
    subIoo u₁ v₁ ⊓ subIoo u₂ v₂ = subIoo (max u₁ u₂) (min v₁ v₂) := by
  ext t; change (u₁ < t.1 ∧ t.1 < v₁) ∧ (u₂ < t.1 ∧ t.1 < v₂) ↔
    max u₁ u₂ < t.1 ∧ t.1 < min v₁ v₂
  rw [max_lt_iff, lt_min_iff]; tauto

private theorem subIoo_sup {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ u₂) (h2 : u₂ < v₁) (h3 : v₁ ≤ v₂) :
    subIoo u₁ v₁ ⊔ subIoo u₂ v₂ = subIoo u₁ v₂ := by
  ext t; change (u₁ < t.1 ∧ t.1 < v₁) ∨ (u₂ < t.1 ∧ t.1 < v₂) ↔ u₁ < t.1 ∧ t.1 < v₂
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨ha, lt_of_lt_of_le hb h3⟩
    · exact ⟨lt_of_le_of_lt h1 ha, hb⟩
  · rintro ⟨ha, hb⟩
    by_cases ht : t.1 < v₁
    · exact Or.inl ⟨ha, ht⟩
    · exact Or.inr ⟨lt_of_lt_of_le h2 (not_lt.mp ht), hb⟩

private theorem constI_subIoo_eq_const {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (s : constI.obj (subIoo u v)) (p : ↥((subIoo u v : Set I01) ∩ Set.univ)) :
    s = constISec (subIoo u v) (Subtype.val s p) := by
  have hpre : IsPreconnected (Set.univ : Set ↥((subIoo u v : Set I01) ∩ Set.univ)) := by
    let g : ℝ → ↥((subIoo u v : Set I01) ∩ Set.univ) := fun x =>
      if hx : x ∈ Set.Ioo u v then
        ⟨⟨x, lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩, hx, trivial⟩
      else p
    have hg : ContinuousOn g (Set.Ioo u v) := by
      have hopen : IsOpen (Set.Ioo u v) := isOpen_Ioo
      rw [continuousOn_open_iff hopen]
      intro W hW
      obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨R, hR, rfl⟩ := isOpen_induced_iff.mp hT
      have heq : Set.Ioo u v ∩ g ⁻¹' (Subtype.val ⁻¹' (Subtype.val ⁻¹' R)) =
          Set.Ioo u v ∩ R := by
        ext x; constructor
        · rintro ⟨hx, hgx⟩; simp only [g, dif_pos hx, Set.mem_preimage] at hgx; exact ⟨hx, hgx⟩
        · rintro ⟨hx, hxR⟩; exact ⟨hx, by simp only [g, dif_pos hx, Set.mem_preimage]; exact hxR⟩
      rw [heq]; exact hopen.inter hR
    have hsurj : g '' Set.Ioo u v = Set.univ := Set.eq_univ_of_forall fun y =>
      ⟨y.1.1, y.2.1, by
        have hy : y.1.1 ∈ Set.Ioo u v := y.2.1
        dsimp only [g]; rw [dif_pos hy]⟩
    rw [← hsurj]; exact isPreconnected_Ioo.image g hg
  exact Subtype.ext (funext fun y =>
    (Subtype.property s).apply_eq_of_isPreconnected hpre trivial trivial)

private theorem subIoo_basis (t : I01) (U : Opens I01) (ht : t ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ t.1 - ε ∧ t.1 + ε ≤ 1 ∧ subIoo (t.1 - ε) (t.1 + ε) ≤ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp U.2 t ht
  let ε : ℝ := min (δ / 2) (min t.1 (1 - t.1))
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min t.2.1 (sub_pos.mpr t.2.2))
  refine ⟨ε, hε, by linarith [min_le_left t.1 (1 - t.1), min_le_right (δ / 2) (min t.1 (1 - t.1))],
    by linarith [min_le_right t.1 (1 - t.1), min_le_right (δ / 2) (min t.1 (1 - t.1))],
    fun s hs => hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem ei_adjust {q : ℕ}
    (ih : ∀ r : ℕ, r < q → ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∀ z : (EI (r + 1)).obj (subIoo u v), (dI (r + 1)).app _ z = 0 →
        ∃ c : (EI r).obj (subIoo u v), (dI r).app _ c = z)
    {u₁ v₁ u₂ v₂ : ℝ} (hle : subIoo u₁ v₁ ≤ subIoo u₂ v₂)
    (hu₁ : 0 ≤ u₁) (huv₁ : u₁ < v₁) (hv₁ : v₁ ≤ 1)
    (z : (EI (q + 1)).obj (subIoo u₂ v₂))
    (c₁ : (EI q).obj (subIoo u₁ v₁)) (hc₁ : (dI q).app _ c₁ = (EI (q + 1)).res hle z)
    (c₂ : (EI q).obj (subIoo u₂ v₂)) (hc₂ : (dI q).app _ c₂ = z) :
    ∃ c₂' : (EI q).obj (subIoo u₂ v₂),
      (dI q).app _ c₂' = z ∧ (EI q).res hle c₂' = c₁ := by
  let diff : (EI q).obj (subIoo u₁ v₁) := (EI q).res hle c₂ - c₁
  have hdiff : (dI q).app _ diff = 0 := by
    rw [map_sub, ← (dI q).naturality, hc₂, hc₁, sub_self]
  cases q with
  | zero =>
    obtain ⟨f, hf⟩ := godD0_ker constI (subIoo u₁ v₁) diff hdiff
    let mid : I01 := ⟨(u₁ + v₁) / 2, by linarith, by linarith⟩
    let p : ↥((subIoo u₁ v₁ : Set I01) ∩ Set.univ) :=
      ⟨mid, ⟨by change u₁ < (u₁ + v₁) / 2; linarith,
             by change (u₁ + v₁) / 2 < v₁; linarith⟩, trivial⟩
    have hfc : f = constISec (subIoo u₁ v₁) (Subtype.val f p) := constI_subIoo_eq_const hu₁ hv₁ f p
    refine ⟨c₂ - etaI.app _ (constISec (subIoo u₂ v₂) (Subtype.val f p)), ?_, ?_⟩
    · rw [map_sub, hc₂]
      have h0 := congrFun (congrArg DFunLike.coe
        (congrArg (fun m => m.app (subIoo u₂ v₂)) (godEta_exact constI).1))
        (constISec (subIoo u₂ v₂) (Subtype.val f p))
      exact (sub_eq_self.mpr h0)
    · rw [map_sub, etaI.naturality]
      have hres : constI.res hle (constISec (subIoo u₂ v₂) (Subtype.val f p)) = f := hfc.symm
      rw [hres, hf]; exact sub_sub_cancel _ _
  | succ r =>
    obtain ⟨w, hw⟩ := ih r (Nat.lt_succ_self r) u₁ v₁ hu₁ huv₁ hv₁ diff hdiff
    obtain ⟨w₂, hw₂⟩ := godObj_isFlasque constI r hle w
    refine ⟨c₂ - (dI r).app _ w₂, ?_, ?_⟩
    · rw [map_sub, hc₂]
      have h0 := congrFun (congrArg DFunLike.coe
        (congrArg (fun m => m.app (subIoo u₂ v₂)) (godD_exact constI r).1)) w₂
      exact sub_eq_self.mpr h0
    · rw [map_sub, (dI r).naturality, hw₂, hw]; exact sub_sub_cancel _ _

private theorem ei_subIoo_exact (q : ℕ) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∀ z : (EI (q + 1)).obj (subIoo u v), (dI (q + 1)).app _ z = 0 →
        ∃ c : (EI q).obj (subIoo u v), (dI q).app _ c = z := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro u v hu huv hv z hz
    have hbinary : ∀ (u₁ v₁ u₂ v₂ : ℝ)
        (hu₁ : u ≤ u₁) (h12 : u₁ ≤ u₂) (h21 : u₂ < v₁) (h34 : v₁ ≤ v₂) (hv₂ : v₂ ≤ v),
        ∀ (c₁ : (EI q).obj (subIoo u₁ v₁)) (c₂ : (EI q).obj (subIoo u₂ v₂)),
          (dI q).app _ c₁ =
            (EI (q + 1)).res (subIoo_le hu₁ (h34.trans hv₂)) z →
          (dI q).app _ c₂ =
            (EI (q + 1)).res (subIoo_le (hu₁.trans h12) hv₂) z →
          ∃ c : (EI q).obj (subIoo u₁ v₂),
            (dI q).app _ c = (EI (q + 1)).res (subIoo_le hu₁ hv₂) z := by
      intro u₁ v₁ u₂ v₂ hu₁ h12 h21 h34 hv₂ c₁ c₂ hc₁ hc₂
      have hle1 : subIoo u₂ v₁ ≤ subIoo u₁ v₁ := fun _ h => ⟨lt_of_le_of_lt h12 h.1, h.2⟩
      have hle2 : subIoo u₂ v₁ ≤ subIoo u₂ v₂ := fun _ h => ⟨h.1, lt_of_lt_of_le h.2 h34⟩
      obtain ⟨c₂', hc₂', hagree⟩ := ei_adjust ih hle2 (by linarith) h21 (by linarith)
        ((EI (q + 1)).res (subIoo_le (by linarith) (by linarith)) z)
        ((EI q).res hle1 c₁)
        (by rw [← (dI q).naturality, hc₁, (EI (q + 1)).res_comp, (EI (q + 1)).res_comp])
        c₂ hc₂
      have hsup : subIoo u₁ v₁ ⊔ subIoo u₂ v₂ = subIoo u₁ v₂ := subIoo_sup h12 h21 h34
      obtain ⟨c, hr1, hr2⟩ := sheaf_glue_binary (EI q) hsup c₁ c₂' <| by
        have heq_inf : subIoo u₂ v₁ ≤ subIoo u₁ v₁ ⊓ subIoo u₂ v₂ :=
          fun _ h => ⟨hle1 h, hle2 h⟩
        have heq_inf2 : subIoo u₁ v₁ ⊓ subIoo u₂ v₂ ≤ subIoo u₂ v₁ :=
          fun _ h => ⟨h.2.1, h.1.2⟩
        have h1 : (EI q).res heq_inf2 ((EI q).res hle1 c₁) =
            (EI q).res (inf_le_left : subIoo u₁ v₁ ⊓ subIoo u₂ v₂ ≤ subIoo u₁ v₁) c₁ :=
          (EI q).res_comp heq_inf2 hle1 c₁
        have h2 : (EI q).res heq_inf2 ((EI q).res hle2 c₂') =
            (EI q).res (inf_le_right : subIoo u₁ v₁ ⊓ subIoo u₂ v₂ ≤ subIoo u₂ v₂) c₂' :=
          (EI q).res_comp heq_inf2 hle2 c₂'
        rw [← h1, ← h2, hagree]
      refine ⟨c, ?_⟩
      let W : Bool → Opens I01 := fun b => if b then subIoo u₂ v₂ else subIoo u₁ v₁
      have hW : (⨆ b : Bool, W b) = subIoo u₁ v₂ := by
        rw [← hsup]; exact le_antisymm
          (iSup_le fun b => by cases b <;> [exact le_sup_left; exact le_sup_right])
          (sup_le (le_iSup W false) (le_iSup W true))
      refine sheaf_locality (EI (q + 1)) W hW fun b => ?_
      cases b
      · have h1 := (dI q).naturality (hW ▸ le_iSup W false) c
        rw [h1]; change (dI q).app (subIoo u₁ v₁) ((EI q).res _ c) = _
        rw [hr1, hc₁, (EI (q + 1)).res_comp]
      · have h1 := (dI q).naturality (hW ▸ le_iSup W true) c
        rw [h1]; change (dI q).app (subIoo u₂ v₂) ((EI q).res _ c) = _
        rw [hr2, hc₂', (EI (q + 1)).res_comp]
    have hlocal : ∀ (t : ℝ), u < t → t < v →
        ∃ (ε : ℝ) (_ : 0 < ε) (hεu : u ≤ t - ε) (hεv : t + ε ≤ v),
          ∃ c : (EI q).obj (subIoo (t - ε) (t + ε)),
            (dI q).app _ c = (EI (q + 1)).res (subIoo_le hεu hεv) z := by
      intro t htu htv
      let pt : I01 := ⟨t, by linarith, by linarith⟩
      obtain ⟨V, hV, hptV, c₀, hc₀⟩ :=
        (godD_exact constI q).2 pt (subIoo u v) ⟨htu, htv⟩ z hz
      obtain ⟨δ, hδ, _, _, hδV⟩ := subIoo_basis pt V hptV
      let ε : ℝ := min δ (min (t - u) (v - t))
      have hε : 0 < ε := lt_min hδ (lt_min (sub_pos.mpr htu) (sub_pos.mpr htv))
      have hεu : u ≤ t - ε := by
        linarith [min_le_right δ (min (t - u) (v - t)), min_le_left (t - u) (v - t)]
      have hεv : t + ε ≤ v := by
        linarith [min_le_right δ (min (t - u) (v - t)), min_le_right (t - u) (v - t)]
      have hle : subIoo (t - ε) (t + ε) ≤ V := fun s hs =>
        hδV ⟨by linarith [hs.1, min_le_left δ (min (t - u) (v - t))],
             by linarith [hs.2, min_le_left δ (min (t - u) (v - t))]⟩
      exact ⟨ε, hε, hεu, hεv, (EI q).res hle c₀, by
        rw [← (dI q).naturality, hc₀, (EI (q + 1)).res_comp]⟩
    have hcompact : ∀ (a b : ℝ) (hua : u < a) (_ : a < b) (hbv : b < v),
        ∃ c : (EI q).obj (subIoo a b),
          (dI q).app _ c = (EI (q + 1)).res (subIoo_le hua.le hbv.le) z := by
      intro a b hua hab hbv
      let S : Set ℝ := { t : ℝ | a ≤ t ∧ t ≤ b ∧
        ∃ (a' b' : ℝ) (ha'u : u ≤ a') (_ : a' < a) (_ : t < b') (hb'v : b' ≤ v),
          ∃ c : (EI q).obj (subIoo a' b'),
            (dI q).app _ c = (EI (q + 1)).res (subIoo_le ha'u hb'v) z }
      have haS : a ∈ S := by
        obtain ⟨ε, hε, hεu, hεv, c, hc⟩ := hlocal a hua (hab.trans hbv)
        exact ⟨le_refl a, hab.le, a - ε, a + ε, hεu, by linarith, by linarith, hεv, c, hc⟩
      have hbdd : BddAbove S := ⟨b, fun _ ht => ht.2.1⟩
      let ts : ℝ := sSup S
      have htsa : a ≤ ts := le_csSup hbdd haS
      have htsb : ts ≤ b := csSup_le ⟨a, haS⟩ fun _ ht => ht.2.1
      obtain ⟨ε, hε, hεu, hεv, c₂, hc₂⟩ :=
        hlocal ts (lt_of_lt_of_le hua htsa) (lt_of_le_of_lt htsb hbv)
      obtain ⟨t₁, ht₁S, ht₁gt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (by linarith : ts - ε < ts)
      have ht₁le : t₁ ≤ ts := le_csSup hbdd ht₁S
      obtain ⟨_, _, a', b', ha'u, ha'a, ht₁b', hb'v, c₁, hc₁⟩ := ht₁S
      have hjoin : ∃ (b'' : ℝ) (_ : ts + ε ≤ b'') (hb''v : b'' ≤ v),
          ∃ c : (EI q).obj (subIoo a' b''),
            (dI q).app _ c = (EI (q + 1)).res (subIoo_le ha'u hb''v) z := by
        by_cases hcmp : b' ≤ ts + ε
        · by_cases hcmp2 : a' ≤ ts - ε
          · obtain ⟨c, hc⟩ := hbinary a' b' (ts - ε) (ts + ε) ha'u hcmp2
              (by linarith) hcmp hεv c₁ c₂ hc₁ hc₂
            exact ⟨ts + ε, le_refl _, hεv, c, hc⟩
          · exact ⟨ts + ε, le_refl _, hεv,
              (EI q).res (subIoo_le (by linarith) (le_refl _)) c₂,
              by rw [← (dI q).naturality, hc₂, (EI (q + 1)).res_comp]⟩
        · exact ⟨b', le_of_not_ge hcmp, hb'v, c₁, hc₁⟩
      obtain ⟨b'', hb''ge, hb''v, c, hc⟩ := hjoin
      have hts_eq : ts = b := by
        by_contra hne
        have hlt : ts < b := lt_of_le_of_ne htsb hne
        let t₂ : ℝ := min b (ts + ε / 2)
        have ht₂S : t₂ ∈ S := ⟨by linarith [lt_min hlt (by linarith : ts < ts + ε / 2)],
          min_le_left _ _, a', b'', ha'u, ha'a,
          by linarith [min_le_right b (ts + ε / 2)], hb''v, c, hc⟩
        exact not_lt.mpr (le_csSup hbdd ht₂S) (lt_min hlt (by linarith))
      have hle : subIoo a b ≤ subIoo a' b'' :=
        subIoo_le (by linarith) (by linarith)
      exact ⟨(EI q).res hle c, by rw [← (dI q).naturality, hc, (EI (q + 1)).res_comp]⟩
    let m : ℝ := (u + v) / 2
    have hmu : 0 < m - u := by dsimp only [m]; linarith
    have hvm : 0 < v - m := by dsimp only [m]; linarith
    let un : ℕ → ℝ := fun n => m - (m - u) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    let vn : ℕ → ℝ := fun n => m + (v - m) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    let Wn : ℕ → Opens I01 := fun n => subIoo (un n) (vn n)
    have hfrac_lt : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := fun n => by
      rw [div_lt_one (by positivity)]; linarith
    have hfrac_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := fun n => by positivity
    have hfrac_mono : ∀ n : ℕ,
        ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2) :=
      fun n => by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
    have hun_gt : ∀ n, u < un n := fun n => by
      have h1 : (m - u) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) < (m - u) * 1 :=
        mul_lt_mul_of_pos_left (hfrac_lt n) (by linarith)
      simp only [un, mul_div_assoc]; linarith
    have hvn_lt : ∀ n, vn n < v := fun n => by
      have h1 : (v - m) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) < (v - m) * 1 :=
        mul_lt_mul_of_pos_left (hfrac_lt n) (by linarith)
      simp only [vn, mul_div_assoc]; linarith
    have huvn : ∀ n, un n < vn n := fun n => by
      have h1 : 0 < (m - u) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
        mul_pos (by linarith) (hfrac_pos n)
      have h2 : 0 < (v - m) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
        mul_pos (by linarith) (hfrac_pos n)
      simp only [un, vn, mul_div_assoc]; linarith
    have hWle : ∀ n, Wn n ≤ Wn (n + 1) := fun n s hs => by
      have h1 : (m - u) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤
          (m - u) * ((((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (hfrac_mono n) hmu.le
      have h2 : (v - m) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤
          (v - m) * ((((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (hfrac_mono n) hvm.le
      have hsu : un n < s.1 := hs.1
      have hsv : s.1 < vn n := hs.2
      simp only [un, mul_div_assoc] at hsu
      simp only [vn, mul_div_assoc] at hsv
      exact ⟨by simp only [un, mul_div_assoc]; linarith,
             by simp only [vn, mul_div_assoc]; linarith⟩
    have hWsub : ∀ n, Wn n ≤ subIoo u v := fun n _ hs =>
      ⟨(hun_gt n).trans hs.1, hs.2.trans (hvn_lt n)⟩
    have hWcov : (⨆ n : ℕ, Wn n) = subIoo u v := by
      refine le_antisymm (iSup_le hWsub) fun s hs => Opens.mem_iSup.mpr ?_
      have hsu : u < s.1 := hs.1
      have hsv : s.1 < v := hs.2
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((m - u) / (s.1 - u))
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((v - m) / (v - s.1))
      let n := max n₁ n₂
      refine ⟨n, ?_, ?_⟩
      · have hgt : (m - u) / (s.1 - u) < (n : ℝ) + 2 := lt_of_lt_of_le hn₁
          (by exact_mod_cast (Nat.le_max_left n₁ n₂).trans (Nat.le_add_right n 2))
        have hmul : m - u < ((n : ℝ) + 2) * (s.1 - u) :=
          (div_lt_iff₀ (sub_pos.mpr hsu)).mp hgt
        have hstep : m - (m - u) * ((n : ℝ) + 1) / ((n : ℝ) + 2) =
            u + (m - u) / ((n : ℝ) + 2) := by field_simp; ring
        change un n < s.1; dsimp only [un]; rw [hstep]
        have : (m - u) / ((n : ℝ) + 2) < s.1 - u :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith
      · have hgt : (v - m) / (v - s.1) < (n : ℝ) + 2 := lt_of_lt_of_le hn₂
          (by exact_mod_cast (Nat.le_max_right n₁ n₂).trans (Nat.le_add_right n 2))
        have hmul : v - m < ((n : ℝ) + 2) * (v - s.1) :=
          (div_lt_iff₀ (sub_pos.mpr hsv)).mp hgt
        have hstep : m + (v - m) * ((n : ℝ) + 1) / ((n : ℝ) + 2) =
            v - (v - m) / ((n : ℝ) + 2) := by field_simp; ring
        change s.1 < vn n; dsimp only [vn]; rw [hstep]
        have : (v - m) / ((n : ℝ) + 2) < v - s.1 :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith
    choose raw hraw using fun n => hcompact (un n) (vn n) (hun_gt n) (huvn n) (hvn_lt n)
    have hstep : ∀ (n : ℕ) (cn : { c : (EI q).obj (Wn n) //
        (dI q).app _ c = (EI (q + 1)).res (hWsub n) z }),
        { c' : (EI q).obj (Wn (n + 1)) //
          (dI q).app _ c' = (EI (q + 1)).res (hWsub (n + 1)) z ∧
          (EI q).res (hWle n) c' = cn.1 } := fun n cn => by
      have hex := ei_adjust ih (hWle n) (le_trans hu (hun_gt n).le) (huvn n)
        (le_trans (hvn_lt n).le hv) ((EI (q + 1)).res (hWsub (n + 1)) z) cn.1
        (by rw [cn.2, (EI (q + 1)).res_comp]) (raw (n + 1)) (hraw (n + 1))
      exact ⟨hex.choose, hex.choose_spec⟩
    let seq : ∀ n : ℕ, { c : (EI q).obj (Wn n) //
        (dI q).app _ c = (EI (q + 1)).res (hWsub n) z } :=
      Nat.rec ⟨raw 0, hraw 0⟩ fun n cn => ⟨(hstep n cn).1, (hstep n cn).2.1⟩
    have hseq_step : ∀ n : ℕ, (EI q).res (hWle n) (seq (n + 1)).1 = (seq n).1 :=
      fun n => (hstep n (seq n)).2.2
    have hWle_nm : ∀ {i j : ℕ}, i ≤ j → Wn i ≤ Wn j := by
      intro i j hij; induction hij with
      | refl => exact le_refl _
      | @step k _ ihk => exact ihk.trans (hWle k)
    have hseq_nm : ∀ {i j : ℕ} (hij : i ≤ j), (EI q).res (hWle_nm hij) (seq j).1 = (seq i).1 := by
      intro i j hij; induction hij with
      | refl => exact (EI q).res_id _ _
      | @step k hik ihk => rw [← ihk, ← hseq_step k, (EI q).res_comp]
    have hcomp_seq : ∀ i j : ℕ,
        (EI q).res (inf_le_left : Wn i ⊓ Wn j ≤ Wn i) (seq i).1 =
        (EI q).res (inf_le_right : Wn i ⊓ Wn j ≤ Wn j) (seq j).1 := fun i j => by
      rcases le_total i j with hij | hji
      · rw [← hseq_nm hij, (EI q).res_comp]
      · rw [← hseq_nm hji, (EI q).res_comp]
    obtain ⟨c, hc, _⟩ := (EI q).isSheaf (subIoo u v) ℕ Wn hWcov (fun n => (seq n).1) hcomp_seq
    refine ⟨c, sheaf_locality (EI (q + 1)) Wn hWcov fun n => ?_⟩
    rw [(dI q).naturality, hc n, (seq n).2]

/-! ### Section 3: Topology of `WedgeOfCircles = S¹ ∨ S¹` and `S`-constructibility -/

private theorem wedgeRel_equiv : Equivalence WedgeRel :=
  ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
    by
      rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩⟩

private theorem wedge_mk_eq_iff {p q : Bool × Circle} :
    Quot.mk WedgeRel p = Quot.mk WedgeRel q ↔ WedgeRel p q :=
  ⟨fun h => (Equivalence.eqvGen_iff wedgeRel_equiv).mp (Quot.eq.mp h),
    fun h => Quot.sound h⟩

private def wedgeIn (b : Bool) (z : Circle) : WedgeOfCircles :=
  Quot.mk WedgeRel (b, z)

private def stratumI (b : Bool) : Set WedgeOfCircles :=
  if b then stratumI2 else stratumI1

private def circleB (b : Bool) : Set WedgeOfCircles :=
  if b then circle2 else circle1

private theorem wedgeIn_false : wedgeIn false = wedgeInl := rfl
private theorem wedgeIn_true : wedgeIn true = wedgeInr := rfl

private theorem wedgeIn_one (b : Bool) : wedgeIn b 1 = wedgePt :=
  wedge_mk_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

private theorem wedgeIn_continuous (b : Bool) : Continuous (wedgeIn b) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

private theorem wedgeIn_eq_wedgePt_iff {b : Bool} {z : Circle} :
    wedgeIn b z = wedgePt ↔ z = 1 := by
  rw [wedgeIn, wedgePt, wedge_mk_eq_iff, WedgeRel]
  constructor
  · rintro (h | ⟨hz, _⟩)
    · exact congrArg Prod.snd h
    · exact hz
  · intro hz; exact Or.inr ⟨hz, rfl⟩

private theorem wedgeIn_inj {b₁ b₂ : Bool} {z₁ z₂ : Circle}
    (h : wedgeIn b₁ z₁ = wedgeIn b₂ z₂) (hz : z₁ ≠ 1) : b₁ = b₂ ∧ z₁ = z₂ := by
  rcases wedge_mk_eq_iff.mp h with heq | ⟨h1, _⟩
  · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exact absurd h1 hz

private theorem isOpen_wedge_iff (S : Set WedgeOfCircles) :
    IsOpen S ↔ IsOpen (wedgeIn false ⁻¹' S) ∧ IsOpen (wedgeIn true ⁻¹' S) := by
  rw [isOpen_coinduced]
  constructor
  · intro h
    exact ⟨h.preimage (continuous_const.prodMk continuous_id),
      h.preimage (continuous_const.prodMk continuous_id)⟩
  · rintro ⟨hf, ht⟩
    have heq : Quot.mk WedgeRel ⁻¹' S =
        ({false} ×ˢ (wedgeIn false ⁻¹' S)) ∪ ({true} ×ˢ (wedgeIn true ⁻¹' S)) := by
      ext ⟨b, z⟩; cases b <;> simp [wedgeIn]
    rw [heq]
    exact ((isOpen_discrete _).prod hf).union ((isOpen_discrete _).prod ht)

private theorem circleB_eq_range (b : Bool) : circleB b = Set.range (wedgeIn b) := by
  ext x; cases b
  · change x ∈ stratumI1 ∪ {wedgePt} ↔ ∃ z, wedgeIn false z = x
    constructor
    · rintro (⟨z, _, rfl⟩ | rfl)
      · exact ⟨z, rfl⟩
      · exact ⟨1, wedgeIn_one false⟩
    · rintro ⟨z, rfl⟩
      by_cases hz : z = 1
      · exact Or.inr (hz ▸ wedgeIn_one false)
      · exact Or.inl ⟨z, hz, rfl⟩
  · change x ∈ {wedgePt} ∪ stratumI2 ↔ ∃ z, wedgeIn true z = x
    constructor
    · rintro (rfl | ⟨z, _, rfl⟩)
      · exact ⟨1, wedgeIn_one true⟩
      · exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      by_cases hz : z = 1
      · exact Or.inl (hz ▸ wedgeIn_one true)
      · exact Or.inr ⟨z, hz, rfl⟩

private theorem wedge_trichotomy (x : WedgeOfCircles) :
    x = wedgePt ∨ x ∈ stratumI false ∨ x ∈ stratumI true := by
  refine Quot.inductionOn x fun ⟨b, z⟩ => ?_
  by_cases hz : z = 1
  · exact Or.inl (hz ▸ wedgeIn_one b)
  · cases b
    · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)

private theorem wedgePt_isClosed : IsClosed ({wedgePt} : Set WedgeOfCircles) := by
  rw [← isOpen_compl_iff, isOpen_wedge_iff]
  have h : ∀ b : Bool, wedgeIn b ⁻¹' ({wedgePt} : Set WedgeOfCircles)ᶜ = ({1} : Set Circle)ᶜ :=
    fun b => by ext z; simp [wedgeIn_eq_wedgePt_iff]
  rw [h false, h true]
  exact ⟨isClosed_singleton.isOpen_compl, isClosed_singleton.isOpen_compl⟩

private theorem circle_exp_eq_one_iff (θ : ℝ) :
    Circle.exp θ = 1 ↔ ∃ n : ℤ, θ = n * (2 * Real.pi) := by
  have hiff : Circle.exp θ = 1 ↔ Complex.exp ((θ : ℂ) * Complex.I) = 1 :=
    Subtype.ext_iff
  rw [hiff, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

private theorem circle_exp_eq_iff (θ₁ θ₂ : ℝ) :
    Circle.exp θ₁ = Circle.exp θ₂ ↔ ∃ n : ℤ, θ₁ - θ₂ = n * (2 * Real.pi) := by
  rw [← div_eq_one, ← Circle.exp_sub, circle_exp_eq_one_iff]

private theorem circle_exp_surj (z : Circle) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, Circle.exp (2 * Real.pi * t) = z := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let a : ℝ := Complex.arg z.1
  have hz : Circle.exp a = z := Subtype.ext <| by
    have hnorm : ‖z.1‖ = 1 := Circle.norm_coe z
    have harg := Complex.norm_mul_exp_arg_mul_I z.1
    rw [hnorm, Complex.ofReal_one, one_mul] at harg
    exact harg
  by_cases ha : 0 ≤ a
  · by_cases hlt : a < 2 * Real.pi
    · refine ⟨a / (2 * Real.pi), ⟨div_nonneg ha hpi.le, (div_lt_one hpi).mpr hlt⟩, ?_⟩
      rw [mul_div_cancel₀ _ hpi.ne']; exact hz
    · exfalso; linarith [Complex.arg_le_pi z.1, Real.pi_pos]
  · have hneg : a < 0 := not_le.mp ha
    have hgt : -Real.pi < a := Complex.neg_pi_lt_arg z.1
    refine ⟨a / (2 * Real.pi) + 1,
      ⟨by have : -1 < a / (2 * Real.pi) := (lt_div_iff₀ hpi).mpr (by linarith); linarith,
       by have : a / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hneg hpi; linarith⟩, ?_⟩
    have hexp : Circle.exp (2 * Real.pi * (a / (2 * Real.pi) + 1)) = Circle.exp a := by
      rw [circle_exp_eq_iff]; exact ⟨1, by field_simp; ring⟩
    exact hexp.trans hz

private theorem circle_exp_Ioo_isOpen {u v : ℝ} (huv : v - u ≤ 1) :
    IsOpen (Circle.exp '' Set.Ioo (2 * Real.pi * u) (2 * Real.pi * v)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  by_cases hlt : u < v
  · have hcompl : (Circle.exp '' Set.Ioo (2 * Real.pi * u) (2 * Real.pi * v))ᶜ =
        Circle.exp '' Set.Icc (2 * Real.pi * v) (2 * Real.pi * (u + 1)) := by
      ext z; simp only [Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro hnot
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := circle_exp_surj z
        let k : ℤ := ⌊t - u⌋
        have hk1 : (k : ℝ) ≤ t - u := Int.floor_le (t - u)
        have hk2 : t - u < (k : ℝ) + 1 := Int.lt_floor_add_one (t - u)
        let s : ℝ := t - k
        have hsu : u ≤ s := by dsimp only [s]; linarith
        have hsu1 : s < u + 1 := by dsimp only [s]; linarith
        have hexp : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := by
          rw [circle_exp_eq_iff]; exact ⟨-k, by dsimp only [s]; push_cast; ring⟩
        by_cases hsu' : u < s
        · have hsv : v ≤ s := by
            by_contra hltv
            exact hnot ⟨2 * Real.pi * s,
              ⟨mul_lt_mul_of_pos_left hsu' hpi, mul_lt_mul_of_pos_left (not_le.mp hltv) hpi⟩,
              hexp⟩
          exact ⟨2 * Real.pi * s, ⟨by nlinarith, by nlinarith⟩, hexp⟩
        · have heq : s = u := le_antisymm (not_lt.mp hsu') hsu
          refine ⟨2 * Real.pi * (u + 1), ⟨by nlinarith, le_refl _⟩, ?_⟩
          rw [← hexp, heq, circle_exp_eq_iff]
          exact ⟨1, by push_cast; ring⟩
      · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩ ⟨φ, ⟨hφ1, hφ2⟩, hφe⟩
        obtain ⟨n, hn⟩ := (circle_exp_eq_iff θ φ).mp hφe.symm
        have hgt : 0 < (n : ℝ) * (2 * Real.pi) := by linarith
        have hlt1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by nlinarith
        have hn0 : (0 : ℤ) < n := by exact_mod_cast (mul_pos_iff_of_pos_right hpi).mp hgt
        have hn1 : n < (1 : ℤ) := by exact_mod_cast (mul_lt_mul_iff_left₀ hpi).mp hlt1
        omega
    rw [← isClosed_compl_iff, hcompl]
    exact (isCompact_Icc.image Circle.exp.continuous).isClosed
  · have hemp : Set.Ioo (2 * Real.pi * u) (2 * Real.pi * v) = ∅ :=
      Set.Ioo_eq_empty fun h => hlt (lt_of_mul_lt_mul_left h hpi.le)
    rw [hemp, Set.image_empty]; exact isOpen_empty

private noncomputable def arcMap (b : Bool) (t : I01) : WedgeOfCircles :=
  wedgeIn b (Circle.exp (2 * Real.pi * t.1))

private theorem arcMap_continuous (b : Bool) : Continuous (arcMap b) :=
  (wedgeIn_continuous b).comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))

private theorem arcMap_exp_ne_one (t : I01) : Circle.exp (2 * Real.pi * t.1) ≠ 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [ne_eq, circle_exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h0 : (0 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by nlinarith [t.2.1]
  have h1 : (n : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by nlinarith [t.2.2]
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (mul_lt_mul_iff_left₀ hpi).mp h0
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (mul_lt_mul_iff_left₀ hpi).mp h1
  omega

private theorem arcMap_ne_wedgePt (b : Bool) (t : I01) : arcMap b t ≠ wedgePt :=
  fun h => arcMap_exp_ne_one t (wedgeIn_eq_wedgePt_iff.mp h)

private theorem arcMap_injective (b : Bool) : Function.Injective (arcMap b) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  intro t₁ t₂ h
  obtain ⟨_, he⟩ := wedgeIn_inj h (arcMap_exp_ne_one t₁)
  obtain ⟨n, hn⟩ := (circle_exp_eq_iff _ _).mp he
  have h1 : (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by
    nlinarith [t₁.2.1, t₂.2.2]
  have h2 : (n : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by
    nlinarith [t₁.2.2, t₂.2.1]
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast (mul_lt_mul_iff_left₀ hpi).mp h1
  have hn2 : n < (1 : ℤ) := by exact_mod_cast (mul_lt_mul_iff_left₀ hpi).mp h2
  have hn0 : n = 0 := by omega
  rw [hn0] at hn; simp at hn
  exact Subtype.ext (by nlinarith)

private theorem arcMap_disjoint {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (t₁ t₂ : I01) :
    arcMap b₁ t₁ ≠ arcMap b₂ t₂ :=
  fun h => hb (wedgeIn_inj h (arcMap_exp_ne_one t₁)).1

private theorem arcMap_range (b : Bool) : Set.range (arcMap b) = stratumI b := by
  ext x
  have hsub : stratumI b = wedgeIn b '' { z : Circle | z ≠ 1 } := by cases b <;> rfl
  rw [hsub]; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, arcMap_exp_ne_one t, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := circle_exp_surj z
    have htpos : 0 < t := lt_of_le_of_ne ht0 fun h =>
      hz (by rw [← h, mul_zero, Circle.exp_zero])
    exact ⟨⟨t, htpos, ht1⟩, rfl⟩

private theorem arcMap_isOpenMap (b : Bool) (W : Opens I01) :
    IsOpen (arcMap b '' (W : Set I01)) := by
  have hunion : arcMap b '' (W : Set I01) =
      ⋃ p : ↥(W : Set I01),
        (fun q : ↥(W : Set I01) =>
          let ε := (subIoo_basis q.1 W q.2).choose
          arcMap b '' (subIoo (q.1.1 - ε) (q.1.1 + ε) : Set I01)) p := by
    ext x; simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hε := (subIoo_basis t W ht).choose_spec.1
      exact ⟨⟨t, ht⟩, t, ⟨by change t.1 - _ < t.1; linarith,
        by change t.1 < t.1 + _; linarith⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, s, hs, rfl⟩
      exact ⟨s, (subIoo_basis t W ht).choose_spec.2.2.2 hs, rfl⟩
  rw [hunion]; refine isOpen_iUnion fun ⟨t, ht⟩ => ?_
  let ε := (subIoo_basis t W ht).choose
  obtain ⟨hε, hu0, hv1, _⟩ := (subIoo_basis t W ht).choose_spec
  rw [isOpen_wedge_iff]
  have hsame : wedgeIn b ⁻¹' (arcMap b '' (subIoo (t.1 - ε) (t.1 + ε) : Set I01)) =
      Circle.exp '' Set.Ioo (2 * Real.pi * (t.1 - ε)) (2 * Real.pi * (t.1 + ε)) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    ext z; constructor
    · rintro ⟨s, hs, hsz⟩
      obtain ⟨_, rfl⟩ := wedgeIn_inj hsz (arcMap_exp_ne_one s)
      exact ⟨2 * Real.pi * s.1, ⟨mul_lt_mul_of_pos_left hs.1 hpi,
        mul_lt_mul_of_pos_left hs.2 hpi⟩, rfl⟩
    · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
      let r : ℝ := θ / (2 * Real.pi)
      have hr1 : t.1 - ε < r := (lt_div_iff₀ hpi).mpr (by linarith)
      have hr2 : r < t.1 + ε := (div_lt_iff₀ hpi).mpr (by linarith)
      refine ⟨⟨r, by linarith, by linarith⟩, ⟨hr1, hr2⟩, ?_⟩
      dsimp only [arcMap, r]; rw [mul_div_cancel₀ _ hpi.ne']
  have hother : ∀ b' : Bool, b' ≠ b →
      wedgeIn b' ⁻¹' (arcMap b '' (subIoo (t.1 - ε) (t.1 + ε) : Set I01)) = ∅ := by
    intro b' hb'; ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨s, _, hsz⟩
    exact hb' (wedgeIn_inj hsz (arcMap_exp_ne_one s)).1.symm
  have hopen := circle_exp_Ioo_isOpen (u := t.1 - ε) (v := t.1 + ε) (by linarith)
  cases b
  · rw [hsame, hother true (by simp)]; exact ⟨hopen, isOpen_empty⟩
  · rw [hother false (by simp), hsame]; exact ⟨isOpen_empty, hopen⟩

private theorem stratumI_isOpen (b : Bool) : IsOpen (stratumI b) := by
  rw [← arcMap_range b, ← Set.image_univ]; exact arcMap_isOpenMap b ⊤

private noncomputable def arcImg (b : Bool) (W : Opens I01) : Opens WedgeOfCircles :=
  ⟨arcMap b '' (W : Set I01), arcMap_isOpenMap b W⟩

private noncomputable def arcPre (b : Bool) (U : Opens WedgeOfCircles) : Opens I01 :=
  ⟨arcMap b ⁻¹' (U : Set WedgeOfCircles), U.2.preimage (arcMap_continuous b)⟩

/-- Basic open neighborhood of `wedgePt` of radius `ε ∈ (0, 1/2)`. -/
private noncomputable def wedgeBall (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Opens WedgeOfCircles where
  carrier := { x : WedgeOfCircles |
    ∃ (b : Bool) (θ : ℝ), -ε < θ ∧ θ < ε ∧ wedgeIn b (Circle.exp (2 * Real.pi * θ)) = x }
  is_open' := by
    rw [isOpen_wedge_iff]
    have hpre : ∀ b : Bool,
        wedgeIn b ⁻¹' { x : WedgeOfCircles | ∃ (b' : Bool) (θ : ℝ),
          -ε < θ ∧ θ < ε ∧ wedgeIn b' (Circle.exp (2 * Real.pi * θ)) = x } =
        Circle.exp '' Set.Ioo (2 * Real.pi * (-ε)) (2 * Real.pi * ε) := by
      have hpi : 0 < 2 * Real.pi := by positivity
      intro b; ext z; constructor
      · rintro ⟨b', θ, h1, h2, he⟩
        by_cases hz : z = 1
        · subst hz; exact ⟨0, ⟨by nlinarith, by nlinarith⟩, Circle.exp_zero⟩
        · obtain ⟨_, rfl⟩ := wedgeIn_inj he.symm hz
          exact ⟨2 * Real.pi * θ, ⟨by nlinarith, by nlinarith⟩, rfl⟩
      · rintro ⟨φ, ⟨h1, h2⟩, rfl⟩
        exact ⟨b, φ / (2 * Real.pi), (lt_div_iff₀ hpi).mpr (by linarith),
          (div_lt_iff₀ hpi).mpr (by linarith), by rw [mul_div_cancel₀ _ hpi.ne']⟩
    rw [hpre false, hpre true]
    have ho := circle_exp_Ioo_isOpen (u := -ε) (v := ε) (by linarith)
    exact ⟨ho, ho⟩

private theorem wedgePt_mem_wedgeBall {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    wedgePt ∈ wedgeBall ε hε0 hε1 :=
  ⟨false, 0, by linarith, by linarith, by rw [mul_zero, Circle.exp_zero, wedgeIn_one]⟩

private theorem wedgeBall_basis (U : Opens WedgeOfCircles) (hU : wedgePt ∈ U) :
    ∃ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2), wedgeBall ε hε0 hε1 ≤ U := by
  have hf : IsOpen ((fun θ : ℝ => wedgeIn false (Circle.exp (2 * Real.pi * θ))) ⁻¹' U) :=
    U.2.preimage ((wedgeIn_continuous false).comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
  have ht : IsOpen ((fun θ : ℝ => wedgeIn true (Circle.exp (2 * Real.pi * θ))) ⁻¹' U) :=
    U.2.preimage ((wedgeIn_continuous true).comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
  have h0f : (0 : ℝ) ∈ (fun θ : ℝ => wedgeIn false (Circle.exp (2 * Real.pi * θ))) ⁻¹' U := by
    change wedgeIn false _ ∈ U; rw [mul_zero, Circle.exp_zero, wedgeIn_one]; exact hU
  have h0t : (0 : ℝ) ∈ (fun θ : ℝ => wedgeIn true (Circle.exp (2 * Real.pi * θ))) ⁻¹' U := by
    change wedgeIn true _ ∈ U; rw [mul_zero, Circle.exp_zero, wedgeIn_one]; exact hU
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hf 0 h0f
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp ht 0 h0t
  let ε : ℝ := min (1 / 4) (min (δ₁ / 2) (δ₂ / 2))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, hε0, hε1, ?_⟩
  rintro _ ⟨b, θ, h1, h2, rfl⟩
  have hθ1 : dist θ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hθ2 : dist θ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : ε ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  cases b
  · exact hb₁ hθ1
  · exact hb₂ hθ2

private theorem arcPre_wedgeBall (b : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    arcPre b (wedgeBall ε hε0 hε1) = subIoo 0 ε ⊔ subIoo (1 - ε) 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  ext t
  change (∃ (b' : Bool) (θ : ℝ), -ε < θ ∧ θ < ε ∧
      wedgeIn b' (Circle.exp (2 * Real.pi * θ)) = arcMap b t) ↔
    (0 < t.1 ∧ t.1 < ε) ∨ (1 - ε < t.1 ∧ t.1 < 1)
  constructor
  · rintro ⟨b', θ, h1, h2, he⟩
    obtain ⟨rfl, hexp⟩ := wedgeIn_inj he.symm (arcMap_exp_ne_one t)
    obtain ⟨n, hn⟩ := (circle_exp_eq_iff _ _).mp hexp
    have hdiff : t.1 - θ = n := by
      have : (t.1 - θ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by linarith
      exact mul_right_cancel₀ hpi.ne' this
    have hn_lo : (-1 : ℝ) < n := by linarith [t.2.1]
    have hn_hi : (n : ℝ) < 2 := by linarith [t.2.2]
    have hni1 : (-1 : ℤ) < n := by exact_mod_cast hn_lo
    have hni2 : n < (2 : ℤ) := by exact_mod_cast hn_hi
    have hnc : n = 0 ∨ n = 1 := by omega
    rcases hnc with rfl | rfl
    · exact Or.inl ⟨t.2.1, by simp at hdiff; linarith⟩
    · exact Or.inr ⟨by push_cast at hdiff; linarith, t.2.2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨b, t.1, by linarith, h2, rfl⟩
    · refine ⟨b, t.1 - 1, by linarith, by linarith, congrArg (wedgeIn b) ?_⟩
      rw [circle_exp_eq_iff]; exact ⟨-1, by push_cast; ring⟩

private theorem wedgeBall_inter_circleB (b : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((wedgeBall ε hε0 hε1 : Set WedgeOfCircles) ∩ circleB b) =
      (fun θ : ℝ => wedgeIn b (Circle.exp (2 * Real.pi * θ))) '' Set.Ioo (-ε) ε := by
  ext x; constructor
  · rintro ⟨⟨b', θ, h1, h2, rfl⟩, hxc⟩
    rw [circleB_eq_range] at hxc
    obtain ⟨z, hz⟩ := hxc
    by_cases hz1 : z = 1
    · rw [hz1, wedgeIn_one] at hz; rw [← hz]
      exact ⟨0, ⟨by linarith, by linarith⟩, by
        dsimp only; rw [mul_zero, Circle.exp_zero, wedgeIn_one]⟩
    · obtain ⟨rfl, _⟩ := wedgeIn_inj hz hz1
      exact ⟨θ, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨b, θ, h1, h2, rfl⟩, ?_⟩
    rw [circleB_eq_range]; exact ⟨_, rfl⟩

private theorem constCircle_wedgeBall_const (b : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (s : (constSheafOn WedgeOfCircles (circleB b)).obj (wedgeBall ε hε0 hε1))
    (y : ↥((wedgeBall ε hε0 hε1 : Set WedgeOfCircles) ∩ circleB b)) :
    Subtype.val s y = Subtype.val s ⟨wedgePt, wedgePt_mem_wedgeBall hε0 hε1, by
      rw [circleB_eq_range]; exact ⟨1, wedgeIn_one b⟩⟩ := by
  have heq := wedgeBall_inter_circleB b hε0 hε1
  let p₀ : ↥((wedgeBall ε hε0 hε1 : Set WedgeOfCircles) ∩ circleB b) :=
    ⟨wedgePt, wedgePt_mem_wedgeBall hε0 hε1, by
      rw [circleB_eq_range]; exact ⟨1, wedgeIn_one b⟩⟩
  let g : ℝ → ↥((wedgeBall ε hε0 hε1 : Set WedgeOfCircles) ∩ circleB b) := fun θ =>
    if hθ : θ ∈ Set.Ioo (-ε) ε then
      ⟨wedgeIn b (Circle.exp (2 * Real.pi * θ)), by rw [heq]; exact ⟨θ, hθ, rfl⟩⟩
    else p₀
  have hf : Continuous (fun θ : ℝ => wedgeIn b (Circle.exp (2 * Real.pi * θ))) :=
    (wedgeIn_continuous b).comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hg : ContinuousOn g (Set.Ioo (-ε) ε) := by
    rw [continuousOn_open_iff isOpen_Ioo]
    intro W hW
    obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp hW
    have hpre : Set.Ioo (-ε) ε ∩ g ⁻¹' (Subtype.val ⁻¹' T) =
        Set.Ioo (-ε) ε ∩ (fun θ : ℝ => wedgeIn b (Circle.exp (2 * Real.pi * θ))) ⁻¹' T := by
      ext θ; constructor
      · rintro ⟨hθ, hgθ⟩; simp only [g, dif_pos hθ, Set.mem_preimage] at hgθ; exact ⟨hθ, hgθ⟩
      · rintro ⟨hθ, hTθ⟩; exact ⟨hθ, by simp only [g, dif_pos hθ, Set.mem_preimage]; exact hTθ⟩
    rw [hpre]; exact isOpen_Ioo.inter (hT.preimage hf)
  have hsurj : g '' Set.Ioo (-ε) ε = Set.univ := Set.eq_univ_of_forall fun p => by
    have hp2 : p.1 ∈ (fun θ : ℝ => wedgeIn b (Circle.exp (2 * Real.pi * θ))) '' Set.Ioo (-ε) ε :=
      heq ▸ p.2
    obtain ⟨θ, hθ, hp⟩ := hp2
    exact ⟨θ, hθ, by simp only [g, dif_pos hθ]; exact Subtype.ext hp⟩
  have hpre : IsPreconnected
      (Set.univ : Set ↥((wedgeBall ε hε0 hε1 : Set WedgeOfCircles) ∩ circleB b)) := by
    rw [← hsurj]; exact isPreconnected_Ioo.image g hg
  exact (Subtype.property s).apply_eq_of_isPreconnected hpre trivial trivial

private theorem zeroSheaf_isConstructible :
    IsConstructible wedgeStratification (zeroSheaf WedgeOfCircles) := by
  intro T _ x _
  refine ⟨⊤, 0, fun _ _ => 0, trivial, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ => IsLocallyConstant.const 0,
    fun y _ _ U _ hyU _ _ => ⟨U, le_refl U, hyU, zeroSheaf_isZero U _⟩,
    fun y _ _ _ => ⟨⊤, le_refl ⊤, trivial, PUnit.unit, funext fun i => Fin.elim0 i⟩⟩

private theorem constCircle_isConstructible (b : Bool) :
    IsConstructible wedgeStratification (constSheafOn WedgeOfCircles (circleB b)) := by
  have hpt_mem : wedgePt ∈ circleB b := by rw [circleB_eq_range]; exact ⟨1, wedgeIn_one b⟩
  have hsub : ∀ b' : Bool, b' = b → stratumI b' ⊆ circleB b := by
    intro b' hb'; rw [hb']; cases b
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hdisj : ∀ b' : Bool, b' ≠ b → stratumI b' ∩ circleB b = ∅ := by
    intro b' hb'; ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    rw [← arcMap_range b'] at hx1; obtain ⟨t, rfl⟩ := hx1
    rw [circleB_eq_range b] at hx2; obtain ⟨z, hz⟩ := hx2
    exact hb' (wedgeIn_inj hz.symm (arcMap_exp_ne_one t)).1
  have hcaseI : ∀ (b' : Bool) (x : WedgeOfCircles), x ∈ stratumI b' →
      ∃ (W : Opens WedgeOfCircles) (d : ℕ)
        (φ : ∀ U : Opens WedgeOfCircles, U ≤ W →
          (constSheafOn WedgeOfCircles (circleB b)).obj U →ₗ[ℂ]
            (↥((U : Set WedgeOfCircles) ∩ stratumI b') → Fin d → ℂ)),
        x ∈ W ∧
        (∀ U V hU hVU s y,
          φ V (hVU.trans hU) ((constSheafOn WedgeOfCircles (circleB b)).res hVU s) y =
            φ U hU s ⟨y.1, hVU y.2.1, y.2.2⟩) ∧
        (∀ U hU s, IsLocallyConstant (φ U hU s)) ∧
        (∀ y (_ : y ∈ W) (hyT : y ∈ stratumI b') U hU (hyU : y ∈ U) s,
          φ U hU s ⟨y, hyU, hyT⟩ = 0 →
          ∃ (V : Opens WedgeOfCircles) (hV : V ≤ U), y ∈ V ∧
            (constSheafOn WedgeOfCircles (circleB b)).res hV s = 0) ∧
        (∀ y (_ : y ∈ W) (hyT : y ∈ stratumI b') (v : Fin d → ℂ),
          ∃ (V : Opens WedgeOfCircles) (hV : V ≤ W) (hyV : y ∈ V)
            (s : (constSheafOn WedgeOfCircles (circleB b)).obj V),
            φ V hV s ⟨y, hyV, hyT⟩ = v) := by
    intro b' x hx
    let W : Opens WedgeOfCircles := ⟨stratumI b', stratumI_isOpen b'⟩
    by_cases hbb : b' = b
    · refine ⟨W, 1, fun U _ =>
        { toFun := fun s y _ => Subtype.val s ⟨y.1, y.2.1, hsub b' hbb y.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl },
        hx, fun _ _ _ _ _ _ => rfl, fun U _ s => ?_,
        fun y _ hyT U _ hyU s hs => ?_,
        fun y _ hyT v => ⟨W, le_refl W, hyT,
          Subtype.mk (fun _ => v 0) (IsLocallyConstant.const _),
          funext fun i => by rw [Fin.eq_zero i]; rfl⟩⟩
      · have h1 : IsLocallyConstant (fun y : ↥((U : Set WedgeOfCircles) ∩ stratumI b') =>
            Subtype.val s ⟨y.1, y.2.1, hsub b' hbb y.2.2⟩) :=
          (Subtype.property s).comp_continuous (continuous_subtype_val.subtype_mk _)
        exact h1.comp (fun c : ℂ => fun _ : Fin 1 => c)
      · have hs0 : Subtype.val s ⟨y, hyU, hsub b' hbb hyT⟩ = 0 := congrFun hs 0
        obtain ⟨O, hOo, hyO, hOc⟩ :=
          (Subtype.property s).exists_open ⟨y, hyU, hsub b' hbb hyT⟩
        obtain ⟨T, hTo, rfl⟩ := isOpen_induced_iff.mp hOo
        let V : Opens WedgeOfCircles := U ⊓ ⟨T, hTo⟩
        refine ⟨V, inf_le_left, ⟨hyU, hyO⟩, Subtype.ext (funext fun z => ?_)⟩
        have hz : Subtype.val s ⟨z.1, z.2.1.1, z.2.2⟩ =
            Subtype.val s ⟨y, hyU, hsub b' hbb hyT⟩ := hOc ⟨z.1, z.2.1.1, z.2.2⟩ z.2.1.2
        exact hz.trans hs0
    · refine ⟨W, 0, fun _ _ => 0, hx, fun _ _ _ _ _ _ => rfl,
        fun _ _ _ => IsLocallyConstant.const 0,
        fun y _ _ U hU hyU _ _ => ⟨U, le_refl U, hyU, Subtype.ext (funext fun z => ?_)⟩,
        fun y _ hyT _ => ⟨W, le_refl W, hyT, 0, funext fun i => Fin.elim0 i⟩⟩
      exfalso
      have : z.1 ∈ stratumI b' ∩ circleB b := ⟨hU z.2.1, z.2.2⟩
      rw [hdisj b' hbb] at this; exact this
  rintro T (rfl | rfl | rfl) x hx
  · exact hcaseI false x hx
  · exact hcaseI true x hx
  · obtain rfl : x = wedgePt := hx
    refine ⟨⊤, 1, fun U _ =>
      { toFun := fun s y _ => Subtype.val s ⟨wedgePt, y.2.2 ▸ y.2.1, hpt_mem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
      trivial, fun _ _ _ _ _ _ => rfl, fun _ _ _ => ?_,
      fun y _ hyT U _ hyU s hs => ?_,
      fun _ _ _ v => ⟨⊤, le_refl ⊤, trivial,
        Subtype.mk (fun _ => v 0) (IsLocallyConstant.const _),
        funext fun i => by rw [Fin.eq_zero i]; rfl⟩⟩
    · rw [IsLocallyConstant.iff_exists_open]; intro y
      exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩
    · obtain rfl : y = wedgePt := hyT
      obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hyU
      refine ⟨wedgeBall ε hε0 hε1, hεU, wedgePt_mem_wedgeBall hε0 hε1,
        Subtype.ext (funext fun z => ?_)⟩
      have hc := constCircle_wedgeBall_const b hε0 hε1
        ((constSheafOn WedgeOfCircles (circleB b)).res hεU s) z
      exact hc.trans (congrFun hs 0)

/-! ### Section 4: Open-stratum pushforward/pullback, skyscraper sheaf, and resolution `J_b` -/

private theorem sheaf_bot_zero {Y : Type} [TopologicalSpace Y] (F : ComplexSheaf Y)
    (U : Opens Y) (hU : (U : Set Y) = ∅) (s : F.obj U) : s = 0 :=
  sheaf_eq_zero_of_locally_zero F fun x hx => False.elim <| by
    have : x ∈ (∅ : Set Y) := hU ▸ hx; exact this

private theorem arcPre_arcImg (b : Bool) (W : Opens I01) : arcPre b (arcImg b W) = W := by
  ext t; exact ⟨fun ⟨s, hs, he⟩ => arcMap_injective b he ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩

private theorem arcImg_arcPre_le (b : Bool) (U : Opens WedgeOfCircles) :
    arcImg b (arcPre b U) ≤ U :=
  Set.image_preimage_subset (arcMap b) (U : Set WedgeOfCircles)

private theorem arcPre_arcImg_other {a b : Bool} (hab : a ≠ b) (W : Opens I01) :
    (arcPre a (arcImg b W) : Set I01) = ∅ := by
  ext t; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨s, _, h⟩; exact arcMap_disjoint hab.symm s t h

private def pushI (b : Bool) (G : ComplexSheaf I01) : ComplexSheaf WedgeOfCircles where
  obj U := G.obj (arcPre b U)
  res h := G.res fun _ ht => h ht
  res_id U s := G.res_id (arcPre b U) s
  res_comp h1 h2 s := G.res_comp (fun _ ht => h1 ht) (fun _ ht => h2 ht) s
  isSheaf U ι V hcov s hcomp := by
    let W : ι → Opens I01 := fun i => arcPre b (V i)
    have hW : (⨆ i, W i) = arcPre b U := le_antisymm
      (iSup_le fun i _ ht => (hcov ▸ le_iSup V i : V i ≤ U) ht)
      fun t ht => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ ht : arcMap b t ∈ ⨆ i, V i)
        exact Opens.mem_iSup.mpr ⟨i, hi⟩
    exact G.isSheaf (arcPre b U) ι W hW s hcomp

private def pushIMap (b : Bool) {G₁ G₂ : ComplexSheaf I01} (f : SheafHom G₁ G₂) :
    SheafHom (pushI b G₁) (pushI b G₂) where
  app U := f.app (arcPre b U)
  naturality h s := f.naturality (fun _ ht => h ht) s

private def pullI (b : Bool) (F : ComplexSheaf WedgeOfCircles) : ComplexSheaf I01 where
  obj W := F.obj (arcImg b W)
  res h := F.res (Set.image_mono h)
  res_id W s := F.res_id (arcImg b W) s
  res_comp h1 h2 s := F.res_comp (Set.image_mono h1) (Set.image_mono h2) s
  isSheaf W ι V hcov s hcomp := by
    let V' : ι → Opens WedgeOfCircles := fun i => arcImg b (V i)
    have hV' : (⨆ i, V' i) = arcImg b W := le_antisymm
      (iSup_le fun i => Set.image_mono (hcov ▸ le_iSup V i))
      fun x ⟨t, ht, hx⟩ => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ ht : t ∈ ⨆ i, V i)
        exact Opens.mem_iSup.mpr ⟨i, t, hi, hx⟩
    have hinf : ∀ i j, arcImg b (V i ⊓ V j) = V' i ⊓ V' j := fun i j =>
      Opens.ext (Set.image_inter (arcMap_injective b))
    have hcomp' : ∀ i j, F.res (inf_le_left : V' i ⊓ V' j ≤ V' i) (s i) =
        F.res (inf_le_right : V' i ⊓ V' j ≤ V' j) (s j) := fun i j => by
      have h1 : F.res (le_of_eq (hinf i j)) (F.res (inf_le_left : V' i ⊓ V' j ≤ V' i) (s i)) =
          F.res (le_of_eq (hinf i j)) (F.res (inf_le_right : V' i ⊓ V' j ≤ V' j) (s j)) := by
        rw [F.res_comp, F.res_comp]; exact hcomp i j
      have h2 := congrArg (F.res (le_of_eq (hinf i j).symm)) h1
      exact ((sheaf_res_self F _ _).symm.trans ((F.res_comp _ _ _).symm.trans h2)).trans
        ((F.res_comp _ _ _).trans (sheaf_res_self F _ _))
    exact F.isSheaf (arcImg b W) ι V' hV' s hcomp'

private def pullIMap (b : Bool) {F₁ F₂ : ComplexSheaf WedgeOfCircles} (f : SheafHom F₁ F₂) :
    SheafHom (pullI b F₁) (pullI b F₂) where
  app W := f.app (arcImg b W)
  naturality h s := f.naturality (Set.image_mono h) s

private def adjTo (b : Bool) {F : ComplexSheaf WedgeOfCircles} {G : ComplexSheaf I01}
    (f : SheafHom F (pushI b G)) : SheafHom (pullI b F) G where
  app W := (G.res (le_of_eq (arcPre_arcImg b W).symm)).comp (f.app (arcImg b W))
  naturality {W₁ W₂} h s := by
    have hle : arcImg b W₂ ≤ arcImg b W₁ := Set.image_mono h
    have hnat := f.naturality hle s
    exact (G.res_comp _ _ _).trans
      ((G.res_comp _ _ _).symm.trans (congrArg (G.res _) hnat))

private def adjFrom (b : Bool) {F : ComplexSheaf WedgeOfCircles} {G : ComplexSheaf I01}
    (g : SheafHom (pullI b F) G) : SheafHom F (pushI b G) where
  app U := (g.app (arcPre b U)).comp (F.res (arcImg_arcPre_le b U))
  naturality {U V} h s := by
    have hnat := g.naturality (fun _ ht => h ht : arcPre b V ≤ arcPre b U)
      (F.res (arcImg_arcPre_le b U) s)
    exact hnat.trans (congrArg (g.app (arcPre b V))
      ((F.res_comp _ _ s).trans (F.res_comp _ _ s).symm))

private theorem adjFrom_adjTo (b : Bool) {F : ComplexSheaf WedgeOfCircles} {G : ComplexSheaf I01}
    (f : SheafHom F (pushI b G)) : adjFrom b (adjTo b f) = f :=
  SheafHom.ext fun U => LinearMap.ext fun s =>
    (congrArg (G.res _) (f.naturality (arcImg_arcPre_le b U) s).symm).trans
      ((G.res_comp _ _ _).trans (sheaf_res_self G _ _))

private theorem adjTo_adjFrom (b : Bool) {F : ComplexSheaf WedgeOfCircles} {G : ComplexSheaf I01}
    (g : SheafHom (pullI b F) G) : adjTo b (adjFrom b g) = g :=
  SheafHom.ext fun W => LinearMap.ext fun s =>
    (g.naturality (le_of_eq (arcPre_arcImg b W).symm)
      (F.res (arcImg_arcPre_le b (arcImg b W)) s)).trans
      (congrArg (g.app W) ((F.res_comp _ _ s).trans (sheaf_res_self F _ s)))

private theorem pushI_isInjective (b : Bool) {G : ComplexSheaf I01} (hG : IsInjective G) :
    IsInjective (pushI b G) := by
  intro A B i hi f
  have hmi : IsMono (pullIMap b i) := fun W => hi (arcImg b W)
  obtain ⟨g, hg⟩ := hG (pullI b A) (pullI b B) (pullIMap b i) hmi (adjTo b f)
  refine ⟨adjFrom b g, ?_⟩
  have heq : adjTo b ((adjFrom b g).comp i) = adjTo b f := by
    rw [hg]; refine SheafHom.ext fun W => LinearMap.ext fun s => ?_
    exact (g.naturality (le_of_eq (arcPre_arcImg b W).symm)
      (B.res (arcImg_arcPre_le b (arcImg b W)) (i.app (arcImg b W) s))).trans
      (congrArg (g.app W) ((B.res_comp _ _ _).trans (sheaf_res_self B _ _)))
  rw [← adjFrom_adjTo b ((adjFrom b g).comp i), heq, adjFrom_adjTo]

private def pullPushTo (b : Bool) (G : ComplexSheaf I01) :
    SheafHom (pullI b (pushI b G)) G :=
  adjTo b (SheafHom.id (pushI b G))

private def pullPushFrom (b : Bool) (G : ComplexSheaf I01) :
    SheafHom G (pullI b (pushI b G)) where
  app W := G.res (le_of_eq (arcPre_arcImg b W))
  naturality _ s := (G.res_comp _ _ s).trans (G.res_comp _ _ s).symm

private theorem pullPush_to_from (b : Bool) (G : ComplexSheaf I01) :
    (pullPushTo b G).comp (pullPushFrom b G) = SheafHom.id G :=
  SheafHom.ext fun _ => LinearMap.ext fun s =>
    (G.res_comp _ _ s).trans (sheaf_res_self G _ s)

private theorem pullPush_from_to (b : Bool) (G : ComplexSheaf I01) :
    (pullPushFrom b G).comp (pullPushTo b G) = SheafHom.id (pullI b (pushI b G)) :=
  SheafHom.ext fun _ => LinearMap.ext fun s =>
    (G.res_comp _ _ s).trans (sheaf_res_self G _ s)

private def pushHomEquiv (b : Bool) (G₁ G₂ : ComplexSheaf I01) :
    SheafHom (pushI b G₁) (pushI b G₂) ≃ₗ[ℂ] SheafHom G₁ G₂ where
  toFun f := (adjTo b f).comp (pullPushFrom b G₁)
  map_add' _ _ := SheafHom.ext fun _ => LinearMap.ext fun _ => sres_add G₂ _ _ _
  map_smul' c _ := SheafHom.ext fun _ => LinearMap.ext fun _ => sres_smul G₂ _ c _
  invFun g := pushIMap b g
  left_inv f := by
    let g := (adjTo b f).comp (pullPushFrom b G₁)
    have h1 : adjTo b (pushIMap b g) = adjTo b f := by
      refine SheafHom.ext fun W => LinearMap.ext fun s => ?_
      have hle : arcImg b (arcPre b (arcImg b W)) ≤ arcImg b W := arcImg_arcPre_le b (arcImg b W)
      have hnat := f.naturality hle s
      exact (G₂.res_comp _ _ _).trans
        ((congrArg (G₂.res _) hnat.symm).trans (G₂.res_comp _ _ _))
    exact (adjFrom_adjTo b (pushIMap b g)).symm.trans ((congrArg (adjFrom b) h1).trans
      (adjFrom_adjTo b f))
  right_inv g := SheafHom.ext fun W => LinearMap.ext fun s =>
    (congrArg (G₂.res _) (g.naturality (le_of_eq (arcPre_arcImg b W)) s).symm).trans
      ((G₂.res_comp _ _ _).trans (sheaf_res_self G₂ _ _))

private theorem hom_pushI_other {a b : Bool} (hab : a ≠ b) (G₁ G₂ : ComplexSheaf I01)
    (f : SheafHom (pushI a G₁) (pushI b G₂)) : f = 0 := by
  have h0 : adjTo b f = 0 := SheafHom.ext fun W => LinearMap.ext fun s => by
    have hs : s = 0 := sheaf_bot_zero G₁ (arcPre a (arcImg b W)) (arcPre_arcImg_other hab W) s
    exact (congrArg (G₂.res _) ((congrArg (f.app _) hs).trans (sapp_zero f _))).trans
      (sres_zero G₂ _)
  rw [← adjFrom_adjTo b f, h0]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => rfl

/-- Skyscraper sheaf `i_{0*} ℂ` at the wedge basepoint `*`. -/
private def skyPt : ComplexSheaf WedgeOfCircles where
  obj U := PLift (wedgePt ∈ U) → ℂ
  res h :=
    { toFun := fun s hp => s ⟨h hp.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  isSheaf U ι V hcov s hcomp := by
    have hmem : wedgePt ∈ U → ∃ i : ι, wedgePt ∈ V i := fun h =>
      Opens.mem_iSup.mp (hcov.symm ▸ h)
    refine ⟨fun hp => s (hmem hp.down).choose ⟨(hmem hp.down).choose_spec⟩,
      fun i => funext fun hp => ?_, fun t ht => funext fun hp => ?_⟩
    · let j := (hmem ((hcov ▸ le_iSup V i) hp.down)).choose
      have hj : wedgePt ∈ V j := (hmem ((hcov ▸ le_iSup V i) hp.down)).choose_spec
      exact congrFun (hcomp j i) ⟨⟨hj, hp.down⟩⟩
    · let j := (hmem hp.down).choose
      have hj : wedgePt ∈ V j := (hmem hp.down).choose_spec
      exact congrFun (ht j) ⟨hj⟩

private theorem skyPt_isInjective : IsInjective skyPt := by
  intro A B i hi f
  let f₀ : Stalk A wedgePt →ₗ[ℂ] ℂ :=
    { toFun := Quotient.lift (fun p => f.app p.U p.sec ⟨p.hx⟩)
        fun p q ⟨W, hp, hq, hxW, he⟩ => by
          have h1 := congrFun (f.naturality hp p.sec) ⟨hxW⟩
          have h2 := congrFun (f.naturality hq q.sec) ⟨hxW⟩
          have h3 : f.app W (A.res hp p.sec) ⟨hxW⟩ = f.app W (A.res hq q.sec) ⟨hxW⟩ := by
            rw [he]
          exact h1.trans (h3.trans h2.symm)
      map_add' := fun a b => Quotient.inductionOn₂ a b fun p q => by
        have h1 := congrFun (f.naturality (inf_le_left : p.U ⊓ q.U ≤ p.U) p.sec) ⟨⟨p.hx, q.hx⟩⟩
        have h2 := congrFun (f.naturality (inf_le_right : p.U ⊓ q.U ≤ q.U) q.sec) ⟨⟨p.hx, q.hx⟩⟩
        exact (congrFun (sapp_add f (p.U ⊓ q.U) _ _) ⟨⟨p.hx, q.hx⟩⟩).trans
          (congrArg₂ (· + ·) h1.symm h2.symm)
      map_smul' := fun c a => Quotient.inductionOn a fun p =>
        congrFun (sapp_smul f p.U c p.sec) ⟨p.hx⟩ }
  obtain ⟨ret, hret⟩ := (stalkMap i wedgePt).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (stalkMap_injective i hi wedgePt))
  let g₀ : Stalk B wedgePt →ₗ[ℂ] ℂ := f₀.comp ret
  refine ⟨{ app := fun U =>
              { toFun := fun b hp => g₀ (germ B U wedgePt hp.down b)
                map_add' := fun b₁ b₂ => funext fun hp => by
                  rw [LinearMap.map_add, LinearMap.map_add]; rfl
                map_smul' := fun c b => funext fun hp => by
                  rw [LinearMap.map_smul, LinearMap.map_smul]; rfl }
            naturality := fun h b => funext fun hp => congrArg g₀ (germ_res B h _ hp.down b).symm },
    SheafHom.ext fun U => LinearMap.ext fun a => funext fun hp => ?_⟩
  have hr : ret (stalkMap i wedgePt (germ A U wedgePt hp.down a)) =
      germ A U wedgePt hp.down a := LinearMap.congr_fun hret _
  change f.app U a ⟨hp.down⟩ = f₀ (ret (stalkMap i wedgePt (germ A U wedgePt hp.down a)))
  rw [hr]; rfl

private theorem hom_skyPt_pushI (b : Bool) (G : ComplexSheaf I01)
    (f : SheafHom skyPt (pushI b G)) : f = 0 := by
  have h0 : adjTo b f = 0 := SheafHom.ext fun W => LinearMap.ext fun s => by
    have hs : s = 0 := funext fun hp => by
      obtain ⟨t, _, ht⟩ := hp.down
      exact False.elim (arcMap_ne_wedgePt b t ht)
    rw [hs, LinearMap.map_zero]; rfl
  rw [← adjFrom_adjTo b f, h0]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => rfl

private def constCircle (b : Bool) : ComplexSheaf WedgeOfCircles :=
  constSheafOn WedgeOfCircles (circleB b)

private theorem wedgePt_mem_circleB (b : Bool) : wedgePt ∈ circleB b := by
  rw [circleB_eq_range]; exact ⟨1, wedgeIn_one b⟩

private theorem arcMap_mem_circleB (b : Bool) (t : I01) : arcMap b t ∈ circleB b := by
  rw [circleB_eq_range]; exact ⟨_, rfl⟩

private def evalPt (b : Bool) : SheafHom (constCircle b) skyPt where
  app _ :=
    { toFun := fun s hp => Subtype.val s ⟨wedgePt, hp.down, wedgePt_mem_circleB b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

private theorem hom_constCircle_skyPt (b : Bool) (f : SheafHom (constCircle b) skyPt) :
    ∃! c : ℂ, f = c • evalPt b := by
  let oneTop : (constCircle b).obj ⊤ := Subtype.mk (fun _ => 1) (IsLocallyConstant.const 1)
  let c : ℂ := f.app ⊤ oneTop ⟨trivial⟩
  refine ⟨c, SheafHom.ext fun U => LinearMap.ext fun s => funext fun hp => ?_,
    fun c' hc' => ?_⟩
  · obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hp.down
    let V := wedgeBall ε hε0 hε1
    let v : ℂ := Subtype.val s ⟨wedgePt, hp.down, wedgePt_mem_circleB b⟩
    have hres : (constCircle b).res hεU s = v • (constCircle b).res le_top oneTop :=
      Subtype.ext (funext fun y => by
        have hc := constCircle_wedgeBall_const b hε0 hε1 ((constCircle b).res hεU s) y
        change Subtype.val ((constCircle b).res hεU s) y = v * 1
        rw [mul_one]; exact hc)
    have h1 := congrFun (f.naturality hεU s) ⟨wedgePt_mem_wedgeBall hε0 hε1⟩
    have h2 := congrFun (f.naturality (le_top : V ≤ ⊤) oneTop) ⟨wedgePt_mem_wedgeBall hε0 hε1⟩
    change f.app U s ⟨hp.down⟩ = c * v
    calc f.app U s ⟨hp.down⟩ = f.app V ((constCircle b).res hεU s)
          ⟨wedgePt_mem_wedgeBall hε0 hε1⟩ := h1
      _ = v * f.app V ((constCircle b).res le_top oneTop) ⟨wedgePt_mem_wedgeBall hε0 hε1⟩ := by
          rw [hres, LinearMap.map_smul]; rfl
      _ = v * c := congrArg (v * ·) h2.symm
      _ = c * v := mul_comm v c
  · have := congrFun (congrFun (congrArg DFunLike.coe
      (congrArg (fun m => m.app ⊤) hc')) oneTop) ⟨trivial⟩
    change c = c' * 1 at this; rw [mul_one] at this; exact this.symm

private def incB (b : Bool) : SheafHom (constCircle b) (pushI b constI) where
  app _ :=
    { toFun := fun s =>
        Subtype.mk (fun y => Subtype.val s ⟨arcMap b y.1, y.2.1, arcMap_mem_circleB b y.1⟩)
          ((Subtype.property s).comp_continuous
            (((arcMap_continuous b).comp continuous_subtype_val).subtype_mk _))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

private theorem incB_isMono (b : Bool) : IsMono (incB b) := by
  intro U s₁ s₂ h
  refine eq_of_sub_eq_zero <| Subtype.ext (funext fun y => ?_)
  have hsub : (incB b).app U (s₁ - s₂) = 0 := by rw [map_sub, h, sub_self]
  by_cases hy : y.1 = wedgePt
  · have hpU : wedgePt ∈ U := hy ▸ y.2.1
    obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hpU
    let t₀ : I01 := ⟨ε / 2, by linarith, by linarith⟩
    have ht₀ : arcMap b t₀ ∈ wedgeBall ε hε0 hε1 := ⟨b, ε / 2, by linarith, by linarith, rfl⟩
    have hc := constCircle_wedgeBall_const b hε0 hε1 ((constCircle b).res hεU (s₁ - s₂))
      ⟨arcMap b t₀, ht₀, arcMap_mem_circleB b t₀⟩
    have hval0 : Subtype.val (s₁ - s₂) ⟨arcMap b t₀, hεU ht₀, arcMap_mem_circleB b t₀⟩ = 0 :=
      congrFun (congrArg Subtype.val hsub) ⟨t₀, hεU ht₀, trivial⟩
    have hpt : Subtype.val (s₁ - s₂) y =
        Subtype.val (s₁ - s₂) ⟨wedgePt, hpU, wedgePt_mem_circleB b⟩ :=
      congrArg (Subtype.val (s₁ - s₂)) (Subtype.ext hy)
    rw [hpt]; exact hc.symm.trans hval0
  · have hmem : y.1 ∈ stratumI b := by
      cases b
      · exact y.2.2.resolve_right hy
      · exact y.2.2.resolve_left hy
    rw [← arcMap_range b] at hmem
    obtain ⟨t, hty⟩ := hmem
    have htU : t ∈ arcPre b U := by change arcMap b t ∈ U; rw [hty]; exact y.2.1
    have hval := congrFun (congrArg Subtype.val hsub) ⟨t, htU, trivial⟩
    have heq : Subtype.val (s₁ - s₂) y =
        Subtype.val (s₁ - s₂) ⟨arcMap b t, htU, arcMap_mem_circleB b t⟩ :=
      congrArg (Subtype.val (s₁ - s₂)) (Subtype.ext hty.symm)
    exact heq.trans hval

private def branchPt (plus : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : I01 :=
  ⟨if plus then ε / 2 else 1 - ε / 2,
    by cases plus <;> simp <;> linarith,
    by cases plus <;> simp <;> linarith⟩

private theorem subIoo_left_le_wedgeBall (b : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    subIoo 0 ε ≤ arcPre b (wedgeBall ε hε0 hε1) := by
  rw [arcPre_wedgeBall b hε0 hε1]; exact le_sup_left

private theorem subIoo_right_le_wedgeBall (b : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    subIoo (1 - ε) 1 ≤ arcPre b (wedgeBall ε hε0 hε1) := by
  rw [arcPre_wedgeBall b hε0 hε1]; exact le_sup_right

private theorem branchPt_mem_le (b plus : Bool) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδε : δ ≤ ε) :
    branchPt plus hδ0 hδ1 ∈ arcPre b (wedgeBall ε hε0 hε1) := by
  cases plus
  · exact subIoo_right_le_wedgeBall b hε0 hε1
      ⟨by change 1 - ε < 1 - δ / 2; linarith, by change 1 - δ / 2 < 1; linarith⟩
  · exact subIoo_left_le_wedgeBall b hε0 hε1
      ⟨by change 0 < δ / 2; linarith, by change δ / 2 < ε; linarith⟩

private theorem branchPt_mem (b plus : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    branchPt plus hε0 hε1 ∈ arcPre b (wedgeBall ε hε0 hε1) :=
  branchPt_mem_le b plus hε0 hε1 hε0 hε1 (le_refl ε)

private theorem branch_indep (b : Bool) (plus : Bool) (U : Opens WedgeOfCircles)
    (s : (pushI b constI).obj U) {ε₁ ε₂ : ℝ}
    (h10 : 0 < ε₁) (h11 : ε₁ < 1 / 2) (h1U : wedgeBall ε₁ h10 h11 ≤ U)
    (h20 : 0 < ε₂) (h21 : ε₂ < 1 / 2) (h2U : wedgeBall ε₂ h20 h21 ≤ U) :
    Subtype.val s ⟨branchPt plus h10 h11, h1U (branchPt_mem b plus h10 h11), trivial⟩ =
    Subtype.val s ⟨branchPt plus h20 h21, h2U (branchPt_mem b plus h20 h21), trivial⟩ := by
  have hle : ∀ (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
      (hU : wedgeBall ε hε0 hε1 ≤ U) (hδε : δ ≤ ε),
      Subtype.val s ⟨branchPt plus hδ0 hδ1,
        hU (branchPt_mem_le b plus hδ0 hδ1 hε0 hε1 hδε), trivial⟩ =
      Subtype.val s ⟨branchPt plus hε0 hε1, hU (branchPt_mem b plus hε0 hε1), trivial⟩ := by
    intro δ ε hδ0 hδ1 hε0 hε1 hU hδε
    cases plus
    · have hsub : subIoo (1 - ε) 1 ≤ arcPre b U :=
        (subIoo_right_le_wedgeBall b hε0 hε1).trans fun _ ht => hU ht
      have hc := constI_subIoo_eq_const (by linarith) (le_refl 1) (constI.res hsub s)
        ⟨branchPt false hε0 hε1,
          ⟨by change 1 - ε < 1 - ε / 2; linarith, by change 1 - ε / 2 < 1; linarith⟩, trivial⟩
      exact congrFun (congrArg Subtype.val hc)
        ⟨branchPt false hδ0 hδ1,
          ⟨by change 1 - ε < 1 - δ / 2; linarith, by change 1 - δ / 2 < 1; linarith⟩, trivial⟩
    · have hsub : subIoo 0 ε ≤ arcPre b U :=
        (subIoo_left_le_wedgeBall b hε0 hε1).trans fun _ ht => hU ht
      have hc := constI_subIoo_eq_const (le_refl 0) (by linarith) (constI.res hsub s)
        ⟨branchPt true hε0 hε1,
          ⟨by change 0 < ε / 2; linarith, by change ε / 2 < ε; linarith⟩, trivial⟩
      exact congrFun (congrArg Subtype.val hc)
        ⟨branchPt true hδ0 hδ1,
          ⟨by change 0 < δ / 2; linarith, by change δ / 2 < ε; linarith⟩, trivial⟩
  rcases le_total ε₁ ε₂ with hle12 | hle21
  · exact hle ε₁ ε₂ h10 h11 h20 h21 h2U hle12
  · exact (hle ε₂ ε₁ h20 h21 h10 h11 h1U hle21).symm

private def branchEval (b plus : Bool) : SheafHom (pushI b constI) skyPt where
  app U :=
    { toFun := fun s hp =>
        let ex := wedgeBall_basis U hp.down
        let hε0 := ex.choose_spec.choose
        let hε1 := ex.choose_spec.choose_spec.choose
        let hεU := ex.choose_spec.choose_spec.choose_spec
        Subtype.val s ⟨branchPt plus hε0 hε1, hεU (branchPt_mem b plus hε0 hε1), trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality {U V} h s := funext fun hp => by
    let exU := wedgeBall_basis U (h hp.down)
    let exV := wedgeBall_basis V hp.down
    exact branch_indep b plus U s
      exU.choose_spec.choose exU.choose_spec.choose_spec.choose
      exU.choose_spec.choose_spec.choose_spec
      exV.choose_spec.choose exV.choose_spec.choose_spec.choose
      (exV.choose_spec.choose_spec.choose_spec.trans h)

private theorem branchEval_spec (b plus : Bool) (U : Opens WedgeOfCircles) (hp : wedgePt ∈ U)
    (s : (pushI b constI).obj U) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hεU : wedgeBall ε hε0 hε1 ≤ U) :
    (branchEval b plus).app U s ⟨hp⟩ =
      Subtype.val s ⟨branchPt plus hε0 hε1, hεU (branchPt_mem b plus hε0 hε1), trivial⟩ := by
  let exU := wedgeBall_basis U hp
  exact branch_indep b plus U s
    exU.choose_spec.choose exU.choose_spec.choose_spec.choose
    exU.choose_spec.choose_spec.choose_spec hε0 hε1 hεU

private theorem branchEval_comp_incB (b plus : Bool) :
    (branchEval b plus).comp (incB b) = evalPt b := by
  refine SheafHom.ext fun U => LinearMap.ext fun s => funext fun hp => ?_
  obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hp.down
  rw [sheafHom_comp_app, branchEval_spec b plus U hp.down _ hε0 hε1 hεU]
  exact constCircle_wedgeBall_const b hε0 hε1 ((constCircle b).res hεU s)
    ⟨arcMap b (branchPt plus hε0 hε1), branchPt_mem b plus hε0 hε1, arcMap_mem_circleB b _⟩

private def branchPlus (b : Bool) : SheafHom (pushI b constI) skyPt := branchEval b true
private def deltaB (b : Bool) : SheafHom (pushI b constI) skyPt :=
  branchEval b true - branchEval b false

private theorem deltaB_comp_incB (b : Bool) : (deltaB b).comp (incB b) = 0 := by
  refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
  change (branchEval b true).app U ((incB b).app U s) -
      (branchEval b false).app U ((incB b).app U s) = 0
  rw [← sheafHom_comp_app, ← sheafHom_comp_app, branchEval_comp_incB, branchEval_comp_incB,
    sub_self]

private theorem deltaB_ker (b : Bool) (U : Opens WedgeOfCircles) (s : (pushI b constI).obj U)
    (hs : (deltaB b).app U s = 0) : ∃ a : (constCircle b).obj U, (incB b).app U a = s := by
  classical
  let af : ↥((U : Set WedgeOfCircles) ∩ circleB b) → ℂ := fun y =>
    if hy : y.1 = wedgePt then (branchEval b true).app U s ⟨hy ▸ y.2.1⟩
    else
      have hmem : ∃ t : I01, arcMap b t = y.1 := by
        rw [← Set.mem_range, arcMap_range b]
        cases b
        · exact y.2.2.resolve_right hy
        · exact y.2.2.resolve_left hy
      Subtype.val s ⟨hmem.choose,
        by change arcMap b hmem.choose ∈ U; rw [hmem.choose_spec]; exact y.2.1, trivial⟩
  have haf_arc : ∀ (t : I01) (ht : arcMap b t ∈ U),
      af ⟨arcMap b t, ht, arcMap_mem_circleB b t⟩ = Subtype.val s ⟨t, ht, trivial⟩ := by
    intro t ht
    have hne : arcMap b t ≠ wedgePt := arcMap_ne_wedgePt b t
    have hex : ∃ t' : I01, arcMap b t' = arcMap b t := ⟨t, rfl⟩
    have hch : hex.choose = t := arcMap_injective b hex.choose_spec
    dsimp only [af]; rw [dif_neg hne]
    exact congrArg (Subtype.val s) (Subtype.ext hch)
  have haf_ball : ∀ (hp : wedgePt ∈ U) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
      (hεU : wedgeBall ε hε0 hε1 ≤ U) (y : ↥((U : Set WedgeOfCircles) ∩ circleB b)),
      y.1 ∈ wedgeBall ε hε0 hε1 → af y = (branchEval b true).app U s ⟨hp⟩ := by
    intro hp ε hε0 hε1 hεU y hyB
    by_cases hy : y.1 = wedgePt
    · dsimp only [af]; rw [dif_pos hy]
    · have hex : ∃ t : I01, arcMap b t = y.1 := by
        rw [← Set.mem_range, arcMap_range b]
        cases b
        · exact y.2.2.resolve_right hy
        · exact y.2.2.resolve_left hy
      obtain ⟨t, hty⟩ := hex
      have htU : arcMap b t ∈ U := by rw [hty]; exact y.2.1
      have haf1 : af y = Subtype.val s ⟨t, htU, trivial⟩ := by
        rw [← haf_arc t htU]; exact congrArg af (Subtype.ext hty.symm)
      rw [haf1]
      have htB : t ∈ (subIoo 0 ε ⊔ subIoo (1 - ε) 1 : Opens I01) := by
        rw [← arcPre_wedgeBall b hε0 hε1]
        change arcMap b t ∈ wedgeBall ε hε0 hε1; rw [hty]; exact hyB
      rcases htB with ht1 | ht2
      · rw [branchEval_spec b true U hp s hε0 hε1 hεU]
        have hsub : subIoo 0 ε ≤ arcPre b U :=
          (subIoo_left_le_wedgeBall b hε0 hε1).trans fun _ h => hεU h
        have hc := constI_subIoo_eq_const (le_refl 0) (by linarith) (constI.res hsub s)
          ⟨branchPt true hε0 hε1,
            ⟨by change 0 < ε / 2; linarith, by change ε / 2 < ε; linarith⟩, trivial⟩
        exact congrFun (congrArg Subtype.val hc) ⟨t, ht1, trivial⟩
      · have hpm : (branchEval b true).app U s ⟨hp⟩ = (branchEval b false).app U s ⟨hp⟩ :=
          sub_eq_zero.mp (congrFun hs ⟨hp⟩)
        rw [hpm, branchEval_spec b false U hp s hε0 hε1 hεU]
        have hsub : subIoo (1 - ε) 1 ≤ arcPre b U :=
          (subIoo_right_le_wedgeBall b hε0 hε1).trans fun _ h => hεU h
        have hc := constI_subIoo_eq_const (by linarith) (le_refl 1) (constI.res hsub s)
          ⟨branchPt false hε0 hε1,
            ⟨by change 1 - ε < 1 - ε / 2; linarith, by change 1 - ε / 2 < 1; linarith⟩, trivial⟩
        exact congrFun (congrArg Subtype.val hc) ⟨t, ht2, trivial⟩
  have haf_lc : IsLocallyConstant af := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    by_cases hy : y.1 = wedgePt
    · have hp : wedgePt ∈ U := hy ▸ y.2.1
      obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hp
      have hyB : y.1 ∈ wedgeBall ε hε0 hε1 := hy.symm ▸ wedgePt_mem_wedgeBall hε0 hε1
      refine ⟨{ z : ↥((U : Set WedgeOfCircles) ∩ circleB b) | z.1 ∈ wedgeBall ε hε0 hε1 },
        (wedgeBall ε hε0 hε1).2.preimage continuous_subtype_val, hyB, fun z hz => ?_⟩
      rw [haf_ball hp hε0 hε1 hεU z hz, haf_ball hp hε0 hε1 hεU y hyB]
    · have hex : ∃ t : I01, arcMap b t = y.1 := by
        rw [← Set.mem_range, arcMap_range b]
        cases b
        · exact y.2.2.resolve_right hy
        · exact y.2.2.resolve_left hy
      obtain ⟨t, hty⟩ := hex
      have htU : t ∈ arcPre b U := by change arcMap b t ∈ U; rw [hty]; exact y.2.1
      obtain ⟨O, hOo, htO, hOc⟩ := (Subtype.property s).exists_open ⟨t, htU, trivial⟩
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hOo
      let V : Opens I01 := arcPre b U ⊓ ⟨W, hWo⟩
      refine ⟨{ z : ↥((U : Set WedgeOfCircles) ∩ circleB b) | z.1 ∈ arcImg b V },
        (arcImg b V).2.preimage continuous_subtype_val, ⟨t, ⟨htU, htO⟩, hty⟩,
        fun z ⟨r, ⟨hrU, hrW⟩, hrz⟩ => ?_⟩
      have hz1 : af z = Subtype.val s ⟨r, hrU, trivial⟩ := by
        rw [← haf_arc r hrU]; exact congrArg af (Subtype.ext hrz.symm)
      have hy1 : af y = Subtype.val s ⟨t, htU, trivial⟩ := by
        rw [← haf_arc t htU]; exact congrArg af (Subtype.ext hty.symm)
      exact hz1.trans ((hOc ⟨r, hrU, trivial⟩ hrW).trans hy1.symm)
  exact ⟨Subtype.mk af haf_lc, Subtype.ext (funext fun y => haf_arc y.1 y.2.1)⟩

private theorem deltaB_stalkSurj (b : Bool) (x : WedgeOfCircles) (U : Opens WedgeOfCircles)
    (hx : x ∈ U) (v : skyPt.obj U) :
    ∃ (V : Opens WedgeOfCircles) (hV : V ≤ U), x ∈ V ∧
      ∃ s : (pushI b constI).obj V, (deltaB b).app V s = skyPt.res hV v := by
  by_cases hxp : x = wedgePt
  · subst hxp
    obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hx
    let V := wedgeBall ε hε0 hε1
    let c : ℂ := v ⟨hx⟩
    let sf : ↥((arcPre b V : Set I01) ∩ Set.univ) → ℂ := fun y =>
      if y.1.1 < ε then c else 0
    have hsf_lc : IsLocallyConstant sf := by
      rw [IsLocallyConstant.iff_exists_open]
      intro y
      have hy : y.1 ∈ subIoo 0 ε ⊔ subIoo (1 - ε) 1 := by
        rw [← arcPre_wedgeBall b hε0 hε1]; exact y.2.1
      rcases hy with hy1 | hy2
      · refine ⟨{ z : ↥((arcPre b V : Set I01) ∩ Set.univ) | z.1.1 < ε },
          isOpen_lt (continuous_subtype_val.comp continuous_subtype_val) continuous_const,
          hy1.2, fun z (hz : z.1.1 < ε) => ?_⟩
        dsimp only [sf]; rw [if_pos hz, if_pos hy1.2]
      · refine ⟨{ z : ↥((arcPre b V : Set I01) ∩ Set.univ) | 1 - ε < z.1.1 },
          isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val),
          hy2.1, fun z (hz : 1 - ε < z.1.1) => ?_⟩
        dsimp only [sf]
        have hy21 : 1 - ε < y.1.1 := hy2.1
        have hz' : ¬z.1.1 < ε := by linarith
        have hy' : ¬y.1.1 < ε := by linarith
        rw [if_neg hz', if_neg hy']
    let ssec : (pushI b constI).obj V := Subtype.mk sf hsf_lc
    refine ⟨V, hεU, wedgePt_mem_wedgeBall hε0 hε1, ssec, funext fun hp => ?_⟩
    change (branchEval b true).app V ssec hp - (branchEval b false).app V ssec hp = c
    rw [branchEval_spec b true V hp.down ssec hε0 hε1 (le_refl V),
      branchEval_spec b false V hp.down ssec hε0 hε1 (le_refl V)]
    change sf _ - sf _ = c
    dsimp only [sf, branchPt]
    rw [if_pos (by simp only [ite_true]; linarith),
      if_neg (by simp only [Bool.false_eq_true, ite_false]; linarith), sub_zero]
  · let V : Opens WedgeOfCircles := U ⊓ ⟨({wedgePt} : Set WedgeOfCircles)ᶜ,
      wedgePt_isClosed.isOpen_compl⟩
    exact ⟨V, inf_le_left, ⟨hx, hxp⟩, 0, funext fun hp => False.elim (hp.down.2 rfl)⟩

private theorem pushI_d_exact (b : Bool) (q : ℕ) :
    IsStalkExact (pushIMap b (dI q)) (pushIMap b (dI (q + 1))) := by
  refine ⟨SheafHom.ext fun U => LinearMap.ext fun s =>
      congrFun (congrArg DFunLike.coe
        (congrArg (fun m => m.app (arcPre b U)) (godD_exact constI q).1)) s,
    fun x U hx z hz => ?_⟩
  rcases wedge_trichotomy x with rfl | hxf | hxt
  · obtain ⟨ε, hε0, hε1, hεU⟩ := wedgeBall_basis U hx
    let V := wedgeBall ε hε0 hε1
    have hsup : subIoo 0 ε ⊔ subIoo (1 - ε) 1 = arcPre b V := (arcPre_wedgeBall b hε0 hε1).symm
    have hle1 : subIoo 0 ε ≤ arcPre b U :=
      (subIoo_left_le_wedgeBall b hε0 hε1).trans fun _ h => hεU h
    have hle2 : subIoo (1 - ε) 1 ≤ arcPre b U :=
      (subIoo_right_le_wedgeBall b hε0 hε1).trans fun _ h => hεU h
    have hz1 : (dI (q + 1)).app (subIoo 0 ε) ((EI (q + 1)).res hle1 z) = 0 :=
      ((dI (q + 1)).naturality hle1 z).symm.trans
        ((congrArg _ hz).trans (sres_zero (EI (q + 2)) hle1))
    have hz2 : (dI (q + 1)).app (subIoo (1 - ε) 1) ((EI (q + 1)).res hle2 z) = 0 :=
      ((dI (q + 1)).naturality hle2 z).symm.trans
        ((congrArg _ hz).trans (sres_zero (EI (q + 2)) hle2))
    obtain ⟨c₁, hc₁⟩ := ei_subIoo_exact q 0 ε (le_refl 0) hε0 (by linarith)
      ((EI (q + 1)).res hle1 z) hz1
    obtain ⟨c₂, hc₂⟩ := ei_subIoo_exact q (1 - ε) 1 (by linarith) (by linarith) (le_refl 1)
      ((EI (q + 1)).res hle2 z) hz2
    have hinf_emp : ((subIoo 0 ε ⊓ subIoo (1 - ε) 1 : Opens I01) : Set I01) = ∅ := by
      ext t; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
      change t.1 < ε at h1; change 1 - ε < t.1 at h2; linarith
    obtain ⟨c, hr1, hr2⟩ := sheaf_glue_binary (EI q) hsup c₁ c₂
      ((sheaf_bot_zero (EI q) _ hinf_emp _).trans (sheaf_bot_zero (EI q) _ hinf_emp _).symm)
    refine ⟨V, hεU, wedgePt_mem_wedgeBall hε0 hε1, c, ?_⟩
    let W : Bool → Opens I01 := fun p => if p then subIoo (1 - ε) 1 else subIoo 0 ε
    have hW : (⨆ p : Bool, W p) = arcPre b V := by
      rw [← hsup]; exact le_antisymm
        (iSup_le fun p => by cases p <;> [exact le_sup_left; exact le_sup_right])
        (sup_le (le_iSup W false) (le_iSup W true))
    refine sheaf_locality (EI (q + 1)) W hW fun p => ?_
    cases p
    · exact ((dI q).naturality (hW ▸ le_iSup W false) c).trans
        ((congrArg ((dI q).app (subIoo 0 ε)) hr1).trans
          (hc₁.trans ((EI (q + 1)).res_comp _ _ z).symm))
    · exact ((dI q).naturality (hW ▸ le_iSup W true) c).trans
        ((congrArg ((dI q).app (subIoo (1 - ε) 1)) hr2).trans
          (hc₂.trans ((EI (q + 1)).res_comp _ _ z).symm))
  · by_cases hb : b = false
    · subst hb
      rw [← arcMap_range false] at hxf; obtain ⟨t, rfl⟩ := hxf
      obtain ⟨W, hW, htW, c, hc⟩ := (godD_exact constI q).2 t (arcPre false U) hx z hz
      refine ⟨arcImg false W, fun _ ⟨s, hs, hse⟩ => hse ▸ hW hs, ⟨t, htW, rfl⟩,
        (EI q).res (le_of_eq (arcPre_arcImg false W)) c, ?_⟩
      have hn := (dI q).naturality (le_of_eq (arcPre_arcImg false W)) c
      exact hn.symm.trans ((congrArg _ hc).trans ((EI (q + 1)).res_comp _ _ z))
    · have hbt : b = true := by cases b <;> [exact False.elim (hb rfl); rfl]
      subst hbt
      let V : Opens WedgeOfCircles := U ⊓ ⟨stratumI false, stratumI_isOpen false⟩
      have hemp : (arcPre true V : Set I01) = ∅ := by
        ext t; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hs⟩
        have hs' : arcMap true t ∈ stratumI false := hs
        rw [← arcMap_range false] at hs'; obtain ⟨s, hs'⟩ := hs'
        exact arcMap_disjoint (by simp) s t hs'
      exact ⟨V, inf_le_left, ⟨hx, hxf⟩, 0,
        (sapp_zero _ _).trans (sheaf_bot_zero (EI (q + 1)) _ hemp _).symm⟩
  · by_cases hb : b = true
    · subst hb
      rw [← arcMap_range true] at hxt; obtain ⟨t, rfl⟩ := hxt
      obtain ⟨W, hW, htW, c, hc⟩ := (godD_exact constI q).2 t (arcPre true U) hx z hz
      refine ⟨arcImg true W, fun _ ⟨s, hs, hse⟩ => hse ▸ hW hs, ⟨t, htW, rfl⟩,
        (EI q).res (le_of_eq (arcPre_arcImg true W)) c, ?_⟩
      have hn := (dI q).naturality (le_of_eq (arcPre_arcImg true W)) c
      exact hn.symm.trans ((congrArg _ hc).trans ((EI (q + 1)).res_comp _ _ z))
    · have hbf : b = false := by cases b <;> [rfl; exact False.elim (hb rfl)]
      subst hbf
      let V : Opens WedgeOfCircles := U ⊓ ⟨stratumI true, stratumI_isOpen true⟩
      have hemp : (arcPre false V : Set I01) = ∅ := by
        ext t; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hs⟩
        have hs' : arcMap false t ∈ stratumI true := hs
        rw [← arcMap_range true] at hs'; obtain ⟨s, hs'⟩ := hs'
        exact arcMap_disjoint (by simp) s t hs'
      exact ⟨V, inf_le_left, ⟨hx, hxt⟩, 0,
        (sapp_zero _ _).trans (sheaf_bot_zero (EI (q + 1)) _ hemp _).symm⟩

private theorem pushI_eta_mono (b : Bool) : IsMono (pushIMap b etaI) :=
  fun U => godEta_isMono constI (arcPre b U)

private def deltaTilde (b : Bool) : SheafHom (pushI b (EI 0)) skyPt :=
  (skyPt_isInjective _ _ (pushIMap b etaI) (pushI_eta_mono b) (deltaB b)).choose

private theorem deltaTilde_eta (b : Bool) :
    (deltaTilde b).comp (pushIMap b etaI) = deltaB b :=
  (skyPt_isInjective _ _ (pushIMap b etaI) (pushI_eta_mono b) (deltaB b)).choose_spec.symm

private def piPlusTilde (b : Bool) : SheafHom (pushI b (EI 0)) skyPt :=
  (skyPt_isInjective _ _ (pushIMap b etaI) (pushI_eta_mono b) (branchPlus b)).choose

private theorem piPlusTilde_eta (b : Bool) :
    (piPlusTilde b).comp (pushIMap b etaI) = branchPlus b :=
  (skyPt_isInjective _ _ (pushIMap b etaI) (pushI_eta_mono b) (branchPlus b)).choose_spec.symm

private def alphaJ (b : Bool) : SheafHom (constCircle b) (pushI b (EI 0)) :=
  (pushIMap b etaI).comp (incB b)

private theorem alphaJ_isMono (b : Bool) : IsMono (alphaJ b) :=
  fun U _ _ h => incB_isMono b U (pushI_eta_mono b U h)

private theorem piPlusTilde_alphaJ (b : Bool) : (piPlusTilde b).comp (alphaJ b) = evalPt b := by
  have : (piPlusTilde b).comp (alphaJ b) = ((piPlusTilde b).comp (pushIMap b etaI)).comp (incB b) :=
    rfl
  rw [this, piPlusTilde_eta]; exact branchEval_comp_incB b true

private theorem deltaTilde_alphaJ (b : Bool) : (deltaTilde b).comp (alphaJ b) = 0 := by
  have : (deltaTilde b).comp (alphaJ b) = ((deltaTilde b).comp (pushIMap b etaI)).comp (incB b) :=
    rfl
  rw [this, deltaTilde_eta]; exact deltaB_comp_incB b

private def mkSheafComplex {Y : Type} [TopologicalSpace Y]
    (obj : ℤ → ComplexSheaf Y) (dSucc : ∀ m : ℤ, SheafHom (obj m) (obj (m + 1)))
    (hsq : ∀ m : ℤ, (dSucc (m + 1)).comp (dSucc m) = 0) : SheafCochainComplex Y where
  obj := obj
  d {m n} h := h ▸ dSucc m
  d_sq {m n k} h1 h2 := by subst h1; subst h2; exact hsq m

private def jObj (b : Bool) : ℤ → ComplexSheaf WedgeOfCircles
  | Int.ofNat 0 => pushI b (EI 0)
  | Int.ofNat 1 => prodSheaf (pushI b (EI 1)) skyPt
  | Int.ofNat (r + 2) => pushI b (EI (r + 2))
  | Int.negSucc _ => zeroSheaf WedgeOfCircles

private def jDSucc (b : Bool) : ∀ m : ℤ, SheafHom (jObj b m) (jObj b (m + 1))
  | Int.ofNat 0 => prodMk (pushIMap b (dI 0)) (deltaTilde b)
  | Int.ofNat 1 => (pushIMap b (dI 1)).comp (prodFst (pushI b (EI 1)) skyPt)
  | Int.ofNat (r + 2) => pushIMap b (dI (r + 2))
  | Int.negSucc 0 => 0
  | Int.negSucc (_ + 1) => 0

private def JComplex (b : Bool) : SheafCochainComplex WedgeOfCircles :=
  mkSheafComplex (jObj b) (jDSucc b) fun m => by
    match m with
    | Int.ofNat 0 => exact (pushI_d_exact b 0).1
    | Int.ofNat 1 =>
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      exact congrFun (congrArg DFunLike.coe
        (congrArg (fun k => k.app U) (pushI_d_exact b 1).1)) (Prod.fst s)
    | Int.ofNat (r + 2) => exact (pushI_d_exact b (r + 2)).1
    | Int.negSucc 0 => exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
    | Int.negSucc (_ + 1) => exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _

private theorem jComplex_zero_neg (b : Bool) {n : ℤ} (hn : n < 0) :
    IsZeroSheaf ((JComplex b).obj n) := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact zeroSheaf_isZero

private theorem jComplex_isInjective (b : Bool) (n : ℤ) : IsInjective ((JComplex b).obj n) := by
  match n with
  | Int.ofNat 0 => exact pushI_isInjective b (godObj_isInjective constI 0)
  | Int.ofNat 1 =>
    exact prodSheaf_isInjective (pushI_isInjective b (godObj_isInjective constI 1))
      skyPt_isInjective
  | Int.ofNat (r + 2) => exact pushI_isInjective b (godObj_isInjective constI (r + 2))
  | Int.negSucc _ => exact isInjective_of_isZero zeroSheaf_isZero

private theorem jComplex_ker0 (b : Bool) (U : Opens WedgeOfCircles)
    (z : ((JComplex b).obj 0).obj U) (hz : ((JComplex b).d (rfl : (1 : ℤ) = 0 + 1)).app U z = 0) :
    ∃ a : (constCircle b).obj U, (alphaJ b).app U a = z := by
  have hz1 : (dI 0).app (arcPre b U) z = 0 := congrArg Prod.fst hz
  have hz2 : (deltaTilde b).app U z = 0 := congrArg Prod.snd hz
  obtain ⟨s, rfl⟩ := godD0_ker constI (arcPre b U) z hz1
  have hds : (deltaB b).app U s = 0 := by
    rw [← deltaTilde_eta]; exact hz2
  obtain ⟨a, rfl⟩ := deltaB_ker b U s hds
  exact ⟨a, rfl⟩

private theorem jComplex_alpha_exact (b : Bool) :
    IsStalkExact (alphaJ b) ((JComplex b).d (m := 0) (n := 1) rfl) := by
  refine ⟨SheafHom.ext fun U => LinearMap.ext fun a => Prod.ext ?_ ?_,
    fun x U hx z hz => ?_⟩
  · exact congrFun (congrArg DFunLike.coe
      (congrArg (fun k => k.app (arcPre b U)) (godEta_exact constI).1)) ((incB b).app U a)
  · exact congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) (deltaTilde_alphaJ b))) a
  · obtain ⟨a, ha⟩ := jComplex_ker0 b U z hz
    exact ⟨U, le_refl U, hx, a, ha.trans (((JComplex b).obj 0).res_id U z).symm⟩

private theorem mkSheafComplex_exact {Y : Type} [TopologicalSpace Y]
    {obj : ℤ → ComplexSheaf Y} {dSucc : ∀ m : ℤ, SheafHom (obj m) (obj (m + 1))}
    {hsq : ∀ m : ℤ, (dSucc (m + 1)).comp (dSucc m) = 0} {m n : ℤ} (hn : n = m + 1)
    (h : IsStalkExact (dSucc m) (dSucc (m + 1))) :
    IsStalkExact ((mkSheafComplex obj dSucc hsq).d (sub_add_cancel n 1).symm)
      ((mkSheafComplex obj dSucc hsq).d (rfl : n + 1 = n + 1)) := by
  subst hn
  let C := mkSheafComplex obj dSucc hsq
  have hm : m + 1 - 1 = m := add_sub_cancel_right m 1
  have : ∀ (k : ℤ), m = k → ∀ (hk : m + 1 = k + 1),
      IsStalkExact (C.d (m := k) (n := m + 1) hk) (C.d (m := m + 1) (n := m + 1 + 1) rfl) := by
    intro k e hk; subst e; exact h
  exact this (m + 1 - 1) hm.symm (sub_add_cancel (m + 1) 1).symm

private theorem jComplex_exact_ne_zero (b : Bool) (n : ℤ) (hn : n ≠ 0) :
    IsStalkExact ((JComplex b).d (sub_add_cancel n 1).symm)
      ((JComplex b).d (rfl : n + 1 = n + 1)) := by
  match n with
  | Int.ofNat 0 => exact False.elim (hn rfl)
  | Int.ofNat 1 =>
    refine mkSheafComplex_exact (m := 0) rfl
      ⟨(JComplex b).d_sq (m := 0) (n := 1) (k := 2) rfl rfl, fun x U hx p hp => ?_⟩
    obtain ⟨V₁, hV₁, hx₁, u₀, hu₀⟩ := (pushI_d_exact b 0).2 x U hx (Prod.fst p) hp
    let rem : skyPt.obj V₁ := skyPt.res hV₁ (Prod.snd p) - (deltaTilde b).app V₁ u₀
    obtain ⟨V, hV, hxV, s, hs⟩ := deltaB_stalkSurj b x V₁ hx₁ rem
    refine ⟨V, hV.trans hV₁, hxV,
      (pushI b (EI 0)).res hV u₀ + (pushIMap b etaI).app V s, Prod.ext ?_ ?_⟩
    · change (pushIMap b (dI 0)).app V _ = (pushI b (EI 1)).res (hV.trans hV₁) (Prod.fst p)
      rw [sapp_add, ← (pushIMap b (dI 0)).naturality, hu₀, (pushI b (EI 1)).res_comp]
      rw [show (pushIMap b (dI 0)).app V ((pushIMap b etaI).app V s) =
        (dI 0).app (arcPre b V) (etaI.app (arcPre b V) s) from rfl]
      have h0 := congrFun (congrArg DFunLike.coe
        (congrArg (fun k => k.app (arcPre b V)) (godEta_exact constI).1)) s
      exact add_eq_left.mpr h0
    · change (deltaTilde b).app V _ = skyPt.res (hV.trans hV₁) (Prod.snd p)
      rw [sapp_add, ← (deltaTilde b).naturality]
      have hds : (deltaTilde b).app V ((pushIMap b etaI).app V s) = (deltaB b).app V s :=
        congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app V) (deltaTilde_eta b))) s
      rw [hds, hs]; dsimp only [rem]
      rw [map_sub, skyPt.res_comp, add_sub_cancel]
  | Int.ofNat 2 =>
    refine mkSheafComplex_exact (m := 1) rfl
      ⟨(JComplex b).d_sq (m := 1) (n := 2) (k := 3) rfl rfl, fun x U hx z hz => ?_⟩
    obtain ⟨V, hV, hxV, u, hu⟩ := (pushI_d_exact b 1).2 x U hx z hz
    exact ⟨V, hV, hxV, (u, (0 : skyPt.obj V)), hu⟩
  | Int.ofNat (r + 3) =>
    exact mkSheafComplex_exact (m := Int.ofNat (r + 2)) rfl (pushI_d_exact b (r + 2))
  | Int.negSucc _ =>
    exact ⟨(JComplex b).d_sq _ _, fun x U hx _ _ =>
      ⟨U, le_refl U, hx, 0, (sapp_zero _ _).trans (zeroSheaf_isZero U _).symm⟩⟩

private theorem jComplex_represents (b : Bool) :
    RepresentsInDegreeZero (constCircle b) (JComplex b) := by
  refine ⟨jComplex_exact_ne_zero b, alphaJ b, (jComplex_alpha_exact b).1,
    fun x U hx s ⟨w, hw⟩ => ⟨U, le_refl U, hx, ?_⟩,
    fun x U hx z hz => ?_⟩
  · have h0 : (alphaJ b).app U s = 0 := hw.symm.trans rfl
    exact alphaJ_isMono b U (h0.trans (map_zero _).symm)
  · obtain ⟨a, ha⟩ := jComplex_ker0 b U z hz
    exact ⟨U, le_refl U, hx, a, 0,
      (add_zero _).trans (ha.trans (((JComplex b).obj 0).res_id U z).symm)⟩

private theorem jComplex_isConstructibleInjective (b : Bool) :
    IsConstructibleInjectiveComplex wedgeStratification (JComplex b) := by
  refine ⟨⟨0, fun n hn => jComplex_zero_neg b hn⟩, jComplex_isInjective b,
    ⟨0, fun n hn => jComplex_exact_ne_zero b n (ne_of_gt hn)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hq_ex : ∀ (U : Opens WedgeOfCircles)
        (z : LinearMap.ker (((JComplex b).d (m := 0) (n := 1) rfl).app U)),
        ∃ a : (constCircle b).obj U, (alphaJ b).app U a = z.1 :=
      fun U z => jComplex_ker0 b U z.1 (LinearMap.mem_ker.mp z.2)
    refine ⟨constCircle b, constCircle_isConstructible b,
      fun U =>
        { toFun := fun z => (hq_ex U z).choose
          map_add' := fun z₁ z₂ => alphaJ_isMono b U <| by
            rw [map_add, (hq_ex U _).choose_spec, (hq_ex U z₁).choose_spec,
              (hq_ex U z₂).choose_spec]; rfl
          map_smul' := fun c z => alphaJ_isMono b U <| by
            rw [map_smul, (hq_ex U _).choose_spec, (hq_ex U z).choose_spec]; rfl },
      fun {U V} h z => alphaJ_isMono b V <|
        ((alphaJ b).naturality h (hq_ex U z).choose).symm.trans
          ((congrArg ((pushI b (EI 0)).res h) (hq_ex U z).choose_spec).trans
            (hq_ex V ⟨_, _⟩).choose_spec.symm),
      fun U w => alphaJ_isMono b U <|
        (hq_ex U _).choose_spec.trans
          ((sheafHom_zero_app U w).trans (sapp_zero (alphaJ b) U).symm),
      fun x U hx z hz => ⟨U, le_refl U, hx, 0, by
        have hz0 : z.1 = 0 := (hq_ex U z).choose_spec.symm.trans
          ((congrArg ((alphaJ b).app U) hz).trans (sapp_zero (alphaJ b) U))
        exact (sapp_zero _ U).trans ((congrArg ((pushI b (EI 0)).res (le_refl U)) hz0).trans
          (sres_zero (pushI b (EI 0)) (le_refl U))).symm⟩,
      fun x U hx s => ⟨U, le_refl U, hx,
        ⟨(alphaJ b).app U s, LinearMap.mem_ker.mpr <| congrFun (congrArg DFunLike.coe
          (congrArg (fun k => k.app U) (jComplex_alpha_exact b).1)) s⟩,
        alphaJ_isMono b U <|
          (hq_ex U _).choose_spec.trans (congrArg ((alphaJ b).app U)
            ((constCircle b).res_id U s).symm)⟩⟩
  · refine ⟨zeroSheaf WedgeOfCircles, zeroSheaf_isConstructible, fun _ => 0,
      fun _ _ => rfl, fun _ _ => rfl,
      fun x U hx z _ => (jComplex_exact_ne_zero b n hn).2 x U hx z.1 (LinearMap.mem_ker.mp z.2),
      fun x U hx s => ⟨U, le_refl U, hx, 0, (zeroSheaf_isZero U _).symm⟩⟩

/-! ### Section 5: Cohomology of `Hom•(J_a, J_b)` and the degree-1 cocycles `E_{a,b}` -/

private def castSheafHom {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {k₁ k₂ l₁ l₂ : ℤ} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (f : SheafHom (C.obj k₁) (D.obj l₁)) : SheafHom (C.obj k₂) (D.obj l₂) :=
  hk ▸ hl ▸ f

private theorem neg_one_zpow_mul_self (m : ℤ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]

private theorem neg_one_zpow_succ (m : ℤ) : ((-1 : ℂ) ^ (m + 1)) = -((-1 : ℂ) ^ m) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, mul_neg_one]

private theorem neg_one_zpow_ne_zero (m : ℤ) : ((-1 : ℂ) ^ m) ≠ 0 :=
  zpow_ne_zero m (by norm_num)

private def singleDGHom {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    (k₀ l₀ n : ℤ) (u : SheafHom (C.obj k₀) (D.obj l₀)) : SheafDGHom C D n :=
  fun k l _ =>
    if hk : k = k₀ then
      if hl : l = l₀ then castSheafHom hk.symm hl.symm u else 0
    else 0

private theorem singleDGHom_self {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    (k₀ l₀ n : ℤ) (u : SheafHom (C.obj k₀) (D.obj l₀)) (h : l₀ = k₀ + n) :
    singleDGHom k₀ l₀ n u k₀ l₀ ⟨h⟩ = u := by
  simp [singleDGHom, castSheafHom]

private theorem singleDGHom_of_ne {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    (k₀ l₀ n : ℤ) (u : SheafHom (C.obj k₀) (D.obj l₀)) {k l : ℤ} (hk : k ≠ k₀)
    (h : PLift (l = k + n)) : singleDGHom k₀ l₀ n u k l h = 0 := by
  simp [singleDGHom, hk]

private theorem sheafDGHom_ext {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {n : ℤ} {f g : SheafDGHom C D n}
    (h : ∀ k : ℤ, f k (k + n) ⟨rfl⟩ = g k (k + n) ⟨rfl⟩) : f = g := by
  funext k l ⟨hkl⟩; subst hkl; exact h k

private theorem sheafDGDiff_apply {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {m n : ℤ} (hmn : n = m + 1) (f : SheafDGHom C D m) (k l : ℤ) (hkl : l = k + n) :
    sheafDGDiff hmn f k l ⟨hkl⟩ =
      (D.d (by omega : l = (k + m) + 1)).comp (f k (k + m) ⟨rfl⟩) -
        ((-1 : ℂ) ^ m) • ((f (k + 1) l ⟨by omega⟩).comp (C.d (rfl : k + 1 = k + 1))) := rfl

private def EHom (a b : Bool) : SheafDGHom (JComplex a) (JComplex b) 1 :=
  singleDGHom 0 1 1 ((prodInr (pushI b (EI 1)) skyPt).comp (piPlusTilde a))

private theorem EHom_cocycle (a b : Bool) : sheafDGDiff (rfl : (2 : ℤ) = 1 + 1) (EHom a b) = 0 := by
  refine sheafDGHom_ext fun k => ?_
  rw [sheafDGDiff_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : EHom a b 0 (0 + 1) ⟨rfl⟩ =
        (prodInr (pushI b (EI 1)) skyPt).comp (piPlusTilde a) := singleDGHom_self 0 1 1 _ rfl
    have h2 : EHom a b (0 + 1) (0 + 2) ⟨by omega⟩ = 0 := singleDGHom_of_ne 0 1 1 _ (by omega) _
    rw [h1, h2]
    refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
    rw [sheafHom_sub_app, sheafHom_smul_app, sheafHom_comp_app, sheafHom_zero_app, smul_zero,
      sub_zero]
    exact sapp_zero (pushIMap b (dI 1)) U
  · have h1 : EHom a b k (k + 1) ⟨rfl⟩ = 0 := singleDGHom_of_ne 0 1 1 _ hk0 _
    rw [h1]
    by_cases hk1 : k = -1
    · subst hk1
      have hd : (JComplex a).d (m := -1) (n := -1 + 1) rfl = 0 := rfl
      rw [hd]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => by
        rw [sheafHom_sub_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero,
          sheafHom_smul_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero, smul_zero, sub_self]
        rfl
    · have h2 : EHom a b (k + 1) (k + 2) ⟨by omega⟩ = 0 :=
        singleDGHom_of_ne 0 1 1 _ (by omega) _
      rw [h2]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => by
        rw [sheafHom_sub_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero,
          sheafHom_smul_app, sheafHom_comp_app, sheafHom_zero_app, smul_zero, sub_self]
        rfl

private theorem stalkExact_shift {Y : Type} [TopologicalSpace Y] (C : SheafCochainComplex Y)
    {n m k : ℤ} (hm : m = n - 1) (hk : k = n + 1)
    (h : IsStalkExact (C.d (sub_add_cancel n 1).symm) (C.d (rfl : n + 1 = n + 1))) :
    IsStalkExact (C.d (by omega : n = m + 1)) (C.d (by omega : k = n + 1)) := by
  subst hm; subst hk; exact h

private theorem sheafDGId_d_comm {Y : Type} [TopologicalSpace Y] (C : SheafCochainComplex Y)
    (k l₁ l₂ : ℤ) (h1 : l₁ = k + 0) (h2 : l₂ = (k + 1) + 0) :
    (C.d (by omega : l₂ = l₁ + 1)).comp (sheafDGId C k l₁ ⟨h1⟩) =
      (sheafDGId C (k + 1) l₂ ⟨h2⟩).comp (C.d (m := k) (n := k + 1) rfl) := by
  have e1 : l₁ = k := by omega
  have e2 : l₂ = k + 1 := by omega
  subst e1; subst e2; rfl

private theorem cast_comp_d_eq {Y : Type} [TopologicalSpace Y] (C D : SheafCochainComplex Y)
    {a b₁ b₂ c : ℤ} (hb : b₁ = b₂) (hc : c = b₂ + 1) (u : SheafHom (C.obj a) (D.obj b₁)) :
    (D.d (by omega : c = b₁ + 1)).comp u =
      (D.d hc).comp (castSheafHom rfl hb u) := by
  subst hb; rfl

private theorem cast_dgHom_eq {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {n : ℤ} (f : SheafDGHom C D n) {k₁ k₂ l₁ l₂ : ℤ} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (h1 : PLift (l₁ = k₁ + n)) (h2 : PLift (l₂ = k₂ + n)) :
    castSheafHom hk hl (f k₁ l₁ h1) = f k₂ l₂ h2 := by
  subst hk; subst hl; cases h1; cases h2; rfl

private theorem d_dgHom_d_app {Y : Type} [TopologicalSpace Y] {C D E : SheafCochainComplex Y}
    {p q : ℤ} (g : SheafDGHom D E p) (f : SheafDGHom C D q)
    {a b₁ b₂ c : ℤ} (hb : b₁ = b₂)
    (hg1 : PLift (c = b₁ + p)) (hg2 : PLift (c = b₂ + p))
    (hf1 : PLift (b₁ = a + q)) (hf2 : PLift (b₂ = a + q))
    (U : Opens Y) (x : (C.obj a).obj U) :
    (g b₁ c hg1).app U ((f a b₁ hf1).app U x) =
      (g b₂ c hg2).app U ((f a b₂ hf2).app U x) := by
  subst hb; cases hg1; cases hg2; cases hf1; cases hf2; rfl

private theorem d_after_dgHom_app {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {n : ℤ} (f : SheafDGHom C D n) {k l₁ l₂ m : ℤ} (hl : l₁ = l₂)
    (h1 : PLift (l₁ = k + n)) (h2 : PLift (l₂ = k + n)) (hm1 : m = l₁ + 1) (hm2 : m = l₂ + 1)
    (U : Opens Y) (x : (C.obj k).obj U) :
    (D.d hm1).app U ((f k l₁ h1).app U x) = (D.d hm2).app U ((f k l₂ h2).app U x) := by
  subst hl; cases h1; cases h2; rfl

private def eiObj : ℤ → ComplexSheaf I01
  | Int.ofNat r => EI r
  | Int.negSucc _ => zeroSheaf I01

private def eiDSucc : ∀ m : ℤ, SheafHom (eiObj m) (eiObj (m + 1))
  | Int.ofNat r => dI r
  | Int.negSucc _ => 0

private def EIComplex : SheafCochainComplex I01 :=
  mkSheafComplex eiObj eiDSucc fun m => by
    match m with
    | Int.ofNat r => exact (godD_exact constI r).1
    | Int.negSucc 0 => exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
    | Int.negSucc (_ + 1) => exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _

private theorem eiComplex_isInjective (n : ℤ) : IsInjective (EIComplex.obj n) := by
  match n with
  | Int.ofNat r => exact godObj_isInjective constI r
  | Int.negSucc _ => exact isInjective_of_isZero zeroSheaf_isZero

private theorem eiComplex_exact_ne_zero (n : ℤ) (hn : n ≠ 0) :
    IsStalkExact (EIComplex.d (sub_add_cancel n 1).symm) (EIComplex.d (rfl : n + 1 = n + 1)) := by
  match n with
  | Int.ofNat 0 => exact False.elim (hn rfl)
  | Int.ofNat (r + 1) =>
    exact mkSheafComplex_exact (obj := eiObj) (dSucc := eiDSucc) (hsq := _)
      (m := Int.ofNat r) (n := Int.ofNat (r + 1)) rfl (godD_exact constI r)
  | Int.negSucc _ =>
    exact ⟨EIComplex.d_sq _ _, fun x U hx _ _ =>
      ⟨U, le_refl U, hx, 0, (sapp_zero _ _).trans (zeroSheaf_isZero U _).symm⟩⟩

private def pushEIComplex (b : Bool) : SheafCochainComplex WedgeOfCircles :=
  mkSheafComplex (fun m => pushI b (EIComplex.obj m))
    (fun m => pushIMap b (EIComplex.d (rfl : m + 1 = m + 1)))
    fun _ => SheafHom.ext fun U => LinearMap.ext fun s =>
      congrFun (congrArg DFunLike.coe
        (congrArg (fun k => k.app (arcPre b U)) (EIComplex.d_sq rfl rfl))) s

private theorem hom_constI_eq_of_top {G : ComplexSheaf I01} (f₁ f₂ : SheafHom constI G)
    (h : f₁.app ⊤ (constISec ⊤ 1) = f₂.app ⊤ (constISec ⊤ 1)) : f₁ = f₂ := by
  refine SheafHom.ext fun U => LinearMap.ext fun s => eq_of_sub_eq_zero <|
    sheaf_eq_zero_of_locally_zero G fun x hx => ?_
  obtain ⟨O, hOo, hxO, hOc⟩ := (Subtype.property s).exists_open ⟨x, hx, trivial⟩
  obtain ⟨T, hTo, rfl⟩ := isOpen_induced_iff.mp hOo
  let V : Opens I01 := U ⊓ ⟨T, hTo⟩
  let c : ℂ := Subtype.val s ⟨x, hx, trivial⟩
  have hres : constI.res (inf_le_left : V ≤ U) s =
      c • constI.res (le_top : V ≤ ⊤) (constISec ⊤ 1) :=
    Subtype.ext (funext fun y => by
      change Subtype.val s ⟨y.1, y.2.1.1, trivial⟩ = c * 1
      rw [mul_one]; exact hOc ⟨y.1, y.2.1.1, trivial⟩ y.2.1.2)
  refine ⟨V, inf_le_left, ⟨hx, hxO⟩, ?_⟩
  rw [map_sub, f₁.naturality, f₂.naturality, hres, map_smul, map_smul,
    ← f₁.naturality, ← f₂.naturality, h, sub_self]

private def constIToSkyProd (S : I01 → Type) [∀ x, AddCommGroup (S x)] [∀ x, Module ℂ (S x)]
    (w : (skyProd S).obj ⊤) : SheafHom constI (skyProd S) where
  app _ :=
    { toFun := fun s x hx => Subtype.val s ⟨x, hx.down, trivial⟩ • w x ⟨trivial⟩
      map_add' := fun a b => funext fun _ => funext fun _ =>
        add_smul (Subtype.val a _) (Subtype.val b _) _
      map_smul' := fun c a => funext fun _ => funext fun _ =>
        mul_smul c (Subtype.val a _) _ }
  naturality _ _ := rfl

private theorem godObj_eq_sky (m : ℕ) :
    ∃ (S : I01 → Type) (_ : ∀ x, AddCommGroup (S x)) (_ : ∀ x, Module ℂ (S x)),
      EI m = skyProd S := by
  cases m with
  | zero => exact ⟨Stalk constI, inferInstance, inferInstance, rfl⟩
  | succ r =>
    cases r with
    | zero =>
      let t := godementBase constI
      exact ⟨fun x => Stalk t.B x ⧸ LinearMap.range (stalkMap t.f x),
        inferInstance, inferInstance, rfl⟩
    | succ s =>
      let t := godementIter constI s
      exact ⟨fun x => Stalk t.B x ⧸ LinearMap.range (stalkMap t.f x),
        inferInstance, inferInstance, rfl⟩

private theorem constIToEI_exists (m : ℕ) (w : (EI m).obj ⊤) :
    ∃ h : SheafHom constI (EI m), h.app ⊤ (constISec ⊤ 1) = w := by
  obtain ⟨S, hA, hM, heq⟩ := godObj_eq_sky m
  have h : ∀ (M : ComplexSheaf I01), M = skyProd S → ∀ w' : M.obj ⊤,
      ∃ k : SheafHom constI M, k.app ⊤ (constISec ⊤ 1) = w' := by
    rintro _ rfl w'
    exact ⟨constIToSkyProd S w', funext fun x => funext fun hx => one_smul ℂ (w' x hx)⟩
  exact h (EI m) heq w

private noncomputable def constIToEI (m : ℕ) (w : (EI m).obj ⊤) : SheafHom constI (EI m) :=
  (constIToEI_exists m w).choose

private theorem constIToEI_top_one (m : ℕ) (w : (EI m).obj ⊤) :
    (constIToEI m w).app ⊤ (constISec ⊤ 1) = w :=
  (constIToEI_exists m w).choose_spec

/-- Ascending null-homotopy on `EIComplex`: any `n`-cocycle `f` equipped with `g₀ : EI 0 → EI (n-1)`
with `(d g₀ - f₀) ∘ etaI = 0` is a coboundary `sheafDGDiff _ g = f`. -/
private theorem ei_nullhomotopic_of_base {n : ℤ} (f : SheafDGHom EIComplex EIComplex n)
    (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0)
    (g₀ : SheafHom (EIComplex.obj 0) (EIComplex.obj (0 + (n - 1))))
    (hg₀ : ((EIComplex.d (by omega : (0 : ℤ) + n = (0 + (n - 1)) + 1)).comp g₀ -
      f 0 (0 + n) ⟨rfl⟩).comp etaI = 0) :
    ∃ g : SheafDGHom EIComplex EIComplex (n - 1),
      sheafDGDiff (sub_add_cancel n 1).symm g = f := by
  let sgn : ℂ := (-1 : ℂ) ^ (n - 1)
  have hsgn2 : sgn * sgn = 1 := neg_one_zpow_mul_self (n - 1)
  have hsgn_n : ((-1 : ℂ) ^ n) = -sgn := by
    conv_lhs => rw [← sub_add_cancel n 1]; exact neg_one_zpow_succ (n - 1)
  have hf_eq : ∀ k : ℤ,
      (f (k + 1) (k + 1 + n) ⟨rfl⟩).comp (EIComplex.d (rfl : k + 1 = k + 1)) =
        (-sgn) • ((EIComplex.d (by omega : k + 1 + n = (k + n) + 1)).comp
          (f k (k + n) ⟨rfl⟩)) := fun k => by
    have h0 : sheafDGDiff (rfl : n + 1 = n + 1) f k (k + (n + 1)) ⟨rfl⟩ = 0 := by
      rw [hf]; rfl
    rw [sheafDGDiff_apply] at h0
    have h1 := sub_eq_zero.mp h0
    have h2 : ((-1 : ℂ) ^ n) • ((f (k + 1) (k + 1 + n) ⟨rfl⟩).comp
        (EIComplex.d (rfl : k + 1 = k + 1))) =
        (EIComplex.d (by omega : k + 1 + n = (k + n) + 1)).comp (f k (k + n) ⟨rfl⟩) := by
      have hc : f (k + 1) (k + 1 + n) ⟨rfl⟩ =
          castSheafHom rfl (by omega : k + (n + 1) = k + 1 + n)
            (f (k + 1) (k + (n + 1)) ⟨by omega⟩) :=
        (cast_dgHom_eq f (rfl : k + 1 = k + 1) (by omega : k + (n + 1) = k + 1 + n)
          ⟨by omega⟩ ⟨rfl⟩).symm
      rw [hc]
      have hd : ∀ (a b : ℤ) (hab : a = b) (ha : a = (k + n) + 1)
          (u : SheafHom (EIComplex.obj (k + 1)) (EIComplex.obj a))
          (v : SheafHom (EIComplex.obj k) (EIComplex.obj (k + n))),
          ((-1 : ℂ) ^ n) • (u.comp (EIComplex.d (m := k) (n := k + 1) rfl)) =
            (EIComplex.d ha).comp v →
          ((-1 : ℂ) ^ n) • ((castSheafHom rfl hab u).comp
              (EIComplex.d (m := k) (n := k + 1) rfl)) =
            (EIComplex.d (hab ▸ ha)).comp v := by
        rintro _ _ rfl _ _ _ h; exact h
      exact hd (k + (n + 1)) (k + 1 + n) (by omega) (by omega) _ _ h1.symm
    have h3 := congrArg (((-1 : ℂ) ^ n) • ·) h2
    rw [smul_smul, neg_one_zpow_mul_self, one_smul, hsgn_n] at h3
    exact h3
  have h01 : (0 : ℤ) + n = (0 : ℤ) + 1 + (n - 1) := by omega
  obtain ⟨g₁, hg₁⟩ := extend_of_stalkExact etaI (EIComplex.d (m := 0) (n := 1) rfl)
    (EIComplex.obj 2) (EIComplex.d (m := 1) (n := 2) rfl)
    (godEta_exact constI) (godD_exact constI 0) (eiComplex_isInjective ((0 : ℤ) + 1 + (n - 1)))
    (castSheafHom rfl h01
      (sgn • ((EIComplex.d (by omega : (0 : ℤ) + n = (0 + (n - 1)) + 1)).comp g₀ -
        f 0 (0 + n) ⟨rfl⟩)))
    (by
      let u0 := (EIComplex.d (by omega : (0 : ℤ) + n = (0 + (n - 1)) + 1)).comp g₀ -
        f 0 (0 + n) ⟨rfl⟩
      have hkill : (sgn • u0).comp etaI = 0 :=
        SheafHom.ext fun U => LinearMap.ext fun s => by
          have hs := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hg₀)) s
          change sgn • (u0.comp etaI).app U s = 0
          rw [hs, sheafHom_zero_app, smul_zero]
      change (castSheafHom rfl h01 (sgn • u0)).comp etaI = 0
      generalize sgn • u0 = v at hkill ⊢
      revert h01 v hkill; generalize (0 : ℤ) + 1 + (n - 1) = b; rintro rfl v hk; exact hk)
  have hg₀_eq : (EIComplex.d (by omega : (0 : ℤ) + n = (0 + (n - 1)) + 1)).comp g₀ -
      sgn • ((castSheafHom rfl h01.symm g₁).comp (EIComplex.d (m := 0) (n := 1) rfl)) =
      f 0 (0 + n) ⟨rfl⟩ := by
    have hg1' : (castSheafHom rfl h01.symm g₁).comp (EIComplex.d (m := 0) (n := 1) rfl) =
        sgn • ((EIComplex.d (by omega : (0 : ℤ) + n = (0 + (n - 1)) + 1)).comp g₀ -
          f 0 (0 + n) ⟨rfl⟩) := by
      revert h01 g₁ hg₁; generalize (0 : ℤ) + 1 + (n - 1) = b; rintro rfl g₁ hg₁; exact hg₁
    rw [hg1', smul_smul, hsgn2, one_smul, sub_sub_cancel]
  have hstep : ∀ (r : ℕ)
      (ga : SheafHom (EIComplex.obj r) (EIComplex.obj ((r : ℤ) + (n - 1))))
      (gb : SheafHom (EIComplex.obj ((r : ℤ) + 1)) (EIComplex.obj ((r : ℤ) + 1 + (n - 1)))),
      (EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp ga -
        sgn • ((castSheafHom rfl (by omega) gb).comp
          (EIComplex.d (rfl : (r : ℤ) + 1 = (r : ℤ) + 1))) =
        f r ((r : ℤ) + n) ⟨rfl⟩ →
      { gc : SheafHom (EIComplex.obj ((r : ℤ) + 1 + 1))
          (EIComplex.obj ((r : ℤ) + 1 + 1 + (n - 1))) //
        (EIComplex.d (by omega : (r : ℤ) + 1 + n = ((r : ℤ) + 1 + (n - 1)) + 1)).comp gb -
          sgn • ((castSheafHom rfl (by omega) gc).comp
            (EIComplex.d (rfl : (r : ℤ) + 1 + 1 = (r : ℤ) + 1 + 1))) =
          f ((r : ℤ) + 1) ((r : ℤ) + 1 + n) ⟨rfl⟩ } := fun r ga gb hprev => by
    let k : ℤ := (r : ℤ) + 1
    let gb' : SheafHom (EIComplex.obj k) (EIComplex.obj ((r : ℤ) + n)) :=
      castSheafHom rfl (by omega) gb
    let rhs := sgn • ((EIComplex.d (by omega : k + n = (k + (n - 1)) + 1)).comp gb -
      f k (k + n) ⟨rfl⟩)
    have hvan : rhs.comp (EIComplex.d (rfl : k = (r : ℤ) + 1)) = 0 := by
      have hgb : gb'.comp (EIComplex.d (rfl : k = (r : ℤ) + 1)) =
          sgn • ((EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp ga -
            f r ((r : ℤ) + n) ⟨rfl⟩) := by
        have h1 : sgn • (gb'.comp (EIComplex.d (rfl : k = (r : ℤ) + 1))) =
            (EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp ga -
              f r ((r : ℤ) + n) ⟨rfl⟩ := eq_sub_of_add_eq' (eq_add_of_sub_eq hprev).symm
        have h2 := congrArg (sgn • ·) h1
        rwa [smul_smul, hsgn2, one_smul] at h2
      have hfk := hf_eq r
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      dsimp only [rhs]
      rw [sheafHom_comp_app, sheafHom_smul_app, sheafHom_sub_app, sheafHom_comp_app]
      have hgb_s : (EIComplex.d (by omega : k + n = (k + (n - 1)) + 1)).app U
          (gb.app U ((EIComplex.d (rfl : k = (r : ℤ) + 1)).app U s)) =
          (EIComplex.d (by omega : k + n = ((r : ℤ) + n) + 1)).app U
            ((gb'.comp (EIComplex.d (rfl : k = (r : ℤ) + 1))).app U s) :=
        congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U)
          (cast_comp_d_eq EIComplex EIComplex (by omega : k + (n - 1) = (r : ℤ) + n)
            (by omega : k + n = ((r : ℤ) + n) + 1) gb))) _
      have hfk_s : (f k (k + n) ⟨rfl⟩).app U ((EIComplex.d (rfl : k = (r : ℤ) + 1)).app U s) =
          ((f k (k + n) ⟨rfl⟩).comp (EIComplex.d (rfl : k = (r : ℤ) + 1))).app U s := rfl
      rw [hgb_s, hgb, hfk_s, hfk, sheafHom_smul_app, sapp_smul, sheafHom_sub_app, sapp_sub]
      have hdsq : (EIComplex.d (by omega : k + n = ((r : ℤ) + n) + 1)).app U
          (((EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp ga).app U s) =
          0 := congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app U)
            (EIComplex.d_sq (m := (r : ℤ) + (n - 1)) (n := (r : ℤ) + n)
              (k := k + n) (by omega) (by omega)))) (ga.app U s)
      rw [hdsq, zero_sub, smul_neg, sheafHom_smul_app, neg_smul, sub_neg_eq_add]
      rw [sheafHom_comp_app]
      change sgn • (-(sgn • _) + sgn • _) = 0
      rw [neg_add_cancel, smul_zero]
    have hkn : k + n = k + 1 + (n - 1) := by omega
    have hvan' : (castSheafHom rfl hkn rhs).comp (EIComplex.d (rfl : k = (r : ℤ) + 1)) = 0 := by
      generalize rhs = v at hvan ⊢
      revert hkn v hvan; generalize k + 1 + (n - 1) = b; rintro rfl v hv; exact hv
    have hex1 : IsStalkExact (EIComplex.d (rfl : k = (r : ℤ) + 1))
        (EIComplex.d (rfl : k + 1 = k + 1)) := godD_exact constI r
    have hex2 : IsStalkExact (EIComplex.d (rfl : k + 1 = k + 1))
        (EIComplex.d (rfl : k + 1 + 1 = k + 1 + 1)) := godD_exact constI (r + 1)
    have hex := extend_of_stalkExact _ _ _ _ hex1 hex2
      (eiComplex_isInjective (k + 1 + (n - 1))) (castSheafHom rfl hkn rhs) hvan'
    refine ⟨hex.choose, ?_⟩
    have hc : (castSheafHom rfl hkn.symm hex.choose).comp (EIComplex.d (rfl : k + 1 = k + 1)) =
        rhs := by
      have hd : ∀ (b : ℤ) (hb : k + n = b)
          (gc : SheafHom (EIComplex.obj (k + 1)) (EIComplex.obj b)),
          gc.comp (EIComplex.d (rfl : k + 1 = k + 1)) = castSheafHom rfl hb rhs →
          (castSheafHom rfl hb.symm gc).comp (EIComplex.d (rfl : k + 1 = k + 1)) = rhs := by
        rintro _ rfl _ h; exact h
      exact hd _ hkn hex.choose hex.choose_spec
    rw [hc]; dsimp only [rhs]; rw [smul_smul, hsgn2, one_smul, sub_sub_cancel]
  let Pair (r : ℕ) : Type :=
    Σ (ga : SheafHom (EIComplex.obj r) (EIComplex.obj ((r : ℤ) + (n - 1))))
      (gb : SheafHom (EIComplex.obj ((r : ℤ) + 1)) (EIComplex.obj ((r : ℤ) + 1 + (n - 1)))),
      PLift ((EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp ga -
        sgn • ((castSheafHom rfl (by omega) gb).comp
          (EIComplex.d (rfl : (r : ℤ) + 1 = (r : ℤ) + 1))) =
        f r ((r : ℤ) + n) ⟨rfl⟩)
  let seq : ∀ r : ℕ, Pair r := Nat.rec ⟨g₀, g₁, ⟨hg₀_eq⟩⟩ fun r pr =>
    let sc := hstep r pr.1 pr.2.1 pr.2.2.down
    ⟨pr.2.1, sc.1, ⟨sc.2⟩⟩
  let g : SheafDGHom EIComplex EIComplex (n - 1) := fun k l hkl =>
    match k with
    | Int.ofNat r => castSheafHom rfl (by
        have h := hkl.down; change l = (r : ℤ) + (n - 1) at h; omega) (seq r).1
    | Int.negSucc _ => 0
  refine ⟨g, sheafDGHom_ext fun k => ?_⟩
  rw [sheafDGDiff_apply]
  match k with
  | Int.ofNat r =>
    change (EIComplex.d (by omega : (r : ℤ) + n = ((r : ℤ) + (n - 1)) + 1)).comp (seq r).1 -
      sgn • ((castSheafHom rfl (by omega : (r : ℤ) + 1 + (n - 1) = (r : ℤ) + n) (seq r).2.1).comp
        (EIComplex.d (rfl : (r : ℤ) + 1 = (r : ℤ) + 1))) = f (r : ℤ) ((r : ℤ) + n) ⟨rfl⟩
    exact (seq r).2.2.down
  | Int.negSucc _ =>
    exact SheafHom.ext fun U => LinearMap.ext fun s => by
      have hs : s = 0 := zeroSheaf_isZero U s
      rw [hs, map_zero, map_zero]

private theorem ei_dghom_exact_ne_zero {n : ℤ} (hn : n ≠ 0)
    (f : SheafDGHom EIComplex EIComplex n) (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0) :
    ∃ g : SheafDGHom EIComplex EIComplex (n - 1),
      sheafDGDiff (sub_add_cancel n 1).symm g = f := by
  by_cases hneg : n < 0
  · refine ei_nullhomotopic_of_base f hf 0 ?_
    obtain ⟨r, hr⟩ := Int.eq_negSucc_of_lt_zero (by omega : (0 : ℤ) + n < 0)
    refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
    have h0n : ((f 0 (0 + n) ⟨rfl⟩).app U (etaI.app U s)) = 0 := by
      generalize (f 0 (0 + n) ⟨rfl⟩).app U (etaI.app U s) = z
      revert hr z; generalize (0 : ℤ) + n = m; rintro rfl z; exact zeroSheaf_isZero U z
    let es : (EIComplex.obj 0).obj U := etaI.app U s
    have h0n' : (f 0 (0 + n) ⟨rfl⟩).app U es = 0 := h0n
    have h1 := sheafHom_sub_app
      ((EIComplex.d (m := 0 + (n - 1)) (n := 0 + n) (by omega)).comp (0 : SheafHom _ _))
      (f 0 (0 + n) ⟨rfl⟩) U es
    exact h1.trans
      (by rw [sheafHom_comp_app, sheafHom_zero_app, sapp_zero, h0n', sub_self]; rfl)
  · have hpos : 0 < n := lt_of_le_of_ne (not_lt.mp hneg) hn.symm
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have hm1 : (0 : ℤ) + ((m : ℤ) + 1) = Int.ofNat (m + 1) := by
      change (0 : ℤ) + ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ); omega
    let f₀ : SheafHom (EI 0) (EI (m + 1)) := castSheafHom rfl hm1 (f 0 (0 + ((m : ℤ) + 1)) ⟨rfl⟩)
    have hdf₀ : (dI (m + 1)).comp (f₀.comp etaI) = 0 := by
      have h0 : sheafDGDiff (rfl : (m : ℤ) + 1 + 1 = (m : ℤ) + 1 + 1) f 0
          (0 + ((m : ℤ) + 1 + 1)) ⟨rfl⟩ = 0 := by rw [hf]; rfl
      rw [sheafDGDiff_apply] at h0
      have h1 := sub_eq_zero.mp h0
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      have h2 := congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) h1)) (etaI.app U s)
      have heta0 : (dI 0).app U (etaI.app U s) = 0 := congrFun (congrArg DFunLike.coe
        (congrArg (fun k => k.app U) (godEta_exact constI).1)) s
      have hm2 : (0 : ℤ) + ((m : ℤ) + 1 + 1) = Int.ofNat (m + 2) := by
        change (0 : ℤ) + ((m : ℤ) + 1 + 1) = ((m + 2 : ℕ) : ℤ); omega
      suffices hs : ((EIComplex.d (by omega : (0 : ℤ) + ((m : ℤ) + 1 + 1) =
          (0 + ((m : ℤ) + 1)) + 1)).comp (f 0 (0 + ((m : ℤ) + 1)) ⟨rfl⟩)).app U
          (etaI.app U s) = 0 by
        have hc : ∀ (a b : ℤ) (ha : a = Int.ofNat (m + 1)) (hb : b = Int.ofNat (m + 2))
            (u : SheafHom (EIComplex.obj 0) (EIComplex.obj a)),
            ((EIComplex.d (by omega : b = a + 1)).comp u).app U (etaI.app U s) = 0 →
            ((dI (m + 1)).comp (castSheafHom rfl ha u)).app U (etaI.app U s) = 0 := by
          rintro _ _ rfl rfl u hu; exact hu
        exact hc _ _ hm1 hm2 _ hs
      rw [h2]; exact (sheafHom_smul_app _ _ U _).trans (by
        let es : (EIComplex.obj 0).obj U := etaI.app U s
        have heta0' : (EIComplex.d (m := (0 : ℤ)) (n := 0 + 1) rfl).app U es = 0 := heta0
        have hfe : ((f (0 + 1) (0 + ((m : ℤ) + 1 + 1)) ⟨by omega⟩).comp
            (EIComplex.d (m := (0 : ℤ)) (n := 0 + 1) rfl)).app U es = 0 := by
          rw [sheafHom_comp_app, heta0']; exact sapp_zero _ U
        exact (congrArg _ hfe).trans (smul_zero _))
    let z : (EI (m + 1)).obj (subIoo 0 1) :=
      (EI (m + 1)).res (le_of_eq subIoo_eq_top) ((f₀.comp etaI).app ⊤ (constISec ⊤ 1))
    have hz : (dI (m + 1)).app _ z = 0 := by
      rw [← (dI (m + 1)).naturality]
      have : (dI (m + 1)).app ⊤ ((f₀.comp etaI).app ⊤ (constISec ⊤ 1)) = 0 :=
        congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app ⊤) hdf₀)) (constISec ⊤ 1)
      rw [this, map_zero]
    obtain ⟨w₀, hw₀⟩ := ei_subIoo_exact m 0 1 (le_refl 0) zero_lt_one (le_refl 1) z hz
    let w : (EI m).obj ⊤ := (EI m).res (le_of_eq subIoo_eq_top.symm) w₀
    have hw : (dI m).app ⊤ w = (f₀.comp etaI).app ⊤ (constISec ⊤ 1) := by
      rw [← (dI m).naturality, hw₀]; dsimp only [z]
      rw [(EI (m + 1)).res_comp, (EI (m + 1)).res_id]
    have hfeq : (dI m).comp (constIToEI m w) = f₀.comp etaI :=
      hom_constI_eq_of_top _ _ (by rw [sheafHom_comp_app, constIToEI_top_one, hw])
    obtain ⟨g₀, hg₀⟩ := godObj_isInjective constI m _ _ etaI (godEta_isMono constI)
      (constIToEI m w)
    have hsub : (0 : ℤ) + ((m : ℤ) + 1 - 1) = Int.ofNat m := by
      change (0 : ℤ) + ((m : ℤ) + 1 - 1) = (m : ℤ); omega
    refine ei_nullhomotopic_of_base f hf (castSheafHom rfl hsub.symm g₀) ?_
    let etaI' : SheafHom constI (EIComplex.obj 0) := etaI
    have hcomp_eq : ((EIComplex.d (by omega : (0 : ℤ) + ((m : ℤ) + 1) =
          (0 + ((m : ℤ) + 1 - 1)) + 1)).comp (castSheafHom rfl hsub.symm g₀)).comp etaI' =
        (castSheafHom rfl hm1.symm ((dI m).comp g₀)).comp etaI' := by
      have hc : ∀ (k l : ℤ) (hk : k = Int.ofNat m) (hl : l = Int.ofNat (m + 1)),
          ((EIComplex.d (by omega : l = k + 1)).comp (castSheafHom rfl hk.symm g₀)).comp etaI' =
            (castSheafHom rfl hl.symm ((dI m).comp g₀)).comp etaI' := by
        rintro _ _ rfl rfl; rfl
      exact hc _ _ hsub hm1
    have htot : ((EIComplex.d (by omega : (0 : ℤ) + ((m : ℤ) + 1) =
          (0 + ((m : ℤ) + 1 - 1)) + 1)).comp (castSheafHom rfl hsub.symm g₀)).comp etaI' =
        (f 0 (0 + ((m : ℤ) + 1)) ⟨rfl⟩).comp etaI' := by
      rw [hcomp_eq]
      have hdg : ((dI m).comp g₀).comp etaI = f₀.comp etaI := by
        change (dI m).comp (g₀.comp etaI) = _; rw [← hg₀]; exact hfeq
      dsimp only [f₀] at hdg
      have hc : ∀ (l : ℤ) (hl : l = Int.ofNat (m + 1))
          (w' : SheafHom (EI 0) (EI (m + 1))) (u : SheafHom (EIComplex.obj 0) (EIComplex.obj l)),
          w'.comp etaI = (castSheafHom rfl hl u).comp etaI →
          (castSheafHom rfl hl.symm w').comp etaI' = u.comp etaI' := by
        rintro _ rfl _ _ h; exact h
      exact hc _ hm1 _ _ hdg
    refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
    have hts := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) htot)) s
    refine (sheafHom_sub_app
      ((EIComplex.d (by omega : (0 : ℤ) + ((m : ℤ) + 1) =
        (0 + ((m : ℤ) + 1 - 1)) + 1)).comp (castSheafHom rfl hsub.symm g₀))
      (f 0 (0 + ((m : ℤ) + 1)) ⟨rfl⟩) U (etaI'.app U s)).trans ?_
    exact sub_eq_zero.mpr hts

private theorem ei_dghom_H0 (f : SheafDGHom EIComplex EIComplex 0)
    (hf : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f = 0) :
    ∃ (c : ℂ) (g : SheafDGHom EIComplex EIComplex (-1)),
      f = c • sheafDGId EIComplex + sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g := by
  let f₀ : SheafHom (EI 0) (EI 0) := f 0 (0 + 0) ⟨rfl⟩
  have hdf₀ : (dI 0).app ⊤ (f₀.app ⊤ (etaI.app ⊤ (constISec ⊤ 1))) = 0 := by
    have h0 : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f 0 (0 + 1) ⟨rfl⟩ = 0 := by rw [hf]; rfl
    rw [sheafDGDiff_apply] at h0
    have h1 := congrFun (congrArg DFunLike.coe
      (congrArg (fun k => k.app ⊤) (sub_eq_zero.mp h0))) (etaI.app ⊤ (constISec ⊤ 1))
    have heta0 : (dI 0).app ⊤ (etaI.app ⊤ (constISec ⊤ 1)) = 0 := congrFun (congrArg DFunLike.coe
      (congrArg (fun k => k.app ⊤) (godEta_exact constI).1)) (constISec ⊤ 1)
    exact h1.trans (by
      rw [zpow_zero, one_smul]
      change (f 1 1 ⟨rfl⟩).app ⊤ ((dI 0).app ⊤ (etaI.app ⊤ (constISec ⊤ 1))) = 0
      rw [heta0]; exact sapp_zero _ _)
  obtain ⟨s, hs⟩ := godD0_ker constI ⊤ _ hdf₀
  let mid : I01 := ⟨1 / 2, by norm_num, by norm_num⟩
  let c : ℂ := Subtype.val s ⟨mid, trivial, trivial⟩
  have hsc : s = c • constISec ⊤ 1 := by
    have hs' := constI_subIoo_eq_const (le_refl 0) (le_refl 1)
      (constI.res (le_of_eq subIoo_eq_top) s)
      ⟨mid, ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩, trivial⟩
    refine Subtype.ext (funext fun y => ?_)
    have hy := congrFun (congrArg Subtype.val hs')
      ⟨y.1, y.1.2, trivial⟩
    change Subtype.val s y = c * 1; rw [mul_one]
    exact hy
  have hf_id : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) (f - c • sheafDGId EIComplex) = 0 := by
    rw [map_sub, hf, map_smul, zero_sub, neg_eq_zero]
    have hid : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) (sheafDGId EIComplex) = 0 :=
      sheafDGHom_ext fun k => by
        rw [sheafDGDiff_apply, zpow_zero, one_smul]
        exact sub_eq_zero.mpr (sheafDGId_d_comm EIComplex k (k + 0) (k + 1) rfl (by omega))
    rw [hid, smul_zero]
  have hfeq : f₀.comp etaI = c • etaI := hom_constI_eq_of_top _ _ <| by
    rw [sheafHom_comp_app, ← hs, hsc, map_smul]; rfl
  obtain ⟨g, hg⟩ := ei_nullhomotopic_of_base (f - c • sheafDGId EIComplex) hf_id 0 <| by
    refine SheafHom.ext fun U => LinearMap.ext fun t => ?_
    have h1 := congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) hfeq)) t
    change 0 - (f₀.app U (etaI.app U t) - c • etaI.app U t) = 0
    rw [zero_sub, neg_eq_zero, sub_eq_zero]; exact h1
  exact ⟨c, g, eq_add_of_sub_eq' hg.symm⟩

private theorem ei_id_not_coboundary (c : ℂ) (g : SheafDGHom EIComplex EIComplex (-1))
    (h : c • sheafDGId EIComplex = sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g) : c = 0 := by
  have h0 : (c • sheafDGId EIComplex) 0 (0 + 0) ⟨rfl⟩ =
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g 0 (0 + 0) ⟨rfl⟩ := by rw [h]
  rw [sheafDGDiff_apply] at h0
  have h1 := congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app ⊤) h0))
    (etaI.app ⊤ (constISec ⊤ 1))
  have hd0 : ((EIComplex.d (rfl : (0 : ℤ) + 0 = (0 + -1) + 1)).comp (g 0 (0 + -1) ⟨rfl⟩)).app ⊤
      (etaI.app ⊤ (constISec ⊤ 1)) = 0 := rfl
  have heta0 : (dI 0).app ⊤ (etaI.app ⊤ (constISec ⊤ 1)) = 0 := congrFun (congrArg DFunLike.coe
    (congrArg (fun k => k.app ⊤) (godEta_exact constI).1)) (constISec ⊤ 1)
  have hrhs : (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g 0 (0 + 0) ⟨rfl⟩).app ⊤
      (etaI.app ⊤ (constISec ⊤ 1)) = 0 := by
    rw [sheafDGDiff_apply]
    have hsub := sheafHom_sub_app ((EIComplex.d (m := 0 + -1) (n := 0 + 0) (by omega)).comp
      (g 0 (0 + -1) ⟨rfl⟩)) (((-1 : ℂ) ^ (-1 : ℤ)) • ((g (0 + 1) (0 + 0) ⟨by omega⟩).comp
        (EIComplex.d (m := 0) (n := 0 + 1) rfl))) ⊤ (etaI.app ⊤ (constISec ⊤ 1))
    have hc1 : ((EIComplex.d (m := 0 + -1) (n := 0 + 0) (by omega)).comp
        (g 0 (0 + -1) ⟨rfl⟩)).app ⊤ (etaI.app ⊤ (constISec ⊤ 1)) = 0 := by rw [hd0]
    rw [hsub, hc1, zero_sub, neg_eq_zero]
    refine (sheafHom_smul_app _ _ ⊤ _).trans ?_
    let e1 : (EIComplex.obj 0).obj ⊤ := etaI.app ⊤ (constISec ⊤ 1)
    have heta0' : (EIComplex.d (m := (0 : ℤ)) (n := 0 + 1) rfl).app ⊤ e1 = 0 := heta0
    have hge : ((g (0 + 1) (0 + 0) ⟨rfl⟩).comp
        (EIComplex.d (m := (0 : ℤ)) (n := 0 + 1) rfl)).app ⊤ e1 = 0 := by
      rw [sheafHom_comp_app, heta0']; exact sapp_zero _ ⊤
    exact (congrArg _ hge).trans (smul_zero _)
  have hce : etaI.app ⊤ (constISec ⊤ c) = 0 := by
    have : etaI.app ⊤ (c • constISec ⊤ 1) = 0 := by
      rw [map_smul]; exact (congrFun (congrArg DFunLike.coe
        (congrArg (fun k => k.app ⊤) h0)) (etaI.app ⊤ (constISec ⊤ 1))).trans hrhs
    have hcs : c • constISec ⊤ 1 = constISec ⊤ c :=
      Subtype.ext (funext fun _ => mul_one c)
    rwa [hcs] at this
  have hc0 : constISec ⊤ c = 0 := godEta_isMono constI ⊤ (hce.trans (map_zero _).symm)
  let mid : I01 := ⟨1 / 2, by norm_num, by norm_num⟩
  exact congrFun (congrArg Subtype.val hc0) ⟨mid, trivial, trivial⟩

/-! #### Splitting `Hom•(J_a, J_b)` into its `pushI b (EI •)` and `skyPt` components -/

private def jProjE (b : Bool) : ∀ k : ℤ, SheafHom ((JComplex b).obj k) ((pushEIComplex b).obj k)
  | Int.ofNat 0 => SheafHom.id _
  | Int.ofNat 1 => prodFst (pushI b (EI 1)) skyPt
  | Int.ofNat (_ + 2) => SheafHom.id _
  | Int.negSucc _ => SheafHom.id _

private def jInclE (b : Bool) : ∀ k : ℤ, SheafHom ((pushEIComplex b).obj k) ((JComplex b).obj k)
  | Int.ofNat 0 => SheafHom.id _
  | Int.ofNat 1 => prodInl (pushI b (EI 1)) skyPt
  | Int.ofNat (_ + 2) => SheafHom.id _
  | Int.negSucc _ => SheafHom.id _

private theorem jProjE_inclE (b : Bool) (k : ℤ) :
    (jProjE b k).comp (jInclE b k) = SheafHom.id _ := by
  match k with
  | Int.ofNat 0 => rfl
  | Int.ofNat 1 => rfl
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc _ => rfl

private theorem jProjE_comm_d (b : Bool) (m : ℤ) :
    (jProjE b (m + 1)).comp ((JComplex b).d (rfl : m + 1 = m + 1)) =
      ((pushEIComplex b).d (rfl : m + 1 = m + 1)).comp (jProjE b m) := by
  match m with
  | Int.ofNat 0 => rfl
  | Int.ofNat 1 => rfl
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc 0 => rfl
  | Int.negSucc (_ + 1) => rfl

private def jProjDGHom (a b : Bool) (n : ℤ) (f : SheafDGHom (JComplex a) (JComplex b) n) :
    SheafDGHom (JComplex a) (pushEIComplex b) n :=
  fun k l hkl => (jProjE b l).comp (f k l hkl)

private def jLiftDGHom (a b : Bool) (n : ℤ) (g : SheafDGHom (JComplex a) (pushEIComplex b) n) :
    SheafDGHom (JComplex a) (JComplex b) n :=
  fun k l hkl => (jInclE b l).comp (g k l hkl)

private theorem jProjDGHom_diff (a b : Bool) {m n : ℤ} (hmn : n = m + 1)
    (f : SheafDGHom (JComplex a) (JComplex b) m) :
    jProjDGHom a b n (sheafDGDiff hmn f) = sheafDGDiff hmn (jProjDGHom a b m f) := by
  subst hmn
  refine sheafDGHom_ext fun k => ?_
  dsimp only [jProjDGHom]
  rw [sheafDGDiff_apply, sheafDGDiff_apply]
  have hc := jProjE_comm_d b (k + m)
  refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
  rw [sheafHom_comp_app, sheafHom_sub_app, sapp_sub, sheafHom_sub_app,
    sheafHom_smul_app, sapp_smul, sheafHom_smul_app, sheafHom_comp_app, sheafHom_comp_app]
  refine congrArg₂ (· - ·) ?_ rfl
  have hcs := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hc))
    ((f k (k + m) ⟨rfl⟩).app U s)
  have heq : k + (m + 1) = k + m + 1 := by omega
  have h1 : ∀ (a : ℤ) (ha : a = k + m + 1),
      ((jProjE b a).app U (((JComplex b).d (by omega : a = (k + m) + 1)).app U
          ((f k (k + m) ⟨rfl⟩).app U s))) =
        (((pushEIComplex b).d (by omega : a = (k + m) + 1)).app U
          ((jProjE b (k + m)).app U ((f k (k + m) ⟨rfl⟩).app U s))) := by
    rintro _ rfl; exact hcs
  exact h1 (k + (m + 1)) heq

private theorem jProjDGHom_lift (a b : Bool) (n : ℤ)
    (g : SheafDGHom (JComplex a) (pushEIComplex b) n) :
    jProjDGHom a b n (jLiftDGHom a b n g) = g :=
  sheafDGHom_ext fun k => by
    dsimp only [jProjDGHom, jLiftDGHom]
    exact SheafHom.ext fun U => LinearMap.ext fun s =>
      congrFun (congrArg DFunLike.coe
        (congrArg (fun t => t.app U) (jProjE_inclE b (k + n)))) ((g k (k + n) ⟨rfl⟩).app U s)

private theorem hom_jObj_pushEI_other {a b : Bool} (hab : a ≠ b) (k l : ℤ)
    (f : SheafHom ((JComplex a).obj k) ((pushEIComplex b).obj l)) : f = 0 := by
  match k with
  | Int.ofNat 0 => exact hom_pushI_other hab _ _ f
  | Int.ofNat 1 =>
    have h1 : f.comp (prodInl (pushI a (EI 1)) skyPt) = 0 := hom_pushI_other hab _ _ _
    have h2 : f.comp (prodInr (pushI a (EI 1)) skyPt) = 0 := hom_skyPt_pushI b _ _
    refine SheafHom.ext fun U => LinearMap.ext fun p => ?_
    have hp : p = (Prod.fst p, 0) + (0, Prod.snd p) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    refine (congrArg (f.app U) hp).trans ((sapp_add f U (Prod.fst p, 0) (0, Prod.snd p)).trans ?_)
    have ha := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) h1)) (Prod.fst p)
    have hb := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) h2)) (Prod.snd p)
    exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
  | Int.ofNat (_ + 2) => exact hom_pushI_other hab _ _ f
  | Int.negSucc _ =>
    exact SheafHom.ext fun U => LinearMap.ext fun s => (zeroSheaf_isZero U s) ▸ map_zero _

private theorem hom_jObj_pushEI_same (a : Bool) (k l : ℤ)
    (f : SheafHom ((JComplex a).obj k) ((pushEIComplex a).obj l)) :
    ∃! u : SheafHom (EIComplex.obj k) (EIComplex.obj l),
      f = (pushIMap a u).comp (jProjE a k) := by
  have hpush : ∀ (m : ℤ) (f' : SheafHom (pushI a (EIComplex.obj m)) (pushI a (EIComplex.obj l))),
      ∃! u : SheafHom (EIComplex.obj m) (EIComplex.obj l), f' = pushIMap a u := fun m f' =>
    ⟨pushHomEquiv a _ _ f', ((pushHomEquiv a _ _).left_inv f').symm,
      fun u hu => by rw [hu]; exact ((pushHomEquiv a _ _).right_inv u).symm⟩
  match k with
  | Int.ofNat 0 => exact hpush 0 f
  | Int.ofNat 1 =>
    have h2 : f.comp (prodInr (pushI a (EI 1)) skyPt) = 0 := hom_skyPt_pushI a _ _
    obtain ⟨u, hu, hun⟩ := hpush 1 (f.comp (prodInl (pushI a (EI 1)) skyPt))
    refine ⟨u, SheafHom.ext fun U => LinearMap.ext fun p => ?_, fun u' hu' => hun u' ?_⟩
    · have hp : p = (Prod.fst p, 0) + (0, Prod.snd p) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      refine (congrArg (f.app U) hp).trans
        ((sapp_add f U (Prod.fst p, 0) (0, Prod.snd p)).trans ?_)
      have ha := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hu)) (Prod.fst p)
      have hb : f.app U (0, Prod.snd p) = 0 :=
        congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) h2)) (Prod.snd p)
      have ha' : f.app U (Prod.fst p, 0) =
          ((pushIMap a u).comp (jProjE a (Int.ofNat 1))).app U p := ha
      exact (congrArg₂ (· + ·) ha' hb).trans (add_zero _)
    · rw [hu']; rfl
  | Int.ofNat (r + 2) => exact hpush (Int.ofNat (r + 2)) f
  | Int.negSucc r =>
    refine ⟨0, SheafHom.ext fun U => LinearMap.ext fun s =>
        (zeroSheaf_isZero U s) ▸ (map_zero _).trans (map_zero _).symm,
      fun u _ => SheafHom.ext fun W => LinearMap.ext fun s =>
        (zeroSheaf_isZero W s) ▸ map_zero _⟩

private def eiToPushDGHom (a : Bool) (n : ℤ) (u : SheafDGHom EIComplex EIComplex n) :
    SheafDGHom (JComplex a) (pushEIComplex a) n :=
  fun k l hkl => (pushIMap a (u k l hkl)).comp (jProjE a k)

private def pushToEIDGHom (a : Bool) (n : ℤ) (f : SheafDGHom (JComplex a) (pushEIComplex a) n) :
    SheafDGHom EIComplex EIComplex n :=
  fun k l hkl => (hom_jObj_pushEI_same a k l (f k l hkl)).choose

private theorem eiToPush_pushToEI (a : Bool) (n : ℤ)
    (f : SheafDGHom (JComplex a) (pushEIComplex a) n) :
    eiToPushDGHom a n (pushToEIDGHom a n f) = f :=
  sheafDGHom_ext fun k => (hom_jObj_pushEI_same a k (k + n) (f k (k + n) ⟨rfl⟩)).choose_spec.1.symm

private theorem eiToPush_inj (a : Bool) (n : ℤ)
    {u₁ u₂ : SheafDGHom EIComplex EIComplex n}
    (h : eiToPushDGHom a n u₁ = eiToPushDGHom a n u₂) : u₁ = u₂ :=
  sheafDGHom_ext fun k => by
    have hk : eiToPushDGHom a n u₁ k (k + n) ⟨rfl⟩ = eiToPushDGHom a n u₂ k (k + n) ⟨rfl⟩ := by
      rw [h]
    exact (hom_jObj_pushEI_same a k (k + n) (eiToPushDGHom a n u₁ k (k + n) ⟨rfl⟩)).unique
      rfl hk

private theorem eiToPush_diff (a : Bool) {m n : ℤ} (hmn : n = m + 1)
    (u : SheafDGHom EIComplex EIComplex m) :
    eiToPushDGHom a n (sheafDGDiff hmn u) = sheafDGDiff hmn (eiToPushDGHom a m u) := by
  subst hmn
  refine sheafDGHom_ext fun k => ?_
  dsimp only [eiToPushDGHom]
  rw [sheafDGDiff_apply, sheafDGDiff_apply]
  have hc := jProjE_comm_d a k
  have hd : ∀ (p q : ℤ) (hp : q = p + 1),
      (pushEIComplex a).d hp = pushIMap a (EIComplex.d hp) := by
    intro p q hp; subst hp; rfl
  rw [hd]
  refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
  have hcs : (pushIMap a (EIComplex.d (m := k) (n := k + 1) rfl)).app U ((jProjE a k).app U s) =
      (jProjE a (k + 1)).app U (((JComplex a).d (m := k) (n := k + 1) rfl).app U s) :=
    (congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hc)) s).symm
  let t1 := (EIComplex.d (by omega : k + (m + 1) = (k + m) + 1)).comp (u k (k + m) ⟨rfl⟩)
  let t2 := (u (k + 1) (k + (m + 1)) ⟨by omega⟩).comp (EIComplex.d (m := k) (n := k + 1) rfl)
  let js := (jProjE a k).app U s
  have hlhs : ((pushIMap a (t1 - ((-1 : ℂ) ^ m) • t2)).comp (jProjE a k)).app U s =
      t1.app (arcPre a U) js - ((-1 : ℂ) ^ m) • t2.app (arcPre a U) js :=
    (sheafHom_sub_app t1 (((-1 : ℂ) ^ m) • t2) (arcPre a U) js).trans
      (congrArg (t1.app (arcPre a U) js - ·)
        (sheafHom_smul_app ((-1 : ℂ) ^ m) t2 (arcPre a U) js))
  let r1 := (pushIMap a (EIComplex.d (by omega : k + (m + 1) = (k + m) + 1))).comp
    ((pushIMap a (u k (k + m) ⟨rfl⟩)).comp (jProjE a k))
  let r2 := ((pushIMap a (u (k + 1) (k + (m + 1)) ⟨by omega⟩)).comp (jProjE a (k + 1))).comp
    ((JComplex a).d (m := k) (n := k + 1) rfl)
  have hrhs : (r1 - ((-1 : ℂ) ^ m) • r2).app U s =
      t1.app (arcPre a U) js - ((-1 : ℂ) ^ m) •
        ((u (k + 1) (k + (m + 1)) ⟨by omega⟩).app (arcPre a U)
          ((jProjE a (k + 1)).app U (((JComplex a).d (m := k) (n := k + 1) rfl).app U s))) :=
    (sheafHom_sub_app r1 (((-1 : ℂ) ^ m) • r2) U s).trans
      (congrArg (t1.app (arcPre a U) js - ·) (sheafHom_smul_app ((-1 : ℂ) ^ m) r2 U s))
  exact hlhs.trans ((congrArg (t1.app (arcPre a U) js - ·)
    (congrArg (((-1 : ℂ) ^ m) • ·)
      (congrArg ((u (k + 1) (k + (m + 1)) ⟨by omega⟩).app (arcPre a U)) hcs))).trans hrhs.symm)

private theorem skyHom_coboundary (a b : Bool) (n : ℤ)
    (f : SheafDGHom (JComplex a) (JComplex b) n)
    (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0) (hproj : jProjDGHom a b n f = 0) :
    (∀ hn1 : n = 1, ∀ (f₁ : SheafDGHom (JComplex a) (JComplex b) 1),
      (∀ k, f₁ k (k + 1) ⟨rfl⟩ = castSheafHom rfl (by omega) (f k (k + n) ⟨rfl⟩)) →
      ∃ (c : ℂ) (g : SheafDGHom (JComplex a) (JComplex b) 0),
        f₁ = c • EHom a b + sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g) ∧
    (n ≠ 1 → ∃ g : SheafDGHom (JComplex a) (JComplex b) (n - 1),
      sheafDGDiff (sub_add_cancel n 1).symm g = f) := by
  have hf_zero : ∀ (k l : ℤ) (hkl : l = k + n), l ≠ 1 → f k l ⟨hkl⟩ = 0 := by
    intro k l hkl hl1
    have hp : (jProjE b l).comp (f k l ⟨hkl⟩) = 0 := by
      change jProjDGHom a b n f k l ⟨hkl⟩ = 0; rw [hproj]; rfl
    match l with
    | Int.ofNat 0 => exact hp
    | Int.ofNat 1 => exact False.elim (hl1 rfl)
    | Int.ofNat (_ + 2) => exact hp
    | Int.negSucc _ => exact hp
  let u : SheafHom ((JComplex a).obj (1 - n)) skyPt :=
    (prodSnd (pushI b (EI 1)) skyPt).comp (f (1 - n) 1 ⟨by omega⟩)
  have hf1 : f (1 - n) 1 ⟨by omega⟩ = (prodInr (pushI b (EI 1)) skyPt).comp u := by
    have hp : (prodFst (pushI b (EI 1)) skyPt).comp (f (1 - n) 1 ⟨by omega⟩) = 0 := by
      change jProjDGHom a b n f (1 - n) 1 ⟨by omega⟩ = 0; rw [hproj]; rfl
    refine SheafHom.ext fun U => LinearMap.ext fun s => Prod.ext ?_ rfl
    exact congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hp)) s
  have hu_coc : u.comp ((JComplex a).d (sub_add_cancel (1 - n) 1).symm) = 0 := by
    have h0 : sheafDGDiff (rfl : n + 1 = n + 1) f (1 - n - 1) ((1 - n - 1) + (n + 1)) ⟨rfl⟩ = 0 :=
      by rw [hf]; rfl
    rw [sheafDGDiff_apply] at h0
    have hprev : f (1 - n - 1) (1 - n - 1 + n) ⟨rfl⟩ = 0 := hf_zero _ _ rfl (by omega)
    rw [hprev] at h0
    refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
    have hs := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) h0)) s
    rw [sheafHom_sub_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero, zero_sub] at hs
    have hs0 := neg_eq_zero.mp (hs.trans (sheafHom_zero_app U s))
    rw [sheafHom_smul_app] at hs0
    have hs := hs0
    have hs2 := (smul_eq_zero.mp hs).resolve_left (neg_one_zpow_ne_zero n)
    have h1 : ∀ (k₁ l₁ : ℤ) (hk : k₁ = 1 - n) (hl : l₁ = 1),
        (f k₁ l₁ ⟨by omega⟩).app U (((JComplex a).d (by omega : k₁ = (1 - n - 1) + 1)).app U s) =
          0 →
        Prod.snd ((f (1 - n) 1 ⟨by omega⟩).app U
          (((JComplex a).d (sub_add_cancel (1 - n) 1).symm).app U s)) = 0 := by
      rintro _ _ rfl rfl h; exact congrArg Prod.snd h
    exact h1 (1 - n - 1 + 1) (1 - n - 1 + (n + 1)) (by omega) (by omega) hs2
  let jInr : SheafHom skyPt ((JComplex b).obj 1) := prodInr (pushI b (EI 1)) skyPt
  have hmk_cob : ∀ (u' : SheafHom ((JComplex a).obj (1 - n)) skyPt)
      (v : SheafHom ((JComplex a).obj (1 - n + 1)) skyPt),
      v.comp ((JComplex a).d (rfl : 1 - n + 1 = (1 - n) + 1)) = u' →
      sheafDGDiff (sub_add_cancel n 1).symm
        (singleDGHom (1 - n + 1) 1 (n - 1)
          (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))) =
        singleDGHom (1 - n) 1 n
          (jInr.comp u') := by
    intro u' v hv
    refine sheafDGHom_ext fun k => ?_
    rw [sheafDGDiff_apply]
    by_cases hk : k = 1 - n
    · subst hk
      have h1 : singleDGHom (1 - n + 1) 1 (n - 1)
          (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
          (1 - n) (1 - n + (n - 1)) ⟨rfl⟩ = 0 := singleDGHom_of_ne _ _ _ _ (by omega) _
      rw [h1]
      have h23 : ∀ (l₁ : ℤ) (hl1 : l₁ = 1),
          ((JComplex b).d (by omega : l₁ = (1 - n + (n - 1)) + 1)).comp
              (0 : SheafHom ((JComplex a).obj (1 - n)) ((JComplex b).obj (1 - n + (n - 1)))) -
            ((-1 : ℂ) ^ (n - 1)) •
              (singleDGHom (1 - n + 1) 1 (n - 1)
                (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
                (1 - n + 1) l₁ ⟨by omega⟩).comp
                ((JComplex a).d (rfl : 1 - n + 1 = (1 - n) + 1)) =
            singleDGHom (1 - n) 1 n (jInr.comp u') (1 - n) l₁ ⟨by omega⟩ := by
        rintro _ rfl
        rw [singleDGHom_self (1 - n + 1) 1 (n - 1) _ (by omega),
          singleDGHom_self (1 - n) 1 n _ (by omega)]
        refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
        rw [sheafHom_sub_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero, zero_sub,
          sheafHom_smul_app, ← neg_smul, sheafHom_comp_app, sheafHom_comp_app,
          sheafHom_smul_app, map_smul, smul_smul, neg_mul_neg, ← zpow_add₀ (by norm_num),
          show n - 1 + (n - 1) = 2 * (n - 1) by ring, zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_smul]
        exact congrArg (jInr.app U)
          (congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hv)) s)
      exact h23 (1 - n + n) (by omega)
    · have hr : singleDGHom (1 - n) 1 n (jInr.comp u')
          k (k + n) ⟨rfl⟩ = 0 := singleDGHom_of_ne _ _ _ _ hk _
      have h2 : singleDGHom (1 - n + 1) 1 (n - 1)
          (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
          (k + 1) (k + n) ⟨by omega⟩ = 0 := singleDGHom_of_ne _ _ _ _ (by omega) _
      rw [hr, h2]
      by_cases hk2 : k = 1 - n + 1
      · subst hk2
        have hd1 : ((JComplex b).d (by omega : 1 - n + 1 + n = (1 - n + 1 + (n - 1)) + 1)).comp
            (singleDGHom (1 - n + 1) 1 (n - 1)
              (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
              (1 - n + 1) (1 - n + 1 + (n - 1)) ⟨rfl⟩) = 0 := by
          have hc : ∀ (m₁ l₁ : ℤ) (hm1 : m₁ = 1) (hl2 : l₁ = 2),
              ((JComplex b).d (by omega : l₁ = m₁ + 1)).comp
                (singleDGHom (1 - n + 1) 1 (n - 1)
                  (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
                  (1 - n + 1) m₁ ⟨by omega⟩) = 0 := by
            rintro _ _ rfl rfl
            rw [singleDGHom_self (1 - n + 1) 1 (n - 1) _ (by omega)]
            exact SheafHom.ext fun U => LinearMap.ext fun s =>
              sapp_zero (pushIMap b (dI 1)) U
          exact hc (1 - n + 1 + (n - 1)) (1 - n + 1 + n) (by omega) (by omega)
        rw [hd1]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => by
          simp only [sheafHom_sub_app, sheafHom_zero_app, sheafHom_smul_app, sheafHom_comp_app,
            smul_zero, sub_self]
      · have h1 : singleDGHom (1 - n + 1) 1 (n - 1)
            (jInr.comp ((-((-1 : ℂ) ^ (n - 1))) • v))
            k (k + (n - 1)) ⟨rfl⟩ = 0 := singleDGHom_of_ne _ _ _ _ hk2 _
        rw [h1]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => by
          simp only [sheafHom_sub_app, sheafHom_zero_app, sheafHom_smul_app, sheafHom_comp_app,
            map_zero, smul_zero, sub_self]
  have hf_single : f = singleDGHom (1 - n) 1 n
      (jInr.comp u) := by
    refine sheafDGHom_ext fun k => ?_
    by_cases hk : k = 1 - n
    · subst hk
      have hc : ∀ (l₁ : ℤ) (hl : l₁ = 1),
          f (1 - n) l₁ ⟨by omega⟩ =
            singleDGHom (1 - n) 1 n (jInr.comp u) (1 - n) l₁ ⟨by omega⟩ := by
        rintro _ rfl; rw [singleDGHom_self (1 - n) 1 n _ (by omega)]; exact hf1
      exact hc (1 - n + n) (by omega)
    · rw [singleDGHom_of_ne _ _ _ _ hk]; exact hf_zero k (k + n) rfl (by omega)
  refine ⟨fun hn1 f₁ hf₁ => ?_, fun hn1 => ?_⟩
  · subst hn1
    have hff₁ : f₁ = f := sheafDGHom_ext fun k => hf₁ k
    rw [hff₁]
    let u₀ : SheafHom (pushI a (EI 0)) skyPt :=
      (prodSnd (pushI b (EI 1)) skyPt).comp (f 0 1 ⟨rfl⟩)
    obtain ⟨c, hc, _⟩ := hom_constCircle_skyPt a (u₀.comp (alphaJ a))
    have hkill : (u₀ - c • piPlusTilde a).comp (alphaJ a) = 0 := by
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      change (u₀.comp (alphaJ a)).app U s - c • ((piPlusTilde a).comp (alphaJ a)).app U s = 0
      rw [hc, piPlusTilde_alphaJ]; exact sub_self _
    obtain ⟨v, hv⟩ := extend_of_stalkExact (alphaJ a) ((JComplex a).d (m := 0) (n := 1) rfl)
      ((JComplex a).obj 2) ((JComplex a).d (m := 1) (n := 2) rfl)
      (jComplex_alpha_exact a) (jComplex_exact_ne_zero a 1 (by omega)) skyPt_isInjective
      (u₀ - c • piPlusTilde a) hkill
    let d0 : SheafHom ((JComplex a).obj (1 - 1)) skyPt := u₀ - c • piPlusTilde a
    have hcob := hmk_cob d0 v hv
    refine ⟨c,
      singleDGHom (1 - 1 + 1) 1 (1 - 1)
        (jInr.comp ((-((-1 : ℂ) ^ ((1 : ℤ) - 1))) • v)),
      sheafDGHom_ext fun k => ?_⟩
    have hcobk : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1)
        (singleDGHom (1 - 1 + 1) 1 (1 - 1)
          (jInr.comp ((-((-1 : ℂ) ^ ((1 : ℤ) - 1))) • v)))
        k (k + 1) ⟨rfl⟩ =
        singleDGHom (1 - 1) 1 1
          (jInr.comp d0) k (k + 1) ⟨rfl⟩ := by
      rw [← hcob]
    change f k (k + 1) ⟨rfl⟩ = (c • EHom a b) k (k + 1) ⟨rfl⟩ +
      sheafDGDiff (sub_add_cancel 1 1).symm
        (singleDGHom (1 - 1 + 1) 1 (1 - 1)
          (jInr.comp ((-((-1 : ℂ) ^ (1 - 1))) • v))) k (k + 1) ⟨rfl⟩
    rw [hcobk]
    conv_lhs => rw [hf_single]
    by_cases hk : k = 0
    · subst hk
      let pt0 : SheafHom ((JComplex a).obj 0) skyPt := piPlusTilde a
      change singleDGHom 0 1 1 (jInr.comp (u₀ : SheafHom ((JComplex a).obj 0) skyPt)) 0 1 ⟨rfl⟩ =
        c • singleDGHom 0 1 1 (jInr.comp pt0) 0 1 ⟨rfl⟩ +
        singleDGHom 0 1 1 (jInr.comp d0) 0 1 ⟨rfl⟩
      rw [singleDGHom_self, singleDGHom_self, singleDGHom_self]
      exact SheafHom.ext fun U => LinearMap.ext fun s => Prod.ext
        (by
          change (0 : (pushI b (EI 1)).obj U) = c • (0 : (pushI b (EI 1)).obj U) + 0
          rw [smul_zero, add_zero]) (by
        change u₀.app U s = c • (piPlusTilde a).app U s +
          (u₀.app U s - c • (piPlusTilde a).app U s)
        exact (add_sub_cancel _ _).symm)
    · let pt0 : SheafHom ((JComplex a).obj 0) skyPt := piPlusTilde a
      let u0' : SheafHom ((JComplex a).obj 0) skyPt := u₀
      have ha1 : singleDGHom 0 1 1 (jInr.comp u0') k (k + 1) ⟨rfl⟩ = 0 :=
        singleDGHom_of_ne 0 1 1 _ hk _
      have ha2 : singleDGHom 0 1 1 (jInr.comp pt0) k (k + 1) ⟨rfl⟩ = 0 :=
        singleDGHom_of_ne 0 1 1 _ hk _
      have ha3 : singleDGHom 0 1 1 (jInr.comp d0) k (k + 1) ⟨rfl⟩ = 0 :=
        singleDGHom_of_ne 0 1 1 _ hk _
      change singleDGHom 0 1 1 (jInr.comp u0')
          k (k + 1) ⟨rfl⟩ =
        c • singleDGHom 0 1 1 (jInr.comp pt0) k (k + 1) ⟨rfl⟩ +
          singleDGHom 0 1 1 (jInr.comp d0) k (k + 1) ⟨rfl⟩
      rw [ha1, ha2, ha3, smul_zero, add_zero]
  · have hne0 : 1 - n ≠ 0 := by omega
    by_cases hn2 : n = 2
    · subst hn2
      have hu0 : u = 0 := SheafHom.ext fun U => LinearMap.ext fun s =>
        (zeroSheaf_isZero U s) ▸ map_zero _
      refine ⟨0, ?_⟩
      rw [map_zero, hf_single, hu0]
      refine (sheafDGHom_ext fun k => ?_).symm
      by_cases hk : k = 1 - 2
      · subst hk; exact SheafHom.ext fun U => LinearMap.ext fun s =>
          (zeroSheaf_isZero U s) ▸ map_zero _
      · exact singleDGHom_of_ne _ _ _ _ hk _
    · obtain ⟨v, hv⟩ := extend_of_stalkExact
        ((JComplex a).d (sub_add_cancel (1 - n) 1).symm)
        ((JComplex a).d (rfl : 1 - n + 1 = (1 - n) + 1))
        ((JComplex a).obj (1 - n + 1 + 1))
        ((JComplex a).d (rfl : 1 - n + 1 + 1 = (1 - n + 1) + 1))
        (jComplex_exact_ne_zero a (1 - n) hne0)
        (stalkExact_shift (JComplex a) (by omega) rfl
          (jComplex_exact_ne_zero a (1 - n + 1) (by omega)))
        skyPt_isInjective u hu_coc
      exact ⟨_, (hmk_cob u v hv).trans hf_single.symm⟩

private theorem sheafDG_d_sq {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {m n k : ℤ} (h1 : n = m + 1) (h2 : k = n + 1) (f : SheafDGHom C D m) :
    sheafDGDiff h2 (sheafDGDiff h1 f) = 0 := by
  subst h1; subst h2
  refine sheafDGHom_ext fun i => ?_
  rw [sheafDGDiff_apply, sheafDGDiff_apply, neg_one_zpow_succ]
  refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
  let dC1 := (C.d (m := i) (n := i + 1) rfl).app U s
  let tA := (D.d (by omega : i + (m + 1) = (i + m) + 1)).comp (f i (i + m) ⟨rfl⟩)
  let tB := (f (i + 1) (i + (m + 1)) ⟨by omega⟩).comp (C.d (m := i) (n := i + 1) rfl)
  let dD2 := D.d (by omega : i + (m + 1 + 1) = (i + (m + 1)) + 1)
  have hL : (dD2.comp (tA - ((-1 : ℂ) ^ m) • tB)).app U s =
      dD2.app U ((D.d (by omega : i + (m + 1) = (i + m) + 1)).app U ((f i (i + m) ⟨rfl⟩).app U s)) -
        ((-1 : ℂ) ^ m) • dD2.app U ((f (i + 1) (i + (m + 1)) ⟨by omega⟩).app U dC1) :=
    (congrArg (dD2.app U) (sheafHom_sub_app tA (((-1 : ℂ) ^ m) • tB) U s)).trans
      ((sapp_sub dD2 U _ _).trans (congrArg₂ (· - ·) rfl
        ((congrArg (dD2.app U) (sheafHom_smul_app _ tB U s)).trans (sapp_smul dD2 U _ _))))
  have hR : ((-((-1 : ℂ) ^ m)) •
      ((sheafDGDiff (rfl : m + 1 = m + 1) f (i + 1) (i + (m + 1 + 1)) ⟨by omega⟩).comp
        (C.d (m := i) (n := i + 1) rfl))).app U s =
      - (((-1 : ℂ) ^ m) • (D.d (by omega : i + (m + 1 + 1) = (i + 1 + m) + 1)).app U
          ((f (i + 1) (i + 1 + m) ⟨rfl⟩).app U dC1) -
        ((-1 : ℂ) ^ m) • ((-1 : ℂ) ^ m) •
          ((f (i + 1 + 1) (i + (m + 1 + 1)) ⟨by omega⟩).app U
            ((C.d (m := i + 1) (n := i + 1 + 1) rfl).app U dC1))) := by
    refine (sheafHom_smul_app _ _ U s).trans ((neg_smul _ _).trans (congrArg Neg.neg ?_))
    rw [sheafHom_comp_app,
      sheafDGDiff_apply (rfl : m + 1 = m + 1) f (i + 1) (i + (m + 1 + 1)) (by omega),
      sheafHom_sub_app, sheafHom_smul_app, smul_sub]
    rfl
  refine (sheafHom_sub_app _ _ U s).trans ?_
  rw [hL, hR]; dsimp only [dC1, dD2]; rw [sub_neg_eq_add]
  have hdD : ((D.d (by omega : i + (m + 1 + 1) = (i + (m + 1)) + 1)).app U)
      (((D.d (by omega : i + (m + 1) = (i + m) + 1)).app U) ((f i (i + m) ⟨rfl⟩).app U s)) = 0 :=
    congrFun (congrArg DFunLike.coe
      (congrArg (fun t => t.app U)
        (D.d_sq (m := i + m) (n := i + (m + 1)) (k := i + (m + 1 + 1))
          (by omega) (by omega)))) _
  have hdC : ((C.d (rfl : i + 1 + 1 = i + 1 + 1)).app U)
      (((C.d (rfl : i + 1 = i + 1)).app U) s) = 0 :=
    congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) (C.d_sq rfl rfl))) s
  have hmid : (D.d (by omega : i + (m + 1 + 1) = (i + (m + 1)) + 1)).app U
      ((f (i + 1) (i + (m + 1)) ⟨by omega⟩).app U ((C.d (rfl : i + 1 = i + 1)).app U s)) =
      (D.d (by omega : i + (m + 1 + 1) = (i + 1 + m) + 1)).app U
        ((f (i + 1) (i + 1 + m) ⟨rfl⟩).app U ((C.d (rfl : i + 1 = i + 1)).app U s)) := by
    exact d_after_dgHom_app f (by omega : i + (m + 1) = i + 1 + m) ⟨by omega⟩ ⟨rfl⟩
      (by omega) (by omega) U _
  rw [hdD, zero_sub, hmid, hdC, sapp_zero, smul_zero, smul_zero, sub_zero, neg_add_cancel]
  exact rfl

private theorem sheafDG_d_id {Y : Type} [TopologicalSpace Y] (C : SheafCochainComplex Y) :
    sheafDGDiff (zero_add (1 : ℤ)).symm (sheafDGId C) = 0 := by
  refine sheafDGHom_ext fun k => ?_
  rw [sheafDGDiff_apply, zpow_zero, one_smul]
  exact sub_eq_zero.mpr (sheafDGId_d_comm C k (k + 0) (k + 1) rfl (by omega))

private theorem jProjDGHom_sub (a b : Bool) (n : ℤ)
    (f g : SheafDGHom (JComplex a) (JComplex b) n) :
    jProjDGHom a b n (f - g) = jProjDGHom a b n f - jProjDGHom a b n g :=
  sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun s => by
    have hfg : ((f - g) k (k + n) ⟨rfl⟩).app U s =
        (f k (k + n) ⟨rfl⟩).app U s - (g k (k + n) ⟨rfl⟩).app U s :=
      sheafHom_sub_app (f k (k + n) ⟨rfl⟩) (g k (k + n) ⟨rfl⟩) U s
    exact ((congrArg ((jProjE b (k + n)).app U) hfg).trans
      (sapp_sub (jProjE b (k + n)) U _ _)).trans
      (sheafHom_sub_app (jProjDGHom a b n f k (k + n) ⟨rfl⟩)
        (jProjDGHom a b n g k (k + n) ⟨rfl⟩) U s).symm

private theorem jProjDGHom_smul (a b : Bool) (n : ℤ) (c : ℂ)
    (f : SheafDGHom (JComplex a) (JComplex b) n) :
    jProjDGHom a b n (c • f) = c • jProjDGHom a b n f :=
  sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun s =>
    sapp_smul (jProjE b (k + n)) U c ((f k (k + n) ⟨rfl⟩).app U s)

private theorem jProj_kill_ne_zero (a b : Bool) {n : ℤ} (hn : n ≠ 0)
    (f : SheafDGHom (JComplex a) (JComplex b) n)
    (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0) :
    ∃ g : SheafDGHom (JComplex a) (JComplex b) (n - 1),
      jProjDGHom a b n (f - sheafDGDiff (sub_add_cancel n 1).symm g) = 0 := by
  by_cases hab : a = b
  · subst hab
    let u : SheafDGHom EIComplex EIComplex n := pushToEIDGHom a n (jProjDGHom a a n f)
    have hu : sheafDGDiff (rfl : n + 1 = n + 1) u = 0 := eiToPush_inj a (n + 1) <| by
      rw [eiToPush_diff, eiToPush_pushToEI, ← jProjDGHom_diff, hf]
      exact sheafDGHom_ext fun _ => SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
    obtain ⟨v, hv⟩ := ei_dghom_exact_ne_zero hn u hu
    refine ⟨jLiftDGHom a a (n - 1) (eiToPushDGHom a (n - 1) v), ?_⟩
    rw [jProjDGHom_sub, jProjDGHom_diff, jProjDGHom_lift, ← eiToPush_diff, hv,
      eiToPush_pushToEI, sub_self]
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact sheafDGHom_ext fun k => hom_jObj_pushEI_other hab k (k + n) _

private theorem jhom_exact_other (a b : Bool) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (f : SheafDGHom (JComplex a) (JComplex b) n)
    (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0) :
    ∃ g : SheafDGHom (JComplex a) (JComplex b) (n - 1),
      sheafDGDiff (sub_add_cancel n 1).symm g = f := by
  obtain ⟨g₁, hg₁⟩ := jProj_kill_ne_zero a b hn0 f hf
  have hf' : sheafDGDiff (rfl : n + 1 = n + 1) (f - sheafDGDiff (sub_add_cancel n 1).symm g₁) =
      0 := by rw [map_sub, hf, sheafDG_d_sq, sub_zero]
  obtain ⟨g₂, hg₂⟩ := (skyHom_coboundary a b n _ hf' hg₁).2 hn1
  exact ⟨g₁ + g₂, by rw [map_add, hg₂, add_sub_cancel]⟩

private theorem jhom_H0_diff {a b : Bool} (hab : a ≠ b)
    (f : SheafDGHom (JComplex a) (JComplex b) 0)
    (hf : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f = 0) :
    ∃ g : SheafDGHom (JComplex a) (JComplex b) (-1),
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g = f := by
  have hp : jProjDGHom a b 0 f = 0 :=
    sheafDGHom_ext fun k => hom_jObj_pushEI_other hab k (k + 0) _
  exact (skyHom_coboundary a b 0 f hf hp).2 (by omega)

private theorem jhom_H0_same (a : Bool)
    (f : SheafDGHom (JComplex a) (JComplex a) 0)
    (hf : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f = 0) :
    ∃ (c : ℂ) (g : SheafDGHom (JComplex a) (JComplex a) (-1)),
      f = c • sheafDGId (JComplex a) + sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g := by
  let u : SheafDGHom EIComplex EIComplex 0 := pushToEIDGHom a 0 (jProjDGHom a a 0 f)
  have hu : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) u = 0 := eiToPush_inj a 1 <| by
    rw [eiToPush_diff, eiToPush_pushToEI, ← jProjDGHom_diff, hf]
    exact sheafDGHom_ext fun _ => SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
  obtain ⟨c, v, hv⟩ := ei_dghom_H0 u hu
  let g₁ : SheafDGHom (JComplex a) (JComplex a) (-1) :=
    jLiftDGHom a a (-1) (eiToPushDGHom a (-1) v)
  let f' := f - c • sheafDGId (JComplex a) - sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g₁
  have hf'_coc : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f' = 0 := by
    dsimp only [f']
    rw [map_sub, map_sub, hf, map_smul, sheafDG_d_id, smul_zero, sub_zero, sheafDG_d_sq, sub_zero]
  have hid_proj : jProjDGHom a a 0 (sheafDGId (JComplex a)) =
      eiToPushDGHom a 0 (sheafDGId EIComplex) := sheafDGHom_ext fun k => by
    have h1 : ∀ (l : ℤ) (h : l = k + 0),
        (jProjE a l).comp (sheafDGId (JComplex a) k l ⟨h⟩) =
          (pushIMap a (sheafDGId EIComplex k l ⟨h⟩)).comp (jProjE a k) := fun l h => by
      have hlk : l = k := by omega
      subst hlk; rfl
    exact h1 (k + 0) rfl
  have hei_lin : eiToPushDGHom a 0 (c • sheafDGId EIComplex +
        sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) v) =
      c • eiToPushDGHom a 0 (sheafDGId EIComplex) +
        eiToPushDGHom a 0 (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) v) := rfl
  have hf'_proj : jProjDGHom a a 0 f' = 0 := by
    dsimp only [f', g₁]
    rw [jProjDGHom_sub, jProjDGHom_sub, jProjDGHom_smul, jProjDGHom_diff, jProjDGHom_lift,
      ← eiToPush_diff, hid_proj, ← eiToPush_pushToEI a 0 (jProjDGHom a a 0 f)]
    change eiToPushDGHom a 0 u - c • eiToPushDGHom a 0 (sheafDGId EIComplex) -
      eiToPushDGHom a 0 (sheafDGDiff rfl v) = 0
    rw [hv, hei_lin, add_sub_cancel_left, sub_self]
  obtain ⟨g₂, hg₂⟩ := (skyHom_coboundary a a 0 f' hf'_coc hf'_proj).2 (by omega)
  let g₂' : SheafDGHom (JComplex a) (JComplex a) (-1) := g₂
  refine ⟨c, g₁ + g₂', ?_⟩
  have hg2' : sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g₂' = f' := hg₂
  rw [map_add, hg2']; dsimp only [f']; abel

private theorem jhom_id_not_coboundary (a : Bool) (c : ℂ)
    (g : SheafDGHom (JComplex a) (JComplex a) (-1))
    (h : c • sheafDGId (JComplex a) = sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g) : c = 0 := by
  have hp := congrArg (jProjDGHom a a 0) h
  rw [jProjDGHom_smul, jProjDGHom_diff] at hp
  have hid_proj : jProjDGHom a a 0 (sheafDGId (JComplex a)) =
      eiToPushDGHom a 0 (sheafDGId EIComplex) := sheafDGHom_ext fun k => by
    have h1 : ∀ (l : ℤ) (h : l = k + 0),
        (jProjE a l).comp (sheafDGId (JComplex a) k l ⟨h⟩) =
          (pushIMap a (sheafDGId EIComplex k l ⟨h⟩)).comp (jProjE a k) := fun l h => by
      have hlk : l = k := by omega
      subst hlk; rfl
    exact h1 (k + 0) rfl
  rw [hid_proj, ← eiToPush_pushToEI a (-1) (jProjDGHom a a (-1) g), ← eiToPush_diff] at hp
  exact ei_id_not_coboundary c _ (eiToPush_inj a 0 hp)

private theorem jhom_H1 (a b : Bool)
    (f : SheafDGHom (JComplex a) (JComplex b) 1)
    (hf : sheafDGDiff (rfl : (2 : ℤ) = 1 + 1) f = 0) :
    ∃ (c : ℂ) (g : SheafDGHom (JComplex a) (JComplex b) 0),
      f = c • EHom a b + sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g := by
  obtain ⟨g₁, hg₁⟩ := jProj_kill_ne_zero a b (by omega : (1 : ℤ) ≠ 0) f hf
  have hf' : sheafDGDiff (rfl : (2 : ℤ) = 1 + 1)
      (f - sheafDGDiff (sub_add_cancel 1 1).symm g₁) = 0 := by
    rw [map_sub, hf, sheafDG_d_sq, sub_zero]
  obtain ⟨c, g₂, hg₂⟩ := (skyHom_coboundary a b 1
    (f - sheafDGDiff (sub_add_cancel 1 1).symm g₁) hf' hg₁).1 rfl
    (f - sheafDGDiff (sub_add_cancel 1 1).symm g₁) (fun _ => rfl)
  have hg1_cast : ∃ g₁' : SheafDGHom (JComplex a) (JComplex b) 0,
      sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g₁' = sheafDGDiff (sub_add_cancel 1 1).symm g₁ :=
    ⟨g₁, rfl⟩
  obtain ⟨g₁', hg₁'⟩ := hg1_cast
  refine ⟨c, g₁' + g₂, ?_⟩
  let d₁ := sheafDGDiff (sub_add_cancel 1 1).symm g₁
  rw [map_add, hg₁']
  change f = c • EHom a b + (d₁ + sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g₂)
  rw [← add_assoc, add_comm (c • EHom a b) d₁, add_assoc, ← hg₂, add_sub_cancel]

private theorem jhom_EHom_not_coboundary (a b : Bool) (c : ℂ)
    (g : SheafDGHom (JComplex a) (JComplex b) 0)
    (h : c • EHom a b = sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g) : c = 0 := by
  have hg_proj : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) (jProjDGHom a b 0 g) = 0 := by
    rw [← jProjDGHom_diff, ← h, jProjDGHom_smul]
    have hE0 : jProjDGHom a b 1 (EHom a b) = 0 := sheafDGHom_ext fun k => by
      by_cases hk : k = 0
      · subst hk
        have hE : EHom a b 0 (0 + 1) ⟨rfl⟩ =
            (prodInr (pushI b (EI 1)) skyPt).comp (piPlusTilde a) :=
          singleDGHom_self 0 (Int.ofNat 1) 1 _ rfl
        change (jProjE b (0 + 1)).comp (EHom a b 0 (0 + 1) ⟨rfl⟩) = 0
        rw [hE]; rfl
      · have hE : EHom a b k (k + 1) ⟨rfl⟩ = 0 := singleDGHom_of_ne 0 1 1 _ hk _
        change (jProjE b (k + 1)).comp (EHom a b k (k + 1) ⟨rfl⟩) =
          (0 : SheafHom _ _)
        rw [hE]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
    rw [hE0, smul_zero]
  have h0 : (prodSnd (pushI b (EI 1)) skyPt).comp ((c • EHom a b) 0 1 ⟨rfl⟩) =
      (prodSnd (pushI b (EI 1)) skyPt).comp
        (sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g 0 1 ⟨rfl⟩) := by rw [h]
  have hlhs : ((prodSnd (pushI b (EI 1)) skyPt).comp ((c • EHom a b) 0 1 ⟨rfl⟩)).comp
      (alphaJ a) = c • evalPt a := by
    have hE : EHom a b 0 1 ⟨rfl⟩ = (prodInr (pushI b (EI 1)) skyPt).comp (piPlusTilde a) :=
      singleDGHom_self 0 1 1 _ rfl
    have h1 : (prodSnd (pushI b (EI 1)) skyPt).comp ((c • EHom a b) 0 1 ⟨rfl⟩) =
        c • piPlusTilde a := by
      change (prodSnd _ _).comp (c • EHom a b 0 1 ⟨rfl⟩) = _
      rw [hE]; rfl
    rw [h1]
    change c • ((piPlusTilde a).comp (alphaJ a)) = c • evalPt a
    rw [piPlusTilde_alphaJ]
  have hrhs : ((prodSnd (pushI b (EI 1)) skyPt).comp
      (sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g 0 1 ⟨rfl⟩)).comp (alphaJ a) = 0 := by
    have hd_alpha : ((JComplex a).d (m := 0) (n := 1) rfl).comp (alphaJ a) = 0 :=
      (jComplex_alpha_exact a).1
    have hsimp : ((prodSnd (pushI b (EI 1)) skyPt).comp
        (sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g 0 1 ⟨rfl⟩)).comp (alphaJ a) =
        ((deltaTilde b).comp (g 0 0 ⟨rfl⟩)).comp (alphaJ a) := by
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      rw [sheafDGDiff_apply, zpow_zero, one_smul]
      have hda := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) hd_alpha)) s
      change (deltaTilde b).app U ((g 0 0 ⟨rfl⟩).app U ((alphaJ a).app U s)) -
        Prod.snd ((g 1 1 ⟨rfl⟩).app U
          (((JComplex a).d (m := 0) (n := 1) rfl).app U ((alphaJ a).app U s))) = _
      have hda' : ((JComplex a).d (m := 0) (n := 1) rfl).app U ((alphaJ a).app U s) = 0 := hda
      rw [hda', sapp_zero (g 1 1 ⟨rfl⟩) U]; exact sub_zero _
    rw [hsimp]
    by_cases hab : a = b
    · subst hab
      let u := pushToEIDGHom a 0 (jProjDGHom a a 0 g)
      have hu : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) u = 0 := eiToPush_inj a 1 <| by
        rw [eiToPush_diff, eiToPush_pushToEI, hg_proj]; rfl
      obtain ⟨μ, v, hv⟩ := ei_dghom_H0 u hu
      have hg0 : g 0 0 ⟨rfl⟩ = pushIMap a (u 0 0 ⟨rfl⟩) := by
        have := (eiToPush_pushToEI a 0 (jProjDGHom a a 0 g)).symm
        exact congrFun (congrFun (congrFun this 0) 0) ⟨rfl⟩
      have hu0 : (u 0 0 ⟨rfl⟩).comp etaI = μ • etaI := by
        rw [hv]
        refine SheafHom.ext fun W => LinearMap.ext fun t => ?_
        let et : (EIComplex.obj 0).obj W := etaI.app W t
        change μ • et + (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) v 0 0 ⟨rfl⟩).app W et = μ • et
        rw [sheafDGDiff_apply]
        have h1 : ((EIComplex.d (rfl : (0 : ℤ) = -1 + 1)).comp (v 0 (-1) ⟨rfl⟩)).app W
            (etaI.app W t) = 0 := rfl
        have h2 : (dI 0).app W (etaI.app W t) = 0 := congrFun (congrArg DFunLike.coe
          (congrArg (fun m => m.app W) (godEta_exact constI).1)) t
        have h1' : (((EIComplex.d (m := (0 : ℤ) + -1) (n := 0 + 0) rfl).comp
            (v 0 (0 + -1) ⟨rfl⟩)).app W) et = 0 := h1
        have h2' : (EIComplex.d (m := 0) (n := 0 + 1) rfl).app W et = 0 := h2
        have hsm : ((((-1 : ℂ) ^ (-1 : ℤ)) •
            ((v (0 + 1) (0 + 0) ⟨rfl⟩).comp
              (EIComplex.d (m := 0) (n := 0 + 1) rfl))).app W) et = 0 :=
          (sheafHom_smul_app _ _ W et).trans
            ((congrArg _ ((congrArg ((v (0 + 1) (0 + 0) ⟨rfl⟩).app W) h2').trans
              (sapp_zero (v (0 + 1) (0 + 0) ⟨rfl⟩) W))).trans (smul_zero _))
        have hdiff0 : (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) v 0 (0 + 0) ⟨rfl⟩).app W et = 0 :=
          (congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app W)
            (sheafDGDiff_apply (rfl : (0 : ℤ) = -1 + 1) v 0 (0 + 0) rfl))) et).trans
            ((sheafHom_sub_app _ _ W et).trans ((congrArg₂ (· - ·) h1' hsm).trans (sub_self 0)))
        exact (congrArg (μ • et + ·) hdiff0).trans (add_zero _)
      have hga : (g 0 0 ⟨rfl⟩).comp (alphaJ a) = μ • alphaJ a := by
        rw [hg0]
        refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
        exact congrFun (congrArg DFunLike.coe
          (congrArg (fun m => m.app (arcPre a U)) hu0)) ((incB a).app U s)
      have hassoc : ((deltaTilde a).comp (g 0 0 ⟨rfl⟩)).comp (alphaJ a) =
          (deltaTilde a).comp ((g 0 0 ⟨rfl⟩).comp (alphaJ a)) := rfl
      rw [hassoc, hga]
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      rw [sheafHom_comp_app, sheafHom_smul_app, map_smul]
      have hd0 := congrFun (congrArg DFunLike.coe
        (congrArg (fun m => m.app U) (deltaTilde_alphaJ a))) s
      change μ • ((deltaTilde a).comp (alphaJ a)).app U s = 0
      rw [hd0, sheafHom_zero_app, smul_zero]
    · have hg0 : g 0 0 ⟨rfl⟩ = 0 := hom_jObj_pushEI_other hab 0 0 (g 0 0 ⟨rfl⟩)
      rw [hg0]; exact SheafHom.ext fun _ => LinearMap.ext fun _ => sapp_zero _ _
  have hce : c • evalPt a = 0 := hlhs.symm.trans ((congrArg (·.comp (alphaJ a)) h0).trans hrhs)
  exact (hom_constCircle_skyPt a 0).unique hce.symm (zero_smul ℂ (evalPt a)).symm

/-! ### Section 6: DG category laws, mapping-cone comparison, and strict formality -/

private theorem sheafDG_id_comp {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {q : ℤ} (f : SheafDGHom C D q) :
    sheafDGComp (zero_add q).symm (sheafDGId D) f = f :=
  sheafDGHom_ext fun _ => rfl

private theorem sheafDGComp_apply {Y : Type} [TopologicalSpace Y]
    {C D E : SheafCochainComplex Y} {p q r : ℤ} (hr : r = p + q)
    (g : SheafDGHom D E p) (f : SheafDGHom C D q) (k l : ℤ) (hkl : PLift (l = k + r)) :
    sheafDGComp hr g f k l hkl =
      (g (k + q) l ⟨by have := hkl.down; omega⟩).comp (f k (k + q) ⟨rfl⟩) := rfl

private theorem sheafDG_comp_id {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {p : ℤ} (g : SheafDGHom C D p) :
    sheafDGComp (add_zero p).symm g (sheafDGId C) = g :=
  sheafDGHom_ext fun k => by
    rw [sheafDGComp_apply]
    have h : ∀ (k₁ : ℤ) (h1 : k₁ = k + 0),
        (g k₁ (k + p) ⟨by omega⟩).comp (sheafDGId C k k₁ ⟨h1⟩) = g k (k + p) ⟨rfl⟩ :=
      fun k₁ h1 => by
        have hk : k₁ = k := by omega
        subst hk; rfl
    exact h (k + 0) rfl

private theorem sheafDG_comp_assoc {Y : Type} [TopologicalSpace Y]
    {B C D E : SheafCochainComplex Y} {p q s pq qs r : ℤ}
    (hpq : pq = p + q) (hqs : qs = q + s) (hr1 : r = p + qs) (hr2 : r = pq + s)
    (h : SheafDGHom D E p) (g : SheafDGHom C D q) (f : SheafDGHom B C s) :
    sheafDGComp hr1 h (sheafDGComp hqs g f) = sheafDGComp hr2 (sheafDGComp hpq h g) f := by
  subst hpq; subst hqs; subst hr1
  refine sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun x => ?_
  rw [sheafDGComp_apply, sheafDGComp_apply, sheafHom_comp_app, sheafDGComp_apply,
    sheafHom_comp_app, sheafHom_comp_app, sheafDGComp_apply, sheafHom_comp_app]
  have hc : ∀ (a b : ℤ) (ha : a = k + s + q) (hb : b = k + (p + (q + s)))
      (y : (C.obj (k + s)).obj U),
      (h a b ⟨by omega⟩).app U ((g (k + s) a ⟨by omega⟩).app U y) =
        (h (k + s + q) b ⟨by omega⟩).app U ((g (k + s) (k + s + q) ⟨rfl⟩).app U y) := by
    rintro _ _ rfl rfl _; rfl
  exact hc (k + (q + s)) (k + (p + (q + s))) (by omega) rfl ((f k (k + s) ⟨rfl⟩).app U x)

private theorem sheafDG_d_comp {Y : Type} [TopologicalSpace Y]
    {C D E : SheafCochainComplex Y} {p q r p1 q1 r1 : ℤ}
    (hr : r = p + q) (hp1 : p1 = p + 1) (hq1 : q1 = q + 1) (hr1 : r1 = r + 1)
    (hrp : r1 = p1 + q) (hrq : r1 = p + q1)
    (g : SheafDGHom D E p) (f : SheafDGHom C D q) :
    sheafDGDiff hr1 (sheafDGComp hr g f) =
      sheafDGComp hrp (sheafDGDiff hp1 g) f +
        ((-1 : ℂ) ^ p) • sheafDGComp hrq g (sheafDGDiff hq1 f) := by
  subst hr; subst hp1; subst hq1; subst hr1
  refine sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun x => ?_
  have hL : (sheafDGDiff (rfl : p + q + 1 = p + q + 1)
      (sheafDGComp (rfl : p + q = p + q) g f) k (k + (p + q + 1)) ⟨rfl⟩).app U x =
      (E.d (by omega : k + (p + q + 1) = (k + (p + q)) + 1)).app U
        ((g (k + q) (k + (p + q)) ⟨by omega⟩).app U ((f k (k + q) ⟨rfl⟩).app U x)) -
      ((-1 : ℂ) ^ (p + q)) •
        ((g (k + 1 + q) (k + (p + q + 1)) ⟨by omega⟩).app U
          ((f (k + 1) (k + 1 + q) ⟨rfl⟩).app U ((C.d (m := k) (n := k + 1) rfl).app U x))) := by
    rw [sheafDGDiff_apply, sheafHom_sub_app, sheafHom_comp_app, sheafDGComp_apply,
      sheafHom_comp_app, sheafHom_smul_app, sheafHom_comp_app, sheafDGComp_apply,
      sheafHom_comp_app]
  have hR1 : (sheafDGComp hrp (sheafDGDiff (rfl : p + 1 = p + 1) g) f
      k (k + (p + q + 1)) ⟨rfl⟩).app U x =
      (E.d (by omega : k + (p + q + 1) = (k + q + p) + 1)).app U
        ((g (k + q) (k + q + p) ⟨rfl⟩).app U ((f k (k + q) ⟨rfl⟩).app U x)) -
      ((-1 : ℂ) ^ p) •
        ((g (k + q + 1) (k + (p + q + 1)) ⟨by omega⟩).app U
          ((D.d (m := k + q) (n := k + q + 1) rfl).app U ((f k (k + q) ⟨rfl⟩).app U x))) := by
    rw [sheafDGComp_apply, sheafHom_comp_app, sheafDGDiff_apply, sheafHom_sub_app,
      sheafHom_comp_app, sheafHom_smul_app, sheafHom_comp_app]
  have hR2 : (sheafDGComp hrq g (sheafDGDiff (rfl : q + 1 = q + 1) f)
      k (k + (p + q + 1)) ⟨rfl⟩).app U x =
      (g (k + (q + 1)) (k + (p + q + 1)) ⟨by omega⟩).app U
        ((D.d (by omega : k + (q + 1) = (k + q) + 1)).app U ((f k (k + q) ⟨rfl⟩).app U x)) -
      ((-1 : ℂ) ^ q) •
        ((g (k + (q + 1)) (k + (p + q + 1)) ⟨by omega⟩).app U
          ((f (k + 1) (k + (q + 1)) ⟨by omega⟩).app U
            ((C.d (m := k) (n := k + 1) rfl).app U x))) := by
    rw [sheafDGComp_apply, sheafHom_comp_app, sheafDGDiff_apply, sheafHom_sub_app, sapp_sub,
      sheafHom_smul_app, sapp_smul, sheafHom_comp_app, sheafHom_comp_app]
  change (sheafDGDiff rfl (sheafDGComp rfl g f) k (k + (p + q + 1)) ⟨rfl⟩).app U x =
    (sheafDGComp hrp (sheafDGDiff rfl g) f k (k + (p + q + 1)) ⟨rfl⟩).app U x +
      ((-1 : ℂ) ^ p) •
        (sheafDGComp hrq g (sheafDGDiff rfl f) k (k + (p + q + 1)) ⟨rfl⟩).app U x
  rw [hL, hR1, hR2, smul_sub, smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have he1 : (E.d (by omega : k + (p + q + 1) = (k + (p + q)) + 1)).app U
      ((g (k + q) (k + (p + q)) ⟨by omega⟩).app U ((f k (k + q) ⟨rfl⟩).app U x)) =
      (E.d (by omega : k + (p + q + 1) = (k + q + p) + 1)).app U
        ((g (k + q) (k + q + p) ⟨rfl⟩).app U ((f k (k + q) ⟨rfl⟩).app U x)) := by
    exact d_after_dgHom_app g (by omega : k + (p + q) = k + q + p)
      ⟨by omega⟩ ⟨rfl⟩ (by omega) (by omega) U _
  have he2 : (g (k + (q + 1)) (k + (p + q + 1)) ⟨by omega⟩).app U
      ((D.d (by omega : k + (q + 1) = (k + q) + 1)).app U ((f k (k + q) ⟨rfl⟩).app U x)) =
      (g (k + q + 1) (k + (p + q + 1)) ⟨by omega⟩).app U
        ((D.d (m := k + q) (n := k + q + 1) rfl).app U ((f k (k + q) ⟨rfl⟩).app U x)) := by
    have h1 : ∀ (a : ℤ) (ha : a = k + q + 1),
        (g a (k + (p + q + 1)) ⟨by omega⟩).app U
          ((D.d (by omega : a = (k + q) + 1)).app U ((f k (k + q) ⟨rfl⟩).app U x)) =
        (g (k + q + 1) (k + (p + q + 1)) ⟨by omega⟩).app U
          ((D.d (m := k + q) (n := k + q + 1) rfl).app U ((f k (k + q) ⟨rfl⟩).app U x)) := by
      rintro _ rfl; rfl
    exact h1 (k + (q + 1)) (by omega)
  have he3 : (g (k + 1 + q) (k + (p + q + 1)) ⟨by omega⟩).app U
      ((f (k + 1) (k + 1 + q) ⟨rfl⟩).app U ((C.d (m := k) (n := k + 1) rfl).app U x)) =
      (g (k + (q + 1)) (k + (p + q + 1)) ⟨by omega⟩).app U
        ((f (k + 1) (k + (q + 1)) ⟨by omega⟩).app U
          ((C.d (m := k) (n := k + 1) rfl).app U x)) := by
    exact d_dgHom_d_app g f (by omega : k + 1 + q = k + (q + 1))
      ⟨by omega⟩ ⟨by omega⟩ ⟨rfl⟩ ⟨by omega⟩ U _
  rw [he1, he2, he3]; abel

private noncomputable def constructibleDGCat : DGCategory where
  Obj := { C : SheafCochainComplex WedgeOfCircles //
    IsConstructibleInjectiveComplex wedgeStratification C }
  Hom X Y n := SheafDGHom X.1 Y.1 n
  d h := sheafDGDiff h
  d_sq h1 h2 f := sheafDG_d_sq h1 h2 f
  id X := sheafDGId X.1
  d_id X := sheafDG_d_id X.1
  comp hr := sheafDGComp hr
  id_comp f := sheafDG_id_comp f
  comp_id g := sheafDG_comp_id g
  comp_assoc hpq hqr h1 h2 h g f := (sheafDG_comp_assoc hpq hqr h2 h1 h g f).symm
  d_comp hp hq hpq hpq1 hL hR g f := sheafDG_d_comp hpq hp hq hpq1 hL hR g f

/-- Any bounded-below stalk-exact cochain complex of injective sheaves is contractible. -/
private theorem contract_exact_injective (K : SheafCochainComplex WedgeOfCircles)
    (N : ℤ) (hzero : ∀ n < N, IsZeroSheaf (K.obj n))
    (hinj : ∀ n : ℤ, IsInjective (K.obj n))
    (hex : ∀ n : ℤ,
      IsStalkExact (K.d (sub_add_cancel n 1).symm) (K.d (rfl : n + 1 = n + 1))) :
    ∃ H : ∀ n : ℤ, SheafHom (K.obj (n + 1)) (K.obj n),
      ∀ n : ℤ,
        (K.d (sub_add_cancel n 1).symm).comp
            (castSheafHom (sub_add_cancel n 1) rfl (H (n - 1))) +
          (H n).comp (K.d (rfl : n + 1 = n + 1)) = SheafHom.id (K.obj n) := by
  have hstep : ∀ (n : ℤ) (hprev : SheafHom (K.obj n) (K.obj (n - 1))),
      ((SheafHom.id (K.obj n) - (K.d (sub_add_cancel n 1).symm).comp hprev).comp
        (K.d (sub_add_cancel n 1).symm) = 0) →
      { hcur : SheafHom (K.obj (n + 1)) (K.obj n) //
        (K.d (sub_add_cancel n 1).symm).comp hprev +
          hcur.comp (K.d (rfl : n + 1 = n + 1)) = SheafHom.id (K.obj n) } := fun n hprev hvan =>
    let ex := extend_of_stalkExact (K.d (sub_add_cancel n 1).symm) (K.d (rfl : n + 1 = n + 1))
      (K.obj (n + 1 + 1)) (K.d (rfl : n + 1 + 1 = (n + 1) + 1))
      (hex n) (stalkExact_shift K (by omega) rfl (hex (n + 1))) (hinj n)
      (SheafHom.id (K.obj n) - (K.d (sub_add_cancel n 1).symm).comp hprev) hvan
    ⟨ex.choose, by rw [ex.choose_spec, add_sub_cancel]⟩
  let Step (r : ℕ) : Type :=
    Σ (hp : SheafHom (K.obj (N + r)) (K.obj (N + r - 1))),
      { hc : SheafHom (K.obj (N + r + 1)) (K.obj (N + r)) //
        (K.d (sub_add_cancel (N + r) 1).symm).comp hp +
          hc.comp (K.d (rfl : N + r + 1 = N + r + 1)) = SheafHom.id (K.obj (N + r)) }
  let h0 : Step 0 := ⟨0, hstep (N + 0) 0 (SheafHom.ext fun U => LinearMap.ext fun s => by
    rw [hzero (N + 0 - 1) (by omega) U s, sapp_zero, sheafHom_zero_app])⟩
  let seq : ∀ r : ℕ, Step r := Nat.rec h0 fun r st =>
    let hp' : SheafHom (K.obj (N + ↑(r + 1))) (K.obj (N + ↑(r + 1) - 1)) :=
      castSheafHom (by omega) (by omega) st.2.1
    ⟨hp', hstep (N + ↑(r + 1)) hp' (by
      have hrel : (K.d (rfl : N + r + 1 = N + r + 1)).comp
          (st.2.1.comp (K.d (rfl : N + r + 1 = N + r + 1))) =
          K.d (rfl : N + r + 1 = N + r + 1) := by
        have hsub : st.2.1.comp (K.d (rfl : N + r + 1 = N + r + 1)) =
            SheafHom.id (K.obj (N + r)) -
              (K.d (sub_add_cancel (N + r) 1).symm).comp st.1 :=
          eq_sub_of_add_eq' st.2.2
        refine SheafHom.ext fun V => LinearMap.ext fun x => ?_
        have hx := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app V) hsub)) x
        rw [sheafHom_comp_app, hx, sheafHom_sub_app, sapp_sub,
          sheafHom_id_app, sheafHom_comp_app]
        have hdsq := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app V)
          (K.d_sq (sub_add_cancel (N + r) 1).symm (rfl : N + r + 1 = N + r + 1)))) (st.1.app V x)
        rw [sheafHom_comp_app] at hdsq
        rw [hdsq, sheafHom_zero_app, sub_zero]
      have hrel' : ((K.d (sub_add_cancel (N + ↑(r + 1)) 1).symm).comp hp').comp
          (K.d (sub_add_cancel (N + ↑(r + 1)) 1).symm) =
          K.d (sub_add_cancel (N + ↑(r + 1)) 1).symm := by
        dsimp only [hp']
        have he1 : N + ↑(r + 1) = N + (r : ℤ) + 1 := by omega
        have he2 : N + (r : ℤ) + 1 - 1 = N + (r : ℤ) := by omega
        have hc : ∀ (a b : ℤ) (ha : a = N + (r : ℤ)) (hb : b = N + (r : ℤ) + 1)
            (u : SheafHom (K.obj (N + r + 1)) (K.obj (N + r))),
            (K.d (rfl : N + r + 1 = N + r + 1)).comp (u.comp (K.d rfl)) = K.d rfl →
            ((K.d (by omega : b = a + 1)).comp (castSheafHom hb.symm ha.symm u)).comp
              (K.d (by omega : b = a + 1)) = K.d (by omega : b = a + 1) := by
          rintro _ _ rfl rfl u hu; exact hu
        exact hc (N + ↑(r + 1) - 1) (N + ↑(r + 1)) (by omega) he1 st.2.1 hrel
      refine SheafHom.ext fun U => LinearMap.ext fun s => ?_
      rw [sheafHom_comp_app, sheafHom_sub_app, sheafHom_id_app, ← sheafHom_comp_app, hrel',
        sub_self, sheafHom_zero_app])⟩
  let H : ∀ n : ℤ, SheafHom (K.obj (n + 1)) (K.obj n) := fun n =>
    if hn : N ≤ n then castSheafHom (by omega) (by omega) (seq (n - N).toNat).2.1 else 0
  refine ⟨H, fun n => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (n - N).toNat = r := ⟨_, rfl⟩
    have hnr : n = N + (r : ℤ) := by omega
    have hHr : H n = castSheafHom (by omega) hnr.symm (seq r).2.1 := by
      dsimp only [H]; rw [dif_pos hn]; subst hr; rfl
    rcases r with _ | m
    · have hprev0 : castSheafHom (sub_add_cancel n 1) rfl (H (n - 1)) = 0 := by
        have h00 : H (n - 1) = 0 := dif_neg (by omega)
        rw [h00]
        have hc : ∀ (a : ℤ) (ha : a = n),
            castSheafHom ha rfl (0 : SheafHom (K.obj a) (K.obj (n - 1))) = 0 := by
          rintro _ rfl; rfl
        exact hc (n - 1 + 1) (sub_add_cancel n 1)
      have h0s : n = N + ↑(0 : ℕ) := hnr
      have hHr0 : H n = castSheafHom (by omega) h0s.symm (seq 0).2.1 := hHr
      rw [hprev0, hHr0]; subst h0s
      exact (seq 0).2.2
    · have hnr' : n = N + ↑(m + 1) := hnr
      have hprev : castSheafHom (sub_add_cancel n 1) rfl (H (n - 1)) =
          castSheafHom hnr'.symm (by omega) (seq (m + 1)).1 := by
        have hHm : H (n - 1) =
            castSheafHom (by omega : N + (m : ℤ) + 1 = n - 1 + 1)
              (by omega : N + (m : ℤ) = n - 1) (seq m).2.1 := by
          dsimp only [H]; rw [dif_pos (by omega : N ≤ n - 1)]
          have hc : ∀ (k : ℕ) (hk : k = m),
              (castSheafHom (by omega : N + (k : ℤ) + 1 = n - 1 + 1)
                (by omega : N + (k : ℤ) = n - 1) (seq k).2.1) =
              castSheafHom (by omega) (by omega) (seq m).2.1 := by rintro _ rfl; rfl
          exact hc (n - 1 - N).toNat (by omega)
        rw [hHm]; dsimp only [seq]
        have hc : ∀ (a b c d : ℤ) (ha : a = d) (hb : b = c) (hcd : d = c)
            (hdm : c - 1 = N + (m : ℤ))
            (u : SheafHom (K.obj d) (K.obj (N + m))),
            castSheafHom (by omega : a = c) rfl
              (castSheafHom (by omega : d = a) (by omega : N + (m : ℤ) = c - 1) u) =
            castSheafHom (by omega : b = c) (by omega : b - 1 = c - 1)
              (castSheafHom (by omega : d = b) (by omega : N + (m : ℤ) = b - 1) u) := by
          rintro _ _ _ _ rfl rfl rfl _ _; rfl
        exact hc (n - 1 + 1) (N + ↑(m + 1)) n (N + m + 1)
          (by omega) (by omega) (by omega) (by omega) (seq m).2.1
      rw [hprev, hHr]; subst hnr'; exact (seq (m + 1)).2.2
  · exact SheafHom.ext fun U => LinearMap.ext fun s => by
      have hs0 := hzero n (by omega) U s
      rw [sheafHom_id_app, hs0, sapp_zero]

/-- Every `C ∈ D_S(X)` representing a constant sheaf `F` on `circleB b` in degree `0` is chain
homotopy equivalent to the explicit resolution `JComplex b`. -/
private theorem comparison_homotopyEquiv (b : Bool) (F : ComplexSheaf WedgeOfCircles)
    (hF : IsConstantSheafOn F (circleB b)) (C : SheafCochainComplex WedgeOfCircles)
    (hC : IsConstructibleInjectiveComplex wedgeStratification C)
    (hRep : RepresentsInDegreeZero F C) :
    ∃ (φ : SheafDGHom C (JComplex b) 0) (ψ : SheafDGHom (JComplex b) C 0)
      (hJ : SheafDGHom (JComplex b) (JComplex b) (-1)) (hC' : SheafDGHom C C (-1)),
      sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) φ = 0 ∧
      sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) ψ = 0 ∧
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) hJ =
        sheafDGId (JComplex b) - sheafDGComp (add_zero 0).symm φ ψ ∧
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) hC' =
        sheafDGId C - sheafDGComp (add_zero 0).symm ψ φ := by
  let J := JComplex b
  obtain ⟨N, hN⟩ := hC.1
  have hinjC : ∀ n : ℤ, IsInjective (C.obj n) := hC.2.1
  have hexC : ∀ n : ℤ, n ≠ 0 →
      IsStalkExact (C.d (sub_add_cancel n 1).symm) (C.d (rfl : n + 1 = n + 1)) := hRep.1
  rcases hRep.2 with ⟨α, hα_d, hα_inj, hα_surj⟩
  obtain ⟨sF, tF, hts, hst⟩ := isoOfIsConstantSheafOn hF
  obtain ⟨ψ₀, hψ₀⟩ := hinjC 0 _ _ (alphaJ b) (alphaJ_isMono b) (α.comp tF)
  have hdψ₀ : ((C.d (m := 0) (n := 1) rfl).comp ψ₀).comp (alphaJ b) = 0 :=
    SheafHom.ext fun U => LinearMap.ext fun w => by
      have h1 := congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) hψ₀)) w
      change (C.d (m := 0) (n := 1) rfl).app U ((ψ₀.comp (alphaJ b)).app U w) = 0
      rw [← h1]
      exact congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) hα_d)) (tF.app U w)
  obtain ⟨ψ₁, hψ₁⟩ := extend_of_stalkExact (alphaJ b) (J.d (m := 0) (n := 1) rfl)
    (J.obj 2) (J.d (m := 1) (n := 2) rfl) (jComplex_alpha_exact b)
    (jComplex_exact_ne_zero b 1 (by omega)) (hinjC 1) ((C.d (m := 0) (n := 1) rfl).comp ψ₀) hdψ₀
  let PsiStep (r : ℕ) : Type :=
    Σ (pa : SheafHom (J.obj r) (C.obj r)),
      { pb : SheafHom (J.obj ((r : ℤ) + 1)) (C.obj ((r : ℤ) + 1)) //
        pb.comp (J.d (rfl : (r : ℤ) + 1 = r + 1)) =
          (C.d (rfl : (r : ℤ) + 1 = r + 1)).comp pa }
  let psiSeq : ∀ r : ℕ, PsiStep r := Nat.rec ⟨ψ₀, ψ₁, hψ₁⟩ fun r st =>
    let ex := extend_of_stalkExact
      (J.d (rfl : (r : ℤ) + 1 = r + 1)) (J.d (rfl : (r : ℤ) + 1 + 1 = (r : ℤ) + 1 + 1))
      (J.obj ((r : ℤ) + 1 + 1 + 1))
      (J.d (rfl : (r : ℤ) + 1 + 1 + 1 = (r : ℤ) + 1 + 1 + 1))
      (stalkExact_shift J (by omega) rfl (jComplex_exact_ne_zero b ((r : ℤ) + 1) (by omega)))
      (stalkExact_shift J (by omega) rfl
        (jComplex_exact_ne_zero b ((r : ℤ) + 1 + 1) (by omega)))
      (hinjC ((r : ℤ) + 1 + 1))
      ((C.d (rfl : (r : ℤ) + 1 + 1 = (r : ℤ) + 1 + 1)).comp st.2.1)
      (SheafHom.ext fun U => LinearMap.ext fun y => by
        have hc := congrFun (congrArg DFunLike.coe (congrArg (fun k => k.app U) st.2.2)) y
        change (C.d (m := (r : ℤ) + 1) (n := (r : ℤ) + 1 + 1) rfl).app U
          ((st.2.1.comp (J.d (m := r) (n := (r : ℤ) + 1) rfl)).app U y) = 0
        rw [hc, sheafHom_comp_app]
        exact congrFun (congrArg DFunLike.coe (congrArg (fun m => m.app U)
          (C.d_sq (rfl : (r : ℤ) + 1 = r + 1) (rfl : (r : ℤ) + 1 + 1 = (r : ℤ) + 1 + 1)))) _)
    ⟨st.2.1, ex.choose, ex.choose_spec⟩
  let ψMap : ∀ n : ℤ, SheafHom (J.obj n) (C.obj n)
    | Int.ofNat r => (psiSeq r).1
    | Int.negSucc _ => 0
  have hψ_comm : ∀ n : ℤ,
      (ψMap (n + 1)).comp (J.d (rfl : n + 1 = n + 1)) =
        (C.d (rfl : n + 1 = n + 1)).comp (ψMap n) := fun n => by
    match n with
    | Int.ofNat r => exact (psiSeq r).2.2
    | Int.negSucc _ =>
      exact SheafHom.ext fun U => LinearMap.ext fun y => by
        rw [jComplex_zero_neg b (Int.negSucc_lt_zero _) U y, sapp_zero, sapp_zero]
  let ψ : SheafDGHom J C 0 := fun k l hkl =>
    castSheafHom rfl (by have := hkl.down; omega) (ψMap k)
  have hψ_coc : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) ψ = 0 := sheafDGHom_ext fun k => by
    rw [sheafDGDiff_apply, zpow_zero, one_smul]
    refine sub_eq_zero.mpr ?_
    have hc : ∀ (k₀ : ℤ) (hk : k₀ = k),
        (C.d (by omega : k + 1 = k₀ + 1)).comp (ψ k k₀ ⟨by omega⟩) =
          (ψ (k + 1) (k + 1) ⟨by omega⟩).comp (J.d (m := k) (n := k + 1) rfl) := by
      intro k₀ hk; subst k₀; exact (hψ_comm k).symm
    exact hc (k + 0) (add_zero k)
  let kObj : ℤ → ComplexSheaf WedgeOfCircles := fun n => prodSheaf (J.obj (n + 1)) (C.obj n)
  let kD : ∀ n : ℤ, SheafHom (kObj n) (kObj (n + 1)) := fun n =>
    { app := fun U =>
        { toFun := fun p =>
            (-(J.d (m := n + 1) (n := n + 1 + 1) rfl).app U (Prod.fst p),
              (ψMap (n + 1)).app U (Prod.fst p) +
                (C.d (m := n) (n := n + 1) rfl).app U (Prod.snd p))
          map_add' := fun p₁ p₂ => Prod.ext
            ((congrArg Neg.neg (sapp_add (J.d (m := n + 1) (n := n + 1 + 1) rfl) U
              p₁.1 p₂.1)).trans (neg_add _ _))
            ((congrArg₂ (· + ·) (sapp_add (ψMap (n + 1)) U p₁.1 p₂.1)
              (sapp_add (C.d (m := n) (n := n + 1) rfl) U p₁.2 p₂.2)).trans
              (add_add_add_comm _ _ _ _))
          map_smul' := fun c p => Prod.ext
            ((congrArg Neg.neg (sapp_smul (J.d (m := n + 1) (n := n + 1 + 1) rfl) U
              c p.1)).trans (smul_neg c _).symm)
            ((congrArg₂ (· + ·) (sapp_smul (ψMap (n + 1)) U c p.1)
              (sapp_smul (C.d (m := n) (n := n + 1) rfl) U c p.2)).trans
              (smul_add c _ _).symm) }
      naturality := fun h p => Prod.ext
        ((sres_neg _ h _).trans (congrArg Neg.neg
          ((J.d (m := n + 1) (n := n + 1 + 1) rfl).naturality h (Prod.fst p))))
        ((sres_add _ h _ _).trans (congrArg₂ (· + ·)
          ((ψMap (n + 1)).naturality h (Prod.fst p))
          ((C.d (m := n) (n := n + 1) rfl).naturality h (Prod.snd p)))) }
  have hkD_sq : ∀ n : ℤ, (kD (n + 1)).comp (kD n) = 0 := fun n =>
    SheafHom.ext fun U => LinearMap.ext fun p => Prod.ext
      (by
        change -((J.d (m := n + 1 + 1) (n := n + 1 + 1 + 1) rfl).app U
          (-((J.d (m := n + 1) (n := n + 1 + 1) rfl).app U (Prod.fst p)))) = 0
        rw [sapp_neg, neg_neg]
        exact congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U)
          (J.d_sq (m := n + 1) (n := n + 1 + 1) (k := n + 1 + 1 + 1) rfl rfl))) (Prod.fst p))
      (by
        change (ψMap (n + 1 + 1)).app U
            (-((J.d (m := n + 1) (n := n + 1 + 1) rfl).app U (Prod.fst p))) +
          (C.d (m := n + 1) (n := n + 1 + 1) rfl).app U
            ((ψMap (n + 1)).app U (Prod.fst p) +
              (C.d (m := n) (n := n + 1) rfl).app U (Prod.snd p)) = 0
        have hc := congrFun (congrArg DFunLike.coe
          (congrArg (fun t => t.app U) (hψ_comm (n + 1)))) (Prod.fst p)
        have hdC := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U)
          (C.d_sq (m := n) (n := n + 1) (k := n + 1 + 1) rfl rfl))) (Prod.snd p)
        have hc' : (ψMap (n + 1 + 1)).app U
            ((J.d (m := n + 1) (n := n + 1 + 1) rfl).app U (Prod.fst p)) =
            (C.d (m := n + 1) (n := n + 1 + 1) rfl).app U
              ((ψMap (n + 1)).app U (Prod.fst p)) := hc
        have hdC' : (C.d (m := n + 1) (n := n + 1 + 1) rfl).app U
            ((C.d (m := n) (n := n + 1) rfl).app U (Prod.snd p)) = 0 := hdC
        rw [sapp_neg, hc', sapp_add, hdC', add_zero, neg_add_cancel])
  let K : SheafCochainComplex WedgeOfCircles := mkSheafComplex kObj kD hkD_sq
  have hK_zero : ∀ n < min (-1) N, IsZeroSheaf (K.obj n) := fun n hn U p =>
    Prod.ext (jComplex_zero_neg b (by omega) U (Prod.fst p))
      (hN n (by omega) U (Prod.snd p))
  have hK_inj : ∀ n : ℤ, IsInjective (K.obj n) := fun n =>
    prodSheaf_isInjective (jComplex_isInjective b (n + 1)) (hinjC n)
  have hkD_exact : ∀ m : ℤ, IsStalkExact (kD m) (kD (m + 1)) := fun m => by
    refine ⟨hkD_sq m, fun x U hx p hp => ?_⟩
    have hy0 : (J.d (m := m + 1 + 1) (n := m + 1 + 1 + 1) rfl).app U (Prod.fst p) = 0 :=
      neg_eq_zero.mp (congrArg Prod.fst hp)
    have hx0 : (ψMap (m + 1 + 1)).app U (Prod.fst p) +
        (C.d (m := m + 1) (n := m + 1 + 1) rfl).app U (Prod.snd p) = 0 :=
      congrArg Prod.snd hp
    by_cases hm2 : m = -2
    · subst hm2
      obtain ⟨V₁, hV₁, hxV₁, w, hw⟩ := (jComplex_alpha_exact b).2 x U hx (Prod.fst p) hy0
      have him : (C.d (m := -1) (n := 0) rfl).app V₁ (-(C.obj (-1)).res hV₁ (Prod.snd p)) =
          α.app V₁ (tF.app V₁ w) := by
        have h1 : ψ₀.app V₁ ((alphaJ b).app V₁ w) = α.app V₁ (tF.app V₁ w) :=
          (congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app V₁) hψ₀)) w).symm
        rw [← h1, hw, ← ψ₀.naturality, sapp_neg,
          ← (C.d (m := -1) (n := 0) rfl).naturality]
        exact eq_of_sub_eq_zero (by
          rw [sub_eq_neg_add, add_comm, ← neg_add]
          have hr0 := congrArg ((C.obj (-2 + 1 + 1)).res hV₁) hx0
          rw [sres_add, sres_zero] at hr0
          exact neg_eq_zero.mpr ((add_comm _ _).trans hr0))
      obtain ⟨V₂, hV₂, hxV₂, htw0⟩ := hα_inj x V₁ hxV₁ (tF.app V₁ w) ⟨_, him⟩
      have hw0 : (constCircle b).res hV₂ w = 0 := by
        have h1 := congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app V₂) hst))
          ((constCircle b).res hV₂ w)
        change sF.app V₂ (tF.app V₂ ((constCircle b).res hV₂ w)) =
          (constCircle b).res hV₂ w at h1
        have ht0 : tF.app V₂ ((constCircle b).res hV₂ w) = 0 :=
          (tF.naturality hV₂ w).symm.trans htw0
        rw [ht0, sapp_zero] at h1
        exact h1.symm
      have hy_zero : (J.obj 0).res (hV₂.trans hV₁) (Prod.fst p) = 0 := by
        rw [← (J.obj 0).res_comp hV₂ hV₁]
        change (pushI b (EI 0)).res hV₂ ((pushI b (EI 0)).res hV₁ (Prod.fst p)) = 0
        rw [← hw, (alphaJ b).naturality, hw0, sapp_zero]
      have hdx_zero : (C.d (m := -1) (n := 0) rfl).app V₂
          ((C.obj (-1)).res (hV₂.trans hV₁) (Prod.snd p)) = 0 := by
        have h := ((sres_add (C.obj (-2 + 1 + 1)) (hV₂.trans hV₁) _ _).symm.trans
          (congrArg ((C.obj (-2 + 1 + 1)).res (hV₂.trans hV₁)) hx0)).trans
          (sres_zero (C.obj (-2 + 1 + 1)) (hV₂.trans hV₁))
        let p1 : (J.obj 0).obj U := Prod.fst p
        have hp0 : (C.obj 0).res (hV₂.trans hV₁) ((ψMap 0).app U p1) = 0 :=
          ((ψMap 0).naturality (hV₂.trans hV₁) p1).trans
            ((congrArg ((ψMap 0).app V₂) hy_zero).trans (sapp_zero (ψMap 0) V₂))
        have h' : (C.obj 0).res (hV₂.trans hV₁)
            ((C.d (m := -1) (n := 0) rfl).app U (Prod.snd p)) = 0 :=
          (zero_add _).symm.trans ((congrArg (· + _) hp0.symm).trans h)
        exact ((C.d (m := -1) (n := 0) rfl).naturality
          (hV₂.trans hV₁) (Prod.snd p)).symm.trans h'
      have hexCm : IsStalkExact (C.d (m := -2) (n := -1) rfl) (C.d (m := -1) (n := 0) rfl) :=
        hexC (-1) (by omega)
      obtain ⟨V₃, hV₃, hxV₃, x₀, hx₀⟩ := hexCm.2 x V₂ hxV₂ _ hdx_zero
      refine ⟨V₃, hV₃.trans (hV₂.trans hV₁), hxV₃, (0, x₀), Prod.ext ?_ ?_⟩
      · change -((J.d (m := -1) (n := 0) rfl).app V₃ 0) =
          (J.obj 0).res (hV₃.trans (hV₂.trans hV₁)) (Prod.fst p)
        rw [sapp_zero, neg_zero, ← (J.obj 0).res_comp hV₃ (hV₂.trans hV₁), hy_zero, sres_zero]
      · change (ψMap (-1)).app V₃ 0 + (C.d (m := -2) (n := -1) rfl).app V₃ x₀ =
          (C.obj (-1)).res (hV₃.trans (hV₂.trans hV₁)) (Prod.snd p)
        rw [sapp_zero, zero_add, hx₀, (C.obj (-1)).res_comp]
    · have hexJm : IsStalkExact (J.d (m := m + 1) (n := m + 1 + 1) rfl)
          (J.d (m := m + 1 + 1) (n := m + 1 + 1 + 1) rfl) := by
        exact stalkExact_shift J (by omega) rfl
          (jComplex_exact_ne_zero b (m + 1 + 1) (by omega))
      obtain ⟨V₁, hV₁, hxV₁, y₀, hy₀⟩ := hexJm.2 x U hx (Prod.fst p) hy0
      let x₁ : (C.obj (m + 1)).obj V₁ :=
        (C.obj (m + 1)).res hV₁ (Prod.snd p) + (ψMap (m + 1)).app V₁ y₀
      have hdx₁ : (C.d (m := m + 1) (n := m + 1 + 1) rfl).app V₁ x₁ = 0 := by
        dsimp only [x₁]
        have hc := congrFun (congrArg DFunLike.coe
          (congrArg (fun t => t.app V₁) (hψ_comm (m + 1)))) y₀
        rw [sheafHom_comp_app, sheafHom_comp_app] at hc
        have hres0 := congrArg ((C.obj (m + 1 + 1)).res hV₁) hx0
        rw [sres_add, sres_zero] at hres0
        rw [sapp_add, ← hc, hy₀, ← (ψMap (m + 1 + 1)).naturality,
          ← (C.d (m := m + 1) (n := m + 1 + 1) rfl).naturality]
        exact (add_comm _ _).trans hres0
      by_cases hm1 : m = -1
      · subst hm1
        obtain ⟨V₂, hV₂, hxV₂, s, w, hsw⟩ := hα_surj x V₁ hxV₁ x₁ hdx₁
        let as : (J.obj 0).obj V₂ := (alphaJ b).app V₂ (sF.app V₂ s)
        have hψs : ψ₀.app V₂ as = α.app V₂ s := by
          have h1 : ψ₀.app V₂ as = α.app V₂ (tF.app V₂ (sF.app V₂ s)) :=
            (congrFun (congrArg DFunLike.coe
              (congrArg (fun t => t.app V₂) hψ₀)) (sF.app V₂ s)).symm
          have h2 : tF.app V₂ (sF.app V₂ s) = s :=
            congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app V₂) hts)) s
          rw [h1, h2]
        refine ⟨V₂, hV₂.trans hV₁, hxV₂, (-(J.obj 0).res hV₂ y₀ + as, w), Prod.ext ?_ ?_⟩
        · change -((J.d (m := 0) (n := 1) rfl).app V₂ (-(J.obj 0).res hV₂ y₀ + as)) =
            (J.obj 1).res (hV₂.trans hV₁) (Prod.fst p)
          have hda : (J.d (m := 0) (n := 1) rfl).app V₂ as = 0 :=
            congrFun (congrArg DFunLike.coe
              (congrArg (fun t => t.app V₂) (jComplex_alpha_exact b).1)) (sF.app V₂ s)
          rw [sapp_add, hda, add_zero, sapp_neg, neg_neg,
            ← (J.d (m := 0) (n := 1) rfl).naturality, hy₀]
          exact (J.obj 1).res_comp hV₂ hV₁ (Prod.fst p)
        · change ψ₀.app V₂ (-(J.obj 0).res hV₂ y₀ + as) +
            (C.d (m := -1) (n := 0) rfl).app V₂ w =
            (C.obj 0).res (hV₂.trans hV₁) (Prod.snd p)
          let ψ0' : SheafHom (J.obj 0) (C.obj 0) := ψ₀
          change ψ0'.app V₂ (-(J.obj 0).res hV₂ y₀ + as) +
            (C.d (m := -1) (n := 0) rfl).app V₂ w =
            (C.obj 0).res (hV₂.trans hV₁) (Prod.snd p)
          rw [sapp_add ψ0' V₂, sapp_neg ψ0' V₂]
          change -(ψ₀.app V₂ ((J.obj 0).res hV₂ y₀)) + ψ₀.app V₂ as +
            (C.d (m := -1) (n := 0) rfl).app V₂ w =
            (C.obj 0).res (hV₂.trans hV₁) (Prod.snd p)
          rw [add_assoc, hψs, hsw]
          dsimp only [x₁]
          have hrc : (C.obj 0).res hV₂ ((C.obj (-1 + 1)).res hV₁ (Prod.snd p)) =
              (C.obj 0).res (hV₂.trans hV₁) (Prod.snd p) :=
            (C.obj 0).res_comp hV₂ hV₁ (Prod.snd p)
          have hpn : (C.obj 0).res hV₂ ((ψMap (-1 + 1)).app V₁ y₀) =
              ψ₀.app V₂ ((J.obj 0).res hV₂ y₀) :=
            (ψMap 0).naturality hV₂ y₀
          rw [sres_add, hrc, hpn]
          change -(ψ₀.app V₂ _) + (_ + ψ₀.app V₂ _) = _; abel
      · have hexCm : IsStalkExact (C.d (m := m) (n := m + 1) rfl)
            (C.d (m := m + 1) (n := m + 1 + 1) rfl) := by
          exact stalkExact_shift C (by omega) rfl (hexC (m + 1) (by omega))
        obtain ⟨V₂, hV₂, hxV₂, x₀, hx₀⟩ := hexCm.2 x V₁ hxV₁ x₁ hdx₁
        refine ⟨V₂, hV₂.trans hV₁, hxV₂, (-(J.obj (m + 1)).res hV₂ y₀, x₀), Prod.ext ?_ ?_⟩
        · change -((J.d (m := m + 1) (n := m + 1 + 1) rfl).app V₂
              (-(J.obj (m + 1)).res hV₂ y₀)) =
            (J.obj (m + 1 + 1)).res (hV₂.trans hV₁) (Prod.fst p)
          rw [sapp_neg, neg_neg, ← (J.d (m := m + 1) (n := m + 1 + 1) rfl).naturality, hy₀,
            (J.obj (m + 1 + 1)).res_comp]
        · change (ψMap (m + 1)).app V₂ (-(J.obj (m + 1)).res hV₂ y₀) +
            (C.d (m := m) (n := m + 1) rfl).app V₂ x₀ =
            (C.obj (m + 1)).res (hV₂.trans hV₁) (Prod.snd p)
          rw [sapp_neg, hx₀]; dsimp only [x₁]
          rw [sres_add, (C.obj (m + 1)).res_comp, (ψMap (m + 1)).naturality]; abel
  have hK_exact : ∀ n : ℤ,
      IsStalkExact (K.d (sub_add_cancel n 1).symm) (K.d (rfl : n + 1 = n + 1)) := fun n =>
    mkSheafComplex_exact (obj := kObj) (dSucc := kD) (hsq := hkD_sq)
      (m := n - 1) (n := n) (sub_add_cancel n 1).symm (hkD_exact (n - 1))
  obtain ⟨H, hH⟩ := contract_exact_injective K (min (-1) N) hK_zero hK_inj hK_exact
  let H' : ∀ n : ℤ, SheafHom (kObj n) (kObj (n - 1)) := fun n =>
    castSheafHom (sub_add_cancel n 1) rfl (H (n - 1))
  have hH_eq' : ∀ (n : ℤ) (U : Opens WedgeOfCircles) (p : (kObj n).obj U),
      (K.d (sub_add_cancel n 1).symm).app U ((H' n).app U p) +
        (H n).app U ((kD n).app U p) = p := fun n U p =>
    congrFun (congrArg DFunLike.coe (congrArg (fun t => t.app U) (hH n))) p
  have hKd_sub : ∀ (n : ℤ) (U : Opens WedgeOfCircles) (q : (kObj (n - 1)).obj U),
      Prod.fst ((K.d (sub_add_cancel n 1).symm).app U q) =
        -((J.d (by omega : n + 1 = (n - 1 + 1) + 1)).app U (Prod.fst q)) ∧
      Prod.snd ((K.d (sub_add_cancel n 1).symm).app U q) =
        (castSheafHom rfl (sub_add_cancel n 1) (ψMap (n - 1 + 1))).app U (Prod.fst q) +
          (C.d (sub_add_cancel n 1).symm).app U (Prod.snd q) := fun n U q => by
    have hc : ∀ (a : ℤ) (ha : n = a + 1) (q' : (kObj a).obj U),
        Prod.fst ((K.d ha).app U q') = -((J.d (by omega : n + 1 = (a + 1) + 1)).app U q'.1) ∧
        Prod.snd ((K.d ha).app U q') =
          (castSheafHom rfl ha.symm (ψMap (a + 1))).app U q'.1 + (C.d ha).app U q'.2 := by
      rintro _ rfl _; exact ⟨rfl, rfl⟩
    exact hc (n - 1) (sub_add_cancel n 1).symm q
  let φMap : ∀ n : ℤ, SheafHom (C.obj n) (J.obj n) := fun n =>
    castSheafHom rfl (by omega)
      ((prodFst (J.obj (n - 1 + 1)) (C.obj (n - 1))).comp
        ((H' n).comp (prodInr (J.obj (n + 1)) (C.obj n))))
  let hCMap : ∀ n : ℤ, SheafHom (C.obj n) (C.obj (n - 1)) := fun n =>
    (prodSnd (J.obj (n - 1 + 1)) (C.obj (n - 1))).comp
      ((H' n).comp (prodInr (J.obj (n + 1)) (C.obj n)))
  let hJMap : ∀ m : ℤ, SheafHom (J.obj m) (J.obj (m - 1)) := fun m =>
    -(castSheafHom (by omega : m - 1 + 1 = m) (by omega : m - 1 - 1 + 1 = m - 1)
      ((prodFst (J.obj (m - 1 - 1 + 1)) (C.obj (m - 1 - 1))).comp
        ((H' (m - 1)).comp (prodInl (J.obj (m - 1 + 1)) (C.obj (m - 1))))))
  have hH_inr : ∀ (n : ℤ) (U : Opens WedgeOfCircles) (w : (C.obj (n + 1)).obj U),
      Prod.fst ((H n).app U (0, w)) = (φMap (n + 1)).app U w ∧
      Prod.snd ((H n).app U (0, w)) =
        (castSheafHom rfl (by omega : n + 1 - 1 = n) (hCMap (n + 1))).app U w := fun n U w => by
    dsimp only [φMap, hCMap, H']
    have hc : ∀ (a : ℤ) (ha : a = n),
        Prod.fst ((H n).app U (0, w)) =
          (castSheafHom rfl (by omega : a + 1 = n + 1)
            ((prodFst (J.obj (a + 1)) (C.obj a)).comp
              ((castSheafHom (C := K) (by omega : a + 1 = n + 1) rfl (H a)).comp
                (prodInr (J.obj (n + 1 + 1)) (C.obj (n + 1)))))).app U w ∧
        Prod.snd ((H n).app U (0, w)) =
          (castSheafHom rfl ha
            ((prodSnd (J.obj (a + 1)) (C.obj a)).comp
              ((castSheafHom (C := K) (by omega : a + 1 = n + 1) rfl (H a)).comp
                (prodInr (J.obj (n + 1 + 1)) (C.obj (n + 1)))))).app U w := by
      rintro _ rfl; exact ⟨rfl, rfl⟩
    exact hc (n + 1 - 1) (by omega)
  have hH_inl : ∀ (a : ℤ) (U : Opens WedgeOfCircles) (z : (J.obj (a + 1 + 1)).obj U),
      -Prod.fst ((H a).app U (z, 0)) =
        (castSheafHom rfl (by omega : a + 1 + 1 - 1 = a + 1) (hJMap (a + 1 + 1))).app U z :=
    fun a U z => by
      dsimp only [hJMap, H']
      have hc : ∀ (b c : ℤ) (hb : b = a + 1) (hc' : c = a),
          -Prod.fst ((H a).app U (z, 0)) =
            (castSheafHom rfl hb
              (-(castSheafHom (by omega : b + 1 = a + 1 + 1) (by omega : c + 1 = b)
                ((prodFst (J.obj (c + 1)) (C.obj c)).comp
                  ((castSheafHom (C := K) (by omega : c + 1 = b) rfl (H c)).comp
                    (prodInl (J.obj (b + 1)) (C.obj b))))))).app U z := by
        rintro _ _ rfl rfl; rfl
      exact hc (a + 1 + 1 - 1) (a + 1 + 1 - 1 - 1) (by omega) (by omega)
  have hφ_app : ∀ (n : ℤ) (U : Opens WedgeOfCircles) (x : (C.obj n).obj U),
      -(J.d (m := n) (n := n + 1) rfl).app U ((φMap n).app U x) +
        (φMap (n + 1)).app U ((C.d (m := n) (n := n + 1) rfl).app U x) = 0 ∧
      (ψMap n).app U ((φMap n).app U x) +
        (C.d (sub_add_cancel n 1).symm).app U ((hCMap n).app U x) +
        (castSheafHom rfl (by omega : n + 1 - 1 = n) (hCMap (n + 1))).app U
          ((C.d (m := n) (n := n + 1) rfl).app U x) = x := fun n U x => by
    have h := hH_eq' n U (0, x)
    have hf : Prod.fst ((K.d (sub_add_cancel n 1).symm).app U ((H' n).app U (0, x))) +
        Prod.fst ((H n).app U ((kD n).app U (0, x))) = 0 := congrArg Prod.fst h
    have hs : Prod.snd ((K.d (sub_add_cancel n 1).symm).app U ((H' n).app U (0, x))) +
        Prod.snd ((H n).app U ((kD n).app U (0, x))) = x := congrArg Prod.snd h
    have hkn : (kD n).app U (0, x) = (0, (C.d (m := n) (n := n + 1) rfl).app U x) :=
      Prod.ext (by change -((J.d (m := n + 1) (n := n + 1 + 1) rfl).app U 0) = 0
                   rw [sapp_zero, neg_zero])
        (by change (ψMap (n + 1)).app U 0 + _ = _; rw [sapp_zero, zero_add])
    rw [(hKd_sub n U _).1, hkn, (hH_inr n U _).1] at hf
    rw [(hKd_sub n U _).2, hkn, (hH_inr n U _).2] at hs
    refine ⟨?_, ?_⟩
    · have hc1 : (J.d (by omega : n + 1 = (n - 1 + 1) + 1)).app U
          (Prod.fst ((H' n).app U (0, x))) =
          (J.d (m := n) (n := n + 1) rfl).app U ((φMap n).app U x) := by
        have hc : ∀ (a : ℤ) (ha : a = n) (u : SheafHom (C.obj n) (J.obj a)),
            (J.d (by omega : n + 1 = a + 1)).app U (u.app U x) =
              (J.d (m := n) (n := n + 1) rfl).app U ((castSheafHom rfl ha u).app U x) := by
          rintro _ rfl _; rfl
        exact hc (n - 1 + 1) (by omega)
          ((prodFst _ _).comp ((H' n).comp (prodInr (J.obj (n + 1)) (C.obj n))))
      rw [hc1] at hf; exact hf
    · have hc1 : (castSheafHom rfl (sub_add_cancel n 1) (ψMap (n - 1 + 1))).app U
          (Prod.fst ((H' n).app U (0, x))) =
          (ψMap n).app U ((φMap n).app U x) := by
        have hc : ∀ (a : ℤ) (ha : a = n) (u : SheafHom (C.obj n) (J.obj a)),
            (castSheafHom rfl ha (ψMap a)).app U (u.app U x) =
              (ψMap n).app U ((castSheafHom rfl ha u).app U x) := by
          rintro _ rfl _; rfl
        exact hc (n - 1 + 1) (by omega)
          ((prodFst _ _).comp ((H' n).comp (prodInr (J.obj (n + 1)) (C.obj n))))
      rw [hc1] at hs; exact hs
  have hhJ_step : ∀ (a : ℤ) (U : Opens WedgeOfCircles) (y : (J.obj (a + 1)).obj U),
      (J.d (m := a) (n := a + 1) rfl).app U
        ((castSheafHom rfl (by omega : a + 1 - 1 = a) (hJMap (a + 1))).app U y) +
        (castSheafHom rfl (by omega : a + 1 + 1 - 1 = a + 1) (hJMap (a + 1 + 1))).app U
          ((J.d (m := a + 1) (n := a + 1 + 1) rfl).app U y) =
        y - (φMap (a + 1)).app U ((ψMap (a + 1)).app U y) := fun a U y => by
    let dy : (J.obj (a + 1 + 1)).obj U := (J.d (m := a + 1) (n := a + 1 + 1) rfl).app U y
    have hf : Prod.fst ((K.d (sub_add_cancel a 1).symm).app U ((H' a).app U (y, 0))) +
        Prod.fst ((H a).app U ((kD a).app U (y, 0))) = y :=
      congrArg Prod.fst (hH_eq' a U (y, 0))
    have hk : (kD a).app U (y, 0) = (-dy, (ψMap (a + 1)).app U y) :=
      Prod.ext rfl (by change _ + (C.d (m := a) (n := a + 1) rfl).app U 0 = _
                       rw [sapp_zero, add_zero])
    have hsp : (-dy, (ψMap (a + 1)).app U y) = (-dy, 0) + (0, (ψMap (a + 1)).app U y) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have hnp : (-dy, (0 : (C.obj (a + 1)).obj U)) = -(dy, 0) := Prod.ext rfl neg_zero.symm
    let Ha : SheafHom (kObj (a + 1)) (kObj a) := H a
    have hHa_sp : Prod.fst ((H a).app U ((kD a).app U (y, 0))) =
        -Prod.fst ((H a).app U (dy, 0)) +
          Prod.fst ((H a).app U (0, (ψMap (a + 1)).app U y)) := by
      have heq : Ha.app U ((kD a).app U (y, 0)) =
          -(Ha.app U (dy, 0)) + Ha.app U (0, (ψMap (a + 1)).app U y) :=
        (congrArg (Ha.app U) (hk.trans hsp)).trans
          ((sapp_add Ha U (-dy, 0) (0, (ψMap (a + 1)).app U y)).trans
            (congrArg (· + Ha.app U (0, (ψMap (a + 1)).app U y))
              ((congrArg (Ha.app U) hnp).trans (sapp_neg Ha U (dy, 0)))))
      exact congrArg Prod.fst heq
    rw [(hKd_sub a U _).1, hHa_sp] at hf
    have hf2 : -((J.d (by omega : a + 1 = (a - 1 + 1) + 1)).app U
        (Prod.fst ((H' a).app U (y, 0)))) +
        (-Prod.fst ((H a).app U (dy, 0)) +
          Prod.fst ((H a).app U (0, (ψMap (a + 1)).app U y))) = y := hf
    have ht1 : -((J.d (by omega : a + 1 = (a - 1 + 1) + 1)).app U
        (Prod.fst ((H' a).app U (y, 0)))) =
        (J.d (m := a) (n := a + 1) rfl).app U
          ((castSheafHom rfl (by omega : a + 1 - 1 = a) (hJMap (a + 1))).app U y) := by
      have hc : ∀ (b c : ℤ) (hb : b = a) (hc' : c = a - 1),
          -((J.d (by omega : a + 1 = (a - 1 + 1) + 1)).app U
              (Prod.fst ((H' a).app U (y, 0)))) =
            (J.d (m := a) (n := a + 1) rfl).app U
              ((castSheafHom rfl (by omega : b = a)
                (-(castSheafHom (by omega : b + 1 = a + 1) (by omega : c + 1 = b)
                  ((prodFst (J.obj (c + 1)) (C.obj c)).comp
                    ((castSheafHom (C := K) (D := K) rfl (by omega : b - 1 = c) (H' b)).comp
                      (prodInl (J.obj (b + 1)) (C.obj b))))))).app U y) := by
        intro b c hb hc'; subst b; subst c
        have he : ∀ (f : ℤ) (hf' : f = a) (u : SheafHom (J.obj (a + 1)) (J.obj f)),
            -((J.d (by omega : a + 1 = f + 1)).app U (u.app U y)) =
              (J.d (m := a) (n := a + 1) rfl).app U
                ((-(castSheafHom rfl hf' u)).app U y) := by
          intro f hf' u; subst f
          exact (sapp_neg (J.d (m := a) (n := a + 1) rfl) U (u.app U y)).symm
        exact he (a - 1 + 1) (by omega)
          ((prodFst (J.obj (a - 1 + 1)) (C.obj (a - 1))).comp
            ((H' a).comp (prodInl (J.obj (a + 1)) (C.obj a))))
      exact hc (a + 1 - 1) (a + 1 - 1 - 1) (by omega) (by omega)
    rw [ht1, hH_inl a U dy, (hH_inr a U _).1, ← add_assoc] at hf2
    exact eq_sub_of_add_eq hf2
  have hhJ_app : ∀ (m : ℤ) (U : Opens WedgeOfCircles) (y : (J.obj m).obj U),
      (J.d (sub_add_cancel m 1).symm).app U ((hJMap m).app U y) +
        (castSheafHom rfl (by omega : m + 1 - 1 = m) (hJMap (m + 1))).app U
          ((J.d (m := m) (n := m + 1) rfl).app U y) =
        y - (φMap m).app U ((ψMap m).app U y) := fun m U y => by
    have hc : ∀ (a : ℤ) (ha : m = a + 1) (y' : (J.obj m).obj U),
        (J.d ha).app U ((castSheafHom rfl (by omega : m - 1 = a) (hJMap m)).app U y') +
          (castSheafHom rfl (by omega : m + 1 - 1 = m) (hJMap (m + 1))).app U
            ((J.d (m := m) (n := m + 1) rfl).app U y') =
          y' - (φMap m).app U ((ψMap m).app U y') := by
      rintro _ rfl y'; exact hhJ_step _ U y'
    exact hc (m - 1) (sub_add_cancel m 1).symm y
  let φ : SheafDGHom C J 0 := fun k l hkl =>
    castSheafHom rfl (by have := hkl.down; omega) (φMap k)
  let hJ : SheafDGHom J J (-1) := fun k l hkl =>
    castSheafHom rfl (by have := hkl.down; omega) (hJMap k)
  let hC' : SheafDGHom C C (-1) := fun k l hkl =>
    castSheafHom rfl (by have := hkl.down; omega) (hCMap k)
  have hneg1 : ((-1 : ℂ) ^ (-1 : ℤ)) = -1 := by norm_num
  refine ⟨φ, ψ, hJ, hC', ?_, hψ_coc, ?_, ?_⟩
  · refine sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun x => ?_
    rw [sheafDGDiff_apply, zpow_zero, one_smul, sheafHom_sub_app, sheafHom_comp_app,
      sheafHom_comp_app]
    change _ = (0 : (J.obj (k + 1)).obj U)
    have h1 : (J.d (by omega : k + 1 = (k + 0) + 1)).app U ((φ k (k + 0) ⟨rfl⟩).app U x) =
        (J.d (m := k) (n := k + 1) rfl).app U ((φMap k).app U x) := by
      have hc : ∀ (a : ℤ) (ha : k = a),
          (J.d (by omega : k + 1 = a + 1)).app U
            ((castSheafHom rfl ha (φMap k)).app U x) =
          (J.d (m := k) (n := k + 1) rfl).app U ((φMap k).app U x) := by rintro _ rfl; rfl
      exact hc (k + 0) (add_zero k).symm
    rw [h1]; exact sub_eq_zero.mpr (eq_of_neg_add_eq_zero (hφ_app k U x).1)
  · refine sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun y => ?_
    rw [sheafDGDiff_apply, hneg1, sheafHom_sub_app, sheafHom_smul_app, neg_one_smul,
      sub_neg_eq_add, sheafHom_comp_app, sheafHom_comp_app]
    have hc : ∀ (k₀ km : ℤ) (h0 : k₀ = k) (hm : km = k - 1),
        (J.d (by omega : k₀ = km + 1)).app U
            ((castSheafHom rfl (by omega : k - 1 = km) (hJMap k)).app U y) +
          (castSheafHom rfl (by omega : k + 1 - 1 = k₀) (hJMap (k + 1))).app U
            ((J.d (m := k) (n := k + 1) rfl).app U y) =
        ((sheafDGId J - sheafDGComp (add_zero 0).symm φ ψ) k k₀ ⟨by omega⟩).app U y := by
      intro k₀ km hk0 hkm; subst k₀; subst km
      have hr : ((sheafDGId J - sheafDGComp (add_zero 0).symm φ ψ) k k ⟨by omega⟩).app U y =
          y - (φMap k).app U ((ψMap k).app U y) := by
        have hid : (sheafDGId J k k ⟨by omega⟩).app U y = y := rfl
        have hd : ∀ (a : ℤ) (ha : a = k),
            (φ a k ⟨by omega⟩).app U ((ψ k a ⟨by omega⟩).app U y) =
              (φMap k).app U ((ψMap k).app U y) := by intro a ha; subst a; rfl
        exact (sheafHom_sub_app _ _ U y).trans (congrArg₂ (· - ·) hid
          (by rw [sheafDGComp_apply, sheafHom_comp_app]; exact hd (k + 0) (add_zero k)))
      rw [hr]; exact hhJ_app k U y
    exact hc (k + 0) (k + -1) (add_zero k) (by omega)
  · refine sheafDGHom_ext fun k => SheafHom.ext fun U => LinearMap.ext fun x => ?_
    rw [sheafDGDiff_apply, hneg1, sheafHom_sub_app, sheafHom_smul_app, neg_one_smul,
      sub_neg_eq_add, sheafHom_comp_app, sheafHom_comp_app]
    have hc : ∀ (k₀ km : ℤ) (h0 : k₀ = k) (hm : km = k - 1),
        (C.d (by omega : k₀ = km + 1)).app U
            ((castSheafHom rfl (by omega : k - 1 = km) (hCMap k)).app U x) +
          (castSheafHom rfl (by omega : k + 1 - 1 = k₀) (hCMap (k + 1))).app U
            ((C.d (m := k) (n := k + 1) rfl).app U x) =
        ((sheafDGId C - sheafDGComp (add_zero 0).symm ψ φ) k k₀ ⟨by omega⟩).app U x := by
      intro k₀ km hk0 hkm; subst k₀; subst km
      have hr : ((sheafDGId C - sheafDGComp (add_zero 0).symm ψ φ) k k ⟨by omega⟩).app U x =
          x - (ψMap k).app U ((φMap k).app U x) := by
        have hid : (sheafDGId C k k ⟨by omega⟩).app U x = x := rfl
        have hd : ∀ (a : ℤ) (ha : a = k),
            (ψ a k ⟨by omega⟩).app U ((φ k a ⟨by omega⟩).app U x) =
              (ψMap k).app U ((φMap k).app U x) := by intro a ha; subst a; rfl
        exact (sheafHom_sub_app _ _ U x).trans (congrArg₂ (· - ·) hid
          (by rw [sheafDGComp_apply, sheafHom_comp_app]; exact hd (k + 0) (add_zero k)))
      rw [hr]; have h2 := (hφ_app k U x).2; rw [add_assoc] at h2; exact eq_sub_of_add_eq' h2
    exact hc (k + 0) (k + -1) (add_zero k) (by omega)

private def dgComp0L {C D E : SheafCochainComplex WedgeOfCircles} {n : ℤ}
    (g : SheafDGHom D E 0) (f : SheafDGHom C D n) : SheafDGHom C E n :=
  sheafDGComp (zero_add n).symm g f

private def dgComp0R {C D E : SheafCochainComplex WedgeOfCircles} {n : ℤ}
    (g : SheafDGHom D E n) (f : SheafDGHom C D 0) : SheafDGHom C E n :=
  sheafDGComp (add_zero n).symm g f

private theorem dgDiff_comp0L {C D E : SheafCochainComplex WedgeOfCircles} {m n : ℤ}
    (hmn : n = m + 1) (g : SheafDGHom D E 0) (hg : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g = 0)
    (f : SheafDGHom C D m) :
    sheafDGDiff hmn (dgComp0L g f) = dgComp0L g (sheafDGDiff hmn f) := by
  dsimp only [dgComp0L]
  rw [sheafDG_d_comp (zero_add m).symm (rfl : (1 : ℤ) = 0 + 1) hmn hmn
      (by omega) (zero_add n).symm,
    hg, map_zero, LinearMap.zero_apply, zero_add, zpow_zero, one_smul]

private theorem dgDiff_comp0R {C D E : SheafCochainComplex WedgeOfCircles} {m n : ℤ}
    (hmn : n = m + 1) (g : SheafDGHom D E m) (f : SheafDGHom C D 0)
    (hf : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f = 0) :
    sheafDGDiff hmn (dgComp0R g f) = dgComp0R (sheafDGDiff hmn g) f := by
  dsimp only [dgComp0R]
  rw [sheafDG_d_comp (add_zero m).symm hmn (rfl : (1 : ℤ) = 0 + 1) hmn
      (add_zero n).symm (by omega),
    hf, map_zero, smul_zero, add_zero]

private theorem homotopy_sandwich_cob {C₁ J₁ C₂ J₂ : SheafCochainComplex WedgeOfCircles}
    {φ₁ : SheafDGHom C₁ J₁ 0} {ψ₁ : SheafDGHom J₁ C₁ 0} {h₁ : SheafDGHom C₁ C₁ (-1)}
    {φ₂ : SheafDGHom C₂ J₂ 0} {ψ₂ : SheafDGHom J₂ C₂ 0} {h₂ : SheafDGHom C₂ C₂ (-1)}
    (hh₁ : sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) h₁ =
      sheafDGId C₁ - sheafDGComp (add_zero 0).symm ψ₁ φ₁)
    (hh₂ : sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) h₂ =
      sheafDGId C₂ - sheafDGComp (add_zero 0).symm ψ₂ φ₂)
    {n : ℤ} (f : SheafDGHom C₁ C₂ n) (hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0) :
    ∃ k : SheafDGHom C₁ C₂ (n - 1),
      sheafDGDiff (sub_add_cancel n 1).symm k =
        f - dgComp0R (dgComp0L ψ₂ (dgComp0R (dgComp0L φ₂ f) ψ₁)) φ₁ := by
  let p₂ := sheafDGComp (add_zero 0).symm ψ₂ φ₂
  let p₁ := sheafDGComp (add_zero 0).symm ψ₁ φ₁
  let k₁ : SheafDGHom C₁ C₂ (n - 1) := sheafDGComp (by omega) h₂ f
  have hk₁ : sheafDGDiff (sub_add_cancel n 1).symm k₁ = f - dgComp0L p₂ f := by
    dsimp only [k₁]
    rw [sheafDG_d_comp (by omega) (rfl : (0 : ℤ) = -1 + 1) (rfl : n + 1 = n + 1)
      (sub_add_cancel n 1).symm (zero_add n).symm (by omega),
      hf, map_zero, smul_zero, add_zero, hh₂, map_sub, LinearMap.sub_apply, sheafDG_id_comp]
    rfl
  let f' : SheafDGHom C₁ C₂ n := dgComp0L p₂ f
  have hp₂ : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) p₂ = 0 := by
    have h0 : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) (sheafDGId C₂ - p₂) = 0 := by
      rw [← hh₂, sheafDG_d_sq]
    rw [map_sub, sheafDG_d_id, zero_sub, neg_eq_zero] at h0
    exact h0
  have hf' : sheafDGDiff (rfl : n + 1 = n + 1) f' = 0 := by
    dsimp only [f']; rw [dgDiff_comp0L rfl p₂ hp₂ f, hf]; exact map_zero _
  let k₂ : SheafDGHom C₁ C₂ (n - 1) := ((-1 : ℂ) ^ n) • sheafDGComp (by omega) f' h₁
  have hk₂ : sheafDGDiff (sub_add_cancel n 1).symm k₂ = f' - dgComp0R f' p₁ := by
    dsimp only [k₂]
    rw [map_smul, sheafDG_d_comp (by omega) (rfl : n + 1 = n + 1) (rfl : (0 : ℤ) = -1 + 1)
      (sub_add_cancel n 1).symm (by omega) (add_zero n).symm,
      hf', map_zero, LinearMap.zero_apply, zero_add, smul_smul, neg_one_zpow_mul_self, one_smul,
      hh₁, map_sub, sheafDG_comp_id]
    rfl
  have hassoc : dgComp0R f' p₁ = dgComp0R (dgComp0L ψ₂ (dgComp0R (dgComp0L φ₂ f) ψ₁)) φ₁ := by
    dsimp only [f', p₁, p₂, dgComp0L, dgComp0R]
    have ha1 := (sheafDG_comp_assoc (add_zero 0).symm (zero_add n).symm
      (zero_add n).symm (zero_add n).symm ψ₂ φ₂ f).symm
    rw [ha1]
    have ha2 := sheafDG_comp_assoc (add_zero n).symm (add_zero 0).symm
      (add_zero n).symm (add_zero n).symm
      (sheafDGComp (zero_add n).symm ψ₂ (sheafDGComp (zero_add n).symm φ₂ f)) ψ₁ φ₁
    refine ha2.trans (congrArg (fun t => sheafDGComp (add_zero n).symm t φ₁) ?_)
    exact (sheafDG_comp_assoc (zero_add n).symm (add_zero n).symm
      (zero_add n).symm (add_zero n).symm ψ₂ (sheafDGComp (zero_add n).symm φ₂ f) ψ₁).symm
  exact ⟨k₁ + k₂, by rw [map_add, hk₁, hk₂, ← hassoc]; abel⟩

private def modelValid (a b : Bool) (n : ℤ) (c : ℂ) : Prop :=
  (n = 0 ∧ a = b) ∨ n = 1 ∨ c = 0

private def modelSub (a b : Bool) (n : ℤ) : Submodule ℂ ℂ where
  carrier := { c | modelValid a b n c }
  zero_mem' := Or.inr (Or.inr rfl)
  add_mem' {x _} hx hy := by
    rcases hx with h | h | hx0
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hx0, zero_add]; exact hy
  smul_mem' r {x} hx := by
    rcases hx with h | h | hx0
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hx0, smul_zero]; exact Or.inr (Or.inr rfl)

private def modelMul (a b c : Bool) (p q : ℤ) (g f : ℂ) : ℂ :=
  if p = 0 ∧ b = c then g * f else if q = 0 ∧ a = b then g * f else 0

private theorem modelMul_eq (a b c : Bool) (p q : ℤ) (g f : ℂ) :
    modelMul a b c p q g f =
      if (p = 0 ∧ b = c) ∨ (q = 0 ∧ a = b) then g * f else 0 := by
  dsimp only [modelMul]
  by_cases hp : p = 0 ∧ b = c
  · rw [if_pos hp, if_pos (Or.inl hp)]
  · rw [if_neg hp]
    by_cases hq : q = 0 ∧ a = b
    · rw [if_pos hq, if_pos (Or.inr hq)]
    · rw [if_neg hq, if_neg (fun h => h.elim hp hq)]

private theorem modelMul_zero_left (a b c : Bool) (p q : ℤ) (f : ℂ) :
    modelMul a b c p q 0 f = 0 := by
  rw [modelMul_eq, zero_mul, ite_self]

private theorem modelMul_zero_right (a b c : Bool) (p q : ℤ) (g : ℂ) :
    modelMul a b c p q g 0 = 0 := by
  rw [modelMul_eq, mul_zero, ite_self]

private noncomputable def modelH : DGCategory where
  Obj := ULift.{1} Bool
  Hom a b n := modelSub a.down b.down n
  d _ := 0
  d_sq _ _ _ := rfl
  id _ := ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  d_id _ := rfl
  comp {a b c p q r} hr :=
    { toFun := fun g =>
        { toFun := fun f =>
            ⟨modelMul a.down b.down c.down p q g.1 f.1, by
              rw [modelMul_eq]
              by_cases h : (p = 0 ∧ b.down = c.down) ∨ (q = 0 ∧ a.down = b.down)
              · rw [if_pos h]
                rcases h with ⟨hp0, hbc⟩ | ⟨hq0, hab⟩
                · rcases f.2 with ⟨hq, hab'⟩ | hq1 | hf0
                  · exact Or.inl ⟨by omega, hab'.trans hbc⟩
                  · exact Or.inr (Or.inl (by omega))
                  · rw [hf0, mul_zero]; exact Or.inr (Or.inr rfl)
                · rcases g.2 with ⟨hp, hbc'⟩ | hp1 | hg0
                  · exact Or.inl ⟨by omega, hab.trans hbc'⟩
                  · exact Or.inr (Or.inl (by omega))
                  · rw [hg0, zero_mul]; exact Or.inr (Or.inr rfl)
              · rw [if_neg h]; exact Or.inr (Or.inr rfl)⟩
          map_add' := fun f₁ f₂ => Subtype.ext (by
            change modelMul _ _ _ p q g.1 (f₁.1 + f₂.1) =
              modelMul _ _ _ p q g.1 f₁.1 + modelMul _ _ _ p q g.1 f₂.1
            simp only [modelMul_eq]
            by_cases h : (p = 0 ∧ b.down = c.down) ∨ (q = 0 ∧ a.down = b.down)
            · rw [if_pos h, if_pos h, if_pos h]; exact mul_add g.1 f₁.1 f₂.1
            · rw [if_neg h, if_neg h, if_neg h, add_zero])
          map_smul' := fun s f => Subtype.ext (by
            change modelMul _ _ _ p q g.1 (s • f.1) = s • modelMul _ _ _ p q g.1 f.1
            simp only [modelMul_eq]
            by_cases h : (p = 0 ∧ b.down = c.down) ∨ (q = 0 ∧ a.down = b.down)
            · rw [if_pos h, if_pos h]; exact mul_smul_comm s g.1 f.1
            · rw [if_neg h, if_neg h, smul_zero]) }
      map_add' := fun g₁ g₂ => LinearMap.ext fun f => Subtype.ext (by
        change modelMul _ _ _ p q (g₁.1 + g₂.1) f.1 =
          modelMul _ _ _ p q g₁.1 f.1 + modelMul _ _ _ p q g₂.1 f.1
        simp only [modelMul_eq]
        by_cases h : (p = 0 ∧ b.down = c.down) ∨ (q = 0 ∧ a.down = b.down)
        · rw [if_pos h, if_pos h, if_pos h]; exact add_mul g₁.1 g₂.1 f.1
        · rw [if_neg h, if_neg h, if_neg h, add_zero])
      map_smul' := fun s g => LinearMap.ext fun f => Subtype.ext (by
        change modelMul _ _ _ p q (s • g.1) f.1 = s • modelMul _ _ _ p q g.1 f.1
        simp only [modelMul_eq]
        by_cases h : (p = 0 ∧ b.down = c.down) ∨ (q = 0 ∧ a.down = b.down)
        · rw [if_pos h, if_pos h]; exact smul_mul_assoc s g.1 f.1
        · rw [if_neg h, if_neg h, smul_zero]) }
  id_comp f := Subtype.ext (by
    change modelMul _ _ _ 0 _ 1 f.1 = f.1
    rw [modelMul_eq, if_pos (Or.inl ⟨rfl, rfl⟩), one_mul])
  comp_id g := Subtype.ext (by
    change modelMul _ _ _ _ 0 g.1 1 = g.1
    rw [modelMul_eq, if_pos (Or.inr ⟨rfl, rfl⟩), mul_one])
  comp_assoc {w x y z p q s pq qs _} hpq hqs _ _ h g f := Subtype.ext (by
    rcases h with ⟨h1, _⟩; rcases g with ⟨g1, _⟩; rcases f with ⟨f1, _⟩
    change modelMul w.down x.down z.down pq s (modelMul x.down y.down z.down p q h1 g1) f1 =
      modelMul w.down y.down z.down p qs h1 (modelMul w.down x.down y.down q s g1 f1)
    simp only [modelMul_eq]
    by_cases hp : p = 0 ∧ y.down = z.down
    · rcases hp with ⟨rfl, hyz⟩
      have hpq' : pq = q := by omega
      rw [hpq']
      have hr0 : (if ((0 : ℤ) = 0 ∧ y.down = z.down) ∨ (qs = 0 ∧ w.down = y.down) then
          h1 * (if (q = 0 ∧ x.down = y.down) ∨ (s = 0 ∧ w.down = x.down) then g1 * f1 else 0)
          else 0) =
          h1 * (if (q = 0 ∧ x.down = y.down) ∨ (s = 0 ∧ w.down = x.down) then g1 * f1 else 0) :=
        if_pos (Or.inl ⟨rfl, hyz⟩)
      refine Eq.trans ?_ hr0.symm
      have hl0 : (if ((0 : ℤ) = 0 ∧ y.down = z.down) ∨ (q = 0 ∧ x.down = y.down)
          then h1 * g1 else 0) = h1 * g1 := if_pos (Or.inl ⟨rfl, hyz⟩)
      by_cases h2 : (q = 0 ∧ x.down = y.down) ∨ (s = 0 ∧ w.down = x.down)
      · have h2' : (q = 0 ∧ x.down = z.down) ∨ (s = 0 ∧ w.down = x.down) := hyz ▸ h2
        exact (if_pos h2').trans ((congrArg (· * f1) hl0).trans
          ((mul_assoc h1 g1 f1).trans (congrArg (h1 * ·) (if_pos h2).symm)))
      · have h2' : ¬((q = 0 ∧ x.down = z.down) ∨ (s = 0 ∧ w.down = x.down)) := hyz ▸ h2
        exact (if_neg h2').trans ((mul_zero h1).symm.trans
          (congrArg (h1 * ·) (if_neg h2).symm))
    · by_cases hs : s = 0 ∧ w.down = x.down
      · rcases hs with ⟨rfl, hwx⟩
        have hqs' : qs = q := by omega
        rw [hqs']
        refine (if_pos (Or.inr ⟨rfl, hwx⟩)).trans ?_
        by_cases h2 : (p = 0 ∧ y.down = z.down) ∨ (q = 0 ∧ x.down = y.down)
        · have h2' : (p = 0 ∧ y.down = z.down) ∨ (q = 0 ∧ w.down = y.down) := hwx.symm ▸ h2
          refine ((congrArg (· * f1) (if_pos h2)).trans ?_).trans (if_pos h2').symm
          exact (mul_assoc h1 g1 f1).trans (congrArg (h1 * ·) (if_pos (Or.inr ⟨rfl, hwx⟩)).symm)
        · have h2' : ¬((p = 0 ∧ y.down = z.down) ∨ (q = 0 ∧ w.down = y.down)) := hwx.symm ▸ h2
          exact ((congrArg (· * f1) (if_neg h2)).trans (zero_mul f1)).trans (if_neg h2').symm
      · by_cases hq : q = 0 ∧ x.down = y.down
        · rcases hq with ⟨rfl, hxy⟩; rw [hxy] at hs ⊢
          have hpq' : pq = p := by omega
          have hqs' : qs = s := by omega
          subst hpq'; subst hqs'
          rw [if_neg (fun c => c.elim hp hs), if_neg (fun c => c.elim hp hs)]
        · have hL : (if (p = 0 ∧ y.down = z.down) ∨ (q = 0 ∧ x.down = y.down) then
              h1 * g1 else 0) = 0 := if_neg (fun c => c.elim hp hq)
          have hR : (if (q = 0 ∧ x.down = y.down) ∨ (s = 0 ∧ w.down = x.down) then
              g1 * f1 else 0) = 0 := if_neg (fun c => c.elim hq hs)
          rw [hL, hR, zero_mul, mul_zero, ite_self, ite_self])
  d_comp _ _ _ _ _ _ _ _ := Subtype.ext (by
    change (0 : ℂ) = modelMul _ _ _ _ _ 0 _ + _ • modelMul _ _ _ _ _ _ 0
    rw [modelMul_zero_left, modelMul_zero_right, smul_zero, add_zero])

/-- General criterion: if `H` has zero differentials and `Phi : DGFunctor H A` is bijective on
objects and a quasi-isomorphism on all Hom complexes, then `A` is formal with cohomology `H`. -/
private theorem isFormal_of_strict_dgFunctor {H A : DGCategory}
    (hd : ∀ (X Y : H.Obj) {m n : ℤ} (h : n = m + 1),
      (H.d h : H.Hom X Y m →ₗ[ℂ] H.Hom X Y n) = 0)
    (Phi : DGFunctor H A) (hObj : Function.Bijective Phi.obj)
    (hHom : ∀ (X Y : H.Obj) (n : ℤ), Function.Bijective (Phi.mapCohomology X Y n)) :
    IsFormalDGCategory A := by
  let e : A.Obj ≃ H.Obj := (Equiv.ofBijective Phi.obj hObj).symm
  have hPhi_e : ∀ X : A.Obj, Phi.obj (e X) = X := fun X =>
    (Equiv.ofBijective Phi.obj hObj).apply_symm_apply X
  have hQE : IsQuasiEquivalence Phi := ⟨hHom, fun Z => by
    refine ⟨e Z, ?_⟩
    generalize heZ : e Z = a
    have hpa : Phi.obj a = Z := by rw [← heZ]; exact hPhi_e Z
    subst hpa
    let idA : dgCocycles A (Phi.obj a) (Phi.obj a) 0 :=
      ⟨A.id (Phi.obj a), LinearMap.mem_ker.mpr (A.d_id (Phi.obj a))⟩
    have hcomp : A.comp (add_zero 0).symm idA.1 idA.1 = A.id (Phi.obj a) :=
      A.id_comp (A.id (Phi.obj a))
    have hmem : A.comp (add_zero 0).symm idA.1 idA.1 ∈
        dgCocycles A (Phi.obj a) (Phi.obj a) 0 := by rw [hcomp]; exact idA.2
    exact ⟨idA, idA, hmem, hmem,
      congrArg toCohomology (Subtype.ext hcomp), congrArg toCohomology (Subtype.ext hcomp)⟩⟩
  let qH : ∀ (a b : H.Obj) (n : ℤ), H.Hom a b n →ₗ[ℂ] DGCohomology A (Phi.obj a) (Phi.obj b) n :=
    fun a b n => (Phi.mapCohomology a b n).comp
      (toCohomology.comp
        ({ toFun := fun u => ⟨u, LinearMap.mem_ker.mpr (by rw [hd]; rfl)⟩
           map_add' := fun _ _ => Subtype.ext rfl
           map_smul' := fun _ _ => Subtype.ext rfl } :
          H.Hom a b n →ₗ[ℂ] dgCocycles H a b n))
  have hqH_bij : ∀ (a b : H.Obj) (n : ℤ), Function.Bijective (qH a b n) := fun a b n =>
    (hHom a b n).comp ⟨fun u v huv => by
    · let hu : u ∈ dgCocycles H a b n := LinearMap.mem_ker.mpr (by rw [hd]; rfl)
      let hv : v ∈ dgCocycles H a b n := LinearMap.mem_ker.mpr (by rw [hd]; rfl)
      have h0 : toCohomology ((⟨u, hu⟩ : dgCocycles H a b n) - ⟨v, hv⟩) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr huv
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero (dgCoboundaries H a b n)).mp h0
      have hw0 : u - v = 0 := by
        have hw' : (H.d (sub_add_cancel n 1).symm) w = u - v := hw
        rw [hd, LinearMap.zero_apply] at hw'; exact hw'.symm
      exact sub_eq_zero.mp hw0,
    fun z => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨u.1, congrArg toCohomology (Subtype.ext rfl)⟩⟩
  let eqv : ∀ (a b : H.Obj) (n : ℤ),
      DGCohomology A (Phi.obj a) (Phi.obj b) n ≃ₗ[ℂ] H.Hom a b n :=
    fun a b n => (LinearEquiv.ofBijective (qH a b n) (hqH_bij a b n)).symm
  let castCoh : ∀ {X₁ X₂ Y₁ Y₂ : A.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (n : ℤ),
      DGCohomology A X₁ Y₁ n ≃ₗ[ℂ] DGCohomology A X₂ Y₂ n :=
    fun hX hY _ => by subst hX; subst hY; exact LinearEquiv.refl ℂ _
  let ψ : ∀ (X Y : A.Obj) (n : ℤ), DGCohomology A X Y n ≃ₗ[ℂ] H.Hom (e X) (e Y) n :=
    fun X Y n => (castCoh (hPhi_e X).symm (hPhi_e Y).symm n).trans (eqv (e X) (e Y) n)
  have hcomp_cob : ∀ (X Y Z : A.Obj) {p q r : ℤ} (hr : r = p + q)
      (g₁ g₂ : dgCocycles A Y Z p) (f₁ f₂ : dgCocycles A X Y q)
      (hg : toCohomology g₁ = toCohomology g₂) (hf : toCohomology f₁ = toCohomology f₂)
      (h1 : A.comp hr g₁.1 f₁.1 ∈ dgCocycles A X Z r)
      (h2 : A.comp hr g₂.1 f₂.1 ∈ dgCocycles A X Z r),
      toCohomology ⟨A.comp hr g₁.1 f₁.1, h1⟩ = toCohomology ⟨A.comp hr g₂.1 f₂.1, h2⟩ := by
    intro X Y Z p q r hr g₁ g₂ f₁ f₂ hg hf h1 h2
    have hg0 : toCohomology (g₁ - g₂) = 0 := by rw [map_sub, hg, sub_self]
    have hf0 : toCohomology (f₁ - f₂) = 0 := by rw [map_sub, hf, sub_self]
    obtain ⟨wg, hwg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hg0
    obtain ⟨wf, hwf⟩ := (Submodule.Quotient.mk_eq_zero _).mp hf0
    refine sub_eq_zero.mp ?_
    rw [← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    refine ⟨A.comp (by omega) wg f₁.1 + ((-1 : ℂ) ^ p) • A.comp (by omega) g₂.1 wf, ?_⟩
    have hd1 := A.d_comp (sub_add_cancel p 1).symm (rfl : q + 1 = q + 1)
      (by omega : r - 1 = (p - 1) + q) (sub_add_cancel r 1).symm hr (by omega) wg f₁.1
    have hd2 := A.d_comp (rfl : p + 1 = p + 1) (sub_add_cancel q 1).symm
      (by omega : r - 1 = p + (q - 1)) (sub_add_cancel r 1).symm (by omega) hr g₂.1 wf
    rw [map_add, map_smul, hd1, hd2, LinearMap.mem_ker.mp f₁.2, LinearMap.mem_ker.mp g₂.2,
      map_zero, smul_zero, add_zero, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      neg_one_zpow_mul_self, one_smul, hwg, hwf]
    change A.comp hr (g₁.1 - g₂.1) f₁.1 + A.comp hr g₂.1 (f₁.1 - f₂.1) =
      A.comp hr g₁.1 f₁.1 - A.comp hr g₂.1 f₂.1
    rw [map_sub, LinearMap.sub_apply, map_sub]; abel
  have hψ_spec : ∀ (X Y : A.Obj) (n : ℤ) (z : DGCohomology A X Y n)
      (u : H.Hom (e X) (e Y) n),
      ψ X Y n z = u ↔
        qH (e X) (e Y) n u = castCoh (hPhi_e X).symm (hPhi_e Y).symm n z :=
    fun X Y n z u => by
      let L := LinearEquiv.ofBijective (qH (e X) (e Y) n) (hqH_bij (e X) (e Y) n)
      change L.symm (castCoh (hPhi_e X).symm (hPhi_e Y).symm n z) = u ↔
        L u = castCoh (hPhi_e X).symm (hPhi_e Y).symm n z
      exact ⟨fun h => by rw [← h]; exact L.apply_symm_apply _,
        fun h => by rw [← h]; exact L.symm_apply_apply _⟩
  have hCoh : IsCohomologyDGCategory A H := by
    refine ⟨hd, e, ψ, fun X => ?_, fun X Y Z {p q r} hr g f hgf => ?_⟩
    · rw [hψ_spec]
      rw [show qH (e X) (e X) 0 (H.id (e X)) =
        toCohomology ⟨A.id (Phi.obj (e X)), LinearMap.mem_ker.mpr (A.d_id (Phi.obj (e X)))⟩ from
        congrArg toCohomology (Subtype.ext (Phi.map_id (e X)))]
      have hc : ∀ (Y : A.Obj) (hY : X = Y),
          toCohomology ⟨A.id Y, LinearMap.mem_ker.mpr (A.d_id Y)⟩ =
            castCoh hY hY 0 (toCohomology ⟨A.id X, LinearMap.mem_ker.mpr (A.d_id X)⟩) := by
        rintro _ rfl; rfl
      exact hc (Phi.obj (e X)) (hPhi_e X).symm
    · set a := e X; set b := e Y; set c := e Z
      set ug := ψ Y Z p (toCohomology g)
      set uf := ψ X Y q (toCohomology f)
      have hug : qH b c p ug = castCoh (hPhi_e Y).symm (hPhi_e Z).symm p (toCohomology g) :=
        (hψ_spec Y Z p (toCohomology g) ug).mp rfl
      have huf : qH a b q uf = castCoh (hPhi_e X).symm (hPhi_e Y).symm q (toCohomology f) :=
        (hψ_spec X Y q (toCohomology f) uf).mp rfl
      symm; rw [hψ_spec]
      have hstep : ∀ (X' Y' Z' : A.Obj) (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
          (pg : dgCocycles A Y' Z' p) (pf : dgCocycles A X' Y' q),
          toCohomology pg = castCoh hY hZ p (toCohomology g) →
          toCohomology pf = castCoh hX hY q (toCohomology f) →
          ∀ hpgf : A.comp hr pg.1 pf.1 ∈ dgCocycles A X' Z' r,
          toCohomology ⟨A.comp hr pg.1 pf.1, hpgf⟩ =
            castCoh hX hZ r (toCohomology ⟨A.comp hr g.1 f.1, hgf⟩) := by
        rintro _ _ _ rfl rfl rfl pg pf hpg hpf hpgf
        exact hcomp_cob _ _ _ hr pg g pf f hpg hpf hpgf hgf
      have hPug : Phi.map p ug ∈ dgCocycles A (Phi.obj b) (Phi.obj c) p :=
        LinearMap.mem_ker.mpr (by rw [← Phi.map_d, hd, LinearMap.zero_apply, map_zero])
      have hPuf : Phi.map q uf ∈ dgCocycles A (Phi.obj a) (Phi.obj b) q :=
        LinearMap.mem_ker.mpr (by rw [← Phi.map_d, hd, LinearMap.zero_apply, map_zero])
      have hPcomp : A.comp hr (Phi.map p ug) (Phi.map q uf) ∈
          dgCocycles A (Phi.obj a) (Phi.obj c) r :=
        LinearMap.mem_ker.mpr
          (by rw [← Phi.map_comp, ← Phi.map_d, hd, LinearMap.zero_apply, map_zero])
      rw [show qH a c r (H.comp hr ug uf) =
        toCohomology ⟨A.comp hr (Phi.map p ug) (Phi.map q uf), hPcomp⟩ from
        congrArg toCohomology (Subtype.ext (Phi.map_comp hr ug uf))]
      exact hstep _ _ _ (hPhi_e X).symm (hPhi_e Y).symm (hPhi_e Z).symm
        ⟨Phi.map p ug, hPug⟩ ⟨Phi.map q uf, hPuf⟩ hug huf hPcomp
  exact ⟨H, hCoh, DGQuasiEquivalent.symm (DGQuasiEquivalent.of_functor Phi hQE)⟩

private theorem formality_of_pair (D : DGCategory)
    (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
      IsConstructibleInjectiveComplex wedgeStratification C })
    (F₁ F₂ : ComplexSheaf WedgeOfCircles) (X₁ X₂ : D.Obj)
    (hD : IsConstructibleSheafDGCategory D e)
    (hF₁ : IsConstantSheafOn F₁ circle1) (hF₂ : IsConstantSheafOn F₂ circle2)
    (hRep₁ : RepresentsInDegreeZero F₁ (e X₁).1)
    (hRep₂ : RepresentsInDegreeZero F₂ (e X₂).1) :
    IsFormalDGCategory (fullDGSubcategory D ({X₁, X₂} : Set D.Obj)) := by
  rcases hD with ⟨θ, hθ_d, hθ_id, hθ_comp⟩
  let S : Set D.Obj := {X₁, X₂}
  let A : DGCategory := fullDGSubcategory D S
  let pSub : Bool → ↥S := fun a =>
    Bool.casesOn a ⟨X₁, Set.mem_insert X₁ {X₂}⟩ ⟨X₂, Set.mem_insert_of_mem X₁ rfl⟩
  let pObj : ULift.{1} Bool → A.Obj := fun a => pSub a.down
  let C : Bool → SheafCochainComplex WedgeOfCircles := fun a => (e (pSub a).1).1
  have hComp : ∀ a : Bool,
      ∃ (φ : SheafDGHom (C a) (JComplex a) 0) (ψ : SheafDGHom (JComplex a) (C a) 0)
        (hJ : SheafDGHom (JComplex a) (JComplex a) (-1)) (hC' : SheafDGHom (C a) (C a) (-1)),
        sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) φ = 0 ∧
        sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) ψ = 0 ∧
        sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) hJ =
          sheafDGId (JComplex a) - sheafDGComp (add_zero 0).symm φ ψ ∧
        sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) hC' =
          sheafDGId (C a) - sheafDGComp (add_zero 0).symm ψ φ := fun a => by
    cases a
    · exact comparison_homotopyEquiv false F₁ hF₁ (e X₁).1 (e X₁).2 hRep₁
    · exact comparison_homotopyEquiv true F₂ hF₂ (e X₂).1 (e X₂).2 hRep₂
  choose φ ψ hJ hC' hφ hψ hhJ hhC using hComp
  let toJ (a b : Bool) (n : ℤ) (f : SheafDGHom (C a) (C b) n) :
      SheafDGHom (JComplex a) (JComplex b) n := dgComp0R (dgComp0L (φ b) f) (ψ a)
  let fromJ (a b : Bool) (n : ℤ) (g : SheafDGHom (JComplex a) (JComplex b) n) :
      SheafDGHom (C a) (C b) n := dgComp0R (dgComp0L (ψ b) g) (φ a)
  have htoJ_d : ∀ (a b : Bool) {m n : ℤ} (h : n = m + 1) (f : SheafDGHom (C a) (C b) m),
      sheafDGDiff h (toJ a b m f) = toJ a b n (sheafDGDiff h f) := fun a b {_ _} h f =>
    (dgDiff_comp0R h _ (ψ a) (hψ a)).trans
      (congrArg (fun t => dgComp0R t (ψ a)) (dgDiff_comp0L h (φ b) (hφ b) f))
  have hfromJ_d : ∀ (a b : Bool) {m n : ℤ} (h : n = m + 1)
      (g : SheafDGHom (JComplex a) (JComplex b) m),
      sheafDGDiff h (fromJ a b m g) = fromJ a b n (sheafDGDiff h g) := fun a b {_ _} h g =>
    (dgDiff_comp0R h _ (φ a) (hφ a)).trans
      (congrArg (fun t => dgComp0R t (φ a)) (dgDiff_comp0L h (ψ b) (hψ b) g))
  have htoJ_zero : ∀ a b n, toJ a b n 0 = 0 := fun a b n => by
    dsimp only [toJ, dgComp0L, dgComp0R]; rw [map_zero, map_zero, LinearMap.zero_apply]
  have hfromJ_zero : ∀ a b n, fromJ a b n 0 = 0 := fun a b n => by
    dsimp only [fromJ, dgComp0L, dgComp0R]; rw [map_zero, map_zero, LinearMap.zero_apply]
  have htoJ_smul : ∀ a b n (c : ℂ) f, toJ a b n (c • f) = c • toJ a b n f := fun _ _ _ _ _ => by
    dsimp only [toJ, dgComp0L, dgComp0R]; rw [map_smul, map_smul, LinearMap.smul_apply]
  have hfromJ_add : ∀ a b n g₁ g₂,
      fromJ a b n (g₁ + g₂) = fromJ a b n g₁ + fromJ a b n g₂ := fun _ _ _ _ _ => by
    dsimp only [fromJ, dgComp0L, dgComp0R]; rw [map_add, map_add, LinearMap.add_apply]
  have hfromJ_smul : ∀ a b n (c : ℂ) g,
      fromJ a b n (c • g) = c • fromJ a b n g := fun _ _ _ _ _ => by
    dsimp only [fromJ, dgComp0L, dgComp0R]; rw [map_smul, map_smul, LinearMap.smul_apply]
  let FHom (a b : Bool) : SheafDGHom (C a) (C b) 1 := fromJ a b 1 (EHom a b)
  have hFHom_coc : ∀ a b, sheafDGDiff (rfl : (2 : ℤ) = 1 + 1) (FHom a b) = 0 := fun a b => by
    dsimp only [FHom]; rw [hfromJ_d, EHom_cocycle, hfromJ_zero]
  have hFHom_supp : ∀ (a b : Bool) (k l : ℤ) (hkl : PLift (l = k + 1)),
      k ≠ 0 → FHom a b k l hkl = 0 := fun a b k l hkl hk => by
    have hl : l = k + 1 := hkl.down; subst hl
    dsimp only [FHom, fromJ, dgComp0L, dgComp0R]
    rw [sheafDGComp_apply, sheafDGComp_apply]
    have hc : ∀ (k₀ : ℤ) (hk0 : k₀ = k),
        ((ψ b (k₀ + 1) (k + 1) ⟨by omega⟩).comp (EHom a b k₀ (k₀ + 1) ⟨rfl⟩)).comp
          (φ a k k₀ ⟨by omega⟩) = 0 := by
      intro k₀ hk0; subst k₀
      have hE : EHom a b k (k + 1) ⟨rfl⟩ = 0 := singleDGHom_of_ne 0 1 1 _ hk _
      rw [hE]
      exact SheafHom.ext fun _ => LinearMap.ext fun _ => by
        rw [sheafHom_comp_app, sheafHom_comp_app, sheafHom_zero_app, sapp_zero]; rfl
    exact hc (k + 0) (add_zero k)
  have hFHom_comp : ∀ a b c : Bool,
      sheafDGComp (rfl : (2 : ℤ) = 1 + 1) (FHom b c) (FHom a b) = 0 := fun a b c =>
    sheafDGHom_ext fun k => by
      rw [sheafDGComp_apply]
      by_cases hk : k = 0
      · subst hk; rw [hFHom_supp b c (0 + 1) (0 + 2) ⟨rfl⟩ (by omega)]; rfl
      · rw [hFHom_supp a b k (k + 1) ⟨rfl⟩ hk]
        exact SheafHom.ext fun U => LinearMap.ext fun _ =>
          sapp_zero (FHom b c (k + 1) (k + 2) ⟨by omega⟩) U
  have hfromJ_id : ∀ a : Bool,
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) (hC' a) =
        sheafDGId (C a) - fromJ a a 0 (sheafDGId (JComplex a)) := fun a => by
    have heq : fromJ a a 0 (sheafDGId (JComplex a)) =
        sheafDGComp (add_zero 0).symm (ψ a) (φ a) := by
      dsimp only [fromJ, dgComp0L, dgComp0R]; rw [sheafDG_comp_id]
    rw [heq]; exact hhC a
  have htoJ_id : ∀ a : Bool,
      sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) (hJ a) =
        sheafDGId (JComplex a) - toJ a a 0 (sheafDGId (C a)) := fun a => by
    have heq : toJ a a 0 (sheafDGId (C a)) =
        sheafDGComp (add_zero 0).symm (φ a) (ψ a) := by
      dsimp only [toJ, dgComp0L, dgComp0R]; rw [sheafDG_comp_id]
    rw [heq]; exact hhJ a
  have hX_ne : X₁ ≠ X₂ := fun h12 => by
    have heqC : C false = C true := congrArg (fun x => (e x).1) h12
    let f : SheafDGHom (C false) (C true) 0 := heqC ▸ sheafDGId (C false)
    have hf : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) f = 0 := by
      dsimp only [f]; generalize C false = M at heqC ⊢; subst heqC; exact sheafDG_d_id _
    obtain ⟨k₁, hk₁⟩ := homotopy_sandwich_cob (hhC false) (hhC true) f hf
    obtain ⟨k₂, hk₂⟩ := jhom_H0_diff Bool.false_ne_true (toJ false true 0 f)
      ((htoJ_d false true rfl f).trans ((congrArg _ hf).trans (htoJ_zero false true 1)))
    let k₁' : SheafDGHom (C false) (C true) (-1) := k₁
    have hk₁' : sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) k₁' = f - fromJ false true 0
        (toJ false true 0 f) := hk₁
    have hid_cob : ∃ g : SheafDGHom (C false) (C true) (-1),
        sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g = (heqC ▸ sheafDGId (C false)) :=
      ⟨k₁' + fromJ false true (-1) k₂, by
        rw [map_add, hk₁', hfromJ_d false true rfl k₂, hk₂, sub_add_cancel]⟩
    have hid_self : ∃ g : SheafDGHom (C false) (C false) (-1),
        sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g = sheafDGId (C false) := by
      have hc : ∀ (M M' : SheafCochainComplex WedgeOfCircles) (h : M = M'),
          (∃ g : SheafDGHom M M' (-1),
            sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g = (h ▸ sheafDGId M)) →
          ∃ g : SheafDGHom M M (-1),
            sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g = sheafDGId M := by
        rintro _ _ rfl h; exact h
      exact hc (C false) (C true) heqC hid_cob
    obtain ⟨g, hg⟩ := hid_self
    refine one_ne_zero (jhom_id_not_coboundary false 1 (hJ false + toJ false false (-1) g) ?_)
    rw [one_smul, map_add, htoJ_id false, htoJ_d false false rfl g, hg, sub_add_cancel]
  have hpObj_bij : Function.Bijective pObj :=
    ⟨fun ⟨a⟩ ⟨b⟩ hab => by
      cases a <;> cases b
      · rfl
      · exact False.elim (hX_ne (congrArg Subtype.val hab))
      · exact False.elim (hX_ne (congrArg Subtype.val hab).symm)
      · rfl,
     fun ⟨z, hz⟩ => by
      rcases hz with rfl | hz2
      · exact ⟨⟨false⟩, rfl⟩
      · have hz' : z = X₂ := hz2; subst hz'; exact ⟨⟨true⟩, rfl⟩⟩
  let θA (a b : Bool) (n : ℤ) :
      D.Hom (pSub a).1 (pSub b).1 n ≃ₗ[ℂ] SheafDGHom (C a) (C b) n :=
    θ (pSub a).1 (pSub b).1 n
  let fA (a b : Bool) : D.Hom (pSub a).1 (pSub b).1 1 :=
    (θ (pSub a).1 (pSub b).1 1).symm (FHom a b)
  have hfA_d : ∀ a b, D.d (rfl : (2 : ℤ) = 1 + 1) (fA a b) = 0 := fun a b =>
    (θ (pSub a).1 (pSub b).1 2).injective <| by
      refine (hθ_d (pSub a).1 (pSub b).1 rfl (fA a b)).trans ?_
      rw [(θ (pSub a).1 (pSub b).1 1).apply_symm_apply, hFHom_coc]
      exact (LinearEquiv.map_zero _).symm
  have hfA_comp : ∀ a b c,
      D.comp (rfl : (2 : ℤ) = 1 + 1) (fA b c) (fA a b) = 0 := fun a b c =>
    (θ (pSub a).1 (pSub c).1 2).injective <| by
      refine (hθ_comp (pSub a).1 (pSub b).1 (pSub c).1 rfl (fA b c) (fA a b)).trans ?_
      rw [(θ _ _ 1).apply_symm_apply, (θ _ _ 1).apply_symm_apply, hFHom_comp]
      exact (LinearEquiv.map_zero _).symm
  let castId (a b : Bool) (n : ℤ) (hn : n = 0) (hab : a = b) (c : ℂ) :
      D.Hom (pSub a).1 (pSub b).1 n := by
    subst hn; subst hab; exact c • D.id (pSub a).1
  let castF (a b : Bool) (n : ℤ) (hn : n = 1) (c : ℂ) :
      D.Hom (pSub a).1 (pSub b).1 n := by
    subst hn; exact c • fA a b
  let phiRaw (a b : Bool) (n : ℤ) (c : ℂ) : D.Hom (pSub a).1 (pSub b).1 n :=
    if h0 : n = 0 ∧ a = b then castId a b n h0.1 h0.2 c
    else if h1 : n = 1 then castF a b n h1 c
    else 0
  have hphiRaw_zero : ∀ a b n, phiRaw a b n 0 = 0 :=
    fun a b n => by
      dsimp only [phiRaw]
      by_cases h0 : n = 0 ∧ a = b
      · rw [dif_pos h0]; rcases h0 with ⟨rfl, rfl⟩
        exact zero_smul ℂ (D.id (pSub a).1)
      · rw [dif_neg h0]
        by_cases h1 : n = 1
        · rw [dif_pos h1]; subst h1
          exact zero_smul ℂ (fA a b)
        · rw [dif_neg h1]
  have hphiRaw_add : ∀ a b n (x y : ℂ),
      phiRaw a b n (x + y) = phiRaw a b n x + phiRaw a b n y := fun a b n x y => by
    dsimp only [phiRaw]
    by_cases h0 : n = 0 ∧ a = b
    · rw [dif_pos h0, dif_pos h0, dif_pos h0]; rcases h0 with ⟨rfl, rfl⟩
      exact add_smul x y (D.id (pSub a).1)
    · rw [dif_neg h0, dif_neg h0, dif_neg h0]
      by_cases h1 : n = 1
      · rw [dif_pos h1, dif_pos h1, dif_pos h1]; subst h1; exact add_smul x y (fA a b)
      · rw [dif_neg h1, dif_neg h1, dif_neg h1, add_zero]
  have hphiRaw_smul : ∀ a b n (s c : ℂ),
      phiRaw a b n (s * c) = s • phiRaw a b n c := fun a b n s c => by
    dsimp only [phiRaw]
    by_cases h0 : n = 0 ∧ a = b
    · rw [dif_pos h0, dif_pos h0]; rcases h0 with ⟨rfl, rfl⟩
      exact mul_smul s c (D.id (pSub a).1)
    · rw [dif_neg h0, dif_neg h0]
      by_cases h1 : n = 1
      · rw [dif_pos h1, dif_pos h1]; subst h1; exact mul_smul s c (fA a b)
      · rw [dif_neg h1, dif_neg h1, smul_zero]
  have hphiRaw_d : ∀ (a b : Bool) {m n : ℤ} (h : n = m + 1) (c : ℂ),
      D.d h (phiRaw a b m c) = 0 := fun a b {m n} h c => by
    dsimp only [phiRaw]
    by_cases h0 : m = 0 ∧ a = b
    · rw [dif_pos h0]; rcases h0 with ⟨rfl, rfl⟩; subst h
      change (D.d (zero_add 1).symm) (c • D.id (pSub a).1) = 0
      rw [LinearMap.map_smul, D.d_id, smul_zero]
    · rw [dif_neg h0]
      by_cases h1 : m = 1
      · rw [dif_pos h1]; subst h1; subst h
        change (D.d rfl) (c • fA a b) = 0
        rw [LinearMap.map_smul, hfA_d, smul_zero]
      · rw [dif_neg h1]; exact LinearMap.map_zero _
  let Phi : DGFunctor modelH A :=
    { obj := pObj
      map := fun {a b} n =>
        ({ toFun := fun u => phiRaw a.down b.down n u.1
           map_add' := fun u v => hphiRaw_add a.down b.down n u.1 v.1
           map_smul' := fun s u => hphiRaw_smul a.down b.down n s u.1 } :
          ↥(modelSub a.down b.down n) →ₗ[ℂ] D.Hom (pSub a.down).1 (pSub b.down).1 n)
      map_d := fun {a b _ n} h u =>
        (hphiRaw_zero a.down b.down n).trans (hphiRaw_d a.down b.down h u.1).symm
      map_id := fun a => by
        change phiRaw a.down a.down 0 1 = D.id (pSub a.down).1
        dsimp only [phiRaw]; rw [dif_pos ⟨rfl, rfl⟩]; exact one_smul ℂ (D.id (pSub a.down).1)
      map_comp := fun {a b c p q r} hr g f => by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
        rcases g with ⟨gc, hgm⟩; rcases f with ⟨fc, hfm⟩
        change phiRaw a c r (modelMul a b c p q gc fc) =
          D.comp hr (phiRaw b c p gc) (phiRaw a b q fc)
        by_cases hg0 : gc = 0
        · rw [hg0, modelMul_zero_left, hphiRaw_zero, hphiRaw_zero,
            LinearMap.map_zero, LinearMap.zero_apply]
        · by_cases hf0 : fc = 0
          · rw [hf0, modelMul_zero_right, hphiRaw_zero, hphiRaw_zero, LinearMap.map_zero]
          · rw [modelMul_eq]
            have hgv : (p = 0 ∧ b = c) ∨ p = 1 :=
              hgm.elim Or.inl fun h => h.elim Or.inr fun h0 => False.elim (hg0 h0)
            have hfv : (q = 0 ∧ a = b) ∨ q = 1 :=
              hfm.elim Or.inl fun h => h.elim Or.inr fun h0 => False.elim (hf0 h0)
            rcases hgv with ⟨rfl, rfl⟩ | rfl
            · rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
              have hrq : r = q := by omega
              subst hrq
              have hpid : phiRaw b b 0 gc = gc • D.id (pSub b).1 := dif_pos ⟨rfl, rfl⟩
              rw [hpid, LinearMap.map_smul, LinearMap.smul_apply, D.id_comp, hphiRaw_smul]
            · rcases hfv with ⟨rfl, rfl⟩ | rfl
              · rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
                have hrp : r = 1 := by omega
                subst hrp
                have hqid : phiRaw a a 0 fc = fc • D.id (pSub a).1 := dif_pos ⟨rfl, rfl⟩
                rw [hqid, LinearMap.map_smul, D.comp_id, mul_comm, hphiRaw_smul]
              · rw [if_neg (by omega), hphiRaw_zero]
                have hr2 : r = 2 := by omega
                subst hr2
                have hp1 : phiRaw b c 1 gc = gc • fA b c := by
                  dsimp only [phiRaw]; rw [dif_neg (by omega), dif_pos rfl]
                have hq1 : phiRaw a b 1 fc = fc • fA a b := by
                  dsimp only [phiRaw]; rw [dif_neg (by omega), dif_pos rfl]
                rw [hp1, hq1, (D.comp hr (gc • fA b c)).map_smul,
                  (D.comp hr).map_smul, LinearMap.smul_apply,
                  hfA_comp, smul_zero, smul_zero] }
  refine isFormal_of_strict_dgFunctor (H := modelH) (A := A)
    (fun _ _ {_ _} _ => rfl) Phi hpObj_bij fun ⟨a⟩ ⟨b⟩ n => ?_
  have hcob_iff : ∀ z : dgCocycles A (pObj ⟨a⟩) (pObj ⟨b⟩) n,
      toCohomology z = 0 ↔
        ∃ w : SheafDGHom (C a) (C b) (n - 1),
          sheafDGDiff (sub_add_cancel n 1).symm w = θA a b n z.1 := fun z =>
    (Submodule.Quotient.mk_eq_zero (dgCoboundaries A (pObj ⟨a⟩) (pObj ⟨b⟩) n)).trans
      ⟨fun ⟨w, hw⟩ => ⟨θA a b (n - 1) w, (hθ_d _ _ _ w).symm.trans (congrArg (θA a b n) hw)⟩,
        fun ⟨w, hw⟩ => ⟨(θA a b (n - 1)).symm w, (θA a b n).injective <|
          (hθ_d _ _ _ _).trans ((congrArg _ ((θA a b (n - 1)).apply_symm_apply w)).trans hw)⟩⟩
  constructor
  · intro x y hxy
    obtain ⟨ux, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨uy, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let aH : modelH.Obj := ⟨a⟩
    let bH : modelH.Obj := ⟨b⟩
    have hdiff : Phi.mapCohomology aH bH n
        (toCohomology (A := modelH) (X := aH) (Y := bH) (ux - uy)) = 0 := by
      rw [LinearMap.map_sub, LinearMap.map_sub]
      exact sub_eq_zero.mpr hxy
    let c : ℂ := (ux - uy).1.1
    have hmem : modelValid a b n c := (ux - uy).1.2
    obtain ⟨w, hw⟩ := (hcob_iff _).mp hdiff
    have hw_raw : sheafDGDiff (sub_add_cancel n 1).symm w = θA a b n (phiRaw a b n c) := hw
    suffices hc0 : c = 0 by
      have hc_sub : ux.1.1 - uy.1.1 = c := rfl
      have huxy : ux = uy := Subtype.ext (Subtype.ext (sub_eq_zero.mp (hc_sub.trans hc0)))
      rw [huxy]
    by_cases h0 : n = 0 ∧ a = b
    · rcases h0 with ⟨rfl, rfl⟩
      have hp : θA a a 0 (phiRaw a a 0 c) = c • sheafDGId (C a) := by
        rw [show phiRaw a a 0 c = c • D.id (pSub a).1 from dif_pos ⟨rfl, rfl⟩,
          LinearEquiv.map_smul]; exact congrArg (c • ·) (hθ_id _)
      let w' : SheafDGHom (C a) (C a) (-1) := w
      have hw' : sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) w' = c • sheafDGId (C a) :=
        hw_raw.trans hp
      refine jhom_id_not_coboundary a c (c • hJ a + toJ a a (-1) w') ?_
      rw [map_add, map_smul, htoJ_id a, smul_sub, htoJ_d a a rfl w', hw', htoJ_smul, sub_add_cancel]
    · by_cases h1 : n = 1
      · subst h1
        have hp : θA a b 1 (phiRaw a b 1 c) = c • FHom a b := by
          have hr : phiRaw a b 1 c = c • fA a b := by
            dsimp only [phiRaw]; rw [dif_neg h0, dif_pos rfl]
          rw [hr, LinearEquiv.map_smul]; exact congrArg (c • ·) ((θA a b 1).apply_symm_apply _)
        let w' : SheafDGHom (C a) (C b) 0 := w
        have hw' : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) w' = c • FHom a b := hw_raw.trans hp
        obtain ⟨k, hk⟩ := homotopy_sandwich_cob (hhJ a) (hhJ b) (EHom a b) (EHom_cocycle a b)
        let k' : SheafDGHom (JComplex a) (JComplex b) 0 := k
        have hk' : sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) k' =
            EHom a b - toJ a b 1 (FHom a b) := hk
        refine jhom_EHom_not_coboundary a b c (c • k' + toJ a b 0 w') ?_
        rw [map_add, map_smul, hk', smul_sub, htoJ_d a b rfl w', hw', htoJ_smul, sub_add_cancel]
      · exact hmem.elim (fun h => False.elim (h0 h))
          fun h => h.elim (fun h => False.elim (h1 h)) fun h => h
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let f : SheafDGHom (C a) (C b) n := θA a b n z.1
    have hf : sheafDGDiff (rfl : n + 1 = n + 1) f = 0 :=
      ((hθ_d _ _ _ z.1).symm.trans (congrArg (θA a b (n + 1)) (LinearMap.mem_ker.mp z.2))).trans
        (LinearEquiv.map_zero _)
    have htoJ_f : sheafDGDiff (rfl : n + 1 = n + 1) (toJ a b n f) = 0 := by
      rw [htoJ_d a b rfl f, hf, htoJ_zero a b (n + 1)]
    obtain ⟨k₁, hk₁⟩ := homotopy_sandwich_cob (hhC a) (hhC b) f hf
    have hmk : ∀ (c : ℂ) (hc : modelValid a b n c) (w : SheafDGHom (C a) (C b) (n - 1)),
        sheafDGDiff (sub_add_cancel n 1).symm w = f - θA a b n (phiRaw a b n c) →
        ∃ x, Phi.mapCohomology ⟨a⟩ ⟨b⟩ n x = toCohomology z := fun c hc w hw => by
      let aH : modelH.Obj := ⟨a⟩
      let bH : modelH.Obj := ⟨b⟩
      let u : modelH.Hom aH bH n := ⟨c, hc⟩
      have hu : u ∈ dgCocycles modelH aH bH n :=
        (rfl : (0 : ↥(modelSub a b (n + 1))) = 0)
      refine ⟨toCohomology (A := modelH) (X := aH) (Y := bH) ⟨u, hu⟩,
        (sub_eq_zero.mp ?_).symm⟩
      change toCohomology z - toCohomology ⟨Phi.map n u, _⟩ = 0
      rw [← map_sub]
      exact (hcob_iff _).mpr ⟨w, hw.trans (map_sub (θA a b n) z.1 (phiRaw a b n c)).symm⟩
    by_cases h0 : n = 0 ∧ a = b
    · rcases h0 with ⟨rfl, rfl⟩
      obtain ⟨c, g, hg⟩ := jhom_H0_same a (toJ a a 0 f) htoJ_f
      have hp : θA a a 0 (phiRaw a a 0 c) = c • sheafDGId (C a) := by
        rw [show phiRaw a a 0 c = c • D.id (pSub a).1 from dif_pos ⟨rfl, rfl⟩,
          LinearEquiv.map_smul]; exact congrArg (c • ·) (hθ_id _)
      let g' : SheafDGHom (C a) (C a) (0 - 1) := fromJ a a (-1) g
      let kid' : SheafDGHom (C a) (C a) (0 - 1) := hC' a
      refine hmk c (Or.inl ⟨rfl, rfl⟩) (k₁ + g' - c • kid') ?_
      have hg' : sheafDGDiff (sub_add_cancel 0 1).symm g' =
          fromJ a a 0 (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g) := hfromJ_d a a rfl g
      have hkid' : sheafDGDiff (sub_add_cancel 0 1).symm kid' =
          sheafDGId (C a) - fromJ a a 0 (sheafDGId (JComplex a)) := hfromJ_id a
      rw [hp, map_sub, map_add, map_smul, hk₁, hg', hkid']
      change f - fromJ a a 0 (toJ a a 0 f) +
          fromJ a a 0 (sheafDGDiff (rfl : (0 : ℤ) = -1 + 1) g) -
          c • (sheafDGId (C a) - fromJ a a 0 (sheafDGId (JComplex a))) =
        f - c • sheafDGId (C a)
      rw [hg, hfromJ_add, hfromJ_smul, smul_sub]; abel
    · by_cases h1 : n = 1
      · subst h1
        obtain ⟨c, g, hg⟩ := jhom_H1 a b (toJ a b 1 f) htoJ_f
        have hp : θA a b 1 (phiRaw a b 1 c) = c • FHom a b := by
          have hr : phiRaw a b 1 c = c • fA a b := by
            dsimp only [phiRaw]; rw [dif_neg h0, dif_pos rfl]
          rw [hr, LinearEquiv.map_smul]; exact congrArg (c • ·) ((θA a b 1).apply_symm_apply _)
        let g' : SheafDGHom (C a) (C b) (1 - 1) := fromJ a b 0 g
        have hg' : sheafDGDiff (sub_add_cancel 1 1).symm g' =
            fromJ a b 1 (sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g) := hfromJ_d a b rfl g
        refine hmk c (Or.inr (Or.inl rfl)) (k₁ + g') ?_
        rw [hp, map_add, hk₁, hg']
        change f - fromJ a b 1 (toJ a b 1 f) +
          fromJ a b 1 (sheafDGDiff (rfl : (1 : ℤ) = 0 + 1) g) =
          f - c • fromJ a b 1 (EHom a b)
        rw [hg, hfromJ_add, hfromJ_smul]; abel
      · have hjex : ∃ g : SheafDGHom (JComplex a) (JComplex b) (n - 1),
            sheafDGDiff (sub_add_cancel n 1).symm g = toJ a b n f := by
          by_cases hn0 : n = 0
          · subst hn0
            exact jhom_H0_diff (fun hab => h0 ⟨rfl, hab⟩) (toJ a b 0 f) htoJ_f
          · exact jhom_exact_other a b hn0 h1 (toJ a b n f) htoJ_f
        obtain ⟨g, hg⟩ := hjex
        refine hmk 0 (Or.inr (Or.inr rfl)) (k₁ + fromJ a b (n - 1) g) ?_
        rw [hphiRaw_zero, LinearEquiv.map_zero, sub_zero, map_add, hk₁, hfromJ_d a b _ g, hg]
        change f - fromJ a b n (toJ a b n f) + fromJ a b n (toJ a b n f) = f
        exact sub_add_cancel _ _

private theorem main_proof :
    (∃ (D : DGCategory)
        (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
          IsConstructibleInjectiveComplex wedgeStratification C })
        (F₁ F₂ : ComplexSheaf WedgeOfCircles) (X₁ X₂ : D.Obj),
      IsConstructibleSheafDGCategory D e ∧
      IsConstantSheafOn F₁ circle1 ∧ IsConstantSheafOn F₂ circle2 ∧
      IsConstructible wedgeStratification F₁ ∧ IsConstructible wedgeStratification F₂ ∧
      RepresentsInDegreeZero F₁ (e X₁).1 ∧ RepresentsInDegreeZero F₂ (e X₂).1) ∧
    (∀ (D : DGCategory)
        (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
          IsConstructibleInjectiveComplex wedgeStratification C })
        (F₁ F₂ : ComplexSheaf WedgeOfCircles) (X₁ X₂ : D.Obj),
      IsConstructibleSheafDGCategory D e →
      IsConstantSheafOn F₁ circle1 → IsConstantSheafOn F₂ circle2 →
      RepresentsInDegreeZero F₁ (e X₁).1 → RepresentsInDegreeZero F₂ (e X₂).1 →
      IsFormalDGCategory (fullDGSubcategory D ({X₁, X₂} : Set D.Obj))) :=
  ⟨⟨constructibleDGCat, Equiv.refl _, constCircle false, constCircle true,
      (⟨JComplex false, jComplex_isConstructibleInjective false⟩ : constructibleDGCat.Obj),
      (⟨JComplex true, jComplex_isConstructibleInjective true⟩ : constructibleDGCat.Obj),
      ⟨fun _ _ _ => LinearEquiv.refl ℂ _, fun _ _ {_ _} _ _ => rfl, fun _ => rfl,
        fun _ _ _ {_ _ _} _ _ _ => rfl⟩,
      constSheafOn_isConstant circle1, constSheafOn_isConstant circle2,
      constCircle_isConstructible false, constCircle_isConstructible true,
      jComplex_represents false, jComplex_represents true⟩,
    formality_of_pair⟩

end Mathoverflow405364

theorem OMA.solution : type_of% @OMA.S_mo_405364.main := by
  exact Mathoverflow405364.main_proof
