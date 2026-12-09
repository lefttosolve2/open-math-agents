import OMAStatements.S_mo_489237

/-!
# Proof of MathOverflow 489237: Closed covers in motivic homotopy theory

We prove both parts of the main theorem:
1. Over any field `k` (`S = Spec k`), the affine reduced connected nodal curve
   `X = Spec {(p, q) ∈ k[t, t⁻¹] × k[t, t⁻¹] | p(1) = q(1)}` covered by its two smooth branches
   `Z₀ = Z₁ = Spec k[t, t⁻¹]` (with smooth intersection `Z₀ ×_X Z₁ = Spec k`) has Čech
   augmentation `cechAug Z : Ž ⟶ X` outside the motivic weak equivalences `W`. We construct a
   concrete `(Nis, 𝔸¹)`-local discrete Nisnevich sheaf `sheafF` (pairs of units on the reduction
   `(u₁, u₂) ∈ 𝒪*(U_red)²` whose germs satisfy `u₁ = 1 ∨ u₂ = 1` at every point), prove `Ž` and
   `X` are projectively cofibrant, and exhibit a Čech cocycle `(t, 1)` on `Z₀` and `(1, t)` on
   `Z₁` that does not extend to a global section on `X`.
2. When `X` is reduced and irreducible over any quasi-compact quasi-separated base `S`, any
   finite closed cover `Z` contains a component `Z_{i₀}` covering the generic point of `X`, so
   `Z.ι i₀` is an isomorphism; its inverse yields an explicit simplicial homotopy equivalence
   between `cechComplex Z` and `repSSet X`, proving both `IsObjWeakEquiv (cechAug Z)` and
   `∀ F, IsSSetWeakEquiv (simpMapPrecomp (cechAug Z) F)`.
-/

namespace Proof

open CategoryTheory AlgebraicGeometry Opposite Limits OMA.S_mo_489237
open scoped SSet.modelCategoryQuillen

universe u

/-! ## Section 1: Simplicial set & discrete simplicial presheaf infrastructure -/

private lemma discSSet_map_apply {α : Type u} {m₁ m₂ : SimplexCategoryᵒᵖ}
    (φ : m₁ ⟶ m₂) (a : α) :
    ((discSSet α).map φ) a = a := by
  change (𝟙 α : α ⟶ α) a = a
  exact types_id_apply α a

private lemma hom_discSSet_const_of_vertex {K : SSet.{u}} {α : Type u}
    (f : K ⟶ discSSet α) {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    f.app n x = f.app (op ⟨0⟩) (K.map (SimplexCategory.const ⟨0⟩ n.unop 0).op x) := by
  have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
    (f.naturality (SimplexCategory.const ⟨0⟩ n.unop 0).op)) x
  rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h
  exact h.symm

private lemma horn_mem_of_not_mem_range {n : ℕ} {i : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    (φ : m.unop ⟶ ⟨n + 1⟩) (k : Fin (n + 2)) (hk : k ≠ i)
    (hmiss : ∀ j : Fin (m.unop.len + 1), φ.toOrderHom j ≠ k) :
    SSet.stdSimplex.objEquiv.symm φ ∈ (SSet.horn.{u} (n + 1) i).obj m := by
  rw [SSet.horn_eq_iSup]
  have hface : SSet.stdSimplex.objEquiv.{u}.symm φ ∈
      (SSet.stdSimplex.face.{u} ({k}ᶜ : Finset (Fin (n + 2)))).obj m := by
    rw [SSet.stdSimplex.mem_face_iff]
    intro j
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact hmiss j
  have hle : SSet.stdSimplex.face ({k}ᶜ : Finset (Fin (n + 2))) ≤
      ⨆ j : {x : Fin (n + 2) // x ≠ i}, SSet.stdSimplex.face ({(j : Fin (n + 2))}ᶜ) :=
    le_iSup (fun j : {x : Fin (n + 2) // x ≠ i} =>
      SSet.stdSimplex.face ({(j : Fin (n + 2))}ᶜ : Finset (Fin (n + 2)))) ⟨k, hk⟩
  exact hle m hface

private lemma mem_horn_exists_missed {n : ℕ} {i : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    {x : (SSet.stdSimplex.{u}.obj ⟨n + 1⟩).obj m}
    (hx : x ∈ (SSet.horn.{u} (n + 1) i).obj m) :
    ∃ k : Fin (n + 2), k ≠ i ∧
      ∀ j : Fin (m.unop.len + 1), (SSet.stdSimplex.objEquiv x).toOrderHom j ≠ k := by
  rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  rcases hx with ⟨⟨k, hk⟩, hface⟩
  rw [SSet.stdSimplex.mem_face_iff] at hface
  refine ⟨k, hk, fun j => ?_⟩
  have hj := hface j
  simp only [Finset.mem_compl, Finset.mem_singleton] at hj
  exact hj

private lemma discSSet_kanComplex (α : Type u) : SSet.KanComplex (discSSet α) := by
  change HomotopicalAlgebra.IsFibrant (discSSet α)
  rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff]
  intro A B p hp
  rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hp
  rcases hp with ⟨n, hn⟩
  cases hn with
  | mk i =>
  constructor
  intro f g hsq
  refine ⟨⟨?_⟩⟩
  by_cases hn0 : n = 0
  · subst hn0
    let j0 : Fin 2 := ⟨1 - i.val, by omega⟩
    have hj0 : j0 ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
    let v0' : (SSet.horn.{u} 1 i).toSSet.obj (op ⟨0⟩) :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨1⟩ i),
        horn_mem_of_not_mem_range _ j0 hj0 (fun _ => hj0.symm)⟩
    let a : α := f.app (op ⟨0⟩) v0'
    refine ⟨SSet.const (Y := discSSet α) a, ?_, Subsingleton.elim _ _⟩
    apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
    have hx_val : SSet.stdSimplex.objEquiv x.1 = SimplexCategory.const m.unop ⟨1⟩ i := by
      rcases mem_horn_exists_missed x.2 with ⟨k, hk, hmiss⟩
      ext t
      have ht : (SSet.stdSimplex.objEquiv x.1).toOrderHom t ≠ k := hmiss t
      have hne : ((SSet.stdSimplex.objEquiv x.1).toOrderHom t).val ≠ k.val :=
        fun h => ht (Fin.ext h)
      have hki : k.val ≠ i.val := fun h => hk (Fin.ext h)
      have hlt : ((SSet.stdSimplex.objEquiv x.1).toOrderHom t).val < 2 :=
        ((SSet.stdSimplex.objEquiv x.1).toOrderHom t).isLt
      change ((SSet.stdSimplex.objEquiv x.1).toOrderHom t).val = i.val
      omega
    have hconst : f.app m x = f.app (op ⟨0⟩) v0' := by
      rw [hom_discSSet_const_of_vertex f x]
      congr 1
      apply Subtype.ext
      change ((SSet.stdSimplex.obj ⟨1⟩).map (SimplexCategory.const ⟨0⟩ m.unop 0).op) x.1 = v0'.1
      have hx1 : x.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ i) := by
        rw [← hx_val, Equiv.symm_apply_apply]
      rw [hx1, SSet.stdSimplex.map_objEquiv_symm]
      rfl
    rw [NatTrans.comp_app, types_comp_apply]
    change a = f.app m x
    exact hconst.symm
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let k0 : Fin (n + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk0 : k0 ≠ i := by
      dsimp [k0]
      split_ifs with h
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
    let vi : (SSet.horn.{u} (n + 1) i).toSSet.obj (op ⟨0⟩) :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨n + 1⟩ i),
        horn_mem_of_not_mem_range _ k0 hk0 (fun _ => hk0.symm)⟩
    let a : α := f.app (op ⟨0⟩) vi
    refine ⟨SSet.const (Y := discSSet α) a, ?_, Subsingleton.elim _ _⟩
    apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
    rw [NatTrans.comp_app, types_comp_apply]
    change a = f.app m x
    rw [hom_discSSet_const_of_vertex f x]
    let v : Fin (n + 2) :=
      (SSet.stdSimplex.objEquiv
        (((SSet.horn.{u} (n + 1) i).toSSet.map
          (SimplexCategory.const ⟨0⟩ m.unop 0).op x).1)).toOrderHom 0
    have hv_eq : ((SSet.horn.{u} (n + 1) i).toSSet.map
        (SimplexCategory.const ⟨0⟩ m.unop 0).op x).1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨n + 1⟩ v) := by
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext t
      have ht : t = 0 := Fin.ext (by dsimp at *; omega)
      subst ht; rfl
    have hexk : ∃ k : Fin (n + 2), k ≠ i ∧ k ≠ v := by
      by_cases h0 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ i ∧ (⟨0, by omega⟩ : Fin (n + 2)) ≠ v
      · exact ⟨⟨0, by omega⟩, h0⟩
      · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ i ∧ (⟨1, by omega⟩ : Fin (n + 2)) ≠ v
        · exact ⟨⟨1, by omega⟩, h1⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
          · intro h2; have hi2 : i.val = 2 := (congrArg Fin.val h2).symm
            simp only [Fin.ext_iff, ne_eq] at h0 h1; omega
          · intro h2; have hv2 : v.val = 2 := (congrArg Fin.val h2).symm
            simp only [Fin.ext_iff, ne_eq] at h0 h1; omega
    rcases hexk with ⟨k, hki, hkv⟩
    let lo : Fin (n + 2) := min i v
    let hi : Fin (n + 2) := max i v
    let eHom : (⟨1⟩ : SimplexCategory) ⟶ ⟨n + 1⟩ :=
      SimplexCategory.Hom.mk ⟨fun t => if t.val = 0 then lo else hi, by
        intro t₁ t₂ hle; dsimp; split_ifs <;> simp_all [lo, hi]⟩
    let e : (SSet.horn.{u} (n + 1) i).toSSet.obj (op ⟨1⟩) :=
      ⟨SSet.stdSimplex.objEquiv.symm eHom,
        horn_mem_of_not_mem_range eHom k hki (by
          intro t; change (if t.val = 0 then lo else hi) ≠ k; split_ifs
          · change min i v ≠ k
            rcases min_choice i v with h | h <;> rw [h] <;> [exact hki.symm; exact hkv.symm]
          · change max i v ≠ k
            rcases max_choice i v with h | h <;> rw [h] <;> [exact hki.symm; exact hkv.symm])⟩
    have h0 : f.app (op ⟨1⟩) e = f.app (op ⟨0⟩)
        ((SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e) := by
      have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (f.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op)) e
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h; exact h.symm
    have h1 : f.app (op ⟨1⟩) e = f.app (op ⟨0⟩)
        ((SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e) := by
      have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (f.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op)) e
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h; exact h.symm
    have hlo : ((SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e).1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨n + 1⟩ lo) := by
      change ((SSet.stdSimplex.obj ⟨n + 1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op) e.1 = _
      rw [show e.1 = SSet.stdSimplex.objEquiv.symm eHom from rfl,
          SSet.stdSimplex.map_objEquiv_symm]
      congr 1
    have hhi : ((SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e).1 =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ ⟨n + 1⟩ hi) := by
      change ((SSet.stdSimplex.obj ⟨n + 1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op) e.1 = _
      rw [show e.1 = SSet.stdSimplex.objEquiv.symm eHom from rfl,
          SSet.stdSimplex.map_objEquiv_symm]
      congr 1
    by_cases hiv : i ≤ v
    · have heq0 : (SSet.horn.{u} (n + 1) i).toSSet.map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e = vi :=
        Subtype.ext (hlo.trans (by rw [show lo = i from min_eq_left hiv]))
      have heq1 : (SSet.horn.{u} (n + 1) i).toSSet.map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e =
          (SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ m.unop 0).op x :=
        Subtype.ext (hhi.trans (by rw [show hi = v from max_eq_right hiv, ← hv_eq]))
      calc a = f.app (op ⟨0⟩) vi := rfl
        _ = f.app (op ⟨1⟩) e := by rw [← heq0, ← h0]
        _ = _ := by rw [h1, heq1]
    · have hvi : v ≤ i := le_of_not_ge hiv
      have heq1 : (SSet.horn.{u} (n + 1) i).toSSet.map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e = vi :=
        Subtype.ext (hhi.trans (by rw [show hi = i from max_eq_left hvi]))
      have heq0 : (SSet.horn.{u} (n + 1) i).toSSet.map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e =
          (SSet.horn.{u} (n + 1) i).toSSet.map (SimplexCategory.const ⟨0⟩ m.unop 0).op x :=
        Subtype.ext (hlo.trans (by rw [show lo = v from min_eq_right hvi, ← hv_eq]))
      calc a = f.app (op ⟨0⟩) vi := rfl
        _ = f.app (op ⟨1⟩) e := by rw [← heq1, ← h1]
        _ = _ := by rw [h0, heq0]

private lemma simpHomotopy_discSSet_iff {K : SSet.{u}} {α : Type u} (g₁ g₂ : K ⟶ discSSet α) :
    SimpHomotopy g₁ g₂ ↔ g₁ = g₂ := by
  constructor
  · rintro ⟨H, h0, h1⟩
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
    rw [hom_discSSet_const_of_vertex g₁ x, hom_discSSet_const_of_vertex g₂ x]
    set x0 : K.obj (op ⟨0⟩) := K.map (SimplexCategory.const ⟨0⟩ n.unop 0).op x
    let eK : SSet.stdSimplex.{u}.obj ⟨1⟩ ⟶ K := SSet.const x0
    let eProd : SSet.stdSimplex.{u}.obj ⟨1⟩ ⟶ K ⨯ SSet.stdSimplex.{u}.obj ⟨1⟩ :=
      prod.lift eK (𝟙 (SSet.stdSimplex.{u}.obj ⟨1⟩))
    let id1 : (SSet.stdSimplex.{u}.obj ⟨1⟩).obj (op ⟨1⟩) :=
      SSet.stdSimplex.objEquiv.symm (𝟙 (⟨1⟩ : SimplexCategory))
    have hnat0 : ((eProd ≫ H).app (op ⟨1⟩)) id1 =
        ((eProd ≫ H).app (op ⟨0⟩)) ((SSet.stdSimplex.{u}.obj ⟨1⟩).map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op id1) := by
      have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((eProd ≫ H).naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op)) id1
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h; exact h.symm
    have hnat1 : ((eProd ≫ H).app (op ⟨1⟩)) id1 =
        ((eProd ≫ H).app (op ⟨0⟩)) ((SSet.stdSimplex.{u}.obj ⟨1⟩).map
          (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op id1) := by
      have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((eProd ≫ H).naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op)) id1
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h; exact h.symm
    have hv0 : (SSet.stdSimplex.{u}.obj ⟨1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op id1 =
        delta1Vertex 0 := by
      dsimp [id1, delta1Vertex]
      rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]; rfl
    have hv1 : (SSet.stdSimplex.{u}.obj ⟨1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op id1 =
        delta1Vertex 1 := by
      dsimp [id1, delta1Vertex]
      rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]; rfl
    let id0 : (SSet.stdSimplex.{u}.obj ⟨0⟩).obj (op ⟨0⟩) :=
      SSet.stdSimplex.objEquiv.symm (𝟙 (⟨0⟩ : SimplexCategory))
    have hL : ((eProd ≫ H).app (op ⟨0⟩)) (delta1Vertex 0) = g₁.app (op ⟨0⟩) x0 := by
      have hpt : SSet.stdSimplex.{u}.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0) ≫ eProd =
          SSet.const (X := SSet.stdSimplex.{u}.obj ⟨0⟩) x0 ≫
            prod.lift (𝟙 K) (SSet.const (delta1Vertex 0)) := by
        apply prod.hom_ext
        · dsimp [eProd, eK]
          rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst,
              Category.comp_id, SSet.comp_const]
        · dsimp [eProd]
          rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, prod.lift_snd,
              SSet.comp_const]
          apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro y
          have hy : y = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨0⟩ 0) := by
            apply SSet.stdSimplex.objEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
              Subsingleton.elim (α := Fin 1) _ _))
          rw [hy]
          change SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.const m.unop ⟨0⟩ 0 ≫ SimplexCategory.const ⟨0⟩ ⟨1⟩ 0) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 0)
          rfl
      have hptH := congrFun (congrArg (fun (t : SSet.stdSimplex.{u}.obj ⟨0⟩ ⟶ discSSet α) =>
          (t.app (op ⟨0⟩) : _ → _))
        (congrArg (· ≫ H) hpt)) id0
      simp only [Category.assoc, h0, NatTrans.comp_app, types_comp_apply] at hptH
      have hid0_map : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0)).app (op ⟨0⟩))
          id0 = delta1Vertex 0 := by
        change SSet.stdSimplex.objEquiv.symm
          (𝟙 (⟨0⟩ : SimplexCategory) ≫ SimplexCategory.const ⟨0⟩ ⟨1⟩ 0) = _
        rw [Category.id_comp]; rfl
      have hconst0 :
          ((SSet.const (X := SSet.stdSimplex.{u}.obj ⟨0⟩) x0).app (op ⟨0⟩)) id0 = x0 := by
        have hid : SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0 =
            𝟙 (⟨0⟩ : SimplexCategory) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
            Subsingleton.elim (α := Fin 1) _ _))
        change K.map (SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0).op x0 = x0
        rw [hid, op_id, K.map_id_apply]
      rw [hid0_map, hconst0] at hptH
      rw [NatTrans.comp_app, types_comp_apply]
      exact hptH
    have hR : ((eProd ≫ H).app (op ⟨0⟩)) (delta1Vertex 1) = g₂.app (op ⟨0⟩) x0 := by
      have hpt : SSet.stdSimplex.{u}.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1) ≫ eProd =
          SSet.const (X := SSet.stdSimplex.{u}.obj ⟨0⟩) x0 ≫
            prod.lift (𝟙 K) (SSet.const (delta1Vertex 1)) := by
        apply prod.hom_ext
        · dsimp [eProd, eK]
          rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst,
              Category.comp_id, SSet.comp_const]
        · dsimp [eProd]
          rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, prod.lift_snd,
              SSet.comp_const]
          apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro y
          have hy : y = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨0⟩ 0) := by
            apply SSet.stdSimplex.objEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
              Subsingleton.elim (α := Fin 1) _ _))
          rw [hy]
          change SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.const m.unop ⟨0⟩ 0 ≫ SimplexCategory.const ⟨0⟩ ⟨1⟩ 1) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 1)
          rfl
      have hptH := congrFun (congrArg (fun (t : SSet.stdSimplex.{u}.obj ⟨0⟩ ⟶ discSSet α) =>
          (t.app (op ⟨0⟩) : _ → _))
        (congrArg (· ≫ H) hpt)) id0
      simp only [Category.assoc, h1, NatTrans.comp_app, types_comp_apply] at hptH
      have hid0_map : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1)).app (op ⟨0⟩))
          id0 = delta1Vertex 1 := by
        change SSet.stdSimplex.objEquiv.symm
          (𝟙 (⟨0⟩ : SimplexCategory) ≫ SimplexCategory.const ⟨0⟩ ⟨1⟩ 1) = _
        rw [Category.id_comp]; rfl
      have hconst0 :
          ((SSet.const (X := SSet.stdSimplex.{u}.obj ⟨0⟩) x0).app (op ⟨0⟩)) id0 = x0 := by
        have hid : SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0 =
            𝟙 (⟨0⟩ : SimplexCategory) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
            Subsingleton.elim (α := Fin 1) _ _))
        change K.map (SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0).op x0 = x0
        rw [hid, op_id, K.map_id_apply]
      rw [hid0_map, hconst0] at hptH
      rw [NatTrans.comp_app, types_comp_apply]
      exact hptH
    rw [← hL, ← hv0, ← hnat0, hnat1, hv1, hR]
  · rintro rfl
    exact ⟨prod.fst ≫ g₁,
      by rw [← Category.assoc, prod.lift_fst, Category.id_comp],
      by rw [← Category.assoc, prod.lift_fst, Category.id_comp]⟩

private def mkEdge {K : SSet.{u}} {x₀ x₁ : K.obj (op ⟨0⟩)} (e : K.obj (op ⟨1⟩))
    (hs : K.map (SimplexCategory.δ (n := 0) 1).op e = x₀)
    (ht : K.map (SimplexCategory.δ (n := 0) 0).op e = x₁) :
    SSet.Edge x₀ x₁ :=
  ⟨e, hs, ht⟩

private def homDiscSSetEquivπ₀ (K : SSet.{u}) (α : Type u) :
    (K ⟶ discSSet α) ≃ (K.π₀ → α) where
  toFun f := SSet.π₀.lift (fun x => f.app (op ⟨0⟩) x) (fun x₀ x₁ e => by
    have h0 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (f.naturality (SimplexCategory.δ (n := 0) 1).op)) e.edge
    have h1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (f.naturality (SimplexCategory.δ (n := 0) 0).op)) e.edge
    rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at h0 h1
    have hs : K.map (SimplexCategory.δ (n := 0) 1).op e.edge = x₀ := e.src_eq
    have ht : K.map (SimplexCategory.δ (n := 0) 0).op e.edge = x₁ := e.tgt_eq
    calc f.app (op ⟨0⟩) x₀
        = f.app (op ⟨0⟩) (K.map (SimplexCategory.δ (n := 0) 1).op e.edge) := congrArg _ hs.symm
      _ = f.app (op ⟨1⟩) e.edge := h0
      _ = f.app (op ⟨0⟩) (K.map (SimplexCategory.δ (n := 0) 0).op e.edge) := h1.symm
      _ = f.app (op ⟨0⟩) x₁ := congrArg _ ht)
  invFun φ := {
    app := fun n => TypeCat.ofHom (fun x =>
      φ (SSet.π₀.mk (K.map (SimplexCategory.const ⟨0⟩ n.unop 0).op x)))
    naturality := fun m₁ m₂ ψ => ConcreteCategory.ext (DFunLike.ext _ _ fun x => by
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply]
      dsimp
      congr 1
      let eHom : (⟨1⟩ : SimplexCategory) ⟶ m₁.unop :=
        SimplexCategory.Hom.mk ⟨fun t =>
          if t.val = 0 then (0 : Fin (m₁.unop.len + 1)) else ψ.unop.toOrderHom 0, by
          intro a b hab; dsimp; split_ifs
          · exact le_rfl
          · exact Fin.zero_le _
          · omega
          · exact le_rfl⟩
      have he : SSet.Edge (K.map (SimplexCategory.const ⟨0⟩ m₁.unop 0).op x)
          (K.map (SimplexCategory.const ⟨0⟩ m₂.unop 0).op (K.map ψ x)) :=
        mkEdge (K.map eHom.op x) (by
          rw [← Functor.map_comp_apply]
          refine congrArg (fun (h : m₁ ⟶ op ⟨0⟩) => K.map h x) (congrArg Quiver.Hom.op ?_)
          ext t
          have ht : t = 0 := Fin.ext (by dsimp at *; omega)
          subst ht; rfl) (by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
          refine congrArg (fun (h : m₁ ⟶ op ⟨0⟩) => K.map h x) (congrArg Quiver.Hom.op ?_)
          ext t
          have ht : t = 0 := Fin.ext (by dsimp at *; omega)
          subst ht; rfl)
      exact (SSet.π₀.sound he).symm) }
  left_inv f := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
    dsimp [SSet.π₀.lift]
    exact (hom_discSSet_const_of_vertex f x).symm
  right_inv φ := by
    funext q
    induction q using SSet.π₀.rec with
    | _ x =>
      change φ (SSet.π₀.mk (K.map (SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0).op x)) =
        φ (SSet.π₀.mk x)
      congr 1
      have hid : SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0 =
          𝟙 (⟨0⟩ : SimplexCategory) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      rw [hid, op_id, K.map_id_apply]

private lemma isSSetWeakEquiv_mapπ₀_bijective {K L : SSet.{u}} {f : K ⟶ L}
    (hf : IsSSetWeakEquiv f) : Function.Bijective (SSet.mapπ₀ f) := by
  have hbij : ∀ α : Type u, Function.Bijective (fun φ : L.π₀ → α => φ ∘ SSet.mapπ₀ f) := by
    intro α
    have hq := hf (discSSet α) (discSSet_kanComplex α)
    have hquot : ∀ {M : SSet.{u}} (g₁ g₂ : M ⟶ discSSet α),
        Quot.mk (@SimpHomotopy.{u} M (discSSet α)) g₁ = Quot.mk _ g₂ ↔ g₁ = g₂ := by
      intro M g₁ g₂
      constructor
      · intro h
        have heq := Quot.eq.mp h
        clear h
        induction heq with
        | rel _ _ hr => exact (simpHomotopy_discSSet_iff _ _).mp hr
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · rintro rfl; rfl
    have hhom : Function.Bijective (fun g : L ⟶ discSSet α => f ≫ g) := by
      constructor
      · intro g₁ g₂ hg
        dsimp at hg
        exact (hquot g₁ g₂).mp (hq.1 (by
          change Quot.mk _ (f ≫ g₁) = Quot.mk _ (f ≫ g₂); rw [hg]))
      · intro h
        rcases hq.2 (Quot.mk _ h) with ⟨q, hqeq⟩
        induction q using Quot.ind with
        | _ g => exact ⟨g, (hquot _ _).mp hqeq⟩
    have hcomm : (fun φ : L.π₀ → α => φ ∘ SSet.mapπ₀ f) =
        (homDiscSSetEquivπ₀ K α) ∘ (fun g : L ⟶ discSSet α => f ≫ g) ∘
          (homDiscSSetEquivπ₀ L α).symm := by
      funext φ q
      induction q using SSet.π₀.rec with
      | _ x =>
        change φ (SSet.mapπ₀ f (SSet.π₀.mk x)) =
          (homDiscSSetEquivπ₀ K α) (f ≫ (homDiscSSetEquivπ₀ L α).symm φ) (SSet.π₀.mk x)
        rw [SSet.mapπ₀_mk]
        change φ (SSet.π₀.mk (f.app (op ⟨0⟩) x)) =
          φ (SSet.π₀.mk (L.map (SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0).op
            (f.app (op ⟨0⟩) x)))
        congr 2
        have hid : SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0 =
            𝟙 (⟨0⟩ : SimplexCategory) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
            Subsingleton.elim (α := Fin 1) _ _))
        rw [hid, op_id, L.map_id_apply]
    rw [hcomm]
    exact (homDiscSSetEquivπ₀ K α).bijective.comp
      (hhom.comp (homDiscSSetEquivπ₀ L α).symm.bijective)
  rcases (hbij K.π₀).2 id with ⟨r, hr⟩
  dsimp at hr
  have hrinj : Function.Injective (SSet.mapπ₀ f) :=
    Function.LeftInverse.injective (congrFun hr)
  have hrl : SSet.mapπ₀ f ∘ r = id :=
    (hbij L.π₀).1 (by
      change (SSet.mapπ₀ f ∘ r) ∘ SSet.mapπ₀ f = id ∘ SSet.mapπ₀ f
      rw [Function.comp_assoc, hr, Function.comp_id, Function.id_comp])
  exact ⟨hrinj, Function.RightInverse.surjective (congrFun hrl)⟩

private lemma simpHomotopy_precomp {K L Z : SSet.{u}} (f : K ⟶ L) {g₁ g₂ : L ⟶ Z}
    (hr : SimpHomotopy g₁ g₂) : SimpHomotopy (f ≫ g₁) (f ≫ g₂) := by
  refine ⟨prod.map f (𝟙 _) ≫ hr.choose, ?_, ?_⟩
  · rw [← Category.assoc, prod.lift_map, Category.id_comp, Category.comp_id,
        ← Category.comp_id f, ← SSet.comp_const f, ← prod.comp_lift,
        Category.assoc, hr.choose_spec.1, Category.comp_id]
  · rw [← Category.assoc, prod.lift_map, Category.id_comp, Category.comp_id,
        ← Category.comp_id f, ← SSet.comp_const f, ← prod.comp_lift,
        Category.assoc, hr.choose_spec.2, Category.comp_id]

private lemma isSSetWeakEquiv_of_isIso {K L : SSet.{u}} (f : K ⟶ L) [IsIso f] :
    IsSSetWeakEquiv f := by
  intro Z _
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quot.ind with
    | _ g₁ =>
      induction q₂ using Quot.ind with
      | _ g₂ =>
        change Quot.mk _ (f ≫ g₁) = Quot.mk _ (f ≫ g₂) at h
        let mapInv : Quot (@SimpHomotopy.{u} K Z) → Quot (@SimpHomotopy.{u} L Z) :=
          Quot.map (fun k : K ⟶ Z => inv f ≫ k) (fun _ _ hr => simpHomotopy_precomp (inv f) hr)
        have h' := congrArg mapInv h
        change Quot.mk _ (inv f ≫ f ≫ g₁) = Quot.mk _ (inv f ≫ f ≫ g₂) at h'
        simpa [← Category.assoc] using h'
  · intro q
    induction q using Quot.ind with
    | _ k =>
      refine ⟨Quot.mk _ (inv f ≫ k), ?_⟩
      change Quot.mk _ (f ≫ inv f ≫ k) = Quot.mk _ k
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

private lemma isSSetWeakEquiv_discSSet_iff {α β : Type u} (f : discSSet α ⟶ discSSet β) :
    IsSSetWeakEquiv f ↔ Function.Bijective (f.app (op ⟨0⟩)) := by
  constructor
  · intro hf
    have hπ := isSSetWeakEquiv_mapπ₀_bijective hf
    let heq : ∀ (γ : Type u), (discSSet γ).π₀ ≃ γ := fun γ => {
      toFun := SSet.π₀.lift id (fun x y e => by
        have hs : (discSSet γ).map (SimplexCategory.δ (n := 0) 1).op e.edge = x := e.src_eq
        have ht : (discSSet γ).map (SimplexCategory.δ (n := 0) 0).op e.edge = y := e.tgt_eq
        rw [discSSet_map_apply] at hs ht
        exact hs.symm.trans ht)
      invFun := fun a => SSet.π₀.mk (X := discSSet γ) a
      left_inv := fun q => by induction q using SSet.π₀.rec with | _ x => rfl
      right_inv := fun _ => rfl }
    have hcomm : (f.app (op ⟨0⟩) : α → β) = (heq β) ∘ SSet.mapπ₀ f ∘ (heq α).symm := by
      funext a
      change f.app (op ⟨0⟩) a = heq β (SSet.mapπ₀ f (SSet.π₀.mk (X := discSSet α) a))
      rw [SSet.mapπ₀_mk]
      rfl
    rw [hcomm]
    exact (heq β).bijective.comp (hπ.comp (heq α).symm.bijective)
  · intro hbij
    let e : α ≃ β := Equiv.ofBijective _ hbij
    have : IsIso f := by
      refine ⟨⟨{
        app := fun _ => TypeCat.ofHom e.symm
        naturality := fun _ _ _ => ConcreteCategory.ext (DFunLike.ext _ _ fun b => by
          rw [types_comp_apply, types_comp_apply,
              discSSet_map_apply, discSSet_map_apply]) }, ?_, ?_⟩⟩
      · apply NatTrans.ext; funext n; apply ConcreteCategory.ext; apply DFunLike.ext; intro a
        rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
        have hf0 : f.app n a = f.app (op ⟨0⟩) a := by
          rw [hom_discSSet_const_of_vertex f a, discSSet_map_apply]
        rw [hf0]
        exact e.symm_apply_apply a
      · apply NatTrans.ext; funext n; apply ConcreteCategory.ext; apply DFunLike.ext; intro b
        rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
        change f.app n (e.symm b) = b
        rw [hom_discSSet_const_of_vertex f (e.symm b), discSSet_map_apply]
        exact e.apply_symm_apply b
    exact isSSetWeakEquiv_of_isIso f

private lemma isSSetWeakEquiv_of_simpHomotopyEquiv {K L : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ K)
    (hfg : SimpHomotopy (f ≫ g) (𝟙 K)) (hgf : SimpHomotopy (g ≫ f) (𝟙 L)) :
    IsSSetWeakEquiv f := by
  intro Z _
  let φ : Quot (@SimpHomotopy.{u} L Z) → Quot (@SimpHomotopy.{u} K Z) :=
    Quot.map (fun h => f ≫ h) (fun _ _ hr => simpHomotopy_precomp f hr)
  let ψ : Quot (@SimpHomotopy.{u} K Z) → Quot (@SimpHomotopy.{u} L Z) :=
    Quot.map (fun h => g ≫ h) (fun _ _ hr => simpHomotopy_precomp g hr)
  have hψφ : ∀ q, ψ (φ q) = q := by
    intro q
    induction q using Quot.ind with
    | _ h =>
      change Quot.mk _ (g ≫ f ≫ h) = Quot.mk _ h
      rw [← Category.assoc]
      apply Quot.sound
      rcases hgf with ⟨H, h0, h1⟩
      exact ⟨H ≫ h, by rw [← Category.assoc, h0], by rw [← Category.assoc, h1, Category.id_comp]⟩
  have hφψ : ∀ q, φ (ψ q) = q := by
    intro q
    induction q using Quot.ind with
    | _ h =>
      change Quot.mk _ (f ≫ g ≫ h) = Quot.mk _ h
      rw [← Category.assoc]
      apply Quot.sound
      rcases hfg with ⟨H, h0, h1⟩
      exact ⟨H ≫ h, by rw [← Category.assoc, h0], by rw [← Category.assoc, h1, Category.id_comp]⟩
  exact ⟨Function.LeftInverse.injective hψφ, Function.RightInverse.surjective hφψ⟩

/-! ## Section 2: Part 2 — Positive resolution for reduced irreducible `X` -/

private lemma exists_subset_of_irred_iUnion_closed {α : Type*} [TopologicalSpace α]
    [IrreducibleSpace α] : ∀ {n : ℕ} (C : Fin n → Set α),
    (∀ i, IsClosed (C i)) → (Set.univ : Set α) = ⋃ i, C i → ∃ i, Set.univ ⊆ C i := by
  intro n
  induction n with
  | zero =>
    intro C _ h
    rcases (IrreducibleSpace.isIrreducible_univ α).1 with ⟨x, _⟩
    have hx : x ∈ (⋃ i : Fin 0, C i) := by rw [← h]; exact Set.mem_univ x
    simp at hx
  | succ k ih =>
    intro C hC h
    have hsplit : (Set.univ : Set α) ⊆ C 0 ∪ ⋃ i : Fin k, C i.succ := by
      intro x _
      have hx : x ∈ ⋃ j : Fin (k + 1), C j := by rw [← h]; exact Set.mem_univ x
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨j, hj⟩
      refine Fin.cases ?_ ?_ j hj
      · intro h0; exact Or.inl h0
      · intro i hi; exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hcl2 : IsClosed (⋃ i : Fin k, C i.succ) := isClosed_iUnion_of_finite (fun i => hC i.succ)
    have hor : Set.univ ⊆ C 0 ∨ Set.univ ⊆ ⋃ i : Fin k, C i.succ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hnot0, hnot1⟩
      rcases Set.not_subset.mp hnot0 with ⟨x0, _, hx0⟩
      rcases Set.not_subset.mp hnot1 with ⟨x1, _, hx1⟩
      rcases (IrreducibleSpace.isIrreducible_univ α).2 (C 0)ᶜ (⋃ i : Fin k, C i.succ)ᶜ
        (hC 0).isOpen_compl hcl2.isOpen_compl ⟨x0, trivial, hx0⟩ ⟨x1, trivial, hx1⟩ with
        ⟨x, _, hx0', hx1'⟩
      rcases hsplit (Set.mem_univ x) with h0 | h1
      · exact hx0' h0
      · exact hx1' h1
    rcases hor with h0 | htail
    · exact ⟨0, h0⟩
    · rcases ih (fun i => C i.succ) (fun i => hC i.succ)
        (Set.Subset.antisymm htail (Set.subset_univ _)) with ⟨i, hi⟩
      exact ⟨i.succ, hi⟩

private lemma exists_iso_of_closedCover_irred_reduced {S : Scheme.{0}}
    (X : SchFP S) [IsReduced X.obj.left] [IrreducibleSpace X.obj.left]
    {n : ℕ} (Z : ClosedCover X n) :
    ∃ i₀ : Fin n, IsIso (Z.ι i₀) := by
  have huniv : (Set.univ : Set X.obj.left) = ⋃ i : Fin n, Set.range (Z.ι i).hom.left := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact Z.covers x
  have hclosed : ∀ i : Fin n, IsClosed (Set.range (Z.ι i).hom.left) := fun i => by
    have := Z.isClosed i
    exact (Z.ι i).hom.left.isClosedEmbedding.isClosed_range
  rcases exists_subset_of_irred_iUnion_closed _ hclosed huniv with ⟨i₀, hi₀⟩
  have hsurj : Function.Surjective (Z.ι i₀).hom.left := fun x => hi₀ (Set.mem_univ x)
  have := Z.isClosed i₀
  have hker : (Z.ι i₀).hom.left.ker = ⊥ := by
    have hsupp : (Z.ι i₀).hom.left.ker.support = ⊤ := by
      apply TopologicalSpace.Closeds.ext
      rw [Scheme.Hom.support_ker]
      ext x
      simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
      exact subset_closure (hsurj x)
    have hrad : (Z.ι i₀).hom.left.ker.radical = X.obj.left.nilradical := by
      rw [← Scheme.IdealSheafData.vanishingIdeal_support, hsupp,
          Scheme.IdealSheafData.vanishingIdeal_top]
    rw [Scheme.nilradical_eq_bot] at hrad
    exact le_bot_iff.mp (le_trans (Scheme.IdealSheafData.le_radical _) (le_of_eq hrad))
  have hisoL : IsIso (Z.ι i₀).hom.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have hisoOver : IsIso (Z.ι i₀).hom :=
    ⟨⟨Over.homMk (inv (Z.ι i₀).hom.left) (by
        rw [← cancel_epi (Z.ι i₀).hom.left, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
        exact (Z.ι i₀).hom.w.symm),
      by ext; simp, by ext; simp⟩⟩
  refine ⟨i₀, ?_⟩
  exact ⟨⟨ObjectProperty.homMk (inv (Z.ι i₀).hom), by ext; simp, by ext; simp⟩⟩

private def chooseLift {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ i : Fin n} (b : Bool) (u0 : U ⟶ Z.Z i₀) (u1 : U ⟶ Z.Z i) :
    U ⟶ Z.Z (if b then i₀ else i) :=
  match b with
  | true => u0
  | false => u1

private lemma chooseLift_comp_ι {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ i : Fin n} (b : Bool) (u0 : U ⟶ Z.Z i₀) (u1 : U ⟶ Z.Z i)
    {toX : U ⟶ X} (h0 : u0 ≫ Z.ι i₀ = toX) (h1 : u1 ≫ Z.ι i = toX) :
    chooseLift b u0 u1 ≫ Z.ι (if b then i₀ else i) = toX := by
  cases b
  · exact h1
  · exact h0

private def cechBlend {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ : Fin n} (s₀ : X ⟶ Z.Z i₀) (hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X)
    {m : ℕ} (s : CechSimplex Z U m) (τ : (⟨m⟩ : SimplexCategory) ⟶ ⟨1⟩) :
    CechSimplex Z U m where
  idx := fun j => if decide ((τ.toOrderHom j).val = 0) then i₀ else s.idx j
  lift := fun j => chooseLift (decide ((τ.toOrderHom j).val = 0))
    ((s.lift 0 ≫ Z.ι (s.idx 0)) ≫ s₀) (s.lift j)
  fac := fun j₁ j₂ => by
    have h1 := chooseLift_comp_ι (decide ((τ.toOrderHom j₁).val = 0))
      ((s.lift 0 ≫ Z.ι (s.idx 0)) ≫ s₀) (s.lift j₁)
      (by rw [Category.assoc, hs₀, Category.comp_id]) (s.fac j₁ 0)
    have h2 := chooseLift_comp_ι (decide ((τ.toOrderHom j₂).val = 0))
      ((s.lift 0 ≫ Z.ι (s.idx 0)) ≫ s₀) (s.lift j₂)
      (by rw [Category.assoc, hs₀, Category.comp_id]) (s.fac j₂ 0)
    exact h1.trans h2.symm

private lemma cechBlend_const0 {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ : Fin n} (s₀ : X ⟶ Z.Z i₀) (hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X)
    {m : ℕ} (s : CechSimplex Z U m) :
    cechBlend s₀ hs₀ s (SimplexCategory.const ⟨m⟩ ⟨1⟩ 0) =
      { idx := fun _ => i₀, lift := fun _ => (s.lift 0 ≫ Z.ι (s.idx 0)) ≫ s₀,
        fac := fun _ _ => rfl } := rfl

private lemma cechBlend_const1 {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ : Fin n} (s₀ : X ⟶ Z.Z i₀) (hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X)
    {m : ℕ} (s : CechSimplex Z U m) :
    cechBlend s₀ hs₀ s (SimplexCategory.const ⟨m⟩ ⟨1⟩ 1) = s := by
  cases s; rfl

private lemma cechBlend_nat_simp {S : Scheme.{0}} {X U : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ : Fin n} (s₀ : X ⟶ Z.Z i₀) (hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X)
    {m₁ m₂ : SimplexCategoryᵒᵖ} (φ : m₁ ⟶ m₂)
    (s : CechSimplex Z U m₁.unop.len) (τ : m₁.unop ⟶ ⟨1⟩) :
    cechBlend s₀ hs₀ (((cechComplex Z).obj (op U)).map φ s) (φ.unop ≫ τ) =
      ((cechComplex Z).obj (op U)).map φ (cechBlend s₀ hs₀ s τ) := by
  dsimp [cechBlend, cechComplex]
  congr 1
  funext j
  change chooseLift (decide ((τ.toOrderHom (φ.unop.toOrderHom j)).val = 0)) _ _ =
    chooseLift (decide ((τ.toOrderHom (φ.unop.toOrderHom j)).val = 0)) _ _
  cases decide ((τ.toOrderHom (φ.unop.toOrderHom j)).val = 0)
  · rfl
  · dsimp [chooseLift]
    exact congrArg (· ≫ s₀) (s.fac (φ.unop.toOrderHom 0) 0)

private lemma cechBlend_nat_sch {S : Scheme.{0}} {X U V : SchFP S} {n : ℕ} {Z : ClosedCover X n}
    {i₀ : Fin n} (s₀ : X ⟶ Z.Z i₀) (hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X)
    (f : V ⟶ U) {m : SimplexCategoryᵒᵖ}
    (s : CechSimplex Z U m.unop.len) (τ : m.unop ⟶ ⟨1⟩) :
    cechBlend s₀ hs₀ ((((cechComplex Z).map f.op).app m) s) τ =
      (((cechComplex Z).map f.op).app m) (cechBlend s₀ hs₀ s τ) := by
  dsimp [cechBlend, cechComplex]
  congr 1
  funext j
  cases decide ((τ.toOrderHom j).val = 0)
  · rfl
  · dsimp [chooseLift]
    simp only [Category.assoc]

private lemma stdSimplex_objEquiv_map {m₁ m₂ : SimplexCategoryᵒᵖ} {k : SimplexCategory}
    (φ : m₁ ⟶ m₂) (t : (SSet.stdSimplex.{u}.obj k).obj m₁) :
    SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{u}.obj k).map φ t) =
      φ.unop ≫ SSet.stdSimplex.objEquiv t := by
  calc SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{u}.obj k).map φ t)
      = SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{u}.obj k).map φ
          (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t))) := by
        rw [Equiv.symm_apply_apply]
    _ = φ.unop ≫ SSet.stdSimplex.objEquiv t := by
        rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]

private theorem part2_reduced_irreducible
    (S : Scheme.{0}) [CompactSpace S] [QuasiSeparatedSpace S]
    (X : SchFP S) [IsReduced X.obj.left] [IrreducibleSpace X.obj.left]
    (n : ℕ) (Z : ClosedCover X n) :
    IsObjWeakEquiv (cechAug Z) ∧
      ∀ F : SimpPSh S, IsSSetWeakEquiv (simpMapPrecomp (cechAug Z) F) := by
  rcases exists_iso_of_closedCover_irred_reduced X Z with ⟨i₀, _⟩
  let s₀ : X ⟶ Z.Z i₀ := inv (Z.ι i₀)
  have hs₀ : s₀ ≫ Z.ι i₀ = 𝟙 X := IsIso.inv_hom_id (Z.ι i₀)
  let η : repSSet X ⟶ cechComplex Z := {
    app := fun U => {
      app := fun _ => TypeCat.ofHom (fun u : U.unop ⟶ X => {
        idx := fun _ => i₀
        lift := fun _ => u ≫ s₀
        fac := fun _ _ => rfl })
      naturality := fun _ _ _ => ConcreteCategory.ext (DFunLike.ext _ _ fun u => by
        rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply]
        rfl) }
    naturality := fun U V f => NatTrans.ext (funext fun m =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun u => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        change CechSimplex.mk (fun _ => i₀) (fun _ => (f.unop ≫ u) ≫ s₀) _ =
          CechSimplex.mk (fun _ => i₀) (fun _ => f.unop ≫ u ≫ s₀) _
        congr 1)) }
  have hη : η ≫ cechAug Z = 𝟙 (repSSet X) := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext m
    apply ConcreteCategory.ext; apply DFunLike.ext; intro u
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, NatTrans.id_app,
        types_comp_apply, types_id_apply]
    dsimp [η, cechAug]
    rw [Category.assoc, hs₀, Category.comp_id]
  let P1 : SimpPSh S :=
    cechComplex Z ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj ⟨1⟩)
  let fstP1 : P1 ⟶ cechComplex Z := prod.fst
  let sndP1 : P1 ⟶ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj ⟨1⟩) := prod.snd
  let H : P1 ⟶ cechComplex Z := {
    app := fun U => {
      app := fun m => TypeCat.ofHom (fun p =>
        cechBlend s₀ hs₀ ((fstP1.app U).app m p)
          (SSet.stdSimplex.objEquiv ((sndP1.app U).app m p)))
      naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun p => by
        rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply]
        have h1 : (fstP1.app U).app m₂ ((P1.obj U).map φ p) =
            ((cechComplex Z).obj U).map φ ((fstP1.app U).app m₁ p) := by
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((fstP1.app U).naturality φ)) p
          rw [types_comp_apply, types_comp_apply] at this; exact this
        have h2 : (sndP1.app U).app m₂ ((P1.obj U).map φ p) =
            (SSet.stdSimplex.{0}.obj ⟨1⟩).map φ ((sndP1.app U).app m₁ p) := by
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((sndP1.app U).naturality φ)) p
          rw [types_comp_apply, types_comp_apply] at this; exact this
        rw [h1, h2, stdSimplex_objEquiv_map]
        exact cechBlend_nat_simp s₀ hs₀ φ _ _) }
    naturality := fun U V f => NatTrans.ext (funext fun m =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun p => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        change cechBlend s₀ hs₀ ((fstP1.app V).app m (((P1.map f).app m) p))
            (SSet.stdSimplex.objEquiv ((sndP1.app V).app m (((P1.map f).app m) p))) =
          (((cechComplex Z).map f).app m)
            (cechBlend s₀ hs₀ ((fstP1.app U).app m p)
              (SSet.stdSimplex.objEquiv ((sndP1.app U).app m p)))
        have h1 : (fstP1.app V).app m (((P1.map f).app m) p) =
            (((cechComplex Z).map f).app m) ((fstP1.app U).app m p) := by
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : P1.obj U ⟶ (cechComplex Z).obj V) => u.app m)
              (fstP1.naturality f))) p
          rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at this
          exact this
        have h2 : (sndP1.app V).app m (((P1.map f).app m) p) = (sndP1.app U).app m p := by
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : P1.obj U ⟶ SSet.stdSimplex.{0}.obj ⟨1⟩) => u.app m)
              (sndP1.naturality f))) p
          rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at this
          simpa using this
        rw [h1, h2]
        exact cechBlend_nat_sch s₀ hs₀ f.unop _ _)) }
  let constV0 : cechComplex Z ⟶
      (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj ⟨1⟩) :=
    { app := fun _ => SSet.const (delta1Vertex 0)
      naturality := fun _ _ _ => by simp [SSet.comp_const] }
  let constV1 : cechComplex Z ⟶
      (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj ⟨1⟩) :=
    { app := fun _ => SSet.const (delta1Vertex 1)
      naturality := fun _ _ _ => by simp [SSet.comp_const] }
  have hH0 : (prod.lift (𝟙 (cechComplex Z)) constV0 : cechComplex Z ⟶ P1) ≫ H =
      cechAug Z ≫ η := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext m
    apply ConcreteCategory.ext; apply DFunLike.ext; intro s
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
        types_comp_apply, types_comp_apply]
    have h1 : (fstP1.app U).app m
        (((prod.lift (𝟙 (cechComplex Z)) constV0 : cechComplex Z ⟶ P1).app U).app m s) = s := by
      have hfst : (prod.lift (𝟙 (cechComplex Z)) constV0 : cechComplex Z ⟶ P1) ≫ fstP1 =
          𝟙 (cechComplex Z) := prod.lift_fst _ _
      have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun (u : (cechComplex Z).obj U ⟶ (cechComplex Z).obj U) => u.app m)
          (congrArg (fun (v : cechComplex Z ⟶ cechComplex Z) => v.app U) hfst))) s
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
          NatTrans.id_app, types_id_apply] at this
      exact this
    have h2 : (sndP1.app U).app m
        (((prod.lift (𝟙 (cechComplex Z)) constV0 : cechComplex Z ⟶ P1).app U).app m s) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 0) := by
      have hsnd : (prod.lift (𝟙 (cechComplex Z)) constV0 : cechComplex Z ⟶ P1) ≫ sndP1 =
          constV0 := prod.lift_snd _ _
      have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun (u : (cechComplex Z).obj U ⟶ SSet.stdSimplex.{0}.obj ⟨1⟩) => u.app m)
          (congrArg (fun (v : cechComplex Z ⟶ _) => v.app U) hsnd))) s
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply] at this
      rw [this]; rfl
    change cechBlend s₀ hs₀ ((fstP1.app U).app m _)
        (SSet.stdSimplex.objEquiv ((sndP1.app U).app m _)) = _
    rw [h1, h2, Equiv.apply_symm_apply, cechBlend_const0]
    rfl
  have hH1 : (prod.lift (𝟙 (cechComplex Z)) constV1 : cechComplex Z ⟶ P1) ≫ H =
      𝟙 (cechComplex Z) := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext m
    apply ConcreteCategory.ext; apply DFunLike.ext; intro s
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, NatTrans.id_app,
        types_comp_apply, types_id_apply]
    have h1 : (fstP1.app U).app m
        (((prod.lift (𝟙 (cechComplex Z)) constV1 : cechComplex Z ⟶ P1).app U).app m s) = s := by
      have hfst : (prod.lift (𝟙 (cechComplex Z)) constV1 : cechComplex Z ⟶ P1) ≫ fstP1 =
          𝟙 (cechComplex Z) := prod.lift_fst _ _
      have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun (u : (cechComplex Z).obj U ⟶ (cechComplex Z).obj U) => u.app m)
          (congrArg (fun (v : cechComplex Z ⟶ cechComplex Z) => v.app U) hfst))) s
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
          NatTrans.id_app, types_id_apply] at this
      exact this
    have h2 : (sndP1.app U).app m
        (((prod.lift (𝟙 (cechComplex Z)) constV1 : cechComplex Z ⟶ P1).app U).app m s) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 1) := by
      have hsnd : (prod.lift (𝟙 (cechComplex Z)) constV1 : cechComplex Z ⟶ P1) ≫ sndP1 =
          constV1 := prod.lift_snd _ _
      have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun (u : (cechComplex Z).obj U ⟶ SSet.stdSimplex.{0}.obj ⟨1⟩) => u.app m)
          (congrArg (fun (v : cechComplex Z ⟶ _) => v.app U) hsnd))) s
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply] at this
      rw [this]; rfl
    change cechBlend s₀ hs₀ ((fstP1.app U).app m _)
        (SSet.stdSimplex.objEquiv ((sndP1.app U).app m _)) = s
    rw [h1, h2, Equiv.apply_symm_apply, cechBlend_const1]
  constructor
  · intro U
    apply isSSetWeakEquiv_of_simpHomotopyEquiv ((cechAug Z).app (op U)) (η.app (op U))
    · let PU : SSet.{0} := (cechComplex Z).obj (op U) ⨯ SSet.stdSimplex.{0}.obj ⟨1⟩
      let fstPU : PU ⟶ (cechComplex Z).obj (op U) := prod.fst
      let sndPU : PU ⟶ SSet.stdSimplex.{0}.obj ⟨1⟩ := prod.snd
      let HU : PU ⟶ (cechComplex Z).obj (op U) := {
        app := fun m => TypeCat.ofHom (fun p =>
          cechBlend s₀ hs₀ (fstPU.app m p) (SSet.stdSimplex.objEquiv (sndPU.app m p)))
        naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun p => by
          rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply]
          have h1 : fstPU.app m₂ (PU.map φ p) =
              ((cechComplex Z).obj (op U)).map φ (fstPU.app m₁ p) := by
            have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) (fstPU.naturality φ)) p
            rw [types_comp_apply, types_comp_apply] at this; exact this
          have h2 : sndPU.app m₂ (PU.map φ p) =
              (SSet.stdSimplex.{0}.obj ⟨1⟩).map φ (sndPU.app m₁ p) := by
            have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) (sndPU.naturality φ)) p
            rw [types_comp_apply, types_comp_apply] at this; exact this
          rw [h1, h2, stdSimplex_objEquiv_map]
          exact cechBlend_nat_simp s₀ hs₀ φ _ _) }
      refine ⟨HU, ?_, ?_⟩
      · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro s
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        have h1 : fstPU.app m ((prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ PU).app m s) =
            s := by
          have hfst : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ PU) ≫ fstPU = 𝟙 _ :=
            prod.lift_fst _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : (cechComplex Z).obj (op U) ⟶ _) => u.app m) hfst)) s
          rw [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at this
          exact this
        have h2 : sndPU.app m ((prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ PU).app m s) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 0) := by
          have hsnd : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ PU) ≫ sndPU =
              SSet.const (delta1Vertex 0) := prod.lift_snd _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : (cechComplex Z).obj (op U) ⟶ _) => u.app m) hsnd)) s
          rw [NatTrans.comp_app, types_comp_apply] at this; rw [this]; rfl
        change cechBlend s₀ hs₀ (fstPU.app m _) (SSet.stdSimplex.objEquiv (sndPU.app m _)) = _
        rw [h1, h2, Equiv.apply_symm_apply, cechBlend_const0]
        rfl
      · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro s
        rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
        have h1 : fstPU.app m ((prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ PU).app m s) =
            s := by
          have hfst : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ PU) ≫ fstPU = 𝟙 _ :=
            prod.lift_fst _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : (cechComplex Z).obj (op U) ⟶ _) => u.app m) hfst)) s
          rw [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at this
          exact this
        have h2 : sndPU.app m ((prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ PU).app m s) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 1) := by
          have hsnd : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ PU) ≫ sndPU =
              SSet.const (delta1Vertex 1) := prod.lift_snd _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : (cechComplex Z).obj (op U) ⟶ _) => u.app m) hsnd)) s
          rw [NatTrans.comp_app, types_comp_apply] at this; rw [this]; rfl
        change cechBlend s₀ hs₀ (fstPU.app m _) (SSet.stdSimplex.objEquiv (sndPU.app m _)) = s
        rw [h1, h2, Equiv.apply_symm_apply, cechBlend_const1]
    · have hηU : η.app (op U) ≫ (cechAug Z).app (op U) = 𝟙 _ :=
        congrArg (fun t => t.app (op U)) hη
      rw [hηU]
      exact ⟨prod.fst, prod.lift_fst _ _, prod.lift_fst _ _⟩
  · intro F
    apply isSSetWeakEquiv_of_simpHomotopyEquiv
      (simpMapPrecomp (cechAug Z) F) (simpMapPrecomp η F)
    · have hcomp : simpMapPrecomp (cechAug Z) F ≫ simpMapPrecomp η F =
          𝟙 (simpMap (repSSet X) F) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
        rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
        change prod.map η (𝟙 _) ≫ (prod.map (cechAug Z) (𝟙 _) ≫ α) = α
        exact (Category.assoc _ _ α).symm.trans
          ((congrArg (· ≫ α) ((prod.map_map η (𝟙 _) (cechAug Z) (𝟙 _)).trans
            ((congrArg₂ prod.map hη (Category.comp_id _)).trans prod.map_id_id))).trans
            (Category.id_comp α))
      rw [hcomp]
      exact ⟨prod.fst, prod.lift_fst _ _, prod.lift_fst _ _⟩
    · let Q1 : SSet.{1} := simpMap (cechComplex Z) F ⨯ SSet.stdSimplex.{1}.obj ⟨1⟩
      let fstQ1 : Q1 ⟶ simpMap (cechComplex Z) F := prod.fst
      let sndQ1 : Q1 ⟶ SSet.stdSimplex.{1}.obj ⟨1⟩ := prod.snd
      let K : Q1 ⟶ simpMap (cechComplex Z) F := {
        app := fun m => TypeCat.ofHom (fun p =>
          let α : cechComplex Z ⨯
              (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) ⟶ F :=
            fstQ1.app m p
          let τ : m.unop ⟶ ⟨1⟩ := SSet.stdSimplex.objEquiv (sndQ1.app m p)
          let τMap : (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) ⟶
              (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj ⟨1⟩) :=
            (Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map τ)
          prod.lift (prod.map (𝟙 (cechComplex Z)) τMap ≫ H) prod.snd ≫ α)
        naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun p => by
          rw [types_comp_apply, types_comp_apply]
          have h1 : fstQ1.app m₂ (Q1.map φ p) =
              (simpMap (cechComplex Z) F).map φ (fstQ1.app m₁ p) := by
            have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) (fstQ1.naturality φ)) p
            rw [types_comp_apply, types_comp_apply] at this; exact this
          have h2 : sndQ1.app m₂ (Q1.map φ p) =
              (SSet.stdSimplex.{1}.obj ⟨1⟩).map φ (sndQ1.app m₁ p) := by
            have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) (sndQ1.naturality φ)) p
            rw [types_comp_apply, types_comp_apply] at this; exact this
          change prod.lift (prod.map (𝟙 (cechComplex Z))
              ((Functor.const (SchFP S)ᵒᵖ).map
                (SSet.stdSimplex.{0}.map (SSet.stdSimplex.objEquiv (sndQ1.app m₂ (Q1.map φ p))))) ≫
              H) prod.snd ≫ fstQ1.app m₂ (Q1.map φ p) =
            prod.map (𝟙 (cechComplex Z))
              ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫
            (prod.lift (prod.map (𝟙 (cechComplex Z))
              ((Functor.const (SchFP S)ᵒᵖ).map
                (SSet.stdSimplex.{0}.map (SSet.stdSimplex.objEquiv (sndQ1.app m₁ p)))) ≫ H)
              prod.snd ≫ fstQ1.app m₁ p)
          rw [h1, h2, stdSimplex_objEquiv_map]
          change prod.lift _ prod.snd ≫ (prod.map (𝟙 _) _ ≫ fstQ1.app m₁ p) =
            prod.map (𝟙 _) _ ≫ (prod.lift _ prod.snd ≫ fstQ1.app m₁ p)
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fstQ1.app m₁ p) ?_).trans
            (Category.assoc _ _ _))
          apply prod.hom_ext
          · have hA : prod.map (𝟙 (cechComplex Z))
                ((Functor.const (SchFP S)ᵒᵖ).map
                  (SSet.stdSimplex.{0}.map (φ.unop ≫ SSet.stdSimplex.objEquiv (sndQ1.app m₁ p)))) =
              prod.map (𝟙 (cechComplex Z))
                  ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫
                prod.map (𝟙 (cechComplex Z))
                  ((Functor.const (SchFP S)ᵒᵖ).map
                    (SSet.stdSimplex.{0}.map (SSet.stdSimplex.objEquiv (sndQ1.app m₁ p)))) :=
              ((congrArg₂ prod.map (Category.id_comp (𝟙 _)).symm
                ((congrArg (Functor.const (SchFP S)ᵒᵖ).map
                  (SSet.stdSimplex.{0}.map_comp _ _)).trans
                  ((Functor.const (SchFP S)ᵒᵖ).map_comp _ _))).trans
                (prod.map_map (𝟙 _) _ (𝟙 _) _).symm)
            calc (prod.lift _ prod.snd ≫ prod.map (𝟙 (cechComplex Z)) _) ≫ prod.fst
                = prod.lift _ prod.snd ≫ (prod.map (𝟙 (cechComplex Z)) _ ≫ prod.fst) :=
                  Category.assoc _ _ _
              _ = prod.lift _ prod.snd ≫ (prod.fst ≫ 𝟙 (cechComplex Z)) :=
                  congrArg (_ ≫ ·) (prod.map_fst _ _)
              _ = (prod.lift _ prod.snd ≫ prod.fst) ≫ 𝟙 (cechComplex Z) :=
                  (Category.assoc _ _ _).symm
              _ = (prod.map (𝟙 (cechComplex Z)) _ ≫ H) ≫ 𝟙 (cechComplex Z) :=
                  congrArg (· ≫ _) (prod.lift_fst _ _)
              _ = prod.map (𝟙 (cechComplex Z)) _ ≫ H := Category.comp_id _
              _ = (prod.map (𝟙 (cechComplex Z)) _ ≫ prod.map (𝟙 (cechComplex Z)) _) ≫ H :=
                  congrArg (· ≫ H) hA
              _ = prod.map (𝟙 (cechComplex Z)) _ ≫ (prod.map (𝟙 (cechComplex Z)) _ ≫ H) :=
                  Category.assoc _ _ _
              _ = prod.map (𝟙 (cechComplex Z)) _ ≫ (prod.lift _ prod.snd ≫ prod.fst) :=
                  congrArg (_ ≫ ·) (prod.lift_fst _ _).symm
              _ = (prod.map (𝟙 (cechComplex Z)) _ ≫ prod.lift _ prod.snd) ≫ prod.fst :=
                  (Category.assoc _ _ _).symm
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (prod.map_snd _ _)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (prod.lift_snd _ _)).trans
                    ((prod.map_snd _ _).symm.trans
                      (congrArg (_ ≫ ·) (prod.lift_snd _ _).symm))))) ) }
      refine ⟨K, ?_, ?_⟩
      · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        have h1 : fstQ1.app m ((prod.lift (𝟙 (simpMap (cechComplex Z) F))
            (SSet.const (delta1Vertex 0)) : _ ⟶ Q1).app m α) = α := by
          have hfst : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ Q1) ≫ fstQ1 = 𝟙 _ :=
            prod.lift_fst _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : simpMap (cechComplex Z) F ⟶ _) => u.app m) hfst)) α
          rw [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at this
          exact this
        have h2 : sndQ1.app m ((prod.lift (𝟙 (simpMap (cechComplex Z) F))
            (SSet.const (delta1Vertex 0)) : _ ⟶ Q1).app m α) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 0) := by
          have hsnd : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 0)) : _ ⟶ Q1) ≫ sndQ1 =
              SSet.const (delta1Vertex 0) := prod.lift_snd _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : simpMap (cechComplex Z) F ⟶ _) => u.app m) hsnd)) α
          rw [NatTrans.comp_app, types_comp_apply] at this; rw [this]; rfl
        change prod.lift (prod.map (𝟙 (cechComplex Z))
            ((Functor.const (SchFP S)ᵒᵖ).map
              (SSet.stdSimplex.{0}.map (SSet.stdSimplex.objEquiv (sndQ1.app m _)))) ≫ H)
            prod.snd ≫ fstQ1.app m _ =
          prod.map (cechAug Z) (𝟙 _) ≫ (prod.map η (𝟙 _) ≫ α)
        rw [h1, h2, Equiv.apply_symm_apply]
        refine Eq.trans ?_ (Category.assoc _ _ α)
        refine congrArg (· ≫ α) ?_
        refine Eq.trans ?_ (prod.map_map (cechAug Z) (𝟙 _) η (𝟙 _)).symm
        apply prod.hom_ext
        · refine (prod.lift_fst _ _).trans ?_
          refine Eq.trans ?_ (prod.map_fst _ _).symm
          have hlift0 : prod.map (𝟙 (cechComplex Z))
              ((Functor.const (SchFP S)ᵒᵖ).map
                (SSet.stdSimplex.{0}.map (SimplexCategory.const m.unop ⟨1⟩ 0))) =
              prod.fst ≫ prod.lift (𝟙 (cechComplex Z)) constV0 := by
            apply prod.hom_ext
            · exact (prod.map_fst _ _).trans
                ((Category.assoc _ _ _).trans (congrArg (prod.fst ≫ ·) (prod.lift_fst _ _))).symm
            · refine (prod.map_snd _ _).trans ?_
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              refine Eq.trans ?_ (congrArg (prod.fst ≫ ·) (prod.lift_snd _ _)).symm
              apply NatTrans.ext; funext U; apply NatTrans.ext; funext k
              apply ConcreteCategory.ext; apply DFunLike.ext; intro p
              rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
                  types_comp_apply, types_comp_apply]
              change ((SSet.stdSimplex.{0}.map (SimplexCategory.const m.unop ⟨1⟩ 0)).app k) _ =
                SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⟨1⟩ 0)
              rfl
          exact (congrArg (· ≫ H) hlift0).trans
            ((Category.assoc _ _ _).trans (congrArg (prod.fst ≫ ·) hH0))
        · exact (prod.lift_snd _ _).trans
            ((Category.comp_id _).symm.trans
              ((congrArg (prod.snd ≫ ·) (Category.comp_id _).symm).trans
                (prod.map_snd _ _).symm))
      · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
        rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
        have h1 : fstQ1.app m ((prod.lift (𝟙 (simpMap (cechComplex Z) F))
            (SSet.const (delta1Vertex 1)) : _ ⟶ Q1).app m α) = α := by
          have hfst : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ Q1) ≫ fstQ1 = 𝟙 _ :=
            prod.lift_fst _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : simpMap (cechComplex Z) F ⟶ _) => u.app m) hfst)) α
          rw [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at this
          exact this
        have h2 : sndQ1.app m ((prod.lift (𝟙 (simpMap (cechComplex Z) F))
            (SSet.const (delta1Vertex 1)) : _ ⟶ Q1).app m α) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⟨1⟩ 1) := by
          have hsnd : (prod.lift (𝟙 _) (SSet.const (delta1Vertex 1)) : _ ⟶ Q1) ≫ sndQ1 =
              SSet.const (delta1Vertex 1) := prod.lift_snd _ _
          have := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun (u : simpMap (cechComplex Z) F ⟶ _) => u.app m) hsnd)) α
          rw [NatTrans.comp_app, types_comp_apply] at this; rw [this]; rfl
        change prod.lift (prod.map (𝟙 (cechComplex Z))
            ((Functor.const (SchFP S)ᵒᵖ).map
              (SSet.stdSimplex.{0}.map (SSet.stdSimplex.objEquiv (sndQ1.app m _)))) ≫ H)
            prod.snd ≫ fstQ1.app m _ = α
        rw [h1, h2, Equiv.apply_symm_apply]
        have hleft : prod.lift (prod.map (𝟙 (cechComplex Z))
            ((Functor.const (SchFP S)ᵒᵖ).map
              (SSet.stdSimplex.{0}.map (SimplexCategory.const m.unop ⟨1⟩ 1))) ≫ H) prod.snd =
            𝟙 _ := by
          apply prod.hom_ext
          · refine (prod.lift_fst _ _).trans ?_
            refine Eq.trans ?_ (Category.id_comp prod.fst).symm
            have hlift1 : prod.map (𝟙 (cechComplex Z))
                ((Functor.const (SchFP S)ᵒᵖ).map
                  (SSet.stdSimplex.{0}.map (SimplexCategory.const m.unop ⟨1⟩ 1))) =
                prod.fst ≫ prod.lift (𝟙 (cechComplex Z)) constV1 := by
              apply prod.hom_ext
              · exact (prod.map_fst _ _).trans
                  ((Category.assoc _ _ _).trans (congrArg (prod.fst ≫ ·) (prod.lift_fst _ _))).symm
              · refine (prod.map_snd _ _).trans ?_
                refine Eq.trans ?_ (Category.assoc _ _ _).symm
                refine Eq.trans ?_ (congrArg (prod.fst ≫ ·) (prod.lift_snd _ _)).symm
                apply NatTrans.ext; funext U; apply NatTrans.ext; funext k
                apply ConcreteCategory.ext; apply DFunLike.ext; intro p
                rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
                    types_comp_apply, types_comp_apply]
                change ((SSet.stdSimplex.{0}.map (SimplexCategory.const m.unop ⟨1⟩ 1)).app k) _ =
                  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⟨1⟩ 1)
                rfl
            exact (congrArg (· ≫ H) hlift1).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (prod.fst ≫ ·) hH1).trans (Category.comp_id prod.fst)))
          · exact (prod.lift_snd _ _).trans (Category.id_comp prod.snd).symm
        exact (congrArg (· ≫ α) hleft).trans (Category.id_comp α)

/-! ## Section 1B: Discrete simplicial presheaves & `(Nis, 𝔸¹)`-locality -/

private abbrev discPSh {S : Scheme.{0}} (F : (SchFP S)ᵒᵖ ⥤ Type 0) : SimpPSh S :=
  F ⋙ Functor.const SimplexCategoryᵒᵖ

private lemma isProjFibrant_discPSh {S : Scheme.{0}} (F : (SchFP S)ᵒᵖ ⥤ Type 0) :
    IsProjFibrant (discPSh F) :=
  fun U => discSSet_kanComplex (F.obj (op U))

private lemma simpCategory_const_zero_eq_id :
    SimplexCategory.const (⟨0⟩ : SimplexCategory) ⟨0⟩ 0 = 𝟙 (⟨0⟩ : SimplexCategory) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

private def constDeltaVertex {S : Scheme.{0}} (A : SimpPSh S)
    (m : SimplexCategoryᵒᵖ) (i : Fin (m.unop.len + 1)) :
    A ⟶ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) where
  app _ := SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m.unop i))
  naturality _ _ _ := by simp [SSet.comp_const]

private lemma natTrans_app_apply {C : Type*} [Category C] {F G : C ⥤ Type u}
    {α β : F ⟶ G} (h : α = β) (X : C) (x : F.obj X) :
    α.app X x = β.app X x :=
  congrFun (congrArg (fun (t : F.obj X ⟶ G.obj X) => (t : F.obj X → G.obj X))
    (congrArg (fun (q : F ⟶ G) => q.app X) h)) x

private lemma simpPSh_app_apply {S : Scheme.{0}} {A B : SimpPSh S}
    {α β : A ⟶ B} (h : α = β) (U : (SchFP S)ᵒᵖ) (m : SimplexCategoryᵒᵖ) (x : (A.obj U).obj m) :
    ((α.app U).app m) x = ((β.app U).app m) x :=
  natTrans_app_apply (congrArg (fun (q : A ⟶ B) => q.app U) h) m x

private def ptwProd {S : Scheme.{0}} (K : SimpPSh S) (L : SSet.{0}) : SimpPSh S where
  obj U := {
    obj := fun k => (K.obj U).obj k × L.obj k
    map := fun φ => TypeCat.ofHom (Prod.map ((K.obj U).map φ) (L.map φ))
    map_id := fun k => ConcreteCategory.ext (DFunLike.ext _ _ fun p =>
      Prod.ext ((K.obj U).map_id_apply k p.1) (L.map_id_apply k p.2))
    map_comp := fun φ ψ => ConcreteCategory.ext (DFunLike.ext _ _ fun p =>
      Prod.ext ((K.obj U).map_comp_apply φ ψ p.1) (L.map_comp_apply φ ψ p.2)) }
  map f := {
    app := fun k => TypeCat.ofHom (Prod.map ((K.map f).app k) id)
    naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun p =>
      Prod.ext (by
        have h := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) ((K.map f).naturality φ)) p.1
        rw [types_comp_apply, types_comp_apply] at h
        exact h) rfl) }
  map_id U := NatTrans.ext (funext fun k => ConcreteCategory.ext (DFunLike.ext _ _ fun p =>
    Prod.ext (by
      have h := natTrans_app_apply (K.map_id U) k p.1
      rw [NatTrans.id_app, types_id_apply] at h
      exact h) rfl))
  map_comp f g := NatTrans.ext (funext fun k => ConcreteCategory.ext (DFunLike.ext _ _ fun p =>
    Prod.ext (by
      have h := natTrans_app_apply (K.map_comp f g) k p.1
      rw [NatTrans.comp_app, types_comp_apply] at h
      exact h) rfl))

private def ptwFst {S : Scheme.{0}} (K : SimpPSh S) (L : SSet.{0}) : ptwProd K L ⟶ K where
  app _ := { app := fun _ => TypeCat.ofHom Prod.fst, naturality := fun _ _ _ => rfl }
  naturality _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.ext (DFunLike.ext _ _ fun _ => rfl))

private def ptwSnd {S : Scheme.{0}} (K : SimpPSh S) (L : SSet.{0}) :
    ptwProd K L ⟶ (Functor.const (SchFP S)ᵒᵖ).obj L where
  app _ := { app := fun _ => TypeCat.ofHom Prod.snd, naturality := fun _ _ _ => rfl }
  naturality _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.ext (DFunLike.ext _ _ fun _ => rfl))

private noncomputable def ptwToProd {S : Scheme.{0}} (K : SimpPSh S) (L : SSet.{0}) :
    ptwProd K L ⟶ K ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L :=
  prod.lift (ptwFst K L) (ptwSnd K L)

private def fromPt0 {S : Scheme.{0}} {P : SimpPSh S} {U : (SchFP S)ᵒᵖ}
    (r : (P.obj U).obj (op ⟨0⟩)) : repSSet U.unop ⟶ P where
  app V := {
    app := fun k => TypeCat.ofHom (fun f : V.unop ⟶ U.unop =>
      (P.obj V).map (SimplexCategory.const k.unop ⟨0⟩ 0).op (((P.map f.op).app (op ⟨0⟩)) r))
    naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
      rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply]
      change (P.obj V).map (SimplexCategory.const m₂.unop ⟨0⟩ 0).op
          (((P.map f.op).app (op ⟨0⟩)) r) =
        (P.obj V).map φ ((P.obj V).map (SimplexCategory.const m₁.unop ⟨0⟩ 0).op
          (((P.map f.op).app (op ⟨0⟩)) r))
      rw [← (P.obj V).map_comp_apply]
      refine congrArg (fun (q : op ⟨0⟩ ⟶ m₂) => (P.obj V).map q _) (congrArg Quiver.Hom.op ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _))) }
  naturality V W g := NatTrans.ext (funext fun k =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply,
        TypeCat.ofHom_apply, TypeCat.ofHom_apply]
    change (P.obj W).map (SimplexCategory.const k.unop ⟨0⟩ 0).op
        (((P.map (g.unop ≫ f).op).app (op ⟨0⟩)) r) =
      ((P.map g).app k) ((P.obj V).map (SimplexCategory.const k.unop ⟨0⟩ 0).op
        (((P.map f.op).app (op ⟨0⟩)) r))
    have hnat := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      ((P.map g).naturality (SimplexCategory.const k.unop ⟨0⟩ 0).op))
      (((P.map f.op).app (op ⟨0⟩)) r)
    rw [types_comp_apply, types_comp_apply] at hnat
    rw [op_comp, P.map_comp, NatTrans.comp_app, types_comp_apply]
    exact hnat.symm))

private lemma fromPt0_eval {S : Scheme.{0}} {P : SimpPSh S} {U : (SchFP S)ᵒᵖ}
    (r : (P.obj U).obj (op ⟨0⟩)) :
    ((fromPt0 r).app U).app (op ⟨0⟩) (𝟙 U.unop) = r := by
  change (P.obj U).map (SimplexCategory.const ⟨0⟩ ⟨0⟩ 0).op
      (((P.map (𝟙 U.unop).op).app (op ⟨0⟩)) r) = r
  rw [simpCategory_const_zero_eq_id, op_id, op_id, (P.obj U).map_id_apply, P.map_id,
      NatTrans.id_app, types_id_apply]

private lemma fromPt0_comp {S : Scheme.{0}} {P Q : SimpPSh S} {U : (SchFP S)ᵒᵖ}
    (r : (P.obj U).obj (op ⟨0⟩)) (h : P ⟶ Q) :
    fromPt0 r ≫ h = fromPt0 ((h.app U).app (op ⟨0⟩) r) := by
  apply NatTrans.ext; funext V; apply NatTrans.ext; funext k
  apply ConcreteCategory.ext; apply DFunLike.ext; intro f
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
  change (h.app V).app k ((P.obj V).map (SimplexCategory.const k.unop ⟨0⟩ 0).op
      (((P.map f.op).app (op ⟨0⟩)) r)) =
    (Q.obj V).map (SimplexCategory.const k.unop ⟨0⟩ 0).op
      (((Q.map f.op).app (op ⟨0⟩)) ((h.app U).app (op ⟨0⟩) r))
  have h1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
    ((h.app V).naturality (SimplexCategory.const k.unop ⟨0⟩ 0).op)) (((P.map f.op).app (op ⟨0⟩)) r)
  rw [types_comp_apply, types_comp_apply] at h1
  have h2 := natTrans_app_apply (h.naturality f.op) (op ⟨0⟩) r
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h2
  exact h1.trans (congrArg ((Q.obj V).map (SimplexCategory.const k.unop ⟨0⟩ 0).op) h2)

private lemma ptwToProd_app_zero {S : Scheme.{0}} {A : SimpPSh S} {L : SSet.{0}}
    {U : (SchFP S)ᵒᵖ} (p : ((A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L).obj U).obj (op ⟨0⟩)) :
    ((ptwToProd A L).app U).app (op ⟨0⟩)
      (((prod.fst : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L ⟶ A).app U).app (op ⟨0⟩) p,
       ((prod.snd : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L ⟶
          (Functor.const (SchFP S)ᵒᵖ).obj L).app U).app (op ⟨0⟩) p) = p := by
  let a₀ := ((prod.fst : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L ⟶ A).app U).app (op ⟨0⟩) p
  let b₀ := ((prod.snd : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L ⟶
      (Functor.const (SchFP S)ᵒᵖ).obj L).app U).app (op ⟨0⟩) p
  let pair0 : ((ptwProd A L).obj U).obj (op ⟨0⟩) := (a₀, b₀)
  have hmor : fromPt0 (P := ptwProd A L) pair0 ≫ ptwToProd A L = fromPt0 p := by
    apply prod.hom_ext
    · rw [Category.assoc, ptwToProd, prod.lift_fst, fromPt0_comp, fromPt0_comp]; rfl
    · rw [Category.assoc, ptwToProd, prod.lift_snd, fromPt0_comp, fromPt0_comp]; rfl
  have hev := simpPSh_app_apply hmor U (op ⟨0⟩) (𝟙 U.unop)
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, fromPt0_eval, fromPt0_eval] at hev
  exact hev

private lemma ptwToProd_app_zero_lift {S : Scheme.{0}} {A : SimpPSh S} {L : SSet.{0}}
    {U : (SchFP S)ᵒᵖ} (c : A ⟶ (Functor.const (SchFP S)ᵒᵖ).obj L) (a₀ : (A.obj U).obj (op ⟨0⟩)) :
    ((ptwToProd A L).app U).app (op ⟨0⟩) (a₀, ((c.app U).app (op ⟨0⟩)) a₀) =
      ((prod.lift (𝟙 A) c : A ⟶ A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj L).app U).app (op ⟨0⟩) a₀ := by
  let pair0 : ((ptwProd A L).obj U).obj (op ⟨0⟩) := (a₀, ((c.app U).app (op ⟨0⟩)) a₀)
  have hmor : fromPt0 (P := ptwProd A L) pair0 ≫ ptwToProd A L =
      fromPt0 a₀ ≫ prod.lift (𝟙 A) c := by
    apply prod.hom_ext
    · rw [Category.assoc, ptwToProd, prod.lift_fst, Category.assoc, prod.lift_fst,
          Category.comp_id, fromPt0_comp]; rfl
    · rw [Category.assoc, ptwToProd, prod.lift_snd, Category.assoc, prod.lift_snd,
          fromPt0_comp, fromPt0_comp]; rfl
  have hev := simpPSh_app_apply hmor U (op ⟨0⟩) (𝟙 U.unop)
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      types_comp_apply, types_comp_apply, fromPt0_eval, fromPt0_eval] at hev
  exact hev

private noncomputable def discToSimpMap {S : Scheme.{0}} (A : SimpPSh S)
    (F : (SchFP S)ᵒᵖ ⥤ Type 0) :
    discSSet (A ⟶ discPSh F) ⟶ simpMap A (discPSh F) where
  app _ := TypeCat.ofHom (fun g => prod.fst ≫ g)
  naturality _ _ φ := ConcreteCategory.ext (DFunLike.ext _ _ fun g => by
    rw [types_comp_apply, types_comp_apply, discSSet_map_apply]
    change prod.fst ≫ g =
      prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫
        (prod.fst ≫ g)
    exact ((congrArg (· ≫ g) ((prod.map_fst (𝟙 A) _).trans (Category.comp_id _))).symm.trans
      (Category.assoc _ _ g)))

private noncomputable def simpMapToDisc {S : Scheme.{0}} (A : SimpPSh S)
    (F : (SchFP S)ᵒᵖ ⥤ Type 0) :
    simpMap A (discPSh F) ⟶ discSSet (A ⟶ discPSh F) where
  app m := TypeCat.ofHom (fun α => prod.lift (𝟙 A) (constDeltaVertex A m 0) ≫ α)
  naturality m₁ m₂ φ := ConcreteCategory.ext (DFunLike.ext _ _ fun α => by
    rw [types_comp_apply, types_comp_apply, discSSet_map_apply]
    change prod.lift (𝟙 A) (constDeltaVertex A m₂ 0) ≫
        (prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) ≫ α) =
      prod.lift (𝟙 A) (constDeltaVertex A m₁ 0) ≫ α
    let t₀ : Fin (m₁.unop.len + 1) := φ.unop.toOrderHom 0
    have hcomp : prod.lift (𝟙 A) (constDeltaVertex A m₂ 0) ≫
        prod.map (𝟙 A) ((Functor.const (SchFP S)ᵒᵖ).map (SSet.stdSimplex.{0}.map φ.unop)) =
        prod.lift (𝟙 A) (constDeltaVertex A m₁ t₀) := by
      apply prod.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.map_fst _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.lift_fst _ _)).trans
            ((Category.comp_id _).trans (prod.lift_fst _ _).symm))))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.map_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.lift_snd _ _)).trans ?_)))
        refine Eq.trans ?_ (prod.lift_snd _ _).symm
        apply NatTrans.ext; funext U; apply NatTrans.ext; funext k
        apply ConcreteCategory.ext; apply DFunLike.ext; intro a
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
        change SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.const k.unop m₂.unop 0 ≫ φ.unop) =
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop m₁.unop t₀)
        rfl
    refine (Category.assoc _ _ α).symm.trans ((congrArg (· ≫ α) hcomp).trans ?_)
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext k
    apply ConcreteCategory.ext; apply DFunLike.ext; intro a
    let g1 := (prod.lift (𝟙 A) (constDeltaVertex A m₁ t₀) ≫ α).app U
    let g0 := (prod.lift (𝟙 A) (constDeltaVertex A m₁ 0) ≫ α).app U
    change g1.app k a = g0.app k a
    rw [hom_discSSet_const_of_vertex g1 a, hom_discSSet_const_of_vertex g0 a]
    set a₀ : (A.obj U).obj (op ⟨0⟩) := (A.obj U).map (SimplexCategory.const ⟨0⟩ k.unop 0).op a
    let eHom : (⟨1⟩ : SimplexCategory) ⟶ m₁.unop :=
      SimplexCategory.Hom.mk ⟨fun t => if t.val = 0 then (0 : Fin (m₁.unop.len + 1)) else t₀, by
        intro t₁ t₂ hle; dsimp; split_ifs
        · exact le_rfl
        · exact Fin.zero_le _
        · omega
        · exact le_rfl⟩
    let a₁ : (A.obj U).obj (op ⟨1⟩) := (A.obj U).map (SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀
    let e₁ : (SSet.stdSimplex.{0}.obj m₁.unop).obj (op ⟨1⟩) := SSet.stdSimplex.objEquiv.symm eHom
    let γ : (ptwProd A (SSet.stdSimplex.{0}.obj m₁.unop)).obj U ⟶ discSSet (F.obj U) :=
      (ptwToProd A (SSet.stdSimplex.{0}.obj m₁.unop) ≫ α).app U
    let pair₁ : ((ptwProd A (SSet.stdSimplex.{0}.obj m₁.unop)).obj U).obj (op ⟨1⟩) := (a₁, e₁)
    have hγ0 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (γ.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op)) pair₁
    have hγ1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (γ.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op)) pair₁
    rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at hγ0 hγ1
    have ha1_0 : (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op a₁ = a₀ := by
      dsimp [a₁]
      rw [← (A.obj U).map_comp_apply]
      have hid : SimplexCategory.const ⟨0⟩ ⟨1⟩ 0 ≫ SimplexCategory.const ⟨1⟩ ⟨0⟩ 0 =
          𝟙 (⟨0⟩ : SimplexCategory) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      change (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0 ≫
          SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀ = a₀
      rw [hid, op_id, (A.obj U).map_id_apply]
    have ha1_1 : (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op a₁ = a₀ := by
      dsimp [a₁]
      rw [← (A.obj U).map_comp_apply]
      have hid : SimplexCategory.const ⟨0⟩ ⟨1⟩ 1 ≫ SimplexCategory.const ⟨1⟩ ⟨0⟩ 0 =
          𝟙 (⟨0⟩ : SimplexCategory) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      change (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1 ≫
          SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀ = a₀
      rw [hid, op_id, (A.obj U).map_id_apply]
    have he1_0 : (SSet.stdSimplex.{0}.obj m₁.unop).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e₁ =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m₁.unop 0) := by
      dsimp [e₁]; rw [SSet.stdSimplex.map_objEquiv_symm]; congr 1
    have he1_1 : (SSet.stdSimplex.{0}.obj m₁.unop).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e₁ =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m₁.unop t₀) := by
      dsimp [e₁]; rw [SSet.stdSimplex.map_objEquiv_symm]; congr 1
    have hpt_eq : ∀ i : Fin (m₁.unop.len + 1),
        ((ptwToProd A (SSet.stdSimplex.{0}.obj m₁.unop)).app U).app (op ⟨0⟩)
          (a₀, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m₁.unop i)) =
        ((prod.lift (𝟙 A) (constDeltaVertex A m₁ i)).app U).app (op ⟨0⟩) a₀ := fun i =>
      ptwToProd_app_zero_lift (constDeltaVertex A m₁ i) a₀
    have hv0 : γ.app (op ⟨0⟩) (a₀, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⟨0⟩ m₁.unop 0)) = g0.app (op ⟨0⟩) a₀ := by
      change (α.app U).app (op ⟨0⟩) (((ptwToProd A _).app U).app (op ⟨0⟩) _) =
        (α.app U).app (op ⟨0⟩) (((prod.lift (𝟙 A) (constDeltaVertex A m₁ 0)).app U).app (op ⟨0⟩) a₀)
      rw [hpt_eq 0]
    have hv1 : γ.app (op ⟨0⟩) (a₀, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⟨0⟩ m₁.unop t₀)) = g1.app (op ⟨0⟩) a₀ := by
      change (α.app U).app (op ⟨0⟩) (((ptwToProd A _).app U).app (op ⟨0⟩) _) =
        (α.app U).app (op ⟨0⟩)
          (((prod.lift (𝟙 A) (constDeltaVertex A m₁ t₀)).app U).app (op ⟨0⟩) a₀)
      rw [hpt_eq t₀]
    change γ.app (op ⟨0⟩) ((A.obj U).map _ a₁, (SSet.stdSimplex.{0}.obj m₁.unop).map _ e₁) =
      γ.app (op ⟨1⟩) (a₁, e₁) at hγ0 hγ1
    rw [ha1_0, he1_0, hv0] at hγ0
    rw [ha1_1, he1_1, hv1] at hγ1
    exact hγ1.trans hγ0.symm)

private lemma simpMapToDisc_isIso {S : Scheme.{0}} (A : SimpPSh S)
    (F : (SchFP S)ᵒᵖ ⥤ Type 0) : IsIso (simpMapToDisc A F) := by
  refine ⟨⟨discToSimpMap A F, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
    rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
    change prod.fst ≫ (prod.lift (𝟙 A) (constDeltaVertex A m 0) ≫ α) = α
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext k
    apply ConcreteCategory.ext; apply DFunLike.ext; intro p
    let fstP : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) ⟶ A := prod.fst
    let sndP : A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) ⟶
        (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop) := prod.snd
    let gL := (fstP ≫ (prod.lift (𝟙 A) (constDeltaVertex A m 0) ≫ α)).app U
    let gR := α.app U
    change gL.app k p = gR.app k p
    rw [hom_discSSet_const_of_vertex gL p, hom_discSSet_const_of_vertex gR p]
    set p₀ := ((A ⨯ (Functor.const (SchFP S)ᵒᵖ).obj (SSet.stdSimplex.{0}.obj m.unop)).obj U).map
      (SimplexCategory.const ⟨0⟩ k.unop 0).op p
    let a₀ : (A.obj U).obj (op ⟨0⟩) := (fstP.app U).app (op ⟨0⟩) p₀
    let b₀ : (SSet.stdSimplex.{0}.obj m.unop).obj (op ⟨0⟩) := (sndP.app U).app (op ⟨0⟩) p₀
    let t₀ : Fin (m.unop.len + 1) := (SSet.stdSimplex.objEquiv b₀).toOrderHom 0
    have hb₀ : b₀ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m.unop t₀) := by
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext t
      have ht : t = 0 := Fin.ext (by dsimp at *; omega)
      subst ht; rfl
    let eHom : (⟨1⟩ : SimplexCategory) ⟶ m.unop :=
      SimplexCategory.Hom.mk ⟨fun t => if t.val = 0 then (0 : Fin (m.unop.len + 1)) else t₀, by
        intro t₁ t₂ hle; dsimp; split_ifs
        · exact le_rfl
        · exact Fin.zero_le _
        · omega
        · exact le_rfl⟩
    let a₁ : (A.obj U).obj (op ⟨1⟩) := (A.obj U).map (SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀
    let e₁ : (SSet.stdSimplex.{0}.obj m.unop).obj (op ⟨1⟩) := SSet.stdSimplex.objEquiv.symm eHom
    let γ : (ptwProd A (SSet.stdSimplex.{0}.obj m.unop)).obj U ⟶ discSSet (F.obj U) :=
      (ptwToProd A (SSet.stdSimplex.{0}.obj m.unop) ≫ α).app U
    let pair₁ : ((ptwProd A (SSet.stdSimplex.{0}.obj m.unop)).obj U).obj (op ⟨1⟩) := (a₁, e₁)
    have hγ0 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (γ.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op)) pair₁
    have hγ1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
      (γ.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op)) pair₁
    rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at hγ0 hγ1
    have ha1_0 : (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op a₁ = a₀ := by
      dsimp [a₁]
      rw [← (A.obj U).map_comp_apply]
      have hid : SimplexCategory.const ⟨0⟩ ⟨1⟩ 0 ≫ SimplexCategory.const ⟨1⟩ ⟨0⟩ 0 =
          𝟙 (⟨0⟩ : SimplexCategory) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      change (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0 ≫
          SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀ = a₀
      rw [hid, op_id, (A.obj U).map_id_apply]
    have ha1_1 : (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op a₁ = a₀ := by
      dsimp [a₁]
      rw [← (A.obj U).map_comp_apply]
      have hid : SimplexCategory.const ⟨0⟩ ⟨1⟩ 1 ≫ SimplexCategory.const ⟨1⟩ ⟨0⟩ 0 =
          𝟙 (⟨0⟩ : SimplexCategory) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _))
      change (A.obj U).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1 ≫
          SimplexCategory.const ⟨1⟩ ⟨0⟩ 0).op a₀ = a₀
      rw [hid, op_id, (A.obj U).map_id_apply]
    have he1_0 : (SSet.stdSimplex.{0}.obj m.unop).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op e₁ =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m.unop 0) := by
      dsimp [e₁]; rw [SSet.stdSimplex.map_objEquiv_symm]; congr 1
    have he1_1 : (SSet.stdSimplex.{0}.obj m.unop).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op e₁ =
        b₀ := by
      rw [hb₀]; dsimp [e₁]; rw [SSet.stdSimplex.map_objEquiv_symm]; congr 1
    have hptR : ((ptwToProd A (SSet.stdSimplex.{0}.obj m.unop)).app U).app (op ⟨0⟩) (a₀, b₀) = p₀ :=
      ptwToProd_app_zero p₀
    have hptL : ((ptwToProd A (SSet.stdSimplex.{0}.obj m.unop)).app U).app (op ⟨0⟩)
        (a₀, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⟨0⟩ m.unop 0)) =
        ((fstP ≫ prod.lift (𝟙 A) (constDeltaVertex A m 0)).app U).app (op ⟨0⟩) p₀ :=
      ptwToProd_app_zero_lift (constDeltaVertex A m 0) a₀
    change γ.app (op ⟨0⟩) ((A.obj U).map _ a₁, (SSet.stdSimplex.{0}.obj m.unop).map _ e₁) =
      γ.app (op ⟨1⟩) (a₁, e₁) at hγ0 hγ1
    rw [ha1_0, he1_0] at hγ0
    rw [ha1_1, he1_1] at hγ1
    have hL : γ.app (op ⟨0⟩) (a₀, SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⟨0⟩ m.unop 0)) = gL.app (op ⟨0⟩) p₀ := by
      change (α.app U).app (op ⟨0⟩) (((ptwToProd A _).app U).app (op ⟨0⟩) _) =
        (α.app U).app (op ⟨0⟩) (((prod.fst ≫ prod.lift (𝟙 A) (constDeltaVertex A m 0)).app U).app
          (op ⟨0⟩) p₀)
      rw [hptL]
    have hR : γ.app (op ⟨0⟩) (a₀, b₀) = gR.app (op ⟨0⟩) p₀ := by
      change (α.app U).app (op ⟨0⟩) (((ptwToProd A _).app U).app (op ⟨0⟩) _) = _
      rw [hptR]
    rw [← hL, hγ0, ← hγ1, hR]
  · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro g
    rw [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply]
    change prod.lift (𝟙 A) (constDeltaVertex A m 0) ≫ (prod.fst ≫ g) = g
    exact (Category.assoc _ _ g).symm.trans
      ((congrArg (· ≫ g) (prod.lift_fst _ _)).trans (Category.id_comp g))

private lemma homDiscSSet_bijective_of_isSSetWeakEquiv {K L : SSet.{u}} {f : K ⟶ L}
    (hf : IsSSetWeakEquiv f) (α : Type u) :
    Function.Bijective (fun g : L ⟶ discSSet α => f ≫ g) := by
  have hπ := isSSetWeakEquiv_mapπ₀_bijective hf
  have hpre : Function.Bijective (fun φ : L.π₀ → α => φ ∘ SSet.mapπ₀ f) := by
    let e := Equiv.ofBijective _ hπ
    refine ⟨fun φ₁ φ₂ h => funext fun y => ?_, fun ψ => ⟨ψ ∘ e.symm, funext fun x => ?_⟩⟩
    · have := congrFun h (e.symm y)
      change φ₁ (e (e.symm y)) = φ₂ (e (e.symm y)) at this
      rwa [e.apply_symm_apply] at this
    · change ψ (e.symm (e x)) = ψ x; rw [e.symm_apply_apply]
  have hcomm : (fun g : L ⟶ discSSet α => f ≫ g) =
      (homDiscSSetEquivπ₀ K α).symm ∘ (fun φ : L.π₀ → α => φ ∘ SSet.mapπ₀ f) ∘
        (homDiscSSetEquivπ₀ L α) := by
    funext g
    apply (homDiscSSetEquivπ₀ K α).injective
    change (homDiscSSetEquivπ₀ K α) (f ≫ g) =
      (homDiscSSetEquivπ₀ K α) ((homDiscSSetEquivπ₀ K α).symm _)
    rw [Equiv.apply_symm_apply]
    funext q
    induction q using SSet.π₀.rec with
    | _ x =>
      change (homDiscSSetEquivπ₀ K α) (f ≫ g) (SSet.π₀.mk x) =
        (homDiscSSetEquivπ₀ L α) g (SSet.mapπ₀ f (SSet.π₀.mk x))
      rw [SSet.mapπ₀_mk]
      rfl
  rw [hcomm]
  exact (homDiscSSetEquivπ₀ K α).symm.bijective.comp
    (hpre.comp (homDiscSSetEquivπ₀ L α).bijective)

private lemma homDiscPSh_bijective_of_isObjWeakEquiv {S : Scheme.{0}} {QA A : SimpPSh S}
    (q : QA ⟶ A) (hq : IsObjWeakEquiv q) (F : (SchFP S)ᵒᵖ ⥤ Type 0) :
    Function.Bijective (fun g : A ⟶ discPSh F => q ≫ g) := by
  constructor
  · intro g₁ g₂ hg
    apply NatTrans.ext; funext U
    have hbij := homDiscSSet_bijective_of_isSSetWeakEquiv (hq U.unop) (F.obj U)
    exact hbij.1 (congrArg (fun t => t.app U) hg)
  · intro h
    have hex : ∀ U : (SchFP S)ᵒᵖ, ∃ gU : A.obj U ⟶ discSSet (F.obj U),
        q.app U ≫ gU = h.app U :=
      fun U => (homDiscSSet_bijective_of_isSSetWeakEquiv (hq U.unop) (F.obj U)).2 (h.app U)
    choose gApp hgApp using hex
    refine ⟨{
      app := gApp
      naturality := fun U V f => by
        have hinj := (homDiscSSet_bijective_of_isSSetWeakEquiv (hq U.unop) (F.obj V)).1
        apply hinj
        calc q.app U ≫ A.map f ≫ gApp V
            = (q.app U ≫ A.map f) ≫ gApp V := (Category.assoc _ _ _).symm
          _ = (QA.map f ≫ q.app V) ≫ gApp V := congrArg (· ≫ gApp V) (q.naturality f).symm
          _ = QA.map f ≫ q.app V ≫ gApp V := Category.assoc _ _ _
          _ = QA.map f ≫ h.app V := congrArg (QA.map f ≫ ·) (hgApp V)
          _ = h.app U ≫ (discPSh F).map f := h.naturality f
          _ = (q.app U ≫ gApp U) ≫ (discPSh F).map f := congrArg (· ≫ _) (hgApp U).symm
          _ = q.app U ≫ gApp U ≫ (discPSh F).map f := Category.assoc _ _ _ }, ?_⟩
    apply NatTrans.ext; funext U
    exact hgApp U

private lemma isDerivedMapEquiv_discPSh_of_bijective {S : Scheme.{0}} {A B : SimpPSh S}
    (f : A ⟶ B) (F : (SchFP S)ᵒᵖ ⥤ Type 0)
    (hf : Function.Bijective (fun g : B ⟶ discPSh F => f ≫ g)) :
    IsDerivedMapEquiv f (discPSh F) := by
  intro QA QB qA qB f' _ _ hqA hqB hcomm
  have hqA_bij := homDiscPSh_bijective_of_isObjWeakEquiv qA hqA F
  have hqB_bij := homDiscPSh_bijective_of_isObjWeakEquiv qB hqB F
  have hf'_bij : Function.Bijective (fun g : QB ⟶ discPSh F => f' ≫ g) := by
    have hcomp : (fun g : B ⟶ discPSh F => f' ≫ qB ≫ g) =
        (fun g : B ⟶ discPSh F => qA ≫ f ≫ g) := by
      funext g
      rw [← Category.assoc, ← Category.assoc, hcomm]
    have h1 : Function.Bijective (fun g : B ⟶ discPSh F => f' ≫ qB ≫ g) := by
      rw [hcomp]
      exact hqA_bij.comp hf
    let eB := Equiv.ofBijective _ hqB_bij
    have h2 : (fun g : QB ⟶ discPSh F => f' ≫ g) =
        (fun g : B ⟶ discPSh F => f' ≫ qB ≫ g) ∘ eB.symm := by
      funext g; change f' ≫ g = f' ≫ (eB (eB.symm g)); rw [eB.apply_symm_apply]
    rw [h2]
    exact h1.comp eB.symm.bijective
  let dMap : discSSet (QB ⟶ discPSh F) ⟶ discSSet (QA ⟶ discPSh F) := {
    app := fun _ => TypeCat.ofHom (fun g => f' ≫ g)
    naturality := fun _ _ _ => rfl }
  have hsq : simpMapPrecomp f' (discPSh F) ≫ simpMapToDisc QA F =
      simpMapToDisc QB F ≫ dMap := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
    change prod.lift (𝟙 QA) (constDeltaVertex QA m 0) ≫ (prod.map f' (𝟙 _) ≫ α) =
      f' ≫ (prod.lift (𝟙 QB) (constDeltaVertex QB m 0) ≫ α)
    refine (Category.assoc _ _ α).symm.trans ((congrArg (· ≫ α) ?_).trans (Category.assoc _ _ α))
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.id_comp,
          Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.comp_id,
          Category.assoc, prod.lift_snd]
      apply NatTrans.ext; funext U
      simp [constDeltaVertex, SSet.comp_const]
  have hdIso : IsIso dMap := by
    let e := Equiv.ofBijective _ hf'_bij
    refine ⟨⟨{ app := fun _ => TypeCat.ofHom e.symm, naturality := fun _ _ _ => rfl }, ?_, ?_⟩⟩
    · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro g
      exact e.symm_apply_apply g
    · apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro g
      exact e.apply_symm_apply g
  have := simpMapToDisc_isIso QA F
  have := simpMapToDisc_isIso QB F
  have := hdIso
  have hpreIso : IsIso (simpMapPrecomp f' (discPSh F)) := by
    have heq : simpMapPrecomp f' (discPSh F) =
        simpMapToDisc QB F ≫ dMap ≫ inv (simpMapToDisc QA F) := by
      rw [← Category.assoc, ← hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  exact isSSetWeakEquiv_of_isIso (simpMapPrecomp f' (discPSh F))

private def yonedaDiscPShEquiv {S : Scheme.{0}} (V : SchFP S) (F : (SchFP S)ᵒᵖ ⥤ Type 0) :
    (repSSet V ⟶ discPSh F) ≃ F.obj (op V) where
  toFun g := ((g.app (op V)).app (op ⟨0⟩)) (𝟙 V)
  invFun s := {
    app := fun U => {
      app := fun _ => TypeCat.ofHom (fun f : U.unop ⟶ V => F.map f.op s)
      naturality := fun _ _ _ => rfl }
    naturality := fun U W h => NatTrans.ext (funext fun _ =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply,
            TypeCat.ofHom_apply, TypeCat.ofHom_apply]
        change F.map (h.unop ≫ f).op s = F.map h (F.map f.op s)
        rw [op_comp, F.map_comp_apply]; rfl)) }
  left_inv g := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext m
    apply ConcreteCategory.ext; apply DFunLike.ext; intro f
    rw [TypeCat.ofHom_apply]
    have h1 := hom_discSSet_const_of_vertex (g.app U) (n := m) f
    change (g.app U).app m f = (g.app U).app (op ⟨0⟩) f at h1
    have h2 := natTrans_app_apply (g.naturality f.op) (op ⟨0⟩) (𝟙 V)
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h2
    change (g.app U).app (op ⟨0⟩) (f ≫ 𝟙 V) = F.map f.op (((g.app (op V)).app (op ⟨0⟩)) (𝟙 V)) at h2
    rw [Category.comp_id] at h2
    rw [h1, h2]
  right_inv s := by
    change F.map (𝟙 V).op s = s
    rw [op_id, F.map_id_apply]

private lemma isDerivedMapEquiv_a1_of_a1Inv {S : Scheme.{0}} (F : (SchFP S)ᵒᵖ ⥤ Type 0)
    (hA1 : ∀ ⦃U V : SchFP S⦄ (p : U ⟶ V), IsA1Projection p → Function.Bijective (F.map p.op))
    {U V : SchFP S} (p : U ⟶ V) (hp : IsA1Projection p) :
    IsDerivedMapEquiv (repSSetMap p) (discPSh F) := by
  apply isDerivedMapEquiv_discPSh_of_bijective
  have hcomm : (fun g : repSSet V ⟶ discPSh F => repSSetMap p ≫ g) =
      (yonedaDiscPShEquiv U F).symm ∘ F.map p.op ∘ (yonedaDiscPShEquiv V F) := by
    funext g
    apply (yonedaDiscPShEquiv U F).injective
    change (yonedaDiscPShEquiv U F) (repSSetMap p ≫ g) =
      (yonedaDiscPShEquiv U F) ((yonedaDiscPShEquiv U F).symm _)
    rw [Equiv.apply_symm_apply]
    dsimp [yonedaDiscPShEquiv]
    rw [Category.id_comp]
    have h := natTrans_app_apply (g.naturality p.op) (op ⟨0⟩) (𝟙 V)
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
    change (g.app (op U)).app (op ⟨0⟩) (p ≫ 𝟙 V) =
      F.map p.op (((g.app (op V)).app (op ⟨0⟩)) (𝟙 V)) at h
    rw [Category.comp_id] at h
    exact h
  rw [hcomm]
  exact (yonedaDiscPShEquiv U F).symm.bijective.comp
    ((hA1 p hp).comp (yonedaDiscPShEquiv V F).bijective)

private lemma isDerivedMapEquiv_hypercover_of_isSheaf {S : Scheme.{0}}
    (F : (SchFP S)ᵒᵖ ⥤ Type 0) (hF : Presieve.IsSheaf (nisnevichTopology S) F)
    {V : SchFP S} {U : SimpPSh S} (p : U ⟶ repSSet V) (hp : IsNisnevichHypercover p) :
    IsDerivedMapEquiv p (discPSh F) := by
  apply isDerivedMapEquiv_discPSh_of_bijective
  let φ : F.obj (op V) → (U ⟶ discPSh F) := fun s => p ≫ (yonedaDiscPShEquiv V F).symm s
  suffices hφ : Function.Bijective φ by
    have heq : (fun g : repSSet V ⟶ discPSh F => p ≫ g) = φ ∘ yonedaDiscPShEquiv V F := by
      funext g; dsimp [φ]; rw [Equiv.symm_apply_apply]
    rw [heq]
    exact hφ.comp (yonedaDiscPShEquiv V F).bijective
  -- Empty boundary map for n = 0
  have hbd0_empty : ∀ (m : SimplexCategoryᵒᵖ), IsEmpty ((SSet.boundary.{0} 0).toSSet.obj m) := by
    intro m; refine ⟨fun x => ?_⟩
    rcases x with ⟨x1, hx⟩
    rw [SSet.boundary_zero] at hx
    exact hx
  let id0 : (SSet.stdSimplex.{0}.obj ⟨0⟩).obj (op ⟨0⟩) :=
    SSet.stdSimplex.objEquiv.symm (𝟙 (⟨0⟩ : SimplexCategory))
  -- n = 0 lifting helper
  have hcover0 : ∃ R ∈ nisnevichTopology S V,
      ∀ ⦃W : SchFP S⦄ (f : W ⟶ V), R f →
        ∃ u₀ : (U.obj (op W)).obj (op ⟨0⟩), ((p.app (op W)).app (op ⟨0⟩)) u₀ = f := by
    let β0 : (SSet.boundary.{0} 0).toSSet ⟶ U.obj (op V) := {
      app := fun m => TypeCat.ofHom (fun x => (hbd0_empty m).elim x)
      naturality := fun m₁ _ _ => ConcreteCategory.ext (DFunLike.ext _ _ fun x =>
        (hbd0_empty m₁).elim x) }
    have hβ0 : β0 ≫ p.app (op V) = SSet.const (Y := (repSSet V).obj (op V)) (𝟙 V) := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
      exact (hbd0_empty m).elim x
    rcases hp 0 V (𝟙 V) β0 hβ0 with ⟨R, hR, hRlift⟩
    refine ⟨R, hR, fun W f hf => ?_⟩
    rcases hRlift f hf with ⟨u, _, hu⟩
    refine ⟨u.app (op ⟨0⟩) id0, ?_⟩
    have hev := natTrans_app_apply hu (op ⟨0⟩) id0
    rw [NatTrans.comp_app, types_comp_apply] at hev
    change ((p.app (op W)).app (op ⟨0⟩)) (u.app (op ⟨0⟩) id0) = f ≫ 𝟙 V at hev
    rw [Category.comp_id] at hev
    exact hev
  constructor
  · -- Injectivity of φ
    intro s₁ s₂ hs
    rcases hcover0 with ⟨R, hR, hRlift⟩
    apply (hF R hR).isSeparatedFor.ext
    intro W f hf
    rcases hRlift f hf with ⟨u₀, hu₀⟩
    have hev := simpPSh_app_apply hs (op W) (op ⟨0⟩) u₀
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
        types_comp_apply, types_comp_apply] at hev
    change F.map (((p.app (op W)).app (op ⟨0⟩)) u₀).op s₁ =
      F.map (((p.app (op W)).app (op ⟨0⟩)) u₀).op s₂ at hev
    rwa [hu₀] at hev
  · -- Surjectivity of φ
    intro g
    -- Key claim: any two 0-simplices over the same v : T ⟶ V have the same g-value
    have hclaim : ∀ (T : SchFP S) (u₀ u₁ : (U.obj (op T)).obj (op ⟨0⟩)),
        ((p.app (op T)).app (op ⟨0⟩)) u₀ = ((p.app (op T)).app (op ⟨0⟩)) u₁ →
        ((g.app (op T)).app (op ⟨0⟩)) u₀ = ((g.app (op T)).app (op ⟨0⟩)) u₁ := by
      intro T u₀ u₁ hp_eq
      set v : T ⟶ V := ((p.app (op T)).app (op ⟨0⟩)) u₀
      have hconst_bd1 : ∀ (m : SimplexCategoryᵒᵖ) (x : (SSet.boundary.{0} 1).toSSet.obj m),
          ∀ j : Fin (m.unop.len + 1),
            (SSet.stdSimplex.objEquiv x.1).toOrderHom j =
              (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
        intro m x j
        rcases x with ⟨x1, hx⟩
        dsimp
        rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
        rcases hx with ⟨k, hk⟩
        rw [SSet.stdSimplex.mem_face_iff] at hk
        have hkj := hk j
        have hk0 := hk 0
        simp only [Finset.mem_compl, Finset.mem_singleton] at hkj hk0
        have hltj : ((SSet.stdSimplex.objEquiv x1).toOrderHom j).val < 2 :=
          ((SSet.stdSimplex.objEquiv x1).toOrderHom j).isLt
        have hlt0 : ((SSet.stdSimplex.objEquiv x1).toOrderHom 0).val < 2 :=
          ((SSet.stdSimplex.objEquiv x1).toOrderHom 0).isLt
        have hnej : ((SSet.stdSimplex.objEquiv x1).toOrderHom j).val ≠ k.val :=
          fun h => hkj (Fin.ext h)
        have hne0 : ((SSet.stdSimplex.objEquiv x1).toOrderHom 0).val ≠ k.val :=
          fun h => hk0 (Fin.ext h)
        exact Fin.ext (by omega)
      let β1 : (SSet.boundary.{0} 1).toSSet ⟶ U.obj (op T) := {
        app := fun m => TypeCat.ofHom (fun x =>
          (U.obj (op T)).map (SimplexCategory.const m.unop ⟨0⟩ 0).op
            (if ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0).val = 0 then u₀ else u₁))
        naturality := fun m₁ m₂ ψ => ConcreteCategory.ext (DFunLike.ext _ _ fun x => by
          rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply]
          have hval : (SSet.stdSimplex.objEquiv
              (((SSet.boundary.{0} 1).toSSet.map ψ x).1)).toOrderHom 0 =
              (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
            have hmap : SSet.stdSimplex.objEquiv (((SSet.boundary.{0} 1).toSSet.map ψ x).1) =
                ψ.unop ≫ SSet.stdSimplex.objEquiv x.1 := stdSimplex_objEquiv_map ψ x.1
            rw [hmap]
            exact hconst_bd1 m₁ x (ψ.unop.toOrderHom 0)
          rw [hval, ← (U.obj (op T)).map_comp_apply]
          refine congrArg (fun (q : op ⟨0⟩ ⟶ m₂) => (U.obj (op T)).map q _)
            (congrArg Quiver.Hom.op ?_)
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
            Subsingleton.elim (α := Fin 1) _ _))) }
      have hβ1 : β1 ≫ p.app (op T) = SSet.const (Y := (repSSet V).obj (op T)) v := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro x
        rw [NatTrans.comp_app, types_comp_apply, TypeCat.ofHom_apply]
        have hnat := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
          ((p.app (op T)).naturality (SimplexCategory.const m.unop ⟨0⟩ 0).op))
          (if ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0).val = 0 then u₀ else u₁)
        rw [types_comp_apply, types_comp_apply] at hnat
        refine hnat.trans ?_
        change ((p.app (op T)).app (op ⟨0⟩)) _ = v
        split_ifs
        · rfl
        · exact hp_eq.symm
      rcases hp 1 T v β1 hβ1 with ⟨R, hR, hRlift⟩
      apply (hF R hR).isSeparatedFor.ext
      intro W f hf
      rcases hRlift f hf with ⟨u, hu_bd, _⟩
      let bv0 : (SSet.boundary.{0} 1).toSSet.obj (op ⟨0⟩) :=
        ⟨delta1Vertex 0, by
          rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨1, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff]
          intro j; simp only [Finset.mem_compl, Finset.mem_singleton]
          exact Fin.zero_ne_one⟩
      let bv1 : (SSet.boundary.{0} 1).toSSet.obj (op ⟨0⟩) :=
        ⟨delta1Vertex 1, by
          rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          refine ⟨0, ?_⟩
          rw [SSet.stdSimplex.mem_face_iff]
          intro j; simp only [Finset.mem_compl, Finset.mem_singleton]
          exact Fin.zero_ne_one.symm⟩
      let id1 : (SSet.stdSimplex.{0}.obj ⟨1⟩).obj (op ⟨1⟩) :=
        SSet.stdSimplex.objEquiv.symm (𝟙 (⟨1⟩ : SimplexCategory))
      let ug : SSet.stdSimplex.{0}.obj ⟨1⟩ ⟶ discSSet (F.obj (op W)) := u ≫ g.app (op W)
      have hug0 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (ug.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op)) id1
      have hug1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (ug.naturality (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op)) id1
      rw [types_comp_apply, types_comp_apply, discSSet_map_apply] at hug0 hug1
      have hid1_0 : (SSet.stdSimplex.{0}.obj ⟨1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 0).op id1 =
          bv0.1 := by
        dsimp [id1, bv0, delta1Vertex]
        rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]; rfl
      have hid1_1 : (SSet.stdSimplex.{0}.obj ⟨1⟩).map (SimplexCategory.const ⟨0⟩ ⟨1⟩ 1).op id1 =
          bv1.1 := by
        dsimp [id1, bv1, delta1Vertex]
        rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]; rfl
      have hu0 : u.app (op ⟨0⟩) bv0.1 = ((U.map f.op).app (op ⟨0⟩)) u₀ := by
        have h := natTrans_app_apply hu_bd (op ⟨0⟩) bv0
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        change u.app (op ⟨0⟩) bv0.1 = ((U.map f.op).app (op ⟨0⟩))
          ((U.obj (op T)).map (SimplexCategory.const ⟨0⟩ ⟨0⟩ 0).op u₀) at h
        rw [simpCategory_const_zero_eq_id, op_id, (U.obj (op T)).map_id_apply] at h
        exact h
      have hu1 : u.app (op ⟨0⟩) bv1.1 = ((U.map f.op).app (op ⟨0⟩)) u₁ := by
        have h := natTrans_app_apply hu_bd (op ⟨0⟩) bv1
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        change u.app (op ⟨0⟩) bv1.1 = ((U.map f.op).app (op ⟨0⟩))
          ((U.obj (op T)).map (SimplexCategory.const ⟨0⟩ ⟨0⟩ 0).op u₁) at h
        rw [simpCategory_const_zero_eq_id, op_id, (U.obj (op T)).map_id_apply] at h
        exact h
      have hgnat : ∀ w : (U.obj (op T)).obj (op ⟨0⟩),
          ((g.app (op W)).app (op ⟨0⟩)) (((U.map f.op).app (op ⟨0⟩)) w) =
            F.map f.op (((g.app (op T)).app (op ⟨0⟩)) w) := by
        intro w
        have h := natTrans_app_apply (g.naturality f.op) (op ⟨0⟩) w
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        exact h
      have hval_eq : ug.app (op ⟨0⟩) bv0.1 = ug.app (op ⟨0⟩) bv1.1 := by
        rw [← hid1_0, ← hid1_1, hug0, hug1]
      change ((g.app (op W)).app (op ⟨0⟩)) (u.app (op ⟨0⟩) bv0.1) =
        ((g.app (op W)).app (op ⟨0⟩)) (u.app (op ⟨0⟩) bv1.1) at hval_eq
      rw [hu0, hu1, hgnat u₀, hgnat u₁] at hval_eq
      exact hval_eq
    -- Amalgamate g along the n = 0 cover R of V
    rcases hcover0 with ⟨R, hR, hRlift⟩
    let xFam : Presieve.FamilyOfElements F (R : Presieve V) :=
      fun W f hf => ((g.app (op W)).app (op ⟨0⟩)) (hRlift f hf).choose
    have hxCompat : xFam.Compatible := by
      intro W₁ W₂ Z h₁ h₂ f₁ f₂ hf₁ hf₂ hcomm
      have hgnat1 : F.map h₁.op (xFam f₁ hf₁) =
          ((g.app (op Z)).app (op ⟨0⟩)) (((U.map h₁.op).app (op ⟨0⟩)) (hRlift f₁ hf₁).choose) := by
        have h := natTrans_app_apply (g.naturality h₁.op) (op ⟨0⟩) (hRlift f₁ hf₁).choose
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        exact h.symm
      have hgnat2 : F.map h₂.op (xFam f₂ hf₂) =
          ((g.app (op Z)).app (op ⟨0⟩)) (((U.map h₂.op).app (op ⟨0⟩)) (hRlift f₂ hf₂).choose) := by
        have h := natTrans_app_apply (g.naturality h₂.op) (op ⟨0⟩) (hRlift f₂ hf₂).choose
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        exact h.symm
      rw [hgnat1, hgnat2]
      apply hclaim
      have hp1 : ((p.app (op Z)).app (op ⟨0⟩))
          (((U.map h₁.op).app (op ⟨0⟩)) (hRlift f₁ hf₁).choose) = h₁ ≫ f₁ := by
        have h := natTrans_app_apply (p.naturality h₁.op) (op ⟨0⟩) (hRlift f₁ hf₁).choose
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        rw [h, (hRlift f₁ hf₁).choose_spec]; rfl
      have hp2 : ((p.app (op Z)).app (op ⟨0⟩))
          (((U.map h₂.op).app (op ⟨0⟩)) (hRlift f₂ hf₂).choose) = h₂ ≫ f₂ := by
        have h := natTrans_app_apply (p.naturality h₂.op) (op ⟨0⟩) (hRlift f₂ hf₂).choose
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
        rw [h, (hRlift f₂ hf₂).choose_spec]; rfl
      rw [hp1, hp2, hcomm]
    let s : F.obj (op V) := (hF R hR).amalgamate xFam hxCompat
    refine ⟨s, ?_⟩
    apply NatTrans.ext; funext T; apply NatTrans.ext; funext m
    apply ConcreteCategory.ext; apply DFunLike.ext; intro u
    rw [hom_discSSet_const_of_vertex ((φ s).app T) u, hom_discSSet_const_of_vertex (g.app T) u]
    set u₀ : (U.obj T).obj (op ⟨0⟩) := (U.obj T).map (SimplexCategory.const ⟨0⟩ m.unop 0).op u
    set v : T.unop ⟶ V := ((p.app T).app (op ⟨0⟩)) u₀
    change F.map v.op s = ((g.app T).app (op ⟨0⟩)) u₀
    have hR' : Sieve.pullback v R ∈ nisnevichTopology S T.unop :=
      (nisnevichTopology S).pullback_stable v hR
    apply (hF (Sieve.pullback v R) hR').isSeparatedFor.ext
    intro W f hf
    have hfv : R (f ≫ v) := hf
    have hglue := (hF R hR).valid_glue hxCompat (f ≫ v) hfv
    rw [← F.map_comp_apply, ← op_comp, hglue]
    dsimp [xFam]
    have hgnat : F.map f.op (((g.app T).app (op ⟨0⟩)) u₀) =
        ((g.app (op W)).app (op ⟨0⟩)) (((U.map f.op).app (op ⟨0⟩)) u₀) := by
      have h := natTrans_app_apply (g.naturality f.op) (op ⟨0⟩) u₀
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
      exact h.symm
    rw [hgnat]
    apply hclaim
    have hp_u : ((p.app (op W)).app (op ⟨0⟩)) (((U.map f.op).app (op ⟨0⟩)) u₀) = f ≫ v := by
      have h := natTrans_app_apply (p.naturality f.op) (op ⟨0⟩) u₀
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
      rw [h]; rfl
    rw [(hRlift (f ≫ v) hfv).choose_spec, hp_u]

/-! ## Section 3A: Commutative algebra for étale reducedness & `𝔸¹`-invariance -/

private lemma isReduced_of_sq_eq_zero (R : Type*) [CommRing R]
    (h : ∀ x : R, x * x = 0 → x = 0) : _root_.IsReduced R := by
  constructor
  intro x ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero =>
      rw [pow_zero] at hn
      simpa [hn] using (mul_one x).symm
    | succ k =>
      cases k with
      | zero => simpa using hn
      | succ m =>
        have hlt : (m + 2 + 1) / 2 < m + 2 := by omega
        have h2ge : m + 2 ≤ 2 * ((m + 2 + 1) / 2) := by omega
        have hsq : x ^ ((m + 2 + 1) / 2) * x ^ ((m + 2 + 1) / 2) = 0 := by
          rw [← pow_add, ← two_mul]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2ge
          rw [hd, pow_add, hn, zero_mul]
        exact ih _ hlt x (h _ hsq)

private lemma flat_localHom_injective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hflat : φ.Flat) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let _ : Algebra A B := φ.toAlgebra
  have : Module.Flat A B := hflat
  let J : Ideal A := LinearMap.ker (LinearMap.mulLeft A a)
  by_contra ha0
  have hJtop : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ J := by rw [htop]; trivial
    change a * 1 = 0 at h1
    rw [mul_one] at h1
    exact ha0 h1
  have hJmax : J ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal hJtop
  have hexact : Function.Exact (J.subtype : J →ₗ[A] A) (LinearMap.mulLeft A a) := by
    intro x
    change x ∈ LinearMap.ker (LinearMap.mulLeft A a) ↔ x ∈ Set.range J.subtype
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
  have hlex := Module.Flat.lTensor_exact B hexact
  have hzero : (LinearMap.lTensor B (LinearMap.mulLeft A a)) ((1 : B) ⊗ₜ[A] (1 : A)) = 0 := by
    change (1 : B) ⊗ₜ[A] (a * 1) = 0
    rw [mul_one]
    calc (1 : B) ⊗ₜ[A] a
        = (1 : B) ⊗ₜ[A] (a • (1 : A)) := by rw [smul_eq_mul, mul_one]
      _ = (a • (1 : B)) ⊗ₜ[A] (1 : A) := (TensorProduct.smul_tmul a (1 : B) (1 : A)).symm
      _ = (φ a * 1) ⊗ₜ[A] (1 : A) := rfl
      _ = (0 : B) ⊗ₜ[A] (1 : A) := by rw [ha, zero_mul]
      _ = 0 := TensorProduct.zero_tmul _ _
  rcases (hlex ((1 : B) ⊗ₜ[A] (1 : A))).mp hzero with ⟨z, hz⟩
  let μ : TensorProduct A B A →ₗ[A] B := (TensorProduct.rid A B).toLinearMap
  have hμ_mem : ∀ w : TensorProduct A B J, μ (LinearMap.lTensor B J.subtype w) ∈ Ideal.map φ J := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact Ideal.zero_mem _
    | tmul b r =>
      dsimp [μ]
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem φ r.2)
    | add x y hx hy => rw [map_add, map_add]; exact Ideal.add_mem _ hx hy
  have h1mem : (1 : B) ∈ Ideal.map φ J := by
    have h := hμ_mem z
    rw [hz] at h
    dsimp [μ] at h
    rwa [one_smul] at h
  have hmap_le : Ideal.map φ J ≤ IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hr' : r ∈ IsLocalRing.maximalIdeal A := hJmax hr
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr'
    exact hr' (isUnit_of_map_unit φ r hu)
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hmap_le h1mem) isUnit_one)

private lemma isReduced_of_injective_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) [_root_.IsReduced S] : _root_.IsReduced R := by
  constructor
  intro r hr
  apply hf
  rw [map_zero]
  exact (hr.map f).eq_zero

private structure TwistedQuot {D : Type*} [CommRing D] (I : Ideal D) where
  val : D ⧸ I

private instance {D : Type*} [CommRing D] (I : Ideal D) : AddCommGroup (TwistedQuot I) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg TwistedQuot.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg TwistedQuot.mk (zero_add x.val)
  add_zero x := congrArg TwistedQuot.mk (add_zero x.val)
  nsmul_zero x := congrArg TwistedQuot.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg TwistedQuot.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg TwistedQuot.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg TwistedQuot.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg TwistedQuot.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg TwistedQuot.mk (neg_add_cancel x.val)
  add_comm x y := congrArg TwistedQuot.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg TwistedQuot.mk (sub_eq_add_neg x.val y.val)

private instance {K D : Type*} [Field K] [CommRing D] [Algebra K D] (I : Ideal D) :
    Module K (TwistedQuot I) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg TwistedQuot.mk (one_smul K x.val)
  mul_smul c₁ c₂ x := congrArg TwistedQuot.mk (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg TwistedQuot.mk (smul_zero c)
  smul_add c x y := congrArg TwistedQuot.mk (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg TwistedQuot.mk (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg TwistedQuot.mk (zero_smul K x.val)

private lemma isReduced_of_formallyUnramified_algClosed {K D : Type*} [Field K] [IsAlgClosed K]
    [CommRing D] [Algebra K D] [Algebra.FiniteType K D] [Algebra.FormallyUnramified K D] :
    _root_.IsReduced D := by
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing K D
  have hloc_field : ∀ (𝔪 : Ideal D) [𝔪.IsMaximal], IsField (Localization.AtPrime 𝔪) := by
    intro 𝔪 h𝔪
    have : 𝔪.IsPrime := h𝔪.isPrime
    let _ : Field (D ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    -- Step A: algebraMap K (D ⧸ 𝔪) is surjective by Nullstellensatz
    have hsurj : Function.Surjective (algebraMap K (D ⧸ 𝔪)) := by
      rcases (Algebra.FiniteType.out (R := K) (A := D)) with ⟨S, hS⟩
      let φ : MvPolynomial S K →ₐ[K] D := MvPolynomial.aeval (Subtype.val : S → D)
      have hφ_surj : Function.Surjective φ := by
        intro d
        have hd : d ∈ Algebra.adjoin K (S : Set D) := by rw [hS]; trivial
        have hrange : Algebra.adjoin K (S : Set D) ≤ φ.range := by
          rw [Algebra.adjoin_le_iff]
          intro x hx
          exact ⟨MvPolynomial.X ⟨x, hx⟩, MvPolynomial.aeval_X _ _⟩
        exact hrange hd
      let ψ : MvPolynomial S K →ₐ[K] D ⧸ 𝔪 := (Ideal.Quotient.mkₐ K 𝔪).comp φ
      have hψ_surj : Function.Surjective ψ := (Ideal.Quotient.mk_surjective).comp hφ_surj
      let I : Ideal (MvPolynomial S K) := RingHom.ker ψ.toRingHom
      have hImax : I.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨?_, ?_⟩
        · intro h1
          have h0 : ψ 1 = 0 := h1
          rw [map_one] at h0
          exact one_ne_zero h0
        · intro J p hIJ hpI hpJ
          have hne : ψ p ≠ 0 := hpI
          rcases hψ_surj (ψ p)⁻¹ with ⟨q, hq⟩
          have hpq : p * q - 1 ∈ I := by
            change ψ (p * q - 1) = 0
            rw [map_sub, map_mul, map_one, hq, mul_inv_cancel₀ hne, sub_self]
          have h1 : (1 : MvPolynomial S K) = p * q - (p * q - 1) := by ring
          rw [h1]
          exact J.sub_mem (J.mul_mem_right q hpJ) (hIJ hpq)
      have : I.IsPrime := hImax.isPrime
      have hrad : I.radical = I := hImax.isPrime.radical
      have hvan : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I := by
        rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hrad]
      have hne_locus : (MvPolynomial.zeroLocus K I).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hvan
        have h1 : (1 : MvPolynomial S K) ∈ I := by
          rw [← hvan]
          intro a ha; exact False.elim ha
        exact hImax.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
      rcases hne_locus with ⟨a, ha⟩
      let ev : MvPolynomial S K →ₐ[K] K := MvPolynomial.aeval a
      have hIle : I ≤ RingHom.ker ev.toRingHom := fun p hp => ha p hp
      have hker_ne : RingHom.ker ev.toRingHom ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial S K) ∈ RingHom.ker ev.toRingHom := by rw [htop]; trivial
        change ev 1 = 0 at h1
        rw [map_one] at h1
        exact one_ne_zero h1
      have hIeq : I = RingHom.ker ev.toRingHom := hImax.eq_of_le hker_ne hIle
      intro x
      rcases hψ_surj x with ⟨p, rfl⟩
      refine ⟨ev p, ?_⟩
      have hsub : p - MvPolynomial.C (ev p) ∈ I := by
        rw [hIeq]
        change ev (p - MvPolynomial.C (ev p)) = 0
        rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      change ψ (p - MvPolynomial.C (ev p)) = 0 at hsub
      rw [map_sub, sub_eq_zero] at hsub
      rw [hsub]
      dsimp [ψ, φ]
      rw [MvPolynomial.aeval_C]
      rfl
    -- Step B: 𝔪 ≤ 𝔪 ^ 2 via a K-derivation D → D ⧸ 𝔪^2
    let e : K ≃+* (D ⧸ 𝔪) :=
      RingEquiv.ofBijective (algebraMap K (D ⧸ 𝔪)) ⟨(algebraMap K (D ⧸ 𝔪)).injective, hsurj⟩
    let π : D →+* K := e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)
    have hπ_alg : ∀ c : K, π (algebraMap K D c) = c := by
      intro c
      change e.symm (e c) = c
      exact e.symm_apply_apply c
    have hπ_mem : ∀ d : D, d - algebraMap K D (π d) ∈ 𝔪 := by
      intro d
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change Ideal.Quotient.mk 𝔪 d = e (e.symm (Ideal.Quotient.mk 𝔪 d))
      exact (e.apply_symm_apply _).symm
    have hπ_zero : ∀ m ∈ 𝔪, π m = 0 := by
      intro m hm
      change e.symm (Ideal.Quotient.mk 𝔪 m) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
    let M := TwistedQuot (𝔪 ^ 2)
    let _ : Module D M := Module.compHom M π
    have : IsScalarTower K D M :=
      ⟨fun c d x => by
        apply congrArg TwistedQuot.mk
        change (π (c • d)) • x.val = c • ((π d) • x.val)
        have hπcd : π (c • d) = c * π d := by rw [Algebra.smul_def, map_mul, hπ_alg]
        rw [hπcd, mul_smul]⟩
    let δ : Derivation K D M := {
      toFun := fun d => ⟨Ideal.Quotient.mk (𝔪 ^ 2) (d - algebraMap K D (π d))⟩
      map_add' := fun d₁ d₂ => by
        apply congrArg TwistedQuot.mk
        change Ideal.Quotient.mk (𝔪 ^ 2) ((d₁ + d₂) - algebraMap K D (π (d₁ + d₂))) =
          Ideal.Quotient.mk (𝔪 ^ 2) (d₁ - algebraMap K D (π d₁)) +
          Ideal.Quotient.mk (𝔪 ^ 2) (d₂ - algebraMap K D (π d₂))
        rw [← map_add]
        congr 1
        rw [map_add, map_add]
        ring
      map_smul' := fun c d => by
        apply congrArg TwistedQuot.mk
        change Ideal.Quotient.mk (𝔪 ^ 2) (c • d - algebraMap K D (π (c • d))) =
          c • Ideal.Quotient.mk (𝔪 ^ 2) (d - algebraMap K D (π d))
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hπ_alg, map_mul, ← mul_sub, map_mul]
        rfl
      map_one_eq_zero' := by
        apply congrArg TwistedQuot.mk
        change Ideal.Quotient.mk (𝔪 ^ 2) (1 - algebraMap K D (π 1)) = 0
        rw [map_one, map_one, sub_self, map_zero]
      leibniz' := fun d₁ d₂ => by
        apply congrArg TwistedQuot.mk
        change Ideal.Quotient.mk (𝔪 ^ 2) (d₁ * d₂ - algebraMap K D (π (d₁ * d₂))) =
          (π d₁) • Ideal.Quotient.mk (𝔪 ^ 2) (d₂ - algebraMap K D (π d₂)) +
          (π d₂) • Ideal.Quotient.mk (𝔪 ^ 2) (d₁ - algebraMap K D (π d₁))
        rw [Algebra.smul_def, Algebra.smul_def]
        have hmk : ∀ c : K, algebraMap K (D ⧸ 𝔪 ^ 2) c =
            Ideal.Quotient.mk (𝔪 ^ 2) (algebraMap K D c) := fun _ => rfl
        rw [hmk, hmk, ← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq]
        have hsub : d₁ * d₂ - algebraMap K D (π (d₁ * d₂)) -
            (algebraMap K D (π d₁) * (d₂ - algebraMap K D (π d₂)) +
              algebraMap K D (π d₂) * (d₁ - algebraMap K D (π d₁))) =
            (d₁ - algebraMap K D (π d₁)) * (d₂ - algebraMap K D (π d₂)) := by
          rw [map_mul, map_mul]; ring
        rw [hsub, pow_two]
        exact Ideal.mul_mem_mul (hπ_mem d₁) (hπ_mem d₂) }
    have h𝔪_sq : 𝔪 ≤ 𝔪 ^ 2 := by
      intro m hm
      have h0 : (δ m).val = 0 := by
        have hδ : δ m = 0 := by
          rw [← Derivation.liftKaehlerDifferential_comp_D δ m]
          have hsub : Subsingleton Ω[D⁄K] :=
            Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
          rw [Subsingleton.elim (KaehlerDifferential.D K D m) 0, map_zero]
        exact congrArg TwistedQuot.val hδ
      change Ideal.Quotient.mk (𝔪 ^ 2) (m - algebraMap K D (π m)) = 0 at h0
      rw [hπ_zero m hm, map_zero, sub_zero, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    -- Step C: Nakayama on Localization.AtPrime 𝔪
    let L := Localization.AtPrime 𝔪
    let 𝔭 := IsLocalRing.maximalIdeal L
    have h𝔭_eq : 𝔭 = Ideal.map (algebraMap D L) 𝔪 :=
      (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔪)).symm
    have h𝔭_le : 𝔭 ≤ 𝔭 • 𝔭 := by
      rw [smul_eq_mul, h𝔭_eq, ← Ideal.map_mul, ← pow_two]
      exact Ideal.map_mono h𝔪_sq
    have h𝔭_fg : 𝔭.FG := IsNoetherian.noetherian 𝔭
    have h𝔭_bot : 𝔭 = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔭 𝔭 h𝔭_fg h𝔭_le
        (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr h𝔭_bot
  -- Step D: Nilpotents vanish at every maximal localization, hence vanish in D
  constructor
  intro x hx
  by_contra hx0
  let Ann : Ideal D := LinearMap.ker (LinearMap.mulLeft D x)
  have hAnn : Ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ Ann := by rw [htop]; trivial
    change x * 1 = 0 at h1
    rw [mul_one] at h1
    exact hx0 h1
  rcases Ideal.exists_le_maximal Ann hAnn with ⟨𝔪, h𝔪, hle⟩
  have : 𝔪.IsMaximal := h𝔪
  have : 𝔪.IsPrime := h𝔪.isPrime
  let _ : Field (Localization.AtPrime 𝔪) := (hloc_field 𝔪).toField
  have hmap0 : algebraMap D (Localization.AtPrime 𝔪) x = 0 :=
    (hx.map (algebraMap D (Localization.AtPrime 𝔪))).eq_zero
  rcases (IsLocalization.map_eq_zero_iff 𝔪.primeCompl (Localization.AtPrime 𝔪) x).mp hmap0 with
    ⟨⟨s, hs⟩, hsx⟩
  have hsAnn : s ∈ Ann := by
    change x * s = 0
    rw [mul_comm]; exact hsx
  exact hs (hle hsAnn)

private lemma isReduced_of_etale_field {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    [Algebra.Etale K B] : _root_.IsReduced B := by
  let Kbar := AlgebraicClosure K
  let D := TensorProduct K Kbar B
  have : Algebra.Etale Kbar D := Algebra.Etale.baseChange K B Kbar
  have : Algebra.FinitePresentation Kbar D := Algebra.Etale.finitePresentation
  have : Algebra.FiniteType Kbar D := inferInstance
  have : Algebra.FormallyUnramified Kbar D := inferInstance
  have : _root_.IsReduced D := isReduced_of_formallyUnramified_algClosed (K := Kbar) (D := D)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := B)) := by
    have hlin : Function.Injective
        (LinearMap.rTensor B (Algebra.linearMap K Kbar)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap K Kbar)
        (algebraMap K Kbar).injective
    intro b₁ b₂ hb
    have h := hlin (a₁ := (1 : K) ⊗ₜ[K] b₁) (a₂ := (1 : K) ⊗ₜ[K] b₂) (by
      change (algebraMap K Kbar 1) ⊗ₜ[K] b₁ = (algebraMap K Kbar 1) ⊗ₜ[K] b₂
      rw [map_one]; exact hb)
    have h' := congrArg (TensorProduct.lid K B) h
    simpa using h'
  exact isReduced_of_injective_ringHom
    (Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := B)).toRingHom hinj

private lemma isReduced_of_etale_noetherian {R A : Type*} [CommRing R] [IsNoetherianRing R]
    [_root_.IsReduced R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    _root_.IsReduced A := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let _ : Fintype (minimalPrimes R) := hfin.fintype
  have hprime : ∀ p : minimalPrimes R, p.1.IsPrime := fun p => p.2.1.1
  have hfield : ∀ p : minimalPrimes R,
      @IsField (Localization.AtPrime p.1) (by have := hprime p; infer_instance) := by
    intro p
    have : p.1.IsPrime := hprime p
    let L := Localization.AtPrime p.1
    have hLred : _root_.IsReduced L := by
      apply isReduced_of_sq_eq_zero
      intro z hz
      induction z using Localization.induction_on with
      | H r =>
        rcases r with ⟨a, ⟨s, hs⟩⟩
        have h0 : Localization.mk (a * a) ⟨s * s, p.1.primeCompl.mul_mem hs hs⟩ =
            Localization.mk 0 (1 : p.1.primeCompl) := by
          rw [Localization.mk_zero]
          exact (Localization.mk_mul a a ⟨s, hs⟩ ⟨s, hs⟩).symm.trans hz
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
        rcases h0 with ⟨⟨t, ht⟩, hta⟩
        dsimp at hta
        rw [one_mul, mul_zero, mul_zero] at hta
        have hsq : (t * a) * (t * a) = 0 := by
          calc (t * a) * (t * a) = t * (t * (a * a)) := by ring
            _ = t * 0 := by rw [hta]
            _ = 0 := mul_zero t
        have hta0 : t * a = 0 := IsNilpotent.eq_zero ⟨2, by rw [pow_two]; exact hsq⟩
        rw [← Localization.mk_zero (1 : p.1.primeCompl), Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
        exact ⟨⟨t, ht⟩, by dsimp; rw [one_mul, mul_zero, mul_zero, hta0]⟩
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    have hle : IsLocalRing.maximalIdeal L ≤ nilradical L := by
      rw [nilradical_eq_sInf]
      apply le_sInf
      intro Q hQ
      have : Q.IsPrime := hQ
      have hcomap_prime : (Ideal.comap (algebraMap R L) Q).IsPrime :=
        Ideal.IsPrime.comap (algebraMap R L)
      have hcomap_le : Ideal.comap (algebraMap R L) Q ≤ p.1 := by
        intro r hr
        by_contra hrp
        have hu : IsUnit (algebraMap R L r) :=
          IsLocalization.map_units L (⟨r, hrp⟩ : p.1.primeCompl)
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hr hu)
      have hcomap_eq : Ideal.comap (algebraMap R L) Q = p.1 :=
        le_antisymm hcomap_le (p.2.2 ⟨hcomap_prime, bot_le⟩ hcomap_le)
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p.1)]
      have hmap_eq : Ideal.map (algebraMap R L) p.1 =
          Ideal.map (algebraMap R L) (Ideal.comap (algebraMap R L) Q) :=
        congrArg (Ideal.map (algebraMap R L)) hcomap_eq.symm
      rw [hmap_eq]
      exact Ideal.map_comap_le
    rw [eq_bot_iff]
    intro z hz
    exact IsNilpotent.eq_zero (hle hz)
  let K : minimalPrimes R → Type _ := fun p => Localization.AtPrime p.1
  let _ : ∀ p : minimalPrimes R, CommRing (K p) := fun p => by
    have := hprime p; exact inferInstance
  let _ : ∀ p : minimalPrimes R, Algebra R (K p) := fun p => by
    have := hprime p; exact inferInstance
  let _ : ∀ p : minimalPrimes R, Field (K p) := fun p => (hfield p).toField
  let φ : R →ₗ[R] ((p : minimalPrimes R) → K p) :=
    { toFun := fun r p => algebraMap R (K p) r
      map_add' := fun r₁ r₂ => funext fun p => map_add _ r₁ r₂
      map_smul' := fun c r => funext fun p => by
        change algebraMap R (K p) (c * r) = c • algebraMap R (K p) r
        rw [map_mul, Algebra.smul_def] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hr_nil : r ∈ nilradical R := by
      rw [nilradical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      intro Q hQ
      have : Q.IsPrime := hQ
      rcases Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q) bot_le with ⟨p, hp, hpQ⟩
      have : p.IsPrime := hp.1.1
      have hp0 : algebraMap R (K ⟨p, hp⟩) r = 0 := congrFun hr ⟨p, hp⟩
      rcases (IsLocalization.map_eq_zero_iff p.primeCompl (K ⟨p, hp⟩) r).mp hp0 with ⟨⟨s, hs⟩, hsr⟩
      have hrp : r ∈ p := (hp.1.1.mem_or_mem (by rw [hsr]; exact p.zero_mem)).resolve_left hs
      exact hpQ hrp
    exact IsNilpotent.eq_zero hr_nil
  let ψ : A →+* ((p : minimalPrimes R) → TensorProduct R (K p) A) :=
    RingHom.pi fun p => (Algebra.TensorProduct.includeRight (R := R) (A := K p) (B := A)).toRingHom
  have hψ_inj : Function.Injective ψ := by
    have hlt : Function.Injective (LinearMap.lTensor A φ) :=
      Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
    intro a₁ a₂ ha
    have hpi : (TensorProduct.piRight R R A K) ((LinearMap.lTensor A φ) (a₁ ⊗ₜ[R] (1 : R))) =
        (TensorProduct.piRight R R A K) ((LinearMap.lTensor A φ) (a₂ ⊗ₜ[R] (1 : R))) := by
      funext p
      have hp : (1 : K p) ⊗ₜ[R] a₁ = (1 : K p) ⊗ₜ[R] a₂ := congrFun ha p
      have hp' := congrArg (TensorProduct.comm R (K p) A) hp
      change a₁ ⊗ₜ[R] (algebraMap R (K p) 1) = a₂ ⊗ₜ[R] (algebraMap R (K p) 1)
      rw [map_one]
      exact hp'
    have h2 : a₁ ⊗ₜ[R] (1 : R) = a₂ ⊗ₜ[R] (1 : R) :=
      hlt ((TensorProduct.piRight R R A K).injective hpi)
    have h3 := congrArg (TensorProduct.rid R A) h2
    simpa using h3
  have hprod_red : _root_.IsReduced ((p : minimalPrimes R) → TensorProduct R (K p) A) := by
    constructor
    intro f hf
    funext p
    have : Algebra.Etale (K p) (TensorProduct R (K p) A) := Algebra.Etale.baseChange R A (K p)
    have : _root_.IsReduced (TensorProduct R (K p) A) := isReduced_of_etale_field (K := K p)
    rcases hf with ⟨n, hn⟩
    exact IsNilpotent.eq_zero ⟨n, congrFun hn p⟩
  exact isReduced_of_injective_ringHom ψ hψ_inj

private lemma isReduced_polynomial_of_isReduced (R : Type*) [CommRing R] [_root_.IsReduced R] :
    _root_.IsReduced (Polynomial R) := by
  apply isReduced_of_sq_eq_zero
  intro p hp
  by_contra hp0
  have hlead : p.leadingCoeff * p.leadingCoeff = 0 := by
    have hcoeff := congrArg (fun q : Polynomial R => q.coeff (p.natDegree + p.natDegree)) hp
    rw [Polynomial.coeff_zero] at hcoeff
    have hmul : (p * p).coeff (p.natDegree + p.natDegree) = p.leadingCoeff * p.leadingCoeff :=
      Polynomial.coeff_mul_degree_add_degree p p
    rw [← hmul, hcoeff]
  have hlc0 : p.leadingCoeff = 0 := IsNilpotent.eq_zero ⟨2, by rw [pow_two]; exact hlead⟩
  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)

private lemma isUnit_polynomial_of_isReduced {R : Type*} [CommRing R] [_root_.IsReduced R]
    {p : Polynomial R} (hp : IsUnit p) :
    ∃ r : R, IsUnit r ∧ Polynomial.C r = p := by
  rcases isUnit_iff_exists_inv.mp hp with ⟨q, hpq⟩
  have hcoeff0 : ∀ n : ℕ, 0 < n → p.coeff n = 0 := by
    intro n hn
    have hnil : p.coeff n ∈ nilradical R := by
      rw [nilradical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      intro P hP
      have : P.IsPrime := hP
      have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
      have hu : IsUnit (Polynomial.map (Ideal.Quotient.mk P) p) :=
        isUnit_iff_exists_inv.mpr ⟨Polynomial.map (Ideal.Quotient.mk P) q, by
          rw [← Polynomial.map_mul, hpq, Polynomial.map_one]⟩
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, _, hc⟩
      have hcn : (Polynomial.map (Ideal.Quotient.mk P) p).coeff n = 0 := by
        rw [← hc, Polynomial.coeff_C, if_neg (Nat.ne_of_gt hn)]
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hcn
      exact hcn
    exact IsNilpotent.eq_zero hnil
  refine ⟨p.coeff 0, isUnit_iff_exists_inv.mpr ⟨q.coeff 0, ?_⟩, ?_⟩
  · have h0 := congrArg (fun f : Polynomial R => f.coeff 0) hpq
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  · ext n
    cases n with
    | zero => simp
    | succ k => simp [hcoeff0 (k + 1) (Nat.succ_pos k)]

private noncomputable def polyTensorEquiv (R : Type*) [CommRing R] :
    TensorProduct ℤ R (Polynomial ℤ) ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId R (Polynomial R))
      (Polynomial.aeval (Polynomial.X : Polynomial R)) (fun _ _ => Commute.all _ _))
    (Polynomial.aeval ((1 : R) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ)))
    (by
      apply Polynomial.algHom_ext
      simp [Algebra.TensorProduct.lift_tmul])
    (by
      apply Algebra.TensorProduct.ext'
      intro r p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        change (Polynomial.aeval ((1 : R) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ)))
          (Polynomial.C r * Polynomial.aeval (Polynomial.X : Polynomial R)
            (Polynomial.monomial n a)) = r ⊗ₜ[ℤ] Polynomial.monomial n a
        rw [Polynomial.aeval_monomial, map_mul, Polynomial.aeval_C, map_mul, map_pow,
            Polynomial.aeval_X,
            show (algebraMap ℤ (Polynomial R)) a = Polynomial.C (algebraMap ℤ R a) from rfl,
            Polynomial.aeval_C, Algebra.TensorProduct.tmul_pow, one_pow,
            show algebraMap R (TensorProduct ℤ R (Polynomial ℤ)) r = r ⊗ₜ[ℤ] (1 : Polynomial ℤ) from
              rfl,
            show algebraMap R (TensorProduct ℤ R (Polynomial ℤ)) (algebraMap ℤ R a) =
                (1 : R) ⊗ₜ[ℤ] (Polynomial.C a) by
              rw [show algebraMap R (TensorProduct ℤ R (Polynomial ℤ)) (algebraMap ℤ R a) =
                  algebraMap ℤ (TensorProduct ℤ R (Polynomial ℤ)) a from rfl,
                  Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
                  ← TensorProduct.tmul_smul, zsmul_eq_mul, mul_one, ← Polynomial.C_eq_intCast,
                  Int.cast_id],
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, mul_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial])

/-! ## Section 3B: Scheme reduction functor & pullback preservation -/

private lemma isReduced_component_of_le_reduced_open {X : Scheme.{0}} {O V : X.Opens}
    (hVO : V ≤ O) [AlgebraicGeometry.IsReduced (O : Scheme)] :
    _root_.IsReduced Γ(X, V) := by
  let V' : (O : Scheme).Opens := O.ι ⁻¹ᵁ V
  have h1 : Set.range V.ι ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hVO
  have h2 : Set.range (V'.ι ≫ O.ι) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2
  let f1 : (V : Scheme) ⟶ (O : Scheme) := IsOpenImmersion.lift O.ι V.ι h1
  have hf1_range : Set.range f1 ⊆ Set.range V'.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change O.ι (f1 z) ∈ V
    have hfac : O.ι (f1 z) = V.ι z :=
      congrFun (congrArg (fun (q : (V : Scheme) ⟶ X) => (q : _ → _))
        (IsOpenImmersion.lift_fac O.ι V.ι h1)) z
    rw [hfac]
    exact z.2
  let eHom : (V : Scheme) ⟶ (V' : Scheme) := IsOpenImmersion.lift V'.ι f1 hf1_range
  let eInv : (V' : Scheme) ⟶ (V : Scheme) := IsOpenImmersion.lift V.ι (V'.ι ≫ O.ι) h2
  have heIso : IsIso eHom := by
    refine ⟨⟨eInv, ?_, ?_⟩⟩
    · rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
          IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, Category.id_comp]
    · rw [← cancel_mono V'.ι, ← cancel_mono O.ι, Category.assoc, Category.assoc, Category.assoc,
          ← Category.assoc eHom V'.ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac, Category.id_comp]
  have := heIso
  have hΓiso : Γ(X, V) ≅ Γ(O, V') :=
    (Scheme.Opens.topIso V).symm ≪≫ (Scheme.Γ.mapIso (asIso eHom).op).symm ≪≫
      Scheme.Opens.topIso V'
  have : _root_.IsReduced Γ(O, V') := AlgebraicGeometry.IsReduced.component_reduced V'
  exact isReduced_of_injective_ringHom hΓiso.hom.hom
    (ConcreteCategory.bijective_of_isIso hΓiso.hom).1

private lemma isReduced_nilradical_subscheme (Y : Scheme.{0}) :
    AlgebraicGeometry.IsReduced Y.nilradical.subscheme := by
  let ι := Y.nilradical.subschemeι
  constructor
  intro W
  apply isReduced_of_sq_eq_zero
  intro s hs
  apply TopCat.Presheaf.IsSheaf.section_ext Y.nilradical.subscheme.sheaf.property
  intro x hx
  rcases Scheme.isBasis_affineOpens Y |>.exists_subset_of_mem_open (Set.mem_univ (ι x)) isOpen_univ
    with ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩
  have hpreAff : IsAffineOpen (ι ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hUaff
  have hpreRed : _root_.IsReduced Γ(Y.nilradical.subscheme, ι ⁻¹ᵁ U) := by
    apply isReduced_of_sq_eq_zero
    intro a ha
    have hsurj : Function.Surjective (ι.app U) := Scheme.Hom.app_surjective ι U hUaff
    rcases hsurj a with ⟨r, rfl⟩
    have hrker : r * r ∈ RingHom.ker (ι.app U).hom := by
      change (ι.app U).hom (r * r) = 0
      rw [map_mul]; exact ha
    have hrnil : r * r ∈ Y.nilradical.ideal ⟨U, hUaff⟩ := by
      rw [← Scheme.IdealSheafData.ker_subschemeι Y.nilradical, Scheme.Hom.ker_apply]
      exact hrker
    rw [Scheme.nilradical, Scheme.IdealSheafData.radical_ideal] at hrnil
    rcases hrnil with ⟨k, hk⟩
    have hr_rad : r ∈ ((⊥ : Y.IdealSheafData).ideal ⟨U, hUaff⟩).radical := by
      refine ⟨2 * k, ?_⟩
      rw [pow_mul, pow_two]
      exact hk
    rw [← Scheme.IdealSheafData.radical_ideal, ← Scheme.nilradical,
        ← Scheme.IdealSheafData.ker_subschemeι Y.nilradical, Scheme.Hom.ker_apply] at hr_rad
    exact hr_rad
  have : IsAffine (ι ⁻¹ᵁ U : Scheme) := hpreAff
  have htopIso : Γ((ι ⁻¹ᵁ U : Scheme), ⊤) ≅ Γ(Y.nilradical.subscheme, ι ⁻¹ᵁ U) :=
    Scheme.Opens.topIso (ι ⁻¹ᵁ U)
  have : _root_.IsReduced Γ((ι ⁻¹ᵁ U : Scheme), ⊤) :=
    isReduced_of_injective_ringHom htopIso.hom.hom
      (ConcreteCategory.bijective_of_isIso htopIso.hom).1
  have : AlgebraicGeometry.IsReduced (ι ⁻¹ᵁ U : Scheme) :=
    isReduced_of_isAffine_isReduced (ι ⁻¹ᵁ U : Scheme)
  let V : Y.nilradical.subscheme.Opens := W ⊓ (ι ⁻¹ᵁ U)
  have hxV : x ∈ V := ⟨hx, hxU⟩
  have hVW : V ≤ W := inf_le_left
  have hVpre : V ≤ ι ⁻¹ᵁ U := inf_le_right
  refine ⟨V, hVW, hxV, ?_⟩
  change Y.nilradical.subscheme.presheaf.map (homOfLE hVW).op s =
    Y.nilradical.subscheme.presheaf.map (homOfLE hVW).op 0
  rw [map_zero]
  have hV_red : _root_.IsReduced Γ(Y.nilradical.subscheme, V) :=
    isReduced_component_of_le_reduced_open hVpre
  exact IsNilpotent.eq_zero ⟨2, by rw [pow_two, ← map_mul, hs, map_zero]⟩

private lemma isReduced_of_etale_scheme {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsReduced Y] (f : X ⟶ Y) [Etale f] :
    AlgebraicGeometry.IsReduced X := by
  constructor
  intro W
  apply isReduced_of_sq_eq_zero
  intro s hs
  apply TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property
  intro x hx
  rcases Scheme.isBasis_affineOpens Y |>.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    with ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩
  rcases Scheme.isBasis_affineOpens X |>.exists_subset_of_mem_open
      (show x ∈ (W ⊓ f ⁻¹ᵁ U : X.Opens) from ⟨hx, hxU⟩) (W ⊓ f ⁻¹ᵁ U).isOpen
    with ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVle⟩
  have hVW : V ≤ W := le_trans hVle inf_le_left
  have hVfU : V ≤ f ⁻¹ᵁ U := le_trans hVle inf_le_right
  have het : (f.appLE U V hVfU).hom.Etale :=
    HasRingHomProperty.appLE @Etale f inferInstance ⟨U, hUaff⟩ ⟨V, hVaff⟩ hVfU
  let _ : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVfU).hom.toAlgebra
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := het
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hUaff⟩
  have : _root_.IsReduced Γ(Y, U) := AlgebraicGeometry.IsReduced.component_reduced U
  have hVred : _root_.IsReduced Γ(X, V) := isReduced_of_etale_noetherian (R := Γ(Y, U))
  refine ⟨V, hVW, hxV, ?_⟩
  change X.presheaf.map (homOfLE hVW).op s = X.presheaf.map (homOfLE hVW).op 0
  rw [map_zero]
  exact IsNilpotent.eq_zero ⟨2, by rw [pow_two, ← map_mul, hs, map_zero]⟩

private noncomputable abbrev redObj {S : Scheme.{0}} (U : SchFP S) : Scheme.{0} :=
  U.obj.left.nilradical.subscheme

private noncomputable abbrev redι {S : Scheme.{0}} (U : SchFP S) : redObj U ⟶ U.obj.left :=
  U.obj.left.nilradical.subschemeι

private lemma isReduced_redObj {S : Scheme.{0}} (U : SchFP S) :
    AlgebraicGeometry.IsReduced (redObj U) :=
  isReduced_nilradical_subscheme U.obj.left

private lemma isLocallyNoetherian_schFP {S : Scheme.{0}} [IsLocallyNoetherian S] (U : SchFP S) :
    IsLocallyNoetherian U.obj.left := by
  have : LocallyOfFinitePresentation U.obj.hom := U.property.1
  exact LocallyOfFiniteType.isLocallyNoetherian U.obj.hom

private lemma isLocallyNoetherian_redObj {S : Scheme.{0}} [IsLocallyNoetherian S] (U : SchFP S) :
    IsLocallyNoetherian (redObj U) := by
  have := isLocallyNoetherian_schFP U
  exact LocallyOfFiniteType.isLocallyNoetherian (redι U)

private lemma nilradical_le_ker_of_isReduced {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (g : X ⟶ Y) [QuasiCompact g] :
    Y.nilradical ≤ g.ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U a ha
  rw [Scheme.Hom.ker_apply]
  rw [Scheme.nilradical, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_bot] at ha
  rcases ha with ⟨n, hn⟩
  have hnil : IsNilpotent ((g.app U.1).hom a) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have : _root_.IsReduced Γ(X, g ⁻¹ᵁ U.1) := AlgebraicGeometry.IsReduced.component_reduced _
  exact hnil.eq_zero

private lemma quasiCompact_of_schFP_hom {S : Scheme.{0}} {U V : SchFP S} (f : U ⟶ V) :
    QuasiCompact f.hom.left := by
  have : QuasiCompact U.obj.hom := U.property.2.1
  have : QuasiSeparated V.obj.hom := V.property.2.2
  have hcomp : QuasiCompact (f.hom.left ≫ V.obj.hom) := by
    rw [Over.w]; exact U.property.2.1
  exact QuasiCompact.of_comp f.hom.left V.obj.hom

private noncomputable def redMap {S : Scheme.{0}} {U V : SchFP S} (f : U ⟶ V) :
    redObj U ⟶ redObj V :=
  have : AlgebraicGeometry.IsReduced (redObj U) := isReduced_redObj U
  have : QuasiCompact f.hom.left := quasiCompact_of_schFP_hom f
  IsClosedImmersion.lift (redι V) (redι U ≫ f.hom.left) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact nilradical_le_ker_of_isReduced (redι U ≫ f.hom.left))

private lemma redMap_comp_ι {S : Scheme.{0}} {U V : SchFP S} (f : U ⟶ V) :
    redMap f ≫ redι V = redι U ≫ f.hom.left :=
  IsClosedImmersion.lift_fac _ _ _

private lemma redMap_id {S : Scheme.{0}} (U : SchFP S) : redMap (𝟙 U) = 𝟙 (redObj U) := by
  rw [← cancel_mono (redι U), redMap_comp_ι, Category.id_comp]
  change redι U ≫ 𝟙 U.obj.left = redι U
  rw [Category.comp_id]

private lemma redMap_comp {S : Scheme.{0}} {U V W : SchFP S} (f : U ⟶ V) (g : V ⟶ W) :
    redMap (f ≫ g) = redMap f ≫ redMap g := by
  rw [← cancel_mono (redι W), redMap_comp_ι, Category.assoc, redMap_comp_ι,
      ← Category.assoc, redMap_comp_ι, Category.assoc]
  rfl

private lemma ker_eq_nilradical_of_surjective_closedImmersion_from_reduced {X Y : Scheme.{0}}
    (g : X ⟶ Y) [IsClosedImmersion g] [AlgebraicGeometry.IsReduced X]
    (hsurj : Function.Surjective g) :
    g.ker = Y.nilradical := by
  apply le_antisymm
  · have hsupp : g.ker.support = ⊤ := by
      apply TopologicalSpace.Closeds.ext
      rw [Scheme.Hom.support_ker]
      ext y
      simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
      exact subset_closure (hsurj y)
    calc g.ker ≤ g.ker.radical := Scheme.IdealSheafData.le_radical _
      _ = Scheme.IdealSheafData.vanishingIdeal g.ker.support :=
          (Scheme.IdealSheafData.vanishingIdeal_support).symm
      _ = Scheme.IdealSheafData.vanishingIdeal ⊤ := by rw [hsupp]
      _ = Y.nilradical := Scheme.IdealSheafData.vanishingIdeal_top
  · exact nilradical_le_ker_of_isReduced g

private lemma redι_surjective {S : Scheme.{0}} (U : SchFP S) :
    Function.Surjective (redι U) := by
  intro x
  have hrange : Set.range (redι U) = (U.obj.left.nilradical.support : Set U.obj.left) :=
    Scheme.IdealSheafData.range_subschemeι U.obj.left.nilradical
  have hsupp : U.obj.left.nilradical.support = ⊤ := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.nilradical, Scheme.IdealSheafData.support_radical,
        Scheme.IdealSheafData.support_bot]
  rw [hsupp] at hrange
  have hx : x ∈ Set.range (redι U) := by rw [hrange]; exact Set.mem_univ x
  exact hx

private lemma red_isPullback_of_etale {S : Scheme.{0}} [IsLocallyNoetherian S]
    {W U : SchFP S} (f : W ⟶ U) [Etale f.hom.left] :
    IsPullback (redMap f) (redι W) (redι U) f.hom.left := by
  let P := Limits.pullback (redι U) f.hom.left
  have : IsClosedImmersion (Limits.pullback.snd (redι U) f.hom.left) := inferInstance
  have : Etale (Limits.pullback.fst (redι U) f.hom.left) := inferInstance
  have : IsLocallyNoetherian (redObj U) := isLocallyNoetherian_redObj U
  have : AlgebraicGeometry.IsReduced (redObj U) := isReduced_redObj U
  have : AlgebraicGeometry.IsReduced P :=
    isReduced_of_etale_scheme (Limits.pullback.fst (redι U) f.hom.left)
  have hsurj : Function.Surjective (Limits.pullback.snd (redι U) f.hom.left) := by
    intro w
    rcases redι_surjective U (f.hom.left w) with ⟨u, hu⟩
    rcases Scheme.Pullback.exists_preimage_pullback u w hu with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  have hker : (Limits.pullback.snd (redι U) f.hom.left).ker = W.obj.left.nilradical :=
    ker_eq_nilradical_of_surjective_closedImmersion_from_reduced _ hsurj
  let eHom : redObj W ⟶ P :=
    Limits.pullback.lift (redMap f) (redι W) (redMap_comp_ι f)
  let eInv : P ⟶ redObj W :=
    IsClosedImmersion.lift (redι W) (Limits.pullback.snd (redι U) f.hom.left) (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  have heIso : IsIso eHom := by
    refine ⟨⟨eInv, ?_, ?_⟩⟩
    · rw [← cancel_mono (redι W), Category.assoc, IsClosedImmersion.lift_fac,
          Limits.pullback.lift_snd, Category.id_comp]
    · apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← cancel_mono (redι U),
            Category.assoc, redMap_comp_ι, ← Category.assoc, IsClosedImmersion.lift_fac]
        exact (Limits.pullback.condition).symm
      · rw [Category.assoc, Limits.pullback.lift_snd, IsClosedImmersion.lift_fac, Category.id_comp]
  have := heIso
  exact (IsPullback.of_hasPullback (redι U) f.hom.left).of_iso (asIso eHom).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [eHom, Limits.pullback.lift_fst])
    (by simp [eHom, Limits.pullback.lift_snd])
    (by simp) (by simp)

private lemma etale_redMap {S : Scheme.{0}} [IsLocallyNoetherian S]
    {W U : SchFP S} (f : W ⟶ U) [Etale f.hom.left] :
    Etale (redMap f) := by
  have hpb := red_isPullback_of_etale f
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

private noncomputable def terminalIsoSpecZ : (⊤_ Scheme.{0}) ≅ Spec (CommRingCat.of ℤ) :=
  Limits.terminalIsoIsTerminal (IsTerminal.ofUniqueHom
    (fun X => (ΓSpec.adjunction.homEquiv X (op (CommRingCat.of ℤ)))
      (CommRingCat.ofHom (Int.castRingHom Γ(X, ⊤))).op)
    (fun X f => by
      have h0 : (ΓSpec.adjunction.homEquiv X (op (CommRingCat.of ℤ))).symm f =
          (CommRingCat.ofHom (Int.castRingHom Γ(X, ⊤))).op := by
        apply Quiver.Hom.unop_inj
        apply CommRingCat.hom_ext
        exact RingHom.ext_int _ _
      rw [← h0, Equiv.apply_symm_apply]))

private lemma isPullback_a1_of_isA1Projection {S : Scheme.{0}} {U V : SchFP S}
    {p : U ⟶ V} (hp : IsA1Projection p) :
    ∃ q : U.obj.left ⟶ A1Z,
      IsPullback p.hom.left q (Limits.terminal.from V.obj.left) (Limits.terminal.from A1Z) := by
  rcases hp with ⟨q0, hpb0⟩
  have hpb1 : IsPullback (A1Over.proj S)
      (Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from A1Z))
      (Limits.terminal.from S) (Limits.terminal.from A1Z) :=
    IsPullback.of_hasPullback (Limits.terminal.from S) (Limits.terminal.from A1Z)
  refine ⟨q0 ≫ Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from A1Z), ?_⟩
  have hpasted := hpb0.paste_vert hpb1
  have hterm : V.obj.hom ≫ Limits.terminal.from S = Limits.terminal.from V.obj.left :=
    Limits.terminal.hom_ext _ _
  rw [hterm] at hpasted
  exact hpasted

private lemma isPullback_open_preimage {X Y : Scheme.{0}} (p : X ⟶ Y) (Uo : Y.Opens) :
    IsPullback (p.resLE Uo (p ⁻¹ᵁ Uo) le_rfl) (p ⁻¹ᵁ Uo).ι Uo.ι p := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (p.resLE Uo (p ⁻¹ᵁ Uo) le_rfl) (p ⁻¹ᵁ Uo).ι
      (Scheme.Hom.resLE_comp_ι p le_rfl)) fun s => ?_)
  have hrange : Set.range s.snd ⊆ Set.range (p ⁻¹ᵁ Uo).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : p (s.snd z) = Uo.ι (s.fst z) :=
      congrFun (congrArg (fun (h : s.pt ⟶ Y) => (h : s.pt → Y)) s.condition.symm) z
    change p (s.snd z) ∈ Uo
    rw [hz]
    exact (s.fst z).2
  let l : s.pt ⟶ (p ⁻¹ᵁ Uo : Scheme) := IsOpenImmersion.lift (p ⁻¹ᵁ Uo).ι s.snd hrange
  have hl_snd : l ≫ (p ⁻¹ᵁ Uo).ι = s.snd := IsOpenImmersion.lift_fac _ _ _
  have hl_fst : l ≫ p.resLE Uo (p ⁻¹ᵁ Uo) le_rfl = s.fst := by
    rw [← cancel_mono Uo.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hl_snd]
    exact s.condition.symm
  exact ⟨l, hl_fst, hl_snd, fun _ hm2 =>
    (cancel_mono (p ⁻¹ᵁ Uo).ι).mp (hm2.trans hl_snd.symm)⟩

private noncomputable def a1AffineOpenIso {Y P : Scheme.{0}} {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z))
    {Uo : Y.Opens} (hUaff' : IsAffineOpen Uo) :
    (p ⁻¹ᵁ Uo : Scheme) ≅ Spec (CommRingCat.of (Polynomial Γ(Y, Uo))) :=
  let R := Γ(Y, Uo)
  have hpbU := isPullback_open_preimage p Uo
  have hpbSpec : IsPullback (p.resLE Uo (p ⁻¹ᵁ Uo) le_rfl ≫ hUaff'.isoSpec.hom)
      ((p ⁻¹ᵁ Uo).ι ≫ q)
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))) := by
    have h1 := hpbU.paste_vert hpb
    refine h1.of_iso (Iso.refl _) hUaff'.isoSpec (Iso.refl _) terminalIsoSpecZ
      (by simp) (by simp) ?_ ?_
    · rw [← cancel_mono terminalIsoSpecZ.inv, Category.assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      apply Limits.terminal.hom_ext
    · rw [← cancel_mono terminalIsoSpecZ.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply Limits.terminal.hom_ext
  let ePoly : CommRingCat.of (TensorProduct ℤ R (Polynomial ℤ)) ≅
      CommRingCat.of (Polynomial R) := {
    hom := CommRingCat.ofHom (polyTensorEquiv R).toRingEquiv.toRingHom
    inv := CommRingCat.ofHom (polyTensorEquiv R).symm.toRingEquiv.toRingHom
    hom_inv_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact (polyTensorEquiv R).symm_apply_apply x
    inv_hom_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact (polyTensorEquiv R).apply_symm_apply x }
  hpbSpec.isoPullback ≪≫ pullbackSpecIso ℤ R (Polynomial ℤ) ≪≫ Scheme.Spec.mapIso ePoly.op.symm

private lemma a1AffineOpenIso_fst {Y P : Scheme.{0}} {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z))
    {Uo : Y.Opens} (hUaff' : IsAffineOpen Uo) :
    (a1AffineOpenIso hpb hUaff').hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : Γ(Y, Uo) →+* Polynomial Γ(Y, Uo))) =
      p.resLE Uo (p ⁻¹ᵁ Uo) le_rfl ≫ hUaff'.isoSpec.hom := by
  dsimp [a1AffineOpenIso]
  have h1 :
      Scheme.Spec.map (CommRingCat.ofHom (polyTensorEquiv Γ(Y, Uo)).symm.toRingEquiv.toRingHom).op ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : Γ(Y, Uo) →+* Polynomial Γ(Y, Uo))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(Y, Uo) →+* TensorProduct ℤ Γ(Y, Uo) (Polynomial ℤ))) := by
    change Spec.map (CommRingCat.ofHom (polyTensorEquiv Γ(Y, Uo)).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : Γ(Y, Uo) →+* Polynomial Γ(Y, Uo))) = _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    change (polyTensorEquiv Γ(Y, Uo)).symm (Polynomial.C r) = r ⊗ₜ[ℤ] (1 : Polynomial ℤ)
    apply (polyTensorEquiv Γ(Y, Uo)).injective
    rw [AlgEquiv.apply_symm_apply]
    dsimp [polyTensorEquiv]
    rw [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  change (IsPullback.isoPullback _).hom ≫
      (pullbackSpecIso ℤ Γ(Y, Uo) (Polynomial ℤ)).hom ≫
      (Scheme.Spec.map
          (CommRingCat.ofHom (polyTensorEquiv Γ(Y, Uo)).symm.toRingEquiv.toRingHom).op ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : Γ(Y, Uo) →+* Polynomial Γ(Y, Uo)))) = _
  rw [h1]
  have h2 : (pullbackSpecIso ℤ Γ(Y, Uo) (Polynomial ℤ)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(Y, Uo) →+* TensorProduct ℤ Γ(Y, Uo) (Polynomial ℤ))) =
      Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(Y, Uo))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))) := by
    exact pullbackSpecIso_hom_fst ℤ Γ(Y, Uo) (Polynomial ℤ)
  rw [h2]
  exact IsPullback.isoPullback_hom_fst _

private lemma isReduced_a1_pullback {Y P : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z)) :
    AlgebraicGeometry.IsReduced P := by
  constructor
  intro W
  apply isReduced_of_sq_eq_zero
  intro s hs
  apply TopCat.Presheaf.IsSheaf.section_ext P.sheaf.property
  intro x hx
  rcases Scheme.isBasis_affineOpens Y |>.exists_subset_of_mem_open (Set.mem_univ (p x)) isOpen_univ
    with ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩
  let Uo : Y.Opens := U
  have hUaff' : IsAffineOpen Uo := hUaff
  let R := Γ(Y, Uo)
  have : _root_.IsReduced R := AlgebraicGeometry.IsReduced.component_reduced Uo
  let isoP := a1AffineOpenIso hpb hUaff'
  have : _root_.IsReduced (Polynomial R) := isReduced_polynomial_of_isReduced R
  have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial R))) := inferInstance
  have : AlgebraicGeometry.IsReduced (p ⁻¹ᵁ Uo : Scheme) :=
    isReduced_of_isOpenImmersion isoP.hom
  let V : P.Opens := W ⊓ (p ⁻¹ᵁ Uo)
  have hxV : x ∈ V := ⟨hx, hxU⟩
  refine ⟨V, inf_le_left, hxV, ?_⟩
  change P.presheaf.map (homOfLE inf_le_left).op s = P.presheaf.map (homOfLE inf_le_left).op 0
  rw [map_zero]
  have hVred : _root_.IsReduced Γ(P, V) :=
    isReduced_component_of_le_reduced_open (inf_le_right : V ≤ p ⁻¹ᵁ Uo)
  exact IsNilpotent.eq_zero ⟨2, by rw [pow_two, ← map_mul, hs, map_zero]⟩

private lemma red_isPullback_of_a1 {S : Scheme.{0}} {U V : SchFP S}
    {p : U ⟶ V} (hp : IsA1Projection p) :
    ∃ q : redObj U ⟶ A1Z,
      IsPullback (redMap p) q (Limits.terminal.from (redObj V)) (Limits.terminal.from A1Z) := by
  rcases isPullback_a1_of_isA1Projection hp with ⟨qU, hpbU⟩
  let P := Limits.pullback (redι V) p.hom.left
  have : IsClosedImmersion (Limits.pullback.snd (redι V) p.hom.left) := inferInstance
  have hpbP : IsPullback (Limits.pullback.fst (redι V) p.hom.left)
      (Limits.pullback.snd (redι V) p.hom.left ≫ qU)
      (Limits.terminal.from (redObj V)) (Limits.terminal.from A1Z) := by
    have h1 := (IsPullback.of_hasPullback (redι V) p.hom.left).paste_vert hpbU
    have hterm : redι V ≫ Limits.terminal.from V.obj.left = Limits.terminal.from (redObj V) :=
      Limits.terminal.hom_ext _ _
    rw [hterm] at h1
    exact h1
  have : AlgebraicGeometry.IsReduced (redObj V) := isReduced_redObj V
  have : AlgebraicGeometry.IsReduced P := isReduced_a1_pullback hpbP
  have hsurj : Function.Surjective (Limits.pullback.snd (redι V) p.hom.left) := by
    intro u
    rcases redι_surjective V (p.hom.left u) with ⟨v, hv⟩
    rcases Scheme.Pullback.exists_preimage_pullback v u hv with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  have hker : (Limits.pullback.snd (redι V) p.hom.left).ker = U.obj.left.nilradical :=
    ker_eq_nilradical_of_surjective_closedImmersion_from_reduced _ hsurj
  let eHom : redObj U ⟶ P :=
    Limits.pullback.lift (redMap p) (redι U) (redMap_comp_ι p)
  let eInv : P ⟶ redObj U :=
    IsClosedImmersion.lift (redι U) (Limits.pullback.snd (redι V) p.hom.left) (by
      rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  have heIso : IsIso eHom := by
    refine ⟨⟨eInv, ?_, ?_⟩⟩
    · rw [← cancel_mono (redι U), Category.assoc, IsClosedImmersion.lift_fac,
          Limits.pullback.lift_snd, Category.id_comp]
    · apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← cancel_mono (redι V),
            Category.assoc, redMap_comp_ι, ← Category.assoc, IsClosedImmersion.lift_fac]
        exact (Limits.pullback.condition).symm
      · rw [Category.assoc, Limits.pullback.lift_snd, IsClosedImmersion.lift_fac, Category.id_comp]
  have := heIso
  refine ⟨redι U ≫ qU, ?_⟩
  exact hpbP.of_iso (asIso eHom).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [eHom, Limits.pullback.lift_fst])
    (by
      have hsnd : Limits.pullback.snd (redι V) p.hom.left = inv eHom ≫ redι U :=
        (IsIso.eq_inv_comp eHom).mpr (Limits.pullback.lift_snd _ _ _)
      simp [eHom, hsnd, Category.assoc])
    (by simp) (by simp)

/-! ## Section 3C: The counterexample `(Nis, 𝔸¹)`-local Nisnevich sheaf `sheafF` -/

private noncomputable abbrev GmZ : Scheme.{0} :=
  Spec (CommRingCat.of (LaurentPolynomial ℤ))

private noncomputable def gmT1 : Γ(GmZ, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv (LaurentPolynomial.T 1)

private lemma laurentPolynomial_ringHom_ext {R : Type*} [CommRing R]
    (f g : LaurentPolynomial ℤ →+* R) (h1 : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) :
    f = g := by
  have hm1 : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    have hf : f (LaurentPolynomial.T 1) * f (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    have hg : g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    calc f (LaurentPolynomial.T (-1))
        = 1 * f (LaurentPolynomial.T (-1)) := (one_mul _).symm
      _ = (g (LaurentPolynomial.T (-1)) * g (LaurentPolynomial.T 1)) *
            f (LaurentPolynomial.T (-1)) := by rw [mul_comm (g (LaurentPolynomial.T (-1))), hg]
      _ = g (LaurentPolynomial.T (-1)) * (f (LaurentPolynomial.T 1) *
            f (LaurentPolynomial.T (-1))) := by rw [← h1, mul_assoc]
      _ = g (LaurentPolynomial.T (-1)) := by rw [hf, mul_one]
  apply RingHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on with
  | h_C a =>
    have hCa : LaurentPolynomial.C a = (a : LaurentPolynomial ℤ) :=
      (map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a).symm
    rw [hCa, map_intCast, map_intCast]
  | h_add ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | h_C_mul_T n a ih =>
    have hsplit : LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1) =
        (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * LaurentPolynomial.T 1 := by
      rw [mul_assoc, ← LaurentPolynomial.T_add]
    calc f (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1))
        = f ((LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * LaurentPolynomial.T 1) :=
          congrArg f hsplit
      _ = f (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * f (LaurentPolynomial.T 1) :=
          map_mul f _ _
      _ = g (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * g (LaurentPolynomial.T 1) := by
          rw [ih, h1]
      _ = g ((LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * LaurentPolynomial.T 1) :=
          (map_mul g _ _).symm
      _ = g (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1)) :=
          congrArg g hsplit.symm
  | h_C_mul_T_Z n a ih =>
    have hsplit : LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1) =
        (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * LaurentPolynomial.T (-1) := by
      rw [mul_assoc, ← LaurentPolynomial.T_add, sub_eq_add_neg]
    calc f (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1))
        = f ((LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * LaurentPolynomial.T (-1)) :=
          congrArg f hsplit
      _ = f (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * f (LaurentPolynomial.T (-1)) :=
          map_mul f _ _
      _ = g (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * g (LaurentPolynomial.T (-1)) := by
          rw [ih, hm1]
      _ = g ((LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * LaurentPolynomial.T (-1)) :=
          (map_mul g _ _).symm
      _ = g (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1)) :=
          congrArg g hsplit.symm

private noncomputable def sheafG (S : Scheme.{0}) : (SchFP S)ᵒᵖ ⥤ Type 0 where
  obj U := redObj U.unop ⟶ GmZ
  map f := TypeCat.ofHom (fun u => redMap f.unop ≫ u)
  map_id U := ConcreteCategory.ext (DFunLike.ext _ _ fun u => by
    rw [TypeCat.ofHom_apply, types_id_apply, unop_id, redMap_id, Category.id_comp])
  map_comp f g := ConcreteCategory.ext (DFunLike.ext _ _ fun u => by
    rw [TypeCat.ofHom_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
        unop_comp, redMap_comp, Category.assoc])

private lemma quasiSeparated_of_schFP_hom {S : Scheme.{0}} {U V : SchFP S} (f : U ⟶ V) :
    QuasiSeparated f.hom.left := by
  have hcomp : QuasiSeparated (f.hom.left ≫ V.obj.hom) := by
    rw [Over.w]; exact U.property.2.2
  exact QuasiSeparated.of_comp f.hom.left V.obj.hom

private noncomputable def schFPPullback {S : Scheme.{0}} {T₁ T₂ W : SchFP S}
    (h₁ : T₁ ⟶ W) (h₂ : T₂ ⟶ W) [Etale h₁.hom.left] : SchFP S :=
  let p₂ := Limits.pullback.snd h₁.hom.left h₂.hom.left
  have : Etale p₂ := inferInstance
  have : LocallyOfFinitePresentation p₂ := inferInstance
  have : LocallyOfFinitePresentation T₂.obj.hom := T₂.property.1
  have : QuasiCompact h₁.hom.left := quasiCompact_of_schFP_hom h₁
  have : QuasiCompact p₂ := inferInstance
  have : QuasiCompact T₂.obj.hom := T₂.property.2.1
  have : QuasiSeparated h₁.hom.left := quasiSeparated_of_schFP_hom h₁
  have : QuasiSeparated p₂ := inferInstance
  have : QuasiSeparated T₂.obj.hom := T₂.property.2.2
  have h1 : LocallyOfFinitePresentation (p₂ ≫ T₂.obj.hom) := inferInstance
  have h2 : QuasiCompact (p₂ ≫ T₂.obj.hom) := inferInstance
  have h3 : QuasiSeparated (p₂ ≫ T₂.obj.hom) := inferInstance
  ⟨Over.mk (p₂ ≫ T₂.obj.hom), ⟨h1, h2, h3⟩⟩

private noncomputable def schFPPullbackFst {S : Scheme.{0}} {T₁ T₂ W : SchFP S}
    (h₁ : T₁ ⟶ W) (h₂ : T₂ ⟶ W) [Etale h₁.hom.left] : schFPPullback h₁ h₂ ⟶ T₁ :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.fst h₁.hom.left h₂.hom.left) (by
    change Limits.pullback.fst h₁.hom.left h₂.hom.left ≫ T₁.obj.hom =
      Limits.pullback.snd h₁.hom.left h₂.hom.left ≫ T₂.obj.hom
    rw [← Over.w h₁.hom, ← Over.w h₂.hom, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]))

private noncomputable def schFPPullbackSnd {S : Scheme.{0}} {T₁ T₂ W : SchFP S}
    (h₁ : T₁ ⟶ W) (h₂ : T₂ ⟶ W) [Etale h₁.hom.left] : schFPPullback h₁ h₂ ⟶ T₂ :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.snd h₁.hom.left h₂.hom.left) rfl)

private lemma schFPPullback_comm {S : Scheme.{0}} {T₁ T₂ W : SchFP S}
    (h₁ : T₁ ⟶ W) (h₂ : T₂ ⟶ W) [Etale h₁.hom.left] :
    schFPPullbackFst h₁ h₂ ≫ h₁ = schFPPullbackSnd h₁ h₂ ≫ h₂ := by
  ext
  exact Limits.pullback.condition

private lemma red_isPullback_of_schFPPullback {S : Scheme.{0}} [IsLocallyNoetherian S]
    {T₁ T₂ W : SchFP S} (h₁ : T₁ ⟶ W) (h₂ : T₂ ⟶ W) [Etale h₁.hom.left] :
    IsPullback (redMap (schFPPullbackFst h₁ h₂)) (redMap (schFPPullbackSnd h₁ h₂))
      (redMap h₁) (redMap h₂) := by
  have : Etale (schFPPullbackSnd h₁ h₂).hom.left := by
    change Etale (Limits.pullback.snd h₁.hom.left h₂.hom.left); infer_instance
  have hpb0 : IsPullback (schFPPullbackFst h₁ h₂).hom.left (schFPPullbackSnd h₁ h₂).hom.left
      h₁.hom.left h₂.hom.left :=
    IsPullback.of_hasPullback h₁.hom.left h₂.hom.left
  have hpb1 : IsPullback (redMap h₁) (redι T₁) (redι W) h₁.hom.left :=
    red_isPullback_of_etale h₁
  have hpb2 : IsPullback (redMap (schFPPullbackSnd h₁ h₂)) (redι (schFPPullback h₁ h₂))
      (redι T₂) (schFPPullbackSnd h₁ h₂).hom.left :=
    red_isPullback_of_etale (schFPPullbackSnd h₁ h₂)
  have houter : IsPullback (redMap (schFPPullbackSnd h₁ h₂))
      (redι (schFPPullback h₁ h₂) ≫ (schFPPullbackFst h₁ h₂).hom.left)
      (redι T₂ ≫ h₂.hom.left) h₁.hom.left :=
    hpb2.paste_vert hpb0.flip
  rw [← redMap_comp_ι (schFPPullbackFst h₁ h₂), ← redMap_comp_ι h₂] at houter
  have hcomm : redMap (schFPPullbackFst h₁ h₂) ≫ redMap h₁ =
      redMap (schFPPullbackSnd h₁ h₂) ≫ redMap h₂ := by
    rw [← redMap_comp, ← redMap_comp, schFPPullback_comm]
  exact IsPullback.of_right houter.flip hcomm hpb1.flip

private lemma fppf_arrows_isSheafFor_gmZ {B : Scheme.{0}} {I : Type 1} {X : I → Scheme.{0}}
    (π : ∀ i : I, X i ⟶ B)
    (hflat : ∀ i, Flat (π i)) (hlfp : ∀ i, LocallyOfFinitePresentation (π i))
    (hsurj : ∀ y : B, ∃ (i : I) (x : X i), π i x = y) :
    Presieve.IsSheafFor (yoneda.obj GmZ) (Presieve.ofArrows X π) := by
  have hcov : Presieve.ofArrows X π ∈ Scheme.fppfPrecoverage.coverings B := by
    refine ⟨?_, ?_⟩
    · intro y
      rcases hsurj y with ⟨i, x, hx⟩
      exact ⟨Scheme.forget.obj (X i), Scheme.forget.map (π i),
        Presieve.map.of (Presieve.ofArrows.mk i), ⟨x, hx⟩⟩
    · intro Z f hf
      cases hf with
      | mk i => exact ⟨hflat i, hlfp i⟩
  have hmem : Sieve.generate (Presieve.ofArrows X π) ∈ Scheme.fppfTopology B :=
    Precoverage.Saturate.of B (Presieve.ofArrows X π) hcov
  have hsh : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj GmZ) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj GmZ)
  exact (Presieve.isSheafFor_iff_generate (Presieve.ofArrows X π)).mpr (hsh _ hmem)

private lemma exists_etale_lift_of_nisnevich_pullback {S : Scheme.{0}} [IsLocallyNoetherian S]
    {V W : SchFP S} (f : W ⟶ V) {R : Presieve V} (hR : R ∈ (nisnevichPrecoverage S).coverings V)
    (y : redObj W) :
    ∃ (T : SchFP S) (h : T ⟶ W),
      (Sieve.pullback f (Sieve.generate R)).arrows h ∧ Etale h.hom.left ∧
      ∃ z : redObj T, redMap h z = y := by
  rcases hR.2 (f.hom.left (redι W y)) with ⟨U, g, hgR, x, hxg, _⟩
  have : Etale g.hom.left := hR.1 g hgR
  let T := schFPPullback g f
  let p₁ : T ⟶ U := schFPPullbackFst g f
  let p₂ : T ⟶ W := schFPPullbackSnd g f
  have hp₂_et : Etale p₂.hom.left := by
    change Etale (Limits.pullback.snd g.hom.left f.hom.left); infer_instance
  have hp₂_mem : (Sieve.pullback f (Sieve.generate R)).arrows p₂ := by
    change (Sieve.generate R).arrows (p₂ ≫ f)
    rw [← schFPPullback_comm g f]
    exact ⟨U, p₁, g, hgR, rfl⟩
  rcases Scheme.Pullback.exists_preimage_pullback x (redι W y) hxg with ⟨z0, _, hz0⟩
  rcases redι_surjective T z0 with ⟨z, hz⟩
  refine ⟨T, p₂, hp₂_mem, hp₂_et, z, ?_⟩
  apply (redι W).isClosedEmbedding.injective
  have hfac : redι W (redMap p₂ z) = p₂.hom.left (redι T z) :=
    congrFun (congrArg (fun (q : redObj T ⟶ W.obj.left) => (q : _ → _)) (redMap_comp_ι p₂)) z
  rw [hfac, hz]
  exact hz0

private lemma sheafG_isSheaf (S : Scheme.{0}) [IsLocallyNoetherian S] :
    Presieve.IsSheaf (nisnevichTopology S) (sheafG S) := by
  rw [nisnevichTopology, Precoverage.isSheaf_toGrothendieck_iff]
  intro V W f R hR
  set S' : Sieve W := Sieve.pullback f (Sieve.generate R)
  let I : Type 1 := { p : Σ T : SchFP S, (T ⟶ W) // S'.arrows p.2 ∧ Etale p.2.hom.left }
  let X : I → Scheme.{0} := fun i => redObj i.1.1
  let π : ∀ i : I, X i ⟶ redObj W := fun i => redMap i.1.2
  have hfppf : Presieve.IsSheafFor (yoneda.obj GmZ) (Presieve.ofArrows X π) := by
    refine fppf_arrows_isSheafFor_gmZ π ?_ ?_ ?_
    · intro i; have := i.2.2; have := etale_redMap i.1.2; infer_instance
    · intro i; have := i.2.2; have := etale_redMap i.1.2; infer_instance
    · intro y
      rcases exists_etale_lift_of_nisnevich_pullback f hR y with ⟨T, h, hmem, het, z, hz⟩
      exact ⟨⟨⟨T, h⟩, hmem, het⟩, z, hz⟩
  rw [Presieve.isSheafFor_arrows_iff] at hfppf
  intro x hxCompat
  let yFam : ∀ i : I, (yoneda.obj GmZ).obj (op (X i)) := fun i => x i.1.2 i.2.1
  have hyCompat : Presieve.Arrows.Compatible (yoneda.obj GmZ) π yFam := by
    intro i₁ i₂ Z a₁ a₂ hcomm
    have := i₁.2.2
    have hpb := red_isPullback_of_schFPPullback i₁.1.2 i₂.1.2
    let l : Z ⟶ redObj (schFPPullback i₁.1.2 i₂.1.2) := hpb.lift a₁ a₂ hcomm
    have hcompat := hxCompat (schFPPullbackFst i₁.1.2 i₂.1.2) (schFPPullbackSnd i₁.1.2 i₂.1.2)
      i₁.2.1 i₂.2.1 (schFPPullback_comm i₁.1.2 i₂.1.2)
    change redMap (schFPPullbackFst i₁.1.2 i₂.1.2) ≫ yFam i₁ =
      redMap (schFPPullbackSnd i₁.1.2 i₂.1.2) ≫ yFam i₂ at hcompat
    change a₁ ≫ yFam i₁ = a₂ ≫ yFam i₂
    calc a₁ ≫ yFam i₁
        = (l ≫ redMap (schFPPullbackFst i₁.1.2 i₂.1.2)) ≫ yFam i₁ :=
          congrArg (· ≫ yFam i₁) (hpb.lift_fst a₁ a₂ hcomm).symm
      _ = l ≫ redMap (schFPPullbackFst i₁.1.2 i₂.1.2) ≫ yFam i₁ := Category.assoc _ _ _
      _ = l ≫ redMap (schFPPullbackSnd i₁.1.2 i₂.1.2) ≫ yFam i₂ := congrArg (l ≫ ·) hcompat
      _ = (l ≫ redMap (schFPPullbackSnd i₁.1.2 i₂.1.2)) ≫ yFam i₂ := (Category.assoc _ _ _).symm
      _ = a₂ ≫ yFam i₂ := congrArg (· ≫ yFam i₂) (hpb.lift_snd a₁ a₂ hcomm)
  rcases hfppf yFam hyCompat with ⟨t, ht, ht_uniq⟩
  refine ⟨t, ?_, ?_⟩
  · intro T k hk
    change redMap k ≫ t = x k hk
    let XK : I → Scheme.{0} := fun i =>
      have := i.2.2; redObj (schFPPullback i.1.2 k)
    let πK : ∀ i : I, XK i ⟶ redObj T := fun i =>
      have := i.2.2; redMap (schFPPullbackSnd i.1.2 k)
    have hfppfK : Presieve.IsSheafFor (yoneda.obj GmZ) (Presieve.ofArrows XK πK) := by
      refine fppf_arrows_isSheafFor_gmZ πK ?_ ?_ ?_
      · intro i
        have := i.2.2
        have : Etale (schFPPullbackSnd i.1.2 k).hom.left := by
          change Etale (Limits.pullback.snd i.1.2.hom.left k.hom.left); infer_instance
        have := etale_redMap (schFPPullbackSnd i.1.2 k)
        infer_instance
      · intro i
        have := i.2.2
        have : Etale (schFPPullbackSnd i.1.2 k).hom.left := by
          change Etale (Limits.pullback.snd i.1.2.hom.left k.hom.left); infer_instance
        have := etale_redMap (schFPPullbackSnd i.1.2 k)
        infer_instance
      · intro yT
        rcases exists_etale_lift_of_nisnevich_pullback f hR (redMap k yT) with
          ⟨Ti, hi, hmem, het, zi, hzi⟩
        let i : I := ⟨⟨Ti, hi⟩, hmem, het⟩
        have hpb := red_isPullback_of_schFPPullback hi k
        have hfac : hi.hom.left (redι Ti zi) = k.hom.left (redι T yT) := by
          have h1 : redι W (redMap hi zi) = hi.hom.left (redι Ti zi) :=
            congrFun (congrArg (fun (q : redObj Ti ⟶ W.obj.left) => (q : _ → _))
              (redMap_comp_ι hi)) zi
          have h2 : redι W (redMap k yT) = k.hom.left (redι T yT) :=
            congrFun (congrArg (fun (q : redObj T ⟶ W.obj.left) => (q : _ → _))
              (redMap_comp_ι k)) yT
          rw [← h1, hzi, h2]
        rcases Scheme.Pullback.exists_preimage_pullback (redι Ti zi) (redι T yT) hfac with
          ⟨z0, _, hz0⟩
        rcases redι_surjective (schFPPullback hi k) z0 with ⟨z, hz⟩
        refine ⟨i, z, ?_⟩
        apply (redι T).isClosedEmbedding.injective
        have h3 : redι T (redMap (schFPPullbackSnd hi k) z) =
            (schFPPullbackSnd hi k).hom.left (redι (schFPPullback hi k) z) :=
          congrFun (congrArg (fun (q : redObj (schFPPullback hi k) ⟶ T.obj.left) => (q : _ → _))
            (redMap_comp_ι (schFPPullbackSnd hi k))) z
        rw [h3, hz]
        exact hz0
    apply hfppfK.isSeparatedFor.ext
    intro Z g hg
    cases hg with
    | mk i =>
      have := i.2.2
      change redMap (schFPPullbackSnd i.1.2 k) ≫ (redMap k ≫ t) =
        redMap (schFPPullbackSnd i.1.2 k) ≫ x k hk
      rw [← Category.assoc, ← redMap_comp, ← schFPPullback_comm i.1.2 k, redMap_comp,
          Category.assoc, show redMap i.1.2 ≫ t = yFam i from ht i]
      have hcompat := hxCompat (schFPPullbackFst i.1.2 k) (schFPPullbackSnd i.1.2 k)
        i.2.1 hk (schFPPullback_comm i.1.2 k)
      exact hcompat
  · intro t' ht'
    exact ht_uniq t' (fun i => ht' i.1.2 i.2.1)

private noncomputable def a1ZeroSection {Y P : Scheme.{0}} {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z)) :
    Y ⟶ P :=
  let zeroA1 : Spec (CommRingCat.of ℤ) ⟶ A1Z :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
  hpb.lift (𝟙 Y) (Limits.terminal.from Y ≫ terminalIsoSpecZ.hom ≫ zeroA1)
    (by apply Limits.terminal.hom_ext)

private lemma a1ZeroSection_comp {Y P : Scheme.{0}} {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z)) :
    a1ZeroSection hpb ≫ p = 𝟙 Y :=
  hpb.lift_fst _ _ _

private lemma sheafG_a1Inv_scheme {Y P : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    {p : P ⟶ Y} {q : P ⟶ A1Z}
    (hpb : IsPullback p q (Limits.terminal.from Y) (Limits.terminal.from A1Z)) :
    Function.Bijective (fun u : Y ⟶ GmZ => p ≫ u) := by
  let i₀ : Y ⟶ P := a1ZeroSection hpb
  have hi₀ : i₀ ≫ p = 𝟙 Y := a1ZeroSection_comp hpb
  constructor
  · intro u₁ u₂ hu
    dsimp at hu
    have h := congrArg (i₀ ≫ ·) hu
    rw [← Category.assoc, ← Category.assoc, hi₀, Category.id_comp, Category.id_comp] at h
    exact h
  · intro u
    refine ⟨i₀ ≫ u, ?_⟩
    dsimp
    -- Check p ≫ i₀ ≫ u = u on the open cover { p ⁻¹ᵁ Uo | Uo ∈ Y.affineOpens }
    let 𝒰 : P.OpenCover := {
      I₀ := Y.affineOpens
      X := fun Uo => (p ⁻¹ᵁ Uo.1 : Scheme)
      f := fun Uo => (p ⁻¹ᵁ Uo.1).ι
      mem₀ := by
        refine ⟨?_, ?_⟩
        · intro x
          rcases Scheme.isBasis_affineOpens Y |>.exists_subset_of_mem_open
              (Set.mem_univ (p x)) isOpen_univ with ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩
          exact ⟨Scheme.forget.obj (p ⁻¹ᵁ U : Scheme), Scheme.forget.map (p ⁻¹ᵁ U).ι,
            Presieve.map.of (Presieve.ofArrows.mk (⟨U, hUaff⟩ : Y.affineOpens)), ⟨⟨x, hxU⟩, rfl⟩⟩
        · intro Z g hg
          cases hg with
          | mk Uo => infer_instance }
    apply 𝒰.hom_ext
    intro Uo
    change (p ⁻¹ᵁ Uo.1).ι ≫ p ≫ i₀ ≫ u = (p ⁻¹ᵁ Uo.1).ι ≫ u
    let R := Γ(Y, Uo.1)
    have : _root_.IsReduced R := AlgebraicGeometry.IsReduced.component_reduced Uo.1
    let isoP := a1AffineOpenIso hpb Uo.2
    let φ : LaurentPolynomial ℤ →+* Polynomial R :=
      (Spec.homEquiv (isoP.inv ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u)).hom
    have hunit : IsUnit (φ (LaurentPolynomial.T 1)) :=
      isUnit_iff_exists_inv.mpr ⟨φ (LaurentPolynomial.T (-1)), by
        rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, map_one]⟩
    rcases isUnit_polynomial_of_isReduced hunit with ⟨r, _, hr⟩
    let φ₀ : LaurentPolynomial ℤ →+* R := (Polynomial.evalRingHom (0 : R)).comp φ
    have hφ_eq : φ = Polynomial.C.comp φ₀ := by
      apply laurentPolynomial_ringHom_ext
      change φ (LaurentPolynomial.T 1) =
        Polynomial.C (Polynomial.eval 0 (φ (LaurentPolynomial.T 1)))
      rw [← hr, Polynomial.eval_C]
    have hspec : isoP.inv ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u =
        Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) ≫
          Spec.map (CommRingCat.ofHom φ₀) := by
      have h1 : isoP.inv ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u = Spec.map (CommRingCat.ofHom φ) :=
        (Spec.homEquiv.symm_apply_apply (isoP.inv ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u)).symm
      rw [h1]
      have hcomp : CommRingCat.ofHom φ =
          CommRingCat.ofHom φ₀ ≫ CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R) := by
        apply CommRingCat.hom_ext; exact hφ_eq
      rw [hcomp, Spec.map_comp]
    let vU : (Uo.1 : Scheme) ⟶ GmZ := Uo.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ₀)
    have hu_fac : (p ⁻¹ᵁ Uo.1).ι ≫ u = p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl ≫ vU := by
      calc (p ⁻¹ᵁ Uo.1).ι ≫ u
          = isoP.hom ≫ isoP.inv ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        _ = isoP.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) ≫
              Spec.map (CommRingCat.ofHom φ₀) := congrArg (isoP.hom ≫ ·) hspec
        _ = (isoP.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) ≫
              Spec.map (CommRingCat.ofHom φ₀) := (Category.assoc _ _ _).symm
        _ = (p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl ≫ Uo.2.isoSpec.hom) ≫
              Spec.map (CommRingCat.ofHom φ₀) :=
            congrArg (· ≫ _) (a1AffineOpenIso_fst hpb Uo.2)
        _ = p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl ≫ vU := Category.assoc _ _ _
    have hle_i₀ : Uo.1 ≤ i₀ ⁻¹ᵁ (p ⁻¹ᵁ Uo.1) := by
      intro y hy
      change p (i₀ y) ∈ Uo.1
      have hpi : p (i₀ y) = y :=
        congrFun (congrArg (fun (h : Y ⟶ Y) => (h : Y → Y)) hi₀) y
      rw [hpi]; exact hy
    let i₀U : (Uo.1 : Scheme) ⟶ (p ⁻¹ᵁ Uo.1 : Scheme) := i₀.resLE (p ⁻¹ᵁ Uo.1) Uo.1 hle_i₀
    have hi₀U_p : i₀U ≫ p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl = 𝟙 (Uo.1 : Scheme) := by
      rw [← cancel_mono Uo.1.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
          Scheme.Hom.resLE_comp_ι, Category.assoc, hi₀, Category.comp_id, Category.id_comp]
    have hvU : vU = Uo.1.ι ≫ i₀ ≫ u := by
      calc vU = 𝟙 (Uo.1 : Scheme) ≫ vU := (Category.id_comp _).symm
        _ = (i₀U ≫ p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl) ≫ vU := congrArg (· ≫ vU) hi₀U_p.symm
        _ = i₀U ≫ (p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl ≫ vU) := Category.assoc _ _ _
        _ = i₀U ≫ (p ⁻¹ᵁ Uo.1).ι ≫ u := congrArg (i₀U ≫ ·) hu_fac.symm
        _ = (i₀U ≫ (p ⁻¹ᵁ Uo.1).ι) ≫ u := (Category.assoc _ _ _).symm
        _ = (Uo.1.ι ≫ i₀) ≫ u := congrArg (· ≫ u) (Scheme.Hom.resLE_comp_ι i₀ hle_i₀)
        _ = Uo.1.ι ≫ i₀ ≫ u := Category.assoc _ _ _
    rw [hu_fac, hvU, ← Category.assoc (p.resLE Uo.1 (p ⁻¹ᵁ Uo.1) le_rfl),
        Scheme.Hom.resLE_comp_ι, Category.assoc]

private lemma sheafG_a1Inv (S : Scheme.{0}) {U V : SchFP S} (p : U ⟶ V) (hp : IsA1Projection p) :
    Function.Bijective ((sheafG S).map p.op) := by
  rcases red_isPullback_of_a1 hp with ⟨q, hpb⟩
  have : AlgebraicGeometry.IsReduced (redObj V) := isReduced_redObj V
  exact sheafG_a1Inv_scheme hpb

private def StalkOneCond {S : Scheme.{0}} (U : SchFP S)
    (uv : (redObj U ⟶ GmZ) × (redObj U ⟶ GmZ)) : Prop :=
  ∀ x : redObj U,
    ((redObj U).presheaf.germ ⊤ x trivial) ((uv.1.appTop).hom gmT1) = 1 ∨
    ((redObj U).presheaf.germ ⊤ x trivial) ((uv.2.appTop).hom gmT1) = 1

private lemma stalkOneCond_pullback {S : Scheme.{0}} {U V : SchFP S} (f : U ⟶ V)
    {uv : (redObj V ⟶ GmZ) × (redObj V ⟶ GmZ)} (huv : StalkOneCond V uv) :
    StalkOneCond U (redMap f ≫ uv.1, redMap f ≫ uv.2) := by
  intro x
  have h1 : ((redObj U).presheaf.germ ⊤ x trivial) (((redMap f ≫ uv.1).appTop).hom gmT1) =
      (((redMap f).stalkMap x).hom)
        (((redObj V).presheaf.germ ⊤ (redMap f x) trivial) ((uv.1.appTop).hom gmT1)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (Scheme.Hom.germ_stalkMap_apply (redMap f) ⊤ x trivial ((uv.1.appTop).hom gmT1)).symm
  have h2 : ((redObj U).presheaf.germ ⊤ x trivial) (((redMap f ≫ uv.2).appTop).hom gmT1) =
      (((redMap f).stalkMap x).hom)
        (((redObj V).presheaf.germ ⊤ (redMap f x) trivial) ((uv.2.appTop).hom gmT1)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (Scheme.Hom.germ_stalkMap_apply (redMap f) ⊤ x trivial ((uv.2.appTop).hom gmT1)).symm
  rcases huv (redMap f x) with h | h
  · left; rw [h1, h, map_one]
  · right; rw [h2, h, map_one]

private noncomputable def sheafF (S : Scheme.{0}) : (SchFP S)ᵒᵖ ⥤ Type 0 where
  obj U := { uv : (redObj U.unop ⟶ GmZ) × (redObj U.unop ⟶ GmZ) // StalkOneCond U.unop uv }
  map f := TypeCat.ofHom (fun s =>
    ⟨(redMap f.unop ≫ s.1.1, redMap f.unop ≫ s.1.2), stalkOneCond_pullback f.unop s.2⟩)
  map_id U := ConcreteCategory.ext (DFunLike.ext _ _ fun s =>
    Subtype.ext (Prod.ext
      (by change redMap (𝟙 U.unop) ≫ s.1.1 = s.1.1; rw [redMap_id, Category.id_comp])
      (by change redMap (𝟙 U.unop) ≫ s.1.2 = s.1.2; rw [redMap_id, Category.id_comp])))
  map_comp f g := ConcreteCategory.ext (DFunLike.ext _ _ fun s =>
    Subtype.ext (Prod.ext
      (by
        change redMap (g.unop ≫ f.unop) ≫ s.1.1 = redMap g.unop ≫ redMap f.unop ≫ s.1.1
        rw [redMap_comp, Category.assoc])
      (by
        change redMap (g.unop ≫ f.unop) ≫ s.1.2 = redMap g.unop ≫ redMap f.unop ≫ s.1.2
        rw [redMap_comp, Category.assoc])))

private lemma sheafF_isSheaf (S : Scheme.{0}) [IsLocallyNoetherian S] :
    Presieve.IsSheaf (nisnevichTopology S) (sheafF S) := by
  have hG := sheafG_isSheaf S
  rw [nisnevichTopology, Precoverage.isSheaf_toGrothendieck_iff] at hG ⊢
  intro V W f R hR
  have hGW := hG (f := f) R hR
  set S' : Sieve W := Sieve.pullback f (Sieve.generate R)
  intro x hxCompat
  let x1 : Presieve.FamilyOfElements (sheafG S) S'.arrows := fun _ g hg => (x g hg).1.1
  let x2 : Presieve.FamilyOfElements (sheafG S) S'.arrows := fun _ g hg => (x g hg).1.2
  have hx1 : x1.Compatible := fun _ _ _ h₁ h₂ _ _ hg₁ hg₂ hcomm =>
    congrArg (fun z => z.1.1) (hxCompat h₁ h₂ hg₁ hg₂ hcomm)
  have hx2 : x2.Compatible := fun _ _ _ h₁ h₂ _ _ hg₁ hg₂ hcomm =>
    congrArg (fun z => z.1.2) (hxCompat h₁ h₂ hg₁ hg₂ hcomm)
  let u : redObj W ⟶ GmZ := hGW.amalgamate x1 hx1
  let v : redObj W ⟶ GmZ := hGW.amalgamate x2 hx2
  have hu : ∀ ⦃T : SchFP S⦄ (g : T ⟶ W) (hg : S'.arrows g), redMap g ≫ u = (x g hg).1.1 :=
    fun _ g hg => hGW.valid_glue hx1 g hg
  have hv : ∀ ⦃T : SchFP S⦄ (g : T ⟶ W) (hg : S'.arrows g), redMap g ≫ v = (x g hg).1.2 :=
    fun _ g hg => hGW.valid_glue hx2 g hg
  have hcond : StalkOneCond W (u, v) := by
    intro y
    rcases exists_etale_lift_of_nisnevich_pullback f hR y with ⟨T, h, hmem, het, z, hz⟩
    subst hz
    have : Etale h.hom.left := het
    have : Etale (redMap h) := etale_redMap h
    have : Flat (redMap h) := inferInstance
    have hflat : ((redMap h).stalkMap z).hom.Flat := Flat.stalkMap (redMap h) z
    have hinj : Function.Injective ((redMap h).stalkMap z).hom :=
      flat_localHom_injective ((redMap h).stalkMap z).hom hflat
    have hcondT := (x h hmem).2 z
    rw [← hu h hmem, ← hv h hmem] at hcondT
    have h1 : (((redMap h).stalkMap z).hom)
        (((redObj W).presheaf.germ ⊤ (redMap h z) trivial) ((u.appTop).hom gmT1)) =
        ((redObj T).presheaf.germ ⊤ z trivial) (((redMap h ≫ u).appTop).hom gmT1) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      exact Scheme.Hom.germ_stalkMap_apply (redMap h) ⊤ z trivial ((u.appTop).hom gmT1)
    have h2 : (((redMap h).stalkMap z).hom)
        (((redObj W).presheaf.germ ⊤ (redMap h z) trivial) ((v.appTop).hom gmT1)) =
        ((redObj T).presheaf.germ ⊤ z trivial) (((redMap h ≫ v).appTop).hom gmT1) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      exact Scheme.Hom.germ_stalkMap_apply (redMap h) ⊤ z trivial ((v.appTop).hom gmT1)
    rcases hcondT with hT | hT
    · left; apply hinj; rw [h1, hT, map_one]
    · right; apply hinj; rw [h2, hT, map_one]
  refine ⟨⟨(u, v), hcond⟩, ?_, ?_⟩
  · intro T g hg
    exact Subtype.ext (Prod.ext (hu g hg) (hv g hg))
  · intro s hs
    apply Subtype.ext; apply Prod.ext
    · exact hGW.isSeparatedFor.ext (fun T g hg =>
        (congrArg (fun z => z.1.1) (hs g hg)).trans (hu g hg).symm)
    · exact hGW.isSeparatedFor.ext (fun T g hg =>
        (congrArg (fun z => z.1.2) (hs g hg)).trans (hv g hg).symm)

private lemma sheafF_a1Inv (S : Scheme.{0}) {U V : SchFP S} (p : U ⟶ V) (hp : IsA1Projection p) :
    Function.Bijective ((sheafF S).map p.op) := by
  rcases red_isPullback_of_a1 hp with ⟨q, hpb⟩
  have : AlgebraicGeometry.IsReduced (redObj V) := isReduced_redObj V
  have hGbij := sheafG_a1Inv_scheme hpb
  let i₀ : redObj V ⟶ redObj U := a1ZeroSection hpb
  have hi₀ : i₀ ≫ redMap p = 𝟙 (redObj V) := a1ZeroSection_comp hpb
  constructor
  · intro s₁ s₂ hs
    apply Subtype.ext; apply Prod.ext
    · exact hGbij.1 (congrArg (fun z => z.1.1) hs)
    · exact hGbij.1 (congrArg (fun z => z.1.2) hs)
  · intro s
    rcases hGbij.2 s.1.1 with ⟨u₀, hu₀⟩
    rcases hGbij.2 s.1.2 with ⟨v₀, hv₀⟩
    have hu₀_eq : u₀ = i₀ ≫ s.1.1 := by
      rw [← hu₀, ← Category.assoc, hi₀, Category.id_comp]
    have hv₀_eq : v₀ = i₀ ≫ s.1.2 := by
      rw [← hv₀, ← Category.assoc, hi₀, Category.id_comp]
    have hcond : StalkOneCond V (u₀, v₀) := by
      intro y
      rw [hu₀_eq, hv₀_eq]
      have h1 : ((redObj V).presheaf.germ ⊤ y trivial) (((i₀ ≫ s.1.1).appTop).hom gmT1) =
          ((i₀.stalkMap y).hom)
            (((redObj U).presheaf.germ ⊤ (i₀ y) trivial) ((s.1.1.appTop).hom gmT1)) := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        exact (Scheme.Hom.germ_stalkMap_apply i₀ ⊤ y trivial ((s.1.1.appTop).hom gmT1)).symm
      have h2 : ((redObj V).presheaf.germ ⊤ y trivial) (((i₀ ≫ s.1.2).appTop).hom gmT1) =
          ((i₀.stalkMap y).hom)
            (((redObj U).presheaf.germ ⊤ (i₀ y) trivial) ((s.1.2.appTop).hom gmT1)) := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        exact (Scheme.Hom.germ_stalkMap_apply i₀ ⊤ y trivial ((s.1.2.appTop).hom gmT1)).symm
      rcases s.2 (i₀ y) with h | h
      · left; rw [h1, h, map_one]
      · right; rw [h2, h, map_one]
    exact ⟨⟨(u₀, v₀), hcond⟩, Subtype.ext (Prod.ext hu₀ hv₀)⟩

private lemma isMotivicLocal_discPSh_sheafF (S : Scheme.{0}) [IsLocallyNoetherian S] :
    IsMotivicLocal (discPSh (sheafF S)) :=
  ⟨isProjFibrant_discPSh (sheafF S),
   fun _ _ p hp => isDerivedMapEquiv_hypercover_of_isSheaf (sheafF S) (sheafF_isSheaf S) p hp,
   fun _ _ p hp =>
     isDerivedMapEquiv_a1_of_a1Inv (sheafF S) (fun _ _ q hq => sheafF_a1Inv S q hq) p hp⟩

/-! ## Section 4: Nodal curve counterexample over every field `k` -/

private noncomputable def eval1 (k : Type) [Field k] : LaurentPolynomial k →ₐ[k] k :=
  AddMonoidAlgebra.lift k k ℤ (1 : Multiplicative ℤ →* k)

private lemma eval1_C (k : Type) [Field k] (a : k) : eval1 k (LaurentPolynomial.C a) = a := by
  change eval1 k (algebraMap k (LaurentPolynomial k) a) = a
  exact (eval1 k).commutes a

private lemma eval1_T (k : Type) [Field k] (n : ℤ) : eval1 k (LaurentPolynomial.T n) = 1 := by
  change AddMonoidAlgebra.lift k k ℤ (1 : Multiplicative ℤ →* k) (AddMonoidAlgebra.single n 1) = 1
  rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]

private noncomputable def nodalSubalgebra (k : Type) [Field k] :
    Subalgebra k (LaurentPolynomial k × LaurentPolynomial k) where
  carrier := { p | eval1 k p.1 = eval1 k p.2 }
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at ha hb ⊢
    rw [ha, hb]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at ha hb ⊢
    rw [ha, hb]
  algebraMap_mem' c := rfl

private abbrev NodalRing (k : Type) [Field k] : Type := (nodalSubalgebra k : Type)

private noncomputable def nodalFst (k : Type) [Field k] :
    NodalRing k →ₐ[k] LaurentPolynomial k where
  toFun r := r.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def nodalSnd (k : Type) [Field k] :
    NodalRing k →ₐ[k] LaurentPolynomial k where
  toFun r := r.1.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma nodalFst_surj (k : Type) [Field k] : Function.Surjective (nodalFst k) := by
  intro p
  exact ⟨⟨(p, LaurentPolynomial.C (eval1 k p)), by
    change eval1 k p = eval1 k (LaurentPolynomial.C (eval1 k p)); rw [eval1_C]⟩, rfl⟩

private lemma nodalSnd_surj (k : Type) [Field k] : Function.Surjective (nodalSnd k) := by
  intro p
  exact ⟨⟨(LaurentPolynomial.C (eval1 k p), p), by
    change eval1 k (LaurentPolynomial.C (eval1 k p)) = eval1 k p; rw [eval1_C]⟩, rfl⟩

private lemma isDomain_laurentPolynomial (k : Type) [Field k] : IsDomain (LaurentPolynomial k) := by
  have : IsLocalization.Away (Polynomial.X : Polynomial k) (LaurentPolynomial k) :=
    LaurentPolynomial.isLocalization
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (R := Polynomial k)
    (M := Submonoid.powers (Polynomial.X : Polynomial k)) (LaurentPolynomial k) ?_
  intro x hx
  rcases hx with ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)

private lemma isReduced_nodalRing (k : Type) [Field k] : _root_.IsReduced (NodalRing k) := by
  have : IsDomain (LaurentPolynomial k) := isDomain_laurentPolynomial k
  have hprod : _root_.IsReduced (LaurentPolynomial k × LaurentPolynomial k) := by
    constructor
    intro p ⟨n, hn⟩
    exact Prod.ext
      (IsNilpotent.eq_zero ⟨n, congrArg Prod.fst hn⟩)
      (IsNilpotent.eq_zero ⟨n, congrArg Prod.snd hn⟩)
  exact isReduced_of_injective_ringHom (nodalSubalgebra k).val.toRingHom Subtype.val_injective

private lemma connectedSpace_spec_nodalRing (k : Type) [Field k] :
    ConnectedSpace (Spec (CommRingCat.of (NodalRing k))) := by
  have : IsDomain (LaurentPolynomial k) := isDomain_laurentPolynomial k
  have hnt : Nontrivial (NodalRing k) := ⟨⟨0, 1, fun h => by
    have h1 : (0 : LaurentPolynomial k) = 1 := congrArg (fun r : NodalRing k => r.1.1) h
    exact zero_ne_one h1⟩⟩
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, ?_⟩
  · rcases Ideal.exists_maximal (NodalRing k) with ⟨M, hM⟩
    exact ⟨⟨M, hM.isPrime⟩⟩
  · intro s hs
    rcases PrimeSpectrum.isClopen_iff.mp hs with ⟨e, he, rfl⟩
    have hidem : ∀ p : LaurentPolynomial k, p * p = p → p = 0 ∨ p = 1 := by
      intro p hp
      have h0 : p * (p - 1) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have h1 := hidem e.1.1 (congrArg (fun r : NodalRing k => r.1.1) he)
    have h2 := hidem e.1.2 (congrArg (fun r : NodalRing k => r.1.2) he)
    have he01 : e = 0 ∨ e = 1 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; exact Subtype.ext (Prod.ext h1 h2)
      · exfalso
        have h : eval1 k e.1.1 = eval1 k e.1.2 := e.2
        rw [h1, h2, map_zero, map_one] at h
        exact zero_ne_one h
      · exfalso
        have h : eval1 k e.1.1 = eval1 k e.1.2 := e.2
        rw [h1, h2, map_one, map_zero] at h
        exact one_ne_zero h
      · right; exact Subtype.ext (Prod.ext h1 h2)
    rcases he01 with rfl | rfl
    · left; rw [PrimeSpectrum.basicOpen_zero]; rfl
    · right; rw [PrimeSpectrum.basicOpen_one]; rfl

private lemma smooth_laurentPolynomial (k : Type) [Field k] :
    Algebra.Smooth k (LaurentPolynomial k) := by
  have : Algebra.FinitePresentation k k := Algebra.FinitePresentation.self k
  have : Algebra.FinitePresentation k (Polynomial k) := Algebra.FinitePresentation.polynomial k k
  have : Algebra.Smooth k (Polynomial k) := ⟨Algebra.FormallySmooth.polynomial k, inferInstance⟩
  have : IsLocalization.Away (Polynomial.X : Polynomial k) (LaurentPolynomial k) :=
    LaurentPolynomial.isLocalization
  have : Algebra.FormallySmooth (Polynomial k) (LaurentPolynomial k) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial k))
  have : Algebra.FinitePresentation (Polynomial k) (LaurentPolynomial k) :=
    IsLocalization.Away.finitePresentation (Polynomial.X : Polynomial k)
  have : Algebra.Smooth (Polynomial k) (LaurentPolynomial k) := ⟨inferInstance, inferInstance⟩
  have : IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change LaurentPolynomial.C c = Polynomial.toLaurent (Polynomial.C c)
      rw [Polynomial.toLaurent_C]
  exact Algebra.Smooth.comp k (Polynomial k) (LaurentPolynomial k)

private lemma finitePresentation_nodalRing (k : Type) [Field k] :
    Algebra.FinitePresentation k (NodalRing k) := by
  let x₁ : NodalRing k := ⟨(LaurentPolynomial.T 1 - 1, 0), by
    change eval1 k (LaurentPolynomial.T 1 - 1) = eval1 k 0
    rw [map_sub, eval1_T, map_one, sub_self, map_zero]⟩
  let y₁ : NodalRing k := ⟨(LaurentPolynomial.T (-1) - 1, 0), by
    change eval1 k (LaurentPolynomial.T (-1) - 1) = eval1 k 0
    rw [map_sub, eval1_T, map_one, sub_self, map_zero]⟩
  let x₂ : NodalRing k := ⟨(0, LaurentPolynomial.T 1 - 1), by
    change eval1 k 0 = eval1 k (LaurentPolynomial.T 1 - 1)
    rw [map_sub, eval1_T, map_one, sub_self, map_zero]⟩
  let y₂ : NodalRing k := ⟨(0, LaurentPolynomial.T (-1) - 1), by
    change eval1 k 0 = eval1 k (LaurentPolynomial.T (-1) - 1)
    rw [map_sub, eval1_T, map_one, sub_self, map_zero]⟩
  let φ : MvPolynomial (Fin 4) k →ₐ[k] NodalRing k := MvPolynomial.aeval ![x₁, y₁, x₂, y₂]
  have hx₁ : x₁ ∈ φ.range := ⟨MvPolynomial.X 0, by simp [φ]⟩
  have hy₁ : y₁ ∈ φ.range := ⟨MvPolynomial.X 1, by simp [φ]⟩
  have hx₂ : x₂ ∈ φ.range := ⟨MvPolynomial.X 2, by simp [φ]⟩
  have hy₂ : y₂ ∈ φ.range := ⟨MvPolynomial.X 3, by simp [φ]⟩
  let mkL (p : LaurentPolynomial k) : NodalRing k :=
    ⟨(p - LaurentPolynomial.C (eval1 k p), 0), by
      change eval1 k (p - LaurentPolynomial.C (eval1 k p)) = eval1 k 0
      rw [map_sub, eval1_C, sub_self, map_zero]⟩
  let mkR (q : LaurentPolynomial k) : NodalRing k :=
    ⟨(0, q - LaurentPolynomial.C (eval1 k q)), by
      change eval1 k 0 = eval1 k (q - LaurentPolynomial.C (eval1 k q))
      rw [map_sub, eval1_C, sub_self, map_zero]⟩
  have hleft : ∀ p : LaurentPolynomial k, mkL p ∈ φ.range := by
    intro p
    induction p using LaurentPolynomial.induction_on with
    | h_C a =>
      have h0 : mkL (LaurentPolynomial.C a) = 0 := by
        apply Subtype.ext; apply Prod.ext
        · change LaurentPolynomial.C a - LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a)) = 0
          rw [eval1_C, sub_self]
        · rfl
      rw [h0]; exact φ.range.zero_mem
    | h_add ih₁ ih₂ =>
      rename_i p₁ p₂
      have heq : mkL (p₁ + p₂) = mkL p₁ + mkL p₂ := by
        apply Subtype.ext; apply Prod.ext
        · change (p₁ + p₂) - LaurentPolynomial.C (eval1 k (p₁ + p₂)) =
            (p₁ - LaurentPolynomial.C (eval1 k p₁)) + (p₂ - LaurentPolynomial.C (eval1 k p₂))
          rw [map_add, map_add]; ring
        · change (0 : LaurentPolynomial k) = 0 + 0; rw [add_zero]
      rw [heq]; exact φ.range.add_mem ih₁ ih₂
    | h_C_mul_T n a ih =>
      have heq : mkL (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1)) =
          mkL (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * x₁ +
          mkL (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) +
          algebraMap k (NodalRing k) a * x₁ := by
        apply Subtype.ext; apply Prod.ext
        · change LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1) -
            LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1))) =
            (LaurentPolynomial.C a * LaurentPolynomial.T ↑n -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T ↑n))) *
              (LaurentPolynomial.T 1 - 1) +
            (LaurentPolynomial.C a * LaurentPolynomial.T ↑n -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T ↑n))) +
            LaurentPolynomial.C a * (LaurentPolynomial.T 1 - 1)
          rw [map_mul (eval1 k), map_mul (eval1 k), eval1_C, eval1_T, eval1_T, mul_one,
              LaurentPolynomial.T_add]
          ring
        · change (0 : LaurentPolynomial k) = 0 * 0 + 0 + LaurentPolynomial.C a * 0
          ring
      rw [heq]
      exact φ.range.add_mem (φ.range.add_mem (φ.range.mul_mem ih hx₁) ih)
        (φ.range.mul_mem (φ.range.algebraMap_mem a) hx₁)
    | h_C_mul_T_Z n a ih =>
      have heq : mkL (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1)) =
          mkL (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * y₁ +
          mkL (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) +
          algebraMap k (NodalRing k) a * y₁ := by
        apply Subtype.ext; apply Prod.ext
        · change LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1) -
            LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1))) =
            (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n) -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)))) *
              (LaurentPolynomial.T (-1) - 1) +
            (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n) -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)))) +
            LaurentPolynomial.C a * (LaurentPolynomial.T (-1) - 1)
          rw [map_mul (eval1 k), map_mul (eval1 k), eval1_C, eval1_T, eval1_T, mul_one,
              show (-↑n - 1 : ℤ) = -↑n + (-1) from sub_eq_add_neg _ _, LaurentPolynomial.T_add]
          ring
        · change (0 : LaurentPolynomial k) = 0 * 0 + 0 + LaurentPolynomial.C a * 0
          ring
      rw [heq]
      exact φ.range.add_mem (φ.range.add_mem (φ.range.mul_mem ih hy₁) ih)
        (φ.range.mul_mem (φ.range.algebraMap_mem a) hy₁)
  have hright : ∀ q : LaurentPolynomial k, mkR q ∈ φ.range := by
    intro q
    induction q using LaurentPolynomial.induction_on with
    | h_C a =>
      have h0 : mkR (LaurentPolynomial.C a) = 0 := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · change LaurentPolynomial.C a - LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a)) = 0
          rw [eval1_C, sub_self]
      rw [h0]; exact φ.range.zero_mem
    | h_add ih₁ ih₂ =>
      rename_i q₁ q₂
      have heq : mkR (q₁ + q₂) = mkR q₁ + mkR q₂ := by
        apply Subtype.ext; apply Prod.ext
        · change (0 : LaurentPolynomial k) = 0 + 0; rw [add_zero]
        · change (q₁ + q₂) - LaurentPolynomial.C (eval1 k (q₁ + q₂)) =
            (q₁ - LaurentPolynomial.C (eval1 k q₁)) + (q₂ - LaurentPolynomial.C (eval1 k q₂))
          rw [map_add, map_add]; ring
      rw [heq]; exact φ.range.add_mem ih₁ ih₂
    | h_C_mul_T n a ih =>
      have heq : mkR (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1)) =
          mkR (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * x₂ +
          mkR (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) +
          algebraMap k (NodalRing k) a * x₂ := by
        apply Subtype.ext; apply Prod.ext
        · change (0 : LaurentPolynomial k) = 0 * 0 + 0 + LaurentPolynomial.C a * 0
          ring
        · change LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1) -
            LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1))) =
            (LaurentPolynomial.C a * LaurentPolynomial.T ↑n -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T ↑n))) *
              (LaurentPolynomial.T 1 - 1) +
            (LaurentPolynomial.C a * LaurentPolynomial.T ↑n -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T ↑n))) +
            LaurentPolynomial.C a * (LaurentPolynomial.T 1 - 1)
          rw [map_mul (eval1 k), map_mul (eval1 k), eval1_C, eval1_T, eval1_T, mul_one,
              LaurentPolynomial.T_add]
          ring
      rw [heq]
      exact φ.range.add_mem (φ.range.add_mem (φ.range.mul_mem ih hx₂) ih)
        (φ.range.mul_mem (φ.range.algebraMap_mem a) hx₂)
    | h_C_mul_T_Z n a ih =>
      have heq : mkR (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1)) =
          mkR (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * y₂ +
          mkR (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) +
          algebraMap k (NodalRing k) a * y₂ := by
        apply Subtype.ext; apply Prod.ext
        · change (0 : LaurentPolynomial k) = 0 * 0 + 0 + LaurentPolynomial.C a * 0
          ring
        · change LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1) -
            LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1))) =
            (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n) -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)))) *
              (LaurentPolynomial.T (-1) - 1) +
            (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n) -
              LaurentPolynomial.C (eval1 k (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)))) +
            LaurentPolynomial.C a * (LaurentPolynomial.T (-1) - 1)
          rw [map_mul (eval1 k), map_mul (eval1 k), eval1_C, eval1_T, eval1_T, mul_one,
              show (-↑n - 1 : ℤ) = -↑n + (-1) from sub_eq_add_neg _ _, LaurentPolynomial.T_add]
          ring
      rw [heq]
      exact φ.range.add_mem (φ.range.add_mem (φ.range.mul_mem ih hy₂) ih)
        (φ.range.mul_mem (φ.range.algebraMap_mem a) hy₂)
  have hsurj : Function.Surjective φ := by
    intro r
    rcases r with ⟨⟨p, q⟩, hpq⟩
    have heq : (⟨(p, q), hpq⟩ : NodalRing k) =
        algebraMap k (NodalRing k) (eval1 k p) + mkL p + mkR q := by
      apply Subtype.ext; apply Prod.ext
      · change p = LaurentPolynomial.C (eval1 k p) + (p - LaurentPolynomial.C (eval1 k p)) + 0
        ring
      · change q = LaurentPolynomial.C (eval1 k p) + 0 + (q - LaurentPolynomial.C (eval1 k q))
        rw [hpq]; ring
    rw [heq]
    exact φ.range.add_mem (φ.range.add_mem (φ.range.algebraMap_mem _) (hleft p)) (hright q)
  have : IsNoetherianRing (MvPolynomial (Fin 4) k) := MvPolynomial.isNoetherianRing
  have : Algebra.FinitePresentation k (MvPolynomial (Fin 4) k) := inferInstance
  exact Algebra.FinitePresentation.of_surjective hsurj (IsNoetherian.noetherian _)

private def NodalBranch (k : Type) [Field k] (_ : Fin 2) : Type := LaurentPolynomial k

private noncomputable instance (k : Type) [Field k] (i : Fin 2) : CommRing (NodalBranch k i) :=
  inferInstanceAs (CommRing (LaurentPolynomial k))

private noncomputable instance (k : Type) [Field k] (i : Fin 2) : Algebra k (NodalBranch k i) :=
  inferInstanceAs (Algebra k (LaurentPolynomial k))

private noncomputable instance (k : Type) [Field k] (i : Fin 2) :
    Algebra (NodalRing k) (NodalBranch k i) :=
  if i = 0 then (nodalFst k).toRingHom.toAlgebra else (nodalSnd k).toRingHom.toAlgebra

private lemma nodalBranch_algebraMap_zero (k : Type) [Field k] (r : NodalRing k) :
    (algebraMap (NodalRing k) (NodalBranch k 0) r : LaurentPolynomial k) = r.1.1 := rfl

private lemma nodalBranch_algebraMap_one (k : Type) [Field k] (r : NodalRing k) :
    (algebraMap (NodalRing k) (NodalBranch k 1) r : LaurentPolynomial k) = r.1.2 := rfl

private lemma nodalBranch_isScalarTower (k : Type) [Field k] (i : Fin 2) :
    IsScalarTower k (NodalRing k) (NodalBranch k i) := by
  fin_cases i
  · exact ⟨fun c r x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          map_mul, mul_assoc]
      rfl⟩
  · exact ⟨fun c r x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          map_mul, mul_assoc]
      rfl⟩

private noncomputable def nodalTensorEquiv (k : Type) [Field k] :
    TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1) ≃ₐ[k] k := by
  haveI : IsScalarTower k (NodalRing k) (NodalBranch k 0) := nodalBranch_isScalarTower k 0
  haveI : IsScalarTower k (NodalRing k) (NodalBranch k 1) := nodalBranch_isScalarTower k 1
  letI instAlgK : Algebra (NodalRing k) k :=
    ((eval1 k).toRingHom.comp (nodalFst k).toRingHom).toAlgebra
  haveI : IsScalarTower k (NodalRing k) k := ⟨fun c r x => by
    change eval1 k ((c • r).1.1) * x = c • (eval1 k r.1.1 * x)
    have hsm : (c • r).1.1 = LaurentPolynomial.C c * r.1.1 := by
      rw [Algebra.smul_def]; rfl
    rw [hsm, map_mul, eval1_C, smul_eq_mul, mul_assoc]⟩
  let e0 : NodalBranch k 0 →ₐ[NodalRing k] k := {
    toFun := fun p => eval1 k p
    map_one' := map_one (eval1 k)
    map_mul' := map_mul (eval1 k)
    map_zero' := map_zero (eval1 k)
    map_add' := map_add (eval1 k)
    commutes' := fun _ => rfl }
  let e1 : NodalBranch k 1 →ₐ[NodalRing k] k := {
    toFun := fun q => eval1 k q
    map_one' := map_one (eval1 k)
    map_mul' := map_mul (eval1 k)
    map_zero' := map_zero (eval1 k)
    map_add' := map_add (eval1 k)
    commutes' := fun r => r.2.symm }
  let fwd : TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1) →ₐ[k] k :=
    (Algebra.TensorProduct.lift e0 e1 (fun _ _ => Commute.all _ _)).restrictScalars k
  let bwd : k →ₐ[k] TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1) :=
    Algebra.ofId k _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro c
    change fwd (bwd c) = c
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one]
  · apply AlgHom.ext; intro x
    change bwd (fwd x) = x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
    | tmul p q =>
      let pL : LaurentPolynomial k := p
      let qL : LaurentPolynomial k := q
      let pC : NodalBranch k 0 := LaurentPolynomial.C (eval1 k pL)
      let pD : NodalBranch k 0 := pL - LaurentPolynomial.C (eval1 k pL)
      let qC : NodalBranch k 1 := LaurentPolynomial.C (eval1 k qL)
      let qD : NodalBranch k 1 := qL - LaurentPolynomial.C (eval1 k qL)
      let rp : NodalRing k := ⟨(pL - LaurentPolynomial.C (eval1 k pL), 0), by
        change eval1 k (pL - LaurentPolynomial.C (eval1 k pL)) = eval1 k 0
        rw [map_sub, eval1_C, sub_self, map_zero]⟩
      let rq : NodalRing k := ⟨(0, qL - LaurentPolynomial.C (eval1 k qL)), by
        change eval1 k 0 = eval1 k (qL - LaurentPolynomial.C (eval1 k qL))
        rw [map_sub, eval1_C, sub_self, map_zero]⟩
      have hzero1 : pD ⊗ₜ[NodalRing k] q = 0 := by
        have h1 : pD = rp • (1 : NodalBranch k 0) := by
          change pL - LaurentPolynomial.C (eval1 k pL) = (pL - LaurentPolynomial.C (eval1 k pL)) * 1
          rw [mul_one]
        rw [h1, TensorProduct.smul_tmul]
        have h2 : rp • q = (0 : NodalBranch k 1) := by
          change (0 : LaurentPolynomial k) * qL = 0
          rw [zero_mul]
        rw [h2, TensorProduct.tmul_zero]
      have hzero2 : pC ⊗ₜ[NodalRing k] qD = 0 := by
        have h1 : qD = rq • (1 : NodalBranch k 1) := by
          change qL - LaurentPolynomial.C (eval1 k qL) = (qL - LaurentPolynomial.C (eval1 k qL)) * 1
          rw [mul_one]
        rw [h1, ← TensorProduct.smul_tmul]
        have h2 : rq • pC = (0 : NodalBranch k 0) := by
          change (0 : LaurentPolynomial k) * LaurentPolynomial.C (eval1 k pL) = 0
          rw [zero_mul]
        rw [h2, TensorProduct.zero_tmul]
      have hp_split : p = pC + pD := by
        change pL = LaurentPolynomial.C (eval1 k pL) + (pL - LaurentPolynomial.C (eval1 k pL)); ring
      have hq_split : q = qC + qD := by
        change qL = LaurentPolynomial.C (eval1 k qL) + (qL - LaurentPolynomial.C (eval1 k qL)); ring
      have hred : p ⊗ₜ[NodalRing k] q = pC ⊗ₜ[NodalRing k] qC := by
        conv_lhs => rw [hp_split]
        rw [TensorProduct.add_tmul, hzero1, add_zero]
        conv_lhs => rw [hq_split]
        rw [TensorProduct.tmul_add, hzero2, add_zero]
      have hfwd_pq : fwd (p ⊗ₜ[NodalRing k] q) = eval1 k pL * eval1 k qL := by
        dsimp [fwd]; rfl
      rw [hfwd_pq, hred]
      have hC1 : pC = (algebraMap k (NodalRing k) (eval1 k pL)) • (1 : NodalBranch k 0) := by
        change LaurentPolynomial.C (eval1 k pL) = LaurentPolynomial.C (eval1 k pL) * 1
        rw [mul_one]
      have hC2 : qC = (algebraMap k (NodalRing k) (eval1 k qL)) • (1 : NodalBranch k 1) := by
        change LaurentPolynomial.C (eval1 k qL) = LaurentPolynomial.C (eval1 k qL) * 1
        rw [mul_one]
      rw [hC1, hC2, ← TensorProduct.smul_tmul, smul_smul, ← map_mul (algebraMap k (NodalRing k)),
          ← TensorProduct.smul_tmul']
      change algebraMap k (TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1))
          (eval1 k pL * eval1 k qL) =
        (algebraMap k (NodalRing k) (eval1 k qL * eval1 k pL)) •
          ((1 : NodalBranch k 0) ⊗ₜ[NodalRing k] (1 : NodalBranch k 1))
      rw [mul_comm (eval1 k qL), Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          IsScalarTower.algebraMap_smul]

private lemma nodalTensorEquiv_tmul (k : Type) [Field k]
    (p : NodalBranch k 0) (q : NodalBranch k 1) :
    nodalTensorEquiv k (p ⊗ₜ[NodalRing k] q) = eval1 k p * eval1 k q := by
  dsimp [nodalTensorEquiv]
  rfl

private lemma ringHom_finitePresentation_algebraMap {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A] :
    (algebraMap R A).FinitePresentation := by
  change @Algebra.FinitePresentation R A _ _ (algebraMap R A).toAlgebra
  have h : (algebraMap R A).toAlgebra = ‹Algebra R A› := Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]; infer_instance

private lemma ringHom_smooth_algebraMap {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] :
    (algebraMap R A).Smooth := by
  change @Algebra.Smooth R _ A _ (algebraMap R A).toAlgebra
  have h : (algebraMap R A).toAlgebra = ‹Algebra R A› := Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]; infer_instance

private noncomputable def nodalX (k : Type) [Field k] : SchFP (Spec (CommRingCat.of k)) :=
  have : Algebra.FinitePresentation k (NodalRing k) := finitePresentation_nodalRing k
  let f := Spec.map (CommRingCat.ofHom (algebraMap k (NodalRing k)))
  have hfp : LocallyOfFinitePresentation f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      ringHom_finitePresentation_algebraMap
  have hqc : QuasiCompact f := inferInstance
  have hqs : QuasiSeparated f := inferInstance
  ⟨Over.mk f, ⟨hfp, hqc, hqs⟩⟩

private noncomputable def nodalBranchSch (k : Type) [Field k] (i : Fin 2) :
    SchFP (Spec (CommRingCat.of k)) :=
  have : Algebra.Smooth k (LaurentPolynomial k) := smooth_laurentPolynomial k
  have : Algebra.FinitePresentation k (NodalBranch k i) :=
    inferInstanceAs (Algebra.FinitePresentation k (LaurentPolynomial k))
  let f := Spec.map (CommRingCat.ofHom (algebraMap k (NodalBranch k i)))
  have hfp : LocallyOfFinitePresentation f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      ringHom_finitePresentation_algebraMap
  have hqc : QuasiCompact f := inferInstance
  have hqs : QuasiSeparated f := inferInstance
  ⟨Over.mk f, ⟨hfp, hqc, hqs⟩⟩

private noncomputable def nodalBranchι (k : Type) [Field k] (i : Fin 2) :
    nodalBranchSch k i ⟶ nodalX k :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (algebraMap (NodalRing k) (NodalBranch k i)))) (by
      have := nodalBranch_isScalarTower k i
      change Spec.map (CommRingCat.ofHom (algebraMap (NodalRing k) (NodalBranch k i))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (NodalRing k))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (NodalBranch k i)))
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact (IsScalarTower.algebraMap_eq k (NodalRing k) (NodalBranch k i)).symm))

private noncomputable def nodalZ (k : Type) [Field k] : ClosedCover (nodalX k) 2 where
  Z := nodalBranchSch k
  ι := nodalBranchι k
  isClosed i := by
    apply IsClosedImmersion.spec_of_surjective
    fin_cases i
    · exact nodalFst_surj k
    · exact nodalSnd_surj k
  covers P := by
    have hprime : P.asIdeal.IsPrime := P.isPrime
    let K0 : Ideal (NodalRing k) := RingHom.ker (nodalFst k).toRingHom
    let K1 : Ideal (NodalRing k) := RingHom.ker (nodalSnd k).toRingHom
    have hle : K0 ≤ P.asIdeal ∨ K1 ≤ P.asIdeal := by
      by_cases h0 : K0 ≤ P.asIdeal
      · exact Or.inl h0
      · right
        rw [SetLike.not_le_iff_exists] at h0
        rcases h0 with ⟨r, hr0, hrP⟩
        intro s hs1
        have hrs : r * s = 0 := by
          apply Subtype.ext; apply Prod.ext
          · change (nodalFst k).toRingHom r * s.1.1 = 0; rw [hr0, zero_mul]
          · change r.1.2 * (nodalSnd k).toRingHom s = 0; rw [hs1, mul_zero]
        exact (hprime.mem_or_mem (by rw [hrs]; exact P.asIdeal.zero_mem)).resolve_left hrP
    rcases hle with h0 | h1
    · refine ⟨0, ?_⟩
      let Q : Ideal (NodalBranch k 0) :=
        Ideal.map (algebraMap (NodalRing k) (NodalBranch k 0)) P.asIdeal
      have hcomap : Ideal.comap (algebraMap (NodalRing k) (NodalBranch k 0)) Q = P.asIdeal := by
        apply le_antisymm
        · intro r hr
          rw [Ideal.mem_comap] at hr
          have hmem : ∀ y ∈ Q, ∃ a ∈ P.asIdeal,
              algebraMap (NodalRing k) (NodalBranch k 0) a = y := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
            · exact ⟨0, P.asIdeal.zero_mem, map_zero _⟩
            · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
              exact ⟨a + b, P.asIdeal.add_mem ha hb, map_add _ a b⟩
            · rintro c _ _ ⟨a, ha, rfl⟩
              rcases nodalFst_surj k c with ⟨r0, rfl⟩
              exact ⟨r0 * a, P.asIdeal.mul_mem_left r0 ha, map_mul _ r0 a⟩
          rcases hmem _ hr with ⟨a, ha, hra⟩
          have hker : r - a ∈ K0 := by
            change (nodalFst k) (r - a) = 0
            rw [map_sub, sub_eq_zero]; exact hra.symm
          have hsub : r = a + (r - a) := by ring
          rw [hsub]
          exact P.asIdeal.add_mem ha (h0 hker)
        · exact Ideal.le_comap_map
      have hQprime : Q.IsPrime := by
        rw [Ideal.isPrime_iff]
        refine ⟨?_, ?_⟩
        · intro htop
          have h1P : (1 : NodalRing k) ∈ P.asIdeal := by
            rw [← hcomap, Ideal.mem_comap, htop]; trivial
          exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1P isUnit_one)
        · intro x y hxy
          rcases nodalFst_surj k x with ⟨r, rfl⟩
          rcases nodalFst_surj k y with ⟨s, rfl⟩
          have hrs : r * s ∈ P.asIdeal := by
            rw [← hcomap, Ideal.mem_comap, map_mul]; exact hxy
          rcases hprime.mem_or_mem hrs with hr | hs
          · exact Or.inl (Ideal.mem_map_of_mem _ hr)
          · exact Or.inr (Ideal.mem_map_of_mem _ hs)
      exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext hcomap⟩
    · refine ⟨1, ?_⟩
      let Q : Ideal (NodalBranch k 1) :=
        Ideal.map (algebraMap (NodalRing k) (NodalBranch k 1)) P.asIdeal
      have hcomap : Ideal.comap (algebraMap (NodalRing k) (NodalBranch k 1)) Q = P.asIdeal := by
        apply le_antisymm
        · intro r hr
          rw [Ideal.mem_comap] at hr
          have hmem : ∀ y ∈ Q, ∃ a ∈ P.asIdeal,
              algebraMap (NodalRing k) (NodalBranch k 1) a = y := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
            · exact ⟨0, P.asIdeal.zero_mem, map_zero _⟩
            · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
              exact ⟨a + b, P.asIdeal.add_mem ha hb, map_add _ a b⟩
            · rintro c _ _ ⟨a, ha, rfl⟩
              rcases nodalSnd_surj k c with ⟨r0, rfl⟩
              exact ⟨r0 * a, P.asIdeal.mul_mem_left r0 ha, map_mul _ r0 a⟩
          rcases hmem _ hr with ⟨a, ha, hra⟩
          have hker : r - a ∈ K1 := by
            change (nodalSnd k) (r - a) = 0
            rw [map_sub, sub_eq_zero]; exact hra.symm
          have hsub : r = a + (r - a) := by ring
          rw [hsub]
          exact P.asIdeal.add_mem ha (h1 hker)
        · exact Ideal.le_comap_map
      have hQprime : Q.IsPrime := by
        rw [Ideal.isPrime_iff]
        refine ⟨?_, ?_⟩
        · intro htop
          have h1P : (1 : NodalRing k) ∈ P.asIdeal := by
            rw [← hcomap, Ideal.mem_comap, htop]; trivial
          exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1P isUnit_one)
        · intro x y hxy
          rcases nodalSnd_surj k x with ⟨r, rfl⟩
          rcases nodalSnd_surj k y with ⟨s, rfl⟩
          have hrs : r * s ∈ P.asIdeal := by
            rw [← hcomap, Ideal.mem_comap, map_mul]; exact hxy
          rcases hprime.mem_or_mem hrs with hr | hs
          · exact Or.inl (Ideal.mem_map_of_mem _ hr)
          · exact Or.inr (Ideal.mem_map_of_mem _ hs)
      exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext hcomap⟩

private noncomputable def eval1Branch (k : Type) [Field k] (i : Fin 2) :
    NodalBranch k i →+* k :=
  (eval1 k).toRingHom

private noncomputable def nodalZ01 (k : Type) [Field k] : SchFP (Spec (CommRingCat.of k)) :=
  have hfp : LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of k))) := inferInstance
  have hqc : QuasiCompact (𝟙 (Spec (CommRingCat.of k))) := inferInstance
  have hqs : QuasiSeparated (𝟙 (Spec (CommRingCat.of k))) := inferInstance
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of k))), ⟨hfp, hqc, hqs⟩⟩

private noncomputable def nodalπ0 (k : Type) [Field k] : nodalZ01 k ⟶ (nodalZ k).Z 0 :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (eval1Branch k 0))) (by
      change Spec.map (CommRingCat.ofHom (eval1Branch k 0)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (NodalBranch k 0))) =
        𝟙 (Spec (CommRingCat.of k))
      rw [← Spec.map_comp]
      have h1 : CommRingCat.ofHom (algebraMap k (NodalBranch k 0)) ≫
          CommRingCat.ofHom (eval1Branch k 0) = 𝟙 (CommRingCat.of k) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro c; exact eval1_C k c
      rw [h1, Spec.map_id]))

private noncomputable def nodalπ1 (k : Type) [Field k] : nodalZ01 k ⟶ (nodalZ k).Z 1 :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (eval1Branch k 1))) (by
      change Spec.map (CommRingCat.ofHom (eval1Branch k 1)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (NodalBranch k 1))) =
        𝟙 (Spec (CommRingCat.of k))
      rw [← Spec.map_comp]
      have h1 : CommRingCat.ofHom (algebraMap k (NodalBranch k 1)) ≫
          CommRingCat.ofHom (eval1Branch k 1) = 𝟙 (CommRingCat.of k) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro c; exact eval1_C k c
      rw [h1, Spec.map_id]))

private lemma nodal_isPullback_Z01 (k : Type) [Field k] :
    IsPullback (nodalπ0 k).hom.left (nodalπ1 k).hom.left
      ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left := by
  let eRing : CommRingCat.of (TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)) ≅
      CommRingCat.of k := {
    hom := CommRingCat.ofHom (nodalTensorEquiv k).toRingEquiv.toRingHom
    inv := CommRingCat.ofHom (nodalTensorEquiv k).symm.toRingEquiv.toRingHom
    hom_inv_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact (nodalTensorEquiv k).symm_apply_apply x
    inv_hom_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact (nodalTensorEquiv k).apply_symm_apply x }
  let eSch : Limits.pullback ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left ≅
      (nodalZ01 k).obj.left :=
    pullbackSpecIso (NodalRing k) (NodalBranch k 0) (NodalBranch k 1) ≪≫
      Scheme.Spec.mapIso eRing.op.symm
  refine (IsPullback.of_hasPullback ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left).of_iso
    eSch (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id]
    change Limits.pullback.fst _ _ = eSch.hom ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 0))
    have h1 : Spec.map eRing.inv ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 0)) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom :
            NodalBranch k 0 →+*
              TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1))) := by
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      change (nodalTensorEquiv k).symm (eval1 k p) = p ⊗ₜ[NodalRing k] (1 : NodalBranch k 1)
      apply (nodalTensorEquiv k).injective
      rw [AlgEquiv.apply_symm_apply, nodalTensorEquiv_tmul,
          show eval1 k (1 : NodalBranch k 1) = 1 from map_one (eval1 k), mul_one]
    change _ = (pullbackSpecIso (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)).hom ≫
      Spec.map eRing.inv ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 0))
    rw [h1]
    exact (pullbackSpecIso_hom_fst (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)).symm
  · simp only [Iso.refl_hom, Category.comp_id]
    change Limits.pullback.snd _ _ = eSch.hom ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 1))
    have h1 : Spec.map eRing.inv ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 1)) =
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight (R := NodalRing k) (A := NodalBranch k 0)
            (B := NodalBranch k 1) : NodalBranch k 1 →ₐ[NodalRing k]
              TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)) :
            NodalBranch k 1 →+*
              TensorProduct (NodalRing k) (NodalBranch k 0) (NodalBranch k 1))) := by
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q
      change (nodalTensorEquiv k).symm (eval1 k q) = (1 : NodalBranch k 0) ⊗ₜ[NodalRing k] q
      apply (nodalTensorEquiv k).injective
      rw [AlgEquiv.apply_symm_apply, nodalTensorEquiv_tmul,
          show eval1 k (1 : NodalBranch k 0) = 1 from map_one (eval1 k), one_mul]
    change _ = (pullbackSpecIso (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)).hom ≫
      Spec.map eRing.inv ≫ Spec.map (CommRingCat.ofHom (eval1Branch k 1))
    rw [h1]
    exact (pullbackSpecIso_hom_snd (NodalRing k) (NodalBranch k 0) (NodalBranch k 1)).symm

private lemma smooth_of_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : Smooth f :=
  inferInstance

private lemma nodal_smooth_branches (k : Type) [Field k] (i : Fin 2) :
    Smooth ((nodalZ k).Z i).obj.hom := by
  have : Algebra.Smooth k (LaurentPolynomial k) := smooth_laurentPolynomial k
  have : Algebra.Smooth k (NodalBranch k i) :=
    inferInstanceAs (Algebra.Smooth k (LaurentPolynomial k))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ringHom_smooth_algebraMap

private lemma nodal_smooth_intersection (k : Type) [Field k] :
    Smooth (Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left ≫
      ((nodalZ k).Z 0).obj.hom) := by
  let hpb := nodal_isPullback_Z01 k
  have hw : (nodalπ0 k).hom.left ≫ ((nodalZ k).Z 0).obj.hom = 𝟙 (nodalZ01 k).obj.left :=
    (nodalπ0 k).hom.w
  have hfst : Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left =
      hpb.isoPullback.inv ≫ (nodalπ0 k).hom.left := by
    calc Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left
        = 𝟙 _ ≫ Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left :=
          (Category.id_comp _).symm
      _ = (hpb.isoPullback.inv ≫ hpb.isoPullback.hom) ≫
            Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left :=
          congrArg (· ≫ _) hpb.isoPullback.inv_hom_id.symm
      _ = hpb.isoPullback.inv ≫ hpb.isoPullback.hom ≫
            Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left :=
          Category.assoc _ _ _
      _ = hpb.isoPullback.inv ≫ (nodalπ0 k).hom.left :=
          congrArg (_ ≫ ·) hpb.isoPullback_hom_fst
  have heq : Limits.pullback.fst ((nodalZ k).ι 0).hom.left ((nodalZ k).ι 1).hom.left ≫
      ((nodalZ k).Z 0).obj.hom = hpb.isoPullback.inv := by
    rw [hfst, Category.assoc, hw]
    change hpb.isoPullback.inv ≫ 𝟙 (nodalZ01 k).obj.left = hpb.isoPullback.inv
    rw [Category.comp_id]
  rw [heq]
  exact smooth_of_isIso hpb.isoPullback.inv

private lemma spec_germ_eq_zero_imp {R : Type} [CommRing R] (x : PrimeSpectrum R) (r : R)
    (h : ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = 0) :
    ∃ s ∉ x.asIdeal, s * r = 0 := by
  have : x.asIdeal.IsPrime := x.isPrime
  let L := Localization.AtPrime x.asIdeal
  let f : CommRingCat.of R ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap R L)
  let φ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) := Spec.map f
  let y : PrimeSpectrum L := ⟨IsLocalRing.maximalIdeal L, inferInstance⟩
  have hφy : φ y = x := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R L) (IsLocalRing.maximalIdeal L) = x.asIdeal
    exact IsLocalization.AtPrime.under_maximalIdeal L x.asIdeal
  have hgermL : ((Spec (CommRingCat.of L)).presheaf.germ ⊤ y trivial)
      ((Scheme.ΓSpecIso (CommRingCat.of L)).inv (algebraMap R L r)) = 0 := by
    have hnat := Scheme.Hom.germ_stalkMap_apply φ ⊤ y trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
    have hx' : ∀ z : Spec (CommRingCat.of R), z = x →
        ((Spec (CommRingCat.of R)).presheaf.germ ⊤ z trivial)
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = 0 := by
      intro z hz; subst hz; exact h
    rw [hx' (φ y) hφy, map_zero] at hnat
    have happ : (φ.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).inv (algebraMap R L r) := by
      have hinv := Scheme.ΓSpecIso_inv_naturality f
      have hev := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hinv) r
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hev
      exact hev.symm
    change 0 = ((Spec (CommRingCat.of L)).presheaf.germ (φ ⁻¹ᵁ ⊤) y trivial)
        ((φ.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) at hnat
    rw [happ] at hnat
    exact hnat.symm
  have hzero_top : (Scheme.ΓSpecIso (CommRingCat.of L)).inv (algebraMap R L r) = 0 := by
    have h0 : ((Spec (CommRingCat.of L)).presheaf.germ ⊤ y trivial)
        ((Scheme.ΓSpecIso (CommRingCat.of L)).inv (algebraMap R L r)) =
        ((Spec (CommRingCat.of L)).presheaf.germ ⊤ y trivial) 0 := by
      rw [hgermL, map_zero]
    rcases TopCat.Presheaf.germ_eq (Spec (CommRingCat.of L)).presheaf (U := ⊤) (V := ⊤)
        y trivial trivial _ 0 h0
      with ⟨W, hyW, iU, iV, hW⟩
    have hWtop : W = ⊤ := by
      apply TopologicalSpace.Opens.ext
      ext q
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      let Ws : Set (PrimeSpectrum L) := W.carrier
      rcases (PrimeSpectrum.isOpen_iff Ws).mp W.isOpen with ⟨T, hT⟩
      let q' : PrimeSpectrum L := q
      by_contra hqW
      have hqT : q' ∈ PrimeSpectrum.zeroLocus T := by rw [← hT]; exact hqW
      rw [PrimeSpectrum.mem_zeroLocus] at hqT
      have hqle : q'.asIdeal ≤ IsLocalRing.maximalIdeal L :=
        IsLocalRing.le_maximalIdeal q'.isPrime.ne_top
      have hyT : y ∈ PrimeSpectrum.zeroLocus T := by
        rw [PrimeSpectrum.mem_zeroLocus]
        exact le_trans hqT hqle
      rw [← hT] at hyT
      exact hyT hyW
    subst hWtop
    rw [map_zero] at hW
    have hiU : iU = 𝟙 ⊤ := Subsingleton.elim _ _
    rw [hiU, op_id, (Spec (CommRingCat.of L)).presheaf.map_id, CommRingCat.id_apply] at hW
    exact hW
  have hmap0 : algebraMap R L r = 0 := by
    have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of L)).inv).1
    apply hinj
    rw [hzero_top, map_zero]
  rcases (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl L r).mp hmap0 with ⟨⟨s, hs⟩, hsr⟩
  exact ⟨s, hs, hsr⟩

private lemma nodal_not_surjective (k : Type) [Field k] :
    ∃ α : cechComplex (nodalZ k) ⟶ discPSh (sheafF (Spec (CommRingCat.of k))),
      ¬ ∃ g : repSSet (nodalX k) ⟶ discPSh (sheafF (Spec (CommRingCat.of k))),
        cechAug (nodalZ k) ≫ g = α := by
  let S := Spec (CommRingCat.of k)
  let Z := nodalZ k
  let X := nodalX k
  -- Constant unit 1 : U ⟶ GmZ for any scheme U
  let oneGm : ∀ (U : Scheme.{0}), U ⟶ GmZ := fun U =>
    Limits.terminal.from U ≫ terminalIsoSpecZ.hom ≫
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)
  have honeGm_comp : ∀ {U V : Scheme.{0}} (f : U ⟶ V), f ≫ oneGm V = oneGm U := by
    intro U V f
    dsimp [oneGm]
    rw [← Category.assoc, ← Category.assoc, Limits.terminal.hom_ext (f ≫ Limits.terminal.from V)
        (Limits.terminal.from U), Category.assoc]
  have honeGm_appTop : ∀ (U : Scheme.{0}), ((oneGm U).appTop).hom gmT1 = 1 := by
    intro U
    change (((Limits.terminal.from U ≫ terminalIsoSpecZ.hom ≫
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)).appTop).hom) gmT1 = 1
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp,
        RingHom.comp_apply, RingHom.comp_apply]
    dsimp [gmT1]
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)
    have hev := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hnat) (LaurentPolynomial.T 1)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hev
    change (((Limits.terminal.from U).appTop).hom) (((terminalIsoSpecZ.hom).appTop).hom
      ((Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv (LaurentPolynomial.T 1)))) = 1
    rw [← hev]
    have h1 : ((AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)
        (LaurentPolynomial.T 1) = 1 := by
      change AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)
        (AddMonoidAlgebra.single 1 1) = 1
      rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
    change (((Limits.terminal.from U).appTop).hom) (((terminalIsoSpecZ.hom).appTop).hom
      (((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv)
        (((AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)
          (LaurentPolynomial.T 1)))) = 1
    rw [h1, map_one, map_one, map_one]
  -- Canonical map Z_i ⟶ GmZ sending T 1 ↦ T 1
  let mapZL (i : Fin 2) : LaurentPolynomial ℤ →+* NodalBranch k i :=
    (AddMonoidAlgebra.lift ℤ (LaurentPolynomial k) ℤ
      { toFun := fun m => LaurentPolynomial.T (Multiplicative.toAdd m)
        map_one' := LaurentPolynomial.T_zero
        map_mul' := fun a b => LaurentPolynomial.T_add _ _ }).toRingHom
  have hmapZL_T1 : ∀ i : Fin 2, (mapZL i (LaurentPolynomial.T 1) : LaurentPolynomial k) =
      LaurentPolynomial.T 1 := by
    intro i
    change AddMonoidAlgebra.lift ℤ (LaurentPolynomial k) ℤ
      { toFun := fun m => LaurentPolynomial.T (Multiplicative.toAdd m)
        map_one' := LaurentPolynomial.T_zero
        map_mul' := fun a b => LaurentPolynomial.T_add _ _ } (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  let mapZLSch (i : Fin 2) : (Z.Z i).obj.left ⟶ GmZ :=
    Spec.map (CommRingCat.ofHom (mapZL i))
  let tGm (i : Fin 2) : redObj (Z.Z i) ⟶ GmZ :=
    redι (Z.Z i) ≫ mapZLSch i
  let πLeft : ∀ i : Fin 2, (nodalZ01 k).obj.left ⟶ (Z.Z i).obj.left := fun i =>
    match i with
    | ⟨0, _⟩ => (nodalπ0 k).hom.left
    | ⟨1, _⟩ => (nodalπ1 k).hom.left
  have htGm_eval1 : ∀ i : Fin 2, πLeft i ≫ mapZLSch i = oneGm (nodalZ01 k).obj.left := by
    intro i
    have hπ : πLeft i ≫ mapZLSch i =
        Spec.map (CommRingCat.ofHom (eval1Branch k i)) ≫
          Spec.map (CommRingCat.ofHom (mapZL i)) := by
      fin_cases i <;> rfl
    rw [hπ]
    have h1 : Spec.map (CommRingCat.ofHom (eval1Branch k i)) ≫
        Spec.map (CommRingCat.ofHom (mapZL i)) =
        Spec.map (CommRingCat.ofHom ((eval1Branch k i).comp (mapZL i))) := by
      rw [← Spec.map_comp]; rfl
    have h2 : oneGm (Spec (CommRingCat.of k)) =
        Spec.map (CommRingCat.ofHom ((Int.castRingHom k).comp
          (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom)) := by
      dsimp [oneGm]
      have hterm : Limits.terminal.from (Spec (CommRingCat.of k)) ≫ terminalIsoSpecZ.hom =
          Spec.map (CommRingCat.ofHom (Int.castRingHom k)) := by
        rw [← cancel_mono terminalIsoSpecZ.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        apply Limits.terminal.hom_ext
      rw [← Category.assoc, hterm, ← Spec.map_comp]
    change _ = oneGm (Spec (CommRingCat.of k))
    rw [h1, h2]
    congr 1; apply CommRingCat.hom_ext
    apply laurentPolynomial_ringHom_ext
    change eval1 k (mapZL i (LaurentPolynomial.T 1)) =
      (Int.castRingHom k)
        ((AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)) (LaurentPolynomial.T 1))
    rw [hmapZL_T1 i, eval1_T]
    change (1 : k) = (Int.castRingHom k)
      ((AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)) (AddMonoidAlgebra.single 1 1))
    rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul, map_one]
  -- Sections s₀ on Z₀ and s₁ on Z₁
  let s₀ : (sheafF S).obj (op (Z.Z 0)) :=
    ⟨(tGm 0, oneGm (redObj (Z.Z 0))), fun x => Or.inr (by rw [honeGm_appTop, map_one])⟩
  let s₁ : (sheafF S).obj (op (Z.Z 1)) :=
    ⟨(oneGm (redObj (Z.Z 1)), tGm 1), fun x => Or.inl (by rw [honeGm_appTop, map_one])⟩
  let sSec : ∀ i : Fin 2, (sheafF S).obj (op (Z.Z i)) := fun i =>
    if i = 0 then s₀ else s₁
  have hZmono : ∀ i : Fin 2, Mono (Z.ι i) := fun i =>
    ⟨fun {W} f₁ f₂ h => by
      have := Z.isClosed i
      ext
      exact (cancel_mono (Z.ι i).hom.left).mp (congrArg (fun q => q.hom.left) h)⟩
  -- Overlap agreement for any U ⟶ Z_i and U ⟶ Z_j agreeing over X
  have hoverlap : ∀ {U : SchFP S} {i j : Fin 2} (fi : U ⟶ Z.Z i) (fj : U ⟶ Z.Z j),
      fi ≫ Z.ι i = fj ≫ Z.ι j →
      (sheafF S).map fi.op (sSec i) = (sheafF S).map fj.op (sSec j) := by
    intro U i j fi fj hcomm
    fin_cases i <;> fin_cases j
    · have := hZmono 0
      have hfeq : fi = fj := (cancel_mono (Z.ι 0)).mp hcomm
      subst hfeq; rfl
    · have hpb := nodal_isPullback_Z01 k
      let l : U.obj.left ⟶ (nodalZ01 k).obj.left :=
        hpb.lift fi.hom.left fj.hom.left (congrArg (fun q => q.hom.left) hcomm)
      have hl0 : l ≫ (nodalπ0 k).hom.left = fi.hom.left := hpb.lift_fst _ _ _
      have hl1 : l ≫ (nodalπ1 k).hom.left = fj.hom.left := hpb.lift_snd _ _ _
      have h0 : (nodalπ0 k).hom.left ≫ mapZLSch 0 = oneGm (nodalZ01 k).obj.left := htGm_eval1 0
      have h1 : (nodalπ1 k).hom.left ≫ mapZLSch 1 = oneGm (nodalZ01 k).obj.left := htGm_eval1 1
      have hfi0 : redMap fi ≫ redι (Z.Z 0) = redι U ≫ fi.hom.left := redMap_comp_ι fi
      have hfj1 : redMap fj ≫ redι (Z.Z 1) = redι U ≫ fj.hom.left := redMap_comp_ι fj
      apply Subtype.ext; apply Prod.ext
      · change redMap fi ≫ tGm 0 = redMap fj ≫ oneGm (redObj (Z.Z 1))
        dsimp [tGm]
        rw [← Category.assoc (redMap fi) (redι (Z.Z 0)), hfi0, ← hl0,
            Category.assoc, Category.assoc, h0, honeGm_comp, honeGm_comp, honeGm_comp]
      · change redMap fi ≫ oneGm (redObj (Z.Z 0)) = redMap fj ≫ tGm 1
        dsimp [tGm]
        rw [← Category.assoc (redMap fj) (redι (Z.Z 1)), hfj1, ← hl1,
            Category.assoc, Category.assoc, h1, honeGm_comp, honeGm_comp, honeGm_comp]
    · have hpb := nodal_isPullback_Z01 k
      let l : U.obj.left ⟶ (nodalZ01 k).obj.left :=
        hpb.lift fj.hom.left fi.hom.left (congrArg (fun q => q.hom.left) hcomm.symm)
      have hl0 : l ≫ (nodalπ0 k).hom.left = fj.hom.left := hpb.lift_fst _ _ _
      have hl1 : l ≫ (nodalπ1 k).hom.left = fi.hom.left := hpb.lift_snd _ _ _
      have h0 : (nodalπ0 k).hom.left ≫ mapZLSch 0 = oneGm (nodalZ01 k).obj.left := htGm_eval1 0
      have h1 : (nodalπ1 k).hom.left ≫ mapZLSch 1 = oneGm (nodalZ01 k).obj.left := htGm_eval1 1
      have hfj0 : redMap fj ≫ redι (Z.Z 0) = redι U ≫ fj.hom.left := redMap_comp_ι fj
      have hfi1 : redMap fi ≫ redι (Z.Z 1) = redι U ≫ fi.hom.left := redMap_comp_ι fi
      apply Subtype.ext; apply Prod.ext
      · change redMap fi ≫ oneGm (redObj (Z.Z 1)) = redMap fj ≫ tGm 0
        dsimp [tGm]
        rw [← Category.assoc (redMap fj) (redι (Z.Z 0)), hfj0, ← hl0,
            Category.assoc, Category.assoc, h0, honeGm_comp, honeGm_comp, honeGm_comp]
      · change redMap fi ≫ tGm 1 = redMap fj ≫ oneGm (redObj (Z.Z 0))
        dsimp [tGm]
        rw [← Category.assoc (redMap fi) (redι (Z.Z 1)), hfi1, ← hl1,
            Category.assoc, Category.assoc, h1, honeGm_comp, honeGm_comp, honeGm_comp]
    · have := hZmono 1
      have hfeq : fi = fj := (cancel_mono (Z.ι 1)).mp hcomm
      subst hfeq; rfl
  -- Define α : cechComplex Z ⟶ discPSh (sheafF S)
  let α : cechComplex Z ⟶ discPSh (sheafF S) := {
    app := fun U => {
      app := fun m => TypeCat.ofHom (fun t : CechSimplex Z U.unop m.unop.len =>
        (sheafF S).map (t.lift 0).op (sSec (t.idx 0)))
      naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun t => by
        change (sheafF S).map (t.lift (φ.unop.toOrderHom 0)).op
            (sSec (t.idx (φ.unop.toOrderHom 0))) =
          (sheafF S).map (t.lift 0).op (sSec (t.idx 0))
        exact hoverlap _ _ (t.fac (φ.unop.toOrderHom 0) 0)) }
    naturality := fun U V f => NatTrans.ext (funext fun m =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun t => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        change (sheafF S).map (f.unop ≫ t.lift 0).op (sSec (t.idx 0)) =
          (sheafF S).map f ((sheafF S).map (t.lift 0).op (sSec (t.idx 0)))
        rw [op_comp, (sheafF S).map_comp_apply]; rfl)) }
  refine ⟨α, ?_⟩
  rintro ⟨g, hg⟩
  let sX : (sheafF S).obj (op X) := yonedaDiscPShEquiv X (sheafF S) g
  have hg_eq : g = (yonedaDiscPShEquiv X (sheafF S)).symm sX :=
    ((yonedaDiscPShEquiv X (sheafF S)).symm_apply_apply g).symm
  -- Evaluate cechAug Z ≫ g = α on the 0-simplices of Z₀ and Z₁
  have hres : ∀ i : Fin 2, (sheafF S).map (Z.ι i).op sX = sSec i := by
    intro i
    let t₀ : CechSimplex Z (Z.Z i) 0 := ⟨fun _ => i, fun _ => 𝟙 (Z.Z i), fun _ _ => rfl⟩
    have hev := simpPSh_app_apply hg (op (Z.Z i)) (op ⟨0⟩) t₀
    rw [hg_eq, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply] at hev
    change (sheafF S).map (𝟙 (Z.Z i) ≫ Z.ι i).op sX =
      (sheafF S).map (𝟙 (Z.Z i)).op (sSec i) at hev
    rw [Category.id_comp, op_id, (sheafF S).map_id_apply] at hev
    exact hev
  -- Since X and Z_i are reduced, redι X and redι (Z.Z i) are isomorphisms
  have : _root_.IsReduced (NodalRing k) := isReduced_nodalRing k
  have : AlgebraicGeometry.IsReduced X.obj.left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (NodalRing k))))
  have hisoX : IsIso (redι X) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.nilradical_eq_bot])
  have : IsDomain (LaurentPolynomial k) := isDomain_laurentPolynomial k
  have hisoZ : ∀ i : Fin 2, IsIso (redι (Z.Z i)) := fun i =>
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (by
      have : _root_.IsReduced (NodalBranch k i) :=
        inferInstanceAs (_root_.IsReduced (LaurentPolynomial k))
      have : AlgebraicGeometry.IsReduced (Z.Z i).obj.left :=
        inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (NodalBranch k i))))
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.nilradical_eq_bot])
  -- Extract the global ring elements r₁, r₂ : NodalRing k corresponding to sX.1.1, sX.1.2
  let uX1 : X.obj.left ⟶ GmZ := inv (redι X) ≫ sX.1.1
  let uX2 : X.obj.left ⟶ GmZ := inv (redι X) ≫ sX.1.2
  let r₁ : NodalRing k :=
    (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).hom ((uX1.appTop).hom gmT1)
  let r₂ : NodalRing k :=
    (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).hom ((uX2.appTop).hom gmT1)
  have huX_comp : ∀ i : Fin 2, (Z.ι i).hom.left ≫ uX1 = inv (redι (Z.Z i)) ≫ (sSec i).1.1 ∧
      (Z.ι i).hom.left ≫ uX2 = inv (redι (Z.Z i)) ≫ (sSec i).1.2 := by
    intro i
    have := hisoZ i
    have hri := hres i
    have h1 : redMap (Z.ι i) ≫ sX.1.1 = (sSec i).1.1 := congrArg (fun z => z.1.1) hri
    have h2 : redMap (Z.ι i) ≫ sX.1.2 = (sSec i).1.2 := congrArg (fun z => z.1.2) hri
    have hred_eq : inv (redι (Z.Z i)) ≫ redMap (Z.ι i) = (Z.ι i).hom.left ≫ inv (redι X) := by
      rw [← cancel_mono (redι X), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id,
          redMap_comp_ι, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    refine ⟨?_, ?_⟩
    · calc (Z.ι i).hom.left ≫ uX1
          = ((Z.ι i).hom.left ≫ inv (redι X)) ≫ sX.1.1 := (Category.assoc _ _ _).symm
        _ = (inv (redι (Z.Z i)) ≫ redMap (Z.ι i)) ≫ sX.1.1 := congrArg (· ≫ _) hred_eq.symm
        _ = inv (redι (Z.Z i)) ≫ redMap (Z.ι i) ≫ sX.1.1 := Category.assoc _ _ _
        _ = inv (redι (Z.Z i)) ≫ (sSec i).1.1 := congrArg (_ ≫ ·) h1
    · calc (Z.ι i).hom.left ≫ uX2
          = ((Z.ι i).hom.left ≫ inv (redι X)) ≫ sX.1.2 := (Category.assoc _ _ _).symm
        _ = (inv (redι (Z.Z i)) ≫ redMap (Z.ι i)) ≫ sX.1.2 := congrArg (· ≫ _) hred_eq.symm
        _ = inv (redι (Z.Z i)) ≫ redMap (Z.ι i) ≫ sX.1.2 := Category.assoc _ _ _
        _ = inv (redι (Z.Z i)) ≫ (sSec i).1.2 := congrArg (_ ≫ ·) h2
  have hspec_app : ∀ (i : Fin 2) (r : NodalRing k) (u : X.obj.left ⟶ GmZ),
      r = (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).hom ((u.appTop).hom gmT1) →
      algebraMap (NodalRing k) (NodalBranch k i) r =
        (Scheme.ΓSpecIso (CommRingCat.of (NodalBranch k i))).hom
          ((((Z.ι i).hom.left ≫ u).appTop).hom gmT1) := by
    intro i r u hr
    rw [hr, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    let sU : Γ(Spec (CommRingCat.of (NodalRing k)), ⊤) := (u.appTop).hom gmT1
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap (NodalRing k) (NodalBranch k i)))
    have hev := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hnat) sU
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hev
    exact hev.symm
  have hmapZL_eval : ∀ i : Fin 2,
      ((Scheme.ΓSpecIso (CommRingCat.of (NodalBranch k i))).hom)
        (((mapZLSch i).appTop).hom gmT1) = LaurentPolynomial.T 1 := by
    intro i
    change ((Scheme.ΓSpecIso (CommRingCat.of (NodalBranch k i))).hom)
      (((Spec.map (CommRingCat.ofHom (mapZL i))).appTop).hom gmT1) = LaurentPolynomial.T 1
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (mapZL i))
    have hev := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hnat) gmT1
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hev
    rw [hev]
    dsimp [gmT1]
    have hinv : ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).hom)
        (((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv) (LaurentPolynomial.T 1)) =
        LaurentPolynomial.T 1 := by
      have hcomp := (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ))).inv_hom_id
      have h1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hcomp) (LaurentPolynomial.T 1)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1
      exact h1
    rw [hinv]
    exact hmapZL_T1 i
  have hr1_0 : r₁.1.1 = LaurentPolynomial.T 1 := by
    have h := hspec_app 0 r₁ uX1 rfl
    rw [(huX_comp 0).1] at h
    have := hisoZ 0
    have hcancel : inv (redι (Z.Z 0)) ≫ (sSec 0).1.1 = mapZLSch 0 := by
      change inv (redι (Z.Z 0)) ≫ redι (Z.Z 0) ≫ mapZLSch 0 = mapZLSch 0
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [hcancel] at h
    exact h.trans (hmapZL_eval 0)
  have hr2_1 : r₂.1.2 = LaurentPolynomial.T 1 := by
    have h := hspec_app 1 r₂ uX2 rfl
    rw [(huX_comp 1).2] at h
    have := hisoZ 1
    have hcancel : inv (redι (Z.Z 1)) ≫ (sSec 1).1.2 = mapZLSch 1 := by
      change inv (redι (Z.Z 1)) ≫ redι (Z.Z 1) ≫ mapZLSch 1 = mapZLSch 1
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [hcancel] at h
    exact h.trans (hmapZL_eval 1)
  -- Node prime P₀ = ker (eval1 ∘ fst)
  let evNode : NodalRing k →+* k := (eval1 k).toRingHom.comp (nodalFst k).toRingHom
  have hP0prime : (RingHom.ker evNode).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : NodalRing k) ∈ RingHom.ker evNode := by rw [htop]; trivial
      change evNode 1 = 0 at h1; rw [map_one] at h1; exact one_ne_zero h1
    · intro a b hab
      change evNode (a * b) = 0 at hab
      rw [map_mul] at hab
      exact mul_eq_zero.mp hab
  let P₀ : PrimeSpectrum (NodalRing k) := ⟨RingHom.ker evNode, hP0prime⟩
  let x₀ : redObj X := (inv (redι X)) P₀
  have hT1_ne_one : (LaurentPolynomial.T 1 : LaurentPolynomial k) - 1 ≠ 0 := by
    intro h0
    have : IsLocalization.Away (Polynomial.X : Polynomial k) (LaurentPolynomial k) :=
      LaurentPolynomial.isLocalization
    have hinj : Function.Injective (algebraMap (Polynomial k) (LaurentPolynomial k)) :=
      IsLocalization.injective (M := Submonoid.powers (Polynomial.X : Polynomial k))
        (LaurentPolynomial k) (fun x hx => by
          rcases hx with ⟨n, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero))
    have hX : algebraMap (Polynomial k) (LaurentPolynomial k) (Polynomial.X - 1) = 0 := by
      rw [map_sub, map_one]
      change Polynomial.toLaurent Polynomial.X - 1 = 0
      rw [Polynomial.toLaurent_X]
      exact h0
    have hpoly0 : (Polynomial.X : Polynomial k) - 1 = 0 := hinj (by rwa [map_zero])
    have hev := congrArg (Polynomial.eval (0 : k)) hpoly0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub,
      Polynomial.eval_zero, neg_eq_zero] at hev
    exact one_ne_zero hev
  have hgerm_transfer : ∀ (u : redObj X ⟶ GmZ) (r : NodalRing k),
      r = (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).hom
          (((inv (redι X) ≫ u).appTop).hom gmT1) →
      ((redObj X).presheaf.germ ⊤ x₀ trivial) ((u.appTop).hom gmT1) = 1 →
      ((Spec (CommRingCat.of (NodalRing k))).presheaf.germ ⊤ P₀ trivial)
          ((Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).inv (r - 1)) = 0 := by
    intro u r hr h1
    let sTop : Γ(Spec (CommRingCat.of (NodalRing k)), ⊤) := ((inv (redι X) ≫ u).appTop).hom gmT1
    have hinv_r : (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).inv r = sTop := by
      rw [hr]
      have hcomp := (Scheme.ΓSpecIso (CommRingCat.of (NodalRing k))).hom_inv_id
      have hc := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) hcomp) sTop
      rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hc
      exact hc
    rw [map_sub, map_one, hinv_r]
    change (((Spec (CommRingCat.of (NodalRing k))).presheaf.germ ⊤ P₀ trivial).hom) (sTop - 1) = 0
    rw [map_sub, map_one, sub_eq_zero]
    have hst := Scheme.Hom.germ_stalkMap_apply (inv (redι X)) ⊤ P₀ trivial ((u.appTop).hom gmT1)
    change ((inv (redι X)).stalkMap P₀)
        (((redObj X).presheaf.germ ⊤ x₀ trivial) ((u.appTop).hom gmT1)) =
      ((Spec (CommRingCat.of (NodalRing k))).presheaf.germ ⊤ P₀ trivial)
        (((inv (redι X)).appTop) ((u.appTop).hom gmT1)) at hst
    rw [h1, map_one] at hst
    change ((Spec (CommRingCat.of (NodalRing k))).presheaf.germ ⊤ P₀ trivial)
      (((inv (redι X) ≫ u).appTop).hom gmT1) = 1
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact hst.symm
  rcases sX.2 x₀ with h1 | h2
  · have h0 := hgerm_transfer sX.1.1 r₁ rfl h1
    rcases spec_germ_eq_zero_imp P₀ (r₁ - 1) h0 with ⟨s, hsP0, hsr⟩
    have hfst : s.1.1 * (LaurentPolynomial.T 1 - 1) = 0 := by
      have := congrArg (fun w : NodalRing k => w.1.1) hsr
      change s.1.1 * (r₁.1.1 - 1) = 0 at this
      rwa [hr1_0] at this
    have hs1 : s.1.1 = 0 := (mul_eq_zero.mp hfst).resolve_right hT1_ne_one
    exact hsP0 (show eval1 k s.1.1 = 0 by rw [hs1, map_zero])
  · have h0 := hgerm_transfer sX.1.2 r₂ rfl h2
    rcases spec_germ_eq_zero_imp P₀ (r₂ - 1) h0 with ⟨s, hsP0, hsr⟩
    have hsnd : s.1.2 * (LaurentPolynomial.T 1 - 1) = 0 := by
      have := congrArg (fun w : NodalRing k => w.1.2) hsr
      change s.1.2 * (r₂.1.2 - 1) = 0 at this
      rwa [hr2_1] at this
    have hs2 : s.1.2 = 0 := (mul_eq_zero.mp hsnd).resolve_right hT1_ne_one
    exact hsP0 (show eval1 k s.1.1 = 0 by rw [s.2, hs2, map_zero])

/-! ## Section 5: Projective cofibrancy of `repSSet X` and 2-branch `cechComplex Z`, and Part 1 -/

private lemma boundary_zero_empty (m : SimplexCategoryᵒᵖ)
    (x : (SSet.boundary.{0} 0).obj m) : False :=
  x.2 (fun y => ⟨0, Fin.ext ((Nat.lt_one_iff.mp ((SSet.stdSimplex.asOrderHom x.1) 0).isLt).trans
    (Nat.lt_one_iff.mp y.isLt).symm)⟩)

private lemma yonedaEquiv_comp_apply {K L : SSet.{0}} {n : SimplexCategory}
    (f : SSet.stdSimplex.{0}.obj n ⟶ K) (g : K ⟶ L) :
    SSet.yonedaEquiv (f ≫ g) = (g.app (op n)) (SSet.yonedaEquiv f) := by
  change ((f ≫ g).app (op n)) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
    (g.app (op n)) ((f.app (op n)) (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
  rw [NatTrans.comp_app, types_comp_apply]

private lemma sset_stdSimplex_app_eq {K : SSet.{0}} {n : SimplexCategory}
    (f : SSet.stdSimplex.{0}.obj n ⟶ K) {m : SimplexCategoryᵒᵖ} (φ : m.unop ⟶ n) :
    (f.app m) (SSet.stdSimplex.objEquiv.symm φ) = (K.map φ.op) (SSet.yonedaEquiv f) := by
  have hnat := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _)) (f.naturality φ.op))
    (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  rw [types_comp_apply, types_comp_apply] at hnat
  have hmap : ((SSet.stdSimplex.{0}.obj n).map φ.op) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      SSet.stdSimplex.objEquiv.symm φ := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change φ ≫ 𝟙 n = φ
    rw [Category.comp_id]
  rw [hmap] at hnat
  exact hnat

private lemma isProjCofibrant_repSSet {S : Scheme.{0}} (X : SchFP S) :
    IsProjCofibrant (repSSet X) := by
  intro E B p hp g
  let b₀ : (B.obj (op X)).obj (op ⟨0⟩) := (g.app (op X)).app (op ⟨0⟩) (𝟙 X)
  let β : (SSet.boundary.{0} 0).toSSet ⟶ E.obj (op X) := {
    app := fun m => TypeCat.ofHom (fun x => False.elim (boundary_zero_empty m x))
    naturality := fun m₁ m₂ _ => ConcreteCategory.ext (DFunLike.ext _ _ fun x =>
      False.elim (boundary_zero_empty m₁ x)) }
  have hsq : CommSq β (SSet.boundary.{0} 0).ι (p.app (op X)) (SSet.yonedaEquiv.symm b₀) :=
    ⟨NatTrans.ext (funext fun m => ConcreteCategory.ext (DFunLike.ext _ _ fun x =>
      False.elim (boundary_zero_empty m x)))⟩
  have := hp X 0
  let l : SSet.stdSimplex.{0}.obj ⟨0⟩ ⟶ E.obj (op X) := hsq.lift
  let e₀ : (E.obj (op X)).obj (op ⟨0⟩) := SSet.yonedaEquiv l
  have he₀ : ((p.app (op X)).app (op ⟨0⟩)) e₀ = b₀ := by
    have hfac : l ≫ p.app (op X) = SSet.yonedaEquiv.symm b₀ := hsq.fac_right
    have hy := congrArg SSet.yonedaEquiv hfac
    rw [yonedaEquiv_comp_apply, Equiv.apply_symm_apply] at hy
    exact hy
  let h : repSSet X ⟶ E := {
    app := fun U => {
      app := fun m => TypeCat.ofHom (fun f : U.unop ⟶ X =>
        ((E.obj U).map (SimplexCategory.const m.unop ⟨0⟩ 0).op)
          (((E.map f.op).app (op ⟨0⟩)) e₀))
      naturality := fun m₁ m₂ φ => ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
        rw [types_comp_apply, types_comp_apply]
        change ((E.obj U).map (SimplexCategory.const m₂.unop ⟨0⟩ 0).op)
            (((E.map f.op).app (op ⟨0⟩)) e₀) =
          ((E.obj U).map φ) (((E.obj U).map (SimplexCategory.const m₁.unop ⟨0⟩ 0).op)
            (((E.map f.op).app (op ⟨0⟩)) e₀))
        rw [← Functor.map_comp_apply]
        have hc : (SimplexCategory.const m₁.unop ⟨0⟩ 0).op ≫ φ =
            (SimplexCategory.const m₂.unop ⟨0⟩ 0).op := by
          apply Quiver.Hom.unop_inj
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
            Subsingleton.elim (α := Fin 1) _ _))
        rw [hc]) }
    naturality := fun U V u => NatTrans.ext (funext fun m =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        change ((E.obj V).map (SimplexCategory.const m.unop ⟨0⟩ 0).op)
            (((E.map (u.unop ≫ f).op).app (op ⟨0⟩)) e₀) =
          ((E.map u).app m) (((E.obj U).map (SimplexCategory.const m.unop ⟨0⟩ 0).op)
            (((E.map f.op).app (op ⟨0⟩)) e₀))
        have hnat := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
          ((E.map u).naturality (SimplexCategory.const m.unop ⟨0⟩ 0).op))
          (((E.map f.op).app (op ⟨0⟩)) e₀)
        rw [types_comp_apply, types_comp_apply] at hnat
        rw [hnat]
        congr 1
        rw [op_comp, Quiver.Hom.op_unop, E.map_comp, NatTrans.comp_app, types_comp_apply])) }
  refine ⟨h, NatTrans.ext (funext fun U => NatTrans.ext (funext fun m =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun f => by
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
      change ((p.app U).app m) (((E.obj U).map (SimplexCategory.const m.unop ⟨0⟩ 0).op)
          (((E.map f.op).app (op ⟨0⟩)) e₀)) = ((g.app U).app m) f
      have hnp := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((p.app U).naturality (SimplexCategory.const m.unop ⟨0⟩ 0).op))
        (((E.map f.op).app (op ⟨0⟩)) e₀)
      rw [types_comp_apply, types_comp_apply] at hnp
      rw [hnp]
      have hnpU := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun q => NatTrans.app q (op ⟨0⟩)) (p.naturality f.op))) e₀
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hnpU
      rw [hnpU, he₀]
      have hngU := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun q => NatTrans.app q (op ⟨0⟩)) (g.naturality f.op))) (𝟙 X)
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hngU
      change ((B.obj U).map (SimplexCategory.const m.unop ⟨0⟩ 0).op)
          (((B.map f.op).app (op ⟨0⟩)) (((g.app (op X)).app (op ⟨0⟩)) (𝟙 X))) = _
      rw [← hngU]
      have hng := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((g.app U).naturality (SimplexCategory.const m.unop ⟨0⟩ 0).op))
        (((repSSet X).map f.op).app (op ⟨0⟩) (𝟙 X))
      rw [types_comp_apply, types_comp_apply] at hng
      rw [← hng]
      congr 1)))⟩

private def flip2 (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

private lemma flip2_ne (b : Fin 2) : flip2 b ≠ b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [flip2] at hv
  omega

private lemma flip2_eq_of_ne {a b : Fin 2} (h : a ≠ b) : a = flip2 b := by
  apply Fin.ext
  dsimp [flip2]
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  omega

private def alt (b : Fin 2) (k : ℕ) (j : Fin (k + 1)) : Fin 2 :=
  if j.val % 2 = 0 then b else flip2 b

private lemma alt_zero (b : Fin 2) (k : ℕ) : alt b k 0 = b := by
  simp [alt]

private lemma alt_succ (b : Fin 2) (k : ℕ) (i : ℕ) (hi : i + 1 < k + 1) :
    alt b k ⟨i + 1, hi⟩ = flip2 (alt b k ⟨i, by omega⟩) := by
  dsimp [alt, flip2]
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]
    apply Fin.ext; dsimp; omega

private def runs : ∀ {m : ℕ}, (Fin (m + 1) → Fin 2) → ℕ
  | 0, _ => 0
  | m + 1, α =>
    runs (fun j : Fin (m + 1) => α j.castSucc) +
      if α (Fin.last (m + 1)) = α (Fin.last m).castSucc then 0 else 1

private def compressVal {m : ℕ} (α : Fin (m + 1) → Fin 2) (j : Fin (m + 1)) : ℕ :=
  runs (fun t : Fin (j.val + 1) => α ⟨t.val, by omega⟩)

private lemma compressVal_zero {m : ℕ} (α : Fin (m + 1) → Fin 2) :
    compressVal α 0 = 0 := rfl

private lemma compressVal_last {m : ℕ} (α : Fin (m + 1) → Fin 2) :
    compressVal α (Fin.last m) = runs α := rfl

private lemma compressVal_succ {m : ℕ} (α : Fin (m + 1) → Fin 2) (i : ℕ) (hi : i + 1 < m + 1) :
    compressVal α ⟨i + 1, hi⟩ =
      compressVal α ⟨i, by omega⟩ +
        if α ⟨i + 1, hi⟩ = α ⟨i, by omega⟩ then 0 else 1 := rfl

private lemma compressVal_mono {m : ℕ} (α : Fin (m + 1) → Fin 2) {j₁ j₂ : Fin (m + 1)}
    (h : j₁ ≤ j₂) : compressVal α j₁ ≤ compressVal α j₂ := by
  rcases j₂ with ⟨v, hv⟩
  induction v with
  | zero =>
    have h0 : j₁ = ⟨0, hv⟩ := Fin.ext (Nat.le_zero.mp h)
    rw [h0]
  | succ i ih =>
    have hv' : j₁.val ≤ i + 1 := h
    by_cases heq : j₁.val = i + 1
    · have : j₁ = ⟨i + 1, hv⟩ := Fin.ext heq; rw [this]
    · have hle : j₁ ≤ ⟨i, by omega⟩ := by change j₁.val ≤ i; omega
      have hstep := compressVal_succ α i hv
      have hih := ih (by omega) hle
      split_ifs at hstep <;> omega

private lemma compressVal_le_runs {m : ℕ} (α : Fin (m + 1) → Fin 2) (j : Fin (m + 1)) :
    compressVal α j ≤ runs α := by
  rw [← compressVal_last α]
  exact compressVal_mono α (Fin.le_last j)

private def compress {m : ℕ} (α : Fin (m + 1) → Fin 2) :
    (⟨m⟩ : SimplexCategory) ⟶ ⟨runs α⟩ :=
  SimplexCategory.Hom.mk
    ⟨fun j => ⟨compressVal α j, Nat.lt_succ_of_le (compressVal_le_runs α j)⟩,
     fun _ _ h => compressVal_mono α h⟩

private lemma alt_compress {m : ℕ} (α : Fin (m + 1) → Fin 2) (j : Fin (m + 1)) :
    alt (α 0) (runs α) ((compress α).toOrderHom j) = α j := by
  rcases j with ⟨v, hv⟩
  induction v with
  | zero => exact alt_zero (α 0) (runs α)
  | succ i ih =>
    have hi : i < m + 1 := by omega
    have hstep := compressVal_succ α i hv
    have hih := ih hi
    by_cases heq : α ⟨i + 1, hv⟩ = α ⟨i, hi⟩
    · have hcv : compressVal α ⟨i + 1, hv⟩ = compressVal α ⟨i, hi⟩ := by
        rw [hstep, if_pos heq, add_zero]
      have hfin : (compress α).toOrderHom ⟨i + 1, hv⟩ =
          (compress α).toOrderHom ⟨i, hi⟩ := Fin.ext hcv
      rw [hfin, hih, heq]
    · have hcv : compressVal α ⟨i + 1, hv⟩ = compressVal α ⟨i, hi⟩ + 1 := by
        rw [hstep, if_neg heq]
      have hlt : compressVal α ⟨i, hi⟩ + 1 < runs α + 1 := by
        rw [← hcv]; exact Nat.lt_succ_of_le (compressVal_le_runs α _)
      have hfin : (compress α).toOrderHom ⟨i + 1, hv⟩ =
          ⟨compressVal α ⟨i, hi⟩ + 1, hlt⟩ := Fin.ext hcv
      rw [hfin, alt_succ]
      change flip2 (alt (α 0) (runs α) ((compress α).toOrderHom ⟨i, hi⟩)) = α ⟨i + 1, hv⟩
      rw [hih]
      exact (flip2_eq_of_ne heq).symm

private lemma compressVal_alt (b : Fin 2) (k : ℕ) (j : Fin (k + 1)) :
    compressVal (alt b k) j = j.val := by
  rcases j with ⟨v, hv⟩
  induction v with
  | zero => rfl
  | succ i ih =>
    rw [compressVal_succ, ih (by omega), alt_succ, if_neg (flip2_ne _)]

private lemma compressVal_strict_of_ne {m : ℕ} (α : Fin (m + 1) → Fin 2)
    {a b : Fin (m + 1)} (hab : a ≤ b) (hne : α a ≠ α b) :
    compressVal α a + 1 ≤ compressVal α b := by
  rcases b with ⟨v, hv⟩
  induction v with
  | zero =>
    have ha : a = ⟨0, hv⟩ := Fin.ext (Nat.le_zero.mp hab)
    exact False.elim (hne (by rw [ha]))
  | succ i ih =>
    have hlt : a.val < i + 1 := by
      have hle : a.val ≤ i + 1 := hab
      by_contra h
      exact hne (congrArg α (Fin.ext (by dsimp; omega)))
    have ha_le : a ≤ ⟨i, by omega⟩ := by change a.val ≤ i; omega
    rw [compressVal_succ α i hv]
    by_cases hstep : α ⟨i + 1, hv⟩ = α ⟨i, by omega⟩
    · have hih := ih (by omega) ha_le (by rwa [← hstep])
      rw [if_pos hstep, add_zero]
      exact hih
    · have hm := compressVal_mono α ha_le
      rw [if_neg hstep]
      omega

private lemma compressVal_comp_le {m n : ℕ} (α : Fin (n + 1) → Fin 2)
    (φ : (⟨m⟩ : SimplexCategory) ⟶ ⟨n⟩) (j : Fin (m + 1)) :
    compressVal (α ∘ φ.toOrderHom) j ≤ compressVal α (φ.toOrderHom j) := by
  let f : Fin (m + 1) →o Fin (n + 1) := φ.toOrderHom
  change compressVal (α ∘ f) j ≤ compressVal α (f j)
  rcases j with ⟨v, hv⟩
  induction v with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi : i < m + 1 := by omega
    rw [compressVal_succ]
    have hih := ih hi
    have hφ : f ⟨i, hi⟩ ≤ f ⟨i + 1, hv⟩ :=
      f.monotone (by change i ≤ i + 1; omega)
    by_cases hstep : α (f ⟨i + 1, hv⟩) = α (f ⟨i, hi⟩)
    · rw [show (α ∘ f) ⟨i + 1, hv⟩ = (α ∘ f) ⟨i, hi⟩ from hstep, if_pos rfl, add_zero]
      exact le_trans hih (compressVal_mono α hφ)
    · rw [if_neg (show (α ∘ f) ⟨i + 1, hv⟩ ≠ (α ∘ f) ⟨i, hi⟩ from hstep)]
      have hs := compressVal_strict_of_ne α hφ (Ne.symm hstep)
      omega

private lemma compressVal_comp_lt_propagate {m n : ℕ} (α : Fin (n + 1) → Fin 2)
    (φ : (⟨m⟩ : SimplexCategory) ⟶ ⟨n⟩) {j₁ j₂ : Fin (m + 1)} (hle : j₁ ≤ j₂)
    (hlt : compressVal (α ∘ φ.toOrderHom) j₁ < compressVal α (φ.toOrderHom j₁)) :
    compressVal (α ∘ φ.toOrderHom) j₂ < compressVal α (φ.toOrderHom j₂) := by
  let f : Fin (m + 1) →o Fin (n + 1) := φ.toOrderHom
  change compressVal (α ∘ f) j₁ < compressVal α (f j₁) at hlt
  change compressVal (α ∘ f) j₂ < compressVal α (f j₂)
  rcases j₂ with ⟨v, hv⟩
  induction v with
  | zero =>
    have h0 : j₁ = ⟨0, hv⟩ := Fin.ext (Nat.le_zero.mp hle)
    rwa [← h0]
  | succ i ih =>
    have hv' : j₁.val ≤ i + 1 := hle
    by_cases heq : j₁.val = i + 1
    · have : j₁ = ⟨i + 1, hv⟩ := Fin.ext heq; rwa [← this]
    · have hi : i < m + 1 := by omega
      have hle' : j₁ ≤ ⟨i, hi⟩ := by change j₁.val ≤ i; omega
      have hih := ih hi hle'
      have hφ : f ⟨i, hi⟩ ≤ f ⟨i + 1, hv⟩ := f.monotone (by change i ≤ i + 1; omega)
      rw [compressVal_succ]
      by_cases hstep : α (f ⟨i + 1, hv⟩) = α (f ⟨i, hi⟩)
      · rw [show (α ∘ f) ⟨i + 1, hv⟩ = (α ∘ f) ⟨i, hi⟩ from hstep, if_pos rfl, add_zero]
        exact lt_of_lt_of_le hih (compressVal_mono α hφ)
      · rw [if_neg (show (α ∘ f) ⟨i + 1, hv⟩ ≠ (α ∘ f) ⟨i, hi⟩ from hstep)]
        have hs := compressVal_strict_of_ne α hφ (Ne.symm hstep)
        omega

private lemma runs_lt_of_not_surjective (b : Fin 2) (k : ℕ) {m : ℕ}
    (φ : (⟨m⟩ : SimplexCategory) ⟶ ⟨k⟩) (hns : ¬ Function.Surjective φ.toOrderHom) :
    runs (alt b k ∘ φ.toOrderHom) < k := by
  let f : Fin (m + 1) →o Fin (k + 1) := φ.toOrderHom
  change ¬ Function.Surjective f at hns
  change runs (alt b k ∘ f) < k
  have hex : ∃ t : Fin (k + 1), ∀ j : Fin (m + 1), f j ≠ t := by
    by_contra h
    push Not at h
    exact hns h
  rcases hex with ⟨t, ht⟩
  by_cases h0 : 0 < (f 0).val
  · have hlt0 : compressVal (alt b k ∘ f) 0 < compressVal (alt b k) (f 0) := by
      rw [compressVal_zero, compressVal_alt]; exact h0
    have hlast := compressVal_comp_lt_propagate (alt b k) φ (Fin.zero_le (Fin.last m)) hlt0
    change compressVal (alt b k ∘ f) (Fin.last m) < compressVal (alt b k) (f (Fin.last m)) at hlast
    rw [compressVal_last, compressVal_alt] at hlast
    exact lt_of_lt_of_le hlast (Nat.le_of_lt_succ (f (Fin.last m)).isLt)
  · by_cases hk : (f (Fin.last m)).val < k
    · have hle := compressVal_comp_le (alt b k) φ (Fin.last m)
      change compressVal (alt b k ∘ f) (Fin.last m) ≤ compressVal (alt b k) (f (Fin.last m)) at hle
      rw [compressVal_last, compressVal_alt] at hle
      exact lt_of_le_of_lt hle hk
    · have hφ0 : (f 0).val = 0 := by omega
      have hφm : (f (Fin.last m)).val = k := by
        have := (f (Fin.last m)).isLt; omega
      have ht0 : 0 < t.val := by
        by_contra h
        exact ht 0 (Fin.ext (by omega))
      have htk : t.val < k := by
        by_contra h
        have := t.isLt
        exact ht (Fin.last m) (Fin.ext (by omega))
      have hjump : ∃ (i : ℕ) (hi : i + 1 < m + 1),
          (f ⟨i, by omega⟩).val < t.val ∧ t.val < (f ⟨i + 1, hi⟩).val := by
        have hex_ge : ∃ j : ℕ, ∃ hj : j < m + 1, t.val ≤ (f ⟨j, hj⟩).val :=
          ⟨m, Nat.lt_succ_self m, by change t.val ≤ (f (Fin.last m)).val; omega⟩
        let j := Nat.find hex_ge
        have hj_spec : ∃ hj : j < m + 1, t.val ≤ (f ⟨j, hj⟩).val := Nat.find_spec hex_ge
        rcases hj_spec with ⟨hj_lt, hj_ge⟩
        have hj_pos : 0 < j := by
          by_contra hj0
          have hj_eq : j = 0 := by omega
          have hf0 : (⟨j, hj_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hj_eq
          rw [hf0] at hj_ge
          omega
        refine ⟨j - 1, by omega, ?_, ?_⟩
        · have hmin := Nat.find_min hex_ge (show j - 1 < j by omega)
          push Not at hmin
          exact hmin (by omega)
        · have hne : (f ⟨j, hj_lt⟩).val ≠ t.val := fun hv => ht ⟨j, hj_lt⟩ (Fin.ext hv)
          have hfin : (⟨j - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨j, hj_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          omega
      rcases hjump with ⟨i, hi, hlt1, hlt2⟩
      have hlt_step : compressVal (alt b k ∘ f) ⟨i + 1, hi⟩ <
          compressVal (alt b k) (f ⟨i + 1, hi⟩) := by
        rw [compressVal_succ, compressVal_alt]
        have hle_i := compressVal_comp_le (alt b k) φ ⟨i, by omega⟩
        change compressVal (alt b k ∘ f) ⟨i, by omega⟩ ≤
          compressVal (alt b k) (f ⟨i, by omega⟩) at hle_i
        rw [compressVal_alt] at hle_i
        split_ifs <;> omega
      have hlast := compressVal_comp_lt_propagate (alt b k) φ (Fin.le_last ⟨i + 1, hi⟩) hlt_step
      change compressVal (alt b k ∘ f) (Fin.last m) <
        compressVal (alt b k) (f (Fin.last m)) at hlast
      rw [compressVal_last, compressVal_alt] at hlast
      exact lt_of_lt_of_le hlast (Nat.le_of_lt_succ (f (Fin.last m)).isLt)

private lemma runs_eq_of_surjective (b : Fin 2) (k : ℕ) {m : ℕ}
    (φ : (⟨m⟩ : SimplexCategory) ⟶ ⟨k⟩) (hs : Function.Surjective φ.toOrderHom) :
    runs (alt b k ∘ φ.toOrderHom) = k ∧
      ∀ j : Fin (m + 1), compressVal (alt b k ∘ φ.toOrderHom) j = (φ.toOrderHom j).val := by
  let f : Fin (m + 1) →o Fin (k + 1) := φ.toOrderHom
  change Function.Surjective f at hs
  change runs (alt b k ∘ f) = k ∧ ∀ j : Fin (m + 1), compressVal (alt b k ∘ f) j = (f j).val
  have h0 : (f 0).val = 0 := by
    rcases hs 0 with ⟨j, hj⟩
    have hle : f 0 ≤ f j := f.monotone (Fin.zero_le j)
    rw [hj] at hle
    exact Nat.le_zero.mp hle
  have hlast : (f (Fin.last m)).val = k := by
    rcases hs (Fin.last k) with ⟨j, hj⟩
    have hle : f j ≤ f (Fin.last m) := f.monotone (Fin.le_last j)
    rw [hj] at hle
    have hlt := (f (Fin.last m)).isLt
    change k ≤ (f (Fin.last m)).val at hle
    omega
  have hstep_le : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      (f ⟨i + 1, hi⟩).val ≤ (f ⟨i, by omega⟩).val + 1 := by
    intro i hi
    by_contra hgt
    have hlt : (f ⟨i, by omega⟩).val + 1 < k + 1 := by
      have := (f ⟨i + 1, hi⟩).isLt; omega
    rcases hs ⟨(f ⟨i, by omega⟩).val + 1, hlt⟩ with ⟨j, hj⟩
    have hj_gt : i < j.val := by
      by_contra hle
      have h1 : j ≤ ⟨i, by omega⟩ := by change j.val ≤ i; omega
      have h2 : f j ≤ f ⟨i, by omega⟩ := f.monotone h1
      rw [hj] at h2
      change (f ⟨i, by omega⟩).val + 1 ≤ (f ⟨i, by omega⟩).val at h2
      omega
    have hj_lt : j.val < i + 1 := by
      by_contra hge
      have h1 : ⟨i + 1, hi⟩ ≤ j := by change i + 1 ≤ j.val; omega
      have h2 : f ⟨i + 1, hi⟩ ≤ f j := f.monotone h1
      rw [hj] at h2
      change (f ⟨i + 1, hi⟩).val ≤ (f ⟨i, by omega⟩).val + 1 at h2
      omega
    omega
  have hall : ∀ j : Fin (m + 1), compressVal (alt b k ∘ f) j = (f j).val := by
    intro j
    rcases j with ⟨v, hv⟩
    induction v with
    | zero => exact h0.symm
    | succ i ih =>
      have hi : i < m + 1 := by omega
      rw [compressVal_succ, ih hi]
      have hle1 : (f ⟨i, hi⟩).val ≤ (f ⟨i + 1, hv⟩).val :=
        f.monotone (by change i ≤ i + 1; omega)
      have hle2 := hstep_le i hv
      by_cases heq : (f ⟨i + 1, hv⟩).val = (f ⟨i, hi⟩).val
      · have hfin : f ⟨i + 1, hv⟩ = f ⟨i, hi⟩ := Fin.ext heq
        rw [show (alt b k ∘ f) ⟨i + 1, hv⟩ = (alt b k ∘ f) ⟨i, hi⟩
              from congrArg (alt b k) hfin, if_pos rfl, add_zero, heq]
      · have hsucc : (f ⟨i + 1, hv⟩).val = (f ⟨i, hi⟩).val + 1 := by omega
        have hfin : f ⟨i + 1, hv⟩ =
            ⟨(f ⟨i, hi⟩).val + 1, by rw [← hsucc]; exact (f ⟨i + 1, hv⟩).isLt⟩ := Fin.ext hsucc
        have hne : (alt b k ∘ f) ⟨i + 1, hv⟩ ≠ (alt b k ∘ f) ⟨i, hi⟩ := by
          change alt b k (f ⟨i + 1, hv⟩) ≠ alt b k (f ⟨i, hi⟩)
          rw [hfin, alt_succ]
          exact flip2_ne _
        rw [if_neg hne, hsucc]
  exact ⟨by rw [← compressVal_last, hall, hlast], hall⟩

private lemma cechSimplex_ext_of_idx {S : Scheme.{0}} {X : SchFP S} {n : ℕ}
    {Z : ClosedCover X n} {U : SchFP S} {m : ℕ}
    {s₁ s₂ : CechSimplex Z U m}
    (hidx : s₁.idx = s₂.idx)
    (h0 : s₁.lift 0 ≫ Z.ι (s₁.idx 0) = s₂.lift 0 ≫ Z.ι (s₂.idx 0)) :
    s₁ = s₂ := by
  cases s₁ with
  | mk idx₁ lift₁ fac₁ =>
    cases s₂ with
    | mk idx₂ lift₂ fac₂ =>
      dsimp at hidx h0
      subst hidx
      have hlift : lift₁ = lift₂ := by
        funext j
        have := Z.isClosed (idx₁ j)
        have hmono : Mono (Z.ι (idx₁ j)) := ⟨fun {W} f₁ f₂ h => by
          ext; exact (cancel_mono (Z.ι (idx₁ j)).hom.left).mp (congrArg (fun q => q.hom.left) h)⟩
        apply (cancel_mono (Z.ι (idx₁ j))).mp
        calc lift₁ j ≫ Z.ι (idx₁ j)
            = lift₁ 0 ≫ Z.ι (idx₁ 0) := fac₁ j 0
          _ = lift₂ 0 ≫ Z.ι (idx₁ 0) := h0
          _ = lift₂ j ≫ Z.ι (idx₁ j) := (fac₂ j 0).symm
      subst hlift
      rfl

private lemma isProjCofibrant_cechComplex_two {S : Scheme.{0}} {X : SchFP S}
    (Z : ClosedCover X 2) (Z01 : SchFP S) (π0 : Z01 ⟶ Z.Z 0) (π1 : Z01 ⟶ Z.Z 1)
    (hpb : IsPullback π0.hom.left π1.hom.left (Z.ι 0).hom.left (Z.ι 1).hom.left) :
    IsProjCofibrant (cechComplex Z) := by
  have hπcomm : π0 ≫ Z.ι 0 = π1 ≫ Z.ι 1 := by
    ext; exact hpb.w
  have hZmono : ∀ i : Fin 2, Mono (Z.ι i) := fun i =>
    ⟨fun {W} f₁ f₂ h => by
      have := Z.isClosed i
      ext
      exact (cancel_mono (Z.ι i).hom.left).mp (congrArg (fun q => q.hom.left) h)⟩
  let πBranch : ∀ i : Fin 2, Z01 ⟶ Z.Z i := fun i =>
    match i with
    | ⟨0, _⟩ => π0
    | ⟨1, _⟩ => π1
  have hπBranch_comm : ∀ i : Fin 2, πBranch i ≫ Z.ι i = π0 ≫ Z.ι 0 := by
    intro i
    fin_cases i
    · rfl
    · exact hπcomm.symm
  let repObj : Fin 2 → ℕ → SchFP S := fun b k =>
    match k with
    | 0 => Z.Z b
    | _ + 1 => Z01
  let repToX : ∀ (b : Fin 2) (k : ℕ), repObj b k ⟶ X := fun b k =>
    match k with
    | 0 => Z.ι b
    | _ + 1 => π0 ≫ Z.ι 0
  have hrepToX_mono : ∀ (b : Fin 2) (k : ℕ), Mono (repToX b k) := by
    intro b k
    cases k with
    | zero => exact hZmono b
    | succ r =>
      refine ⟨fun {W} f₁ f₂ h => ?_⟩
      have h0 : f₁ ≫ π0 = f₂ ≫ π0 := by
        have := hZmono 0
        exact (cancel_mono (Z.ι 0)).mp (by simpa [repToX, Category.assoc] using h)
      have h1 : f₁ ≫ π1 = f₂ ≫ π1 := by
        have := hZmono 1
        apply (cancel_mono (Z.ι 1)).mp
        rw [Category.assoc, Category.assoc, ← hπcomm, ← Category.assoc, ← Category.assoc, h0]
      ext
      exact hpb.hom_ext (congrArg (fun q => q.hom.left) h0) (congrArg (fun q => q.hom.left) h1)
  let transHom : ∀ (b : Fin 2) (k : ℕ) (b' : Fin 2) (k' : ℕ),
      k' < k → (repObj b k ⟶ repObj b' k') :=
    fun b k b' k' hk =>
      match k, k', hk with
      | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
      | _ + 1, 0, _ => πBranch b'
      | _ + 1, _ + 1, _ => 𝟙 Z01
  have htrans_toX : ∀ (b : Fin 2) (k : ℕ) (b' : Fin 2) (k' : ℕ) (hk : k' < k),
      transHom b k b' k' hk ≫ repToX b' k' = repToX b k := by
    intro b k b' k' hk
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ r =>
      cases k' with
      | zero => exact hπBranch_comm b'
      | succ r' => exact Category.id_comp _
  have htrans_comp : ∀ (b : Fin 2) (k : ℕ) (b' : Fin 2) (k' : ℕ) (b'' : Fin 2) (k'' : ℕ)
      (h1 : k' < k) (h2 : k'' < k'),
      transHom b k b' k' h1 ≫ transHom b' k' b'' k'' h2 =
        transHom b k b'' k'' (lt_trans h2 h1) := by
    intro b k b' k' b'' k'' h1 h2
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h1)
    | succ r =>
      cases k' with
      | zero => exact False.elim (Nat.not_lt_zero _ h2)
      | succ r' =>
        cases k'' with
        | zero => exact Category.id_comp _
        | succ r'' => exact Category.id_comp _
  let univSimplex : ∀ (b : Fin 2) (k : ℕ), CechSimplex Z (repObj b k) k := fun b k =>
    { idx := alt b k
      lift := match k with
        | 0 => fun j => eqToHom (congrArg Z.Z (by
            have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
            rw [hj, alt_zero]))
        | r + 1 => fun j => πBranch (alt b (r + 1) j)
      fac := match k with
        | 0 => fun j₁ j₂ => by
            have hj₁ : j₁ = 0 := Fin.ext (Nat.lt_one_iff.mp j₁.isLt)
            have hj₂ : j₂ = 0 := Fin.ext (Nat.lt_one_iff.mp j₂.isLt)
            subst hj₁; subst hj₂; rfl
        | r + 1 => fun j₁ j₂ => by rw [hπBranch_comm, hπBranch_comm] }
  have hEqToHom_ι : ∀ {i₁ i₂ : Fin 2} (h : i₁ = i₂),
      eqToHom (congrArg Z.Z h) ≫ Z.ι i₂ = Z.ι i₁ := by
    rintro i₁ _ rfl; simp
  have huniv_toX : ∀ (b : Fin 2) (k : ℕ),
      (univSimplex b k).lift 0 ≫ Z.ι ((univSimplex b k).idx 0) = repToX b k := by
    intro b k
    cases k with
    | zero =>
      dsimp [univSimplex, repToX]
      exact hEqToHom_ι (alt_zero b 0).symm
    | succ r =>
      dsimp [univSimplex, repToX]
      exact hπBranch_comm _
  -- Canonical map repHom s : U ⟶ repObj (s.idx 0) (runs s.idx)
  have hex_repHom : ∀ {U : SchFP S} {m : ℕ} (s : CechSimplex Z U m),
      ∃ f : U ⟶ repObj (s.idx 0) (runs s.idx),
        f ≫ repToX (s.idx 0) (runs s.idx) = s.lift 0 ≫ Z.ι (s.idx 0) := by
    intro U m s
    cases hr : runs s.idx with
    | zero =>
      exact ⟨s.lift 0, rfl⟩
    | succ r =>
      have hex_ne : ∃ j : Fin (m + 1), s.idx j ≠ s.idx 0 := by
        by_contra hconst
        push Not at hconst
        have hzero : ∀ (t : ℕ) (ht : t < m + 1), compressVal s.idx ⟨t, ht⟩ = 0 := by
          intro t ht
          induction t with
          | zero => rfl
          | succ i ih =>
            rw [compressVal_succ, ih (by omega), hconst ⟨i + 1, ht⟩,
                hconst ⟨i, by omega⟩, if_pos rfl]
        have hruns0 : runs s.idx = 0 := by
          rw [← compressVal_last]; exact hzero m (Nat.lt_succ_self m)
        omega
      rcases hex_ne with ⟨j, hj⟩
      have hex01 : (∃ j₀, s.idx j₀ = 0) ∧ (∃ j₁, s.idx j₁ = 1) := by
        by_cases h0 : s.idx 0 = 0
        · refine ⟨⟨0, h0⟩, ⟨j, ?_⟩⟩
          have := (s.idx j).isLt
          have hne : (s.idx j).val ≠ 0 := fun hv => hj (by rw [h0]; exact Fin.ext hv)
          exact Fin.ext (by omega)
        · have h1 : s.idx 0 = 1 := by
            have := (s.idx 0).isLt
            have hne : (s.idx 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
            exact Fin.ext (by omega)
          refine ⟨⟨j, ?_⟩, ⟨0, h1⟩⟩
          have := (s.idx j).isLt
          have hne : (s.idx j).val ≠ 1 := fun hv => hj (by rw [h1]; exact Fin.ext hv)
          exact Fin.ext (by omega)
      rcases hex01 with ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩
      let f0 : U ⟶ Z.Z 0 := s.lift j₀ ≫ eqToHom (congrArg Z.Z hj₀)
      let f1 : U ⟶ Z.Z 1 := s.lift j₁ ≫ eqToHom (congrArg Z.Z hj₁)
      have hfcomm : f0 ≫ Z.ι 0 = f1 ≫ Z.ι 1 := by
        have h0 : f0 ≫ Z.ι 0 = s.lift j₀ ≫ Z.ι (s.idx j₀) := by
          dsimp [f0]; rw [Category.assoc, hEqToHom_ι hj₀]
        have h1 : f1 ≫ Z.ι 1 = s.lift j₁ ≫ Z.ι (s.idx j₁) := by
          dsimp [f1]; rw [Category.assoc, hEqToHom_ι hj₁]
        rw [h0, h1]
        exact s.fac j₀ j₁
      let lLeft : U.obj.left ⟶ Z01.obj.left :=
        hpb.lift f0.hom.left f1.hom.left (congrArg (fun q => q.hom.left) hfcomm)
      let f : U ⟶ Z01 := ObjectProperty.homMk (Over.homMk lLeft (by
        rw [← Over.w π0.hom, ← Category.assoc, hpb.lift_fst]
        exact Over.w f0.hom))
      refine ⟨f, ?_⟩
      change f ≫ π0 ≫ Z.ι 0 = s.lift 0 ≫ Z.ι (s.idx 0)
      have hfπ0 : f ≫ π0 = f0 := by ext; exact hpb.lift_fst _ _ _
      rw [← Category.assoc, hfπ0]
      have h0 : f0 ≫ Z.ι 0 = s.lift j₀ ≫ Z.ι (s.idx j₀) := by
        dsimp [f0]; rw [Category.assoc, hEqToHom_ι hj₀]
      rw [h0]
      exact s.fac j₀ 0
  let repHom : ∀ {U : SchFP S} {m : ℕ} (s : CechSimplex Z U m),
      U ⟶ repObj (s.idx 0) (runs s.idx) := fun s => (hex_repHom s).choose
  have hrepHom_toX : ∀ {U : SchFP S} {m : ℕ} (s : CechSimplex Z U m),
      repHom s ≫ repToX (s.idx 0) (runs s.idx) = s.lift 0 ≫ Z.ι (s.idx 0) :=
    fun s => (hex_repHom s).choose_spec
  -- Now prove lifting against any objectwise trivial fibration p : E ⟶ B
  intro E B p hp g
  have hlift_congr : ∀ {U : SchFP S} {m : SimplexCategoryᵒᵖ}
      {k₁ k₂ : ℕ} {b₁ b₂ : Fin 2}
      {σ₁ : m.unop ⟶ ⟨k₁⟩} {σ₂ : m.unop ⟶ ⟨k₂⟩}
      {f₁ : U ⟶ repObj b₁ k₁} {f₂ : U ⟶ repObj b₂ k₂}
      {e₁ : (E.obj (op (repObj b₁ k₁))).obj (op ⟨k₁⟩)}
      {e₂ : (E.obj (op (repObj b₂ k₂))).obj (op ⟨k₂⟩)}
      (hk : k₂ = k₁) (hb : b₂ = b₁)
      (hσ : ∀ t, (σ₂.toOrderHom t).val = (σ₁.toOrderHom t).val)
      (hf : f₂ ≫ repToX b₂ k₂ = f₁ ≫ repToX b₁ k₁)
      (he : ∀ (hkk : k₂ = k₁) (hbb : b₂ = b₁),
        @Eq.rec ℕ k₂ (fun n _ => (E.obj (op (repObj b₁ n))).obj (op ⟨n⟩))
          (@Eq.rec (Fin 2) b₂ (fun c _ => (E.obj (op (repObj c k₂))).obj (op ⟨k₂⟩)) e₂ b₁ hbb)
          k₁ hkk = e₁),
      ((E.obj (op U)).map σ₂.op) (((E.map f₂.op).app (op ⟨k₂⟩)) e₂) =
        ((E.obj (op U)).map σ₁.op) (((E.map f₁.op).app (op ⟨k₁⟩)) e₁) := by
    intro U m k₁ k₂ b₁ b₂ σ₁ σ₂ f₁ f₂ e₁ e₂ hk hb hσ hf he
    subst hk; subst hb
    have hσ_eq : σ₂ = σ₁ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext (hσ t)))
    have := hrepToX_mono b₂ k₂
    have hf_eq : f₂ = f₁ := (cancel_mono (repToX b₂ k₂)).mp hf
    have he_eq : e₂ = e₁ := he rfl rfl
    rw [hσ_eq, hf_eq, he_eq]
  -- Inductive family P k of coherent lifts for all j ≤ k and b : Fin 2
  let P : ℕ → Type := fun k =>
    { F : ∀ j, j ≤ k → ∀ b : Fin 2, (E.obj (op (repObj b j))).obj (op ⟨j⟩) //
      (∀ j (hj : j ≤ k) (b : Fin 2),
        ((p.app (op (repObj b j))).app (op ⟨j⟩)) (F j hj b) =
          ((g.app (op (repObj b j))).app (op ⟨j⟩)) (univSimplex b j)) ∧
      (∀ j (hj : j ≤ k) (b : Fin 2) (m : SimplexCategoryᵒᵖ) (φ : m.unop ⟶ ⟨j⟩)
        (hns : ¬ Function.Surjective φ.toOrderHom),
        let α' := alt b j ∘ φ.toOrderHom
        let k' := runs α'
        let hk' : k' < j := runs_lt_of_not_surjective b j φ hns
        let b' := α' 0
        let σ' := compress α'
        let tr := transHom b j b' k' hk'
        ((E.obj (op (repObj b j))).map φ.op) (F j hj b) =
          ((E.obj (op (repObj b j))).map σ'.op)
            (((E.map tr.op).app (op ⟨k'⟩)) (F k' (le_trans (le_of_lt hk') hj) b'))) }
  -- Base case k = 0
  let baseP : P 0 := by
    let mk0 : ∀ b : Fin 2, { e : (E.obj (op (repObj b 0))).obj (op ⟨0⟩) //
        ((p.app (op (repObj b 0))).app (op ⟨0⟩)) e =
          ((g.app (op (repObj b 0))).app (op ⟨0⟩)) (univSimplex b 0) } := fun b =>
      let b₀ := ((g.app (op (repObj b 0))).app (op ⟨0⟩)) (univSimplex b 0)
      let β : (SSet.boundary.{0} 0).toSSet ⟶ E.obj (op (repObj b 0)) := {
        app := fun m => TypeCat.ofHom (fun x => False.elim (boundary_zero_empty m x))
        naturality := fun m₁ _ _ => ConcreteCategory.ext (DFunLike.ext _ _ fun x =>
          False.elim (boundary_zero_empty m₁ x)) }
      have hsq : CommSq β (SSet.boundary.{0} 0).ι (p.app (op (repObj b 0)))
          (SSet.yonedaEquiv.symm b₀) :=
        ⟨NatTrans.ext (funext fun m => ConcreteCategory.ext (DFunLike.ext _ _ fun x =>
          False.elim (boundary_zero_empty m x)))⟩
      have := hp (repObj b 0) 0
      ⟨SSet.yonedaEquiv hsq.lift, by
        have hy := congrArg SSet.yonedaEquiv hsq.fac_right
        rw [yonedaEquiv_comp_apply, Equiv.apply_symm_apply] at hy
        exact hy⟩
    refine ⟨fun j hj b => ?_, ?_, ?_⟩
    · cases Nat.le_zero.mp hj
      exact (mk0 b).1
    · intro j hj b
      cases Nat.le_zero.mp hj
      exact (mk0 b).2
    · intro j hj b m φ hns
      cases Nat.le_zero.mp hj
      exact False.elim (hns (fun y => ⟨0, Fin.ext ((Nat.lt_one_iff.mp (φ.toOrderHom 0).isLt).trans
        (Nat.lt_one_iff.mp y.isLt).symm)⟩))
  -- Inductive step k → k + 1
  let stepP : ∀ k : ℕ, P k → P (k + 1) := fun k pk => by
    let mkNext : ∀ b : Fin 2,
        { e : (E.obj (op (repObj b (k + 1)))).obj (op ⟨k + 1⟩) //
          ((p.app (op (repObj b (k + 1)))).app (op ⟨k + 1⟩)) e =
            ((g.app (op (repObj b (k + 1)))).app (op ⟨k + 1⟩)) (univSimplex b (k + 1)) ∧
          ∀ (m : SimplexCategoryᵒᵖ) (φ : m.unop ⟶ ⟨k + 1⟩)
            (hns : ¬ Function.Surjective φ.toOrderHom),
            let α' := alt b (k + 1) ∘ φ.toOrderHom
            let k' := runs α'
            let hk' : k' < k + 1 := runs_lt_of_not_surjective b (k + 1) φ hns
            let b' := α' 0
            let σ' := compress α'
            let tr := transHom b (k + 1) b' k' hk'
            ((E.obj (op (repObj b (k + 1)))).map φ.op) e =
              ((E.obj (op (repObj b (k + 1)))).map σ'.op)
                (((E.map tr.op).app (op ⟨k'⟩))
                  (pk.1 k' (Nat.lt_succ_iff.mp hk') b')) } := fun b => by
      let bTop := ((g.app (op (repObj b (k + 1)))).app (op ⟨k + 1⟩)) (univSimplex b (k + 1))
      let βFun : ∀ (m : SimplexCategoryᵒᵖ),
          (SSet.boundary.{0} (k + 1)).obj m → (E.obj (op (repObj b (k + 1)))).obj m :=
        fun m x =>
          let φ : m.unop ⟶ ⟨k + 1⟩ := SSet.stdSimplex.objEquiv x.1
          let α' := alt b (k + 1) ∘ φ.toOrderHom
          let k' := runs α'
          let hk' : k' < k + 1 := runs_lt_of_not_surjective b (k + 1) φ x.2
          let b' := α' 0
          let σ' := compress α'
          let tr := transHom b (k + 1) b' k' hk'
          ((E.obj (op (repObj b (k + 1)))).map σ'.op)
            (((E.map tr.op).app (op ⟨k'⟩)) (pk.1 k' (Nat.lt_succ_iff.mp hk') b'))
      let β : (SSet.boundary.{0} (k + 1)).toSSet ⟶ E.obj (op (repObj b (k + 1))) := {
        app := fun m => TypeCat.ofHom (βFun m)
        naturality := fun m₁ m₂ ψ => ConcreteCategory.ext (DFunLike.ext _ _ fun x => by
          rw [types_comp_apply, types_comp_apply]
          let φ₁ : m₁.unop ⟶ ⟨k + 1⟩ := SSet.stdSimplex.objEquiv x.1
          let φ₂ : m₂.unop ⟶ ⟨k + 1⟩ := ψ.unop ≫ φ₁
          let α₁ := alt b (k + 1) ∘ φ₁.toOrderHom
          let k₁ := runs α₁
          let hk₁ : k₁ < k + 1 := runs_lt_of_not_surjective b (k + 1) φ₁ x.2
          let b₁ := α₁ 0
          let σ₁ := compress α₁
          let tr₁ := transHom b (k + 1) b₁ k₁ hk₁
          let α₂ := alt b (k + 1) ∘ φ₂.toOrderHom
          let k₂ := runs α₂
          have hns₂ : ¬ Function.Surjective φ₂.toOrderHom := by
            intro hs; exact x.2 (fun y => let ⟨z, hz⟩ := hs y; ⟨ψ.unop.toOrderHom z, hz⟩)
          let hk₂ : k₂ < k + 1 := runs_lt_of_not_surjective b (k + 1) φ₂ hns₂
          let b₂ := α₂ 0
          let σ₂ := compress α₂
          let tr₂ := transHom b (k + 1) b₂ k₂ hk₂
          have hα₂_eq : α₂ = alt b₁ k₁ ∘ (ψ.unop ≫ σ₁).toOrderHom := by
            funext t
            exact (alt_compress α₁ (ψ.unop.toOrderHom t)).symm
          change βFun m₂ (((SSet.boundary.{0} (k + 1)).toSSet.map ψ) x) =
            ((E.obj (op (repObj b (k + 1)))).map ψ) (βFun m₁ x)
          have hφ₂_eq : SSet.stdSimplex.objEquiv (((SSet.boundary.{0} (k + 1)).toSSet.map ψ) x).1 =
              φ₂ := rfl
          change ((E.obj (op (repObj b (k + 1)))).map σ₂.op)
              (((E.map tr₂.op).app (op ⟨k₂⟩)) (pk.1 k₂ (Nat.lt_succ_iff.mp hk₂) b₂)) =
            ((E.obj (op (repObj b (k + 1)))).map ψ)
              (((E.obj (op (repObj b (k + 1)))).map σ₁.op)
                (((E.map tr₁.op).app (op ⟨k₁⟩)) (pk.1 k₁ (Nat.lt_succ_iff.mp hk₁) b₁)))
          rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop ψ, ← op_comp]
          by_cases hsurj : Function.Surjective (ψ.unop ≫ σ₁).toOrderHom
          · have hre := runs_eq_of_surjective b₁ k₁ (ψ.unop ≫ σ₁) hsurj
            have hk_eq : k₂ = k₁ := by dsimp [k₂]; rw [hα₂_eq]; exact hre.1
            have hb_eq : b₂ = b₁ := by
              dsimp [b₂]; rw [hα₂_eq]
              have h0 := hre.2 0; rw [compressVal_zero] at h0
              have hz : (ψ.unop ≫ σ₁).toOrderHom 0 = 0 := Fin.ext h0.symm
              change alt b₁ k₁ ((ψ.unop ≫ σ₁).toOrderHom 0) = b₁
              rw [hz, alt_zero]
            exact hlift_congr hk_eq hb_eq
              (fun t => by
                change compressVal α₂ t = ((ψ.unop ≫ σ₁).toOrderHom t).val
                rw [hα₂_eq]; exact hre.2 t)
              (by rw [htrans_toX, htrans_toX])
              (fun hkk hbb => by
                have : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) {c₁ c₂ : Fin 2}
                    (hj : j₂ = j₁) (hc : c₂ = c₁),
                    @Eq.rec ℕ j₂ (fun n _ => (E.obj (op (repObj c₁ n))).obj (op ⟨n⟩))
                      (@Eq.rec (Fin 2) c₂ (fun c _ => (E.obj (op (repObj c j₂))).obj (op ⟨j₂⟩))
                        (pk.1 j₂ hj₂ c₂) c₁ hc) j₁ hj = pk.1 j₁ hj₁ c₁ := by
                  rintro _ _ _ _ _ _ rfl rfl; rfl
                exact this _ _ hkk hbb)
          · have hnatE := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
              ((E.map tr₁.op).naturality (ψ.unop ≫ σ₁).op))
              (pk.1 k₁ (Nat.lt_succ_iff.mp hk₁) b₁)
            rw [types_comp_apply, types_comp_apply] at hnatE
            rw [← hnatE]
            have hbd := pk.2.2 k₁ (Nat.lt_succ_iff.mp hk₁) b₁ m₂ (ψ.unop ≫ σ₁) hsurj
            rw [hbd]
            let α' := alt b₁ k₁ ∘ (ψ.unop ≫ σ₁).toOrderHom
            let hk' : runs α' < k₁ := runs_lt_of_not_surjective b₁ k₁ (ψ.unop ≫ σ₁) hsurj
            let hle' : runs α' ≤ k := le_trans (le_of_lt hk') (Nat.lt_succ_iff.mp hk₁)
            let tr' := transHom b₁ k₁ (α' 0) (runs α') hk'
            have hnatE2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
              ((E.map tr₁.op).naturality (compress α').op))
              (((E.map tr'.op).app (op ⟨runs α'⟩)) (pk.1 (runs α') hle' (α' 0)))
            rw [types_comp_apply, types_comp_apply] at hnatE2
            rw [hnatE2]
            have hcompE := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
              (congrArg (fun q => NatTrans.app q (op ⟨runs α'⟩)) (E.map_comp tr'.op tr₁.op)))
              (pk.1 (runs α') hle' (α' 0))
            rw [NatTrans.comp_app, types_comp_apply] at hcompE
            rw [← hcompE, ← op_comp, htrans_comp]
            exact hlift_congr
              (by dsimp [k₂, α']; rw [hα₂_eq]; rfl)
              (by dsimp [b₂, α']; rw [hα₂_eq]; rfl)
              (fun t => by change compressVal α₂ t = compressVal α' t; rw [hα₂_eq])
              (by rw [htrans_toX, htrans_toX])
              (fun hkk hbb => by
                have : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) {c₁ c₂ : Fin 2}
                    (hj : j₂ = j₁) (hc : c₂ = c₁),
                    @Eq.rec ℕ j₂ (fun n _ => (E.obj (op (repObj c₁ n))).obj (op ⟨n⟩))
                      (@Eq.rec (Fin 2) c₂ (fun c _ => (E.obj (op (repObj c j₂))).obj (op ⟨j₂⟩))
                        (pk.1 j₂ hj₂ c₂) c₁ hc) j₁ hj = pk.1 j₁ hj₁ c₁ := by
                  rintro _ _ _ _ _ _ rfl rfl; rfl
                exact this _ _ hkk hbb)) }
      have hsq : CommSq β (SSet.boundary.{0} (k + 1)).ι (p.app (op (repObj b (k + 1))))
          (SSet.yonedaEquiv.symm bTop) := by
        refine ⟨NatTrans.ext (funext fun m => ConcreteCategory.ext (DFunLike.ext _ _ fun x => by
          rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
          let φ : m.unop ⟶ ⟨k + 1⟩ := SSet.stdSimplex.objEquiv x.1
          let α' := alt b (k + 1) ∘ φ.toOrderHom
          let k' := runs α'
          let hk' : k' < k + 1 := runs_lt_of_not_surjective b (k + 1) φ x.2
          let b' := α' 0
          let σ' := compress α'
          let tr := transHom b (k + 1) b' k' hk'
          have hrhs :
              ((SSet.yonedaEquiv.symm bTop).app m) (((SSet.boundary.{0} (k + 1)).ι.app m) x) =
              ((B.obj (op (repObj b (k + 1)))).map φ.op) bTop := by
            have hx1 : ((SSet.boundary.{0} (k + 1)).ι.app m) x = SSet.stdSimplex.objEquiv.symm φ :=
              (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv x.1).symm
            rw [hx1, sset_stdSimplex_app_eq, Equiv.apply_symm_apply]
          rw [hrhs]
          change ((p.app (op (repObj b (k + 1)))).app m)
              (((E.obj (op (repObj b (k + 1)))).map σ'.op)
                (((E.map tr.op).app (op ⟨k'⟩)) (pk.1 k' (Nat.lt_succ_iff.mp hk') b'))) =
            ((B.obj (op (repObj b (k + 1)))).map φ.op) bTop
          have hnp1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((p.app (op (repObj b (k + 1)))).naturality σ'.op))
            (((E.map tr.op).app (op ⟨k'⟩)) (pk.1 k' (Nat.lt_succ_iff.mp hk') b'))
          rw [types_comp_apply, types_comp_apply] at hnp1
          rw [hnp1]
          have hnp2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun q => NatTrans.app q (op ⟨k'⟩)) (p.naturality tr.op)))
            (pk.1 k' (Nat.lt_succ_iff.mp hk') b')
          rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hnp2
          rw [hnp2, pk.2.1 k' (Nat.lt_succ_iff.mp hk') b']
          have hng2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun q => NatTrans.app q (op ⟨k'⟩)) (g.naturality tr.op)))
            (univSimplex b' k')
          rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hng2
          rw [← hng2]
          have hng1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((g.app (op (repObj b (k + 1)))).naturality σ'.op))
            ((((cechComplex Z).map tr.op).app (op ⟨k'⟩)) (univSimplex b' k'))
          rw [types_comp_apply, types_comp_apply] at hng1
          rw [← hng1]
          have hngR := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((g.app (op (repObj b (k + 1)))).naturality φ.op))
            (univSimplex b (k + 1))
          rw [types_comp_apply, types_comp_apply] at hngR
          dsimp [bTop]
          rw [← hngR]
          congr 1
          apply cechSimplex_ext_of_idx
          · funext t; exact alt_compress α' t
          · change (tr ≫ (univSimplex b' k').lift (σ'.toOrderHom 0)) ≫
                Z.ι (alt b' k' (σ'.toOrderHom 0)) =
              (univSimplex b (k + 1)).lift (φ.toOrderHom 0) ≫
                Z.ι (alt b (k + 1) (φ.toOrderHom 0))
            have hσ0 : σ'.toOrderHom 0 = 0 := Fin.ext (compressVal_zero α')
            rw [hσ0, Category.assoc, huniv_toX b' k', htrans_toX]
            rw [(univSimplex b (k + 1)).fac (φ.toOrderHom 0) 0, huniv_toX]))⟩
      have := hp (repObj b (k + 1)) (k + 1)
      refine ⟨SSet.yonedaEquiv hsq.lift, ?_, ?_⟩
      · have hy := congrArg SSet.yonedaEquiv hsq.fac_right
        rw [yonedaEquiv_comp_apply, Equiv.apply_symm_apply] at hy
        exact hy
      · intro m φ hns
        let x : (SSet.boundary.{0} (k + 1)).obj m := ⟨SSet.stdSimplex.objEquiv.{0}.symm φ, by
          change ¬ Function.Surjective
            (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm φ)).toOrderHom
          rw [Equiv.apply_symm_apply]; exact hns⟩
        have hfl := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
          (congrArg (fun q => NatTrans.app q m) hsq.fac_left)) x
        rw [NatTrans.comp_app] at hfl
        change ((hsq.lift).app m) (((SSet.boundary.{0} (k + 1)).ι.app m) x) = (β.app m) x at hfl
        have hsimp : ((hsq.lift).app m) (((SSet.boundary.{0} (k + 1)).ι.app m) x) =
            ((E.obj (op (repObj b (k + 1)))).map φ.op) (SSet.yonedaEquiv hsq.lift) :=
          sset_stdSimplex_app_eq hsq.lift φ
        rw [← hsimp, hfl]
        change βFun m x = _
        have hx_eq : SSet.stdSimplex.objEquiv x.1 = φ := Equiv.apply_symm_apply _ φ
        exact hlift_congr
          (by dsimp [βFun]; rw [hx_eq])
          (by dsimp [βFun]; rw [hx_eq])
          (fun t => by
            change compressVal (alt b (k + 1) ∘ (SSet.stdSimplex.objEquiv x.1).toOrderHom) t = _
            rw [hx_eq]; rfl)
          (by rw [htrans_toX, htrans_toX])
          (fun hkk hbb => by
            have : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) {c₁ c₂ : Fin 2}
                (hj : j₂ = j₁) (hc : c₂ = c₁),
                @Eq.rec ℕ j₂ (fun n _ => (E.obj (op (repObj c₁ n))).obj (op ⟨n⟩))
                  (@Eq.rec (Fin 2) c₂ (fun c _ => (E.obj (op (repObj c j₂))).obj (op ⟨j₂⟩))
                    (pk.1 j₂ hj₂ c₂) c₁ hc) j₁ hj = pk.1 j₁ hj₁ c₁ := by
              rintro _ _ _ _ _ _ rfl rfl; rfl
            exact this _ _ hkk hbb)
    refine ⟨fun j hj b => if h : j ≤ k then pk.1 j h b else
        @Eq.rec ℕ (k + 1) (fun n _ => (E.obj (op (repObj b n))).obj (op ⟨n⟩))
          (mkNext b).1 j (by omega), ?_, ?_⟩
    · intro j hj b
      dsimp only
      by_cases h : j ≤ k
      · rw [dif_pos h]; exact pk.2.1 j h b
      · rw [dif_neg h]
        have hjeq : k + 1 = j := by omega
        cases hjeq
        exact (mkNext b).2.1
    · intro j hj b m φ hns
      dsimp only
      by_cases h : j ≤ k
      · have hk' : runs (alt b j ∘ φ.toOrderHom) ≤ k :=
          le_trans (le_of_lt (runs_lt_of_not_surjective b j φ hns)) h
        rw [dif_pos h, dif_pos hk']
        exact pk.2.2 j h b m φ hns
      · have hjeq : k + 1 = j := by omega
        cases hjeq
        have hk' : runs (alt b (k + 1) ∘ φ.toOrderHom) ≤ k :=
          Nat.lt_succ_iff.mp (runs_lt_of_not_surjective b (k + 1) φ hns)
        rw [dif_neg h, dif_pos hk']
        exact (mkNext b).2.2 m φ hns
  let recP : ∀ k : ℕ, P k := Nat.rec baseP stepP
  have hrecP_eq : ∀ {j k : ℕ} (hj : j ≤ k) (b : Fin 2),
      (recP k).1 j hj b = (recP j).1 j le_rfl b := by
    intro j k hj b
    induction k with
    | zero =>
      cases Nat.le_zero.mp hj; rfl
    | succ r ih =>
      by_cases h : j ≤ r
      · change (if h' : j ≤ r then (recP r).1 j h' b else _) = _
        rw [dif_pos h]
        exact ih h
      · have hjeq : r + 1 = j := by omega
        cases hjeq; rfl
  let lifts : ∀ (k : ℕ) (b : Fin 2), (E.obj (op (repObj b k))).obj (op ⟨k⟩) :=
    fun k b => (recP k).1 k le_rfl b
  have hlifts_over_p : ∀ (k : ℕ) (b : Fin 2),
      ((p.app (op (repObj b k))).app (op ⟨k⟩)) (lifts k b) =
        ((g.app (op (repObj b k))).app (op ⟨k⟩)) (univSimplex b k) :=
    fun k b => (recP k).2.1 k le_rfl b
  have hlifts_bdry : ∀ (k : ℕ) (b : Fin 2) (m : SimplexCategoryᵒᵖ) (φ : m.unop ⟶ ⟨k⟩)
      (hns : ¬ Function.Surjective φ.toOrderHom),
      let α' := alt b k ∘ φ.toOrderHom
      let k' := runs α'
      let hk' : k' < k := runs_lt_of_not_surjective b k φ hns
      let b' := α' 0
      let σ' := compress α'
      let tr := transHom b k b' k' hk'
      ((E.obj (op (repObj b k))).map φ.op) (lifts k b) =
        ((E.obj (op (repObj b k))).map σ'.op)
          (((E.map tr.op).app (op ⟨k'⟩)) (lifts k' b')) := by
    intro k b m φ hns
    have hbd := (recP k).2.2 k le_rfl b m φ hns
    dsimp at hbd ⊢
    rw [hbd, hrecP_eq]
  -- Assemble h : cechComplex Z ⟶ E from lifts
  let h : cechComplex Z ⟶ E := {
    app := fun U => {
      app := fun m => TypeCat.ofHom (fun s : CechSimplex Z U.unop m.unop.len =>
        ((E.obj U).map (compress s.idx).op)
          (((E.map (repHom s).op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0))))
      naturality := fun m₁ m₂ ψ => ConcreteCategory.ext (DFunLike.ext _ _ fun s => by
        rw [types_comp_apply, types_comp_apply]
        let s' : CechSimplex Z U.unop m₂.unop.len := (((cechComplex Z).obj U).map ψ) s
        let k₁ := runs s.idx
        let b₁ := s.idx 0
        let σ₁ := compress s.idx
        let k₂ := runs s'.idx
        let b₂ := s'.idx 0
        let σ₂ := compress s'.idx
        have hs'_idx : s'.idx = alt b₁ k₁ ∘ (ψ.unop ≫ σ₁).toOrderHom := by
          funext t
          exact (alt_compress s.idx (ψ.unop.toOrderHom t)).symm
        change ((E.obj U).map σ₂.op) (((E.map (repHom s').op).app (op ⟨k₂⟩)) (lifts k₂ b₂)) =
          ((E.obj U).map ψ) (((E.obj U).map σ₁.op)
            (((E.map (repHom s).op).app (op ⟨k₁⟩)) (lifts k₁ b₁)))
        rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop ψ, ← op_comp]
        by_cases hsurj : Function.Surjective (ψ.unop ≫ σ₁).toOrderHom
        · have hre := runs_eq_of_surjective b₁ k₁ (ψ.unop ≫ σ₁) hsurj
          have hk_eq : k₂ = k₁ := by dsimp [k₂]; rw [hs'_idx]; exact hre.1
          have hb_eq : b₂ = b₁ := by
            dsimp [b₂]; rw [hs'_idx]
            have h0 := hre.2 0; rw [compressVal_zero] at h0
            have hz : (ψ.unop ≫ σ₁).toOrderHom 0 = 0 := Fin.ext h0.symm
            change alt b₁ k₁ ((ψ.unop ≫ σ₁).toOrderHom 0) = b₁
            rw [hz, alt_zero]
          exact hlift_congr hk_eq hb_eq
            (fun t => by
              change compressVal s'.idx t = ((ψ.unop ≫ σ₁).toOrderHom t).val
              rw [hs'_idx]; exact hre.2 t)
            (by rw [hrepHom_toX s', hrepHom_toX s]; exact s.fac (ψ.unop.toOrderHom 0) 0)
            (fun hkk hbb => by
              have : ∀ {j₁ j₂ : ℕ} {c₁ c₂ : Fin 2} (hj : j₂ = j₁) (hc : c₂ = c₁),
                  @Eq.rec ℕ j₂ (fun n _ => (E.obj (op (repObj c₁ n))).obj (op ⟨n⟩))
                    (@Eq.rec (Fin 2) c₂ (fun c _ => (E.obj (op (repObj c j₂))).obj (op ⟨j₂⟩))
                      (lifts j₂ c₂) c₁ hc) j₁ hj = lifts j₁ c₁ := by
                rintro _ _ _ _ rfl rfl; rfl
              exact this hkk hbb)
        · have hnatE := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((E.map (repHom s).op).naturality (ψ.unop ≫ σ₁).op)) (lifts k₁ b₁)
          rw [types_comp_apply, types_comp_apply] at hnatE
          rw [← hnatE, hlifts_bdry k₁ b₁ m₂ (ψ.unop ≫ σ₁) hsurj]
          let α' := alt b₁ k₁ ∘ (ψ.unop ≫ σ₁).toOrderHom
          let hk' : runs α' < k₁ := runs_lt_of_not_surjective b₁ k₁ (ψ.unop ≫ σ₁) hsurj
          let tr := transHom b₁ k₁ (α' 0) (runs α') hk'
          have hnatE2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            ((E.map (repHom s).op).naturality (compress α').op))
            (((E.map tr.op).app (op ⟨runs α'⟩)) (lifts (runs α') (α' 0)))
          rw [types_comp_apply, types_comp_apply] at hnatE2
          rw [hnatE2]
          have hcompE := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
            (congrArg (fun q => NatTrans.app q (op ⟨runs α'⟩))
              (E.map_comp tr.op (repHom s).op)))
            (lifts (runs α') (α' 0))
          rw [NatTrans.comp_app, types_comp_apply] at hcompE
          rw [← hcompE, ← op_comp]
          exact hlift_congr
            (by dsimp [k₂, α']; rw [hs'_idx]; rfl)
            (by dsimp [b₂, α']; rw [hs'_idx]; rfl)
            (fun t => by change compressVal s'.idx t = compressVal α' t; rw [hs'_idx])
            (by rw [Category.assoc, htrans_toX, hrepHom_toX s, hrepHom_toX s']
                exact s.fac (ψ.unop.toOrderHom 0) 0)
            (fun hkk hbb => by
              have : ∀ {j₁ j₂ : ℕ} {c₁ c₂ : Fin 2} (hj : j₂ = j₁) (hc : c₂ = c₁),
                  @Eq.rec ℕ j₂ (fun n _ => (E.obj (op (repObj c₁ n))).obj (op ⟨n⟩))
                    (@Eq.rec (Fin 2) c₂ (fun c _ => (E.obj (op (repObj c j₂))).obj (op ⟨j₂⟩))
                      (lifts j₂ c₂) c₁ hc) j₁ hj = lifts j₁ c₁ := by
                rintro _ _ _ _ rfl rfl; rfl
              exact this hkk hbb)) }
    naturality := fun U V f => NatTrans.ext (funext fun m =>
      ConcreteCategory.ext (DFunLike.ext _ _ fun s => by
        rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
        let s' : CechSimplex Z V.unop m.unop.len := (((cechComplex Z).map f).app m) s
        have hrep_f : repHom s' = f.unop ≫ repHom s := by
          have := hrepToX_mono (s.idx 0) (runs s.idx)
          apply (cancel_mono (repToX (s.idx 0) (runs s.idx))).mp
          rw [Category.assoc, hrepHom_toX s]
          change repHom s' ≫ repToX (s'.idx 0) (runs s'.idx) = f.unop ≫ s.lift 0 ≫ Z.ι (s.idx 0)
          rw [hrepHom_toX s']
          exact Category.assoc _ _ _
        change ((E.obj V).map (compress s.idx).op)
            (((E.map (repHom s').op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0))) =
          ((E.map f).app m) (((E.obj U).map (compress s.idx).op)
            (((E.map (repHom s).op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0))))
        have hnat := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
          ((E.map f).naturality (compress s.idx).op))
          (((E.map (repHom s).op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0)))
        rw [types_comp_apply, types_comp_apply] at hnat
        rw [hnat, hrep_f, op_comp, Quiver.Hom.op_unop, E.map_comp, NatTrans.comp_app,
            types_comp_apply])) }
  refine ⟨h, NatTrans.ext (funext fun U => NatTrans.ext (funext fun m =>
    ConcreteCategory.ext (DFunLike.ext _ _ fun s => by
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
      change ((p.app U).app m) (((E.obj U).map (compress s.idx).op)
          (((E.map (repHom s).op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0)))) =
        ((g.app U).app m) s
      have hnp1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((p.app U).naturality (compress s.idx).op))
        (((E.map (repHom s).op).app (op ⟨runs s.idx⟩)) (lifts (runs s.idx) (s.idx 0)))
      rw [types_comp_apply, types_comp_apply] at hnp1
      rw [hnp1]
      have hnp2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun q => NatTrans.app q (op ⟨runs s.idx⟩)) (p.naturality (repHom s).op)))
        (lifts (runs s.idx) (s.idx 0))
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hnp2
      rw [hnp2, hlifts_over_p]
      have hng2 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        (congrArg (fun q => NatTrans.app q (op ⟨runs s.idx⟩)) (g.naturality (repHom s).op)))
        (univSimplex (s.idx 0) (runs s.idx))
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at hng2
      rw [← hng2]
      have hng1 := congrFun (congrArg (fun (t : _ ⟶ _) => (t : _ → _))
        ((g.app U).naturality (compress s.idx).op))
        ((((cechComplex Z).map (repHom s).op).app (op ⟨runs s.idx⟩))
          (univSimplex (s.idx 0) (runs s.idx)))
      rw [types_comp_apply, types_comp_apply] at hng1
      rw [← hng1]
      congr 1
      apply cechSimplex_ext_of_idx
      · funext t; exact alt_compress s.idx t
      · change (repHom s ≫ (univSimplex (s.idx 0) (runs s.idx)).lift
            ((compress s.idx).toOrderHom 0)) ≫
            Z.ι (alt (s.idx 0) (runs s.idx) ((compress s.idx).toOrderHom 0)) =
          s.lift 0 ≫ Z.ι (s.idx 0)
        have hσ0 : (compress s.idx).toOrderHom 0 = 0 := Fin.ext (compressVal_zero s.idx)
        rw [hσ0, Category.assoc, huniv_toX, hrepHom_toX])))⟩

private lemma isSSetWeakEquiv_comp {K L M : SSet.{u}} {f : K ⟶ L} {g : L ⟶ M}
    (hf : IsSSetWeakEquiv f) (hg : IsSSetWeakEquiv g) : IsSSetWeakEquiv (f ≫ g) := by
  intro Z hZ
  let mf : Quot (@SimpHomotopy.{u} L Z) → Quot (@SimpHomotopy.{u} K Z) :=
    Quot.map (fun h : L ⟶ Z => f ≫ h) (fun _ _ hr => simpHomotopy_precomp f hr)
  let mg : Quot (@SimpHomotopy.{u} M Z) → Quot (@SimpHomotopy.{u} L Z) :=
    Quot.map (fun h : M ⟶ Z => g ≫ h) (fun _ _ hr => simpHomotopy_precomp g hr)
  have hmf : Function.Bijective mf := hf Z hZ
  have hmg : Function.Bijective mg := hg Z hZ
  have hcomp :
      (Quot.map (fun h : M ⟶ Z => (f ≫ g) ≫ h)
        (fun _ _ hr => simpHomotopy_precomp (f ≫ g) hr) :
        Quot (@SimpHomotopy.{u} M Z) → Quot (@SimpHomotopy.{u} K Z)) = mf ∘ mg := by
    funext q
    induction q using Quot.ind with
    | _ h =>
      change Quot.mk _ ((f ≫ g) ≫ h) = Quot.mk _ (f ≫ g ≫ h)
      rw [Category.assoc]
  convert hmf.comp hmg using 1

private lemma part1_counterexample (k : Type) [Field k] :
    let S : Scheme.{0} := Spec (CommRingCat.of k)
    ∃ (X : SchFP S) (Z : ClosedCover X 2),
      AlgebraicGeometry.IsReduced X.obj.left ∧
      IsAffine X.obj.left ∧
      ConnectedSpace X.obj.left ∧
      (∀ i : Fin 2, Smooth (Z.Z i).obj.hom) ∧
      Smooth (Limits.pullback.fst (Z.ι 0).hom.left (Z.ι 1).hom.left ≫ (Z.Z 0).obj.hom) ∧
      ¬ IsMotivicWeakEquiv (cechAug Z) := by
  let S : Scheme.{0} := Spec (CommRingCat.of k)
  refine ⟨nodalX k, nodalZ k, ?_, ?_, ?_, nodal_smooth_branches k, nodal_smooth_intersection k, ?_⟩
  · have : _root_.IsReduced (NodalRing k) := isReduced_nodalRing k
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (NodalRing k))))
  · exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (NodalRing k))))
  · exact connectedSpace_spec_nodalRing k
  · intro hwe
    have hloc : IsMotivicLocal (discPSh (sheafF S)) := isMotivicLocal_discPSh_sheafF S
    have hder := hwe (discPSh (sheafF S)) hloc
    have hqcA : IsProjCofibrant (cechComplex (nodalZ k)) :=
      isProjCofibrant_cechComplex_two (nodalZ k) (nodalZ01 k) (nodalπ0 k) (nodalπ1 k)
        (nodal_isPullback_Z01 k)
    have hqcB : IsProjCofibrant (repSSet (nodalX k)) := isProjCofibrant_repSSet (nodalX k)
    have hidA : IsObjWeakEquiv (𝟙 (cechComplex (nodalZ k))) := fun U =>
      isSSetWeakEquiv_of_isIso (𝟙 _)
    have hidB : IsObjWeakEquiv (𝟙 (repSSet (nodalX k))) := fun U =>
      isSSetWeakEquiv_of_isIso (𝟙 _)
    have hpre : IsSSetWeakEquiv (simpMapPrecomp (cechAug (nodalZ k)) (discPSh (sheafF S))) :=
      hder (𝟙 _) (𝟙 _) (cechAug (nodalZ k)) hqcA hqcB hidA hidB
        (by rw [Category.comp_id, Category.id_comp])
    let dMap : discSSet (repSSet (nodalX k) ⟶ discPSh (sheafF S)) ⟶
        discSSet (cechComplex (nodalZ k) ⟶ discPSh (sheafF S)) := {
      app := fun _ => TypeCat.ofHom (fun g => cechAug (nodalZ k) ≫ g)
      naturality := fun _ _ _ => rfl }
    have hsq : simpMapPrecomp (cechAug (nodalZ k)) (discPSh (sheafF S)) ≫
          simpMapToDisc (cechComplex (nodalZ k)) (sheafF S) =
        simpMapToDisc (repSSet (nodalX k)) (sheafF S) ≫ dMap := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.ext; apply DFunLike.ext; intro α
      rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply]
      change prod.lift (𝟙 (cechComplex (nodalZ k)))
            (constDeltaVertex (cechComplex (nodalZ k)) m 0) ≫
            (prod.map (cechAug (nodalZ k)) (𝟙 _) ≫ α) =
        cechAug (nodalZ k) ≫ (prod.lift (𝟙 (repSSet (nodalX k)))
            (constDeltaVertex (repSSet (nodalX k)) m 0) ≫ α)
      refine (Category.assoc _ _ α).symm.trans ((congrArg (· ≫ α) ?_).trans (Category.assoc _ _ α))
      apply prod.hom_ext
      · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.id_comp,
            Category.assoc, prod.lift_fst, Category.comp_id]
      · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.comp_id,
            Category.assoc, prod.lift_snd]
        apply NatTrans.ext; funext U
        simp [constDeltaVertex, SSet.comp_const]
    have := simpMapToDisc_isIso (cechComplex (nodalZ k)) (sheafF S)
    have := simpMapToDisc_isIso (repSSet (nodalX k)) (sheafF S)
    have hd_eq : dMap = inv (simpMapToDisc (repSSet (nodalX k)) (sheafF S)) ≫
        simpMapPrecomp (cechAug (nodalZ k)) (discPSh (sheafF S)) ≫
          simpMapToDisc (cechComplex (nodalZ k)) (sheafF S) := by
      rw [hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hd_we : IsSSetWeakEquiv dMap := by
      rw [hd_eq]
      exact isSSetWeakEquiv_comp (isSSetWeakEquiv_of_isIso _)
        (isSSetWeakEquiv_comp hpre (isSSetWeakEquiv_of_isIso _))
    have hbij : Function.Bijective (fun g : repSSet (nodalX k) ⟶ discPSh (sheafF S) =>
        cechAug (nodalZ k) ≫ g) :=
      (isSSetWeakEquiv_discSSet_iff dMap).mp hd_we
    rcases nodal_not_surjective k with ⟨α, hα⟩
    exact hα (hbij.2 α)

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_489237.main :=
  ⟨Proof.part1_counterexample, Proof.part2_reduced_irreducible⟩
