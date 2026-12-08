/-
Copyright (c) 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OMAStatements.S_mo_106451
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Disproof of MathOverflow 106451

Source: https://mathoverflow.net/questions/106451

We refute `OMA.S_mo_106451.main` with an explicit simplicial symmetric monoidal groupoid `X`
having faithful left translations:

- `X_d` has objects `Fin (d + 1) → ℕ` under coordinatewise addition (unit `0`).
- `Hom_{X_d}(a, b)` is empty for `a ≠ b`; for `a = b`, it is `ℤ` when `∀ i, a i ≠ 0` and `{0}`
  whenever `∃ i, a i = 0`, with composition and tensor given by addition in `ℤ`.
- Simplicial structure maps `φ^*` act by precomposition `a ↦ a ∘ φ` on objects and the identity
  on `ℤ`-labels (well-defined because `a (φ i) = 0` implies `∃ j, a j = 0`).
- `A_d = *` is the terminal symmetric monoidal category (`|N(A_d)|` is a singleton, hence
  contractible), and `F_d : A_d ⥤ X_d` sends `* ↦ 0` (full since `Hom_{X_d}(0, 0) = {0}`).
- Cofinality modulo simplicial identities holds via the cone `(0, x₁) ∈ X_{n+1}` with `x₂ = 0`,
  `y = *`, `i = 0`, giving `d_0(0, x₁) = x₁ = x₁ + 0` and `v_0(0, x₁) = 0 = F_0(*)`.
- `|d ↦ K_0(X_d)|` is contractible (hence simply connected) via the explicit straight-line
  cone homotopy `H(u, [(d, c, t)]) = [(d + 1, cons0(c), cons(u, (1 - u) • t))]`.
- Meanwhile, `[s, f, g] ↦ f.val - g.val` defines a simplicial winding map
  `totalWind : K(X) → AddCircle 1` sending an explicit loop based at `((1), (1)) ∈ X_0⁻¹ X_0`
  to the degree-1 loop `u ↦ (u : AddCircle 1)`, which is not null-homotopic by covering-space
  monodromy (`AddCircle.isCoveringMap_coe`). Hence `π₁(K(X), basePt)` is nontrivial, so no
  weak homotopy equivalence `K(X) → |d ↦ K_0(X_d)|` exists.
-/

namespace OMA.Mo106451Proof

open CategoryTheory CategoryTheory.MonoidalCategory Opposite Simplicial
open OMA.S_mo_106451
open scoped unitInterval

/-- Objects of the level-`d` counterexample category: tuples `Fin (d + 1) → ℕ`. -/
private structure XObj (d : ℕ) where
  toFun : Fin (d + 1) → ℕ

private lemma XObj.ext {d : ℕ} {a b : XObj d} (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  cases a; cases b; congr; exact funext h

private def XObj.zero (d : ℕ) : XObj d := ⟨fun _ => 0⟩

private def XObj.one (d : ℕ) : XObj d := ⟨fun _ => 1⟩

private def XObj.add {d : ℕ} (a b : XObj d) : XObj d := ⟨fun i => a.toFun i + b.toFun i⟩

/-- Morphisms in `X_d`: only endomorphisms, forming `ℤ` on strictly positive tuples and `0`
whenever at least one coordinate vanishes. -/
private structure XHom (d : ℕ) (a b : XObj d) where
  eq : a = b
  val : ℤ
  zero_of : (∃ i, a.toFun i = 0) → val = 0

private lemma XHom.ext {d : ℕ} {a b : XObj d} {f g : XHom d a b} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

private instance instSmallCategoryXObj (d : ℕ) : SmallCategory (XObj d) where
  Hom := XHom d
  id a := ⟨rfl, 0, fun _ => rfl⟩
  comp f g := ⟨f.eq.trans g.eq, f.val + g.val, fun h => by
    rw [f.zero_of h, g.zero_of (f.eq ▸ h), add_zero]⟩
  id_comp f := XHom.ext (zero_add f.val)
  comp_id f := XHom.ext (add_zero f.val)
  assoc f g h := XHom.ext (add_assoc f.val g.val h.val)

private def xEqIso {d : ℕ} {a b : XObj d} (h : a = b) : a ≅ b where
  hom := ⟨h, 0, fun _ => rfl⟩
  inv := ⟨h.symm, 0, fun _ => rfl⟩
  hom_inv_id := XHom.ext rfl
  inv_hom_id := XHom.ext rfl

private instance instMonoidalCategoryXObj (d : ℕ) : MonoidalCategory (XObj d) where
  tensorObj := XObj.add
  whiskerLeft a _ _ f :=
    ⟨congrArg (XObj.add a) f.eq, f.val, fun ⟨i, hi⟩ =>
      f.zero_of ⟨i, (Nat.add_eq_zero_iff.mp hi).2⟩⟩
  whiskerRight f b :=
    ⟨congrArg (fun x => XObj.add x b) f.eq, f.val, fun ⟨i, hi⟩ =>
      f.zero_of ⟨i, (Nat.add_eq_zero_iff.mp hi).1⟩⟩
  tensorHom f g :=
    ⟨congrArg₂ XObj.add f.eq g.eq, f.val + g.val, fun ⟨i, hi⟩ => by
      have h := Nat.add_eq_zero_iff.mp hi
      rw [f.zero_of ⟨i, h.1⟩, g.zero_of ⟨i, h.2⟩, add_zero]⟩
  tensorUnit := XObj.zero d
  associator a b c := xEqIso (XObj.ext fun i => Nat.add_assoc (a.toFun i) (b.toFun i) (c.toFun i))
  leftUnitor a := xEqIso (XObj.ext fun i => Nat.zero_add (a.toFun i))
  rightUnitor a := xEqIso (XObj.ext fun i => Nat.add_zero (a.toFun i))
  tensorHom_def _ _ := XHom.ext rfl
  id_tensorHom_id _ _ := XHom.ext rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := XHom.ext (add_add_add_comm f₁.val f₂.val g₁.val g₂.val)
  whiskerLeft_id _ _ := XHom.ext rfl
  id_whiskerRight _ _ := XHom.ext rfl
  associator_naturality f₁ f₂ f₃ := XHom.ext (by
    change (f₁.val + f₂.val) + f₃.val + 0 = 0 + (f₁.val + (f₂.val + f₃.val))
    omega)
  leftUnitor_naturality f := XHom.ext (by
    change f.val + 0 = 0 + f.val
    omega)
  rightUnitor_naturality f := XHom.ext (by
    change f.val + 0 = 0 + f.val
    omega)
  pentagon _ _ _ _ := XHom.ext rfl
  triangle _ _ := XHom.ext rfl

private instance instSymmetricCategoryXObj (d : ℕ) : SymmetricCategory (XObj d) where
  braiding a b := xEqIso (XObj.ext fun i => Nat.add_comm (a.toFun i) (b.toFun i))
  braiding_naturality_right _ _ _ f := XHom.ext (by
    change f.val + 0 = 0 + f.val
    omega)
  braiding_naturality_left f _ := XHom.ext (by
    change f.val + 0 = 0 + f.val
    omega)
  hexagon_forward _ _ _ := XHom.ext rfl
  hexagon_reverse _ _ _ := XHom.ext rfl
  symmetry _ _ := XHom.ext rfl

private def xSymMon (d : ℕ) : SymMonCat where
  carrier := XObj d
  category := instSmallCategoryXObj d
  monoidal := instMonoidalCategoryXObj d
  symmetric := instSymmetricCategoryXObj d

private def xRawFunctor {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (xSymMon m.unop.len).carrier ⥤ (xSymMon n.unop.len).carrier where
  obj a := ⟨fun i => a.toFun (φ.unop i)⟩
  map f :=
    ⟨congrArg (fun (x : XObj m.unop.len) => (⟨fun i => x.toFun (φ.unop i)⟩ : XObj n.unop.len))
        f.eq,
      f.val, fun ⟨i, hi⟩ => f.zero_of ⟨φ.unop i, hi⟩⟩
  map_id _ := XHom.ext rfl
  map_comp _ _ := XHom.ext rfl

private def xMap {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    SymMonFunctor (xSymMon m.unop.len) (xSymMon n.unop.len) where
  toFunctor := xRawFunctor φ
  braided :=
    { toMonoidal :=
        { toLaxMonoidal :=
            { ε := 𝟙 _
              μ := fun _ _ => 𝟙 _
              μ_natural_left := fun f _ => XHom.ext (by change f.val + 0 = 0 + f.val; omega)
              μ_natural_right := fun _ f => XHom.ext (by change f.val + 0 = 0 + f.val; omega)
              associativity := fun _ _ _ => XHom.ext rfl
              left_unitality := fun _ => XHom.ext rfl
              right_unitality := fun _ => XHom.ext rfl }
          toOplaxMonoidal :=
            { η := 𝟙 _
              δ := fun _ _ => 𝟙 _
              δ_natural_left := fun f _ => XHom.ext (by change 0 + f.val = f.val + 0; omega)
              δ_natural_right := fun _ f => XHom.ext (by change 0 + f.val = f.val + 0; omega)
              oplax_associativity := fun _ _ _ => XHom.ext rfl
              oplax_left_unitality := fun _ => XHom.ext rfl
              oplax_right_unitality := fun _ => XHom.ext rfl }
          ε_η := XHom.ext rfl
          η_ε := XHom.ext rfl
          μ_δ := fun _ _ => XHom.ext rfl
          δ_μ := fun _ _ => XHom.ext rfl }
      braided := fun _ _ => XHom.ext rfl }

private lemma laxMon_x_ext {C : SymMonCat} {d : ℕ} {F : C.carrier ⥤ (xSymMon d).carrier}
    {l₁ l₂ : F.LaxMonoidal}
    (hε : l₁.ε.val = l₂.ε.val) (hμ : ∀ x y, (l₁.μ x y).val = (l₂.μ x y).val) : l₁ = l₂ := by
  cases l₁; cases l₂; dsimp at hε hμ
  congr
  · exact XHom.ext hε
  · funext x y; exact XHom.ext (hμ x y)

private lemma oplaxMon_x_ext {C : SymMonCat} {d : ℕ} {F : C.carrier ⥤ (xSymMon d).carrier}
    {o₁ o₂ : F.OplaxMonoidal}
    (hη : o₁.η.val = o₂.η.val) (hδ : ∀ x y, (o₁.δ x y).val = (o₂.δ x y).val) : o₁ = o₂ := by
  cases o₁; cases o₂; dsimp at hη hδ
  congr
  · exact XHom.ext hη
  · funext x y; exact XHom.ext (hδ x y)

private lemma mon_ext {C D : SymMonCat} {F : C.carrier ⥤ D.carrier}
    {m₁ m₂ : F.Monoidal}
    (hl : m₁.toLaxMonoidal = m₂.toLaxMonoidal)
    (ho : m₁.toOplaxMonoidal = m₂.toOplaxMonoidal) : m₁ = m₂ := by
  cases m₁; cases m₂; dsimp at hl ho; cases hl; cases ho; rfl

private lemma braided_ext {C D : SymMonCat} {F : C.carrier ⥤ D.carrier}
    {b₁ b₂ : F.Braided} (hm : b₁.toMonoidal = b₂.toMonoidal) : b₁ = b₂ := by
  cases b₁; cases b₂; dsimp at hm; cases hm; rfl

private lemma symMonFunctor_x_ext {C : SymMonCat} {d : ℕ}
    {F G : SymMonFunctor C (xSymMon d)}
    (hf : F.toFunctor = G.toFunctor)
    (hε : F.braided.toMonoidal.toLaxMonoidal.ε.val =
      G.braided.toMonoidal.toLaxMonoidal.ε.val)
    (hμ : ∀ x y, (F.braided.toMonoidal.toLaxMonoidal.μ x y).val =
      (G.braided.toMonoidal.toLaxMonoidal.μ x y).val)
    (hη : F.braided.toMonoidal.toOplaxMonoidal.η.val =
      G.braided.toMonoidal.toOplaxMonoidal.η.val)
    (hδ : ∀ x y, (F.braided.toMonoidal.toOplaxMonoidal.δ x y).val =
      (G.braided.toMonoidal.toOplaxMonoidal.δ x y).val) :
    F = G := by
  cases F with
  | mk Ff Fb =>
    cases G with
    | mk Gf Gb =>
      dsimp at hf hε hμ hη hδ
      subst hf
      exact congrArg (SymMonFunctor.mk Ff)
        (braided_ext (mon_ext (laxMon_x_ext hε hμ) (oplaxMon_x_ext hη hδ)))

private def counterX : SimplicialSymMonCat where
  obj d := xSymMon d.unop.len
  map φ := xMap φ
  map_id _ := symMonFunctor_x_ext rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
  map_comp _ _ := symMonFunctor_x_ext rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)

/-- Terminal small symmetric monoidal category `A_d = *`. -/
private inductive AObj : Type
  | mk

private instance instUniqueAObj : Unique AObj where
  default := AObj.mk
  uniq | AObj.mk => rfl

private instance instSmallCategoryAObj : SmallCategory AObj where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private instance instMonoidalCategoryAObj : MonoidalCategory AObj where
  tensorObj _ _ := AObj.mk
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := AObj.mk
  associator _ _ _ := Iso.refl AObj.mk
  leftUnitor _ := Iso.refl AObj.mk
  rightUnitor _ := Iso.refl AObj.mk

private instance instSymmetricCategoryAObj : SymmetricCategory AObj where
  braiding _ _ := Iso.refl AObj.mk

private def aSymMon : SymMonCat where
  carrier := AObj
  category := instSmallCategoryAObj
  monoidal := instMonoidalCategoryAObj
  symmetric := instSymmetricCategoryAObj

private lemma symMonFunctor_a_eq (F G : SymMonFunctor aSymMon aSymMon) : F = G := by
  cases F with
  | mk Ff Fb =>
    cases G with
    | mk Gf Gb =>
      have hf : Ff = Gf :=
        CategoryTheory.Functor.ext (fun _ => by cases Ff.obj _; cases Gf.obj _; rfl)
          (fun _ _ _ => rfl)
      subst hf
      refine congrArg (SymMonFunctor.mk Ff) (braided_ext (mon_ext ?_ ?_))
      · cases Fb.toMonoidal.toLaxMonoidal; cases Gb.toMonoidal.toLaxMonoidal
        congr; funext _ _; rfl
      · cases Fb.toMonoidal.toOplaxMonoidal; cases Gb.toMonoidal.toOplaxMonoidal
        congr; funext _ _; rfl

private def unitA : SimplicialSymMonCat where
  obj _ := aSymMon
  map _ := SymMonFunctor.id aSymMon
  map_id _ := rfl
  map_comp _ _ := symMonFunctor_a_eq _ _

private def inclRawFunctor (d : ℕ) : aSymMon.carrier ⥤ (xSymMon d).carrier where
  obj _ := XObj.zero d
  map _ := 𝟙 (XObj.zero d)
  map_id _ := rfl
  map_comp _ _ := XHom.ext rfl

private def inclApp (d : ℕ) : SymMonFunctor aSymMon (xSymMon d) where
  toFunctor := inclRawFunctor d
  braided :=
    { toMonoidal :=
        { toLaxMonoidal :=
            { ε := 𝟙 _
              μ := fun _ _ => 𝟙 _
              μ_natural_left := fun _ _ => XHom.ext rfl
              μ_natural_right := fun _ _ => XHom.ext rfl
              associativity := fun _ _ _ => XHom.ext rfl
              left_unitality := fun _ => XHom.ext rfl
              right_unitality := fun _ => XHom.ext rfl }
          toOplaxMonoidal :=
            { η := 𝟙 _
              δ := fun _ _ => 𝟙 _
              δ_natural_left := fun _ _ => XHom.ext rfl
              δ_natural_right := fun _ _ => XHom.ext rfl
              oplax_associativity := fun _ _ _ => XHom.ext rfl
              oplax_left_unitality := fun _ => XHom.ext rfl
              oplax_right_unitality := fun _ => XHom.ext rfl }
          ε_η := XHom.ext rfl
          η_ε := XHom.ext rfl
          μ_δ := fun _ _ => XHom.ext rfl
          δ_μ := fun _ _ => XHom.ext rfl }
      braided := fun _ _ => XHom.ext rfl }

private def inclF : SimplicialSymMonFunctor unitA counterX where
  app d := inclApp d.unop.len
  naturality _ := symMonFunctor_x_ext rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)

/-- Unique point of the topological `0`-simplex `Δ⁰`. -/
private noncomputable def pt0 : stdSimplex ℝ (Fin 1) :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private lemma pt0_eq (t : stdSimplex ℝ (Fin 1)) : t = pt0 := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  have hs := t.2.2
  simpa [pt0] using hs

private lemma stdSimplex_map_apply {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (s : stdSimplex ℝ X) (y : Y) :
    (stdSimplex.map f s).1 y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), s.1 x := by
  change (FunOnFinite.linearMap ℝ ℝ f s.1) y = _
  rw [FunOnFinite.linearMap_apply_apply]

/-- Helper constructing `ContractibleSpace Y` from a null-homotopy of `id_Y`. -/
private lemma contractible_of_homotopy {Y : Type*} [TopologicalSpace Y] (b : Y)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y b)) :
    ContractibleSpace Y :=
  ⟨⟨{ toFun := ContinuousMap.const Y ()
      invFun := ContinuousMap.const Unit b
      left_inv := ⟨H.symm⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- Each `counterX.obj d` is a groupoid with faithful left translations. -/
private lemma counterX_isQuillenGroupoid (d : SimplexCategoryᵒᵖ) :
    IsQuillenGroupoid (counterX.obj d) := by
  refine ⟨fun {a b} f => ?_, fun s t f g h => ?_⟩
  · refine ⟨⟨⟨f.eq.symm, -f.val, fun hi => ?_⟩, ?_, ?_⟩⟩
    · rw [f.zero_of (f.eq.symm ▸ hi), neg_zero]
    · exact XHom.ext (add_neg_cancel f.val)
    · exact XHom.ext (neg_add_cancel f.val)
  · have hv : (s ◁ f).val = (s ◁ g).val := congrArg XHom.val h
    exact XHom.ext hv

/-- Each `inclF.app d` is full because `Hom(0, 0)` has only the zero endomorphism. -/
private lemma inclF_full (d : SimplexCategoryᵒᵖ) : (inclF.app d).toFunctor.Full where
  map_surjective f :=
    ⟨PUnit.unit, XHom.ext (f.zero_of ⟨(0 : Fin (d.unop.len + 1)), rfl⟩).symm⟩

/-- `|N(A_d)|` is a singleton, hence contractible. -/
private lemma unitA_contractible (d : SimplexCategoryᵒᵖ) :
    ContractibleSpace (nerveTop (unitA.obj d).carrier) := by
  let b : nerveTop AObj :=
    Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ AObj.mk, pt0)⟩
  have hsub : ∀ x : nerveTop AObj, x = b := by
    intro x
    refine Quot.inductionOn x fun ⟨n, (c, t)⟩ => ?_
    have hc : c = ((nerve AObj).map (SimplexCategory.const n.unop ⦋0⦌ 0).op)
        (ComposableArrows.mk₀ AObj.mk) :=
      CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => rfl)
    have h1 : Quot.mk (GeomRealRel (nerve AObj ⋙ TopCat.discrete)) ⟨n, (c, t)⟩ =
        Quot.mk (GeomRealRel (nerve AObj ⋙ TopCat.discrete))
          ⟨n, (((nerve AObj ⋙ TopCat.discrete).map
            (SimplexCategory.const n.unop ⦋0⦌ 0).op)
            (ComposableArrows.mk₀ AObj.mk), t)⟩ :=
      congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext hc rfl)))
    have h2 := Quot.sound (GeomRealRel.mk (Y := nerve AObj ⋙ TopCat.discrete)
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ AObj.mk) t)
    refine h1.trans (h2.trans ?_)
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (pt0_eq _)))
  exact contractible_of_homotopy b
    { toContinuousMap := ContinuousMap.const _ b
      map_zero_left := fun x => (hsub x).symm
      map_one_left := fun _ => rfl }

/-- `inclF` is cofinal modulo simplicial identities via the cone `(0, x₁)`. -/
private lemma inclF_cofinal : CofinalModSimplicial counterX unitA inclF := by
  intro n x₁
  let x1 : XObj n := x₁
  let z : XObj (n + 1) := ⟨Fin.cons (α := fun _ => ℕ) 0 x1.toFun⟩
  refine ⟨XObj.zero n, AObj.mk, z, 0, ?_, ?_⟩
  · refine ⟨xEqIso (XObj.ext fun j => ?_)⟩
    change Fin.cons (α := fun _ => ℕ) 0 x1.toFun j.succ = x1.toFun j + 0
    rw [Fin.cons_succ, Nat.add_zero]
  · refine ⟨xEqIso (XObj.ext fun _ => ?_)⟩
    change Fin.cons (α := fun _ => ℕ) 0 x1.toFun 0 = 0
    rfl

/-! ### Contractibility of `|d ↦ K_0(counterX_d)|` -/

/-- Zero-morphism cone functor `X_d ⥤ X_{d+1}` prepending a `0` coordinate. -/
private def cons0RawFunctor (d : ℕ) : (xSymMon d).carrier ⥤ (xSymMon (d + 1)).carrier where
  obj a := ⟨Fin.cons 0 a.toFun⟩
  map f :=
    ⟨congrArg (fun (x : XObj d) => (⟨Fin.cons 0 x.toFun⟩ : XObj (d + 1))) f.eq, 0,
      fun _ => rfl⟩
  map_id _ := XHom.ext rfl
  map_comp _ _ := XHom.ext rfl

private lemma fin_cons_zero_add {d : ℕ} (a b : Fin (d + 1) → ℕ) :
    (⟨Fin.cons 0 (fun i => a i + b i)⟩ : XObj (d + 1)) =
      XObj.add ⟨Fin.cons 0 a⟩ ⟨Fin.cons 0 b⟩ :=
  XObj.ext fun i => Fin.cases rfl (fun _ => rfl) i

private lemma fin_cons_zero_zero (d : ℕ) :
    (⟨Fin.cons 0 (fun _ : Fin (d + 1) => 0)⟩ : XObj (d + 1)) = XObj.zero (d + 1) :=
  XObj.ext fun i => Fin.cases rfl (fun _ => rfl) i

private def cons0F (d : ℕ) : SymMonFunctor (xSymMon d) (xSymMon (d + 1)) where
  toFunctor := cons0RawFunctor d
  braided :=
    { toMonoidal :=
        { toLaxMonoidal :=
            { ε := (xEqIso (fin_cons_zero_zero d)).inv
              μ := fun a b => (xEqIso (fin_cons_zero_add a.toFun b.toFun)).inv
              μ_natural_left := fun _ _ => XHom.ext rfl
              μ_natural_right := fun _ _ => XHom.ext rfl
              associativity := fun _ _ _ => XHom.ext rfl
              left_unitality := fun _ => XHom.ext rfl
              right_unitality := fun _ => XHom.ext rfl }
          toOplaxMonoidal :=
            { η := (xEqIso (fin_cons_zero_zero d)).hom
              δ := fun a b => (xEqIso (fin_cons_zero_add a.toFun b.toFun)).hom
              δ_natural_left := fun _ _ => XHom.ext rfl
              δ_natural_right := fun _ _ => XHom.ext rfl
              oplax_associativity := fun _ _ _ => XHom.ext rfl
              oplax_left_unitality := fun _ => XHom.ext rfl
              oplax_right_unitality := fun _ => XHom.ext rfl }
          ε_η := XHom.ext rfl
          η_ε := XHom.ext rfl
          μ_δ := fun _ _ => XHom.ext rfl
          δ_μ := fun _ _ => XHom.ext rfl }
      braided := fun _ _ => XHom.ext rfl }

/-- Shifted simplicial morphism `φ⁺ : [p+1] ⟶ [q+1]` fixing `0` and acting as `φ` on `succ`. -/
private def shiftSimplex {p q : SimplexCategory} (φ : p ⟶ q) :
    ⦋p.len + 1⦌ ⟶ ⦋q.len + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.cases 0 (fun j => (φ j).succ)
      monotone' := fun a b => by
        induction a using Fin.cases with
        | zero => intro _; exact Fin.zero_le _
        | succ i =>
          induction b using Fin.cases with
          | zero => intro hab; exact absurd hab (Fin.not_le.mpr (Fin.succ_pos i))
          | succ j =>
            intro hab
            exact Fin.succ_le_succ_iff.mpr
              (φ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)) }

private lemma shiftSimplex_zero {p q : SimplexCategory} (φ : p ⟶ q) :
    shiftSimplex φ 0 = 0 := rfl

private lemma shiftSimplex_succ {p q : SimplexCategory} (φ : p ⟶ q) (i : Fin (p.len + 1)) :
    shiftSimplex φ i.succ = (φ i).succ := rfl

private lemma cons0F_natural {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (xMap φ).comp (cons0F n.unop.len) =
      (cons0F m.unop.len).comp (xMap (shiftSimplex φ.unop).op) := by
  refine symMonFunctor_x_ext ?_ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
  refine CategoryTheory.Functor.ext (fun a => XObj.ext fun i => ?_) fun a b f => ?_
  · exact Fin.cases rfl (fun _ => rfl) i
  · refine XHom.ext ?_
    exact (XHom.zero_of _ ⟨0, rfl⟩).trans (XHom.zero_of _ ⟨0, rfl⟩).symm

/-- Every point of `nerveTop C` is joined by a path to a `0`-simplex. -/
private lemma joined_vertex0 {C : Type} [SmallCategory C] (x : nerveTop C) :
    ∃ a : C, Joined x (Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ a, pt0)⟩) := by
  refine Quot.inductionOn x fun ⟨q, (c, t)⟩ => ?_
  refine ⟨c.obj 0, ?_⟩
  let v0 : stdSimplex ℝ (Fin (q.unop.len + 1)) :=
    stdSimplex.map (SimplexCategory.const ⦋0⦌ q.unop 0) pt0
  obtain ⟨γ⟩ := PathConnectedSpace.joined t v0
  let inc : C(stdSimplex ℝ (Fin (q.unop.len + 1)), nerveTop C) :=
    ⟨fun s => Quot.mk _ ⟨q, (c, s)⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))⟩
  have hend : Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ (c.obj 0), pt0)⟩ = inc v0 := by
    have hrel := Quot.sound (GeomRealRel.mk (Y := nerve C ⋙ TopCat.discrete)
      (SimplexCategory.const ⦋0⦌ q.unop 0).op c pt0)
    refine Eq.trans ?_ hrel
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (ComposableArrows.ext₀ rfl) rfl))
  exact ⟨(γ.map inc.continuous).cast rfl hend⟩

private lemma k0Map_comp {C D E : SymMonCat} (F : SymMonFunctor C D) (G : SymMonFunctor D E)
    (c : K0Obj C) : k0Map (F.comp G) c = k0Map G (k0Map F c) := by
  refine Quot.inductionOn c fun x => ?_
  refine congrArg (Quot.mk _) ?_
  refine Quot.inductionOn x fun ⟨q, (a, t)⟩ => ?_
  have hfun : sInvSMap (F.comp G) = sInvSMap F ⋙ sInvSMap G := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun u v h => ?_
    refine Quot.inductionOn h fun w => ?_
    have hleg : ∀ {p r : C.carrier} (k : w.1 ⊗ p ⟶ r),
        Functor.LaxMonoidal.μ (F.comp G).toFunctor w.1 p ≫ (F.comp G).toFunctor.map k =
          Functor.LaxMonoidal.μ G.toFunctor (F.toFunctor.obj w.1) (F.toFunctor.obj p) ≫
            G.toFunctor.map (Functor.LaxMonoidal.μ F.toFunctor w.1 p ≫ F.toFunctor.map k) := by
      intro p r k
      change (Functor.LaxMonoidal.μ G.toFunctor _ _ ≫ G.toFunctor.map _) ≫
        G.toFunctor.map (F.toFunctor.map k) = _
      rw [Category.assoc, ← G.toFunctor.map_comp]
    let p₁ : SInvSPreHom ((sInvSMap (F.comp G)).obj u) ((sInvSMap (F.comp G)).obj v) :=
      ⟨G.toFunctor.obj (F.toFunctor.obj w.1),
        Functor.LaxMonoidal.μ (F.comp G).toFunctor w.1 u.1 ≫
          G.toFunctor.map (F.toFunctor.map w.2.1),
        Functor.LaxMonoidal.μ (F.comp G).toFunctor w.1 u.2 ≫
          G.toFunctor.map (F.toFunctor.map w.2.2)⟩
    let p₂ : SInvSPreHom ((sInvSMap F ⋙ sInvSMap G).obj u)
        ((sInvSMap F ⋙ sInvSMap G).obj v) :=
      ⟨G.toFunctor.obj (F.toFunctor.obj w.1),
        Functor.LaxMonoidal.μ G.toFunctor (F.toFunctor.obj w.1) (F.toFunctor.obj u.1) ≫
          G.toFunctor.map (Functor.LaxMonoidal.μ F.toFunctor w.1 u.1 ≫ F.toFunctor.map w.2.1),
        Functor.LaxMonoidal.μ G.toFunctor (F.toFunctor.obj w.1) (F.toFunctor.obj u.2) ≫
          G.toFunctor.map (Functor.LaxMonoidal.μ F.toFunctor w.1 u.2 ≫ F.toFunctor.map w.2.2)⟩
    have hp : p₁ = p₂ := Sigma.ext rfl (heq_of_eq (Prod.ext (hleg w.2.1) (hleg w.2.2)))
    let rhs : (sInvSMap F ⋙ sInvSMap G).obj u ⟶ (sInvSMap F ⋙ sInvSMap G).obj v :=
      Quot.mk (SInvSRel _ _) p₂
    exact (congrArg (Quot.mk (SInvSRel _ _)) hp).trans
      ((Category.id_comp rhs).symm.trans (congrArg _ (Category.comp_id rhs).symm))
  change Quot.mk (GeomRealRel (nerve (SInvS E) ⋙ TopCat.discrete))
      ⟨q, (((sInvSMap (F.comp G)).mapComposableArrows _).obj a, t)⟩ =
    Quot.mk (GeomRealRel (nerve (SInvS E) ⋙ TopCat.discrete))
      ⟨q, (((sInvSMap F ⋙ sInvSMap G).mapComposableArrows _).obj a, t)⟩
  rw [hfun]

private lemma k0Map_d0_cons0 (d : ℕ) (c : K0Obj (xSymMon d)) :
    k0Map (xMap (SimplexCategory.δ (0 : Fin (d + 2))).op) (k0Map (cons0F d) c) = c := by
  refine Quot.inductionOn c fun x => ?_
  obtain ⟨a, ha⟩ := joined_vertex0 x
  have h1 : (Quot.mk (fun u v : KSpaceObj (xSymMon d) => Joined u v) x) =
      Quot.mk _ (Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ a, pt0)⟩) :=
    Quot.sound ha
  rw [h1]
  refine congrArg (Quot.mk _) ?_
  refine congrArg (Quot.mk _) ?_
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  refine ComposableArrows.ext₀ ?_
  exact Prod.ext (XObj.ext fun _ => rfl) (XObj.ext fun _ => rfl)

private lemma k0Map_v0_cons0 (d : ℕ) (c : K0Obj (xSymMon d)) :
    k0Map (xMap (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op) (k0Map (cons0F d) c) =
      Quot.mk _ (Quot.mk _ ⟨op ⦋0⦌,
        (ComposableArrows.mk₀ (XObj.zero 0, XObj.zero 0), pt0)⟩) := by
  refine Quot.inductionOn c fun x => ?_
  obtain ⟨a, ha⟩ := joined_vertex0 x
  have h1 : (Quot.mk (fun u v : KSpaceObj (xSymMon d) => Joined u v) x) =
      Quot.mk _ (Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ a, pt0)⟩) :=
    Quot.sound ha
  rw [h1]
  refine congrArg (Quot.mk _) ?_
  refine congrArg (Quot.mk _) ?_
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  refine ComposableArrows.ext₀ ?_
  exact Prod.ext (XObj.ext fun _ => rfl) (XObj.ext fun _ => rfl)

/-- Cone point `cons(u, (1 - u) • t)` in `stdSimplex ℝ (Fin (d + 2))`. -/
private noncomputable def simplexCone {d : ℕ} (u : I) (t : stdSimplex ℝ (Fin (d + 1))) :
    stdSimplex ℝ (Fin (d + 2)) :=
  ⟨Fin.cons (u : ℝ) (fun i => (1 - (u : ℝ)) * t.1 i),
    fun j => Fin.cases u.2.1 (fun i => mul_nonneg (sub_nonneg.mpr u.2.2) (t.2.1 i)) j,
    by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, t.2.2, mul_one]
      ring⟩

private lemma simplexCone_continuous (d : ℕ) :
    Continuous (fun p : I × stdSimplex ℝ (Fin (d + 1)) => simplexCone p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.cases ?_ ?_ j
  · exact continuous_subtype_val.comp continuous_fst
  · intro i
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

private lemma delta_apply_eq {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (SimplexCategory.δ i) j = i.succAbove j := rfl

private lemma const_apply_eq {n : ℕ} (i : Fin (n + 1)) (j : Fin 1) :
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) j = i := rfl

private lemma simplexCone_zero {d : ℕ} (t : stdSimplex ℝ (Fin (d + 1))) :
    simplexCone 0 t = stdSimplex.map (SimplexCategory.δ (0 : Fin (d + 2))) t := by
  refine Subtype.ext (funext fun j => ?_)
  rw [stdSimplex_map_apply]
  simp_rw [delta_apply_eq, Fin.succAbove_zero]
  refine Fin.cases ?_ ?_ j
  · simp [simplexCone]
  · intro i
    simp [simplexCone, Finset.sum_filter]

private lemma simplexCone_one {d : ℕ} (t : stdSimplex ℝ (Fin (d + 1))) :
    simplexCone 1 t =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0) pt0 := by
  refine Subtype.ext (funext fun j => ?_)
  rw [stdSimplex_map_apply]
  simp_rw [const_apply_eq]
  refine Fin.cases ?_ ?_ j
  · simp [simplexCone, pt0]
  · intro i
    have hne : (0 : Fin (d + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [simplexCone, hne]

private lemma simplexCone_shift {p q : SimplexCategory} (φ : p ⟶ q) (u : I)
    (t : stdSimplex ℝ (Fin (p.len + 1))) :
    stdSimplex.map (shiftSimplex φ) (simplexCone u t) =
      simplexCone u (stdSimplex.map φ t) := by
  refine Subtype.ext (funext fun j => ?_)
  rw [stdSimplex_map_apply]
  refine Fin.cases ?_ ?_ j
  · have hfilt : Finset.filter (fun k : Fin (p.len + 2) => shiftSimplex φ k = 0)
        Finset.univ = {0} := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [shiftSimplex_zero]
      · intro i; simp [shiftSimplex_succ]
    simp [hfilt, simplexCone]
  · intro i
    have h0 : shiftSimplex φ 0 ≠ i.succ := by
      rw [shiftSimplex_zero]; exact (Fin.succ_ne_zero i).symm
    have hrest : ∀ k : Fin (p.len + 1),
        (shiftSimplex φ k.succ = i.succ) ↔ (φ k = i) := by
      intro k; rw [shiftSimplex_succ]; exact Fin.succ_inj
    simp only [Finset.sum_filter, simplexCone, Fin.cons_succ]
    rw [Fin.sum_univ_succ, stdSimplex_map_apply, Finset.sum_filter]
    simp only [Fin.cons_succ, h0, ↓reduceIte, zero_add, hrest,
      Finset.mul_sum, mul_ite, mul_zero]

/-- Explicit contraction of `|d ↦ K_0(counterX_d)|` to `[(0, [(0, 0)], *)]`. -/
private lemma k0Realization_contractible :
    ContractibleSpace (K0Realization counterX) := by
  let base0 : K0Obj (xSymMon 0) :=
    Quot.mk _ (Quot.mk _ ⟨op ⦋0⦌,
      (ComposableArrows.mk₀ (XObj.zero 0, XObj.zero 0), pt0)⟩)
  let base : K0Realization counterX :=
    Quot.mk _ ⟨op ⦋0⦌, (base0, pt0)⟩
  let Fb := fun d : SimplexCategoryᵒᵖ =>
    (k0Simplicial counterX).obj d × stdSimplex ℝ (Fin (d.unop.len + 1))
  let S := Sigma Fb
  let raw : I × S → K0Realization counterX :=
    fun p => Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋p.2.1.unop.len + 1⦌,
      (k0Map (cons0F p.2.1.unop.len) p.2.2.1, simplexCone p.1 p.2.2.2)⟩
  have hraw_compat : ∀ (u : I) {p q : S},
      GeomRealRel (k0Simplicial counterX) p q → raw (u, p) = raw (u, q) := by
    intro u p q h
    cases h with
    | mk φ c t =>
      let c0 : K0Obj (xSymMon _) := c
      have hnat : k0Map (cons0F _) (k0Map (xMap φ) c0) =
          k0Map (xMap (shiftSimplex φ.unop).op) (k0Map (cons0F _) c0) := by
        rw [← k0Map_comp, cons0F_natural φ, k0Map_comp]
      have hstep1 :
          (Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (cons0F _) (k0Map (xMap φ) c0), simplexCone u t)⟩ :
              K0Realization counterX) =
          Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (xMap (shiftSimplex φ.unop).op) (k0Map (cons0F _) c0), simplexCone u t)⟩ :=
        congrArg (fun z : K0Obj (xSymMon _) =>
          (Quot.mk (GeomRealRel (k0Simplicial counterX))
            ⟨op ⦋_ + 1⦌, (z, simplexCone u t)⟩ : K0Realization counterX)) hnat
      have hstep2 :
          (Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (xMap (shiftSimplex φ.unop).op) (k0Map (cons0F _) c0), simplexCone u t)⟩ :
              K0Realization counterX) =
          Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (cons0F _) c0, stdSimplex.map (shiftSimplex φ.unop) (simplexCone u t))⟩ :=
        Quot.sound (GeomRealRel.mk (Y := k0Simplicial counterX)
          (shiftSimplex φ.unop).op (k0Map (cons0F _) c0) (simplexCone u t))
      have hstep3 :
          (Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (cons0F _) c0, stdSimplex.map (shiftSimplex φ.unop) (simplexCone u t))⟩ :
              K0Realization counterX) =
          Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋_ + 1⦌,
            (k0Map (cons0F _) c0, simplexCone u (stdSimplex.map φ.unop t))⟩ :=
        congrArg (fun s => (Quot.mk (GeomRealRel (k0Simplicial counterX))
          ⟨op ⦋_ + 1⦌, (k0Map (cons0F _) c0, s)⟩ : K0Realization counterX))
          (simplexCone_shift φ.unop u t)
      exact hstep1.trans (hstep2.trans hstep3)
  have hraw_cont : Continuous raw := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨u, ⟨d, c, t⟩⟩ hmem
    let slice : I × stdSimplex ℝ (Fin (d.unop.len + 1)) → K0Realization counterX :=
      fun p => Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋d.unop.len + 1⦌,
        (k0Map (cons0F d.unop.len) c, simplexCone p.1 p.2)⟩
    have hslice : Continuous slice :=
      continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
        continuous_const.prodMk (simplexCone_continuous d.unop.len)
    obtain ⟨U, V, hU, hV, huU, htV, hUV⟩ :=
      isOpen_prod_iff.mp (hs.preimage hslice) u t hmem
    let W : Set S := Sigma.mk (β := Fb) d '' ({c} ×ˢ V)
    refine ⟨U ×ˢ W, ?_, hU.prod ?_, ⟨huU, ⟨(c, t), ⟨rfl, htV⟩, rfl⟩⟩⟩
    · rintro ⟨u', ⟨d', c', t'⟩⟩ ⟨hu', ⟨⟨c'', t''⟩, ⟨hc'', ht''⟩, hEq⟩⟩
      cases hEq
      cases hc''
      exact hUV (show (u', t'') ∈ U ×ˢ V from ⟨hu', ht''⟩)
    · rw [isOpen_sigma_iff]
      intro d'
      by_cases hd : d' = d
      · subst hd
        have hreg : Sigma.mk (β := Fb) d' ⁻¹' W = {c} ×ˢ V := by
          ext ⟨c', t'⟩; simp [W]
        rw [hreg]
        have hco : IsOpen ({c} : Set ((k0Simplicial counterX).obj d')) := trivial
        exact hco.prod hV
      · have hreg : Sigma.mk (β := Fb) d' ⁻¹' W = ∅ := by
          ext ⟨c', t'⟩
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, W]
          rintro ⟨_, _, hEq⟩
          exact hd (congrArg Sigma.fst hEq).symm
        rw [hreg]; exact isOpen_empty
  let Hfun : I × K0Realization counterX → K0Realization counterX :=
    fun p => Quot.lift (fun q => raw (p.1, q)) (fun _ _ h => hraw_compat p.1 h) p.2
  have hH_cont : Continuous Hfun :=
    Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quot_mk hraw_cont
  exact contractible_of_homotopy base
    { toContinuousMap := ⟨Hfun, hH_cont⟩
      map_zero_left := fun x => Quot.inductionOn x fun ⟨d, (c, t)⟩ => by
        change Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋d.unop.len + 1⦌,
          (k0Map (cons0F d.unop.len) c, simplexCone 0 t)⟩ = _
        rw [simplexCone_zero t]
        refine (Quot.sound (GeomRealRel.mk (Y := k0Simplicial counterX)
          (SimplexCategory.δ (0 : Fin (d.unop.len + 2))).op
          (k0Map (cons0F d.unop.len) c) t)).symm.trans ?_
        exact congrArg (fun z : K0Obj (xSymMon d.unop.len) =>
          (Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨d, (z, t)⟩ : K0Realization counterX))
          (k0Map_d0_cons0 d.unop.len c)
      map_one_left := fun x => Quot.inductionOn x fun ⟨d, (c, t)⟩ => by
        change Quot.mk (GeomRealRel (k0Simplicial counterX)) ⟨op ⦋d.unop.len + 1⦌,
          (k0Map (cons0F d.unop.len) c, simplexCone 1 t)⟩ = base
        rw [simplexCone_one t]
        refine (Quot.sound (GeomRealRel.mk (Y := k0Simplicial counterX)
          (SimplexCategory.const ⦋0⦌ ⦋d.unop.len + 1⦌ 0).op
          (k0Map (cons0F d.unop.len) c) pt0)).symm.trans ?_
        exact congrArg (fun z : K0Obj (xSymMon 0) =>
          (Quot.mk (GeomRealRel (k0Simplicial counterX))
            ⟨op ⦋0⦌, (z, pt0)⟩ : K0Realization counterX))
          (k0Map_v0_cons0 d.unop.len c) }

/-! ### Winding map `K(counterX) → AddCircle 1` and nontriviality of `π₁(K(counterX))` -/

/-- Additive homomorphism `φ : Mor(S⁻¹S(X_d)) → ℤ` sending `[s, f, g]` to `f.val - g.val`. -/
private def phiHom {d : ℕ} {x y : SInvS (xSymMon d)} : (x ⟶ y) → ℤ :=
  Quot.lift (fun u => u.2.1.val - u.2.2.val) fun u v ⟨e, h₁, h₂⟩ => by
    have hv1 : e.hom.val + v.2.1.val = u.2.1.val := congrArg XHom.val h₁
    have hv2 : e.hom.val + v.2.2.val = u.2.2.val := congrArg XHom.val h₂
    omega

private lemma phiHom_id {d : ℕ} (x : SInvS (xSymMon d)) : phiHom (𝟙 x) = 0 := rfl

private lemma phiHom_comp {d : ℕ} {x y z : SInvS (xSymMon d)}
    (f : x ⟶ y) (g : y ⟶ z) : phiHom (f ≫ g) = phiHom f + phiHom g :=
  Quot.inductionOn f fun u => Quot.inductionOn g fun v => by
    change (0 + (u.2.1.val + v.2.1.val)) - (0 + (u.2.2.val + v.2.2.val)) =
      (u.2.1.val - u.2.2.val) + (v.2.1.val - v.2.2.val)
    omega

private lemma phiHom_xMap {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {x y : SInvS (xSymMon m.unop.len)} (f : x ⟶ y) :
    phiHom ((sInvSMap (xMap φ)).map f) = phiHom f :=
  Quot.inductionOn f fun u => by
    change (0 + u.2.1.val) - (0 + u.2.2.val) = u.2.1.val - u.2.2.val
    omega

private lemma real_eq_addCircle_of_sub_int {r s : ℝ} {k : ℤ} (h : r - s = (k : ℝ)) :
    (r : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  change -r + s ∈ AddSubgroup.zmultiples (1 : ℝ)
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

/-- Levelwise winding map `K(counterX_d) → AddCircle 1`. -/
private noncomputable def levelWind (d : ℕ) :
    C(KSpaceObj (xSymMon d), AddCircle (1 : ℝ)) where
  toFun := Quot.lift
    (fun p =>
      ((∑ j : Fin (p.1.unop.len + 1),
          p.2.2.1 j * (phiHom (p.2.1.map (homOfLE (Fin.zero_le j))) : ℝ) : ℝ) :
        AddCircle (1 : ℝ)))
    fun _ _ h => by
      cases h with
      | mk ψ c t =>
        let s : Fin (_ + 1) → ℤ := fun j => phiHom (c.map (homOfLE (Fin.zero_le j)))
        have hcomp_s : ∀ k : Fin (_ + 1),
            phiHom (((nerve (SInvS (xSymMon d))).map ψ c).map (homOfLE (Fin.zero_le k))) =
              s (ψ.unop k) - s (ψ.unop 0) := by
          intro k
          have hm : (homOfLE (Fin.zero_le (ψ.unop 0))) ≫
              (homOfLE (ψ.unop.toOrderHom.monotone (Fin.zero_le k))) =
              homOfLE (Fin.zero_le (ψ.unop k)) := rfl
          have hc : phiHom (c.map (homOfLE (Fin.zero_le (ψ.unop 0)))) +
              phiHom (c.map (homOfLE (ψ.unop.toOrderHom.monotone (Fin.zero_le k)))) =
              phiHom (c.map (homOfLE (Fin.zero_le (ψ.unop k)))) := by
            rw [← phiHom_comp, ← c.map_comp, hm]
          change phiHom (c.map (homOfLE (ψ.unop.toOrderHom.monotone (Fin.zero_le k)))) =
            phiHom (c.map (homOfLE (Fin.zero_le (ψ.unop k)))) -
            phiHom (c.map (homOfLE (Fin.zero_le (ψ.unop 0))))
          omega
        refine real_eq_addCircle_of_sub_int (k := -s (ψ.unop 0)) ?_
        have hsum1 : (∑ k, t.1 k *
            (phiHom (((nerve (SInvS (xSymMon d))).map ψ c).map
              (homOfLE (Fin.zero_le k))) : ℝ)) =
            (∑ k, t.1 k * (s (ψ.unop k) : ℝ)) - (s (ψ.unop 0) : ℝ) := by
          have hterm : ∀ k, t.1 k *
              (phiHom (((nerve (SInvS (xSymMon d))).map ψ c).map
                (homOfLE (Fin.zero_le k))) : ℝ) =
              t.1 k * (s (ψ.unop k) : ℝ) - t.1 k * (s (ψ.unop 0) : ℝ) := by
            intro k; rw [hcomp_s k, Int.cast_sub, mul_sub]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, t.2.2, one_mul]
        have hsum2 : (∑ j, (stdSimplex.map ψ.unop t).1 j * (s j : ℝ)) =
            ∑ k, t.1 k * (s (ψ.unop k) : ℝ) := by
          have hstep : ∀ j, (stdSimplex.map ψ.unop t).1 j * (s j : ℝ) =
              ∑ k ∈ Finset.univ.filter (fun k => ψ.unop k = j),
                t.1 k * (s (ψ.unop k) : ℝ) := by
            intro j
            rw [stdSimplex_map_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [(Finset.mem_filter.mp hk).2]
          simp_rw [hstep]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        dsimp only
        change (∑ k, t.1 k *
            (phiHom (((nerve (SInvS (xSymMon d))).map ψ c).map
              (homOfLE (Fin.zero_le k))) : ℝ)) -
          (∑ j, (stdSimplex.map ψ.unop t).1 j * (s j : ℝ)) = (-s (ψ.unop 0) : ℤ)
        rw [hsum1, hsum2, Int.cast_neg]
        ring
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun q => ?_)
    refine QuotientAddGroup.continuous_mk.comp ?_
    change Continuous (fun p : (nerve (SInvS (xSymMon d)) ⋙ TopCat.discrete).obj q ×
        stdSimplex ℝ (Fin (q.unop.len + 1)) =>
      ∑ j : Fin (q.unop.len + 1), p.2.1 j * (phiHom (p.1.map (homOfLE (Fin.zero_le j))) : ℝ))
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    have h1 : Continuous
        (fun p : (nerve (SInvS (xSymMon d)) ⋙ TopCat.discrete).obj q ×
          stdSimplex ℝ (Fin (q.unop.len + 1)) => p.2.1 j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    have hd : Continuous
        (fun c : (nerve (SInvS (xSymMon d)) ⋙ TopCat.discrete).obj q =>
          (phiHom (c.map (homOfLE (Fin.zero_le j))) : ℝ)) :=
      continuous_def.mpr fun _ _ => trivial
    exact h1.mul (hd.comp continuous_fst)

private lemma levelWind_natural {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (x : KSpaceObj (xSymMon m.unop.len)) :
    levelWind n.unop.len (kSpaceMap (xMap φ) x) = levelWind m.unop.len x := by
  refine Quot.inductionOn x fun ⟨q, (c, t)⟩ => ?_
  dsimp [levelWind, kSpaceMap, geomRealMap]
  refine congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun z : ℤ => t.1 j * (z : ℝ))
    (phiHom_xMap φ (c.map (homOfLE (Fin.zero_le j))))

/-- Total winding map `K(counterX) → AddCircle 1`. -/
private noncomputable def totalWind : C(KSpace counterX, AddCircle (1 : ℝ)) where
  toFun := Quot.lift (fun p => levelWind p.1.unop.len p.2.1) fun _ _ h => by
    cases h with
    | mk φ x _ => exact levelWind_natural φ x
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun d =>
    (levelWind d.unop.len).continuous.comp continuous_fst

/-- The standard winding-number-1 loop `u ↦ (u : AddCircle 1)` is not null-homotopic. -/
private lemma unitLoop_not_nullhomotopic :
    let γ₀ : C(I, AddCircle (1 : ℝ)) := ⟨fun u => ((u : ℝ) : AddCircle (1 : ℝ)),
      QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
    let γ₁ : C(I, AddCircle (1 : ℝ)) := ContinuousMap.const I (0 : AddCircle (1 : ℝ))
    ¬ Nonempty (γ₀.HomotopyRel γ₁ {0, 1}) := by
  intro γ₀ γ₁ ⟨H⟩
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let row : I → C(I, AddCircle (1 : ℝ)) := fun t =>
    ⟨fun s => H (t, s), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hγ_start : ∀ t : I, row t 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := fun t => by
    have := H.eq_fst t (Set.mem_insert 0 {1})
    simpa [row, γ₀] using this
  let Γ : I → C(I, ℝ) := fun t => hcov.liftPath (row t) 0 (hγ_start t)
  have hΓ_lifts : ∀ t s : I, ((Γ t s : ℝ) : AddCircle (1 : ℝ)) = H (t, s) := fun t s =>
    congrFun (hcov.liftPath_lifts (row t) 0 (hγ_start t)) s
  have hΓ_0 : ∀ t : I, Γ t 0 = Γ 0 0 := fun t => by
    rw [hcov.liftPath_zero, hcov.liftPath_zero]
  have hmono : Γ 1 1 = Γ 0 1 :=
    hcov.isLocalHomeomorph.monodromy_theorem hcov.isSeparatedMap H Γ hΓ_lifts hΓ_0 1
  have hΓ0 : (⟨fun s => (s : ℝ), continuous_subtype_val⟩ : C(I, ℝ)) = Γ 0 :=
    (hcov.eq_liftPath_iff' (γ := row 0) (e := (0 : ℝ)) (γ_0 := hγ_start 0)).mpr
      ⟨funext fun s => by simp [row, γ₀], rfl⟩
  have hΓ1 : ContinuousMap.const I (0 : ℝ) = Γ 1 :=
    (hcov.eq_liftPath_iff' (γ := row 1) (e := (0 : ℝ)) (γ_0 := hγ_start 1)).mpr
      ⟨funext fun s => by simp [row, γ₁], rfl⟩
  have h01 : (0 : ℝ) = 1 := by
    calc
      (0 : ℝ) = Γ 1 1 := by rw [← hΓ1]; rfl
      _ = Γ 0 1 := hmono
      _ = 1 := by rw [← hΓ0]; rfl
  exact zero_ne_one h01

/-- Explicit nontrivial loop in `K(counterX)` based at `x₀ = [(0, [(0, mk₀(1, 1), *)], *)]`. -/
private def baseObj0 : SInvS (xSymMon 0) :=
  (XObj.one 0, XObj.one 0)

private noncomputable def basePt : KSpace counterX :=
  Quot.mk _ ⟨op ⦋0⦌,
    (Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ baseObj0, pt0)⟩, pt0)⟩

private def loopMor1 : baseObj0 ⟶ baseObj0 :=
  Quot.mk _ ⟨XObj.zero 0,
    ⟨XObj.ext fun _ => rfl, 1, fun ⟨_, hi⟩ => absurd hi Nat.one_ne_zero⟩,
    ⟨XObj.ext fun _ => rfl, 0, fun _ => rfl⟩⟩

private noncomputable def segSimplex (u : I) : stdSimplex ℝ (Fin 2) :=
  ⟨Fin.cons (1 - (u : ℝ)) (fun _ => (u : ℝ)),
    fun j => Fin.cases (sub_nonneg.mpr u.2.2) (fun _ => u.2.1) j,
    by rw [Fin.sum_univ_two]; simp⟩

private lemma segSimplex_zero :
    segSimplex 0 = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) pt0 := by
  refine Subtype.ext (funext fun j => ?_)
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_one]
  fin_cases j
  · split_ifs with h
    · simp [segSimplex, pt0]
    · exact absurd (show (SimplexCategory.δ (1 : Fin 2)) 0 = 0 from rfl) h
  · split_ifs with h
    · exact absurd h (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)
    · simp [segSimplex]

private lemma segSimplex_one :
    segSimplex 1 = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) pt0 := by
  refine Subtype.ext (funext fun j => ?_)
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_one]
  fin_cases j
  · split_ifs with h
    · exact absurd h (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)
    · simp [segSimplex]
  · split_ifs with h
    · simp [segSimplex, pt0]
    · exact absurd (show (SimplexCategory.δ (0 : Fin 2)) 0 = 1 from rfl) h

private noncomputable def loopInK0 (u : I) : KSpaceObj (xSymMon 0) :=
  Quot.mk _ ⟨op ⦋1⦌, (ComposableArrows.mk₁ loopMor1, segSimplex u)⟩

private lemma loopInK0_continuous : Continuous loopInK0 := by
  refine continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
    continuous_const.prodMk <| Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.cases ?_ ?_ j
  · exact continuous_const.sub continuous_subtype_val
  · intro _; exact continuous_subtype_val

private lemma loopInK0_zero :
    loopInK0 0 = Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ baseObj0, pt0)⟩ := by
  dsimp [loopInK0]
  rw [segSimplex_zero]
  refine (Quot.sound (GeomRealRel.mk (Y := nerve (SInvS (xSymMon 0)) ⋙ TopCat.discrete)
    (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ loopMor1) pt0)).symm.trans ?_
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (ComposableArrows.ext₀ rfl) rfl))

private lemma loopInK0_one :
    loopInK0 1 = Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ baseObj0, pt0)⟩ := by
  dsimp [loopInK0]
  rw [segSimplex_one]
  refine (Quot.sound (GeomRealRel.mk (Y := nerve (SInvS (xSymMon 0)) ⋙ TopCat.discrete)
    (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ loopMor1) pt0)).symm.trans ?_
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (ComposableArrows.ext₀ rfl) rfl))

private noncomputable def nontrivialGenLoop : GenLoop (Fin 1) (KSpace counterX) basePt :=
  ⟨⟨fun t => Quot.mk _ ⟨op ⦋0⦌, (loopInK0 (t 0), pt0)⟩,
      continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
        (loopInK0_continuous.comp (continuous_apply 0)).prodMk continuous_const⟩,
    fun t ht => by
      rcases ht with ⟨i, hi⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hloop : loopInK0 (t 0) =
          Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ baseObj0, pt0)⟩ := by
        rcases hi with h0 | h1
        · rw [h0]; exact loopInK0_zero
        · rw [h1]; exact loopInK0_one
      exact congrArg (fun x : KSpaceObj (xSymMon 0) =>
        (Quot.mk (GeomRealRel (kSpaceSimplicial counterX))
          ⟨op ⦋0⦌, (x, pt0)⟩ : KSpace counterX)) hloop⟩

private lemma totalWind_nontrivialGenLoop (u : I) :
    totalWind (nontrivialGenLoop (fun _ => u)) = ((u : ℝ) : AddCircle (1 : ℝ)) := by
  change levelWind 0 (loopInK0 u) = ((u : ℝ) : AddCircle (1 : ℝ))
  refine congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) ?_
  change (∑ j : Fin 2, (segSimplex u).1 j *
      (phiHom ((ComposableArrows.mk₁ loopMor1).map (homOfLE (Fin.zero_le j))) : ℝ)) =
      (u : ℝ)
  rw [Fin.sum_univ_two]
  have h0 : phiHom ((ComposableArrows.mk₁ loopMor1).map (homOfLE (Fin.zero_le (0 : Fin 2)))) =
      0 := phiHom_id baseObj0
  have h1 : phiHom ((ComposableArrows.mk₁ loopMor1).map (homOfLE (Fin.zero_le (1 : Fin 2)))) =
      1 := rfl
  rw [h0, h1]
  simp [segSimplex]

private lemma nontrivial_pi1_counterX :
    (⟦nontrivialGenLoop⟧ : HomotopyGroup (Fin 1) (KSpace counterX) basePt) ≠
      ⟦GenLoop.const⟧ := by
  intro heq
  obtain ⟨H⟩ := Quotient.exact heq
  let emb : C(I, Fin 1 → I) := ⟨fun u _ => u, continuous_pi fun _ => continuous_id⟩
  refine unitLoop_not_nullhomotopic ⟨{
    toContinuousMap := totalWind.comp (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap emb))
    map_zero_left := fun u => by
      change totalWind (H.toFun (0, fun _ => u)) = ((u : ℝ) : AddCircle (1 : ℝ))
      rw [H.map_zero_left]
      exact totalWind_nontrivialGenLoop u
    map_one_left := fun u => by
      change totalWind (H.toFun (1, fun _ => u)) = 0
      rw [H.map_one_left]
      change levelWind 0 (Quot.mk _ ⟨op ⦋0⦌, (ComposableArrows.mk₀ baseObj0, pt0)⟩) = 0
      refine congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) ?_
      change (∑ j : Fin 1, pt0.1 j *
        (phiHom ((ComposableArrows.mk₀ baseObj0).map (homOfLE (Fin.zero_le j))) : ℝ)) = 0
      rw [Fin.sum_univ_one]
      have h0 : phiHom ((ComposableArrows.mk₀ baseObj0).map
          (homOfLE (Fin.zero_le (0 : Fin 1)))) = 0 := phiHom_id baseObj0
      rw [h0]; simp
    prop' := fun t u hu => by
      have hmem : emb u ∈ Cube.boundary (Fin 1) := ⟨0, by simpa [emb] using hu⟩
      have hH : H.toFun (t, emb u) = nontrivialGenLoop (emb u) := H.prop' t (emb u) hmem
      have heq' : totalWind (H.toFun (t, emb u)) = ((u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hH]
        exact totalWind_nontrivialGenLoop u
      exact heq' }⟩

end OMA.Mo106451Proof

/-- Disproof of MathOverflow 106451. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106451.main) := by
  intro hmain
  obtain ⟨f, _, hpi⟩ := hmain
    OMA.Mo106451Proof.counterX
    OMA.Mo106451Proof.unitA
    OMA.Mo106451Proof.inclF
    OMA.Mo106451Proof.counterX_isQuillenGroupoid
    OMA.Mo106451Proof.inclF_full
    OMA.Mo106451Proof.unitA_contractible
    OMA.Mo106451Proof.inclF_cofinal
  have hinj := (hpi 0 OMA.Mo106451Proof.basePt).1
  have hsc : SimplyConnectedSpace (OMA.S_mo_106451.K0Realization OMA.Mo106451Proof.counterX) :=
    @SimplyConnectedSpace.ofContractible _ _ OMA.Mo106451Proof.k0Realization_contractible
  have hsub : Subsingleton (HomotopyGroup (Fin 1)
      (OMA.S_mo_106451.K0Realization OMA.Mo106451Proof.counterX)
      (f OMA.Mo106451Proof.basePt)) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup).toEquiv.subsingleton
  have heq :
      OMA.S_mo_106451.homotopyGroupMap f 0 OMA.Mo106451Proof.basePt
        ⟦OMA.Mo106451Proof.nontrivialGenLoop⟧ =
      OMA.S_mo_106451.homotopyGroupMap f 0 OMA.Mo106451Proof.basePt
        ⟦GenLoop.const⟧ :=
    Subsingleton.elim _ _
  exact OMA.Mo106451Proof.nontrivial_pi1_counterX (hinj heq)
