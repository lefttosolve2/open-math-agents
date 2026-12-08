import OMAStatements.S_mo_316866
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Pairing
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.Data.Prod.Lex

namespace Mo316866Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial SSet OMA.S_mo_316866

universe u

-- Section 1: Identification of the vertex inclusion `e : E^0 ↪ E^1` with `S₀.ι : {x₀} ↪ coherentIso`

private def vertexSub : (coherentIso.{u}).Subcomplex :=
  Subcomplex.ofSimplex coherentIso.x₀

private def liftToCoherentIso {K : SSet.{u}} (φ : K _⦋0⦌ → Bool) : K ⟶ coherentIso.{u} where
  app m := TypeCat.ofHom fun s =>
    { obj := fun i => Codiscrete.mk (ULift.up (φ (K.map (SimplexCategory.const ⦋0⦌ m.unop i).op s)))
      map := fun _ => PUnit.unit }
  naturality {_ _} f := by
    ext s i
    have hcomp : SimplexCategory.const ⦋0⦌ _ i ≫ f.unop =
        SimplexCategory.const ⦋0⦌ _ (f.unop.toOrderHom i) := by
      ext j; rfl
    change φ (K.map (SimplexCategory.const ⦋0⦌ _ i).op (K.map f s)) =
      φ (K.map (SimplexCategory.const ⦋0⦌ _ (f.unop.toOrderHom i)).op s)
    rw [← CategoryTheory.Functor.map_comp_apply,
      show f ≫ (SimplexCategory.const ⦋0⦌ _ i).op =
        (SimplexCategory.const ⦋0⦌ _ i ≫ f.unop).op from rfl, hcomp]

private lemma liftToCoherentIso_app_zero {K : SSet.{u}} (φ : K _⦋0⦌ → Bool) (s : K _⦋0⦌) :
    (((liftToCoherentIso φ).app (op ⦋0⦌) s).obj 0).as.down = φ s := by
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext j; fin_cases j; rfl
  change φ (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s) = φ s
  rw [hid, op_id, CategoryTheory.Functor.map_id]
  rfl

private lemma hom_coherentIso_ext {K : SSet.{u}} {f g : K ⟶ coherentIso.{u}}
    (h0 : ∀ s : K _⦋0⦌, ((f.app (op ⦋0⦌) s).obj 0).as.down =
      ((g.app (op ⦋0⦌) s).obj 0).as.down) :
    f = g := by
  ext m : 2
  ext s i
  let c : ⦋0⦌ ⟶ m.unop := SimplexCategory.const ⦋0⦌ m.unop i
  have hf : ((f.app (op ⦋0⦌) (K.map c.op s)).obj 0).as.down = ((f.app m s).obj i).as.down :=
    congrArg (fun z : coherentIso.{u} _⦋0⦌ => (z.obj 0).as.down)
      (ConcreteCategory.congr_hom (f.naturality c.op) s)
  have hg : ((g.app (op ⦋0⦌) (K.map c.op s)).obj 0).as.down = ((g.app m s).obj i).as.down :=
    congrArg (fun z : coherentIso.{u} _⦋0⦌ => (z.obj 0).as.down)
      (ConcreteCategory.congr_hom (g.naturality c.op) s)
  exact hf.symm.trans ((h0 (K.map c.op s)).trans hg)

private def boolToDelta1 (b : Bool) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (if b then 1 else 0))

private def delta1ToBool (s : (Δ[1] : SSet.{u}) _⦋0⦌) : Bool :=
  if (stdSimplex.objEquiv s).toOrderHom 0 = (1 : Fin 2) then true else false

private lemma delta1ToBool_boolToDelta1 (b : Bool) :
    delta1ToBool.{u} (boolToDelta1.{u} b) = b := by
  cases b <;> simp [delta1ToBool, boolToDelta1]

private lemma boolToDelta1_delta1ToBool (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
    boolToDelta1.{u} (delta1ToBool.{u} s) = s := by
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  have h : (stdSimplex.objEquiv s).toOrderHom 0 = 0 ∨
      (stdSimplex.objEquiv s).toOrderHom 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨(stdSimplex.objEquiv s).toOrderHom 0, rfl⟩ with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  rcases h with h0 | h1
  · simp [boolToDelta1, delta1ToBool, h0]
  · simp [boolToDelta1, delta1ToBool, h1]

private def obj0Trunc : SimplexCategory.Truncated 0 := ⟨⦋0⦌, le_rfl⟩

private lemma trunc0_eq_obj0 (a : SimplexCategory.Truncated 0) : a = obj0Trunc := by
  rcases a with ⟨m, hm⟩
  have hlen : m.len = 0 := Nat.le_zero.mp hm
  have hm0 : m = ⦋0⦌ := SimplexCategory.rec (motive := fun z => z.len = 0 → z = ⦋0⦌)
    (fun k hk => by subst hk; rfl) m hlen
  subst hm0
  rfl

private lemma trunc0_hom_eq_id (f : obj0Trunc ⟶ obj0Trunc) : f = 𝟙 obj0Trunc := by
  ext i
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

private lemma trunc0_natTrans_ext {F G : SSet.Truncated.{u} 0} {α β : F ⟶ G}
    (h : ∀ x : F.obj (op obj0Trunc), α.app (op obj0Trunc) x = β.app (op obj0Trunc) x) :
    α = β := by
  ext a : 2
  have ha : a = op obj0Trunc := congrArg op (trunc0_eq_obj0 a.unop)
  subst ha
  ext x
  exact h x

private def truncFromCoherentIso :
    (SSet.truncation.{u} 0).obj coherentIso.{u} ⟶ (SSet.truncation.{u} 0).obj Δ[1] where
  app a := TypeCat.ofHom fun x =>
    (stdSimplex.objEquiv (n := ⦋1⦌) (m := op a.unop.1)).symm
      (SimplexCategory.const a.unop.1 ⦋1⦌
        (if (x.obj ⟨0, Nat.zero_lt_succ _⟩).as.down then 1 else 0))
  naturality {a b} f := by
    have ha : a = op obj0Trunc := congrArg op (trunc0_eq_obj0 a.unop)
    have hb : b = op obj0Trunc := congrArg op (trunc0_eq_obj0 b.unop)
    subst ha hb
    have hfo : f = 𝟙 (op obj0Trunc) := by
      rw [show f = (f.unop).op from rfl, trunc0_hom_eq_id f.unop, op_id]
    rw [hfo, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl

private noncomputable def coherentIsoToE1 : coherentIso.{u} ⟶ (SSet.cosk.{u} 0).obj Δ[1] :=
  ((SSet.coskAdj.{u} 0).homEquiv coherentIso.{u} ((SSet.truncation.{u} 0).obj Δ[1]))
    truncFromCoherentIso.{u}

private noncomputable def e1ToCoherentIso : (SSet.cosk.{u} 0).obj Δ[1] ⟶ coherentIso.{u} :=
  let counit1 : (SSet.truncation.{u} 0).obj ((SSet.cosk.{u} 0).obj Δ[1]) ⟶
      (SSet.truncation.{u} 0).obj Δ[1] :=
    (SSet.coskAdj.{u} 0).counit.app ((SSet.truncation.{u} 0).obj Δ[1])
  liftToCoherentIso fun s => delta1ToBool.{u} (counit1.app (op obj0Trunc) s)

private noncomputable def coherentIsoEquivE1 :
    coherentIso.{u} ≅ (SSet.cosk.{u} 0).obj Δ[1] where
  hom := coherentIsoToE1.{u}
  inv := e1ToCoherentIso.{u}
  hom_inv_id := by
    apply hom_coherentIso_ext
    intro s
    have hnat : ((SSet.truncation.{u} 0).map coherentIsoToE1.{u} ≫
        (SSet.coskAdj.{u} 0).counit.app ((SSet.truncation.{u} 0).obj Δ[1])) =
        truncFromCoherentIso.{u} :=
      ((SSet.coskAdj.{u} 0).homEquiv_counit (g := coherentIsoToE1.{u})).symm.trans
        (Equiv.symm_apply_apply ((SSet.coskAdj.{u} 0).homEquiv coherentIso.{u}
          ((SSet.truncation.{u} 0).obj Δ[1])) truncFromCoherentIso.{u})
    have happ : (((SSet.coskAdj.{u} 0).counit.app ((SSet.truncation.{u} 0).obj Δ[1])).app
        (op obj0Trunc) (coherentIsoToE1.{u}.app (op ⦋0⦌) s)) =
        truncFromCoherentIso.{u}.app (op obj0Trunc) s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op obj0Trunc)) s
    change (((e1ToCoherentIso.{u}.app (op ⦋0⦌)) (coherentIsoToE1.{u}.app (op ⦋0⦌) s)).obj
      0).as.down = (s.obj 0).as.down
    rw [e1ToCoherentIso, liftToCoherentIso_app_zero, happ]
    exact delta1ToBool_boolToDelta1 ((s.obj 0).as.down)
  inv_hom_id := by
    apply ((SSet.coskAdj.{u} 0).homEquiv ((SSet.cosk.{u} 0).obj Δ[1])
      ((SSet.truncation.{u} 0).obj Δ[1])).symm.injective
    apply trunc0_natTrans_ext
    intro s
    have hL : (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        (e1ToCoherentIso.{u} ≫ coherentIsoToE1.{u})) =
        (SSet.truncation.{u} 0).map e1ToCoherentIso.{u} ≫ truncFromCoherentIso.{u} :=
      (Adjunction.homEquiv_naturality_left_symm (SSet.coskAdj.{u} 0) e1ToCoherentIso.{u}
        coherentIsoToE1.{u}).trans
        (congrArg ((SSet.truncation.{u} 0).map e1ToCoherentIso.{u} ≫ ·)
          (Equiv.symm_apply_apply ((SSet.coskAdj.{u} 0).homEquiv coherentIso.{u}
            ((SSet.truncation.{u} 0).obj Δ[1])) truncFromCoherentIso.{u}))
    have hR : (((SSet.coskAdj.{u} 0).homEquiv _ _).symm (𝟙 ((SSet.cosk.{u} 0).obj Δ[1]))) =
        (SSet.coskAdj.{u} 0).counit.app ((SSet.truncation.{u} 0).obj Δ[1]) := by
      rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hL, hR]
    let φ1 : ((SSet.cosk.{u} 0).obj Δ[1]) _⦋0⦌ → Bool := fun z =>
      delta1ToBool.{u}
        (((SSet.coskAdj.{u} 0).counit.app ((SSet.truncation.{u} 0).obj Δ[1])).app (op obj0Trunc) z)
    have heq : (((SSet.truncation.{u} 0).map e1ToCoherentIso.{u} ≫ truncFromCoherentIso.{u}).app
        (op obj0Trunc)) s =
        boolToDelta1.{u} ((((liftToCoherentIso φ1).app (op ⦋0⦌) s).obj 0).as.down) := rfl
    rw [heq]
    exact (congrArg boolToDelta1.{u} (liftToCoherentIso_app_zero φ1 s)).trans
      (boolToDelta1_delta1ToBool _)

private lemma mem_vertexSub_iff {d : ℕ} (s : coherentIso.{u} _⦋d⦌) :
    s ∈ vertexSub.{u}.obj (op ⦋d⦌) ↔ ∀ i : Fin (d + 1), (s.obj i).as.down = false := by
  simp only [vertexSub, Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, rfl⟩ i
    rfl
  · intro hf
    refine ⟨SimplexCategory.const ⦋d⦌ ⦋0⦌ 0, ?_⟩
    apply Codiscrete.equivFun.injective
    funext i
    apply ULift.ext
    exact (hf i).symm

private noncomputable def isTerminalVertexSub : IsTerminal (vertexSub.{u} : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun K =>
      { app := fun m => TypeCat.ofHom fun _ =>
          ⟨{ obj := fun _ => Codiscrete.mk (ULift.up false), map := fun _ => PUnit.unit },
            by
              obtain ⟨d, hd⟩ : ∃ d, m.unop = ⦋d⦌ :=
                ⟨m.unop.len, SimplexCategory.rec (fun _ => rfl) m.unop⟩
              have hm : m = op ⦋d⦌ := congrArg op hd
              subst hm
              exact (mem_vertexSub_iff _).mpr fun _ => rfl⟩
        naturality := fun _ _ _ => by
          ext _
          rfl })
    (fun K f => by
      ext m : 2
      ext s
      apply Subtype.ext
      obtain ⟨d, hd⟩ : ∃ d, m.unop = ⦋d⦌ :=
        ⟨m.unop.len, SimplexCategory.rec (fun _ => rfl) m.unop⟩
      have hm : m = op ⦋d⦌ := congrArg op hd
      subst hm
      have hmem := (mem_vertexSub_iff (f.app (op ⦋d⦌) s).1).mp (f.app (op ⦋d⦌) s).2
      apply Codiscrete.equivFun.injective
      funext i
      exact ULift.ext _ _ (hmem i))

private noncomputable def isTerminalE0 : IsTerminal ((SSet.cosk.{u} 0).obj Δ[0]) :=
  IsTerminal.ofUniqueHom
    (fun K => ((SSet.coskAdj.{u} 0).homEquiv K ((SSet.truncation.{u} 0).obj Δ[0]))
      { app := fun a => TypeCat.ofHom fun _ =>
          (stdSimplex.objEquiv (n := ⦋0⦌) (m := op a.unop.1)).symm
            (SimplexCategory.const a.unop.1 ⦋0⦌ 0)
        naturality := fun _ _ _ => by
          ext _
          apply stdSimplex.objEquiv.injective
          ext i
          exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _) })
    (fun K f => by
      apply ((SSet.coskAdj.{u} 0).homEquiv K ((SSet.truncation.{u} 0).obj Δ[0])).symm.injective
      apply trunc0_natTrans_ext
      intro _
      apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _))

private noncomputable def vertexArrowIso :
    Arrow.mk vertexSub.{u}.ι ≅ Arrow.mk vertexInclusion.{u} :=
  Arrow.isoMk (isTerminalVertexSub.{u}.uniqueUpToIso isTerminalE0.{u}) coherentIsoEquivE1.{u} <| by
    apply ((SSet.coskAdj.{u} 0).homEquiv (vertexSub.{u} : SSet.{u})
      ((SSet.truncation.{u} 0).obj Δ[1])).symm.injective
    apply trunc0_natTrans_ext
    intro s
    have hL : (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        (vertexSub.{u}.ι ≫ coherentIsoToE1.{u})) =
        (SSet.truncation.{u} 0).map vertexSub.{u}.ι ≫ truncFromCoherentIso.{u} :=
      (Adjunction.homEquiv_naturality_left_symm (SSet.coskAdj.{u} 0) vertexSub.{u}.ι
        coherentIsoToE1.{u}).trans
        (congrArg ((SSet.truncation.{u} 0).map vertexSub.{u}.ι ≫ ·)
          (Equiv.symm_apply_apply ((SSet.coskAdj.{u} 0).homEquiv coherentIso.{u}
            ((SSet.truncation.{u} 0).obj Δ[1])) truncFromCoherentIso.{u}))
    have hR : (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        ((isTerminalVertexSub.{u}.uniqueUpToIso isTerminalE0.{u}).hom ≫ vertexInclusion.{u})) =
        (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
          (isTerminalVertexSub.{u}.uniqueUpToIso isTerminalE0.{u}).hom) ≫
          (SSet.truncation.{u} 0).map (SSet.stdSimplex.δ (1 : Fin 2)) := by
      dsimp only [vertexInclusion, SSet.cosk, SimplicialObject.cosk, Functor.comp_map]
      rw [Adjunction.homEquiv_naturality_right_symm]
    change (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        ((isTerminalVertexSub.{u}.uniqueUpToIso isTerminalE0.{u}).hom ≫ vertexInclusion.{u})).app
        (op obj0Trunc) s =
      (((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        (vertexSub.{u}.ι ≫ coherentIsoToE1.{u})).app (op obj0Trunc) s
    rw [hL, hR]
    have hs : (s.1.obj 0).as.down = false := (mem_vertexSub_iff s.1).mp s.2 0
    have hRHS : (((SSet.truncation.{u} 0).map vertexSub.{u}.ι ≫ truncFromCoherentIso.{u}).app
        (op obj0Trunc)) s = boolToDelta1.{u} false := by
      change boolToDelta1.{u} ((s.1.obj 0).as.down) = boolToDelta1.{u} false
      rw [hs]
    rw [hRHS]
    let z : (Δ[0] : SSet.{u}) _⦋0⦌ :=
      ((((SSet.coskAdj.{u} 0).homEquiv _ _).symm
        (isTerminalVertexSub.{u}.uniqueUpToIso isTerminalE0.{u}).hom).app (op obj0Trunc)) s
    change (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) z = boolToDelta1.{u} false
    apply stdSimplex.objEquiv.injective
    ext i
    have h0 : ∀ x : Fin 1, ((SimplexCategory.δ (1 : Fin 2)).toOrderHom x).1 = 0 := fun x => by
      fin_cases x; rfl
    exact h0 ((stdSimplex.objEquiv z).toOrderHom i)

private noncomputable def cornerArrowIso (n : ℕ) :
    Arrow.mk (vertexSub.{u}.unionProd (SSet.boundary.{u} n)).ι ≅
      Arrow.mk vertexInclusion.{u} □ Arrow.mk (SSet.boundary.{u} n).ι :=
  (Subcomplex.unionProd.ιIso vertexSub.{u} (SSet.boundary.{u} n)) ≪≫
    ((Arrow.pushoutProduct.mapIso vertexArrowIso.{u}).app (Arrow.mk (SSet.boundary.{u} n).ι))

-- Section 2: Explicit combinatorial description of simplices of `coherentIso ⊗ Δ[n]`

private abbrev prodSet (n : ℕ) : SSet.{u} :=
  coherentIso.{u} ⊗ (Δ[n] : SSet.{u})

private abbrev cornerSub (n : ℕ) : (prodSet.{u} n).Subcomplex :=
  vertexSub.{u}.unionProd (SSet.boundary.{u} n)

private def sBool {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) (i : Fin (d + 1)) : Bool :=
  (s.1.obj i).as.down

private def sVert {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) (i : Fin (d + 1)) : Fin (n + 1) :=
  (stdSimplex.objEquiv s.2).toOrderHom i

private def sPair {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) (i : Fin (d + 1)) :
    Bool × Fin (n + 1) :=
  (sBool s i, sVert s i)

private lemma sVert_mono {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) : Monotone (sVert s) :=
  (stdSimplex.objEquiv s.2).toOrderHom.monotone

private lemma prodSet_ext {n d : ℕ} {s t : (prodSet.{u} n) _⦋d⦌}
    (h : sPair s = sPair t) : s = t := by
  refine Prod.ext ?_ ?_
  · apply Codiscrete.equivFun.injective
    funext i
    exact ULift.ext _ _ (congrArg Prod.fst (congrFun h i))
  · apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (congrArg Prod.snd (congrFun h i))

private def mkSimplex {n d : ℕ} (p : Fin (d + 1) → Bool × Fin (n + 1))
    (hm : Monotone (fun i => (p i).2)) : (prodSet.{u} n) _⦋d⦌ :=
  (Codiscrete.equivFun.symm (fun i => ULift.up (p i).1),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i => (p i).2, hm⟩))

private lemma sPair_mkSimplex {n d : ℕ} (p : Fin (d + 1) → Bool × Fin (n + 1))
    (hm : Monotone (fun i => (p i).2)) :
    sPair (mkSimplex.{u} p hm) = p := by
  funext i
  exact Prod.ext rfl rfl

private lemma sBool_mkSimplex {n d : ℕ} (p : Fin (d + 1) → Bool × Fin (n + 1))
    (hm : Monotone (fun i => (p i).2)) (i : Fin (d + 1)) :
    sBool (mkSimplex.{u} p hm) i = (p i).1 := rfl

private lemma sVert_mkSimplex {n d : ℕ} (p : Fin (d + 1) → Bool × Fin (n + 1))
    (hm : Monotone (fun i => (p i).2)) (i : Fin (d + 1)) :
    sVert (mkSimplex.{u} p hm) i = (p i).2 := rfl

private lemma sPair_map {n d d' : ℕ} (s : (prodSet.{u} n) _⦋d⦌) (f : ⦋d'⦌ ⟶ ⦋d⦌)
    (i : Fin (d' + 1)) :
    sPair ((prodSet.{u} n).map f.op s) i = sPair s (f.toOrderHom i) :=
  Prod.ext rfl rfl

private lemma sPair_δ {n d : ℕ} (s : (prodSet.{u} n) _⦋d + 1⦌) (j : Fin (d + 2))
    (i : Fin (d + 1)) :
    sPair ((prodSet.{u} n).δ j s) i = sPair s (j.succAbove i) :=
  Prod.ext rfl rfl

private lemma sPair_σ {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) (j : Fin (d + 1))
    (i : Fin (d + 2)) :
    sPair ((prodSet.{u} n).σ j s) i = sPair s (j.predAbove i) :=
  Prod.ext rfl rfl

private lemma mem_nonDegenerate_prodSet_iff {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) :
    s ∈ (prodSet.{u} n).nonDegenerate d ↔
      ∀ i : Fin d, sPair s i.castSucc ≠ sPair s i.succ := by
  rw [mem_nonDegenerate_iff_notMem_degenerate]
  cases d with
  | zero =>
    simp only [degenerate_zero, Set.mem_empty_iff_false, not_false_eq_true, true_iff]
    exact fun i => Fin.elim0 i
  | succ d =>
    rw [mem_degenerate_iff]
    constructor
    · intro hnd i heq
      apply hnd
      refine ⟨d, Nat.lt_succ_self d, SimplexCategory.σ i, inferInstance,
        (prodSet.{u} n).δ i.castSucc s, ?_⟩
      apply prodSet_ext
      funext k
      change sPair s (i.castSucc.succAbove (i.predAbove k)) = sPair s k
      by_cases hk : k.1 ≤ i.1
      · let k' : Fin (d + 1) := ⟨k.1, Nat.lt_of_le_of_lt hk i.2⟩
        have h1 : i.predAbove k = k' := by
          rw [Fin.predAbove_of_le_castSucc i k (Fin.le_def.mpr hk)]; rfl
        rw [h1]
        by_cases hlt : k.1 < i.1
        · have h2 : k'.castSucc < i.castSucc := Fin.lt_def.mpr hlt
          rw [Fin.succAbove_of_castSucc_lt i.castSucc k' h2]; rfl
        · have hki : k = i.castSucc := Fin.ext (Nat.le_antisymm hk (not_lt.mp hlt))
          have h2 : k' = i := Fin.ext (Nat.le_antisymm hk (not_lt.mp hlt))
          rw [h2, hki, Fin.succAbove_of_le_castSucc i.castSucc i le_rfl]
          exact heq.symm
      · let k' : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
        have h1 : i.predAbove k = k' := by
          rw [Fin.predAbove_of_castSucc_lt i k (Fin.lt_def.mpr (Nat.lt_of_not_ge hk))]; rfl
        have h2 : i.castSucc ≤ k'.castSucc := Fin.le_def.mpr (by dsimp [k']; omega)
        rw [h1, Fin.succAbove_of_le_castSucc i.castSucc k' h2]
        congr 1; ext; dsimp [k']; omega
    · rintro hadj ⟨m, hlen, f, _, y, rfl⟩
      have hnotinj : ¬ Function.Injective f.toOrderHom := fun hinj => by
        have := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at this
        omega
      have hex : ∃ i : Fin (d + 1), f.toOrderHom i.castSucc = f.toOrderHom i.succ := by
        by_contra hall
        push Not at hall
        have hstrict : StrictMono f.toOrderHom :=
          Fin.strictMono_iff_lt_succ.mpr fun i =>
            lt_of_le_of_ne (f.toOrderHom.monotone (Fin.castSucc_le_succ i)) (hall i)
        exact hnotinj hstrict.injective
      obtain ⟨i, hi⟩ := hex
      exact hadj i (by simp only [sPair_map, hi])

private lemma notMem_cornerSub_iff {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) :
    s ∉ (cornerSub.{u} n).obj (op ⦋d⦌) ↔
      (∃ i : Fin (d + 1), sBool s i = true) ∧ Function.Surjective (sVert s) := by
  have hmem : s ∈ (cornerSub.{u} n).obj (op ⦋d⦌) ↔
      s.2 ∈ (SSet.boundary.{u} n).obj (op ⦋d⦌) ∨ s.1 ∈ vertexSub.{u}.obj (op ⦋d⦌) := by
    change s ∈ Set.univ ×ˢ (SSet.boundary.{u} n).obj (op ⦋d⦌) ∪
        vertexSub.{u}.obj (op ⦋d⦌) ×ˢ Set.univ ↔ _
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2) (fun h2 => Or.inr h2.1),
      fun h => h.elim (fun h1 => Or.inl ⟨trivial, h1⟩) (fun h2 => Or.inr ⟨h2, trivial⟩)⟩
  have hbd : s.2 ∈ (SSet.boundary.{u} n).obj (op ⦋d⦌) ↔ ¬ Function.Surjective (sVert s) := by
    rw [mem_boundary_iff_notMem_range]
    simp only [Function.Surjective, not_forall]
    refine exists_congr fun j => ?_
    simp only [Set.mem_range, not_exists]
    exact forall_congr' fun i => Iff.rfl
  rw [hmem, hbd, mem_vertexSub_iff, not_or, Classical.not_not, and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [not_forall, Bool.not_eq_false]
  rfl

private lemma δ_injective_of_nonDegenerate {n d : ℕ} {s : (prodSet.{u} n) _⦋d + 1⦌}
    (hs : s ∈ (prodSet.{u} n).nonDegenerate (d + 1)) :
    Function.Injective (fun j : Fin (d + 2) => (prodSet.{u} n).δ j s) := by
  have hadj := (mem_nonDegenerate_prodSet_iff s).mp hs
  have hlt : ∀ {j₁ j₂ : Fin (d + 2)}, j₁ < j₂ →
      (prodSet.{u} n).δ j₁ s ≠ (prodSet.{u} n).δ j₂ s := by
    intro j₁ j₂ h heq
    let idx : Fin (d + 1) := ⟨j₁.1, by omega⟩
    have hval := congrArg (fun z => sPair z idx) heq
    simp only [sPair_δ] at hval
    have h1 : j₁.succAbove idx = idx.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr le_rfl)
    have h2 : j₂.succAbove idx = idx.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)
    rw [h1, h2] at hval
    exact hadj idx hval.symm
  intro j₁ j₂ heq
  rcases lt_trichotomy j₁ j₂ with h | h | h
  · exact absurd heq (hlt h)
  · exact h
  · exact absurd heq.symm (hlt h)

-- Section 3: Explicit regular inner pairing on `cornerSub n` for `n > 0`

private def trueVerts {n d : ℕ} (s : (prodSet.{u} n) _⦋d⦌) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i : Fin (d + 1) => sBool s i = true).image (sVert s)

private lemma trueVerts_nonempty {n : ℕ} (x : (cornerSub.{u} n).N) :
    (trueVerts x.simplex).Nonempty := by
  obtain ⟨⟨i, hi⟩, _⟩ := (notMem_cornerSub_iff x.simplex).mp x.notMem
  exact ⟨sVert x.simplex i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩

private def maxGrp {n : ℕ} (x : (cornerSub.{u} n).N) : Fin (n + 1) :=
  (trueVerts x.simplex).max' (trueVerts_nonempty x)

private lemma maxGrp_exists {n : ℕ} (x : (cornerSub.{u} n).N) :
    ∃ i : Fin (x.dim + 1), sBool x.simplex i = true ∧ sVert x.simplex i = maxGrp x := by
  have hm : maxGrp x ∈ trueVerts x.simplex := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hm with ⟨i, hi, hvi⟩
  exact ⟨i, (Finset.mem_filter.mp hi).2, hvi⟩

private lemma le_maxGrp {n : ℕ} (x : (cornerSub.{u} n).N) {i : Fin (x.dim + 1)}
    (hi : sBool x.simplex i = true) : sVert x.simplex i ≤ maxGrp x :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)

private lemma maxGrp_eq_of {n : ℕ} (x : (cornerSub.{u} n).N) {m : Fin (n + 1)}
    (hex : ∃ i : Fin (x.dim + 1), sBool x.simplex i = true ∧ sVert x.simplex i = m)
    (hle : ∀ i : Fin (x.dim + 1), sBool x.simplex i = true → sVert x.simplex i ≤ m) :
    maxGrp x = m := by
  apply le_antisymm
  · rcases maxGrp_exists x with ⟨i, hi, hvi⟩
    exact hvi ▸ hle i hi
  · rcases hex with ⟨i, hi, rfl⟩
    exact le_maxGrp x hi

private def grpFinset {n : ℕ} (x : (cornerSub.{u} n).N) : Finset (Fin (x.dim + 1)) :=
  Finset.univ.filter fun i : Fin (x.dim + 1) => sVert x.simplex i = maxGrp x

private lemma grpFinset_nonempty {n : ℕ} (x : (cornerSub.{u} n).N) :
    (grpFinset x).Nonempty := by
  rcases maxGrp_exists x with ⟨i, _, hvi⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩

private def critIdx {n : ℕ} (x : (cornerSub.{u} n).N) : Fin (x.dim + 1) :=
  if maxGrp x < Fin.last n then
    (grpFinset x).max' (grpFinset_nonempty x)
  else
    (grpFinset x).min' (grpFinset_nonempty x)

private lemma sVert_critIdx {n : ℕ} (x : (cornerSub.{u} n).N) :
    sVert x.simplex (critIdx x) = maxGrp x := by
  unfold critIdx
  split_ifs
  · exact (Finset.mem_filter.mp (Finset.max'_mem (grpFinset x) _)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem (grpFinset x) _)).2

private lemma le_critIdx_of_lt {n : ℕ} (x : (cornerSub.{u} n).N) (hm : maxGrp x < Fin.last n)
    {i : Fin (x.dim + 1)} (hi : sVert x.simplex i = maxGrp x) : i ≤ critIdx x := by
  simp only [critIdx, hm, ↓reduceIte]
  exact Finset.le_max' (grpFinset x) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma critIdx_le_of_not_lt {n : ℕ} (x : (cornerSub.{u} n).N)
    (hm : ¬ maxGrp x < Fin.last n) {i : Fin (x.dim + 1)} (hi : sVert x.simplex i = maxGrp x) :
    critIdx x ≤ i := by
  simp only [critIdx, hm, ↓reduceIte]
  exact Finset.min'_le (grpFinset x) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private def setI (n : ℕ) : Set (cornerSub.{u} n).N :=
  {x | sBool x.simplex (critIdx x) = false}

private def setII (n : ℕ) : Set (cornerSub.{u} n).N :=
  {x | sBool x.simplex (critIdx x) = true}

private def insIdx {n : ℕ} (x : (cornerSub.{u} n).N) : Fin (x.dim + 2) :=
  if maxGrp x < Fin.last n then (critIdx x).succ else (critIdx x).castSucc

private def insFun {n : ℕ} (x : (cornerSub.{u} n).N) :
    Fin (x.dim + 2) → Bool × Fin (n + 1) :=
  (insIdx x).insertNth (false, maxGrp x) (sPair x.simplex)

private lemma insFun_mono {n : ℕ} (x : (cornerSub.{u} n).N) :
    Monotone (fun i : Fin (x.dim + 2) => (insFun x i).2) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  have hvm := sVert_mono x.simplex
  have hvc := sVert_critIdx x
  by_cases hlt : maxGrp x < Fin.last n
  · have hins : insIdx x = (critIdx x).succ := if_pos hlt
    dsimp only [insFun]; rw [hins]
    let c := critIdx x
    by_cases h1 : i.1 < c.1
    · let j1 : Fin (x.dim + 1) := ⟨i.1, by omega⟩
      let j2 : Fin (x.dim + 1) := ⟨i.1 + 1, by omega⟩
      have ha : i.castSucc = c.succ.succAbove j1 :=
        (Fin.succAbove_of_castSucc_lt c.succ j1 (Fin.lt_def.mpr (by dsimp [j1]; omega))).symm
      have hb : i.succ = c.succ.succAbove j2 :=
        (Fin.succAbove_of_castSucc_lt c.succ j2 (Fin.lt_def.mpr (by dsimp [j2]; omega))).symm
      rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hvm (Fin.le_def.mpr (Nat.le_succ _))
    · by_cases h2 : i.1 = c.1
      · have ha : i.castSucc = c.succ.succAbove c := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (Nat.lt_succ_self _))]
          exact Fin.ext h2
        have hb : i.succ = c.succ := Fin.ext (by dsimp; omega)
        rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        exact le_of_eq hvc
      · by_cases h3 : i.1 = c.1 + 1
        · have ha : i.castSucc = c.succ := Fin.ext h3
          let j : Fin (x.dim + 1) := ⟨c.1 + 1, by omega⟩
          have hb : i.succ = c.succ.succAbove j := by
            rw [Fin.succAbove_of_le_castSucc c.succ j (Fin.le_def.mpr le_rfl)]
            exact Fin.ext (by dsimp [j]; omega)
          rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hvc]
          exact hvm (Fin.le_def.mpr (Nat.le_succ _))
        · let j1 : Fin (x.dim + 1) := ⟨i.1 - 1, by omega⟩
          let j2 : Fin (x.dim + 1) := ⟨i.1, by omega⟩
          have ha : i.castSucc = c.succ.succAbove j1 := by
            rw [Fin.succAbove_of_le_castSucc c.succ j1 (Fin.le_def.mpr (by dsimp [j1]; omega))]
            exact Fin.ext (by dsimp [j1]; omega)
          have hb : i.succ = c.succ.succAbove j2 :=
            (Fin.succAbove_of_le_castSucc c.succ j2 (Fin.le_def.mpr (by dsimp [j2]; omega))).symm
          rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hvm (Fin.le_def.mpr (by dsimp [j1, j2]; omega))
  · have hins : insIdx x = (critIdx x).castSucc := if_neg hlt
    dsimp only [insFun]; rw [hins]
    let c := critIdx x
    by_cases h1 : i.1 + 1 < c.1
    · let j1 : Fin (x.dim + 1) := ⟨i.1, by omega⟩
      let j2 : Fin (x.dim + 1) := ⟨i.1 + 1, by omega⟩
      have ha : i.castSucc = c.castSucc.succAbove j1 :=
        (Fin.succAbove_of_castSucc_lt c.castSucc j1 (Fin.lt_def.mpr (by dsimp [j1]; omega))).symm
      have hb : i.succ = c.castSucc.succAbove j2 :=
        (Fin.succAbove_of_castSucc_lt c.castSucc j2 (Fin.lt_def.mpr (by dsimp [j2]; omega))).symm
      rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hvm (Fin.le_def.mpr (Nat.le_succ _))
    · by_cases h2 : i.1 + 1 = c.1
      · let j1 : Fin (x.dim + 1) := ⟨i.1, by omega⟩
        have ha : i.castSucc = c.castSucc.succAbove j1 :=
          (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j1]; omega))).symm
        have hb : i.succ = c.castSucc := Fin.ext h2
        rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, ← hvc]
        exact hvm (Fin.le_def.mpr (by dsimp [j1]; omega))
      · by_cases h3 : i.1 = c.1
        · have ha : i.castSucc = c.castSucc := Fin.ext h3
          have hb : i.succ = c.castSucc.succAbove c := by
            rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; exact Fin.ext (by dsimp; omega)
          rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact le_of_eq hvc.symm
        · let j1 : Fin (x.dim + 1) := ⟨i.1 - 1, by omega⟩
          let j2 : Fin (x.dim + 1) := ⟨i.1, by omega⟩
          have ha : i.castSucc = c.castSucc.succAbove j1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j1]; omega))]
            exact Fin.ext (by dsimp [j1]; omega)
          have hb : i.succ = c.castSucc.succAbove j2 :=
            (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j2]; omega))).symm
          rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hvm (Fin.le_def.mpr (by dsimp [j1, j2]; omega))

private lemma insFun_nonDeg {n : ℕ} (x : (cornerSub.{u} n).N) (hx : x ∈ setII.{u} n) :
    mkSimplex.{u} (insFun x) (insFun_mono x) ∈ (prodSet.{u} n).nonDegenerate (x.dim + 1) := by
  rw [mem_nonDegenerate_prodSet_iff, sPair_mkSimplex]
  have hadj := (mem_nonDegenerate_prodSet_iff x.simplex).mp x.nonDegenerate
  have huc : sBool x.simplex (critIdx x) = true := hx
  intro i
  by_cases hlt : maxGrp x < Fin.last n
  · have hins : insIdx x = (critIdx x).succ := if_pos hlt
    dsimp only [insFun]; rw [hins]
    let c := critIdx x
    by_cases h1 : i.1 < c.1
    · let j : Fin x.dim := ⟨i.1, by omega⟩
      have ha : i.castSucc = c.succ.succAbove j.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))]; rfl
      have hb : i.succ = c.succ.succAbove j.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))]; rfl
      rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hadj j
    · by_cases h2 : i.1 = c.1
      · have ha : i.castSucc = c.succ.succAbove c := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (Nat.lt_succ_self _))]
          exact Fin.ext h2
        have hb : i.succ = c.succ := Fin.ext (by dsimp; omega)
        rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        intro he
        have := congrArg Prod.fst he
        simp [sPair, c, huc] at this
      · by_cases h3 : i.1 = c.1 + 1
        · have ha : i.castSucc = c.succ := Fin.ext h3
          let j : Fin (x.dim + 1) := ⟨c.1 + 1, by omega⟩
          have hb : i.succ = c.succ.succAbove j := by
            rw [Fin.succAbove_of_le_castSucc c.succ j (Fin.le_def.mpr le_rfl)]
            exact Fin.ext (by dsimp [j]; omega)
          rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          intro he
          have hvj : sVert x.simplex j = maxGrp x := (congrArg Prod.snd he).symm
          have hle := Fin.le_def.mp (le_critIdx_of_lt x hlt hvj)
          dsimp [j, c] at hle; omega
        · let j : Fin x.dim := ⟨i.1 - 1, by omega⟩
          have ha : i.castSucc = c.succ.succAbove j.castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j]; omega))]
            exact Fin.ext (by dsimp [j]; omega)
          have hb : i.succ = c.succ.succAbove j.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j]; omega))]
            exact Fin.ext (by dsimp [j]; omega)
          rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hadj j
  · have hins : insIdx x = (critIdx x).castSucc := if_neg hlt
    dsimp only [insFun]; rw [hins]
    let c := critIdx x
    by_cases h1 : i.1 + 1 < c.1
    · let j : Fin x.dim := ⟨i.1, by omega⟩
      have ha : i.castSucc = c.castSucc.succAbove j.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))]; rfl
      have hb : i.succ = c.castSucc.succAbove j.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))]; rfl
      rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hadj j
    · by_cases h2 : i.1 + 1 = c.1
      · let j : Fin (x.dim + 1) := ⟨i.1, by omega⟩
        have ha : i.castSucc = c.castSucc.succAbove j :=
          (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [j]; omega))).symm
        have hb : i.succ = c.castSucc := Fin.ext h2
        rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        intro he
        have hvj : sVert x.simplex j = maxGrp x := congrArg Prod.snd he
        have hle := Fin.le_def.mp (critIdx_le_of_not_lt x hlt hvj)
        dsimp [j, c] at hle; omega
      · by_cases h3 : i.1 = c.1
        · have ha : i.castSucc = c.castSucc := Fin.ext h3
          have hb : i.succ = c.castSucc.succAbove c := by
            rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; exact Fin.ext (by dsimp; omega)
          rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          intro he
          have := congrArg Prod.fst he
          simp [sPair, c, huc] at this
        · let j : Fin x.dim := ⟨i.1 - 1, by omega⟩
          have ha : i.castSucc = c.castSucc.succAbove j.castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j]; omega))]
            exact Fin.ext (by dsimp [j]; omega)
          have hb : i.succ = c.castSucc.succAbove j.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [j]; omega))]
            exact Fin.ext (by dsimp [j]; omega)
          rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hadj j

private lemma insFun_notMem {n : ℕ} (x : (cornerSub.{u} n).N) :
    mkSimplex.{u} (insFun x) (insFun_mono x) ∉ (cornerSub.{u} n).obj (op ⦋x.dim + 1⦌) := by
  rw [notMem_cornerSub_iff]
  obtain ⟨⟨i, hi⟩, hsurj⟩ := (notMem_cornerSub_iff x.simplex).mp x.notMem
  refine ⟨⟨(insIdx x).succAbove i, ?_⟩, fun r => ?_⟩
  · simp [sBool_mkSimplex, insFun, sPair, hi]
  · obtain ⟨j, hj⟩ := hsurj r
    exact ⟨(insIdx x).succAbove j, by simp [sVert_mkSimplex, insFun, sPair, hj]⟩

private def pairFwd {n : ℕ} (x : setII.{u} n) : (cornerSub.{u} n).N :=
  Subcomplex.N.mk (mkSimplex.{u} (insFun x.1) (insFun_mono x.1))
    (insFun_nonDeg x.1 x.2) (insFun_notMem x.1)

private lemma maxGrp_pairFwd {n : ℕ} (x : setII.{u} n) :
    maxGrp (pairFwd x) = maxGrp x.1 := by
  refine maxGrp_eq_of (pairFwd x) ?_ ?_
  · refine ⟨(insIdx x.1).succAbove (critIdx x.1), ?_, ?_⟩
    · change (insFun x.1 _).1 = true
      simp [insFun, sPair, show sBool x.1.simplex (critIdx x.1) = true from x.2]
    · change (insFun x.1 _).2 = maxGrp x.1
      simp [insFun, sPair, sVert_critIdx]
  · intro j hj
    change (insFun x.1 j).1 = true at hj
    by_cases hje : j = insIdx x.1
    · rw [hje] at hj; simp [insFun] at hj
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hje
      let i' : Fin (x.1.dim + 1) := i
      have hji : sBool x.1.simplex i' = true := by
        have h1 : (insFun x.1 ((insIdx x.1).succAbove i')).1 = true := hj
        rwa [insFun, Fin.insertNth_apply_succAbove] at h1
      change (insFun x.1 ((insIdx x.1).succAbove i')).2 ≤ maxGrp x.1
      rw [insFun, Fin.insertNth_apply_succAbove]
      exact le_maxGrp x.1 hji

private lemma critIdx_pairFwd {n : ℕ} (x : setII.{u} n) :
    critIdx (pairFwd x) = insIdx x.1 := by
  have hm := maxGrp_pairFwd x
  have hvi : sVert (pairFwd x).simplex (insIdx x.1) = maxGrp (pairFwd x) := by
    rw [hm]; change (insFun x.1 (insIdx x.1)).2 = maxGrp x.1; simp [insFun]
  by_cases hlt : maxGrp x.1 < Fin.last n
  · have hlt' : maxGrp (pairFwd x) < Fin.last n := hm ▸ hlt
    have hins : insIdx x.1 = (critIdx x.1).succ := if_pos hlt
    apply le_antisymm
    · have hvc := sVert_critIdx (pairFwd x)
      rw [hm] at hvc
      by_cases hce : critIdx (pairFwd x) = insIdx x.1
      · exact le_of_eq hce
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hce
        let i' : Fin (x.1.dim + 1) := i
        have hvi' : sVert x.1.simplex i' = maxGrp x.1 := by
          have h1 : (insFun x.1 ((insIdx x.1).succAbove i')).2 = maxGrp x.1 := hi ▸ hvc
          rwa [insFun, Fin.insertNth_apply_succAbove] at h1
        have hle := le_critIdx_of_lt x.1 hlt hvi'
        have hlt_c : i'.castSucc < (critIdx x.1).succ :=
          Fin.lt_def.mpr (Nat.lt_succ_of_le hle)
        have hsa : (insIdx x.1).succAbove i' = i'.castSucc := by
          rw [hins, Fin.succAbove_of_castSucc_lt (critIdx x.1).succ i' hlt_c]
        exact Fin.le_def.mpr (by
          have : (critIdx (pairFwd x)).1 = i'.1 := congrArg Fin.val (hi.symm.trans hsa)
          rw [this, hins]; exact Nat.le_succ_of_le hle)
    · exact le_critIdx_of_lt (pairFwd x) hlt' hvi
  · have hlt' : ¬ maxGrp (pairFwd x) < Fin.last n := hm ▸ hlt
    have hins : insIdx x.1 = (critIdx x.1).castSucc := if_neg hlt
    apply le_antisymm
    · exact critIdx_le_of_not_lt (pairFwd x) hlt' hvi
    · have hvc := sVert_critIdx (pairFwd x)
      rw [hm] at hvc
      by_cases hce : critIdx (pairFwd x) = insIdx x.1
      · exact le_of_eq hce.symm
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hce
        let i' : Fin (x.1.dim + 1) := i
        have hvi' : sVert x.1.simplex i' = maxGrp x.1 := by
          have h1 : (insFun x.1 ((insIdx x.1).succAbove i')).2 = maxGrp x.1 := hi ▸ hvc
          rwa [insFun, Fin.insertNth_apply_succAbove] at h1
        have hle := critIdx_le_of_not_lt x.1 hlt hvi'
        have hle_c : (critIdx x.1).castSucc ≤ i'.castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr hle
        have hsa : (insIdx x.1).succAbove i' = i'.succ := by
          rw [hins, Fin.succAbove_of_le_castSucc (critIdx x.1).castSucc i' hle_c]
        exact Fin.le_def.mpr (by
          have : (critIdx (pairFwd x)).1 = i'.1 + 1 := congrArg Fin.val (hi.symm.trans hsa)
          rw [this, hins]; exact Nat.le_succ_of_le hle)

private lemma pairFwd_mem_setI {n : ℕ} (x : setII.{u} n) : pairFwd x ∈ setI.{u} n := by
  change sBool (pairFwd x).simplex (critIdx (pairFwd x)) = false
  rw [critIdx_pairFwd]
  change (insFun x.1 (insIdx x.1)).1 = false
  simp [insFun]

private lemma δ_insIdx_pairFwd {n : ℕ} (x : setII.{u} n) :
    (prodSet.{u} n).δ (insIdx x.1) (pairFwd x).simplex = x.1.simplex := by
  apply prodSet_ext
  funext i
  change insFun x.1 ((insIdx x.1).succAbove i) = sPair x.1.simplex i
  simp [insFun]

private lemma setI_dim_pos {n : ℕ} (y : setI.{u} n) : 0 < y.1.dim := by
  obtain ⟨it, hit, hvit⟩ := maxGrp_exists y.1
  have huc : sBool y.1.simplex (critIdx y.1) = false := y.2
  have hne : it ≠ critIdx y.1 := fun he => by rw [he, huc] at hit; cases hit
  omega

private lemma del_spec {n : ℕ} (y : setI.{u} n) :
    ∃ x : setII.{u} n, pairFwd x = y.1 := by
  have hpos0 := setI_dim_pos y
  rcases y with ⟨ay, hyI0⟩
  obtain ⟨r, s, hnd, hnm, rfl⟩ := Subcomplex.N.mk_surjective ay
  have hpos : 0 < r := hpos0
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  let yN : (cornerSub.{u} n).N := Subcomplex.N.mk s hnd hnm
  have hyI : sBool s (critIdx yN) = false := hyI0
  let k : Fin (d + 2) := critIdx yN
  have hk_bound : k.1 < d + 2 := k.2
  let m : Fin (n + 1) := maxGrp yN
  have hvk : sVert s k = m := sVert_critIdx yN
  obtain ⟨it, hit, hvit⟩ : ∃ it : Fin (d + 2), sBool s it = true ∧ sVert s it = m :=
    maxGrp_exists yN
  have hit_bound : it.1 < d + 2 := it.2
  have hit_ne : it ≠ k := fun he =>
    Bool.false_ne_true (hyI.symm.trans ((congrArg (sBool s) he.symm).trans hit))
  obtain ⟨it', hit'⟩ : ∃ it' : Fin (d + 1), k.succAbove it' = it :=
    Fin.exists_succAbove_eq hit_ne
  let t : (prodSet.{u} n) _⦋d⦌ := (prodSet.{u} n).δ k s
  have hadj := (mem_nonDegenerate_prodSet_iff s).mp hnd
  have ht_nd : t ∈ (prodSet.{u} n).nonDegenerate d := by
    rw [mem_nonDegenerate_prodSet_iff]
    intro i
    simp only [t, sPair_δ]
    by_cases h1 : i.succ.castSucc < k
    · have ha : k.succAbove i.castSucc = i.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _
          (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr i.castSucc_lt_succ) h1)
      have hb : k.succAbove i.succ = i.castSucc.succ :=
        Fin.succAbove_of_castSucc_lt _ _ h1
      rw [ha, hb]; exact hadj i.castSucc
    · by_cases h2 : k ≤ i.castSucc.castSucc
      · have ha : k.succAbove i.castSucc = i.succ.castSucc :=
          Fin.succAbove_of_le_castSucc _ _ h2
        have hb : k.succAbove i.succ = i.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (le_trans h2 (Fin.castSucc_le_castSucc_iff.mpr
            (Fin.castSucc_le_succ i)))
        rw [ha, hb]; exact hadj i.succ
      · have hk_eq : k = i.succ.castSucc := Fin.ext (by
          have h1' : k.1 ≤ i.1 + 1 := not_lt.mp h1
          have h2' : i.1 < k.1 := not_le.mp h2
          change k.1 = i.1 + 1; omega)
        have ha : k.succAbove i.castSucc = i.castSucc.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _
            (hk_eq ▸ Fin.castSucc_lt_castSucc_iff.mpr i.castSucc_lt_succ)
        have hb : k.succAbove i.succ = i.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (le_of_eq hk_eq)
        rw [ha, hb]
        intro he
        have hve : sVert s i.castSucc.castSucc = sVert s i.succ.succ := congrArg Prod.snd he
        by_cases hlt : m < Fin.last n
        · have hle1 : sVert s i.succ.succ ≤ m := by
            rw [← hve, ← hvk]
            exact sVert_mono s (by rw [hk_eq]; exact Fin.le_def.mpr (Nat.le_succ _))
          have hle2 : m ≤ sVert s i.succ.succ := by
            rw [← hvk]
            exact sVert_mono s (by rw [hk_eq]; exact Fin.le_def.mpr (Nat.le_succ _))
          have hv2 : sVert s i.succ.succ = m := le_antisymm hle1 hle2
          have hle := Fin.le_def.mp (le_critIdx_of_lt yN hlt hv2)
          change i.1 + 2 ≤ k.1 at hle
          have : k.1 = i.1 + 1 := congrArg Fin.val hk_eq
          omega
        · have hle1 : sVert s i.castSucc.castSucc ≤ m := by
            rw [← hvk]
            exact sVert_mono s (by rw [hk_eq]; exact Fin.le_def.mpr (Nat.le_succ _))
          have hle2 : m ≤ sVert s i.castSucc.castSucc := by
            rw [hve, ← hvk]
            exact sVert_mono s (by rw [hk_eq]; exact Fin.le_def.mpr (Nat.le_succ _))
          have hv1 : sVert s i.castSucc.castSucc = m := le_antisymm hle1 hle2
          have hle := Fin.le_def.mp (critIdx_le_of_not_lt yN hlt hv1)
          change k.1 ≤ i.1 at hle
          have : k.1 = i.1 + 1 := congrArg Fin.val hk_eq
          omega
  have ht_nm : t ∉ (cornerSub.{u} n).obj (op ⦋d⦌) := by
    rw [notMem_cornerSub_iff]
    obtain ⟨_, hsurj⟩ := (notMem_cornerSub_iff s).mp hnm
    refine ⟨⟨it', by change sBool s (k.succAbove it') = true; rwa [hit']⟩, fun q => ?_⟩
    by_cases hqm : q = m
    · exact ⟨it', by change sVert s (k.succAbove it') = q; rw [hit', hvit, hqm]⟩
    · obtain ⟨j, hj⟩ := hsurj q
      have hjk : j ≠ k := fun he => hqm (hj ▸ he ▸ hvk)
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjk
      exact ⟨j', by change sVert s (k.succAbove j') = q; rw [hj', hj]⟩
  let xN : (cornerSub.{u} n).N := Subcomplex.N.mk t ht_nd ht_nm
  have hmx : maxGrp xN = m := maxGrp_eq_of xN
    ⟨it', by change sBool s (k.succAbove it') = true; rwa [hit'],
      by change sVert s (k.succAbove it') = m; rw [hit', hvit]⟩
    (fun i hi => le_maxGrp yN hi)
  have hx_ins : xN ∈ setII.{u} n ∧ insIdx xN = k := by
    by_cases hlt : m < Fin.last n
    · have hit_lt : it < k := lt_of_le_of_ne (le_critIdx_of_lt yN hlt hvit) hit_ne
      have hkpos : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hit_lt
      let c : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
      have hkc : k.succAbove c = ⟨k.1 - 1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [c]; omega))
      have hvc : sVert t c = m := by
        change sVert s (k.succAbove c) = m; rw [hkc]
        exact le_antisymm
          (hvk ▸ sVert_mono s (Fin.le_def.mpr (Nat.sub_le k.1 1)))
          (hvit ▸ sVert_mono s (Fin.le_def.mpr (Nat.le_sub_one_of_lt (Fin.lt_def.mp hit_lt))))
      have hcx : critIdx xN = c := by
        apply le_antisymm
        · have hvcr : sVert s (k.succAbove (critIdx xN)) = m := hmx ▸ sVert_critIdx xN
          have hle := Fin.le_def.mp (le_critIdx_of_lt yN hlt hvcr)
          have hne' : (k.succAbove (critIdx xN)).1 ≠ k.1 :=
            Fin.val_ne_of_ne (Fin.succAbove_ne k _)
          have hlt' : (critIdx xN).1 < k.1 := by
            by_cases h : (critIdx xN).castSucc < k
            · exact h
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)] at hle hne'
              change (critIdx xN).1 + 1 ≤ k.1 at hle; omega
          exact Fin.le_def.mpr (by dsimp [c]; omega)
        · exact le_critIdx_of_lt xN (hmx ▸ hlt) (hvc.trans hmx.symm)
      have huc : sBool t c = true := by
        change sBool s (k.succAbove c) = true; rw [hkc]
        have hne_p := hadj ⟨k.1 - 1, by omega⟩
        have hsk : (⟨k.1 - 1, by omega⟩ : Fin (d + 1)).succ = k := Fin.ext (by dsimp; omega)
        rw [hsk] at hne_p
        cases hb : sBool s ⟨k.1 - 1, by omega⟩
        · exfalso; apply hne_p
          refine Prod.ext (hb.trans hyI.symm) ?_
          have hv1 : sVert s ⟨k.1 - 1, by omega⟩ = m := by rwa [← hkc]
          exact hv1.trans hvk.symm
        · rfl
      refine ⟨by change sBool t (critIdx xN) = true; rwa [hcx], ?_⟩
      simp only [insIdx, hmx ▸ hlt, ↓reduceIte, hcx]
      exact Fin.ext (by dsimp [c]; omega)
    · have hk_lt : k < it := lt_of_le_of_ne (critIdx_le_of_not_lt yN hlt hvit) hit_ne.symm
      have hklt2 : k.1 < d + 1 := by have : k.1 < it.1 := hk_lt; omega
      let c : Fin (d + 1) := ⟨k.1, hklt2⟩
      have hkc' : k.succAbove c = ⟨k.1 + 1, Nat.succ_lt_succ hklt2⟩ := by
        rw [Fin.succAbove_of_le_castSucc k c (Fin.le_def.mpr le_rfl)]
        exact Fin.ext rfl
      have hvc : sVert t c = m := by
        change sVert s (k.succAbove c) = m; rw [hkc']
        exact le_antisymm
          (hvit ▸ sVert_mono s (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hk_lt))))
          (hvk ▸ sVert_mono s (Fin.le_def.mpr (Nat.le_succ _)))
      have hcx : critIdx xN = c := by
        apply le_antisymm
        · exact critIdx_le_of_not_lt xN (hmx ▸ hlt) (hvc.trans hmx.symm)
        · have hvcr : sVert s (k.succAbove (critIdx xN)) = m := hmx ▸ sVert_critIdx xN
          have hle := Fin.le_def.mp (critIdx_le_of_not_lt yN hlt hvcr)
          have hne' : (k.succAbove (critIdx xN)).1 ≠ k.1 :=
            Fin.val_ne_of_ne (Fin.succAbove_ne k _)
          by_cases h : (critIdx xN).castSucc < k
          · rw [Fin.succAbove_of_castSucc_lt _ _ h] at hle
            exact absurd hle (not_le.mpr h)
          · exact Fin.le_def.mpr (not_lt.mp h)
      have huc : sBool t c = true := by
        change sBool s (k.succAbove c) = true; rw [hkc']
        have hklt2 : k.1 < d + 1 := by have : k.1 < it.1 := hk_lt; omega
        have hne_p := hadj ⟨k.1, hklt2⟩
        have hck : (⟨k.1, hklt2⟩ : Fin (d + 1)).castSucc = k := Fin.ext rfl
        rw [hck] at hne_p
        cases hb : sBool s ⟨k.1 + 1, Nat.succ_lt_succ hklt2⟩
        · exfalso; apply hne_p
          refine Prod.ext (hyI.trans hb.symm) ?_
          have hv2 : sVert s ⟨k.1 + 1, Nat.succ_lt_succ hklt2⟩ = m := by rwa [← hkc']
          exact hvk.trans hv2.symm
        · rfl
      refine ⟨by change sBool t (critIdx xN) = true; rwa [hcx], ?_⟩
      simp only [insIdx, hmx ▸ hlt, ↓reduceIte, hcx]
      exact Fin.ext rfl
  refine ⟨⟨xN, hx_ins.1⟩, ?_⟩
  have hmk : mkSimplex.{u} (insFun xN) (insFun_mono xN) = s := by
    apply prodSet_ext
    funext j
    change insFun xN j = sPair s j
    dsimp only [insFun]
    rw [hx_ins.2, hmx]
    by_cases hjk : j = k
    · rw [hjk, Fin.insertNth_apply_same, sPair, hyI, hvk]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      rw [Fin.insertNth_apply_succAbove]
      exact sPair_δ s k i
  change Subcomplex.N.mk (mkSimplex.{u} (insFun xN) (insFun_mono xN)) _ _ =
    Subcomplex.N.mk s hnd hnm
  simp only [hmk]

private lemma pairFwd_injective {n : ℕ} : Function.Injective (pairFwd.{u} (n := n)) := by
  rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
  obtain ⟨d₁, s₁, hnd₁, hnm₁, rfl⟩ := Subcomplex.N.mk_surjective a₁
  obtain ⟨d₂, s₂, hnd₂, hnm₂, rfl⟩ := Subcomplex.N.mk_surjective a₂
  let x₁ : setII.{u} n := ⟨Subcomplex.N.mk s₁ hnd₁ hnm₁, ha₁⟩
  let x₂ : setII.{u} n := ⟨Subcomplex.N.mk s₂ hnd₂ hnm₂, ha₂⟩
  change pairFwd x₁ = pairFwd x₂ at heq
  have hd : d₁ = d₂ := Nat.succ.inj (congrArg (fun z : (cornerSub.{u} n).N => z.dim) heq)
  subst hd
  have hins : insIdx x₁.1 = insIdx x₂.1 := by
    have hpa : (critIdx (pairFwd x₁)).1 = (critIdx (pairFwd x₂)).1 :=
      congrArg (fun z : (cornerSub.{u} n).N => (critIdx z).1) heq
    rw [critIdx_pairFwd x₁, critIdx_pairFwd x₂] at hpa
    exact Fin.ext hpa
  have hsp : mkSimplex.{u} (insFun x₁.1) (insFun_mono x₁.1) =
      mkSimplex.{u} (insFun x₂.1) (insFun_mono x₂.1) := by
    have hto : S.mk (dim := d₁ + 1) (mkSimplex.{u} (insFun x₁.1) (insFun_mono x₁.1)) =
        S.mk (dim := d₁ + 1) (mkSimplex.{u} (insFun x₂.1) (insFun_mono x₂.1)) :=
      congrArg (fun z : (cornerSub.{u} n).N => z.toS) heq
    exact eq_of_heq (S.mk.inj hto).2
  have h1 : (prodSet.{u} n).δ (insIdx x₁.1) (mkSimplex.{u} (insFun x₁.1) (insFun_mono x₁.1)) =
      s₁ := δ_insIdx_pairFwd x₁
  have h2 : (prodSet.{u} n).δ (insIdx x₂.1) (mkSimplex.{u} (insFun x₂.1) (insFun_mono x₂.1)) =
      s₂ := δ_insIdx_pairFwd x₂
  have hmid : (prodSet.{u} n).δ (insIdx x₁.1) (mkSimplex.{u} (insFun x₁.1) (insFun_mono x₁.1)) =
      (prodSet.{u} n).δ (insIdx x₂.1) (mkSimplex.{u} (insFun x₂.1) (insFun_mono x₂.1)) := by
    rw [hins, hsp]; rfl
  have hs : s₁ = s₂ := h1.symm.trans (hmid.trans h2)
  subst hs
  rfl

private noncomputable def cornerPairing (n : ℕ) : (cornerSub.{u} n).Pairing where
  I := setI.{u} n
  II := setII.{u} n
  inter := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, setI, setII,
      Set.mem_ofPred]
    intro h1 h2; rw [h1] at h2; cases h2
  union := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, setI, setII, Set.mem_ofPred]
    cases sBool x.simplex (critIdx x)
    · exact Or.inl rfl
    · exact Or.inr rfl
  p := Equiv.ofBijective (fun x => ⟨pairFwd x, pairFwd_mem_setI x⟩)
    ⟨fun _ _ h => pairFwd_injective (congrArg Subtype.val h),
      fun y => let ⟨x, hx⟩ := del_spec y; ⟨x, Subtype.ext hx⟩⟩

private lemma cornerPairing_isUniquelyCodimOneFace {n : ℕ} (x : (cornerPairing.{u} n).II) :
    S.IsUniquelyCodimOneFace x.1.toS ((cornerPairing.{u} n).p x).1.toS := by
  let x' : setII.{u} n := x
  change S.IsUniquelyCodimOneFace
    (S.mk (dim := x'.1.dim) x'.1.simplex)
    (S.mk (dim := x'.1.dim + 1) (mkSimplex.{u} (insFun x'.1) (insFun_mono x'.1)))
  rw [S.IsUniquelyCodimOneFace.iff]
  exact ⟨insIdx x'.1, δ_insIdx_pairFwd x', fun j hj =>
    δ_injective_of_nonDegenerate (pairFwd x').nonDegenerate
      (hj.trans (δ_insIdx_pairFwd x').symm)⟩

private lemma cornerPairing_proper (n : ℕ) : (cornerPairing.{u} n).IsProper where
  isUniquelyCodimOneFace := cornerPairing_isUniquelyCodimOneFace

private lemma cornerPairing_index_eq {n : ℕ} (x : (cornerPairing.{u} n).II) :
    have := cornerPairing_proper.{u} n
    ((cornerPairing.{u} n).isUniquelyCodimOneFace x).index rfl = insIdx x.1 := by
  have := cornerPairing_proper.{u} n
  have hδ : (prodSet.{u} n).δ (((cornerPairing.{u} n).isUniquelyCodimOneFace x).index rfl)
      (pairFwd x).simplex = x.1.simplex :=
    ((cornerPairing.{u} n).isUniquelyCodimOneFace x).δ_index rfl
  exact δ_injective_of_nonDegenerate (pairFwd x).nonDegenerate
    (hδ.trans (δ_insIdx_pairFwd x).symm)

private lemma cornerPairing_inner {n : ℕ} (hn : 0 < n) :
    have := cornerPairing_proper.{u} n
    (cornerPairing.{u} n).IsInner := by
  have := cornerPairing_proper.{u} n
  refine ⟨fun x {d} hd => ?_, fun x {d} hd => ?_⟩
  · subst hd
    rw [cornerPairing_index_eq]
    unfold insIdx
    split_ifs with hlt
    · exact Fin.succ_ne_zero _
    · have hm : maxGrp x.1 = Fin.last n := le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      obtain ⟨_, hsurj⟩ := (notMem_cornerSub_iff x.1.simplex).mp x.1.notMem
      obtain ⟨i0, hi0⟩ := hsurj 0
      have hv0 : sVert x.1.simplex 0 = 0 :=
        le_antisymm (hi0 ▸ sVert_mono x.1.simplex (Fin.zero_le i0)) (Fin.zero_le _)
      have hvc : sVert x.1.simplex (critIdx x.1) = Fin.last n := (sVert_critIdx x.1).trans hm
      intro hc0
      have hce : critIdx x.1 = 0 := Fin.ext (show (critIdx x.1).1 = 0 from congrArg Fin.val hc0)
      rw [hce, hv0] at hvc
      have : (0 : ℕ) = n := congrArg Fin.val hvc
      omega
  · subst hd
    rw [cornerPairing_index_eq]
    unfold insIdx
    split_ifs with hlt
    · obtain ⟨_, hsurj⟩ := (notMem_cornerSub_iff x.1.simplex).mp x.1.notMem
      obtain ⟨il, hil⟩ := hsurj (Fin.last n)
      have hvl : sVert x.1.simplex (Fin.last x.1.dim) = Fin.last n :=
        le_antisymm (Fin.le_last _) (hil ▸ sVert_mono x.1.simplex (Fin.le_last il))
      have hvc := sVert_critIdx x.1
      intro hcl
      have hce : critIdx x.1 = Fin.last x.1.dim :=
        Fin.ext (Nat.succ.inj (congrArg Fin.val hcl))
      rw [hce, hvl] at hvc
      exact (ne_of_lt hlt) hvc.symm
    · exact Fin.castSucc_ne_last _

private lemma cornerPairing_regular (n : ℕ) : (cornerPairing.{u} n).IsRegular := by
  have := cornerPairing_proper.{u} n
  refine { toIsProper := inferInstance, wf := ?_ }
  let rk : (cornerPairing.{u} n).II → ℕ ×ₗ ℕ := fun x => toLex ((maxGrp x.1).1, x.1.dim)
  refine Subrelation.wf (r := InvImage (· < ·) rk) (fun {x y} hxy => ?_)
    (InvImage.wf rk wellFounded_lt)
  obtain ⟨f, hf_mono, hf_eq⟩ := SSet.N.le_iff_exists_mono.mp hxy.2.le
  have hmap : ∀ i : Fin (x.1.dim + 1),
      sPair x.1.simplex i = sPair (pairFwd y).simplex (f.toOrderHom i) := fun i => by
    rw [← hf_eq]; exact sPair_map (pairFwd y).simplex f i
  have hm_le : maxGrp x.1 ≤ maxGrp y.1 := by
    rw [← maxGrp_pairFwd y]
    obtain ⟨it, hit, hvit⟩ := maxGrp_exists x.1
    rw [← hvit]
    have hbt : sBool (pairFwd y).simplex (f.toOrderHom it) = true :=
      (congrArg Prod.fst (hmap it)).symm.trans hit
    have hvt : sVert x.1.simplex it = sVert (pairFwd y).simplex (f.toOrderHom it) :=
      congrArg Prod.snd (hmap it)
    rw [hvt]
    exact le_maxGrp (pairFwd y) hbt
  rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
  · exact Prod.Lex.left _ _ hm_lt
  · have hdim_le : x.1.dim ≤ y.1.dim := hxy.dim_le
    rcases lt_or_eq_of_le hdim_le with hd_lt | hd_eq
    · show toLex ((maxGrp x.1).1, x.1.dim) < toLex ((maxGrp y.1).1, y.1.dim)
      rw [hm_eq]
      exact Prod.Lex.right _ hd_lt
    · exfalso
      rcases x with ⟨ax, hax⟩
      rcases y with ⟨ay, hay⟩
      obtain ⟨dx, sx, hndx, hnmx, rfl⟩ := Subcomplex.N.mk_surjective ax
      obtain ⟨dy, sy, hndy, hnmy, rfl⟩ := Subcomplex.N.mk_surjective ay
      change dx = dy at hd_eq
      subst hd_eq
      let x0 : setII.{u} n := ⟨Subcomplex.N.mk sx hndx hnmx, hax⟩
      let y0 : setII.{u} n := ⟨Subcomplex.N.mk sy hndy hnmy, hay⟩
      obtain ⟨j, hj⟩ := @SimplexCategory.eq_δ_of_mono dx f hf_mono
      have hj_ne : j ≠ insIdx y0.1 := by
        intro hje
        apply hxy.1
        have h1 : (prodSet.{u} n).δ j (pairFwd y0).simplex = sx :=
          (congrArg (fun g : ⦋dx⦌ ⟶ ⦋dx + 1⦌ =>
            (prodSet.{u} n).map g.op (pairFwd y0).simplex) hj.symm).trans hf_eq
        have hsxy : sx = sy := h1.symm.trans (hje ▸ δ_insIdx_pairFwd y0)
        subst hsxy
        rfl
      obtain ⟨q, hq⟩ : ∃ q : Fin (dx + 1), j.succAbove q = insIdx y0.1 :=
        Fin.exists_succAbove_eq hj_ne.symm
      have hmap' : ∀ i : Fin (dx + 1),
          sPair sx i = sPair (pairFwd y0).simplex (j.succAbove i) := fun i =>
        (hmap i).trans (congrArg (fun g : ⦋dx⦌ ⟶ ⦋dx + 1⦌ =>
          sPair (pairFwd y0).simplex (g.toOrderHom i)) hj)
      have hbq : sBool sx q = false := by
        have h1 : sBool sx q = sBool (pairFwd y0).simplex (j.succAbove q) :=
          congrArg Prod.fst (hmap' q)
        exact h1.trans ((congrArg (sBool (pairFwd y0).simplex) hq).trans
          (by change (insFun y0.1 (insIdx y0.1)).1 = false; simp [insFun]))
      have hvq : sVert x0.1.simplex q = maxGrp x0.1 := by
        have h1 : sVert sx q = sVert (pairFwd y0).simplex (j.succAbove q) :=
          congrArg Prod.snd (hmap' q)
        have h2 : sVert (pairFwd y0).simplex (insIdx y0.1) = maxGrp y0.1 := by
          change (insFun y0.1 (insIdx y0.1)).2 = maxGrp y0.1; simp [insFun]
        exact h1.trans ((congrArg (sVert (pairFwd y0).simplex) hq).trans (h2.trans hm_eq.symm))
      have hcq : critIdx x0.1 = q := by
        have hcr_py : critIdx (pairFwd y0) = insIdx y0.1 := critIdx_pairFwd y0
        have hmp : maxGrp (pairFwd y0) = maxGrp x0.1 := (maxGrp_pairFwd y0).trans hm_eq.symm
        let cx : Fin (dx + 1) := critIdx x0.1
        have hvcr : sVert (pairFwd y0).simplex (j.succAbove cx) = maxGrp (pairFwd y0) :=
          (congrArg Prod.snd (hmap' cx)).symm.trans ((sVert_critIdx x0.1).trans hmp.symm)
        by_cases hlt : maxGrp x0.1 < Fin.last n
        · apply le_antisymm
          · have hle := le_critIdx_of_lt (pairFwd y0) (hmp.symm ▸ hlt) hvcr
            have hle1 : j.succAbove cx ≤ j.succAbove q := by rwa [hq, ← hcr_py]
            exact not_lt.mp (fun h => not_lt_of_ge hle1 (Fin.succAbove_lt_succAbove_iff.mpr h))
          · exact le_critIdx_of_lt x0.1 hlt hvq
        · apply le_antisymm
          · exact critIdx_le_of_not_lt x0.1 hlt hvq
          · have hle := critIdx_le_of_not_lt (pairFwd y0) (hmp.symm ▸ hlt) hvcr
            have hle1 : j.succAbove q ≤ j.succAbove cx := by rwa [hq, ← hcr_py]
            exact not_lt.mp (fun h => not_lt_of_ge hle1 (Fin.succAbove_lt_succAbove_iff.mpr h))
      have hbx : sBool x0.1.simplex (critIdx x0.1) = true := hax
      rw [hcq] at hbx
      exact Bool.false_ne_true (hbq.symm.trans hbx)

-- Section 4: Deduction of the relative inner-horn cell complex property

private def uliftNatOrderIso : ULift.{u} ℕ ≃o ℕ where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private def uliftNatSuccOrder : SuccOrder (ULift.{u} ℕ) :=
  SuccOrder.ofCore (fun a => ULift.up (a.down + 1))
    (fun {a} _ b => by change a.down < b.down ↔ a.down + 1 ≤ b.down; omega)
    (fun a h => absurd (Nat.lt_succ_self a.down)
      (not_lt_of_ge (@h (ULift.up (a.down + 1)) (Nat.le_succ a.down))))

theorem solution_main (n : ℕ) (hn : 0 < n) :
    MorphismProperty.transfiniteCompositions.{u}
      (MorphismProperty.coproducts.{u} SSet.innerHornInclusions.{u}).pushouts
      (Arrow.mk vertexInclusion.{u} □ Arrow.mk (SSet.boundary.{u} n).ι).hom := by
  letI : SuccOrder (ULift.{u} ℕ) := uliftNatSuccOrder.{u}
  let P := cornerPairing.{u} n
  have : P.IsRegular := cornerPairing_regular.{u} n
  have : P.IsInner := cornerPairing_inner.{u} hn
  let W : MorphismProperty SSet.{u} :=
    (MorphismProperty.coproducts.{u} SSet.innerHornInclusions.{u}).pushouts
  have hA_nat : W.transfiniteCompositionsOfShape ℕ (cornerSub.{u} n).ι := by
    let rcc := P.rankFunction.relativeCellComplex
    refine ⟨{ rcc.toTransfiniteCompositionOfShape with map_mem := fun j hj => ?_ }⟩
    have hpc := (rcc.attachCells j hj).pushouts_coproducts
    refine MorphismProperty.pushouts_monotone (MorphismProperty.coproducts_monotone ?_) _ hpc
    rintro _ _ _ ⟨c⟩
    have h0 : 0 < c.index := Fin.pos_iff_ne_zero.mpr (Subcomplex.Pairing.IsInner.ne_zero c.s rfl)
    have hl : c.index < Fin.last (c.dim + 1) :=
      Fin.lt_last_iff_ne_last.mpr (Subcomplex.Pairing.IsInner.ne_last c.s rfl)
    exact SSet.horn_ι_mem_innerHornInclusions h0 hl
  have hA_ulift : W.transfiniteCompositionsOfShape (ULift.{u} ℕ) (cornerSub.{u} n).ι := by
    rwa [MorphismProperty.transfiniteCompositionsOfShape_eq_of_orderIso W uliftNatOrderIso.{u}]
  have hcorner : W.transfiniteCompositionsOfShape (ULift.{u} ℕ)
      (Arrow.mk vertexInclusion.{u} □ Arrow.mk (SSet.boundary.{u} n).ι).hom :=
    (MorphismProperty.arrow_mk_iso_iff (W.transfiniteCompositionsOfShape (ULift.{u} ℕ))
      (cornerArrowIso.{u} n)).mp hA_ulift
  exact MorphismProperty.transfiniteCompositionsOfShape_le_transfiniteCompositions W
    (ULift.{u} ℕ) _ hcorner

end Mo316866Proof

theorem OMA.solution : type_of% @OMA.S_mo_316866.main := Mo316866Proof.solution_main
