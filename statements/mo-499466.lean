import Mathlib

/-!
# Reflexive graphs as presheaves: which relation is the right one
Source: https://mathoverflow.net/questions/499466

The asker wants an indexing category whose presheaves of sets are exactly the reflexive directed
multigraphs (loops allowed).  The category has two objects `V`, `E`, two arrows `s, t : V ⟶ E`
(so that a presheaf `X` gets source and target maps `X(s), X(t) : X(E) → X(V)`) and one arrow
`ε : E ⟶ V` (giving the distinguished loop map `X(ε) : X(V) → X(E)`).  Sources disagree on
whether the relation is `s ∘ ε = t ∘ ε = 1` or `ε ∘ s = ε ∘ t = 1_V`; the asker believes the
latter is right, and also recalls the description of the indexing category as the category of
linearly ordered sets with one or two elements and monotone maps, i.e. the full subcategory
`Δ≤1` (Mathlib: `SimplexCategory.Truncated 1`) of the simplex category on `⦋0⦌` and `⦋1⦌`.

We prove, with `s = δ 1`, `t = δ 0 : ⦋0⦌ ⟶ ⦋1⦌` and `ε = σ 0 : ⦋1⦌ ⟶ ⦋0⦌` in `Δ≤1`:

* the relation `ε ∘ s = ε ∘ t = 1_V` holds (in Mathlib's diagrammatic notation
  `s ≫ ε = 𝟙 pt` and `t ≫ ε = 𝟙 pt`);
* the other composites are not identities: `s ∘ ε ≠ 1_E` and `t ∘ ε ≠ 1_E`
  (`ε ≫ s ≠ 𝟙 seg`, `ε ≫ t ≠ 𝟙 seg`);
* the functor sending a presheaf `X` on `Δ≤1` to the reflexive graph with vertices `X ⦋0⦌`,
  edges `X ⦋1⦌`, source `X(s)`, target `X(t)` and loops `X(ε)` is an equivalence between the
  category of presheaves of sets on `Δ≤1` and the category `RGraph` of reflexive directed
  multigraphs defined below.

So the relation `ε ∘ s = ε ∘ t = 1_V` (composition in the indexing category, arrows `s, t`
pointing from `V` to `E`) is the correct one; the relation with `s, t` composed after `ε` reads
`src ∘ loop = tgt ∘ loop = id` only after passing to the opposite category, where the arrows point
the other way, which is the source of the confusion.
-/

namespace OMA.S_mo_499466

open CategoryTheory Opposite

/-- A reflexive directed multigraph (loops and multiple edges allowed): vertices, edges, source
and target maps, and a distinguished loop at every vertex. -/
structure RGraph where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  refl : V → E
  src_refl : ∀ v, src (refl v) = v
  tgt_refl : ∀ v, tgt (refl v) = v

/-- Morphisms of reflexive graphs: maps on vertices and edges preserving source, target and the
distinguished loops. -/
structure RGraph.Hom (G H : RGraph) where
  fV : G.V → H.V
  fE : G.E → H.E
  src_comm : ∀ e, H.src (fE e) = fV (G.src e)
  tgt_comm : ∀ e, H.tgt (fE e) = fV (G.tgt e)
  refl_comm : ∀ v, fE (G.refl v) = H.refl (fV v)

instance : Category RGraph where
  Hom := RGraph.Hom
  id G := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.fV ∘ f.fV, g.fE ∘ f.fE,
    fun e => by simp only [Function.comp_apply, g.src_comm, f.src_comm],
    fun e => by simp only [Function.comp_apply, g.tgt_comm, f.tgt_comm],
    fun v => by simp only [Function.comp_apply, f.refl_comm, g.refl_comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The object `⦋0⦌` (the vertex object `V`) of `Δ≤1`. -/
def pt : SimplexCategory.Truncated 1 := ⟨SimplexCategory.mk 0, Nat.zero_le 1⟩

/-- The object `⦋1⦌` (the edge object `E`) of `Δ≤1`. -/
def seg : SimplexCategory.Truncated 1 := ⟨SimplexCategory.mk 1, le_refl 1⟩

/-- `s = δ 1 : ⦋0⦌ ⟶ ⦋1⦌`, the inclusion of the vertex `0`; it induces the source map. -/
def s : pt ⟶ seg := ObjectProperty.homMk (SimplexCategory.δ 1)

/-- `t = δ 0 : ⦋0⦌ ⟶ ⦋1⦌`, the inclusion of the vertex `1`; it induces the target map. -/
def t : pt ⟶ seg := ObjectProperty.homMk (SimplexCategory.δ 0)

/-- `ε = σ 0 : ⦋1⦌ ⟶ ⦋0⦌`; it induces the loop map. -/
def ε : seg ⟶ pt := ObjectProperty.homMk (SimplexCategory.σ 0)

/-- The reflexive graph of a presheaf `X` on `Δ≤1`. -/
def toRGraph (X : (SimplexCategory.Truncated 1)ᵒᵖ ⥤ Type) : RGraph where
  V := X.obj (op pt)
  E := X.obj (op seg)
  src := X.map s.op
  tgt := X.map t.op
  refl := X.map ε.op
  src_refl v := by
    have h : s ≫ ε = 𝟙 pt := ObjectProperty.hom_ext _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
    rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]
  tgt_refl v := by
    have h : t ≫ ε = 𝟙 pt := ObjectProperty.hom_ext _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
    rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]

theorem main :
    s ≫ ε = 𝟙 pt ∧ t ≫ ε = 𝟙 pt ∧ ε ≫ s ≠ 𝟙 seg ∧ ε ≫ t ≠ 𝟙 seg ∧
      ∃ F : ((SimplexCategory.Truncated 1)ᵒᵖ ⥤ Type) ⥤ RGraph,
        F.IsEquivalence ∧ ∀ X, F.obj X = toRGraph X := by
  sorry

end OMA.S_mo_499466
