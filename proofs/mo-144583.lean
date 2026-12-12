import OMAStatements.S_mo_144583
import Mathlib.ModelTheory.Satisfiability
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Types.Basic

open OMA.S_mo_144583 CategoryTheory FirstOrder FirstOrder.Language
namespace Proof_S_mo_144583
universe u
variable {L : Language.{u,u}} {T : L.Theory} {M N : Type u}
  [L.Structure M] [L.Structure N] [Nonempty N]

private lemma transfer (h : M ≅[L] N) (φ : L.Formula M) (hm : φ.Realize id) :
    ∃ f : M → N, φ.Realize f := by
  classical
  let B := φ.freeVarFinset
  let ψ : L.Formula (Empty ⊕ B) := φ.restrictFreeVar Sum.inr
  have he : M ⊨ (ψ.iExs B : L.Sentence) := by
    unfold Sentence.Realize
    rw [Formula.realize_iExs]
    refine ⟨fun a => a.val, ?_⟩
    unfold Formula.Realize
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := Sum.inr)
      id (fun a => rfl)).2 hm
  have hn := (h.realize_sentence _).mp he
  unfold Sentence.Realize at hn
  rw [Formula.realize_iExs] at hn
  obtain ⟨g,hg⟩ := hn
  let f (a : M) : N := if ha : a ∈ B then g ⟨a,ha⟩ else Classical.arbitrary N
  refine ⟨f,?_⟩
  unfold Formula.Realize at hg ⊢
  exact (BoundedFormula.realize_restrictFreeVar (φ := φ)
    (f := (Sum.inr : B → Empty ⊕ B)) (v := Sum.elim default g) f
    (by intro a; simp [f])).mp hg

private lemma finiteTransfer (h : M ≅[L] N) (s : Finset (L.Formula M)) :
    ∃ f : M → N, ∀ φ ∈ s, φ.Realize f ↔ φ.Realize id := by
  classical
  let sign (φ : L.Formula M) := if φ.Realize id then φ else φ.not
  let t := s.toList.map sign
  let θ : L.Formula M := t.foldr (· ⊓ ·) ⊤
  have he : θ.Realize id := by
    unfold Formula.Realize
    rw [show θ = t.foldr (· ⊓ ·) ⊤ by rfl, BoundedFormula.realize_foldr_inf]
    intro φ hφ
    obtain ⟨ψ,_,rfl⟩ := List.mem_map.mp hφ
    change (sign ψ).Realize id
    by_cases e : ψ.Realize id <;> simp [sign,e]
  obtain ⟨f,hf⟩ := transfer h θ he
  refine ⟨f,?_⟩
  intro φ hφ
  have eh : (sign φ).Realize f := (BoundedFormula.realize_foldr_inf t f default).mp hf _
      (List.mem_map_of_mem (Finset.mem_toList.mpr hφ))
  by_cases e : φ.Realize id <;> simp_all [sign]

private lemma joint (A B : TModel T) (h : A ≅[L] B) :
    ∃ Z : TModel T, Nonempty (A ↪ₑ[L] Z) ∧ Nonempty (B ↪ₑ[L] Z) := by
  classical
  choose f hf using finiteTransfer h
  let I := Finset (L.Formula A)
  let U := Ultrafilter.of (Filter.atTop : Filter I)
  let N := (U : Filter I).Product (fun _ => B.Carrier)
  let g : A ↪ₑ[L] N := {
    toFun := fun a => ((fun s : I => f s a) : N)
    map_formula' := by
      intro n φ x
      apply (Ultraproduct.realize_formula_cast (u := U)
        (M := fun _ => B.Carrier) φ (fun i s => f s (x i))).trans
      have he : ∀ᶠ s : I in U, φ.Realize (fun i => f s (x i)) ↔ φ.Realize x := by
        refine Filter.Eventually.filter_mono (Ultrafilter.of_le _) ?_
        refine Filter.eventually_atTop.2 ⟨{φ.relabel x},?_⟩
        intro s hs
        have e := hf s (φ.relabel x) (hs (Finset.mem_singleton_self _))
        simpa only [Formula.realize_relabel,Function.comp_def,id_eq] using e
      exact (Filter.eventually_congr he).trans Filter.eventually_const
  }
  let k : B ↪ₑ[L] N := {
    toFun := fun b => ((fun _ : I => b) : N)
    map_formula' := by
      intro n φ x
      exact (Ultraproduct.realize_formula_cast (u := U)
        (M := fun _ => B.Carrier) φ (fun i _ => x i)).trans Filter.eventually_const
  }
  let _ : N ⊨ T := g.elementarilyEquivalent.theory_model
  exact ⟨Theory.ModelType.of T N,⟨g⟩,⟨k⟩⟩

variable {C : Type u} [SmallCategory C] {S : Sketch C} {D : Models S → TModel T}

private lemma span_iff (h : Presents S T D) (X Y : Models S) :
    Cospan X Y ↔ D X ≅[L] D Y := by
  constructor
  · rintro ⟨Z,hx,hy⟩
    obtain ⟨x⟩ := (h.1 X Z).mp hx
    obtain ⟨y⟩ := (h.1 Y Z).mp hy
    exact x.elementarilyEquivalent.trans y.elementarilyEquivalent.symm
  · intro e
    obtain ⟨P,⟨f⟩,⟨g⟩⟩ := joint (D X) (D Y) e
    obtain ⟨Z,⟨i⟩⟩ := h.2 P
    exact ⟨Z,(h.1 X Z).mpr ⟨i.toElementaryEmbedding.comp f⟩,
      (h.1 Y Z).mpr ⟨i.toElementaryEmbedding.comp g⟩⟩

private lemma separated (h : Presents S T D) (X Y : Models S) :
    Cospan X Y ↔ ∀ l : Label S, l.val X = l.val Y := by
  classical
  constructor
  · rintro ⟨Z,hx,hy⟩ l
    exact (l.property X Z hx).trans (l.property Y Z hy).symm
  · intro he
    apply (span_iff h X Y).mpr
    apply elementarilyEquivalent_iff.mpr
    intro φ
    let b (Z : Models S) := decide ((D Z) ⊨ φ)
    have natural (U V : Models S) (e : Arrow U V) : b U = b V := by
      obtain ⟨i⟩ := (h.1 U V).mp e
      exact decide_eq_decide.mpr (i.elementarilyEquivalent.realize_sentence φ)
    exact decide_eq_decide.mp (he ⟨b,natural⟩)

private lemma complete (h : Presents S T D) :
    T.IsComplete ↔ Nonempty (Models S) ∧ ∀ X Y : Models S, Cospan X Y := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  constructor
  · rintro ⟨⟨M⟩,he⟩
    obtain ⟨X,_⟩ := h.2 M
    exact ⟨⟨X⟩,fun A B => (span_iff h A B).mpr (he _ _)⟩
  · rintro ⟨⟨X⟩,he⟩
    refine ⟨⟨D X⟩,?_⟩
    intro M N
    obtain ⟨A,⟨i⟩⟩ := h.2 M
    obtain ⟨B,⟨j⟩⟩ := h.2 N
    exact i.toElementaryEmbedding.elementarilyEquivalent.trans
      (((span_iff h A B).mp (he A B)).trans j.toElementaryEmbedding.elementarilyEquivalent.symm)

private lemma binary (h : Presents S T D) :
    T.IsComplete ↔ Function.Bijective (constantLabel S) := by
  rw [complete h]
  constructor
  · rintro ⟨⟨X⟩,he⟩
    constructor
    · intro a b e
      exact congrArg (fun l : Label S => l.val X) e
    · intro l
      exact ⟨l.val X,Subtype.ext (funext fun Y => (separated h X Y).mp (he X Y) l)⟩
  · rintro ⟨hi,hs⟩
    constructor
    · by_contra hn
      have e : constantLabel S true = constantLabel S false :=
        Subtype.ext (funext fun X => (hn ⟨X⟩).elim)
      exact (by decide : true ≠ false) (hi e)
    · intro X Y
      apply (separated h X Y).mpr
      intro l
      obtain ⟨v,rfl⟩ := hs l
      rfl

end Proof_S_mo_144583
open Proof_S_mo_144583

theorem OMA.solution : type_of% @OMA.S_mo_144583.main := by
  intro C _ S L T D h
  exact ⟨fun X Y => ⟨span_iff h X Y,separated h X Y⟩,binary h,complete h⟩
