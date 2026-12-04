import OMAStatements.S_arxiv_1805_04219
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv180504219

open OMA.S_arxiv_1805_04219

private lemma ultra_ext {L : Type*} {X : Type*} [Lattice L] [OrderBot L]
    {d₁ d₂ : Ultra L X} (h : ∀ x y, d₁.dist x y = d₂.dist x y) : d₁ = d₂ := by
  rcases d₁ with ⟨dist₁, _, _, _⟩
  rcases d₂ with ⟨dist₂, _, _, _⟩
  have h' : dist₁ = dist₂ := funext fun x => funext fun y => h x y
  subst h'
  rfl

private lemma eqFamily_ext {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    {E₁ E₂ : EqFamily L X} (h : ∀ a x y, E₁.rel a x y ↔ E₂.rel a x y) : E₁ = E₂ := by
  rcases E₁ with ⟨rel₁, _, _, _⟩
  rcases E₂ with ⟨rel₂, _, _, _⟩
  have h' : rel₁ = rel₂ := funext fun a => Setoid.ext fun x y => h a x y
  subst h'
  rfl

private def toEqFamily {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    (d : Ultra L X) : EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv :=
        ⟨fun x => by rw [(d.zero_iff x x).mpr rfl]; exact bot_le,
         fun {x y} h => by rwa [d.symm],
         fun {x y z} hxy hyz => (d.triangle x y z).trans (sup_le hxy hyz)⟩ }
  meet_rel a b := Setoid.ext fun _ _ => le_inf_iff
  bot_rel := Setoid.ext fun x y => by
    change d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff, d.zero_iff]
  top_rel := Setoid.ext fun x y => by
    change d.dist x y ≤ ⊤ ↔ True
    exact iff_true_intro le_top

private lemma rel_finset_inf {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    (E : EqFamily L X) (s : Finset L) {x y : X} (hs : ∀ a ∈ s, E.rel a x y) :
    E.rel (s.inf id) x y := by
  classical
  revert hs
  induction s using Finset.induction with
  | empty =>
    intro _
    rw [Finset.inf_empty, E.top_rel]
    trivial
  | insert a s _ ih =>
    intro hs
    rw [Finset.inf_insert, E.meet_rel]
    exact ⟨hs a (Finset.mem_insert_self a s),
      ih fun b hb => hs b (Finset.mem_insert_of_mem hb)⟩

private noncomputable def distOfFamily {L : Type*} {X : Type*}
    [Lattice L] [BoundedOrder L] [Fintype L] (E : EqFamily L X) (x y : X) : L :=
  let _ : DecidablePred (fun a : L => E.rel a x y) := Classical.decPred _
  (Finset.univ.filter fun a : L => E.rel a x y).inf id

private lemma rel_distOfFamily {L : Type*} {X : Type*}
    [Lattice L] [BoundedOrder L] [Fintype L] (E : EqFamily L X) (x y : X) :
    E.rel (distOfFamily E x y) x y := by
  unfold distOfFamily
  let _ : DecidablePred (fun a : L => E.rel a x y) := Classical.decPred _
  exact rel_finset_inf E _ fun _ hb => (Finset.mem_filter.mp hb).2

private lemma distOfFamily_le_iff {L : Type*} {X : Type*}
    [Lattice L] [BoundedOrder L] [Fintype L] (E : EqFamily L X) (a : L) (x y : X) :
    distOfFamily E x y ≤ a ↔ E.rel a x y := by
  constructor
  · intro hle
    have hrel := rel_distOfFamily E x y
    rw [← inf_eq_left.mpr hle, E.meet_rel] at hrel
    exact hrel.2
  · intro hrel
    unfold distOfFamily
    let _ : DecidablePred (fun a : L => E.rel a x y) := Classical.decPred _
    exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hrel⟩)

private noncomputable def toUltra {L : Type*} {X : Type*}
    [Lattice L] [BoundedOrder L] [Fintype L] (E : EqFamily L X) : Ultra L X where
  dist := distOfFamily E
  zero_iff x y := by
    calc distOfFamily E x y = ⊥ ↔ distOfFamily E x y ≤ ⊥ := le_bot_iff.symm
      _ ↔ E.rel ⊥ x y := distOfFamily_le_iff E ⊥ x y
      _ ↔ x = y := by rw [E.bot_rel]; rfl
  symm x y := le_antisymm
    ((distOfFamily_le_iff E _ x y).mpr ((E.rel _).iseqv.symm (rel_distOfFamily E y x)))
    ((distOfFamily_le_iff E _ y x).mpr ((E.rel _).iseqv.symm (rel_distOfFamily E x y)))
  triangle x y z :=
    (distOfFamily_le_iff E _ x z).mpr
      ((E.rel _).iseqv.trans
        ((distOfFamily_le_iff E _ x y).mp le_sup_left)
        ((distOfFamily_le_iff E _ y z).mp le_sup_right))

private theorem main_proof : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  let _ : Fintype L := Fintype.ofFinite L
  refine ⟨fun _ =>
    { toFun := toEqFamily
      invFun := toUltra
      left_inv := fun d => ultra_ext fun x y => le_antisymm
        ((distOfFamily_le_iff (toEqFamily d) (d.dist x y) x y).mpr le_rfl)
        (rel_distOfFamily (toEqFamily d) x y)
      right_inv := fun E => eqFamily_ext fun a x y => distOfFamily_le_iff E a x y },
    fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro X Y d d' S f
  constructor
  · intro hiso
    refine ⟨fun x y hf => ?_, fun a x y => ?_⟩
    · have h0 : d.dist x.val y.val = ⊥ := by
        rw [← hiso x y, hf, (d'.zero_iff _ _).mpr rfl]
      exact Subtype.ext ((d.zero_iff _ _).mp h0)
    · change d.dist x.val y.val ≤ a ↔ d'.dist (f x) (f y) ≤ a
      rw [hiso x y]
  · rintro ⟨_, hrel⟩ x y
    exact le_antisymm
      ((hrel (d.dist x.val y.val) x y).mp le_rfl)
      ((hrel (d'.dist (f x) (f y)) x y).mpr le_rfl)

end OMA.Sub6B56_Arxiv180504219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main :=
  OMA.Sub6B56_Arxiv180504219.main_proof
