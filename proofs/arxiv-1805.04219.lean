import OMAStatements.S_arxiv_1805_04219

/-!
Source: Samuel Braunfeld, Infinite Limits of Finite-Dimensional Permutation
Structures, and their Automorphism Groups: Between Model Theory and
Combinatorics, 2018 thesis, arXiv:1805.04219v1, Theorem3.3.2.
This source is a thesis, not a refereed journal article.
Uses: #139688 — canonical statement by @unbowedgod.

All proof code is newly written. A finite infimum over the qualifying
thresholds reconstructs the distance. The proved threshold equivalence
establishes both inverse identities, the ultrametric axioms and the
claimed characterization of maps on every subset. No distributivity
hypothesis or classification result is assumed. This is the entire exact
root, not the thesis's homogeneous-structure classification conjecture.
-/

namespace OMA.Lattice180504219

universe u v
open OMA.S_arxiv_1805_04219

variable {L : Type v} [Lattice L] [BoundedOrder L]
variable {X : Type u}

lemma ultra_ext (d d' : Ultra L X) (h : d.dist=d'.dist) : d=d' := by
  cases d
  cases d'
  cases h
  rfl

lemma family_ext (E E' : EqFamily L X) (h : E.rel=E'.rel) : E=E' := by
  cases E
  cases E'
  cases h
  rfl

def forward (d : Ultra L X) : EqFamily L X where
  rel a := {
    r := fun x y => d.dist x y ≤ a
    iseqv := ⟨fun x => by rw [(d.zero_iff x x).mpr rfl]; exact bot_le,
      fun h => (d.symm _ _).trans_le h,
      fun hxy hyz => (d.triangle _ _ _).trans (sup_le hxy hyz)⟩ }
  meet_rel a b := Setoid.ext (fun _ _ => le_inf_iff)
  bot_rel := Setoid.ext (fun x y => by
    change (d.dist x y ≤ ⊥) ↔ x=y
    rw [le_bot_iff, d.zero_iff])
  top_rel := Setoid.ext (fun _ _ => by
    change (_ ≤ ⊤) ↔ True
    simp)

lemma family_monotone (E : EqFamily L X) {a b : L} (hab : a ≤ b) :
    E.rel a ≤ E.rel b := by
  calc
    E.rel a = E.rel a ⊓ E.rel b := by rw [← E.meet_rel, inf_eq_left.mpr hab]
    _ ≤ E.rel b := inf_le_right

variable [Fintype L]

noncomputable def boundDist (E : EqFamily L X) (x y : X) : L := by
  classical
  exact (Finset.univ.filter (fun a => E.rel a x y)).inf id

lemma bound_related (E : EqFamily L X) (x y : X) :
    E.rel (boundDist E x y) x y := by
  classical
  have hs (s : Finset L) : (∀ a ∈ s, E.rel a x y) → E.rel (s.inf id) x y := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.inf_empty, E.top_rel]
      trivial
    | @insert a s _ ih =>
      intro h
      rw [Finset.inf_insert, E.meet_rel]
      exact ⟨h a (Finset.mem_insert_self a s),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb))⟩
  exact hs _ (fun a ha => (Finset.mem_filter.mp ha).2)

lemma bound_spec (E : EqFamily L X) (x y : X) (a : L) :
    boundDist E x y ≤ a ↔ E.rel a x y := by
  classical
  constructor
  · intro ha
    exact family_monotone E ha (bound_related E x y)
  · intro ha
    unfold boundDist
    exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

noncomputable def backward (E : EqFamily L X) : Ultra L X where
  dist := boundDist E
  zero_iff x y := by
    constructor
    · intro hd
      have hr := bound_related E x y
      rw [hd, E.bot_rel] at hr
      exact hr
    · intro hxy
      apply le_antisymm ?_ bot_le
      apply (bound_spec E x y ⊥).mpr
      rw [E.bot_rel]
      exact hxy
  symm x y := by
    apply le_antisymm
    · apply (bound_spec E x y _).mpr
      exact (E.rel _).symm (bound_related E y x)
    · apply (bound_spec E y x _).mpr
      exact (E.rel _).symm (bound_related E x y)
  triangle x y z := by
    apply (bound_spec E x z _).mpr
    exact (E.rel _).trans
      (family_monotone E le_sup_left (bound_related E x y))
      (family_monotone E le_sup_right (bound_related E y z))

lemma backward_forward (d : Ultra L X) : backward (forward d)=d := by
  apply ultra_ext
  funext x y
  change boundDist (forward d) x y=d.dist x y
  apply le_antisymm
  · exact (bound_spec (forward d) x y _).mpr le_rfl
  · exact bound_related (forward d) x y

lemma forward_backward (E : EqFamily L X) : forward (backward E)=E := by
  apply family_ext
  funext a
  apply Setoid.ext
  intro x y
  exact bound_spec E x y a

noncomputable def equivalence (X : Type u) : Ultra L X ≃ EqFamily L X where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward

theorem full_target : ∀ (L : Type*) [Lattice L] [BoundedOrder L] [Finite L],
    ∃ e : ∀ X : Type u, Ultra L X ≃ EqFamily L X,
      (∀ (X : Type u) (d : Ultra L X) (a : L) (x y : X),
        (e X d).rel a x y ↔ d.dist x y ≤ a) ∧
      (∀ (X Y : Type u) (d : Ultra L X) (d' : Ultra L Y)
        (S : Set X) (f : S → Y),
        (∀ x y : S, d'.dist (f x) (f y)=d.dist x y) ↔
          Function.Injective f ∧
            ∀ (a : L) (x y : S), (e X d).rel a x y ↔ (e Y d').rel a (f x) (f y)) := by
  intro L _ _ _
  classical
  letI : Fintype L := Fintype.ofFinite L
  let e : ∀ X : Type u, Ultra L X ≃ EqFamily L X := fun X => equivalence X
  refine ⟨e,?_,?_⟩
  · intro X d a x y
    rfl
  · intro X Y d d' S f
    constructor
    · intro hd
      constructor
      · intro x y hxy
        apply Subtype.ext
        apply (d.zero_iff x y).mp
        calc
          d.dist x y = d'.dist (f x) (f y) := (hd x y).symm
          _ = ⊥ := (d'.zero_iff _ _).mpr hxy
      · intro a x y
        change (d.dist x y ≤ a) ↔ (d'.dist (f x) (f y) ≤ a)
        rw [hd x y]
    · rintro ⟨_,hr⟩ x y
      have hab (a : L) : d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a := hr a x y
      exact le_antisymm ((hab _).mp le_rfl) ((hab _).mpr le_rfl)

end OMA.Lattice180504219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main :=
  OMA.Lattice180504219.full_target
