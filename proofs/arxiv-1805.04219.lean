import OMAStatements.S_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

private def cut {L X : Type*} [Lattice L] [BoundedOrder L] (d : Ultra L X) :
    EqFamily L X where
  rel a :=
    ⟨fun x y => d.dist x y ≤ a,
      ⟨fun x => ((d.zero_iff x x).2 rfl).le.trans bot_le,
        fun {x y} h => (d.symm y x).le.trans h,
        fun {x y z} h h' => (d.triangle x y z).trans (sup_le h h')⟩⟩
  meet_rel _ _ := Setoid.ext fun _ _ => le_inf_iff
  bot_rel := Setoid.ext fun x y => le_bot_iff.trans (d.zero_iff x y)
  top_rel := Setoid.ext fun _ _ => iff_true_intro le_top

private lemma rel_mono {L X : Type*} [Lattice L] [BoundedOrder L]
    (E : EqFamily L X) {a b : L} (h : a ≤ b) : E.rel a ≤ E.rel b := by
  have heq := E.meet_rel a b
  rw [inf_eq_left.mpr h] at heq
  exact heq.trans_le inf_le_right

private lemma eqFamily_ext {L X : Type*} [Lattice L] [BoundedOrder L]
    {E E' : EqFamily L X} (h : E.rel = E'.rel) : E = E' := by
  cases E
  cases E'
  cases h
  rfl

private lemma reconstruct {L X : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (E : EqFamily L X) : ∃ d : Ultra L X, cut d = E := by
  classical
  let := Fintype.ofFinite L
  let dist (x y : X) := (Finset.univ.filter fun a : L => E.rel a x y).inf id
  have hmeet (x y : X) (s : Finset L) (hs : ∀ a ∈ s, E.rel a x y) :
      E.rel (s.inf id) x y := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty, E.top_rel]
      trivial
    | insert a s ha ih =>
      rw [Finset.inf_insert, id_eq, E.meet_rel]
      exact ⟨hs a (Finset.mem_insert_self _ _),
        ih fun b hb => hs b (Finset.mem_insert_of_mem hb)⟩
  have hcut (x y : X) (a : L) : dist x y ≤ a ↔ E.rel a x y := by
    constructor
    · intro h
      exact rel_mono E h (hmeet x y _ fun b hb => (Finset.mem_filter.mp hb).2)
    · intro h
      exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let d : Ultra L X :=
    ⟨dist,
      fun x y => by rw [← le_bot_iff, hcut, E.bot_rel, Setoid.bot_def],
      fun x y => le_antisymm
        ((hcut x y _).2 ((E.rel _).symm' ((hcut y x _).1 le_rfl)))
        ((hcut y x _).2 ((E.rel _).symm' ((hcut x y _).1 le_rfl))),
      fun x y z => (hcut x z _).2 ((E.rel _).trans'
        ((hcut x y _).1 le_sup_left) ((hcut y z _).1 le_sup_right))⟩
  refine ⟨d, eqFamily_ext ?_⟩
  funext a
  exact Setoid.ext fun x y => hcut x y a

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  classical
  intro L _ _ _
  refine ⟨fun X => Equiv.ofBijective (cut : Ultra L X → EqFamily L X)
    ⟨?_, reconstruct⟩, fun _ _ _ _ _ => Iff.rfl, ?_⟩
  · intro d d' h
    have hcuts (x y) (a : L) : d.dist x y ≤ a ↔ d'.dist x y ≤ a :=
      Iff.of_eq (congrArg (fun E => EqFamily.rel E a x y) h)
    have hdist : d.dist = d'.dist :=
      funext fun x => funext fun y =>
        le_antisymm ((hcuts x y _).2 le_rfl) ((hcuts x y _).1 le_rfl)
    cases d
    cases d'
    cases hdist
    rfl
  · intro X Y d d' S f
    change (∀ x y : S, d'.dist (f x) (f y) = d.dist x y) ↔
      Function.Injective f ∧ ∀ (a : L) (x y : S), d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
    constructor
    · intro h
      refine ⟨?_, fun a x y => by rw [h]⟩
      intro x y hxy
      apply Subtype.ext
      apply (d.zero_iff _ _).1
      rw [← h, hxy]
      exact (d'.zero_iff _ _).2 rfl
    · rintro ⟨-, h⟩ x y
      exact le_antisymm ((h _ x y).1 le_rfl) ((h _ x y).2 le_rfl)
