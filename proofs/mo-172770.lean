import OMAStatements.S_mo_172770
import Mathlib

private lemma pred_172770 {V : Type*} {G : SimpleGraph V} :
    ∀ {v t : V} (p : G.Walk v t), p.IsPath → ∀ a ∈ p.support, a ≠ v →
      ∃ u ∈ p.support, u ≠ t ∧ G.Adj u a := by
  intro v t p
  induction p with
  | nil =>
    intro _ a ha hav
    simp at ha
    exact absurd ha hav
  | @cons v w t h p' ih =>
    intro hp a ha hav
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
    rcases ha with ha | ha
    · exact absurd ha hav
    · by_cases haw : a = w
      · subst haw
        refine ⟨v, by simp, ?_, h⟩
        intro hvt
        apply hp.2
        rw [hvt]
        exact p'.end_mem_support
      · obtain ⟨u, hu, hut, hua⟩ := ih hp.1 a ha haw
        exact ⟨u, by simp [hu], hut, hua⟩

private lemma struct_172770 {V : Type*} {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (hp : p.IsPath) (a : V) (ha : a ∈ p.support) (has : a ≠ s) (hat : a ≠ t)
    (H : ∀ x ∈ p.support, x ≠ s → x ≠ t → ¬ G.Adj x a) :
    ∃ (h1 : G.Adj s a) (h2 : G.Adj a t),
      p = SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) := by
  cases p with
  | nil =>
    simp at ha
    exact absurd ha has
  | @cons _ w _ h p' =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have ha' : a ∈ p'.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      exact ha.resolve_left has
    have hwa : w = a := by
      by_contra hwa
      obtain ⟨u, hu, hut, hua⟩ := pred_172770 p' hp.1 a ha' (fun h => hwa h.symm)
      have hus : u ≠ s := fun h => hp.2 (h ▸ hu)
      exact H u (by simp [hu]) hus hut hua
    subst hwa
    cases p' with
    | nil => exact absurd rfl hat
    | @cons _ w2 _ h2 p'' =>
      have hp' := hp.1
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp'
      have hw2 : w2 = t := by
        by_contra hw2
        have hw2mem : w2 ∈ (SimpleGraph.Walk.cons h2 p'').support := by simp
        have hw2s : w2 ≠ s := fun h => hp.2 (h ▸ hw2mem)
        exact H w2 (by simp) hw2s hw2 h2.symm
      subst hw2
      have hnil : p'' = SimpleGraph.Walk.nil := SimpleGraph.Walk.nil_iff_eq_nil.mp
        (SimpleGraph.Walk.isPath_iff_nil.mp hp'.1)
      subst hnil
      exact ⟨h, h2, rfl⟩

private lemma snd_172770 {V : Type*} {G : SimpleGraph V} {s t : V} (q : G.Walk s t)
    (hst : s ≠ t) : ∃ w ∈ q.support, G.Adj s w := by
  cases q with
  | nil => exact absurd rfl hst
  | cons h q' => exact ⟨_, by simp, h⟩

private lemma disj_172770 {V : Type*} {G : SimpleGraph V} {s t : V} (p q : G.Path s t)
    (hpq : p ≠ q)
    (hna : OMA.S_mo_172770.NonAdjacent OMA.S_mo_172770.internalVertices p q) :
    Disjoint (OMA.S_mo_172770.internalVertices p) (OMA.S_mo_172770.internalVertices q) := by
  rw [Set.disjoint_left]
  intro a hap haq
  apply hpq
  obtain ⟨h1, h2, ep⟩ := struct_172770 p.val p.property a hap.1 hap.2.1 hap.2.2
    (fun x hx hxs hxt hadj =>
      hna (show x ∈ OMA.S_mo_172770.internalVertices p from ⟨hx, hxs, hxt⟩) haq hadj)
  obtain ⟨h1', h2', eq⟩ := struct_172770 q.val q.property a haq.1 haq.2.1 haq.2.2
    (fun x hx hxs hxt hadj =>
      hna hap (show x ∈ OMA.S_mo_172770.internalVertices q from ⟨hx, hxs, hxt⟩) hadj.symm)
  apply Subtype.ext
  rw [ep, eq]

theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V G s t ι
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨fun i j => ?_⟩, fun ⟨i⟩ => (f i).val.reachable⟩
      by_contra hij
      have hna := hf hij
      by_cases hst : s = t
      · subst hst
        apply hij
        apply f.injective
        rw [SimpleGraph.Path.loop_eq (f i), SimpleGraph.Path.loop_eq (f j)]
      · have hsi : s ∈ OMA.S_mo_172770.pathVertices (f i) := (f i).val.start_mem_support
        obtain ⟨w, hw, hsw⟩ := snd_172770 (f j).val hst
        exact hna hsi hw hsw
    · rintro ⟨hsub, hreach⟩
      classical
      by_cases hne : Nonempty ι
      · obtain ⟨w⟩ := hreach hne
        refine ⟨⟨fun _ => w.toPath, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
        intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
        exact ⟨Function.Embedding.ofIsEmpty, fun i => isEmptyElim i⟩
  · intro V G s t
    refine ⟨fun p q hpq hna => disj_172770 p q hpq hna, ?_⟩
    intro ι
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hadj' := (SimpleGraph.fromRel_adj _ _ _).mp hadj
      rcases hadj'.2 with h | h
      · exact h (hf hij)
      · exact h (hf hij.symm)
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      intro i j hij
      by_contra hna
      have hne : f i ≠ f j := fun h => hij (f.injective h)
      exact hf ⟨i, rfl⟩ ⟨j, rfl⟩ hne ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl hna⟩)
  · intro V G ι
    have adjL : ∀ x : V,
        (OMA.S_mo_172770.terminalExtension G).Adj (Sum.inr false) (Sum.inl x) := by
      intro x
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl trivial⟩
    have adjR : ∀ x : V,
        (OMA.S_mo_172770.terminalExtension G).Adj (Sum.inl x) (Sum.inr true) := by
      intro x
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inr trivial⟩
    have adjLL : ∀ x y : V,
        (OMA.S_mo_172770.terminalExtension G).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
      intro x y
      constructor
      · intro h
        have h' := (SimpleGraph.fromRel_adj _ _ _).mp h
        rcases h'.2 with h2 | h2
        · exact h2
        · have h3 : G.Adj y x := h2
          exact h3.symm
      · intro h
        exact (SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨fun e => G.ne_of_adj h (Sum.inl.inj e), Or.inl h⟩
    have adjRR : ∀ b c : Bool,
        ¬ (OMA.S_mo_172770.terminalExtension G).Adj (Sum.inr b) (Sum.inr c) := by
      intro b c h
      have h' := (SimpleGraph.fromRel_adj _ _ _).mp h
      rcases h'.2 with h2 | h2
      · exact h2
      · exact h2
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨P, hP⟩ : ∃ P : ι → (OMA.S_mo_172770.terminalExtension G).Path
          (Sum.inr false) (Sum.inr true),
          ∀ i, (P i).val.support = [Sum.inr false, Sum.inl (f i), Sum.inr true] :=
        ⟨fun i => ⟨SimpleGraph.Walk.cons (adjL (f i))
          (SimpleGraph.Walk.cons (adjR (f i)) SimpleGraph.Walk.nil),
          by simp [SimpleGraph.Walk.isPath_def]⟩, fun i => by simp⟩
      have hint : ∀ i a, a ∈ OMA.S_mo_172770.internalVertices (P i) → a = Sum.inl (f i) := by
        intro i a ha
        obtain ⟨hmem, hs, ht⟩ := ha
        rw [hP i] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact absurd h hs
        · exact h
        · exact absurd h ht
      refine ⟨⟨P, ?_⟩, ?_⟩
      · intro i j hij
        have h1 : (P i).val.support = (P j).val.support := by rw [hij]
        rw [hP i, hP j] at h1
        simp only [List.cons.injEq, Sum.inl.injEq, and_true, true_and] at h1
        exact f.injective h1
      · intro i j hij a b ha hb hadj
        have ha' := hint i a ha
        have hb' := hint j b hb
        rw [ha', hb', adjLL] at hadj
        exact hf ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hij (f.injective h)) hadj
    · rintro ⟨g, hg⟩
      have hex : ∀ p : (OMA.S_mo_172770.terminalExtension G).Path
          (Sum.inr false) (Sum.inr true),
          ∃ x : V, Sum.inl x ∈ OMA.S_mo_172770.internalVertices p := by
        intro p
        obtain ⟨w, hw, hadj⟩ := snd_172770 p.val (by simp)
        cases w with
        | inl x => exact ⟨x, hw, by simp, by simp⟩
        | inr b => exact absurd hadj (adjRR _ _)
      choose x hx using hex
      have hinj : Function.Injective (fun i => x (g i)) := by
        intro i j hij
        have hij' : x (g i) = x (g j) := hij
        by_contra hne
        have hdis := disj_172770 (g i) (g j) (fun h => hne (g.injective h)) (hg hne)
        have hmem : Sum.inl (x (g i)) ∈ OMA.S_mo_172770.internalVertices (g j) := by
          rw [hij']
          exact hx (g j)
        exact Set.disjoint_left.mp hdis (hx (g i)) hmem
      refine ⟨⟨fun i => x (g i), hinj⟩, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact hg hij (hx (g i)) (hx (g j)) ((adjLL _ _).mpr hadj)
