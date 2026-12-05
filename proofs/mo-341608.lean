import OMAStatements.S_mo_341608
open OMA.S_mo_341608
open scoped BigOperators
namespace OMAAux_S_mo_341608

theorem main_aux :
    ∀ {V : Type} (edge : V → V → Prop) (A B : Set V), Disjoint A B →
      ∀ (sink : A ↪ B) (choices : A → Finset (V ⊕ A)),
        (∀ a c, c ∈ choices a →
          match c with
          | .inl m => validRoute edge A B a (sink a) (some m)
          | .inr a' => a' = a ∧ validRoute edge A B a (sink a) none) →
        (letI : DecidableEq (V ⊕ A) := Classical.decEq _
         ∀ s : Finset A, s.card ≤ (s.biUnion choices).card) →
        ∃ mid : A → Option V,
          (∀ a : A, validRoute edge A B a (sink a) (mid a)) ∧
          Pairwise (fun a b : A =>
            Disjoint (routeVertices (a : V) (sink a : V) (mid a))
              (routeVertices (b : V) (sink b : V) (mid b)))  := by
  intro V edge A B hAB sink choices hch hall
  classical
  have hH : ∀ s : Finset A, s.card ≤ (s.biUnion choices).card := by
    intro s
    have := hall s
    convert this
  obtain ⟨g, hg, hgm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hH
  obtain ⟨mid, hmid⟩ : ∃ mid : A → Option V, ∀ a, mid a = Sum.elim some (fun _ => none) (g a) :=
    ⟨_, fun _ => rfl⟩
  have hvalid : ∀ a : A, validRoute edge A B a (sink a) (mid a) := by
    intro a
    have h := hch a (g a) (hgm a)
    rw [hmid]
    cases hga : g a with
    | inl m => rw [hga] at h; exact h
    | inr a' => rw [hga] at h; exact h.2
  have hmidAB : ∀ a m, mid a = some m → m ∉ A ∧ m ∉ B := by
    intro a m hm
    have := hvalid a
    rw [hm] at this
    exact ⟨this.1, this.2.1⟩
  have hmidg : ∀ a m, mid a = some m → g a = Sum.inl m := by
    intro a m hm
    rw [hmid] at hm
    cases hga : g a with
    | inl m' => rw [hga] at hm; simp at hm; rw [hm]
    | inr a' => rw [hga] at hm; simp at hm
  refine ⟨mid, hvalid, fun a b hab => ?_⟩
  refine Set.disjoint_left.mpr (fun v hva hvb => ?_)
  have haA : (a : V) ∈ A := a.2
  have hbA : (b : V) ∈ A := b.2
  have haB : (sink a : V) ∈ B := (sink a).2
  have hbB : (sink b : V) ∈ B := (sink b).2
  have hdis : ∀ w, w ∈ A → w ∈ B → False := fun w h1 h2 => Set.disjoint_left.mp hAB h1 h2
  unfold routeVertices at hva hvb
  rcases hva with (h1 | h1) | h1 <;> rcases hvb with (h2 | h2) | h2
  · exact hab (Subtype.ext (h1.symm.trans h2))
  · exact hdis v (h1 ▸ haA) ((Set.mem_singleton_iff.mp h2) ▸ hbB)
  · exact (hmidAB b v h2).1 (h1 ▸ haA)
  · exact hdis v (h2 ▸ hbA) ((Set.mem_singleton_iff.mp h1) ▸ haB)
  · have e : (sink a : V) = sink b :=
      (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
    exact hab (sink.injective (Subtype.ext e))
  · exact (hmidAB b v h2).2 ((Set.mem_singleton_iff.mp h1) ▸ haB)
  · exact (hmidAB a v h1).1 (h2 ▸ hbA)
  · exact (hmidAB a v h1).2 ((Set.mem_singleton_iff.mp h2) ▸ hbB)
  · have e1 := hmidg a v h1
    have e2 := hmidg b v h2
    exact hab (hg (e1.trans e2.symm))
end OMAAux_S_mo_341608

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by exact @OMAAux_S_mo_341608.main_aux
