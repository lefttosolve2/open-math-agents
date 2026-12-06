import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1

-- Reduction opg-degenerate-colorings-of-planar-graphs.R1.H2.R1 of step opg-degenerate-colorings-of-planar-graphs.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open scoped Classical

/-- The topological step. Replace a star of at most three active edges by a
clique on its leaves. Edges outside the remaining active set can be discarded. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G →
    ∀ (U : Finset (Fin n)) (v : Fin n), v ∈ U → (U.filter (G.Adj v)).card ≤ 3 →
    ∃ F : SimpleGraph (Fin n), Planar F ∧
      (∀ a ∈ U.erase v, ∀ b ∈ U.erase v, G.Adj a b → F.Adj a b) ∧
      ∀ a ∈ U.filter (G.Adj v), ∀ b ∈ U.filter (G.Adj v), a ≠ b → F.Adj a b

/-- The coloring problem restricted to nonempty induced cores of minimum degree four. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G →
    ∀ U : Finset (Fin n), U.Nonempty → (∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card) →
    ∃ c : Fin n → Fin 5,
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → c a ≠ c b) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {v | v ∈ U ∧ c v ∈ K} (K.card - 1)

lemma peel (fill : H1) (core : H2) (n : ℕ) (U : Finset (Fin n)) :
    ∀ G : SimpleGraph (Fin n), Planar G →
    ∃ c : Fin n → Fin 5,
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → c a ≠ c b) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {v | v ∈ U ∧ c v ∈ K} (K.card - 1) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro G hg
    by_cases empty : U = ∅
    · subst U
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro K _ _ T ht hne
      obtain ⟨v, hv⟩ := hne
      exact False.elim (Finset.notMem_empty v (ht v hv).1)
    by_cases large : ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card
    · exact core n G hg U (Finset.nonempty_iff_ne_empty.mpr empty) large
    push Not at large
    obtain ⟨v, hv, small⟩ := large
    obtain ⟨F, hf, keep, clique⟩ := fill n G hg U v hv (by omega)
    obtain ⟨c, proper, good⟩ := ih (U.erase v) (Finset.erase_ssubset hv) F hf
    let N := U.filter (G.Adj v)
    have fresh : ∃ i : Fin 5, i ∉ N.image c := by
      by_contra! all
      have full : N.image c = Finset.univ := Finset.eq_univ_of_forall all
      have le := Finset.card_image_le (s := N) (f := c)
      rw [full, Finset.card_univ, Fintype.card_fin] at le
      change N.card < 4 at small
      omega
    obtain ⟨i, hi⟩ := fresh
    let d := Function.update c v i
    have off (a) (ha : a ≠ v) : d a = c a := Function.update_of_ne ha _ _
    have old (a) (ha : a ∈ N) : a ∈ U.erase v := by
      obtain ⟨hu, he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_erase.mpr ⟨he.ne.symm, hu⟩
    have diff (a) (ha : a ∈ N) : d v ≠ d a := by
      rw [off a (Finset.mem_erase.mp (old a ha)).1]
      change Function.update c v i v ≠ c a
      rw [Function.update_self]
      exact fun h => hi (Finset.mem_image.mpr ⟨a, ha, h.symm⟩)
    refine ⟨d, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases av : a = v
      · subst a
        exact diff b (Finset.mem_filter.mpr ⟨hb, hab⟩)
      by_cases bv : b = v
      · subst b
        exact (diff a (Finset.mem_filter.mpr ⟨ha, hab.symm⟩)).symm
      rw [off a av, off b bv]
      have aa := Finset.mem_erase.mpr ⟨av, ha⟩
      have bb := Finset.mem_erase.mpr ⟨bv, hb⟩
      exact proper a aa b bb (keep a aa b bb hab)
    intro K lo hiK T ht ne
    by_cases vt : v ∈ T
    · refine ⟨v, vt, ?_⟩
      have sub : T.filter (G.Adj v) ⊆ N := by
        intro a ha
        obtain ⟨at', adj⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨(ht a at').1, adj⟩
      have inj : Set.InjOn d ↑(T.filter (G.Adj v)) := by
        intro a ha b hb eq
        have aa := old a (sub ha)
        have bb := old b (sub hb)
        rw [off a (Finset.mem_erase.mp aa).1, off b (Finset.mem_erase.mp bb).1] at eq
        exact by_contra fun ab => proper a aa b bb (clique a (sub ha) b (sub hb) ab) eq
      have colors : (T.filter (G.Adj v)).image d ⊆ K.erase (d v) := by
        intro j hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_erase.mpr ⟨(diff a (sub ha)).symm, (ht a (Finset.mem_filter.mp ha).1).2⟩
      have le := Finset.card_le_card colors
      rwa [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (ht v vt).2] at le
    · have before (a) (ha : a ∈ T) : a ∈ U.erase v ∧ c a ∈ K := by
        have av : a ≠ v := fun e => vt (e ▸ ha)
        exact ⟨Finset.mem_erase.mpr ⟨av, (ht a ha).1⟩, off a av ▸ (ht a ha).2⟩
      obtain ⟨a, ha, le⟩ := good K lo hiK T before ne
      refine ⟨a, ha, le_trans (Finset.card_le_card ?_) le⟩
      intro b hb
      obtain ⟨bt, adj⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨bt, keep a (before a ha).1 b (before b bt).1 adj⟩

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H2 := by
  intro fill core n G _ _ _ hg
  obtain ⟨c, proper, good⟩ := peel fill core n Finset.univ G hg
  let C : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk c
    fun {a b} h => proper a (Finset.mem_univ _) b (Finset.mem_univ _) h
  refine ⟨C, ?_⟩
  intro K lo hi T ht ne
  exact good K lo hi T (fun a ha => ⟨Finset.mem_univ _, ht a ha⟩) ne

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1
