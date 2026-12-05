import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1
import Mathlib

-- Step Erdos1029.erdos_1029.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R3.H1.R1
-- Credit: @ryanchard
-- Acknowledgement: the finite Ramsey theorem lemmas below (`IndepSetFree.comap`, `RamseyProperty`,
-- `ramseyProperty_of_card`, `ramseyProperty_mono`, `ramseyProperty_exists`) are reused from
-- proofs/Erdos1014.erdos_1014.variants.upper_bound.lean (no author named in that file).
-- The bridge to `classicalRamsey` and the clique-deletion argument are new.

open Finset

namespace OMAE1029Ramsey

namespace SimpleGraph

theorem IndepSetFree.comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← _root_.SimpleGraph.cliqueFree_compl] at h ⊢
  exact _root_.SimpleGraph.CliqueFree.comap
    (((_root_.SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

end SimpleGraph

/--
The Ramsey property on `n` vertices: every finite simple graph on `n` vertices contains
either a `k`-clique or an independent set of size `l`.
-/
def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (hprop : RamseyProperty k l n) :
    ∀ G : SimpleGraph α, ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := by
  intro G hbad
  let H : SimpleGraph (Fin n) := G.overFin hcard
  let e : G ≃g H := SimpleGraph.overFinIso (G := G) hcard
  have hcf : H.CliqueFree k := SimpleGraph.CliqueFree.comap e.symm.toEmbedding.isContained hbad.1
  have hcfCompl : Hᶜ.CliqueFree l := by
    have hGCompl : Gᶜ.CliqueFree l := by
      simpa [SimpleGraph.cliqueFree_compl] using hbad.2
    exact SimpleGraph.CliqueFree.comap
      (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun e.symm.toEmbedding).isContained) hGCompl
  have hif : H.IndepSetFree l := by
    simpa [SimpleGraph.cliqueFree_compl] using hcfCompl
  exact hprop H ⟨hcf, hif⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained hbad.1
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

/--
Finite Ramsey's theorem, packaged as the existence of a size satisfying `RamseyProperty`.

This is the only remaining foundational gap in the definition layer.
-/
theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  revert l
  induction k with
  | zero =>
      intro l
      refine ⟨0, ?_⟩
      intro G hbad
      simpa using hbad.1
  | succ k ih =>
      intro l
      induction l with
      | zero =>
          refine ⟨0, ?_⟩
          intro G hbad
          exact hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ l ihl =>
          rcases ih (l + 1) with ⟨m, hm⟩
          rcases ihl with ⟨n, hn⟩
          refine ⟨m + n + 1, ?_⟩
          intro G hbad
          classical
          let v : Fin (m + n + 1) := 0
          by_cases hdeg : m ≤ G.degree v
          · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
            have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
            have hcf : H.CliqueFree k := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
                simpa [H, SimpleGraph.induce_eq_coe_induce_top, SimpleGraph.Subgraph.induce] using ht
              have ht' : G.IsNClique k t' := by
                simpa [H, t'] using
                  (SimpleGraph.IsNClique.of_induce
                    (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
              have hvt : ∀ b ∈ t', G.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              exact hbad.1 _ (ht'.insert hvt)
            have hif : H.IndepSetFree (l + 1) := by
              exact SimpleGraph.IndepSetFree.comap
                (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
            exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
          · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
            have hcompdeg : n ≤ Gᶜ.degree v := by
              rw [G.degree_compl (v := v), Fintype.card_fin]
              omega
            have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) :=
              ramseyProperty_mono hcompdeg hn
            have hcf : H.CliqueFree (k + 1) := by
              exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained hbad.1
            have hif : H.IndepSetFree l := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce
                    (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
                simpa [H, SimpleGraph.induce_eq_coe_induce_top, SimpleGraph.Subgraph.induce] using ht
              have ht' : G.IsNIndepSet l t' := by
                simpa [H, t'] using
                  (SimpleGraph.isNIndepSet_induce
                    (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
              have ht'compl : Gᶜ.IsNClique l t' := by
                simpa using ht'
              have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
                simpa using ht'compl.insert hvt
              exact hbad.2 _ ht''
            exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩

/-- Ramsey's theorem in the `IsContained` form used by `graphRamsey`. -/
lemma ramsey_nonempty (a b : ℕ) : ∃ n : ℕ, ∀ C : _root_.SimpleGraph (Fin n),
    (_root_.SimpleGraph.completeGraph (Fin a)).IsContained C ∨ (_root_.SimpleGraph.completeGraph (Fin b)).IsContained Cᶜ := by
  obtain ⟨n, hn⟩ := ramseyProperty_exists a b
  refine ⟨n, fun C => ?_⟩
  by_contra h
  rw [not_or] at h
  apply hn C
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact h.1 ((_root_.SimpleGraph.not_cliqueFree_iff_top_isContained a).1 hc)
  · rw [← _root_.SimpleGraph.cliqueFree_compl]
    by_contra hc
    exact h.2 ((_root_.SimpleGraph.not_cliqueFree_iff_top_isContained b).1 hc)

lemma ramsey_mem (a b : ℕ) : ∀ C : _root_.SimpleGraph (Fin (_root_.SimpleGraph.classicalRamsey a b)),
    (_root_.SimpleGraph.completeGraph (Fin a)).IsContained C ∨ (_root_.SimpleGraph.completeGraph (Fin b)).IsContained Cᶜ := by
  have hne := ramsey_nonempty a b
  exact Nat.sInf_mem (s := {n : ℕ | ∀ C : _root_.SimpleGraph (Fin n),
    (_root_.SimpleGraph.completeGraph (Fin a)).IsContained C ∨ (_root_.SimpleGraph.completeGraph (Fin b)).IsContained Cᶜ}) hne

lemma ramsey_not_mem (a b n : ℕ) (hn : n < _root_.SimpleGraph.classicalRamsey a b) :
    ∃ C : _root_.SimpleGraph (Fin n),
      ¬ (_root_.SimpleGraph.completeGraph (Fin a)).IsContained C ∧ ¬ (_root_.SimpleGraph.completeGraph (Fin b)).IsContained Cᶜ := by
  have := Nat.notMem_of_lt_sInf (s := {n : ℕ | ∀ C : _root_.SimpleGraph (Fin n),
    (_root_.SimpleGraph.completeGraph (Fin a)).IsContained C ∨ (_root_.SimpleGraph.completeGraph (Fin b)).IsContained Cᶜ}) hn
  simp only [Set.mem_setOf_eq, not_forall, not_or] at this
  exact this

lemma clique_push {M R k : ℕ} (e : Fin R ↪ Fin M) (H : _root_.SimpleGraph (Fin M))
    (C : _root_.SimpleGraph (Fin R)) (hC : ∀ u v, C.Adj u v → H.Adj (e u) (e v))
    (t : Finset (Fin R)) (ht : C.IsNClique k t) : H.IsNClique k (t.map e) := by
  refine ⟨?_, by rw [Finset.card_map]; exact ht.card_eq⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact hC u v (ht.isClique hu hv (fun h => hxy (by rw [h])))

end OMAE1029Ramsey

open OMAE1029Ramsey in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  classical
  refine ⟨fun a ha => ?_, fun M B a b G ha hb hcount => ?_⟩
  · have hpos : 1 ≤ SimpleGraph.classicalRamsey a a := by
      by_contra h0
      have h0' : SimpleGraph.classicalRamsey a a = 0 := by omega
      have hm := ramsey_mem a a
      rw [h0'] at hm
      rcases hm ⊥ with hf | hf
      · obtain ⟨f⟩ := hf
        exact Fin.elim0 (f.toHom ⟨0, ha⟩)
      · obtain ⟨f⟩ := hf
        exact Fin.elim0 (f.toHom ⟨0, ha⟩)
    refine ⟨hpos, ?_⟩
    obtain ⟨C, h1, h2⟩ := ramsey_not_mem a a _ (show SimpleGraph.classicalRamsey a a - 1 <
      SimpleGraph.classicalRamsey a a by omega)
    refine ⟨C, ?_, ?_⟩
    · by_contra hc; exact h1 ((SimpleGraph.not_cliqueFree_iff_top_isContained a).1 hc)
    · by_contra hc; exact h2 ((SimpleGraph.not_cliqueFree_iff_top_isContained a).1 hc)
  · set red := ((Finset.univ : Finset (Fin M)).powersetCard a).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M))) with hred
    set blue := ((Finset.univ : Finset (Fin M)).powersetCard b).filter
      (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M))) with hblue
    set D := (red ∪ blue).biUnion (fun S => S.filter (fun x => ∀ y ∈ S, x ≤ y)) with hD
    have hDcard : D.card ≤ B := by
      refine (Finset.card_biUnion_le).trans ?_
      have h1 : ∀ S ∈ red ∪ blue, (S.filter (fun x => ∀ y ∈ S, x ≤ y)).card ≤ 1 := by
        intro S _
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
      refine (Finset.sum_le_sum h1).trans ?_
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_union_le _ _).trans hcount
    have hmin : ∀ (S : Finset (Fin M)) (hS : S ∈ red ∪ blue) (hne : S.Nonempty), S.min' hne ∈ D := by
      intro S hS hne
      rw [hD, Finset.mem_biUnion]
      exact ⟨S, hS, Finset.mem_filter.2 ⟨S.min'_mem hne, fun y hy => S.min'_le y hy⟩⟩
    set W := Finset.univ \ D with hW
    have hWcard : M - B ≤ W.card := by
      rw [hW, Finset.card_univ_sdiff, Fintype.card_fin]; omega
    by_contra hcon
    have hle : SimpleGraph.classicalRamsey a b ≤ W.card := by omega
    set R := SimpleGraph.classicalRamsey a b
    let g : Fin R ↪ W := (Fin.castLEEmb hle).trans W.equivFin.symm.toEmbedding
    let e : Fin R ↪ Fin M := g.trans (Function.Embedding.subtype _)
    have heW : ∀ x, e x ∈ W := fun x => (g x).2
    have heD : ∀ x, e x ∉ D := by
      intro x hx
      have := heW x
      rw [hW, Finset.mem_sdiff] at this
      exact this.2 hx
    rcases ramsey_mem a b (G.comap e) with hc | hc
    · have hnc : ¬ (G.comap e).CliqueFree a := by
        rw [SimpleGraph.not_cliqueFree_iff_top_isContained]; exact hc
      simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hnc
      obtain ⟨t, ht⟩ := hnc
      have ht' := clique_push e G (G.comap e) (fun u v h => h) t ht
      set t' := t.map e
      have hmem : t' ∈ red ∪ blue := by
        refine Finset.mem_union_left _ ?_
        rw [hred, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, ht'.card_eq⟩, ht'.isClique⟩
      have hne : t'.Nonempty := by
        rw [← Finset.card_pos, ht'.card_eq]; omega
      have hm := hmin t' hmem hne
      obtain ⟨x, _, hx⟩ := Finset.mem_map.1 (t'.min'_mem hne)
      exact heD x (hx ▸ hm)
    · have hnc : ¬ (G.comap e)ᶜ.CliqueFree b := by
        rw [SimpleGraph.not_cliqueFree_iff_top_isContained]; exact hc
      simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hnc
      obtain ⟨t, ht⟩ := hnc
      have ht' := clique_push e Gᶜ (G.comap e)ᶜ (fun u v h => by
        rw [SimpleGraph.compl_adj] at h ⊢
        exact ⟨fun h' => h.1 (e.injective h'), h.2⟩) t ht
      set t' := t.map e
      have hmem : t' ∈ red ∪ blue := by
        refine Finset.mem_union_right _ ?_
        rw [hblue, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, ht'.card_eq⟩, ht'.isClique⟩
      have hne : t'.Nonempty := by
        rw [← Finset.card_pos, ht'.card_eq]; omega
      have hm := hmin t' hmem hne
      obtain ⟨x, _, hx⟩ := Finset.mem_map.1 (t'.min'_mem hne)
      exact heD x (hx ▸ hm)
