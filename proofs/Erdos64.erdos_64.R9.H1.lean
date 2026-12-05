import OMAReductions.R_Erdos64_erdos_64_R9
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Proof of Erdos64.erdos_64.R9.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos64.erdos_64.R9.H1`

Proves by nested strong induction on `(m, G.edgeFinset.card)` that every `G : SimpleGraph (Fin m)`
with `3 ≤ G.minDegree` contains an injective homomorphic copy `f : H →g G` of a connected graph
`H` on `Fin r` (`4 ≤ r`) with `3 ≤ H.minDegree`, `3 * r ≤ 2 * H.edgeFinset.card`, and the
edge-minimality condition `∀ u v, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3`.
-/

namespace OMA.P_Erdos64_erdos_64_R9_H1

open SimpleGraph Finset
open scoped Classical

lemma four_le_of_minDegree_ge_three {m : ℕ} (G : SimpleGraph (Fin m)) (hmin : 3 ≤ G.minDegree) :
    4 ≤ m := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have : G.minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  let v : Fin m := ⟨0, hm_pos⟩
  have hdeg : 3 ≤ (G.neighborFinset v).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hmin.trans (G.minDegree_le_degree v)
  have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hcard : (insert v (G.neighborFinset v)).card ≤ m := by
    calc (insert v (G.neighborFinset v)).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  rw [Finset.card_insert_of_notMem hv_not] at hcard
  omega

lemma degree_deleteEdge_ge {m : ℕ} (G : SimpleGraph (Fin m)) {u v : Fin m}
    (hmin : 3 ≤ G.minDegree) (hu : 4 ≤ G.degree u) (hv : 4 ≤ G.degree v) (w : Fin m) :
    3 ≤ (G.deleteEdges {s(u, v)}).degree w := by
  let G' := G.deleteEdges {s(u, v)}
  have hsub : (G.neighborFinset w).erase (if w = u then v else u) ⊆ G'.neighborFinset w := by
    intro x hx
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
    refine ⟨hx.2, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; subst h2; exact hx.1 (by simp)
    · have hwu : w ≠ u := by rintro rfl; exact G.ne_of_adj hx.2 h2.symm
      exact hx.1 (by rw [if_neg hwu]; exact h2)
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  dsimp only [G'] at hcard
  by_cases hwu : w = u
  · subst hwu
    have hge : G.degree w - 1 ≤ ((G.neighborFinset w).erase v).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.pred_card_le_card_erase
    simp only [ite_true] at hcard
    omega
  · by_cases hwv : w = v
    · subst hwv
      have hge : G.degree w - 1 ≤ ((G.neighborFinset w).erase u).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.pred_card_le_card_erase
      rw [if_neg hwu] at hcard
      omega
    · have hsub_full : G.neighborFinset w ⊆ (G.deleteEdges {s(u, v)}).neighborFinset w := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hx, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hwu h1
        · exact hwv h1
      have hle := Finset.card_le_card hsub_full
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact (hmin.trans (G.minDegree_le_degree w)).trans hle

lemma extract_core :
    ∀ (m : ℕ), ∀ (e : ℕ), ∀ (G : SimpleGraph (Fin m)),
      G.edgeFinset.card = e → 3 ≤ G.minDegree →
      ∃ (r : ℕ) (H : SimpleGraph (Fin r)) (f : H →g G),
        Function.Injective f ∧ 4 ≤ r ∧ H.Connected ∧ 3 ≤ H.minDegree ∧
        3 * r ≤ 2 * H.edgeFinset.card ∧
        ∀ u v : Fin r, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihV =>
    intro e
    induction e using Nat.strong_induction_on with
    | h e ihE =>
      intro G he hmin
      have hm4 : 4 ≤ m := four_le_of_minDegree_ge_three G hmin
      by_cases hconn : G.Connected
      · by_cases hemin : ∀ u v : Fin m, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3
        · have hhand : 3 * m ≤ 2 * G.edgeFinset.card := by
            have hsum := G.sum_degrees_eq_twice_card_edges
            have hge : ∑ _v : Fin m, 3 ≤ ∑ v : Fin m, G.degree v :=
              Finset.sum_le_sum fun v _ => hmin.trans (G.minDegree_le_degree v)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
            omega
          exact ⟨m, G, SimpleGraph.Hom.id, Function.injective_id, hm4, hconn, hmin, hhand, hemin⟩
        · push_neg at hemin
          obtain ⟨u, v, huv, hu3, hv3⟩ := hemin
          have hu4 : 4 ≤ G.degree u := by
            have := hmin.trans (G.minDegree_le_degree u); omega
          have hv4 : 4 ≤ G.degree v := by
            have := hmin.trans (G.minDegree_le_degree v); omega
          let G' := G.deleteEdges {s(u, v)}
          have hmin' : 3 ≤ G'.minDegree := by
            have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
            exact G'.le_minDegree_of_forall_le_degree 3 (degree_deleteEdge_ge G hmin hu4 hv4)
          have hred : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
            ext x
            simp [G', SimpleGraph.edgeSet_deleteEdges, and_comm]
          have hlt_e : G'.edgeFinset.card < e := by
            rw [← he, hred]
            exact Finset.card_erase_lt_of_mem (G.mem_edgeFinset.mpr huv)
          have hmin'' : 3 ≤ @SimpleGraph.minDegree (Fin m) G' _ (Classical.decRel _) := by
            convert hmin'
          obtain ⟨r, H, f, hf_inj, hr4, hHconn, hHmin, hHedge, hHemin⟩ :=
            ihE G'.edgeFinset.card hlt_e G' (by convert rfl) hmin''
          let incl : G' →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
          exact ⟨r, H, incl.comp f, Function.injective_id.comp hf_inj,
            hr4, hHconn, hHmin, hHedge, hHemin⟩
      · -- Not connected: restrict to the connected component of vertex 0
        let v0 : Fin m := ⟨0, by omega⟩
        let S : Finset (Fin m) := Finset.univ.filter (fun w => G.Reachable v0 w)
        have hv0_mem : v0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl v0⟩
        have hS_lt : S.card < m := by
          have hnot_all : ∃ w : Fin m, ¬ G.Reachable v0 w := by
            by_contra hall
            push Not at hall
            apply hconn
            have : Nonempty (Fin m) := ⟨v0⟩
            exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
          obtain ⟨w, hw⟩ := hnot_all
          have hw_not : w ∉ S := by simp [S, hw]
          have hlt : S.card < (Finset.univ : Finset (Fin m)).card :=
            Finset.card_lt_card ⟨Finset.subset_univ S, fun hsub => hw_not (hsub (Finset.mem_univ w))⟩
          simpa using hlt
        have hcardS : Fintype.card S = S.card := Fintype.card_coe S
        let eqFin : Fin S.card ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
        let emb : Fin S.card → Fin m := fun i => (eqFin i).1
        have hemb_inj : Function.Injective emb := Subtype.val_injective.comp eqFin.injective
        let G0 : SimpleGraph (Fin S.card) := G.comap emb
        have hdeg0 : ∀ i : Fin S.card, 3 ≤ G0.degree i := by
          intro i
          have hbij : (G0.neighborFinset i).image emb = G.neighborFinset (emb i) := by
            ext x
            simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨j, hij, rfl⟩
              exact hij
            · intro hix
              have hi_reach : G.Reachable v0 (emb i) := (Finset.mem_filter.mp (eqFin i).2).2
              have hx_reach : G.Reachable v0 x := hi_reach.trans hix.reachable
              have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_reach⟩
              refine ⟨eqFin.symm ⟨x, hxS⟩, ?_, ?_⟩
              · show G.Adj (emb i) (emb (eqFin.symm ⟨x, hxS⟩))
                simpa [emb] using hix
              · simp [emb]
          have hcard_eq : G0.degree i = G.degree (emb i) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree, ← hbij,
              Finset.card_image_of_injective _ hemb_inj]
          rw [hcard_eq]
          exact hmin.trans (G.minDegree_le_degree (emb i))
        have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv0_mem⟩
        have hmin0 : 3 ≤ G0.minDegree := by
          haveI : Nonempty (Fin S.card) := ⟨⟨0, hS_pos⟩⟩
          exact G0.le_minDegree_of_forall_le_degree 3 hdeg0
        obtain ⟨r, H, f, hf_inj, hr4, hHconn, hHmin, hHedge, hHemin⟩ :=
          ihV S.card hS_lt G0.edgeFinset.card G0 rfl hmin0
        let lift : G0 →g G := ⟨emb, fun h => h⟩
        exact ⟨r, H, lift.comp f, hemb_inj.comp hf_inj, hr4, hHconn, hHmin, hHedge, hHemin⟩

end OMA.P_Erdos64_erdos_64_R9_H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R9.H1 := by
  classical
  intro m G hmin
  exact OMA.P_Erdos64_erdos_64_R9_H1.extract_core m G.edgeFinset.card G rfl hmin
