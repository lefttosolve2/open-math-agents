import OMAReductions.R_Erdos713_erdos_713_parts_ii_R4
import Mathlib

/-!
# Proof of Erdos713.erdos_713.parts.ii.R4.H1

Proves the classical forest extremal linear bound: every acyclic graph `G : SimpleGraph (Fin q)`
satisfies `extremalNumber n G ≤ q * n` for every `n : ℕ`.

Proof:
1. **Minimum-degree peeling (`exists_minDegree_subset`)**: For `q ≥ 1`, if a graph `H` on
   `Fin n` has strictly more than `q * n` edges, then iteratively deleting any vertex of
   degree `< q` (which removes at most `q - 1` edges while dropping the threshold `q * |S|`
   by `q`) preserves `q * |S| < |E(H[S])|` and terminates at a nonempty subset `T ⊆ Fin n`
   where every `w ∈ T` has at least `q` neighbors inside `T`.
2. **Leaf existence in finite forests (`exists_leaf_in_subset`)**: For any nonempty subset
   `U ⊆ Fin q`, the induced subgraph `G[U]` is acyclic, hence extends to a spanning tree
   `F` on `U` (`Connected.exists_isTree_le_of_le_of_isAcyclic`). By `IsTree.card_edgeFinset`,
   `|E(G[U])| ≤ |E(F)| = |U| - 1 < |U|`, so handshaking forces a vertex `u ∈ U` with at
   most `1` neighbor in `U`.
3. **Greedy forest embedding (`embed_forest`)**: By strong induction on `|U|`, any forest
   `G[U]` (`|U| ≤ q`) embeds injectively into any nonempty `T` of minimum internal degree
   `≥ q`: peel a leaf `u ∈ U`, embed `U.erase u` into `T`, and map `u` to any vertex in `T`
   outside the `≤ q - 1` already-used vertices (adjacent to the image of `u`'s unique neighbor
   in `U.erase u`, if one exists).
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.P_Erdos713_erdos_713_parts_ii_R4_H1

private lemma exists_minDegree_subset {n q : ℕ} (hq : 1 ≤ q) (H : SimpleGraph (Fin n)) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k →
      q * S.card < (H.induce (S : Set (Fin n))).edgeFinset.card →
      ∃ T ⊆ S, T.Nonempty ∧ ∀ w ∈ T, q ≤ (T.filter (fun u => H.Adj w u)).card := by
  intro k
  induction k with
  | zero =>
    intro S hSc hgt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
    subst hS0
    have hempty : (H.induce ((∅ : Finset (Fin n)) : Set (Fin n))).edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp at ha
    rw [hempty, Finset.card_empty] at hgt
    simp at hgt
  | succ k ih =>
    intro S hSc hgt
    by_cases hall : ∀ w ∈ S, q ≤ (S.filter (fun u => H.Adj w u)).card
    · exact ⟨S, Finset.Subset.refl S, Finset.card_pos.mp (by omega), hall⟩
    · push Not at hall
      obtain ⟨v, hvS, hvdeg⟩ := hall
      let S' : Finset (Fin n) := S.erase v
      have hS'c : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hSc]; omega
      -- Bound `(H.induce S).edgeFinset.card ≤ (H.induce S').edgeFinset.card + deg_S(v)`.
      let ES := (H.induce (S : Set (Fin n))).edgeFinset
      let ES' := (H.induce (S' : Set (Fin n))).edgeFinset
      let emb : Sym2 (S' : Set (Fin n)) ↪ Sym2 (S : Set (Fin n)) :=
        ⟨Sym2.map (fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩),
          Sym2.map.injective (fun _ _ h => Subtype.ext (Subtype.mk.inj h))⟩
      let incEmb : (S.filter (fun u => H.Adj v u)) ↪ Sym2 (S : Set (Fin n)) :=
        ⟨fun u => s(⟨v, hvS⟩, ⟨u.1, (Finset.mem_filter.mp u.2).1⟩), by
          intro a b hab
          have hset := Sym2.eq_iff.mp hab
          rcases hset with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Subtype.ext (Subtype.mk.inj h2)
          · have hv_eq : v = b.1 := Subtype.mk.inj h1
            have hadj : H.Adj v b.1 := (Finset.mem_filter.mp b.2).2
            exact absurd hv_eq (H.ne_of_adj hadj)⟩
      have hcov : ES ⊆ ES'.map emb ∪ (S.filter (fun u => H.Adj v u)).attach.map incEmb := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have hadj : H.Adj a b := he
        by_cases hav : a = v
        · subst hav
          refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
          have hb_mem : b ∈ S.filter (fun u => H.Adj a u) := Finset.mem_filter.mpr ⟨hb, hadj⟩
          exact ⟨⟨b, hb_mem⟩, Finset.mem_attach _ _, rfl⟩
        · by_cases hbv : b = v
          · subst hbv
            refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
            have ha_mem : a ∈ S.filter (fun u => H.Adj b u) := Finset.mem_filter.mpr ⟨ha, hadj.symm⟩
            refine ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, ?_⟩
            exact Sym2.eq_swap
          · refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
            have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨hav, ha⟩
            have hb' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, hb⟩
            refine ⟨s(⟨a, ha'⟩, ⟨b, hb'⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact hadj
      have hedge_le : ES.card ≤ ES'.card + (S.filter (fun u => H.Adj v u)).card := by
        calc ES.card ≤ (ES'.map emb ∪ (S.filter (fun u => H.Adj v u)).attach.map incEmb).card :=
              Finset.card_le_card hcov
          _ ≤ (ES'.map emb).card + ((S.filter (fun u => H.Adj v u)).attach.map incEmb).card :=
              Finset.card_union_le _ _
          _ = ES'.card + (S.filter (fun u => H.Adj v u)).card := by
              rw [Finset.card_map, Finset.card_map, Finset.card_attach]
      have hgt' : q * S'.card < ES'.card := by
        change q * S.card < ES.card at hgt
        have hSc' : S.card = S'.card + 1 := by omega
        rw [hSc', mul_add, mul_one] at hgt
        omega
      obtain ⟨T, hTS', hTne, hTdeg⟩ := ih S' hS'c hgt'
      exact ⟨T, hTS'.trans (Finset.erase_subset v S), hTne, hTdeg⟩

private lemma exists_leaf_in_subset {q : ℕ} (G : SimpleGraph (Fin q)) (hacyc : G.IsAcyclic)
    (U : Finset (Fin q)) (hUne : U.Nonempty) :
    ∃ u ∈ U, (U.filter (fun w => G.Adj u w)).card ≤ 1 := by
  let GU : SimpleGraph (U : Set (Fin q)) := G.induce (U : Set (Fin q))
  have hneU : Nonempty (U : Set (Fin q)) := by
    obtain ⟨u₀, hu₀⟩ := hUne
    exact ⟨⟨u₀, hu₀⟩⟩
  have hGU_acyc : GU.IsAcyclic := by
    intro v p hp
    let emb : GU ↪g G := SimpleGraph.Embedding.induce (U : Set (Fin q))
    exact hacyc (p.map emb.toHom) (hp.map emb.injective)
  have htop_conn : (⊤ : SimpleGraph (U : Set (Fin q))).Connected :=
    SimpleGraph.connected_top
  obtain ⟨F, hGU_le_F, _, hF_tree⟩ :=
    htop_conn.exists_isTree_le_of_le_of_isAcyclic le_top hGU_acyc
  have hF_edges : F.edgeFinset.card + 1 = Fintype.card (U : Set (Fin q)) := by
    simpa [Nat.card_eq_fintype_card] using hF_tree.card_edgeFinset
  have hGU_le_edges : GU.edgeFinset.card ≤ F.edgeFinset.card := by
    apply Finset.card_le_card
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hGU_le_F he
  have hdeg_sum : ∑ v : (U : Set (Fin q)), GU.degree v < 2 * Fintype.card (U : Set (Fin q)) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    omega
  have hex : ∃ v : (U : Set (Fin q)), GU.degree v ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : 2 * Fintype.card (U : Set (Fin q)) ≤ ∑ v : (U : Set (Fin q)), GU.degree v := by
      calc 2 * Fintype.card (U : Set (Fin q))
          = ∑ _v : (U : Set (Fin q)), 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : (U : Set (Fin q)), GU.degree v := Finset.sum_le_sum fun v _ => hall v
    omega
  obtain ⟨⟨u, hu⟩, hdeg⟩ := hex
  refine ⟨u, hu, ?_⟩
  have heq : (U.filter (fun w => G.Adj u w)).card = GU.degree ⟨u, hu⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hw).2
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro ⟨w, hwU⟩ hwN
      rw [SimpleGraph.mem_neighborFinset] at hwN
      exact ⟨w, Finset.mem_filter.mpr ⟨hwU, hwN⟩, rfl⟩
  omega

private lemma embed_forest {n q : ℕ} (G : SimpleGraph (Fin q)) (hacyc : G.IsAcyclic)
    (H : SimpleGraph (Fin n)) (T : Finset (Fin n)) (hTne : T.Nonempty)
    (hTdeg : ∀ w ∈ T, q ≤ (T.filter (fun x => H.Adj w x)).card) :
    ∀ k : ℕ, ∀ U : Finset (Fin q), U.card = k →
      ∃ f : Fin q → Fin n,
        (∀ u ∈ U, f u ∈ T) ∧
        Set.InjOn f (U : Set (Fin q)) ∧
        (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → H.Adj (f u) (f v)) := by
  intro k
  induction k with
  | zero =>
    intro U hUc
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
    subst hU0
    obtain ⟨t₀, _⟩ := hTne
    exact ⟨fun _ => t₀, by simp, by simp, by simp⟩
  | succ k ih =>
    intro U hUc
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huU, huleaf⟩ := exists_leaf_in_subset G hacyc U hUne
    let U' : Finset (Fin q) := U.erase u
    have hU'c : U'.card = k := by rw [Finset.card_erase_of_mem huU, hUc]; omega
    obtain ⟨f', hf'T, hf'inj, hf'adj⟩ := ih U' hU'c
    have hU'_lt_q : U'.card < q := by
      have hU_le : U.card ≤ q := by
        simpa [Fintype.card_fin] using Finset.card_le_univ U
      omega
    have hT_ge_q : q ≤ T.card := by
      obtain ⟨w₀, hw₀⟩ := hTne
      exact (hTdeg w₀ hw₀).trans (Finset.card_filter_le _ _)
    let used : Finset (Fin n) := U'.image f'
    have hused_lt_q : used.card < q :=
      Finset.card_image_le.trans_lt hU'_lt_q
    -- Choose an unused target `w ∈ T \ used`, adjacent to `f' u₁` if `u` has a neighbor `u₁ ∈ U'`.
    have hw_exists : ∃ w ∈ T, w ∉ used ∧ ∀ v ∈ U', G.Adj u v → H.Adj w (f' v) := by
      by_cases hnb : (U'.filter (fun v => G.Adj u v)).Nonempty
      · obtain ⟨u₁, hu₁⟩ := hnb
        have hu₁U' : u₁ ∈ U' := (Finset.mem_filter.mp hu₁).1
        have hu₁adj : G.Adj u u₁ := (Finset.mem_filter.mp hu₁).2
        have huniq : ∀ v ∈ U', G.Adj u v → v = u₁ := by
          intro v hvU' hvadj
          have hsub : U'.filter (fun x => G.Adj u x) ⊆ U.filter (fun x => G.Adj u x) :=
            Finset.filter_subset_filter _ (Finset.erase_subset u U)
          have hcard1 : (U'.filter (fun x => G.Adj u x)).card ≤ 1 :=
            (Finset.card_le_card hsub).trans huleaf
          have hv_mem : v ∈ U'.filter (fun x => G.Adj u x) := Finset.mem_filter.mpr ⟨hvU', hvadj⟩
          exact Finset.card_le_one.mp hcard1 v hv_mem u₁ hu₁
        have hf'u₁T : f' u₁ ∈ T := hf'T u₁ hu₁U'
        have hnb_card : q ≤ (T.filter (fun x => H.Adj (f' u₁) x)).card := hTdeg (f' u₁) hf'u₁T
        have hdiff_ne : ((T.filter (fun x => H.Adj (f' u₁) x)) \ used).Nonempty := by
          apply Finset.card_pos.mp
          have := Finset.le_card_sdiff used (T.filter (fun x => H.Adj (f' u₁) x))
          omega
        obtain ⟨w, hw⟩ := hdiff_ne
        have hw1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1
        have hw2 := (Finset.mem_sdiff.mp hw).2
        refine ⟨w, hw1.1, hw2, fun v hvU' hvadj => ?_⟩
        rw [huniq v hvU' hvadj]
        exact hw1.2.symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hnb
        have hdiff_ne : (T \ used).Nonempty := by
          apply Finset.card_pos.mp
          have := Finset.le_card_sdiff used T
          omega
        obtain ⟨w, hw⟩ := hdiff_ne
        refine ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2, fun v hvU' hvadj => ?_⟩
        have : v ∈ U'.filter (fun x => G.Adj u x) := Finset.mem_filter.mpr ⟨hvU', hvadj⟩
        rw [hnb] at this
        simp at this
    obtain ⟨w, hwT, hw_unused, hw_adj⟩ := hw_exists
    let f : Fin q → Fin n := fun x => if x = u then w else f' x
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only [f]
      split_ifs with hxu
      · exact hwT
      · exact hf'T x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
    · intro x hx y hy hxy
      dsimp only [f] at hxy
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · rw [hxu, hyu]
      · simp only [hxu, hyu, ↓reduceIte] at hxy
        exact absurd (hxy ▸ Finset.mem_image_of_mem f' (Finset.mem_erase.mpr ⟨hyu, hy⟩)) hw_unused
      · simp only [hxu, hyu, ↓reduceIte] at hxy
        exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_erase.mpr ⟨hxu, hx⟩)) hw_unused
      · simp only [hxu, hyu, ↓reduceIte] at hxy
        exact hf'inj (Finset.mem_erase.mpr ⟨hxu, hx⟩) (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy
    · intro x hx y hy hxy
      dsimp only [f]
      by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [↓reduceIte, hyu]
        exact hw_adj y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy
      · by_cases hyu : y = u
        · subst hyu
          simp only [hxu, ↓reduceIte]
          exact (hw_adj x (Finset.mem_erase.mpr ⟨hxu, hx⟩) hxy.symm).symm
        · simp only [hxu, hyu, ↓reduceIte]
          exact hf'adj x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy

end OMA.P_Erdos713_erdos_713_parts_ii_R4_H1

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R4.H1 := by
  classical
  unfold OMA.R_Erdos713_erdos_713_parts_ii_R4.H1
  intro q G hacyc n
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← hcard, SimpleGraph.extremalNumber_le_iff]
  intro H _ hfree
  by_contra hgt
  push Not at hgt
  rw [hcard] at hgt
  by_cases hq0 : q = 0
  · subst hq0
    apply hfree
    exact ⟨{
      toHom := { toFun := fun x => x.elim0, map_rel' := fun {a} => a.elim0 }
      injective' := fun a => a.elim0
    }⟩
  · have hq1 : 1 ≤ q := by omega
    have hgt_ind : q * (Finset.univ : Finset (Fin n)).card <
        (H.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by
      have heq_edges : (H.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
          H.edgeFinset.card := by
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          rcases e with ⟨⟨a, _⟩, ⟨b, _⟩⟩
          exact he
        · intro e₁ _ e₂ _ h
          rcases e₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
          rcases e₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
          simp only [Sym2.map_pair_eq, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          rcases e with ⟨a, b⟩
          refine ⟨s(⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩), ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact he
      rw [heq_edges, Finset.card_univ, Fintype.card_fin]
      exact hgt
    obtain ⟨T, _, hTne, hTdeg⟩ :=
      OMA.P_Erdos713_erdos_713_parts_ii_R4_H1.exists_minDegree_subset hq1 H n Finset.univ
        (by simp) (by convert hgt_ind)
    obtain ⟨f, _, hfinj, hfadj⟩ :=
      OMA.P_Erdos713_erdos_713_parts_ii_R4_H1.embed_forest G hacyc H T hTne hTdeg q
        Finset.univ (by simp)
    apply hfree
    refine ⟨{
      toHom := {
        toFun := f
        map_rel' := fun {a b} hab => hfadj a (Finset.mem_univ a) b (Finset.mem_univ b) hab
      }
      injective' := fun a b hab => hfinj (Finset.mem_univ a) (Finset.mem_univ b) hab
    }⟩
