import FormalConjectures.ErdosProblems.«1017»
import Mathlib

open Finset SimpleGraph

namespace OMA.DenseCliques

variable {V : Type*} [DecidableEq V]

def Covered (Q : Finset (Finset V)) (a b : V) : Prop := ∃ C ∈ Q, a ∈ C ∧ b ∈ C

def cliqueRem (G : SimpleGraph V) (Q : Finset (Finset V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ Covered Q a b
  symm.symm _ _ h := ⟨h.1.symm, fun ⟨C, hC, hb, ha⟩ => h.2 ⟨C, hC, ha, hb⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma extendPartition {G : SimpleGraph V} {P Q : Finset (Finset V)}
    (hQ : ∀ C ∈ Q, 2 ≤ C.card ∧ G.IsClique (C : Set V))
    (huniq : ∀ ⦃C D⦄, C ∈ Q → D ∈ Q → ∀ ⦃a b⦄, a ≠ b → a ∈ C → b ∈ C → a ∈ D → b ∈ D → C = D)
    (hP : (cliqueRem G Q).IsCliqueEdgePartition P) : G.IsCliqueEdgePartition (Q ∪ P) := by
  refine ⟨fun C hC => (mem_union.1 hC).elim (hQ C) fun h => ⟨(hP.1 C h).1, fun _ ha _ hb hab => ((hP.1 C h).2 ha hb hab).1⟩,
    fun a b hab => ?_⟩
  rcases em (Covered Q a b) with ⟨C, hC, ha, hb⟩ | h
  · exact ⟨C, ⟨mem_union_left _ hC, ha, hb⟩, fun D ⟨hD, hDa, hDb⟩ => (mem_union.1 hD).elim
      (fun hD => huniq hD hC hab.ne hDa hDb ha hb) fun hD => (((hP.1 D hD).2 hDa hDb hab.ne).2 ⟨C, hC, ha, hb⟩).elim⟩
  · obtain ⟨C, ⟨hC, ha, hb⟩, hC'⟩ := hP.2 a b ⟨hab, h⟩
    exact ⟨C, ⟨mem_union_right _ hC, ha, hb⟩, fun D ⟨hD, hDa, hDb⟩ => (mem_union.1 hD).elim
      (fun hD => (h ⟨D, hD, hDa, hDb⟩).elim) fun hD => hC' D ⟨hD, hDa, hDb⟩⟩

lemma egpPartition [Fintype V] (S : Finset V) (G : SimpleGraph V)
    (hS : ∀ ⦃a b⦄, G.Adj a b → a ∈ S ∧ b ∈ S) :
    ∃ P, G.IsCliqueEdgePartition P ∧ P.card ≤ S.card * S.card / 4 := by
  classical
  induction S using strongInductionOn generalizing G with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (fun x => (G.neighborFinset x).card) hne
      let N := G.neighborFinset v
      have hNS (x : V) : G.neighborFinset x ⊆ S := fun _ hy => (hS ((G.mem_neighborFinset _ _).1 hy)).2
      let ok (M : Finset (Finset V)) := (∀ A ∈ M, A.card = 2 ∧ A ⊆ N ∧ G.IsClique (A : Set V)) ∧ (M : Set (Finset V)).PairwiseDisjoint id
      obtain ⟨M, hM, hmax⟩ := (N.powerset.powerset.filter ok).exists_max_image card ⟨∅, by simp [ok]⟩
      have hm := (mem_filter.1 hM).2
      let T := M.biUnion id; let U := N \ T
      have hindep ⦃x y : V⦄ (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) : False := by
        obtain ⟨hxN, hxM⟩ := mem_sdiff.1 hx; obtain ⟨hyN, hyM⟩ := mem_sdiff.1 hy
        have hAM : ({x, y} : Finset V) ∉ M := fun ha => hxM (mem_biUnion.2 ⟨{x, y}, ha, by simp⟩)
        have hM' : ok (insert {x, y} M) := ⟨fun B hB => (mem_insert.1 hB).elim
          (· ▸ ⟨card_pair hxy.ne, insert_subset hxN (singleton_subset_iff.2 hyN), by simpa using isClique_pair.2 fun _ => hxy⟩) (hm.1 B),
          by rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hAM]
             exact ⟨hm.2, fun B hB => Finset.disjoint_left.2 fun z hz hzB =>
               (mem_insert.1 hz).elim (fun h => hxM (mem_biUnion.2 ⟨B, hB, by rw [← h]; exact hzB⟩))
                 fun h => hyM (mem_biUnion.2 ⟨B, hB, by rw [← mem_singleton.1 h]; exact hzB⟩)⟩⟩
        have := hmax _ (mem_filter.2 ⟨mem_powerset.2 fun B hB => mem_powerset.2 (hM'.1 B hB).2.1, hM'⟩)
        rw [card_insert_of_notMem hAM] at this; omega
      have hTN : T ⊆ N := fun _ hx => let ⟨A, hA, hxA⟩ := mem_biUnion.1 hx; (hm.1 A hA).2.1 hxA
      have hTS : T.card = 2 * M.card := by
        rw [card_biUnion hm.2]; simp_rw [id]; rw [sum_congr rfl fun A hA => (hm.1 A hA).1]; simp [Nat.mul_comm]
      have hsplit : U.card + T.card = N.card := card_sdiff_add_card_eq_card hTN
      have hUS : U ⊆ S := sdiff_subset.trans (hNS v)
      have hbound : U.card + N.card ≤ S.card := by
        by_cases hu : U.Nonempty
        · obtain ⟨w, hw⟩ := hu
          have hc := card_le_card (show G.neighborFinset w ⊆ S \ U from fun x hx =>
            mem_sdiff.2 ⟨hNS w hx, fun hxU => hindep hw hxU ((G.mem_neighborFinset _ _).1 hx)⟩)
          rw [card_sdiff_of_subset hUS] at hc
          have hmin : N.card ≤ (G.neighborFinset w).card := hvmin w (hUS hw); have := card_le_card hUS; omega
        · rw [not_nonempty_iff_eq_empty.1 hu, card_empty, zero_add]; exact card_le_card (hNS v)
      let B : Finset (Finset V) := M ∪ U.image ({·})
      have hBuniq {A D : Finset V} (ha : A ∈ B) (hd : D ∈ B) {x : V} (hxa : x ∈ A) (hxd : x ∈ D) : A = D := by
        rcases mem_union.1 ha with h1 | h1 <;> rcases mem_union.1 hd with h2 | h2
        · exact by_contra fun h => Finset.disjoint_left.1 (hm.2 h1 h2 h) hxa hxd
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 h2; exact ((mem_sdiff.1 (mem_singleton.1 hxd ▸ hz)).2 (mem_biUnion.2 ⟨A, h1, hxa⟩)).elim
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 h1; exact ((mem_sdiff.1 (mem_singleton.1 hxa ▸ hz)).2 (mem_biUnion.2 ⟨D, h2, hxd⟩)).elim
        · obtain ⟨z, _, rfl⟩ := mem_image.1 h1; obtain ⟨w, _, rfl⟩ := mem_image.1 h2
          rw [← mem_singleton.1 hxa, ← mem_singleton.1 hxd]
      let Q := B.image (insert v)
      have hQ C (hC : C ∈ Q) : 2 ≤ C.card ∧ G.IsClique (C : Set V) := by
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
        have hAB : 1 ≤ A.card ∧ A ⊆ N ∧ G.IsClique (A : Set V) := (mem_union.1 hA).elim
          (fun h => let ⟨hc, hs, hcl⟩ := hm.1 A h; ⟨by omega, hs, hcl⟩)
          (fun h => let ⟨x, hx, e⟩ := mem_image.1 h; e ▸ ⟨by simp, singleton_subset_iff.2 (mem_sdiff.1 hx).1, by simp⟩)
        have hva : v ∉ A := fun hv => ((G.mem_neighborFinset _ _).1 (hAB.2.1 hv)).ne rfl
        rw [card_insert_of_notMem hva, coe_insert, isClique_insert]
        exact ⟨by omega, hAB.2.2, fun a ha _ => (G.mem_neighborFinset _ _).1 (hAB.2.1 ha)⟩
      have huniq ⦃C D : Finset V⦄ (hC : C ∈ Q) (hD : D ∈ Q) ⦃a b : V⦄ (hab : a ≠ b)
          (haC : a ∈ C) (hbC : b ∈ C) (haD : a ∈ D) (hbD : b ∈ D) : C = D := by
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hC; obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
        by_cases hav : a = v
        · have hbv : b ≠ v := fun h => hab (hav.trans h.symm)
          exact congrArg (insert v) (hBuniq hA hE ((mem_insert.1 hbC).resolve_left hbv) ((mem_insert.1 hbD).resolve_left hbv))
        · exact congrArg (insert v) (hBuniq hA hE ((mem_insert.1 haC).resolve_left hav) ((mem_insert.1 haD).resolve_left hav))
      have hstar x (hx : G.Adj v x) : Covered Q v x := by
        have hxN : x ∈ N := (G.mem_neighborFinset _ _).2 hx
        obtain ⟨A, hA, hxA⟩ : ∃ A ∈ B, x ∈ A := if hxT : x ∈ T then
          let ⟨A, hA, hxA⟩ := mem_biUnion.1 hxT; ⟨A, mem_union_left _ hA, hxA⟩
        else ⟨{x}, mem_union_right _ (mem_image.2 ⟨x, mem_sdiff.2 ⟨hxN, hxT⟩, rfl⟩), mem_singleton_self x⟩
        exact ⟨insert v A, mem_image_of_mem _ hA, mem_insert_self _ _, mem_insert_of_mem hxA⟩
      have hR ⦃a b : V⦄ (hab : (cliqueRem G Q).Adj a b) : a ∈ S.erase v ∧ b ∈ S.erase v :=
        ⟨mem_erase.2 ⟨fun h => hab.2 (h ▸ hstar _ (h ▸ hab.1)), (hS hab.1).1⟩,
         mem_erase.2 ⟨fun h => hab.symm.2 (h ▸ hstar _ (h ▸ hab.1.symm)), (hS hab.1).2⟩⟩
      obtain ⟨P, hp, hcP⟩ := ih (S.erase v) (erase_ssubset hvS) _ hR
      have hcardQ : Q.card ≤ S.card / 2 := by
        have : Q.card ≤ M.card + U.card := card_image_le.trans ((card_union_le M _).trans (Nat.add_le_add_left card_image_le _))
        omega
      have hFloor : (S.erase v).card * (S.erase v).card / 4 + S.card / 2 = S.card * S.card / 4 := by
        have : (S.erase v).card + 1 = S.card := by rw [card_erase_of_mem hvS]; have := hne.card_pos; omega
        set m := (S.erase v).card; rw [← this]
        rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩ <;> (rw [hq]; ring_nf; omega)
      exact ⟨Q ∪ P, extendPartition hQ huniq hp, (card_union_le _ _).trans (by omega)⟩
    · have : G = ⊥ := by ext a b; exact ⟨fun hab => (hne ⟨a, (hS hab).1⟩).elim, by simp⟩
      exact ⟨∅, this ▸ isCliqueEdgePartition_bot_empty, by simp⟩

lemma denseBound (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hs : 2 ≤ n - (n.choose 2 - G.edgeFinset.card)) :
    ∃ P, G.IsCliqueEdgePartition P ∧ P.card ≤ G.edgeFinset.card - (n - (n.choose 2 - G.edgeFinset.card)).choose 2 + 1 := by
  classical
  let F := (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset
  let C := (F.image (·.out.1))ᶜ
  have hC : G.IsClique (C : Set (Fin n)) := fun u hu v hv huv => by_contra fun h => by
    have hD : s(u, v).out.1 ∈ F.image (·.out.1) := mem_image.2 ⟨_, mem_sdiff.2 ⟨by simpa using huv, by simpa using h⟩, rfl⟩
    rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(u, v)) with h' | h' <;> [exact mem_compl.1 hu (h' ▸ hD); exact mem_compl.1 hv (h' ▸ hD)]
  have hsize : n - (n.choose 2 - G.edgeFinset.card) ≤ C.card := by
    have hcF : F.card = n.choose 2 - G.edgeFinset.card := by
      rw [card_sdiff_of_subset (edgeFinset_mono le_top), card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have : (F.image (·.out.1)).card ≤ F.card := card_image_le
    rw [card_compl, Fintype.card_fin]; omega
  let K := (⊤ : SimpleGraph C).map (Function.Embedding.subtype _)
  have hAdj u v : K.Adj u v ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := by
    rw [show K = _ from rfl, map_adj]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ ⟨a.2, b.2, fun e => hab.ne (Subtype.ext e)⟩,
      fun ⟨hu, hv, hne⟩ => ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => hne (congrArg Subtype.val e), rfl, rfl⟩⟩
  have hKcard : K.edgeFinset.card = C.card.choose 2 := by
    simpa [K] using (card_edgeFinset_map (G := (⊤ : SimpleGraph C)) (f := Function.Embedding.subtype _)).trans
      (by rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe])
  obtain ⟨P, hp, hcard⟩ := (G \ K).exists_isCliqueEdgePartition_card_eq
  have hrem : cliqueRem G {C} = G \ K := by
    ext u v; simp only [cliqueRem, Covered, mem_singleton, exists_eq_left, sdiff_adj, hAdj]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hu, hv, _⟩ => h2 ⟨hu, hv⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hu, hv⟩ => h2 ⟨hu, hv, h1.ne⟩⟩⟩
  have hpart := extendPartition (by simpa using And.intro (by omega : 2 ≤ C.card) hC)
    (fun {_ _} hA hB {_ _} _ _ _ _ _ => (mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) (hrem.symm ▸ hp)
  have hpEdges : P.card = G.edgeFinset.card - C.card.choose 2 := by
    have : P.card = (G \ K).edgeFinset.card := by simpa [← Set.ncard_coe_finset, coe_edgeFinset] using hcard
    rw [this, show (G \ K).edgeFinset = G.edgeFinset \ K.edgeFinset by ext; simp,
      card_sdiff_of_subset (edgeFinset_mono fun u v h => let ⟨hu, hv, hne⟩ := (hAdj u v).1 h; hC hu hv hne), hKcard]
  have := Nat.choose_le_choose 2 hsize
  exact ⟨{C} ∪ P, hpart, (card_union_le {C} P).trans (by simp only [card_singleton]; omega)⟩

end OMA.DenseCliques

def OMA.answer (n k : ℕ) : ℕ :=
  let q := n * (n - 1) / 2 - k; let r := n - q; min (n * n / 4) (k - r * (r - 1) / 2 + 1)

theorem OMA.solution : Erdos1017.erdos_1017.upper_bound.answer = OMA.answer →
    type_of% @Erdos1017.erdos_1017.upper_bound := by
  intro ha n k _ _; rw [ha]; simp only [OMA.answer, ← Nat.choose_two_right]
  refine le_min ((Erdos1017.f_le_iff n k _).2 fun G _ => by
    classical
    simpa only [card_univ, Fintype.card_fin] using
      OMA.DenseCliques.egpPartition univ G fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) ?_
  by_cases hs : n - (n.choose 2 - k) < 2
  · rw [Nat.choose_eq_zero_of_lt hs, Nat.sub_zero]; exact (Erdos1017.f_le n k).trans (by omega)
  · refine (Erdos1017.f_le_iff n k _).2 fun G hG => by
      classical
      have hk : G.edgeFinset.card = k := by simpa [← coe_edgeFinset, Set.ncard_coe_finset] using hG
      simpa [hk] using OMA.DenseCliques.denseBound n G (by omega)
