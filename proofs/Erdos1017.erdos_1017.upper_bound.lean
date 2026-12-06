import FormalConjectures.ErdosProblems.«1017»
import Mathlib

section
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

private def MIn (G : SimpleGraph V) (N : Finset V) (M : Finset (Finset V)) : Prop :=
  (∀ A ∈ M, #A = 2 ∧ A ⊆ N ∧ G.IsClique (A : Set V)) ∧ (M : Set (Finset V)).PairwiseDisjoint id

private lemma maxM (G : SimpleGraph V) (N : Finset V) :
    ∃ M, MIn G N M ∧ ∀ ⦃x y⦄, x ∈ N \ M.biUnion id → y ∈ N \ M.biUnion id → ¬ G.Adj x y := by
  let F := N.powerset.powerset.filter (MIn G N)
  obtain ⟨M, hM, hmax⟩ := F.exists_max_image card ⟨∅, by simp [F, MIn]⟩
  have hm := (mem_filter.1 hM).2
  refine ⟨M, hm, fun x y hx hy hxy => ?_⟩
  obtain ⟨hxN, hxM⟩ := mem_sdiff.1 hx; obtain ⟨hyN, hyM⟩ := mem_sdiff.1 hy
  let A : Finset V := {x, y}
  have hAM : A ∉ M := fun ha => hxM (mem_biUnion.2 ⟨A, ha, by simp [A]⟩)
  have hM' : MIn G N (insert A M) := by
    refine ⟨fun B hB => (mem_insert.1 hB).elim (fun h => h ▸ ⟨card_pair hxy.ne, insert_subset hxN (singleton_subset_iff.2 hyN),
        by simpa [A] using isClique_pair.2 fun _ => hxy⟩) (hm.1 B), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hAM]
    exact ⟨hm.2, fun B hB => disjoint_left.2 fun z hz hzB => by
      have hzM : z ∈ M.biUnion id := mem_biUnion.2 ⟨B, hB, hzB⟩
      rcases mem_insert.1 hz with rfl | hz
      · exact hxM hzM
      · exact hyM (mem_singleton.1 hz ▸ hzM)⟩
  have := hmax _ (mem_filter.2 ⟨mem_powerset.2 fun B hB => mem_powerset.2 (hM'.1 B hB).2.1, hM'⟩)
  rw [card_insert_of_notMem hAM] at this; omega

private def Cov (Q : Finset (Finset V)) (a b : V) : Prop := ∃ C ∈ Q, a ∈ C ∧ b ∈ C

private def cRem (G : SimpleGraph V) (Q : Finset (Finset V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ Cov Q a b
  symm.symm _ _ h := ⟨h.1.symm, fun ⟨C, hC, hb, ha⟩ => h.2 ⟨C, hC, ha, hb⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma extPart {G : SimpleGraph V} {P Q : Finset (Finset V)}
    (hQ : ∀ C ∈ Q, 2 ≤ #C ∧ G.IsClique (C : Set V))
    (huniq : ∀ ⦃C D⦄, C ∈ Q → D ∈ Q → ∀ ⦃a b⦄, a ≠ b → a ∈ C → b ∈ C → a ∈ D → b ∈ D → C = D)
    (hP : (cRem G Q).IsCliqueEdgePartition P) : G.IsCliqueEdgePartition (Q ∪ P) := by
  refine ⟨fun C hC => (mem_union.1 hC).elim (hQ C) fun h => ⟨(hP.1 C h).1, fun _ ha _ hb hab => ((hP.1 C h).2 ha hb hab).1⟩, fun a b hab => ?_⟩
  by_cases h : Cov Q a b
  · obtain ⟨C, hC, ha, hb⟩ := h
    exact ⟨C, ⟨mem_union_left _ hC, ha, hb⟩, fun D ⟨hD, hDa, hDb⟩ => (mem_union.1 hD).elim
      (fun hD => huniq hD hC hab.ne hDa hDb ha hb) (fun hD => False.elim (((hP.1 D hD).2 hDa hDb hab.ne).2 ⟨C, hC, ha, hb⟩))⟩
  · obtain ⟨C, ⟨hC, ha, hb⟩, hC'⟩ := hP.2 a b ⟨hab, h⟩
    exact ⟨C, ⟨mem_union_right _ hC, ha, hb⟩, fun D ⟨hD, hDa, hDb⟩ => (mem_union.1 hD).elim (fun hD => False.elim (h ⟨D, hD, hDa, hDb⟩)) (fun hD => hC' D ⟨hD, hDa, hDb⟩)⟩

private lemma egp [Fintype V] (S : Finset V) (G : SimpleGraph V) (hS : ∀ ⦃a b⦄, G.Adj a b → a ∈ S ∧ b ∈ S) :
    ∃ P, G.IsCliqueEdgePartition P ∧ #P ≤ #S * #S / 4 := by
  induction S using strongInductionOn generalizing G with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (fun x => #(G.neighborFinset x)) hne
      let N := G.neighborFinset v
      have hNS x : G.neighborFinset x ⊆ S := fun _ hy => (hS ((G.mem_neighborFinset _ _).1 hy)).2
      obtain ⟨M, hm, hindep⟩ := maxM G N
      let T := M.biUnion id; let U := N \ T
      have hTN : T ⊆ N := fun _ hx => by obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hx; exact (hm.1 A hA).2.1 hxA
      have hTS : #T = 2 * #M := by
        rw [show T = M.biUnion id from rfl, card_biUnion hm.2]
        exact (sum_congr rfl fun A hA => (hm.1 A hA).1).trans (by simp [Nat.mul_comm])
      have hsplit : #U + #T = #N := card_sdiff_add_card_eq_card hTN
      have hUS : U ⊆ S := sdiff_subset.trans (hNS v)
      have hbound : #U + #N ≤ #S := by
        by_cases hu : U.Nonempty
        · obtain ⟨w, hw⟩ := hu
          have hcard := card_le_card (show G.neighborFinset w ⊆ S \ U from fun x hx =>
            mem_sdiff.2 ⟨hNS w hx, fun hxU => hindep hw hxU ((G.mem_neighborFinset _ _).1 hx)⟩)
          rw [card_sdiff_of_subset hUS] at hcard
          have hmin : #N ≤ #(G.neighborFinset w) := hvmin w (hUS hw)
          have := card_le_card hUS; omega
        · rw [not_nonempty_iff_eq_empty.1 hu, card_empty, zero_add]; exact card_le_card (hNS v)
      let B : Finset (Finset V) := M ∪ U.image ({·})
      have hBuniq {A D} (ha : A ∈ B) (hd : D ∈ B) {x} (hxa : x ∈ A) (hxd : x ∈ D) : A = D := by
        have inc {C} (hC : C ∈ M) (hxC : x ∈ C) (hxU : x ∈ U) : False := (mem_sdiff.1 hxU).2 (mem_biUnion.2 ⟨C, hC, hxC⟩)
        rcases mem_union.1 ha with hmA | huA <;> rcases mem_union.1 hd with hmD | huD
        · exact by_contra fun h => disjoint_left.1 (hm.2 hmA hmD h) hxa hxd
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 huD; exact (inc hmA hxa (mem_singleton.1 hxd ▸ hz)).elim
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 huA; exact (inc hmD hxd (mem_singleton.1 hxa ▸ hz)).elim
        · obtain ⟨_, _, rfl⟩ := mem_image.1 huA; obtain ⟨_, _, rfl⟩ := mem_image.1 huD; rw [← mem_singleton.1 hxa, ← mem_singleton.1 hxd]
      let Q := B.image (insert v)
      have hQ C (hC : C ∈ Q) : 2 ≤ #C ∧ G.IsClique (C : Set V) := by
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
        have hAB : 1 ≤ #A ∧ A ⊆ N ∧ G.IsClique (A : Set V) := (mem_union.1 hA).elim
          (fun h => let ⟨hc, hs, hcl⟩ := hm.1 A h; ⟨by omega, hs, hcl⟩)
          (fun h => by obtain ⟨x, hx, rfl⟩ := mem_image.1 h; exact ⟨by simp, singleton_subset_iff.2 (mem_sdiff.1 hx).1, by simp⟩)
        have hva : v ∉ A := fun hv => ((G.mem_neighborFinset _ _).1 (hAB.2.1 hv)).ne rfl
        rw [card_insert_of_notMem hva, coe_insert, isClique_insert]
        exact ⟨by omega, hAB.2.2, fun a ha _ => (G.mem_neighborFinset _ _).1 (hAB.2.1 ha)⟩
      have huniq ⦃C D⦄ (hC : C ∈ Q) (hD : D ∈ Q) ⦃a b⦄ (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C) (haD : a ∈ D) (hbD : b ∈ D) : C = D := by
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hC; obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
        by_cases hav : a = v
        · have hbv : b ≠ v := fun h => hab (hav.trans h.symm)
          exact congrArg (insert v) (hBuniq hA hE ((mem_insert.1 hbC).resolve_left hbv) ((mem_insert.1 hbD).resolve_left hbv))
        · exact congrArg (insert v) (hBuniq hA hE ((mem_insert.1 haC).resolve_left hav) ((mem_insert.1 haD).resolve_left hav))
      have hstar x (hx : G.Adj v x) : Cov Q v x := by
        obtain ⟨A, hA, hxA⟩ : ∃ A ∈ B, x ∈ A := by
          by_cases hxT : x ∈ T
          · obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hxT; exact ⟨A, mem_union_left _ hA, hxA⟩
          · exact ⟨{x}, mem_union_right _ (mem_image.2 ⟨x, mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hx, hxT⟩, rfl⟩), mem_singleton_self x⟩
        exact ⟨insert v A, mem_image_of_mem _ hA, mem_insert_self _ _, mem_insert_of_mem hxA⟩
      have hR ⦃a b⦄ (hab : (cRem G Q).Adj a b) : a ∈ S.erase v ∧ b ∈ S.erase v := by
        obtain ⟨ha, hb⟩ := hS hab.1
        refine ⟨mem_erase.2 ⟨?_, ha⟩, mem_erase.2 ⟨?_, hb⟩⟩
        · rintro rfl; exact hab.2 (hstar _ hab.1)
        · rintro rfl; exact hab.symm.2 (hstar _ hab.1.symm)
      obtain ⟨P, hp, hcP⟩ := ih (S.erase v) (erase_ssubset hvS) _ hR
      have hcardQ : #Q ≤ #S / 2 := by
        have : #Q ≤ #M + #U := card_image_le.trans ((card_union_le M _).trans (Nat.add_le_add_left card_image_le _))
        omega
      have hsucc : #(S.erase v) + 1 = #S := by rw [card_erase_of_mem hvS]; have := hne.card_pos; omega
      have hFloor : #(S.erase v) * #(S.erase v) / 4 + #S / 2 = #S * #S / 4 := by
        set m := #(S.erase v); rw [← hsucc]
        rcases (by omega : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1) with hm' | hm' <;> rw [hm'] <;> ring_nf <;> omega
      exact ⟨Q ∪ P, extPart hQ huniq hp, (card_union_le _ _).trans (by omega)⟩
    · have hG0 : G = ⊥ := by ext a b; exact ⟨fun hab => by simpa [not_nonempty_iff_eq_empty.1 hne] using (hS hab).1, by simp⟩
      subst G; exact ⟨∅, isCliqueEdgePartition_bot_empty, by simp⟩

private lemma denseBd (n : ℕ) (G : SimpleGraph (Fin n)) (hs : 2 ≤ n - (n.choose 2 - #G.edgeFinset)) :
    ∃ P, G.IsCliqueEdgePartition P ∧ #P ≤ #G.edgeFinset - (n - (n.choose 2 - #G.edgeFinset)).choose 2 + 1 := by
  let F := (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset
  let C := (F.image fun e => e.out.1)ᶜ
  have hC : G.IsClique (C : Set (Fin n)) := fun u hu v hv huv => by_contra fun h => by
    have hD : s(u, v).out.1 ∈ F.image fun e => e.out.1 := mem_image.2 ⟨_, mem_sdiff.2 ⟨by simpa using huv, by simpa using h⟩, rfl⟩
    rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(u, v)) with heq | heq
    · exact mem_compl.1 hu (heq ▸ hD)
    · exact mem_compl.1 hv (heq ▸ hD)
  have hsize : n - (n.choose 2 - #G.edgeFinset) ≤ #C := by
    have hcF : #F = n.choose 2 - #G.edgeFinset := by rw [card_sdiff_of_subset (edgeFinset_mono le_top), card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have : #(F.image fun e => e.out.1) ≤ #F := card_image_le
    rw [card_compl, Fintype.card_fin]; omega
  let K := (⊤ : SimpleGraph C).map (Function.Embedding.subtype _)
  have hAdj u v : K.Adj u v ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := by
    rw [show K = _ from rfl, map_adj]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ ⟨a.2, b.2, fun e => hab.ne (Subtype.ext e)⟩,
      fun ⟨hu, hv, hne⟩ => ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => hne (congrArg Subtype.val e), rfl, rfl⟩⟩
  have hKG : K ≤ G := fun u v h => let ⟨hu, hv, hne⟩ := (hAdj u v).1 h; hC hu hv hne
  have hKcard : #K.edgeFinset = (#C).choose 2 := by
    simpa [K] using (card_edgeFinset_map (G := (⊤ : SimpleGraph C)) (f := Function.Embedding.subtype _)).trans (by rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe])
  obtain ⟨P, hp, hcard⟩ := (G \ K).exists_isCliqueEdgePartition_card_eq
  have hrem : cRem G {C} = G \ K := by
    ext u v; simp only [cRem, Cov, mem_singleton, exists_eq_left, sdiff_adj, hAdj]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hu, hv, _⟩ => h2 ⟨hu, hv⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hu, hv⟩ => h2 ⟨hu, hv, h1.ne⟩⟩⟩
  have hpart : G.IsCliqueEdgePartition ({C} ∪ P) :=
    extPart (by simpa using And.intro (by omega : 2 ≤ #C) hC) (fun {_ _} hA hB {_ _} _ _ _ _ _ => (mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) (hrem.symm ▸ hp)
  have hpEdges : #P = #G.edgeFinset - (#C).choose 2 := by
    have : #P = #(G \ K).edgeFinset := by simpa [← Set.ncard_coe_finset, coe_edgeFinset] using hcard
    rw [this, show (G \ K).edgeFinset = G.edgeFinset \ K.edgeFinset by ext; simp, card_sdiff_of_subset (edgeFinset_mono hKG), hKcard]
  have := Nat.choose_le_choose 2 hsize
  exact ⟨{C} ∪ P, hpart, (card_union_le {C} P).trans (by simp only [card_singleton]; omega)⟩

def OMA.answer (n k : ℕ) : ℕ :=
  let q := n * (n - 1) / 2 - k
  let r := n - q
  min (n * n / 4) (k - r * (r - 1) / 2 + 1)

theorem OMA.solution : Erdos1017.erdos_1017.upper_bound.answer = OMA.answer →
    type_of% @Erdos1017.erdos_1017.upper_bound := fun ha n k _ _ => by
  rw [ha]; simp only [OMA.answer, ← Nat.choose_two_right]
  refine le_min ((Erdos1017.f_le_iff n k _).2 fun G _ => by simpa only [card_univ, Fintype.card_fin] using egp univ G fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) ?_
  by_cases hs : n - (n.choose 2 - k) < 2
  · rw [Nat.choose_eq_zero_of_lt hs, Nat.sub_zero]; exact (Erdos1017.f_le n k).trans (by omega)
  · refine (Erdos1017.f_le_iff n k _).2 fun G hG => by
      have hk : #G.edgeFinset = k := by simpa [← coe_edgeFinset, Set.ncard_coe_finset] using hG
      simpa [hk] using denseBd n G (by omega)

end
