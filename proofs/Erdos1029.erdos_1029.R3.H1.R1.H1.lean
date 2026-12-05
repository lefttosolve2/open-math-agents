import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Critical diagonal witness existence and asymmetric clique-alteration theorem for
`SimpleGraph.classicalRamsey`: we prove Ramsey's theorem by induction on `a + b` to establish
nonemptiness and positivity of the Ramsey set (giving the critical `(K_a, K_a)`-free witness on
`R(a, a) - 1` vertices), and delete one vertex from each red `a`-clique and blue `b`-clique in a
graph on `Fin M` to produce a `(K_a, K_b)`-free induced subgraph on `M - B` vertices, forcing
`M - B < R(a, b)`.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.Erdos1029R3H1R1H1

private lemma isNClique_map_comap {α β : Type*} (e : α ↪ β) {G : SimpleGraph β} {n : ℕ}
    {s : Finset α} (h : (G.comap e).IsNClique n s) : G.IsNClique n (s.map e) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [card_map, h.card_eq]⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
  exact h.isClique (mem_coe.mpr ha) (mem_coe.mpr hb) fun hab => hxy (congrArg e hab)

private lemma isNClique_map_comap_compl {α β : Type*} (e : α ↪ β) {G : SimpleGraph β} {n : ℕ}
    {s : Finset α} (h : (G.comap e)ᶜ.IsNClique n s) : Gᶜ.IsNClique n (s.map e) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [card_map, h.card_eq]⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
  exact ⟨hxy, (h.isClique (mem_coe.mpr ha) (mem_coe.mpr hb) fun hab => hxy (congrArg e hab)).2⟩

private lemma cliqueFree_comap {α β : Type*} (e : α ↪ β) {G : SimpleGraph β} {n : ℕ}
    (h : G.CliqueFree n) : (G.comap e).CliqueFree n :=
  fun s hs => h (s.map e) (isNClique_map_comap e hs)

private lemma cliqueFree_comap_compl {α β : Type*} (e : α ↪ β) {G : SimpleGraph β} {n : ℕ}
    (h : Gᶜ.CliqueFree n) : (G.comap e)ᶜ.CliqueFree n :=
  fun s hs => h (s.map e) (isNClique_map_comap_compl e hs)

private lemma ramsey_exists_aux : ∀ k a b : ℕ, a + b = k →
    ∃ N : ℕ, ∀ C : SimpleGraph (Fin N), ¬ C.CliqueFree a ∨ ¬ Cᶜ.CliqueFree b := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, fun C => Or.inl (IsNClique.not_cliqueFree ((isNClique_empty (G := C)).mpr rfl))⟩
  | succ k ih =>
    intro a b hab
    cases a with
    | zero =>
      exact ⟨0, fun C => Or.inl (IsNClique.not_cliqueFree ((isNClique_empty (G := C)).mpr rfl))⟩
    | succ a' =>
      cases b with
      | zero =>
        exact ⟨0, fun C => Or.inr (IsNClique.not_cliqueFree ((isNClique_empty (G := Cᶜ)).mpr rfl))⟩
      | succ b' =>
        obtain ⟨N₁, hN₁⟩ := ih a' (b' + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (a' + 1) b' (by omega)
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        let v₀ : Fin (N₁ + N₂ + 1) := ⟨0, Nat.succ_pos _⟩
        let R := (univ.erase v₀).filter (C.Adj v₀)
        let B := (univ.erase v₀).filter fun x => ¬ C.Adj v₀ x
        have hRB : R.card + B.card = N₁ + N₂ := by
          dsimp only [R, B]
          rw [card_filter_add_card_filter_not (C.Adj v₀), card_erase_of_mem (mem_univ v₀),
            card_univ, Fintype.card_fin]
          omega
        by_cases hR : N₁ ≤ R.card
        · obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hR
          let eqv : T ≃ Fin N₁ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hTcard)
          let e : Fin N₁ ↪ Fin (N₁ + N₂ + 1) :=
            eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
          rcases hN₁ (C.comap e) with h1 | h2
          · left
            unfold CliqueFree at h1
            push Not at h1
            obtain ⟨s, hs⟩ := h1
            have hmap := isNClique_map_comap e hs
            have hv₀ : v₀ ∉ s.map e := by
              intro hm
              obtain ⟨i, _, hi⟩ := mem_map.mp hm
              exact (mem_erase.mp (mem_filter.mp (hTR (hi ▸ (eqv.symm i).property))).1).1 rfl
            have hadj : ∀ x ∈ s.map e, C.Adj v₀ x := by
              intro x hx
              obtain ⟨i, _, rfl⟩ := mem_map.mp hx
              exact (mem_filter.mp (hTR (eqv.symm i).property)).2
            refine IsNClique.not_cliqueFree (s := insert v₀ (s.map e)) ⟨?_, ?_⟩
            · intro x hx y hy hxy
              rw [coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · exact hadj y (mem_coe.mp hy)
              · exact (hadj x (mem_coe.mp hx)).symm
              · exact hmap.isClique hx hy hxy
            · rw [card_insert_of_notMem hv₀, hmap.card_eq]
          · exact Or.inr fun hf => h2 (cliqueFree_comap_compl e hf)
        · have hB : N₂ ≤ B.card := by omega
          obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hB
          let eqv : T ≃ Fin N₂ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hTcard)
          let e : Fin N₂ ↪ Fin (N₁ + N₂ + 1) :=
            eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
          rcases hN₂ (C.comap e) with h1 | h2
          · exact Or.inl fun hf => h1 (cliqueFree_comap e hf)
          · right
            unfold CliqueFree at h2
            push Not at h2
            obtain ⟨s, hs⟩ := h2
            have hmap := isNClique_map_comap_compl e hs
            have hv₀ : v₀ ∉ s.map e := by
              intro hm
              obtain ⟨i, _, hi⟩ := mem_map.mp hm
              exact (mem_erase.mp (mem_filter.mp (hTB (hi ▸ (eqv.symm i).property))).1).1 rfl
            have hadj : ∀ x ∈ s.map e, Cᶜ.Adj v₀ x := by
              intro x hx
              obtain ⟨i, _, rfl⟩ := mem_map.mp hx
              have hmem := mem_filter.mp (hTB (eqv.symm i).property)
              exact ⟨(mem_erase.mp hmem.1).1.symm, hmem.2⟩
            refine IsNClique.not_cliqueFree (s := insert v₀ (s.map e)) ⟨?_, ?_⟩
            · intro x hx y hy hxy
              rw [coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · exact hadj y (mem_coe.mp hy)
              · exact (hadj x (mem_coe.mp hx)).symm
              · exact hmap.isClique hx hy hxy
            · rw [card_insert_of_notMem hv₀, hmap.card_eq]

private lemma ramsey_set_nonempty (a b : ℕ) :
    { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ }.Nonempty := by
  obtain ⟨N, hN⟩ := ramsey_exists_aux (a + b) a b rfl
  refine ⟨N, fun C => ?_⟩
  rcases hN C with h1 | h2
  · exact Or.inl ((not_cliqueFree_iff_top_isContained a).mp h1)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained b).mp h2)

private lemma classicalRamsey_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ SimpleGraph.classicalRamsey a b := by
  have hmem := Nat.sInf_mem (ramsey_set_nonempty a b)
  change ∀ C : SimpleGraph (Fin (SimpleGraph.classicalRamsey a b)),
    (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ at hmem
  by_contra hlt
  have h0 : SimpleGraph.classicalRamsey a b = 0 := by omega
  rw [h0] at hmem
  rcases hmem (⊥ : SimpleGraph (Fin 0)) with h1 | h2
  · have hnf := (not_cliqueFree_iff_top_isContained a).mpr h1
    unfold CliqueFree at hnf
    push Not at hnf
    obtain ⟨s, hs⟩ := hnf
    have hle : s.card ≤ 0 := (card_le_univ s).trans_eq (Fintype.card_fin 0)
    have hcard := hs.card_eq
    omega
  · have hnf := (not_cliqueFree_iff_top_isContained b).mpr h2
    unfold CliqueFree at hnf
    push Not at hnf
    obtain ⟨s, hs⟩ := hnf
    have hle : s.card ≤ 0 := (card_le_univ s).trans_eq (Fintype.card_fin 0)
    have hcard := hs.card_eq
    omega

end OMA.Erdos1029R3H1R1H1

open OMA.Erdos1029R3H1R1H1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  constructor
  · intro a ha
    have hpos := classicalRamsey_pos a a ha ha
    refine ⟨hpos, ?_⟩
    have hnot : SimpleGraph.classicalRamsey a a - 1 ∉
        { n : ℕ | ∀ C : SimpleGraph (Fin n),
          (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin a)).IsContained Cᶜ } := by
      intro hmem
      have hle : SimpleGraph.classicalRamsey a a ≤ SimpleGraph.classicalRamsey a a - 1 :=
        Nat.sInf_le hmem
      omega
    simp only [Set.mem_ofPred_eq, not_forall, not_or] at hnot
    obtain ⟨H, h1, h2⟩ := hnot
    exact ⟨H,
      by by_contra h; exact h1 ((not_cliqueFree_iff_top_isContained a).mp h),
      by by_contra h; exact h2 ((not_cliqueFree_iff_top_isContained a).mp h)⟩
  · intro M B a b G ha hb hbad
    by_cases hMB : M ≤ B
    · rw [Nat.sub_eq_zero_of_le hMB]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (classicalRamsey_pos a b ha hb)
    · let z : Fin M := ⟨0, by omega⟩
      let R : Finset (Finset (Fin M)) :=
        ((Finset.univ : Finset (Fin M)).powersetCard a).filter fun S : Finset (Fin M) =>
          G.IsClique (S : Set (Fin M))
      let B' : Finset (Finset (Fin M)) :=
        ((Finset.univ : Finset (Fin M)).powersetCard b).filter fun S : Finset (Fin M) =>
          Gᶜ.IsClique (S : Set (Fin M))
      let pick : Finset (Fin M) → Fin M := fun S => if h : S.Nonempty then Classical.choose h else z
      have hpick : ∀ S : Finset (Fin M), S.Nonempty → pick S ∈ S := fun S h => by
        simp only [pick, dif_pos h]
        exact Classical.choose_spec h
      let D := R.image pick ∪ B'.image pick
      have hD : D.card ≤ B :=
        (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans hbad)
      let U := (univ : Finset (Fin M)) \ D
      have hU : M - B ≤ U.card := by
        dsimp only [U]
        rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
        omega
      obtain ⟨W, hWU, hWcard⟩ := Finset.exists_subset_card_eq hU
      let eqv : W ≃ Fin (M - B) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hWcard)
      let e : Fin (M - B) ↪ Fin M := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hHred : (G.comap e).CliqueFree a := by
        intro s hs
        have hmap := isNClique_map_comap e hs
        have hmemR : s.map e ∈ R :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hmap.card_eq⟩, hmap.isClique⟩
        have hne : (s.map e).Nonempty := card_pos.mp (by rw [hmap.card_eq]; omega)
        obtain ⟨i, _, hi⟩ := mem_map.mp (hpick _ hne)
        exact (mem_sdiff.mp (hWU (hi ▸ (eqv.symm i).property))).2
          (mem_union_left _ (mem_image_of_mem pick hmemR))
      have hHblue : (G.comap e)ᶜ.CliqueFree b := by
        intro s hs
        have hmap := isNClique_map_comap_compl e hs
        have hmemB : s.map e ∈ B' :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hmap.card_eq⟩, hmap.isClique⟩
        have hne : (s.map e).Nonempty := card_pos.mp (by rw [hmap.card_eq]; omega)
        obtain ⟨i, _, hi⟩ := mem_map.mp (hpick _ hne)
        exact (mem_sdiff.mp (hWU (hi ▸ (eqv.symm i).property))).2
          (mem_union_right _ (mem_image_of_mem pick hmemB))
      by_contra hle
      push Not at hle
      have hmem := Nat.sInf_mem (ramsey_set_nonempty a b)
      change ∀ C : SimpleGraph (Fin (SimpleGraph.classicalRamsey a b)),
        (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ at hmem
      rcases hmem ((G.comap e).comap (Fin.castLEEmb hle)) with h1 | h2
      · exact (not_cliqueFree_iff_top_isContained a).mpr h1
          (cliqueFree_comap (Fin.castLEEmb hle) hHred)
      · exact (not_cliqueFree_iff_top_isContained b).mpr h2
          (cliqueFree_comap_compl (Fin.castLEEmb hle) hHblue)
