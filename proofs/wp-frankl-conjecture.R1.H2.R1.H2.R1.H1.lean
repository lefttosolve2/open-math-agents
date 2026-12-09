import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1_H2_R1

-- Small-member and intersection-closed arguments adapted from the merged
-- proofs/wp-frankl-conjecture.R1.H1.lean by @nnkostov and
-- proofs/wp-frankl-conjecture.R1.H2.R1.H1.lean by @Oceanswave (Apache-2.0).

open scoped Classical

private theorem smallMember {n : ℕ} (F : Finset (Finset (Fin n)))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (x y : Fin n) (hxy : {x, y} ∈ F) :
    ∃ a, F.card ≤ 2 * (F.filter fun A ↦ a ∈ A).card := by
  let X := F.filter fun A ↦ x ∈ A
  let Y := F.filter fun A ↦ y ∈ A
  have hinj : (F.filter fun A ↦ x ∉ A ∧ y ∉ A).card ≤ (X ∩ Y).card := by
    refine Finset.card_le_card_of_injOn (· ∪ {x, y}) (fun A hA ↦ ?_) (fun A hA B hB hAB ↦ ?_)
    · simp only [X, Y, Finset.mem_coe, Finset.mem_filter, Finset.mem_inter] at hA ⊢
      have := hU A hA.1 _ hxy
      exact ⟨⟨this, by simp⟩, this, by simp⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
      ext z
      have h := Finset.ext_iff.mp hAB z
      by_cases hzx : z = x
      · subst z
        simp_all
      by_cases hzy : z = y
      · subst z
        simp_all
      simpa [hzx, hzy] using h
  have h := Finset.card_union_add_card_inter X Y
  have h3 := (Finset.card_le_card (show F ⊆ X ∪ Y ∪ F.filter fun A ↦ x ∉ A ∧ y ∉ A from
    fun A hA ↦ by simp only [X, Y, Finset.mem_union, Finset.mem_filter]; tauto)).trans
    (Finset.card_union_le _ _)
  by_contra! hc
  have : 2 * X.card < F.card := hc x
  have : 2 * Y.card < F.card := hc y
  omega

private theorem interClosed {n : ℕ} (F : Finset (Finset (Fin n)))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) :
    ∃ a, F.card ≤ 2 * (F.filter fun A ↦ a ∈ A).card := by
  obtain ⟨A₀, hA₀, hne₀⟩ := hne
  let G := F.filter fun A ↦ A.Nonempty
  obtain ⟨M, hMG, hmin⟩ := Finset.exists_min_image G Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, hne₀⟩⟩
  obtain ⟨hMF, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hMG
  have disj : ∀ A ∈ F, a ∉ A → Disjoint A M := by
    intro A hAF hna
    apply Finset.disjoint_left.mpr
    intro b hbA hbM
    have hmem : A ∩ M ∈ G :=
      Finset.mem_filter.mpr ⟨hI _ hAF _ hMF, b, Finset.mem_inter.mpr ⟨hbA, hbM⟩⟩
    have hlt : A ∩ M ⊂ M := (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
      ⟨a, ha, fun h ↦ hna (Finset.mem_inter.mp h).1⟩
    exact (Finset.card_lt_card hlt).not_ge (hmin _ hmem)
  have hle : (F.filter fun A ↦ a ∉ A).card ≤ (F.filter fun A ↦ a ∈ A).card := by
    refine Finset.card_le_card_of_injOn (· ∪ M) ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr
        ⟨hU _ (Finset.mem_filter.mp hA).1 _ hMF, Finset.mem_union_right _ ha⟩
    · intro A hA B hB he
      obtain ⟨hAF, hnA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBF, hnB⟩ := Finset.mem_filter.mp hB
      ext b
      have hb := Finset.ext_iff.mp he b
      simp only [Finset.mem_union] at hb
      have dA : b ∈ A → b ∉ M := fun hb ↦ Finset.disjoint_left.mp (disj _ hAF hnA) hb
      have dB : b ∈ B → b ∉ M := fun hb ↦ Finset.disjoint_left.mp (disj _ hBF hnB) hb
      tauto
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun A ↦ a ∈ A)
  exact ⟨a, by omega⟩

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h α F hU hne _ _
  classical
  let profile (x : α) : Finset ↥F := Finset.univ.filter fun A ↦ x ∈ A.val
  let P := {s : Finset ↥F // s.Nonempty ∧ ∃ x, profile x = s}
  let n := Fintype.card P
  let u : Fin n ≃ P := (Fintype.equivFin P).symm
  let rep (i : Fin n) : α := (u i).property.2.choose
  have hrep (i : Fin n) : profile (rep i) = (u i).val := (u i).property.2.choose_spec
  have represented (x : α) (A : Set α) (hAF : A ∈ F) (hx : x ∈ A) :
      ∃ i, profile (rep i) = profile x := by
    have hs : (profile x).Nonempty := ⟨⟨A, hAF⟩, by simpa [profile] using hx⟩
    let s : P := ⟨profile x, hs, x, rfl⟩
    exact ⟨u.symm s, (hrep _).trans (congrArg Subtype.val (u.apply_symm_apply s))⟩
  let enc (A : Set α) := Finset.univ.filter fun i : Fin n ↦ rep i ∈ A
  have enc_mem (A : Set α) (i : Fin n) : i ∈ enc A ↔ rep i ∈ A := by simp [enc]
  have same {x y : α} (he : profile x = profile y) (A : Set α) (hA : A ∈ F) :
      x ∈ A ↔ y ∈ A := by
    simpa [profile] using Finset.ext_iff.mp he (⟨A, hA⟩ : ↥F)
  have inj : Set.InjOn enc (↑F : Set (Set α)) := by
    intro A hA B hB he
    have sub (C D : Set α) (hC : C ∈ F) (hD : D ∈ F) (heq : enc C = enc D) : C ⊆ D := by
      intro x hx
      obtain ⟨i, hi⟩ := represented x C hC hx
      have hci := (enc_mem C i).mpr ((same hi C hC).mpr hx)
      rw [heq] at hci
      exact (same hi D hD).mp ((enc_mem D i).mp hci)
    exact Set.Subset.antisymm (sub A B hA hB he) (sub B A hB hA he.symm)
  let G := insert (∅ : Finset (Fin n)) (F.image enc)
  have memG (A : Set α) (hA : A ∈ F) : enc A ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA)
  have unionG : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA
    · simpa using hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · rw [Finset.union_empty]
      exact Finset.mem_insert_of_mem hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    have he : enc (C ∪ D) = enc C ∪ enc D := by ext i; simp [enc]
    exact he ▸ memG _ (hU C hC D hD)
  have nonemptyG : ∃ A ∈ G, A.Nonempty := by
    obtain ⟨A, hA, x, hx⟩ := hne
    obtain ⟨i, hi⟩ := represented x A hA hx
    exact ⟨_, memG A hA, i, (enc_mem A i).mpr ((same hi A hA).mpr hx)⟩
  have coverG (i : Fin n) : ∃ A ∈ G, i ∈ A := by
    obtain ⟨A, hA⟩ := (u i).property.1
    rw [← hrep] at hA
    exact ⟨_, memG A.val A.property, (enc_mem _ i).mpr (by simpa [profile] using hA)⟩
  have sepG (i j : Fin n) (hneij : i ≠ j) :
      ∃ A ∈ G, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A) := by
    by_contra hnone
    apply hneij
    apply u.injective
    apply Subtype.ext
    rw [← hrep, ← hrep]
    ext A
    simp only [profile, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm := memG A.val A.property
    have hn : ¬ ((i ∈ enc A.val ∧ j ∉ enc A.val) ∨ (j ∈ enc A.val ∧ i ∉ enc A.val)) :=
      fun hd ↦ hnone ⟨_, hm, hd⟩
    simp only [enc_mem] at hn
    tauto
  have frequent : ∃ i, G.card ≤ 2 * (G.filter fun A ↦ i ∈ A).card := by
    by_cases hs : ∀ A ∈ G, A = ∅ ∨ 3 ≤ A.card
    · by_cases hi : ∃ A ∈ G, ∃ B ∈ G, A ∩ B ∉ G
      · exact h n G (Finset.mem_insert_self _ _) unionG nonemptyG coverG sepG hs hi
      · exact interClosed G unionG nonemptyG (fun A hA B hB ↦ by
          by_contra hn
          exact hi ⟨A, hA, B, hB, hn⟩)
    · push Not at hs
      obtain ⟨A, hA, hn, hc⟩ := hs
      have hp := Finset.card_pos.mpr hn
      rcases (show A.card = 1 ∨ A.card = 2 by omega) with h1 | h2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact smallMember G unionG x x (by simpa using hA)
      · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact smallMember G unionG x y hA
  obtain ⟨i, hi⟩ := frequent
  refine ⟨rep i, ?_⟩
  have hc : F.card ≤ G.card := by
    rw [← Finset.card_image_of_injOn inj]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  have hf : (G.filter fun A ↦ i ∈ A).card ≤ (F.filter fun A ↦ rep i ∈ A).card := by
    simp only [G, Finset.filter_insert, Finset.notMem_empty, if_false, Finset.filter_image, enc_mem]
    exact Finset.card_image_le
  omega
