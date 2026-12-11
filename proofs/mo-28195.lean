import OMAStatements.S_mo_28195

open OMA.S_mo_28195

private lemma mem_words (M : ℕ) : ∀ (L : ℕ) (w : Word M L), w ∈ words M L
  | 0, w => by
    simp only [words, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | L + 1, w => by
    simp only [words, List.mem_flatMap, List.mem_map]
    refine ⟨w 0, List.mem_finRange _, fun i => w i.succ, mem_words M L _, ?_⟩
    exact Fin.cons_self_tail w

private lemma search_subset {M L : ℕ} (p : ℕ) :
    ∀ (xs : List (Word M L)) (u : Finset (Word M L)), search p xs u ⊆ u
  | [], _ => Finset.empty_subset _
  | x :: xs, u => by
    simp only [search]
    split_ifs with h1 h2
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact h1.1
      · exact Finset.filter_subset _ u (search_subset p xs (neighbors p x u) hy')
    · exact search_subset p xs u
    · exact search_subset p xs u

private lemma search_good {M L : ℕ} (p : ℕ) :
    ∀ (xs : List (Word M L)) (u : Finset (Word M L)), good p (search p xs u)
  | [], _ => fun _ hx => absurd hx (Finset.notMem_empty _)
  | x :: xs, u => by
    simp only [search]
    split_ifs with h1 h2
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h1.2
        · exact (Finset.mem_filter.mp (search_subset p xs (neighbors p y u) hz')).2.2.1
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (Finset.mem_filter.mp (search_subset p xs (neighbors p z u) hy')).2.2.2
        · exact search_good p xs (neighbors p x u) y hy' z hz'
    · exact search_good p xs u
    · exact search_good p xs u

private lemma search_max {M L : ℕ} (p : ℕ) :
    ∀ (xs : List (Word M L)) (u t : Finset (Word M L)),
      good p t → t ⊆ u → (∀ y ∈ t, y ∈ xs) → t.card ≤ (search p xs u).card
  | [], _, t, _, _, hmem => by
    have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by simpa using hmem y hy)
    rw [ht]
    simp
  | x :: xs, u, t, hgood, hsub, hmem => by
    by_cases hxt : x ∈ t
    · have hxu : x ∈ u := hsub hxt
      have hxx : near p x x := hgood x hxt x hxt
      let t' : Finset (Word M L) := t.erase x
      have hgood' : good p t' := fun y hy z hz =>
        hgood y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
      have hsub' : t' ⊆ neighbors p x u := by
        intro y hy
        have hne : y ≠ x := Finset.ne_of_mem_erase hy
        have hyt : y ∈ t := Finset.mem_of_mem_erase hy
        exact Finset.mem_filter.mpr ⟨hsub hyt, hne, hgood x hxt y hyt, hgood y hyt x hxt⟩
      have hmem' : ∀ y ∈ t', y ∈ xs := by
        intro y hy
        have hne : y ≠ x := Finset.ne_of_mem_erase hy
        rcases List.mem_cons.mp (hmem y (Finset.mem_of_mem_erase hy)) with rfl | hys
        · exact absurd rfl hne
        · exact hys
      have ih := search_max p xs (neighbors p x u) t' hgood' hsub' hmem'
      have hx_not : x ∉ search p xs (neighbors p x u) := by
        intro hx
        have := (Finset.mem_filter.mp (search_subset p xs (neighbors p x u) hx)).2.1
        exact this rfl
      have hcard_t : t.card = t'.card + 1 := (Finset.card_erase_add_one hxt).symm
      have hcard_b : (insert x (search p xs (neighbors p x u))).card =
          (search p xs (neighbors p x u)).card + 1 := Finset.card_insert_of_notMem hx_not
      simp only [search, hxu, hxx, and_self, ↓reduceIte]
      split_ifs with hle
      · omega
      · omega
    · have hmem' : ∀ y ∈ t, y ∈ xs := by
        intro y hy
        rcases List.mem_cons.mp (hmem y hy) with rfl | hys
        · exact absurd hy hxt
        · exact hys
      have ih := search_max p xs u t hgood hsub hmem'
      simp only [search]
      split_ifs with h1 h2
      · exact ih.trans h2
      · exact ih
      · exact ih

theorem OMA.solution : type_of% @OMA.S_mo_28195.main := by
  intro M L p _
  refine ⟨search_good p (words M L) Finset.univ, fun t ht => ?_⟩
  exact search_max p (words M L) Finset.univ t ht (Finset.subset_univ t) (fun y _ => mem_words M L y)
