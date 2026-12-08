import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

-- Step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1
-- Credit: @lennyRug
-- H2 := ∀ n : ℕ, ∀ K : Finset (Finset (Fin n)),     (∀ A ∈ K, 2 ≤ A.card) →     (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →     ∀ S ⊆ K,       (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →         ∀ A ∈ S, A.card = 2 →           2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  intro n K hK2 huniq S hSK hdeg A hA hA2
  have U : ∀ B ∈ K, ∀ C ∈ K, ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ C → y ∈ C → B = C := by
    intro B hB C hC x y hxy hxB hyB hxC hyC
    exact (huniq x y hxy).unique ⟨hB, hxB, hyB⟩ ⟨hC, hxC, hyC⟩
  have bound : ∀ u v : Fin n, u ≠ v → ({u, v} : Finset (Fin n)) ∈ S →
      2 * ((S.erase {u, v}).filter (fun B => u ∈ B)).card ≤ (n - 2) +
        (((S.erase {u, v}).filter (fun B => u ∈ B)).filter (fun B => B.card = 2)).card := by
    intro u v huv hAS
    obtain ⟨N, hN⟩ : ∃ N, N = (S.erase {u, v}).filter (fun B => u ∈ B) := ⟨_, rfl⟩
    rw [← hN]
    have hNmem : ∀ B ∈ N, B ∈ K ∧ B ≠ {u, v} ∧ u ∈ B := by
      intro B hB
      rw [hN] at hB
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hB
      obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h1
      exact ⟨hSK h4, h3, h2⟩
    have hAK : ({u, v} : Finset (Fin n)) ∈ K := hSK hAS
    have hdisj : ∀ B ∈ N, ∀ C ∈ N, B ≠ C → Disjoint (B.erase u) (C.erase u) := by
      intro B hB C hC hBC
      rw [Finset.disjoint_left]
      intro x hxB hxC
      obtain ⟨hxu, hxB⟩ := Finset.mem_erase.mp hxB
      obtain ⟨_, hxC⟩ := Finset.mem_erase.mp hxC
      exact hBC (U B (hNmem B hB).1 C (hNmem C hC).1 x u hxu hxB (hNmem B hB).2.2 hxC
        (hNmem C hC).2.2)
    have hsub : N.biUnion (fun B => B.erase u) ⊆ ({u, v} : Finset (Fin n))ᶜ := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxu, hxB⟩ := Finset.mem_erase.mp hxB
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hxu h
      · subst h
        exact (hNmem B hB).2.1 (U B (hNmem B hB).1 {u, x} hAK u x huv (hNmem B hB).2.2 hxB
          (by simp) (by simp))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_compl, Finset.card_pair huv, Fintype.card_fin]
      at hcard
    have hsum : ∑ B ∈ N, 2 ≤ ∑ B ∈ N, ((B.erase u).card + if B.card = 2 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro B hB
      have h2 := hK2 B (hNmem B hB).1
      rw [Finset.card_erase_of_mem (hNmem B hB).2.2]
      split_ifs with h <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter] at hsum
    omega
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA2
  have b1 := bound i j hij hA
  have b2 := bound j i hij.symm (by rwa [Finset.pair_comm])
  rw [Finset.pair_comm j i] at b2
  have hd := hdeg {i, j} hA
  have h1 : ((S.erase {i, j}).filter fun B => (({i, j} : Finset (Fin n)) ∩ B).Nonempty) ⊆
      (S.erase {i, j}).filter (fun B => i ∈ B) ∪ (S.erase {i, j}).filter (fun B => j ∈ B) := by
    intro B hB
    obtain ⟨hBe, x, hx⟩ := Finset.mem_filter.mp hB
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBe, hxB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBe, hxB⟩)
  have h2 : ((S.erase {i, j}).filter (fun B => i ∈ B)).filter (fun B => B.card = 2) ∪
      ((S.erase {i, j}).filter (fun B => j ∈ B)).filter (fun B => B.card = 2) ⊆
      (S.erase {i, j}).filter fun B => (({i, j} : Finset (Fin n)) ∩ B).Nonempty ∧ B.card = 2 := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
      obtain ⟨hB3, hB4⟩ := Finset.mem_filter.mp hB1
      exact Finset.mem_filter.mpr ⟨hB3, ⟨i, Finset.mem_inter.mpr ⟨by simp, hB4⟩⟩, hB2⟩
    · obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
      obtain ⟨hB3, hB4⟩ := Finset.mem_filter.mp hB1
      exact Finset.mem_filter.mpr ⟨hB3, ⟨j, Finset.mem_inter.mpr ⟨by simp, hB4⟩⟩, hB2⟩
  have h3 : Disjoint (((S.erase {i, j}).filter (fun B => i ∈ B)).filter (fun B => B.card = 2))
      (((S.erase {i, j}).filter (fun B => j ∈ B)).filter (fun B => B.card = 2)) := by
    rw [Finset.disjoint_left]
    intro B hBi hBj
    obtain ⟨hB1, _⟩ := Finset.mem_filter.mp hBi
    obtain ⟨hB3, hB4⟩ := Finset.mem_filter.mp hB1
    obtain ⟨hB5, _⟩ := Finset.mem_filter.mp hBj
    obtain ⟨_, hB6⟩ := Finset.mem_filter.mp hB5
    obtain ⟨hne, hBS⟩ := Finset.mem_erase.mp hB3
    exact hne (U B (hSK hBS) {i, j} (hSK hA) i j hij hB4 hB6 (by simp) (by simp))
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have c2 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h3] at c2
  have := i.isLt
  have := j.isLt
  have : i.val ≠ j.val := Fin.val_ne_of_ne hij
  omega
