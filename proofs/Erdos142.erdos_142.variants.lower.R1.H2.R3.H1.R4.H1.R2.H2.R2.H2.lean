import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

/-!
# Block-partition density bound for 4-AP-free sets

Every four consecutive integers form a 4-term arithmetic progression, so a 4-AP-free set
omits at least one element from each such block. Removing the last four elements of the
interval and applying strong induction on `N` gives `4 * |S| ≤ 3 * (N + 3)`.
-/

open Finset

theorem oma_isAP_four (i : ℕ) : Set.IsAPOfLength ({i, i+1, i+2, i+3} : Set ℕ) 4 := by
  refine ⟨i, 1, ?_, ?_⟩
  · simp
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    · rintro ⟨n, hn, rfl⟩
      have hn4 : n < 4 := ENat.natCast_lt_natCast.mp hn
      interval_cases n <;> simp

theorem oma_block4 : ∀ N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hSsub hfree
    by_cases hsmall : N < 4
    · have hcard : S.card ≤ N := by
        have h := Finset.card_le_card hSsub
        simpa using h
      have h4 : 4 * N ≤ 3 * (N + 3) := by omega
      calc 4 * S.card ≤ 4 * N := Nat.mul_le_mul_left 4 hcard
        _ ≤ 3 * (N + 3) := h4
    · have hN4 : 4 ≤ N := by omega
      have hno : ¬ (N - 3 ∈ S ∧ N - 2 ∈ S ∧ N - 1 ∈ S ∧ N ∈ S) := by
        rintro ⟨h1, h2, h3, h4⟩
        have hsub : ({N - 3, N - 3 + 1, N - 3 + 2, N - 3 + 3} : Set ℕ) ⊆ (S : Set ℕ) := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h1
          · have e : N - 3 + 1 = N - 2 := by omega
            rw [e]; exact h2
          · have e : N - 3 + 2 = N - 1 := by omega
            rw [e]; exact h3
          · have e : N - 3 + 3 = N := by omega
            rw [e]; exact h4
        have hap := oma_isAP_four (N - 3)
        have hle := hfree _ hsub hap
        exact absurd hle (by decide)
      set A := S.filter (fun x => x ≤ N - 4) with hAdef
      set B := S.filter (fun x => ¬ x ≤ N - 4) with hBdef
      have hsplit : A.card + B.card = S.card := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ≤ N - 4)
        simpa [hAdef, hBdef] using h
      have hA_sub : A ⊆ S := by
        intro x hx
        simp only [hAdef, mem_filter] at hx
        exact hx.1
      have hAfree : (A : Set ℕ).IsAPOfLengthFree 4 := by
        intro t ht hap
        exact hfree t (ht.trans (by simpa using Finset.coe_subset.mpr hA_sub)) hap
      have hAsub : A ⊆ Finset.Icc 1 (N - 4) := by
        intro x hx
        simp only [hAdef, mem_filter, mem_Icc] at hx ⊢
        obtain ⟨hxS, hxle⟩ := hx
        have h := hSsub hxS
        simp only [mem_Icc] at h
        exact ⟨h.1, hxle⟩
      have ihA := ih (N - 4) (by omega) A hAsub hAfree
      have hBsub4 : B ⊆ ({N - 3, N - 2, N - 1, N} : Finset ℕ) := by
        intro x hx
        simp only [hBdef, mem_filter, mem_insert, mem_singleton] at hx ⊢
        obtain ⟨hxS, hxle⟩ := hx
        have hxN : x ≤ N := by
          have h := hSsub hxS
          simp only [mem_Icc] at h
          exact h.2
        have hx1 : 1 ≤ x := by
          have h := hSsub hxS
          simp only [mem_Icc] at h
          exact h.1
        omega
      have hBcard : B.card ≤ 3 := by
        by_cases h1 : N - 3 ∈ S
        · by_cases h2 : N - 2 ∈ S
          · by_cases h3 : N - 1 ∈ S
            · have h4 : N ∉ S := fun h => hno ⟨h1, h2, h3, h⟩
              have hsub : B ⊆ ({N - 3, N - 2, N - 1} : Finset ℕ) := by
                intro x hx
                have hxS : x ∈ S := by
                  simp only [hBdef, mem_filter] at hx
                  exact hx.1
                have hx4 := hBsub4 hx
                simp only [mem_insert, mem_singleton] at hx4 ⊢
                rcases hx4 with rfl | rfl | rfl | rfl
                · simp
                · simp
                · simp
                · exact absurd hxS h4
              exact (Finset.card_le_card hsub).trans Finset.card_le_three
            · have hsub : B ⊆ ({N - 3, N - 2, N} : Finset ℕ) := by
                intro x hx
                have hxS : x ∈ S := by
                  simp only [hBdef, mem_filter] at hx
                  exact hx.1
                have hx4 := hBsub4 hx
                simp only [mem_insert, mem_singleton] at hx4 ⊢
                rcases hx4 with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hxS h3
                · simp
              exact (Finset.card_le_card hsub).trans Finset.card_le_three
          · have hsub : B ⊆ ({N - 3, N - 1, N} : Finset ℕ) := by
              intro x hx
              have hxS : x ∈ S := by
                simp only [hBdef, mem_filter] at hx
                exact hx.1
              have hx4 := hBsub4 hx
              simp only [mem_insert, mem_singleton] at hx4 ⊢
              rcases hx4 with rfl | rfl | rfl | rfl
              · simp
              · exact absurd hxS h2
              · simp
              · simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_three
        · have hsub : B ⊆ ({N - 2, N - 1, N} : Finset ℕ) := by
            intro x hx
            have hxS : x ∈ S := by
              simp only [hBdef, mem_filter] at hx
              exact hx.1
            have hx4 := hBsub4 hx
            simp only [mem_insert, mem_singleton] at hx4 ⊢
            rcases hx4 with rfl | rfl | rfl | rfl
            · exact absurd hxS h1
            · simp
            · simp
            · simp
          exact (Finset.card_le_card hsub).trans Finset.card_le_three
      have hA : 4 * A.card ≤ 3 * (N - 1) := by
        have e : (N - 4) + 3 = N - 1 := by omega
        rwa [e] at ihA
      have hB : 4 * B.card ≤ 12 := by omega
      have hs : S.card = A.card + B.card := by omega
      omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H2 :=
  oma_block4
