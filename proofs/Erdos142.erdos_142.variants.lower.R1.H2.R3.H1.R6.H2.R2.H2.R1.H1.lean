import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R6.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R6.H2.R2.H2.R1
-- Credit: @so-dev000
-- H1 := 

lemma oma_encard_lt (k : ℕ∞) : Set.encard {n : ℕ | (n : ℕ∞) < k} = k := by
  induction k using ENat.recTopCoe with
  | top =>
    have h : {n : ℕ | (n : ℕ∞) < ⊤} = Set.univ := by ext n; simp
    rw [h, Set.encard_univ, ENat.card_eq_top_of_infinite]
  | coe m =>
    have h : {n : ℕ | (n : ℕ∞) < (m : ℕ∞)} = ((Finset.range m : Finset ℕ) : Set ℕ) := by
      ext n; simp
    rw [h, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1.H1 := by
  intro S k
  constructor
  · intro hfree
    by_contra hcon
    push_neg at hcon
    obtain ⟨hk, a, d, hd, hall⟩ := hcon
    let t : Set ℕ := (fun n : ℕ => a + n • d) '' {n : ℕ | (n : ℕ∞) < k}
    have hsub : t ⊆ S := by
      rintro x ⟨n, hn, rfl⟩
      simpa [smul_eq_mul] using hall n hn
    have hAP : t.IsAPOfLength k := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard t = k
        rw [Set.InjOn.encard_image, oma_encard_lt]
        intro x _ y _ hxy
        simp only [smul_eq_mul] at hxy
        exact Nat.eq_of_mul_eq_mul_right hd (by omega)
      · ext x
        simp [t]
    exact absurd (hfree t hsub hAP) (not_le.mpr hk)
  · rintro (hk | hno) t hts ⟨a, d, hcardt, heq⟩
    · exact hk
    · by_contra hk
      push_neg at hk
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have h0 : ((0 : ℕ) : ℕ∞) < k := lt_trans zero_lt_one hk
        have ht : t = {a} := by
          rw [heq]
          ext x
          simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff]
          constructor
          · rintro ⟨n, _, h⟩
            exact h.symm
          · rintro rfl
            exact ⟨0, h0, rfl⟩
        have h1 : Set.encard t = k := hcardt
        rw [ht, Set.encard_singleton] at h1
        exact absurd h1 (ne_of_lt hk)
      · apply hno
        refine ⟨a, d, hd, fun i hi => hts ?_⟩
        rw [heq]
        exact ⟨i, hi, by simp [smul_eq_mul]⟩
