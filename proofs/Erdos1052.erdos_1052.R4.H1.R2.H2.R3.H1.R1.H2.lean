import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1.H2 := by
  classical
  intro S
  let B := S.image Nat.log2
  let E := B.filter (fun k => k % 2 = 0)
  let O := B.filter (fun k => ¬ k % 2 = 0)
  have total : E.card + O.card = B.card := Finset.card_filter_add_card_filter_not ..
  obtain ⟨A, sub, size, parity⟩ : ∃ A ⊆ B, B.card ≤ 2 * A.card ∧
      ∀ i ∈ A, ∀ j ∈ A, i % 2 = j % 2 := by
    by_cases h : O.card ≤ E.card
    · exact ⟨E, Finset.filter_subset .., by omega, fun _ hi _ hj =>
        (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm⟩
    · refine ⟨O, Finset.filter_subset .., by omega, ?_⟩
      intro i hi j hj
      have hi' : i % 2 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hj' : j % 2 ≠ 0 := (Finset.mem_filter.mp hj).2
      omega
  let rep (k : ℕ) := if h : k ∈ B then (Finset.mem_image.mp h).choose else 0
  have spec (k) (hk : k ∈ A) : rep k ∈ S ∧ (rep k).log2 = k := by
    simpa [rep, sub hk] using (Finset.mem_image.mp (sub hk)).choose_spec
  refine ⟨A.image rep, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact (spec i hi).1
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    by_cases hz : rep i = 0
    · simp [hz]
    have hn : rep j ≠ 0 := by omega
    have hij : i ≤ j := by
      rw [← (spec j hj).2, Nat.le_log2 hn, ← (spec i hi).2]
      exact (Nat.log2_self_le hz).trans hpq.le
    have hne : i ≠ j := by rintro rfl; omega
    have hpar := parity i hi j hj
    have strict : (2 * rep i).log2 < (rep j).log2 := by
      rw [Nat.log2_two_mul hz, (spec i hi).2, (spec j hj).2]
      omega
    exact ((Nat.lt_log2_self (n := 2 * rep i)).trans_le
      ((Nat.le_log2 hn).mp strict)).le
  · rw [Finset.card_image_of_injOn (f := rep)]
    · exact size
    · intro i hi j hj heq
      simpa only [(spec i hi).2, (spec j hj).2] using congrArg Nat.log2 heq
