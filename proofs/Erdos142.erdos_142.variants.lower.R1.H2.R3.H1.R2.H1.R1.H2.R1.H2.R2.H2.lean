import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
The interval `[1, N]` is covered by the two blocks `1, ..., N / 2` and
`N / 2 + 1, ..., N`, except that an odd `N` leaves the single point `N`
outside the second block of length `N / 2`. Those blocks are indexed by
`Icc 1 (N / 2)`, and the three arithmetic progressions in the statement
stay inside `[1, N]`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro N S hN hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : 1 ≤ j ∧ j ≤ N / 2 := Finset.mem_Icc.mp hj
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro j hj
    have hj' : 1 ≤ j ∧ j ≤ N / 2 := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have hj' : 1 ≤ j ∧ j ≤ (N - 1) / 2 := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · let low := S.filter fun x => x ≤ N / 2
    let high := S.filter fun x => N / 2 < x
    let mid := S.filter fun x => N / 2 < x ∧ x < N
    let top := S.filter fun x => x = N
    let A := (Finset.Icc 1 (N / 2)).filter fun j => 0 + j * 1 ∈ S
    let B := (Finset.Icc 1 (N / 2)).filter fun j => N / 2 + j * 1 ∈ S
    have hdisj : Disjoint low high := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [low, high, Finset.mem_filter] at hx hy
      omega
    have hunion : low ∪ high = S := by
      ext x
      simp only [low, high, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hx | hx) <;> exact hx.1
      · intro hx
        by_cases hle : x ≤ N / 2
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsplit : low.card + high.card = S.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hlow : low ⊆ A := by
      intro x hx
      simp only [low, Finset.mem_filter] at hx
      have hxN : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp (hS hx.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxN.1, hx.2⟩, ?_⟩
      simpa using hx.1
    have hsub : high ⊆ mid ∪ top := by
      intro x hx
      simp only [high, mid, top, Finset.mem_filter, Finset.mem_union] at hx ⊢
      have hxN : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp (hS hx.1)
      rcases lt_or_eq_of_le hxN.2 with hlt | heq
      · exact Or.inl ⟨hx.1, hx.2, hlt⟩
      · exact Or.inr ⟨hx.1, heq⟩
    have htop : top.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [top, Finset.mem_filter] at hx hy
      exact hx.2.trans hy.2.symm
    have hmid : mid.image (fun x => x - N / 2) ⊆ B := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      simp only [mid, Finset.mem_filter] at hx
      have hxN : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp (hS hx.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · have hle : N / 2 ≤ x := by omega
        have heq : N / 2 + (x - N / 2) * 1 = x := by
          rw [Nat.mul_one, Nat.add_sub_cancel' hle]
        rw [heq]
        exact hx.1
    have hmidcard : (mid.image (fun x => x - N / 2)).card = mid.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      simp only [mid, Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' : N / 2 ≤ a := by omega
      have hb' : N / 2 ≤ b := by omega
      have haeq : a = N / 2 + (a - N / 2) := (Nat.add_sub_cancel' ha').symm
      have hbeq : b = N / 2 + (b - N / 2) := (Nat.add_sub_cancel' hb').symm
      have hsubeq : a - N / 2 = b - N / 2 := by
        simpa using h
      rw [haeq, hbeq, hsubeq]
    have hhigh : high.card ≤ mid.card + 1 := by
      calc
        high.card ≤ (mid ∪ top).card := Finset.card_le_card hsub
        _ ≤ mid.card + top.card := Finset.card_union_le _ _
        _ ≤ mid.card + 1 := Nat.add_le_add_left htop _
    calc
      S.card = low.card + high.card := hsplit.symm
      _ ≤ A.card + high.card := Nat.add_le_add_right (Finset.card_le_card hlow) _
      _ ≤ A.card + (mid.card + 1) := Nat.add_le_add_left hhigh _
      _ ≤ A.card + (B.card + 1) := by
        have hB : mid.card ≤ B.card := by
          rw [← hmidcard]
          exact Finset.card_le_card hmid
        omega
      _ = A.card + B.card + 1 := by omega
