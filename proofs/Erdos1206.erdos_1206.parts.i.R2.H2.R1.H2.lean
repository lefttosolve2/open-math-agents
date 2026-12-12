import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2_H2_R1

open Finset

-- Charge each discarded vertex to k incident edges, or take it into B
-- and pay for its entire closed neighborhood with k² units.
private lemma extractSet (k : ℕ) (A : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hl : ∀ p ∈ E, p.1 ≠ p.2) :
    ∃ B ⊆ A, k * A.card ≤ k^2 * B.card + E.card ∧
      ∀ a ∈ B, ∀ c ∈ B, (a,c) ∉ E := by
  induction A using Finset.strongInductionOn generalizing E with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let I := E.filter fun p => p.1 = x ∨ p.2 = x
    by_cases h : k ≤ I.card
    · obtain ⟨B,hB,hs,hi⟩ := ih (A.erase x) (erase_ssubset hx) (E \ I)
        (fun p hp => hl p (mem_sdiff.mp hp).1)
      refine ⟨B,hB.trans (erase_subset _ _), ?_, ?_⟩
      · have he := card_sdiff_add_card_eq_card (show I ⊆ E from filter_subset _ _)
        rw [← card_erase_add_one hx, mul_add, mul_one]
        omega
      · intro a ha c hc he
        exact hi a ha c hc (mem_sdiff.mpr ⟨he, fun hp =>
          (mem_filter.mp hp).2.elim (mem_erase.mp (hB ha)).1 (mem_erase.mp (hB hc)).1⟩)
    · let D := insert x (I.image fun p => if p.1 = x then p.2 else p.1)
      have xd : x ∈ D := mem_insert_self _ _
      have sub : A \ D ⊂ A := ⟨sdiff_subset, fun e => (mem_sdiff.mp (e hx)).2 xd⟩
      obtain ⟨B,hB,hs,hi⟩ := ih _ sub E hl
      have out : ∀ y ∈ B, y ∉ D := fun y hy => (mem_sdiff.mp (hB hy)).2
      refine ⟨insert x B, insert_subset hx (hB.trans sdiff_subset), ?_, ?_⟩
      · have hd : D.card ≤ k :=
          (card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt card_image_le
            (Nat.lt_of_not_ge h)))
        have le : A.card ≤ (A \ D).card + k :=
          card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hd _)
        have t := Nat.mul_le_mul_left k le
        rw [mul_add, ← sq] at t
        rw [card_insert_of_notMem (fun hxB => out x hxB xd), mul_add, mul_one]
        omega
      · intro a ha c hc he
        rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hc with rfl | hcB
        · exact hl _ he rfl
        · apply out c hcB
          exact mem_insert_of_mem (mem_image.mpr ⟨(_,c), mem_filter.mpr ⟨he, Or.inl rfl⟩, by simp⟩)
        · apply out a haB
          exact mem_insert_of_mem (mem_image.mpr ⟨(a,_), mem_filter.mpr ⟨he, Or.inr rfl⟩,
            by simp [show a ≠ c from hl _ he]⟩)
        · exact hi a haB c hcB he

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2_H2_R1.H2 := by
  intro C
  refine ⟨(C+1)^2, by positivity, ?_⟩
  intro A E he hl
  obtain ⟨B,hB,hs,hi⟩ := extractSet (C+1) A E hl
  rw [add_mul, one_mul] at hs
  exact ⟨B,hB,by omega,hi⟩
