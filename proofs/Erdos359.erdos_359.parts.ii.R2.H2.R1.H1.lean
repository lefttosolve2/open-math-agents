import OMAReductions.R_Erdos359_erdos_359_parts_ii_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R2_H2_R1.H1 := by
  intro A ha k
  have pos (i : ℕ) : 1 ≤ A i := ha.1 ▸ ha.2.1.monotone (Nat.zero_le i)
  suffices he : (Ico 1 (A k) \ (((range k) ×ˢ (range k)).filter fun p =>
      p.1 < p.2 ∧ (∑ i ∈ Icc p.1 p.2, A i) < A k).image
      (fun p => ∑ i ∈ Icc p.1 p.2, A i)) = (range k).image A by
    rw [he, card_image_of_injective _ ha.2.1.injective, card_range]
  ext m
  rw [mem_sdiff, mem_Ico, mem_image, mem_image]
  constructor
  · rintro ⟨⟨hm, hmk⟩, hn⟩
    have ex : ∃ i, m ≤ A i := ⟨k, hmk.le⟩
    have hle := Nat.find_spec ex
    have hk := Nat.find_min' ex hmk.le
    have eq : A (Nat.find ex) = m := by
      apply le_antisymm _ hle
      cases hi : Nat.find ex with
      | zero => exact ha.1.le.trans hm
      | succ j =>
        rw [hi] at hk
        have hj : A j < m := lt_of_not_ge (Nat.find_min ex (by omega : j < Nat.find ex))
        apply (ha.2.2 j).2
        refine ⟨hj, ?_⟩
        intro a b hsub hsum
        have hab : a ≤ b := by
          by_contra h
          rw [Icc_eq_empty_of_lt (lt_of_not_ge h), sum_empty] at hsum
          omega
        have hb := mem_Iic.mp (hsub (mem_Icc.mpr ⟨hab, le_rfl⟩))
        have hlt : a < b := hab.lt_of_ne fun e => by
          subst a
          simp only [Icc_self, sum_singleton] at hsum
          exact hj.not_ge (hsum.symm ▸ ha.2.1.monotone hb)
        apply hn
        exact ⟨(a,b), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by change a < k; omega),
            mem_range.mpr (by change b < k; omega)⟩, hlt, hsum ▸ hmk⟩, hsum.symm⟩
    exact ⟨_, mem_range.mpr (ha.2.1.lt_iff_lt.mp (eq.trans_lt hmk)), eq⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨pos i, ha.2.1 (mem_range.mp hi)⟩, ?_⟩
    rintro h
    obtain ⟨⟨a,b⟩, hp, hs⟩ := h
    have hab : a < b := (mem_filter.mp hp).2.1
    change ∑ t ∈ Icc a b, A t = A i at hs
    have hb : b ∈ Icc a b := mem_Icc.mpr ⟨hab.le, le_rfl⟩
    have ha' : a ∈ (Icc a b).erase b :=
      mem_erase.mpr ⟨hab.ne, mem_Icc.mpr ⟨le_rfl, hab.le⟩⟩
    have hbi : b < i := by
      apply ha.2.1.lt_iff_lt.mp
      rw [← hs, ← add_sum_erase _ A hb]
      exact Nat.lt_add_of_pos_right ((pos a).trans (single_le_sum (fun _ _ => Nat.zero_le _) ha'))
    cases i with
    | zero => omega
    | succ j =>
      apply (ha.2.2 j).1.2 a b _ hs.symm
      intro t ht
      exact mem_Iic.mpr ((mem_Icc.mp ht).2.trans (Nat.le_of_lt_succ hbi))
