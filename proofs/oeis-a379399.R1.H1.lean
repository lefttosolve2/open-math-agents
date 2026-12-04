import OMAReductions.R_oeis_a379399_R1
import Mathlib

/-!
# Step `oeis-a379399.R1.H1`: `455` Has Exactly Four Representations as `≤ 9` Positive Cubes
-/

private def mkCubeMultiset (m1 m2 m3 m4 m5 m6 m7 : ℕ) : Multiset ℕ :=
  Multiset.replicate m1 1 + Multiset.replicate m2 8 + Multiset.replicate m3 27 +
    Multiset.replicate m4 64 + Multiset.replicate m5 125 + Multiset.replicate m6 216 +
    Multiset.replicate m7 343

private def p1 : (455 : ℕ).Partition where
  parts := mkCubeMultiset 2 1 0 5 1 0 0
  parts_pos := by
    intro x hx
    simp only [mkCubeMultiset, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  parts_sum := by decide

private def p2 : (455 : ℕ).Partition where
  parts := mkCubeMultiset 0 2 0 1 3 0 0
  parts_pos := by
    intro x hx
    simp only [mkCubeMultiset, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  parts_sum := by decide

private def p3 : (455 : ℕ).Partition where
  parts := mkCubeMultiset 4 0 4 0 0 0 1
  parts_pos := by
    intro x hx
    simp only [mkCubeMultiset, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  parts_sum := by decide

private def p4 : (455 : ℕ).Partition where
  parts := mkCubeMultiset 0 6 0 1 0 0 1
  parts_pos := by
    intro x hx
    simp only [mkCubeMultiset, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  parts_sum := by decide

private lemma cube_part_cases {π : (455 : ℕ).Partition}
    (hcubes : ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3) {x : ℕ} (hx : x ∈ π.parts) :
    x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343 := by
  have hpos : 0 < x := π.parts_pos hx
  have hle : x ≤ 455 := by
    simpa [π.parts_sum] using Multiset.le_sum_of_mem hx
  obtain ⟨k, rfl⟩ := hcubes x hx
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hk7 : k ≤ 7 := by
    by_contra hk8
    have h8 : 8 ≤ k := by omega
    have hpow : 8 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left h8 3
    omega
  interval_cases k <;> simp

private lemma parts_eq_mkCubeMultiset {π : (455 : ℕ).Partition}
    (hcubes : ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3) :
    π.parts = mkCubeMultiset
      (π.parts.count 1) (π.parts.count 8) (π.parts.count 27)
      (π.parts.count 64) (π.parts.count 125) (π.parts.count 216) (π.parts.count 343) := by
  ext a
  by_cases h1 : a = 1
  · subst h1; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h8 : a = 8
  · subst h8; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h27 : a = 27
  · subst h27; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h64 : a = 64
  · subst h64; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h125 : a = 125
  · subst h125; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h216 : a = 216
  · subst h216; simp [mkCubeMultiset, Multiset.count_replicate]
  by_cases h343 : a = 343
  · subst h343; simp [mkCubeMultiset, Multiset.count_replicate]
  have hnot : a ∉ π.parts := by
    intro ha
    rcases cube_part_cases hcubes ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  rw [Multiset.count_eq_zero.mpr hnot]
  simp [mkCubeMultiset, Multiset.count_replicate,
    Ne.symm h1, Ne.symm h8, Ne.symm h27, Ne.symm h64, Ne.symm h125, Ne.symm h216, Ne.symm h343]

private def isFourSolBool (a2 a3 a4 a5 a6 a7 : ℕ) : Bool :=
  (a2 == 1 && a3 == 0 && a4 == 5 && a5 == 1 && a6 == 0 && a7 == 0) ||
  (a2 == 2 && a3 == 0 && a4 == 1 && a5 == 3 && a6 == 0 && a7 == 0) ||
  (a2 == 0 && a3 == 4 && a4 == 0 && a5 == 0 && a6 == 0 && a7 == 1) ||
  (a2 == 6 && a3 == 0 && a4 == 1 && a5 == 0 && a6 == 0 && a7 == 1)

private def cubeTupleOk (a2 a3 a4 a5 a6 a7 : ℕ) : Bool :=
  let s := 8 * a2 + 27 * a3 + 64 * a4 + 125 * a5 + 216 * a6 + 343 * a7
  !(Nat.ble s 455 && Nat.ble ((455 - s) + a2 + a3 + a4 + a5 + a6 + a7) 9) ||
    isFourSolBool a2 a3 a4 a5 a6 a7

private def checkAllCubeTuples : Bool :=
  (List.range 10).all fun a2 =>
  (List.range 10).all fun a3 =>
  (List.range 8).all fun a4 =>
  (List.range 4).all fun a5 =>
  (List.range 3).all fun a6 =>
  (List.range 2).all fun a7 =>
    cubeTupleOk a2 a3 a4 a5 a6 a7

private lemma checkAllCubeTuples_eq_true : checkAllCubeTuples = true := by
  decide +kernel

private lemma cube_tuple_exhaust (a2 a3 a4 a5 a6 a7 : ℕ)
    (h2 : a2 < 10) (h3 : a3 < 10) (h4 : a4 < 8) (h5 : a5 < 4) (h6 : a6 < 3) (h7 : a7 < 2)
    (hsum : 8 * a2 + 27 * a3 + 64 * a4 + 125 * a5 + 216 * a6 + 343 * a7 ≤ 455)
    (hlen : (455 - (8 * a2 + 27 * a3 + 64 * a4 + 125 * a5 + 216 * a6 + 343 * a7)) +
      a2 + a3 + a4 + a5 + a6 + a7 ≤ 9) :
    (a2 = 1 ∧ a3 = 0 ∧ a4 = 5 ∧ a5 = 1 ∧ a6 = 0 ∧ a7 = 0) ∨
    (a2 = 2 ∧ a3 = 0 ∧ a4 = 1 ∧ a5 = 3 ∧ a6 = 0 ∧ a7 = 0) ∨
    (a2 = 0 ∧ a3 = 4 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 1) ∨
    (a2 = 6 ∧ a3 = 0 ∧ a4 = 1 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 1) := by
  have h := checkAllCubeTuples_eq_true
  unfold checkAllCubeTuples at h
  rw [List.all_eq_true] at h
  have h := h a2 (List.mem_range.mpr h2)
  rw [List.all_eq_true] at h
  have h := h a3 (List.mem_range.mpr h3)
  rw [List.all_eq_true] at h
  have h := h a4 (List.mem_range.mpr h4)
  rw [List.all_eq_true] at h
  have h := h a5 (List.mem_range.mpr h5)
  rw [List.all_eq_true] at h
  have h := h a6 (List.mem_range.mpr h6)
  rw [List.all_eq_true] at h
  have h := h a7 (List.mem_range.mpr h7)
  unfold cubeTupleOk isFourSolBool at h
  have hb1 : Nat.ble (8 * a2 + 27 * a3 + 64 * a4 + 125 * a5 + 216 * a6 + 343 * a7) 455 = true :=
    Nat.ble_eq.mpr hsum
  have hb2 : Nat.ble ((455 - (8 * a2 + 27 * a3 + 64 * a4 + 125 * a5 + 216 * a6 + 343 * a7)) +
      a2 + a3 + a4 + a5 + a6 + a7) 9 = true :=
    Nat.ble_eq.mpr hlen
  dsimp only at h
  rw [hb1, hb2] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h)
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

private lemma set_eq_four_partitions :
    {π : (455 : ℕ).Partition | π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3} =
      ({p1, p2, p3, p4} : Set (455 : ℕ).Partition) := by
  ext π
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcard, hcubes⟩
    have hrep := parts_eq_mkCubeMultiset hcubes
    set m1 := π.parts.count 1
    set m2 := π.parts.count 8
    set m3 := π.parts.count 27
    set m4 := π.parts.count 64
    set m5 := π.parts.count 125
    set m6 := π.parts.count 216
    set m7 := π.parts.count 343
    have hsum : m1 + 8 * m2 + 27 * m3 + 64 * m4 + 125 * m5 + 216 * m6 + 343 * m7 = 455 := by
      have hs := congr_arg Multiset.sum hrep
      rw [π.parts_sum] at hs
      simp [mkCubeMultiset] at hs
      omega
    have hlen : m1 + m2 + m3 + m4 + m5 + m6 + m7 ≤ 9 := by
      have hc := congr_arg Multiset.card hrep
      simp [mkCubeMultiset] at hc
      omega
    have hexh := cube_tuple_exhaust m2 m3 m4 m5 m6 m7
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rcases hexh with ⟨r2, r3, r4, r5, r6, r7⟩ | ⟨r2, r3, r4, r5, r6, r7⟩ |
        ⟨r2, r3, r4, r5, r6, r7⟩ | ⟨r2, r3, r4, r5, r6, r7⟩
    · left
      apply Nat.Partition.ext
      have r1 : m1 = 2 := by omega
      rw [hrep, r1, r2, r3, r4, r5, r6, r7]; rfl
    · right; left
      apply Nat.Partition.ext
      have r1 : m1 = 0 := by omega
      rw [hrep, r1, r2, r3, r4, r5, r6, r7]; rfl
    · right; right; left
      apply Nat.Partition.ext
      have r1 : m1 = 4 := by omega
      rw [hrep, r1, r2, r3, r4, r5, r6, r7]; rfl
    · right; right; right
      apply Nat.Partition.ext
      have r1 : m1 = 0 := by omega
      rw [hrep, r1, r2, r3, r4, r5, r6, r7]; rfl
  · rintro (rfl | rfl | rfl | rfl) <;>
    · refine ⟨by decide, fun x hx => ?_⟩
      simp only [p1, p2, p3, p4, mkCubeMultiset, Multiset.mem_add, Multiset.mem_replicate] at hx
      have h6 : x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 343 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨7, rfl⟩

private lemma ways_455_eq_four : OMA.S_oeis_a379399.ways 455 = 4 := by
  unfold OMA.S_oeis_a379399.ways
  rw [set_eq_four_partitions]
  have h12 : p1 ≠ p2 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 1) h; revert this; decide
  have h13 : p1 ≠ p3 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 1) h; revert this; decide
  have h14 : p1 ≠ p4 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 1) h; revert this; decide
  have h23 : p2 ≠ p3 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 1) h; revert this; decide
  have h24 : p2 ≠ p4 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 343) h; revert this; decide
  have h34 : p3 ≠ p4 := by
    intro h; have := congr_arg (fun q : (455 : ℕ).Partition => q.parts.count 1) h; revert this; decide
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14])]
  rw [Set.ncard_insert_of_notMem (by simp [h23, h24])]
  rw [Set.ncard_insert_of_notMem (by simp [h34])]
  rw [Set.ncard_singleton]

theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  unfold OMA.R_oeis_a379399_R1.H1
  exact ways_455_eq_four
