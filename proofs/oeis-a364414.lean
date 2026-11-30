import OMAStatements.S_oeis_a364414

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a364414

private lemma srsRowLen_le_4 {j : ℕ} (hj : j ≤ 14) : srsRowLen j ≤ 4 := by
  unfold srsRowLen
  have h : Nat.sqrt (8 * j + 1) < 11 := Nat.sqrt_lt'.mpr (by omega)
  omega

private lemma srsRowLen_ge_5 {j : ℕ} (hj : 15 ≤ j) : 5 ≤ srsRowLen j := by
  unfold srsRowLen
  have h : 11 ≤ Nat.sqrt (8 * j + 1) := Nat.le_sqrt.mpr (by omega)
  omega

private lemma srsRowLen_eq_5 {j : ℕ} (hj1 : 15 ≤ j) (hj2 : j ≤ 20) : srsRowLen j = 5 := by
  unfold srsRowLen
  have h1 : 11 ≤ Nat.sqrt (8 * j + 1) := Nat.le_sqrt.mpr (by omega)
  have h2 : Nat.sqrt (8 * j + 1) < 13 := Nat.sqrt_lt'.mpr (by omega)
  omega

private lemma srsRowLen_14 : srsRowLen 14 = 4 := by
  unfold srsRowLen
  have h1 : 10 ≤ Nat.sqrt (8 * 14 + 1) := Nat.le_sqrt.mpr (by omega)
  have h2 : Nat.sqrt (8 * 14 + 1) < 11 := Nat.sqrt_lt'.mpr (by omega)
  omega

private lemma srsRowLen_ge_6 {j : ℕ} (hj : 21 ≤ j) : 6 ≤ srsRowLen j := by
  unfold srsRowLen
  have h : 13 ≤ Nat.sqrt (8 * j + 1) := Nat.le_sqrt.mpr (by omega)
  omega

private lemma take_five_range {m : ℕ} (hm : 5 ≤ m) :
    (List.range m).take 5 = [0, 1, 2, 3, 4] := by
  have h : m = 5 + (m - 5) := by omega
  rw [h, List.range_add, List.take_append_of_le_length (by simp)]
  decide

private lemma a364639Row_take_5 {n : ℕ} (hn : 15 ≤ n) :
    (a364639Row n).take 5 =
      [a237591 n 1 - a237591 (n - 1) 1,
       a237591 n 2 - a237591 (n - 1) 2,
       a237591 n 3 - a237591 (n - 1) 3,
       a237591 n 4 - a237591 (n - 1) 4,
       a237591 n 5 - a237591 (n - 1) 5] := by
  unfold a364639Row
  rw [← List.map_take, take_five_range (srsRowLen_ge_5 hn)]
  rfl

private lemma not_isA364414_of_le_20 {n : ℕ} (_h1 : 1 ≤ n) (h20 : n ≤ 20) :
    ¬ isA364414 n := by
  intro ⟨_, hrow⟩
  by_cases h14 : n ≤ 14
  · have hlen := congrArg List.length hrow
    simp only [List.length_take, a364639Row, List.length_map, List.length_range,
      List.length_cons, List.length_nil] at hlen
    have h4 := srsRowLen_le_4 h14
    omega
  · have h15 : 15 ≤ n := by omega
    rw [a364639Row_take_5 h15] at hrow
    have hn5 : srsRowLen n = 5 := srsRowLen_eq_5 h15 h20
    by_cases heq15 : n = 15
    · subst heq15
      have hm14 : srsRowLen (15 - 1) = 4 := srsRowLen_14
      simp only [a237591, hn5, hm14] at hrow
      revert hrow; decide
    · have hm5 : srsRowLen (n - 1) = 5 := srsRowLen_eq_5 (by omega) (by omega)
      simp only [a237591, hn5, hm5] at hrow
      interval_cases n <;> (revert hrow; decide)

private lemma srsLegTail_1 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail; rw [if_pos (by omega)]; omega

private lemma srsLegTail_2 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 2 = (2 * j - 1) / 4 := by
  unfold srsLegTail; rw [if_pos (by omega)]; omega

private lemma srsLegTail_3 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 3 = (2 * j - 5) / 6 := by
  unfold srsLegTail; rw [if_pos (by omega)]; omega

private lemma srsLegTail_4 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 4 = (2 * j - 11) / 8 := by
  unfold srsLegTail; rw [if_pos (by omega)]; omega

private lemma srsLegTail_5 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 5 = (2 * j - 19) / 10 := by
  unfold srsLegTail; rw [if_pos (by omega)]; omega

private lemma srsLegTail_6 {j : ℕ} (hj : 20 ≤ j) : srsLegTail j 6 = (2 * j - 29) / 12 := by
  unfold srsLegTail
  by_cases h21 : 21 ≤ j
  · rw [if_pos (by omega)]; omega
  · rw [if_neg (by omega)]; omega

private lemma a237591_1 {j : ℕ} (hj : 20 ≤ j) :
    a237591 j 1 = (j : ℤ) - ((2 * j - 1) / 4 : ℕ) := by
  unfold a237591
  have hlen := srsRowLen_ge_5 (by omega : 15 ≤ j)
  rw [if_pos (by omega), srsLegTail_1 hj, srsLegTail_2 hj]
  omega

private lemma a237591_2 {j : ℕ} (hj : 20 ≤ j) :
    a237591 j 2 = ((2 * j - 1) / 4 : ℕ) - ((2 * j - 5) / 6 : ℕ) := by
  unfold a237591
  have hlen := srsRowLen_ge_5 (by omega : 15 ≤ j)
  rw [if_pos (by omega), srsLegTail_2 hj, srsLegTail_3 hj]
  omega

private lemma a237591_3 {j : ℕ} (hj : 20 ≤ j) :
    a237591 j 3 = ((2 * j - 5) / 6 : ℕ) - ((2 * j - 11) / 8 : ℕ) := by
  unfold a237591
  have hlen := srsRowLen_ge_5 (by omega : 15 ≤ j)
  rw [if_pos (by omega), srsLegTail_3 hj, srsLegTail_4 hj]
  omega

private lemma a237591_4 {j : ℕ} (hj : 20 ≤ j) :
    a237591 j 4 = ((2 * j - 11) / 8 : ℕ) - ((2 * j - 19) / 10 : ℕ) := by
  unfold a237591
  have hlen := srsRowLen_ge_5 (by omega : 15 ≤ j)
  rw [if_pos (by omega), srsLegTail_4 hj, srsLegTail_5 hj]
  omega

private lemma a237591_5 {j : ℕ} (hj : 20 ≤ j) :
    a237591 j 5 = ((2 * j - 19) / 10 : ℕ) - ((2 * j - 29) / 12 : ℕ) := by
  unfold a237591
  have hlen := srsRowLen_ge_5 (by omega : 15 ≤ j)
  rw [if_pos (by omega), srsLegTail_5 hj, srsLegTail_6 hj]
  omega

private lemma isA364414_iff_of_ge_21 {n : ℕ} (hn : 21 ≤ n) :
    isA364414 n ↔ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27) := by
  unfold isA364414
  rw [a364639Row_take_5 (by omega)]
  have hn1 : 20 ≤ n - 1 := by omega
  rw [a237591_1 (by omega), a237591_1 hn1,
      a237591_2 (by omega), a237591_2 hn1,
      a237591_3 (by omega), a237591_3 hn1,
      a237591_4 (by omega), a237591_4 hn1,
      a237591_5 (by omega), a237591_5 hn1]
  simp only [List.cons.injEq, and_true]
  omega

private lemma srsLegWidths_of_cond {n : ℕ} (hn : 21 ≤ n) (h6 : n % 6 = 3) (h10 : n % 10 ≠ 5) :
    srsLegWidth n 1 = 1 ∧ srsLegWidth n 2 = 0 ∧ srsLegWidth n 3 = 1 ∧
    srsLegWidth n 4 = 1 ∧ srsLegWidth n 5 = 1 ∧ srsLegWidth n 6 = 0 := by
  have hd1 : a237048 n 1 = 1 := by unfold a237048; simp
  have hd2 : a237048 n 2 = 1 := by
    unfold a237048; rw [if_neg (by decide), if_pos (Nat.dvd_iff_mod_eq_zero.mpr (by omega))]
  have hd3 : a237048 n 3 = 1 := by
    unfold a237048; rw [if_pos (by decide), if_pos (Nat.dvd_iff_mod_eq_zero.mpr (by omega))]
  have hd4 : a237048 n 4 = 0 := by
    unfold a237048; rw [if_neg (by decide), if_neg (by rw [Nat.dvd_iff_mod_eq_zero]; omega)]
  have hd5 : a237048 n 5 = 0 := by
    unfold a237048; rw [if_pos (by decide), if_neg (by rw [Nat.dvd_iff_mod_eq_zero]; omega)]
  have hd6 : a237048 n 6 = 1 := by
    unfold a237048; rw [if_neg (by decide), if_pos (Nat.dvd_iff_mod_eq_zero.mpr (by omega))]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  unfold srsLegWidth
  rw [hIcc1, hIcc2, hIcc3, hIcc4, hIcc5, hIcc6]
  simp [hd1, hd2, hd3, hd4, hd5, hd6]

end OMA.S_oeis_a364414

theorem OMA.solution : type_of% @OMA.S_oeis_a364414.main := by
  intro n hn
  by_cases h20 : n ≤ 20
  · have hnot := OMA.S_oeis_a364414.not_isA364414_of_le_20 hn h20
    refine ⟨?_, ?_, fun h => (hnot h).elim⟩
    · constructor
      · intro h; exact (hnot h).elim
      · intro h; omega
    · constructor
      · intro h; exact (hnot h).elim
      · intro h; omega
  · have h21 : 21 ≤ n := by omega
    have hiff := OMA.S_oeis_a364414.isA364414_iff_of_ge_21 h21
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; exact ⟨by omega, hiff.mp h⟩
      · intro h; exact hiff.mpr h.2
    · constructor
      · intro h; have := hiff.mp h; omega
      · intro h; exact hiff.mpr (by omega)
    · intro h
      have hmod := hiff.mp h
      exact ⟨OMA.S_oeis_a364414.srsRowLen_ge_6 h21,
        OMA.S_oeis_a364414.srsLegWidths_of_cond h21 (by omega) (by omega)⟩
