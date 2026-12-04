import OMAReductions.R_oeis_a262747_R1

-- Proof of oeis-a262747.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a262747_R1_H1

open OMA.S_oeis_a262747

private def phiSq : List ℕ := [0, 1, 2, 6, 8, 20, 12, 42, 32, 54, 40, 110, 48, 156, 84, 120, 128, 272]

private lemma phiSq_eq {k : ℕ} (hk : k ≤ 17) :
    Nat.totient (k ^ 2) = phiSq.getD k 0 := by
  interval_cases k <;> decide +kernel

private def excList : List ℕ := [1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243]

private def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 1), (0, 1, 1, 0, 0, 2), (0, 1, 2, 0, 1, 2), (1, 1, 2, 1, 1, 2), (0, 2, 1, 0, 2, 1), (1, 2, 1, 0, 2, 2), (1, 2, 2, 0, 1, 3), (0, 0, 4, 0, 0, 4), (2, 2, 1, 0, 1, 4), (0, 3, 1, 2, 2, 2), (0, 3, 2, 1, 2, 3), (1, 3, 2, 0, 2, 4), (1, 2, 4, 1, 2, 4), (2, 3, 1, 2, 2, 3), (2, 3, 2, 0, 3, 3), (2, 2, 4, 2, 2, 4), (0, 4, 1, 0, 3, 4), (1, 4, 1, 0, 4, 2), (1, 4, 2, 2, 3, 3), (3, 3, 2, 0, 0, 5), (2, 4, 1, 2, 3, 4), (2, 4, 2, 0, 4, 3), (1, 4, 3, 1, 4, 3), (0, 4, 4, 0, 2, 5), (1, 4, 4, 1, 2, 5), (0, 5, 1, 3, 4, 1), (0, 5, 2, 3, 4, 2), (1, 5, 2, 2, 4, 4), (0, 3, 5, 1, 4, 6), (2, 5, 1, 3, 3, 6), (2, 5, 2, 0, 5, 3), (2, 4, 6, 2, 4, 6), (4, 4, 1, 0, 5, 4), (4, 4, 2, 1, 5, 4), (2, 5, 3, 2, 5, 3), (3, 5, 2, 0, 4, 5), (0, 6, 1, 2, 5, 4), (1, 6, 1, 0, 6, 2), (1, 6, 2, 1, 6, 2), (4, 4, 4, 2, 4, 5), (2, 6, 1, 2, 5, 6), (4, 5, 1, 2, 6, 2), (4, 5, 2, 1, 6, 3), (0, 6, 4, 4, 4, 6), (1, 6, 4, 0, 5, 5), (3, 6, 1, 2, 6, 3), (3, 6, 2, 4, 5, 3), (2, 6, 4, 0, 6, 6), (4, 5, 4, 2, 5, 5), (0, 7, 1, 2, 2, 7), (0, 7, 2, 3, 6, 3), (1, 7, 2, 5, 5, 2), (4, 6, 1, 3, 6, 4), (2, 7, 1, 4, 6, 2), (2, 7, 2, 0, 7, 3), (0, 6, 5, 0, 4, 10), (0, 7, 4, 1, 6, 5), (4, 6, 3, 1, 7, 4), (2, 7, 3, 1, 4, 7), (3, 7, 2, 4, 6, 4), (2, 7, 4, 4, 5, 5), (5, 6, 1, 1, 7, 6), (5, 6, 2, 0, 3, 9), (4, 6, 6, 4, 4, 8), (0, 8, 1, 3, 6, 5), (1, 8, 1, 4, 7, 1), (1, 8, 2, 4, 7, 2), (0, 6, 8, 0, 6, 8), (2, 8, 1, 5, 6, 4), (2, 8, 2, 0, 8, 3), (1, 8, 3, 4, 7, 3), (0, 8, 4, 4, 6, 5), (6, 6, 1, 1, 8, 4), (3, 8, 1, 6, 6, 2), (3, 8, 2, 3, 8, 2), (5, 7, 2, 2, 8, 4), (1, 8, 6, 4, 7, 6), (6, 6, 3, 0, 6, 7), (3, 8, 3, 1, 6, 7), (6, 6, 4, 2, 8, 6), (4, 8, 1, 3, 8, 4), (0, 9, 1, 4, 8, 2), (0, 9, 2, 4, 5, 7), (1, 9, 2, 0, 8, 5), (1, 8, 5, 4, 7, 5), (2, 9, 1, 6, 7, 1), (2, 9, 2, 6, 7, 2), (4, 8, 4, 2, 8, 5), (0, 9, 4, 0, 7, 10), (5, 8, 1, 1, 9, 4), (5, 8, 2, 2, 9, 3), (3, 9, 2, 6, 6, 5), (2, 9, 4, 6, 7, 4), (1, 9, 6, 4, 6, 7), (5, 8, 3, 2, 7, 7), (0, 8, 8, 0, 8, 8), (5, 8, 4, 2, 9, 6), (4, 9, 1, 3, 9, 4), (4, 9, 2, 3, 6, 9), (7, 7, 2, 4, 8, 5), (0, 10, 1, 6, 8, 1), (1, 10, 1, 0, 10, 2), (1, 10, 2, 4, 9, 3), (6, 6, 8, 0, 8, 10), (2, 10, 1, 4, 9, 4), (2, 10, 2, 0, 10, 3), (1, 10, 3, 1, 8, 7), (5, 9, 2, 0, 10, 4), (1, 10, 4, 5, 8, 5), (3, 10, 1, 2, 10, 3), (3, 10, 2, 0, 1, 11), (2, 10, 4, 0, 10, 6), (1, 10, 6, 0, 9, 8), (7, 8, 1, 5, 9, 4), (7, 8, 2, 3, 10, 3), (2, 10, 6, 2, 8, 12), (4, 10, 1, 3, 10, 4), (6, 9, 1, 4, 10, 2), (6, 9, 2, 7, 8, 3), (0, 10, 5, 6, 8, 5), (7, 8, 4, 1, 10, 5), (0, 11, 1, 4, 10, 3), (0, 11, 2, 6, 9, 3), (1, 11, 2, 4, 10, 4), (6, 9, 4, 7, 8, 6), (2, 11, 1, 5, 10, 1), (2, 11, 2, 5, 10, 2), (4, 10, 6, 4, 8, 12), (8, 8, 1, 0, 11, 4), (8, 8, 2, 1, 11, 4), (2, 11, 3, 5, 10, 3), (3, 11, 2, 7, 9, 2), (2, 11, 4, 5, 10, 4), (8, 8, 3, 1, 11, 6), (0, 9, 9, 0, 5, 11), (8, 8, 4, 4, 10, 5), (6, 10, 1, 6, 9, 5), (4, 11, 1, 6, 10, 2), (4, 11, 2, 4, 9, 7), (8, 8, 6, 0, 10, 10), (0, 11, 5, 3, 10, 8), (6, 10, 3, 3, 11, 6), (4, 11, 3, 1, 10, 7), (6, 10, 4, 2, 10, 10), (0, 12, 1, 4, 11, 4), (1, 12, 1, 8, 9, 1), (1, 12, 2, 8, 9, 2), (5, 11, 2, 8, 8, 5), (2, 12, 1, 4, 11, 6), (7, 10, 1, 2, 12, 2), (7, 10, 2, 1, 12, 3), (0, 12, 4, 2, 10, 12), (1, 12, 4, 8, 9, 4), (3, 12, 1, 2, 12, 3), (3, 12, 2, 7, 10, 3), (2, 12, 4, 6, 10, 5), (7, 10, 4, 4, 11, 5), (6, 11, 1, 5, 11, 6), (6, 11, 2, 3, 12, 3), (2, 12, 6, 8, 8, 8), (4, 12, 1, 3, 12, 4), (4, 12, 2, 3, 11, 8), (6, 11, 3, 0, 11, 7), (9, 9, 2, 0, 12, 5), (8, 10, 1, 6, 11, 4), (8, 10, 2, 4, 12, 3), (2, 11, 7, 5, 10, 7), (4, 12, 4, 2, 12, 5), (7, 10, 5, 6, 11, 6), (0, 13, 1, 5, 12, 1), (0, 13, 2, 5, 12, 2), (1, 13, 2, 7, 11, 2), (3, 12, 5, 2, 11, 12), (2, 13, 1, 9, 9, 6), (2, 13, 2, 0, 13, 3), (8, 10, 6, 0, 12, 8), (0, 13, 4, 5, 12, 4), (1, 13, 4, 7, 11, 4), (2, 13, 3, 4, 11, 7), (3, 13, 2, 4, 12, 5), (6, 12, 1, 2, 13, 4), (9, 10, 1, 6, 12, 2), (9, 10, 2, 3, 8, 11), (8, 10, 5, 0, 12, 10), (2, 13, 6, 3, 12, 8), (4, 13, 1, 8, 11, 1), (4, 13, 2, 8, 11, 2), (6, 12, 4, 2, 12, 10), (9, 10, 4, 0, 13, 5), (3, 13, 6, 2, 12, 7), (4, 13, 3, 8, 11, 3), (6, 12, 6, 4, 12, 8), (4, 13, 4, 8, 11, 4), (7, 12, 1, 9, 9, 8), (7, 12, 2, 3, 12, 7), (5, 13, 2, 8, 10, 8), (0, 14, 1, 4, 13, 6), (1, 14, 1, 0, 14, 2), (1, 14, 2, 7, 12, 3), (6, 12, 5, 4, 12, 10), (2, 14, 1, 10, 10, 1), (2, 14, 2, 10, 10, 2), (1, 14, 3, 7, 10, 9), (9, 11, 2, 0, 14, 4), (1, 14, 4, 4, 13, 5), (3, 14, 1, 6, 13, 1), (3, 14, 2, 6, 13, 2), (2, 14, 4, 10, 10, 4), (8, 12, 1, 1, 14, 6), (8, 12, 2, 9, 11, 4), (3, 14, 3, 6, 13, 3), (2, 14, 6, 10, 10, 6), (4, 14, 1, 3, 14, 4), (4, 14, 2, 8, 12, 3), (2, 13, 7, 2, 13, 7), (8, 12, 4, 0, 14, 5), (1, 14, 5, 3, 14, 6), (4, 14, 3, 8, 10, 9), (3, 10, 11, 3, 10, 11), (7, 13, 2, 4, 14, 4), (9, 10, 10, 2, 13, 12), (5, 14, 1, 10, 11, 1), (5, 14, 2, 10, 11, 2), (4, 14, 6, 2, 8, 13), (3, 14, 5, 6, 13, 5), (0, 15, 1, 9, 12, 1), (0, 15, 2, 9, 12, 2), (1, 15, 2, 8, 12, 5), (5, 14, 4, 10, 11, 4), (2, 15, 1, 7, 13, 6), (2, 15, 2, 0, 15, 3), (4, 14, 5, 2, 14, 8), (6, 14, 1, 0, 15, 4), (8, 13, 1, 6, 14, 2), (8, 13, 2, 2, 15, 3), (3, 15, 2, 0, 14, 10), (2, 15, 4, 0, 15, 6), (6, 14, 3, 1, 15, 6), (8, 13, 3, 1, 14, 7), (6, 14, 4, 8, 12, 8), (8, 13, 4, 5, 14, 5), (4, 15, 1, 3, 15, 4), (4, 15, 2, 4, 15, 2), (11, 11, 2, 6, 14, 6), (10, 12, 1, 0, 15, 5), (7, 14, 1, 10, 12, 2), (7, 14, 2, 4, 15, 3), (8, 12, 10, 2, 14, 12), (4, 15, 4, 2, 15, 5), (10, 12, 3, 11, 11, 4)]

private def allPrevLe (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    (if k = 0 then true else decide (phiSq.getD k 0 ≤ n)) && allPrevLe n k

private lemma allPrevLe_sound (n z : ℕ) (hz : z ≤ 17) (hchk : allPrevLe n z = true) :
    ∀ k ∈ Finset.Ioo 0 z, Nat.totient (k ^ 2) ≤ n := by
  induction z with
  | zero => intro k hk; simp at hk
  | succ m ih =>
    simp only [allPrevLe, Bool.and_eq_true] at hchk
    intro k hk
    rw [Finset.mem_Ioo] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk.2 with hlt | heq
    · exact ih (by omega) hchk.2 k (Finset.mem_Ioo.mpr ⟨hk.1, hlt⟩)
    · rw [heq]
      have h1 := hchk.1
      have hm0 : m ≠ 0 := by omega
      rw [if_neg hm0, decide_eq_true_eq] at h1
      rw [phiSq_eq (by omega)]
      exact h1

private def checkTriple (n x y z : ℕ) : Bool :=
  decide (x ≤ n) && decide (y ≤ n) && decide (1 ≤ z) && decide (z ≤ 16) && decide (z ≤ n) &&
  decide (x ^ 2 + y ^ 2 + phiSq.getD z 0 = n) &&
  decide (x ≤ y) && decide ((x * y * z) % 2 = 0) &&
  allPrevLe n z

private lemma checkTriple_mem (n x y z : ℕ) (hchk : checkTriple n x y z = true) :
    (x, y, z) ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.Icc 1 n).filter
      (fun q => q.1 ^ 2 + q.2.1 ^ 2 + Nat.totient (q.2.2 ^ 2) = n ∧ q.1 ≤ q.2.1 ∧
        2 ∣ q.1 * q.2.1 * q.2.2 ∧ ∀ k ∈ Finset.Ioo 0 q.2.2, Nat.totient (k ^ 2) ≤ n) := by
  unfold checkTriple at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hxn, hyn⟩, hz1⟩, hz16⟩, hzn⟩, heq⟩, hxy⟩, h2⟩, hprev⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_Icc]
  dsimp only
  refine ⟨⟨by omega, by omega, hz1, hzn⟩, ?_, hxy, Nat.dvd_of_mod_eq_zero h2, allPrevLe_sound n z (by omega) hprev⟩
  rw [phiSq_eq (by omega)]
  exact heq

private def checkRow (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x1, y1, z1, x2, y2, z2) := r
  checkTriple n x1 y1 z1 &&
  (excList.contains n ||
    (checkTriple n x2 y2 z2 && decide ((x1, y1, z1) ≠ (x2, y2, z2))))

private lemma witnesses_ok :
    ∀ n : Fin 251, 1 ≤ n.val → checkRow n.val (witnesses.getD n.val (0, 0, 0, 0, 0, 0)) = true := by
  decide +kernel

private lemma excList_sub (n : ℕ) (h : excList.contains n = true) :
    n ∈ ({1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759,
      923, 1443, 1551, 1839, 2739, 2883} : Finset ℕ) := by
  have hm : n ∈ excList := List.contains_iff_mem.mp h
  unfold excList at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma a_zero : a 0 = 0 := by decide

private lemma a_pos_of_check {n x1 y1 z1 : ℕ} (h1 : checkTriple n x1 y1 z1 = true) :
    0 < a n := by
  unfold a
  exact Finset.card_pos.mpr ⟨(x1, y1, z1), checkTriple_mem n x1 y1 z1 h1⟩

private lemma a_ge_two_of_check {n x1 y1 z1 x2 y2 z2 : ℕ}
    (h1 : checkTriple n x1 y1 z1 = true) (h2 : checkTriple n x2 y2 z2 = true)
    (hne : (x1, y1, z1) ≠ (x2, y2, z2)) :
    2 ≤ a n := by
  unfold a
  exact Finset.one_lt_card.mpr ⟨(x1, y1, z1), checkTriple_mem n x1 y1 z1 h1,
    (x2, y2, z2), checkTriple_mem n x2 y2 z2 h2, hne⟩

end OMA.P_oeis_a262747_R1_H1

theorem OMA.solution : OMA.R_oeis_a262747_R1.H1 := by
  intro n hn250
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by rw [OMA.P_oeis_a262747_R1_H1.a_zero]; omega)⟩
  · have hrow := OMA.P_oeis_a262747_R1_H1.witnesses_ok ⟨n, by omega⟩ (by dsimp; omega)
    rcases hr : OMA.P_oeis_a262747_R1_H1.witnesses.getD n (0, 0, 0, 0, 0, 0) with ⟨x1, y1, z1, x2, y2, z2⟩
    dsimp only at hrow
    rw [hr] at hrow
    unfold OMA.P_oeis_a262747_R1_H1.checkRow at hrow
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
    refine ⟨fun _ => OMA.P_oeis_a262747_R1_H1.a_pos_of_check hrow.1, fun ha1 => ?_⟩
    rcases hrow.2 with hexc | ⟨hchk2, hne⟩
    · exact OMA.P_oeis_a262747_R1_H1.excList_sub n hexc
    · have h2 := OMA.P_oeis_a262747_R1_H1.a_ge_two_of_check hrow.1 hchk2 hne
      omega
