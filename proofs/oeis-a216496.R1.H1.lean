import OMAReductions.R_oeis_a216496_R1
import Mathlib

/-! The 25th term of A216496 is 557.

`a 25` is `Nat.nth IsTerm 24`. Since 557 is a term and exactly 24 terms lie below it
(2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 47, 61, 67, 71, 73, 89, 109, 137, 179, 211, 277,
337, 379, 499), `Nat.nth_count` gives the value. The count is built up in blocks of 20
numbers with `Nat.count_add`, so that each block is a small finite check for the kernel
(`decide +kernel`); one check of all 557 numbers at once does not fit in memory. -/

namespace A216496

open OMA.S_oeis_a216496

lemma term_557 : IsTerm 557 := by decide +kernel

lemma c0 : Nat.count IsTerm 0 = 0 := Nat.count_zero _

lemma c20 : Nat.count IsTerm 20 = 8 := by
  rw [show (20 : ℕ) = 0 + 20 from rfl, Nat.count_add, c0]
  decide +kernel

lemma c40 : Nat.count IsTerm 40 = 10 := by
  rw [show (40 : ℕ) = 20 + 20 from rfl, Nat.count_add, c20]
  decide +kernel

lemma c60 : Nat.count IsTerm 60 = 11 := by
  rw [show (60 : ℕ) = 40 + 20 from rfl, Nat.count_add, c40]
  decide +kernel

lemma c80 : Nat.count IsTerm 80 = 15 := by
  rw [show (80 : ℕ) = 60 + 20 from rfl, Nat.count_add, c60]
  decide +kernel

lemma c100 : Nat.count IsTerm 100 = 16 := by
  rw [show (100 : ℕ) = 80 + 20 from rfl, Nat.count_add, c80]
  decide +kernel

lemma c120 : Nat.count IsTerm 120 = 17 := by
  rw [show (120 : ℕ) = 100 + 20 from rfl, Nat.count_add, c100]
  decide +kernel

lemma c140 : Nat.count IsTerm 140 = 18 := by
  rw [show (140 : ℕ) = 120 + 20 from rfl, Nat.count_add, c120]
  decide +kernel

lemma c160 : Nat.count IsTerm 160 = 18 := by
  rw [show (160 : ℕ) = 140 + 20 from rfl, Nat.count_add, c140]
  decide +kernel

lemma c180 : Nat.count IsTerm 180 = 19 := by
  rw [show (180 : ℕ) = 160 + 20 from rfl, Nat.count_add, c160]
  decide +kernel

lemma c200 : Nat.count IsTerm 200 = 19 := by
  rw [show (200 : ℕ) = 180 + 20 from rfl, Nat.count_add, c180]
  decide +kernel

lemma c220 : Nat.count IsTerm 220 = 20 := by
  rw [show (220 : ℕ) = 200 + 20 from rfl, Nat.count_add, c200]
  decide +kernel

lemma c240 : Nat.count IsTerm 240 = 20 := by
  rw [show (240 : ℕ) = 220 + 20 from rfl, Nat.count_add, c220]
  decide +kernel

lemma c260 : Nat.count IsTerm 260 = 20 := by
  rw [show (260 : ℕ) = 240 + 20 from rfl, Nat.count_add, c240]
  decide +kernel

lemma c280 : Nat.count IsTerm 280 = 21 := by
  rw [show (280 : ℕ) = 260 + 20 from rfl, Nat.count_add, c260]
  decide +kernel

lemma c300 : Nat.count IsTerm 300 = 21 := by
  rw [show (300 : ℕ) = 280 + 20 from rfl, Nat.count_add, c280]
  decide +kernel

lemma c320 : Nat.count IsTerm 320 = 21 := by
  rw [show (320 : ℕ) = 300 + 20 from rfl, Nat.count_add, c300]
  decide +kernel

lemma c340 : Nat.count IsTerm 340 = 22 := by
  rw [show (340 : ℕ) = 320 + 20 from rfl, Nat.count_add, c320]
  decide +kernel

lemma c360 : Nat.count IsTerm 360 = 22 := by
  rw [show (360 : ℕ) = 340 + 20 from rfl, Nat.count_add, c340]
  decide +kernel

lemma c380 : Nat.count IsTerm 380 = 23 := by
  rw [show (380 : ℕ) = 360 + 20 from rfl, Nat.count_add, c360]
  decide +kernel

lemma c400 : Nat.count IsTerm 400 = 23 := by
  rw [show (400 : ℕ) = 380 + 20 from rfl, Nat.count_add, c380]
  decide +kernel

lemma c420 : Nat.count IsTerm 420 = 23 := by
  rw [show (420 : ℕ) = 400 + 20 from rfl, Nat.count_add, c400]
  decide +kernel

lemma c440 : Nat.count IsTerm 440 = 23 := by
  rw [show (440 : ℕ) = 420 + 20 from rfl, Nat.count_add, c420]
  decide +kernel

lemma c460 : Nat.count IsTerm 460 = 23 := by
  rw [show (460 : ℕ) = 440 + 20 from rfl, Nat.count_add, c440]
  decide +kernel

lemma c480 : Nat.count IsTerm 480 = 23 := by
  rw [show (480 : ℕ) = 460 + 20 from rfl, Nat.count_add, c460]
  decide +kernel

lemma c500 : Nat.count IsTerm 500 = 24 := by
  rw [show (500 : ℕ) = 480 + 20 from rfl, Nat.count_add, c480]
  decide +kernel

lemma c520 : Nat.count IsTerm 520 = 24 := by
  rw [show (520 : ℕ) = 500 + 20 from rfl, Nat.count_add, c500]
  decide +kernel

lemma c540 : Nat.count IsTerm 540 = 24 := by
  rw [show (540 : ℕ) = 520 + 20 from rfl, Nat.count_add, c520]
  decide +kernel

lemma c557 : Nat.count IsTerm 557 = 24 := by
  rw [show (557 : ℕ) = 540 + 17 from rfl, Nat.count_add, c540]
  decide +kernel

end A216496

theorem OMA.solution : OMA.R_oeis_a216496_R1.H1 := by
  show OMA.S_oeis_a216496.a 25 = 557
  unfold OMA.S_oeis_a216496.a
  rw [show (25 - 1 : ℕ) = Nat.count OMA.S_oeis_a216496.IsTerm 557 from A216496.c557.symm]
  exact Nat.nth_count A216496.term_557
