import OMAReductions.R_oeis_a051451_R1
import Mathlib

-- Step oeis-a051451.R1.H1: hypothesis H1 of reduction oeis-a051451.R1
-- Credit: @nerd27dk
-- Finite part (3 ≤ n ≤ 13): explicit witnesses replayed from the reduction's
-- finite_part by @hafidh561 (private there, re-proved here).

open OMA.S_oeis_a051451

set_option maxRecDepth 10000 in
private lemma xn3 : x 3 = 3 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 3 = 1 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an3 : a 3 = 6 := by
  unfold a
  rw [xn3]
  decide +kernel

private lemma case3 :
    ∃ p : ℕ, p < a 3 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 3 + p).Prime ∧ (a 3 + p + 2).Prime :=
  ⟨5, by rw [an3]; norm_num, by norm_num, by norm_num, by rw [an3]; norm_num,
    by rw [an3]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn4 : x 4 = 4 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 4 = 2 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an4 : a 4 = 12 := by
  unfold a
  rw [xn4]
  decide +kernel

private lemma case4 :
    ∃ p : ℕ, p < a 4 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 4 + p).Prime ∧ (a 4 + p + 2).Prime :=
  ⟨5, by rw [an4]; norm_num, by norm_num, by norm_num, by rw [an4]; norm_num,
    by rw [an4]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn5 : x 5 = 5 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 5 = 3 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an5 : a 5 = 60 := by
  unfold a
  rw [xn5]
  decide +kernel

private lemma case5 :
    ∃ p : ℕ, p < a 5 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 5 + p).Prime ∧ (a 5 + p + 2).Prime :=
  ⟨11, by rw [an5]; norm_num, by norm_num, by norm_num, by rw [an5]; norm_num,
    by rw [an5]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn6 : x 6 = 7 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 7 = 4 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an6 : a 6 = 420 := by
  unfold a
  rw [xn6]
  decide +kernel

private lemma case6 :
    ∃ p : ℕ, p < a 6 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 6 + p).Prime ∧ (a 6 + p + 2).Prime :=
  ⟨11, by rw [an6]; norm_num, by norm_num, by norm_num, by rw [an6]; norm_num,
    by rw [an6]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn7 : x 7 = 8 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 8 = 5 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an7 : a 7 = 840 := by
  unfold a
  rw [xn7]
  decide +kernel

private lemma case7 :
    ∃ p : ℕ, p < a 7 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 7 + p).Prime ∧ (a 7 + p + 2).Prime :=
  ⟨17, by rw [an7]; norm_num, by norm_num, by norm_num, by rw [an7]; norm_num,
    by rw [an7]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn8 : x 8 = 9 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 9 = 6 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an8 : a 8 = 2520 := by
  unfold a
  rw [xn8]
  decide +kernel

private lemma case8 :
    ∃ p : ℕ, p < a 8 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 8 + p).Prime ∧ (a 8 + p + 2).Prime :=
  ⟨29, by rw [an8]; norm_num, by norm_num, by norm_num, by rw [an8]; norm_num,
    by rw [an8]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn9 : x 9 = 11 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 11 = 7 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an9 : a 9 = 27720 := by
  unfold a
  rw [xn9]
  decide +kernel

private lemma case9 :
    ∃ p : ℕ, p < a 9 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 9 + p).Prime ∧ (a 9 + p + 2).Prime :=
  ⟨17, by rw [an9]; norm_num, by norm_num, by norm_num, by rw [an9]; norm_num,
    by rw [an9]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn10 : x 10 = 13 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 13 = 8 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an10 : a 10 = 360360 := by
  unfold a
  rw [xn10]
  decide +kernel

private lemma case10 :
    ∃ p : ℕ, p < a 10 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 10 + p).Prime ∧ (a 10 + p + 2).Prime :=
  ⟨149, by rw [an10]; norm_num, by norm_num, by norm_num, by rw [an10]; norm_num,
    by rw [an10]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn11 : x 11 = 16 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 16 = 9 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an11 : a 11 = 720720 := by
  unfold a
  rw [xn11]
  decide +kernel

private lemma case11 :
    ∃ p : ℕ, p < a 11 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 11 + p).Prime ∧ (a 11 + p + 2).Prime :=
  ⟨71, by rw [an11]; norm_num, by norm_num, by norm_num, by rw [an11]; norm_num,
    by rw [an11]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn12 : x 12 = 17 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 17 = 10 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an12 : a 12 = 12252240 := by
  unfold a
  rw [xn12]
  decide +kernel

private lemma case12 :
    ∃ p : ℕ, p < a 12 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 12 + p).Prime ∧ (a 12 + p + 2).Prime :=
  ⟨29, by rw [an12]; norm_num, by norm_num, by norm_num, by rw [an12]; norm_num,
    by rw [an12]; norm_num⟩

set_option maxRecDepth 10000 in
private lemma xn13 : x 13 = 19 := by
  unfold x
  norm_num
  rw [← show Nat.count IsPrimePow 19 = 11 from by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

set_option maxRecDepth 10000 in
private lemma an13 : a 13 = 232792560 := by
  unfold a
  rw [xn13]
  decide +kernel

private lemma case13 :
    ∃ p : ℕ, p < a 13 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 13 + p).Prime ∧ (a 13 + p + 2).Prime :=
  ⟨59, by rw [an13]; norm_num, by norm_num, by norm_num, by rw [an13]; norm_num,
    by rw [an13]; norm_num⟩

theorem OMA.solution : OMA.R_oeis_a051451_R1.H1 := by
  intro n h3 h13
  interval_cases n
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
