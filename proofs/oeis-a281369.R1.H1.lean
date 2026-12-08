import OMAReductions.R_oeis_a281369_R1

/-! The small cycles of A280864: the first 51 terms are computed step by step from the greedy
rule, and each start value below 25 is followed around its cycle. -/

namespace OMA.A281369H1

open OMA.S_oeis_a281369

theorem rad_1 : rad 1 = 1 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_2 : rad 2 = 2 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_3 : rad 3 = 3 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_4 : rad 4 = 2 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_5 : rad 5 = 5 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_6 : rad 6 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_7 : rad 7 = 7 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_8 : rad 8 = 2 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_9 : rad 9 = 3 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_10 : rad 10 = 10 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_11 : rad 11 = 11 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_12 : rad 12 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_13 : rad 13 = 13 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_14 : rad 14 = 14 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_15 : rad 15 = 15 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_16 : rad 16 = 2 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_17 : rad 17 = 17 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_18 : rad 18 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_19 : rad 19 = 19 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_20 : rad 20 = 10 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_21 : rad 21 = 21 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_22 : rad 22 = 22 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_23 : rad 23 = 23 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_24 : rad 24 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_25 : rad 25 = 5 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_26 : rad 26 = 26 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_27 : rad 27 = 3 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_28 : rad 28 = 14 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_29 : rad 29 = 29 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_30 : rad 30 = 30 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_31 : rad 31 = 31 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_32 : rad 32 = 2 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_33 : rad 33 = 33 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_34 : rad 34 = 34 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_35 : rad 35 = 35 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_36 : rad 36 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_38 : rad 38 = 38 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_39 : rad 39 = 39 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_40 : rad 40 = 10 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_42 : rad 42 = 42 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_44 : rad 44 = 22 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_45 : rad 45 = 15 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_46 : rad 46 = 46 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_48 : rad 48 = 6 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_49 : rad 49 = 7 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_52 : rad 52 = 26 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_55 : rad 55 = 55 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_58 : rad 58 = 58 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_62 : rad 62 = 62 := by simp [rad, ← Nat.toFinset_factors]

theorem rad_77 : rad 77 = 77 := by simp [rad, ← Nat.toFinset_factors]


theorem next_eq (l : List ℕ) (x0 x1 r0 r1 w m v : ℕ) (g0 : l.getD 0 1 = x0) (g1 : l.getD 1 1 = x1)
    (h0 : rad x0 = r0) (h1 : rad x1 = r1) (hw : Nat.gcd r0 r1 = w) (hm : r0 / w = m)
    (hmem : 0 < v ∧ m ∣ v ∧ v ∉ l ∧ Nat.Coprime w v)
    (hlt : ∀ k < v, ¬ (0 < k ∧ m ∣ k ∧ k ∉ l ∧ Nat.Coprime w k)) : next l = v := by
  have e : next l = sInf {k | 0 < k ∧ m ∣ k ∧ k ∉ l ∧ Nat.Coprime w k} := by
    simp only [next, g0, g1, h0, h1, hw, hm]
  rw [e]
  apply le_antisymm (Nat.sInf_le hmem)
  have hs := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ m ∣ k ∧ k ∉ l ∧ Nat.Coprime w k}) ⟨v, hmem⟩
  exact le_of_not_gt fun h => hlt _ h hs

theorem T0 : terms 0 = [2, 1] := rfl

theorem T1 : terms 1 = [4, 2, 1] := by
  rw [show terms 1 = next (terms 0) :: terms 0 from rfl, T0]
  rw [next_eq [2, 1] 2 1 2 1 1 2 4 rfl rfl rad_2 rad_1
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T2 : terms 2 = [3, 4, 2, 1] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, T1]
  rw [next_eq [4, 2, 1] 4 2 2 2 2 1 3 rfl rfl rad_4 rad_2
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T3 : terms 3 = [6, 3, 4, 2, 1] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, T2]
  rw [next_eq [3, 4, 2, 1] 3 4 3 2 1 3 6 rfl rfl rad_3 rad_4
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T4 : terms 4 = [8, 6, 3, 4, 2, 1] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, T3]
  rw [next_eq [6, 3, 4, 2, 1] 6 3 6 3 3 2 8 rfl rfl rad_6 rad_3
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T5 : terms 5 = [5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, T4]
  rw [next_eq [8, 6, 3, 4, 2, 1] 8 6 2 6 2 1 5 rfl rfl rad_8 rad_6
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T6 : terms 6 = [10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, T5]
  rw [next_eq [5, 8, 6, 3, 4, 2, 1] 5 8 5 2 1 5 10 rfl rfl rad_5 rad_8
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T7 : terms 7 = [12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, T6]
  rw [next_eq [10, 5, 8, 6, 3, 4, 2, 1] 10 5 10 5 5 2 12 rfl rfl rad_10 rad_5
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T8 : terms 8 = [9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 8 = next (terms 7) :: terms 7 from rfl, T7]
  rw [next_eq [12, 10, 5, 8, 6, 3, 4, 2, 1] 12 10 6 10 2 3 9 rfl rfl rad_12 rad_10
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T9 : terms 9 = [7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 9 = next (terms 8) :: terms 8 from rfl, T8]
  rw [next_eq [9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 9 12 3 6 3 1 7 rfl rfl rad_9 rad_12
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T10 : terms 10 = [14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 10 = next (terms 9) :: terms 9 from rfl, T9]
  rw [next_eq [7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 7 9 7 3 1 7 14 rfl rfl rad_7 rad_9
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T11 : terms 11 = [16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 11 = next (terms 10) :: terms 10 from rfl, T10]
  rw [next_eq [14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 14 7 14 7 7 2 16 rfl rfl rad_14 rad_7
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T12 : terms 12 = [11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 12 = next (terms 11) :: terms 11 from rfl, T11]
  rw [next_eq [16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 16 14 2 14 2 1 11 rfl rfl rad_16 rad_14
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T13 : terms 13 = [22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 13 = next (terms 12) :: terms 12 from rfl, T12]
  rw [next_eq [11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 11 16 11 2 1 11 22 rfl rfl rad_11 rad_16
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T14 : terms 14 = [18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 14 = next (terms 13) :: terms 13 from rfl, T13]
  rw [next_eq [22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 22 11 22 11 11 2 18 rfl rfl rad_22 rad_11
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T15 : terms 15 = [15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 15 = next (terms 14) :: terms 14 from rfl, T14]
  rw [next_eq [18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 18 22 6 22 2 3 15 rfl rfl rad_18 rad_22
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T16 : terms 16 = [20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 16 = next (terms 15) :: terms 15 from rfl, T15]
  rw [next_eq [15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 15 18 15 6 3 5 20 rfl rfl rad_15 rad_18
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T17 : terms 17 = [24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 17 = next (terms 16) :: terms 16 from rfl, T16]
  rw [next_eq [20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 20 15 10 15 5 2 24 rfl rfl rad_20 rad_15
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T18 : terms 18 = [21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 18 = next (terms 17) :: terms 17 from rfl, T17]
  rw [next_eq [24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 24 20 6 10 2 3 21 rfl rfl rad_24 rad_20
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T19 : terms 19 = [28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 19 = next (terms 18) :: terms 18 from rfl, T18]
  rw [next_eq [21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 21 24 21 6 3 7 28 rfl rfl rad_21 rad_24
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T20 : terms 20 = [26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 20 = next (terms 19) :: terms 19 from rfl, T19]
  rw [next_eq [28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 28 21 14 21 7 2 26 rfl rfl rad_28 rad_21
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T21 : terms 21 = [13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 21 = next (terms 20) :: terms 20 from rfl, T20]
  rw [next_eq [26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 26 28 26 14 2 13 13 rfl rfl rad_26 rad_28
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T22 : terms 22 = [17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 22 = next (terms 21) :: terms 21 from rfl, T21]
  rw [next_eq [13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 13 26 13 26 13 1 17 rfl rfl rad_13 rad_26
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T23 : terms 23 = [34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 23 = next (terms 22) :: terms 22 from rfl, T22]
  rw [next_eq [17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 17 13 17 13 1 17 34 rfl rfl rad_17 rad_13
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T24 : terms 24 = [30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 24 = next (terms 23) :: terms 23 from rfl, T23]
  rw [next_eq [34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 34 17 34 17 17 2 30 rfl rfl rad_34 rad_17
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T25 : terms 25 = [45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 25 = next (terms 24) :: terms 24 from rfl, T24]
  rw [next_eq [30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 30 34 30 34 2 15 45 rfl rfl rad_30 rad_34
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T26 : terms 26 = [19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 26 = next (terms 25) :: terms 25 from rfl, T25]
  rw [next_eq [45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 45 30 15 30 15 1 19 rfl rfl rad_45 rad_30
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T27 : terms 27 = [38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 27 = next (terms 26) :: terms 26 from rfl, T26]
  rw [next_eq [19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 19 45 19 15 1 19 38 rfl rfl rad_19 rad_45
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T28 : terms 28 = [32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 28 = next (terms 27) :: terms 27 from rfl, T27]
  rw [next_eq [38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 38 19 38 19 19 2 32 rfl rfl rad_38 rad_19
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T29 : terms 29 = [23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 29 = next (terms 28) :: terms 28 from rfl, T28]
  rw [next_eq [32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 32 38 2 38 2 1 23 rfl rfl rad_32 rad_38
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T30 : terms 30 = [46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 30 = next (terms 29) :: terms 29 from rfl, T29]
  rw [next_eq [23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 23 32 23 2 1 23 46 rfl rfl rad_23 rad_32
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T31 : terms 31 = [36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 31 = next (terms 30) :: terms 30 from rfl, T30]
  rw [next_eq [46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 46 23 46 23 23 2 36 rfl rfl rad_46 rad_23
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T32 : terms 32 = [27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 32 = next (terms 31) :: terms 31 from rfl, T31]
  rw [next_eq [36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 36 46 6 46 2 3 27 rfl rfl rad_36 rad_46
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T33 : terms 33 = [25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 33 = next (terms 32) :: terms 32 from rfl, T32]
  rw [next_eq [27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 27 36 3 6 3 1 25 rfl rfl rad_27 rad_36
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T34 : terms 34 = [35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 34 = next (terms 33) :: terms 33 from rfl, T33]
  rw [next_eq [25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 25 27 5 3 1 5 35 rfl rfl rad_25 rad_27
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T35 : terms 35 = [42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 35 = next (terms 34) :: terms 34 from rfl, T34]
  rw [next_eq [35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 35 25 35 5 5 7 42 rfl rfl rad_35 rad_25
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T36 : terms 36 = [48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 36 = next (terms 35) :: terms 35 from rfl, T35]
  rw [next_eq [42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 42 35 42 35 7 6 48 rfl rfl rad_42 rad_35
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T37 : terms 37 = [29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 37 = next (terms 36) :: terms 36 from rfl, T36]
  rw [next_eq [48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 48 42 6 42 6 1 29 rfl rfl rad_48 rad_42
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T38 : terms 38 = [58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 38 = next (terms 37) :: terms 37 from rfl, T37]
  rw [next_eq [29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 29 48 29 6 1 29 58 rfl rfl rad_29 rad_48
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T39 : terms 39 = [40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 39 = next (terms 38) :: terms 38 from rfl, T38]
  rw [next_eq [58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 58 29 58 29 29 2 40 rfl rfl rad_58 rad_29
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T40 : terms 40 = [55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 40 = next (terms 39) :: terms 39 from rfl, T39]
  rw [next_eq [40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 40 58 10 58 2 5 55 rfl rfl rad_40 rad_58
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T41 : terms 41 = [33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 41 = next (terms 40) :: terms 40 from rfl, T40]
  rw [next_eq [55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 55 40 55 10 5 11 33 rfl rfl rad_55 rad_40
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T42 : terms 42 = [39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 42 = next (terms 41) :: terms 41 from rfl, T41]
  rw [next_eq [33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 33 55 33 55 11 3 39 rfl rfl rad_33 rad_55
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T43 : terms 43 = [52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 43 = next (terms 42) :: terms 42 from rfl, T42]
  rw [next_eq [39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 39 33 39 33 3 13 52 rfl rfl rad_39 rad_33
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T44 : terms 44 = [44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 44 = next (terms 43) :: terms 43 from rfl, T43]
  rw [next_eq [52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 52 39 26 39 13 2 44 rfl rfl rad_52 rad_39
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T45 : terms 45 = [77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 45 = next (terms 44) :: terms 44 from rfl, T44]
  rw [next_eq [44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 44 52 22 26 2 11 77 rfl rfl rad_44 rad_52
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T46 : terms 46 = [49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 46 = next (terms 45) :: terms 45 from rfl, T45]
  rw [next_eq [77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 77 44 77 22 11 7 49 rfl rfl rad_77 rad_44
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T47 : terms 47 = [31, 49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 47 = next (terms 46) :: terms 46 from rfl, T46]
  rw [next_eq [49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 49 77 7 77 7 1 31 rfl rfl rad_49 rad_77
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T48 : terms 48 = [62, 31, 49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 48 = next (terms 47) :: terms 47 from rfl, T47]
  rw [next_eq [31, 49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 31 49 31 7 1 31 62 rfl rfl rad_31 rad_49
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem T49 : terms 49 = [50, 62, 31, 49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] := by
  rw [show terms 49 = next (terms 48) :: terms 48 from rfl, T48]
  rw [next_eq [62, 31, 49, 77, 44, 52, 39, 33, 55, 40, 58, 29, 48, 42, 35, 25, 27, 36, 46, 23, 32, 38, 19, 45, 30, 34, 17, 13, 26, 28, 21, 24, 20, 15, 18, 22, 11, 16, 14, 7, 9, 12, 10, 5, 8, 6, 3, 4, 2, 1] 62 31 62 31 31 2 50 rfl rfl rad_62 rad_31
    (by norm_num) (by norm_num) (by decide) (by decide)]

theorem t_1 : t 1 = 1 := by
  rw [t, T1]
  rfl

theorem t_2 : t 2 = 2 := by
  rw [t, T2]
  rfl

theorem t_3 : t 3 = 4 := by
  rw [t, T3]
  rfl

theorem t_4 : t 4 = 3 := by
  rw [t, T4]
  rfl

theorem t_5 : t 5 = 6 := by
  rw [t, T5]
  rfl

theorem t_6 : t 6 = 8 := by
  rw [t, T6]
  rfl

theorem t_7 : t 7 = 5 := by
  rw [t, T7]
  rfl

theorem t_8 : t 8 = 10 := by
  rw [t, T8]
  rfl

theorem t_9 : t 9 = 12 := by
  rw [t, T9]
  rfl

theorem t_10 : t 10 = 9 := by
  rw [t, T10]
  rfl

theorem t_11 : t 11 = 7 := by
  rw [t, T11]
  rfl

theorem t_12 : t 12 = 14 := by
  rw [t, T12]
  rfl

theorem t_13 : t 13 = 16 := by
  rw [t, T13]
  rfl

theorem t_14 : t 14 = 11 := by
  rw [t, T14]
  rfl

theorem t_15 : t 15 = 22 := by
  rw [t, T15]
  rfl

theorem t_16 : t 16 = 18 := by
  rw [t, T16]
  rfl

theorem t_17 : t 17 = 15 := by
  rw [t, T17]
  rfl

theorem t_18 : t 18 = 20 := by
  rw [t, T18]
  rfl

theorem t_19 : t 19 = 24 := by
  rw [t, T19]
  rfl

theorem t_20 : t 20 = 21 := by
  rw [t, T20]
  rfl

theorem t_21 : t 21 = 28 := by
  rw [t, T21]
  rfl

theorem t_22 : t 22 = 26 := by
  rw [t, T22]
  rfl

theorem t_23 : t 23 = 13 := by
  rw [t, T23]
  rfl

theorem t_24 : t 24 = 17 := by
  rw [t, T24]
  rfl

theorem t_25 : t 25 = 34 := by
  rw [t, T25]
  rfl

theorem t_26 : t 26 = 30 := by
  rw [t, T26]
  rfl

theorem t_27 : t 27 = 45 := by
  rw [t, T27]
  rfl

theorem t_28 : t 28 = 19 := by
  rw [t, T28]
  rfl

theorem t_29 : t 29 = 38 := by
  rw [t, T29]
  rfl

theorem t_30 : t 30 = 32 := by
  rw [t, T30]
  rfl

theorem t_31 : t 31 = 23 := by
  rw [t, T31]
  rfl

theorem t_32 : t 32 = 46 := by
  rw [t, T32]
  rfl

theorem t_33 : t 33 = 36 := by
  rw [t, T33]
  rfl

theorem t_34 : t 34 = 27 := by
  rw [t, T34]
  rfl

theorem t_35 : t 35 = 25 := by
  rw [t, T35]
  rfl

theorem t_36 : t 36 = 35 := by
  rw [t, T36]
  rfl

theorem t_37 : t 37 = 42 := by
  rw [t, T37]
  rfl

theorem t_38 : t 38 = 48 := by
  rw [t, T38]
  rfl

theorem t_39 : t 39 = 29 := by
  rw [t, T39]
  rfl

theorem t_40 : t 40 = 58 := by
  rw [t, T40]
  rfl

theorem t_41 : t 41 = 40 := by
  rw [t, T41]
  rfl

theorem t_42 : t 42 = 55 := by
  rw [t, T42]
  rfl

theorem t_43 : t 43 = 33 := by
  rw [t, T43]
  rfl

theorem t_44 : t 44 = 39 := by
  rw [t, T44]
  rfl

theorem t_45 : t 45 = 52 := by
  rw [t, T45]
  rfl

theorem t_46 : t 46 = 44 := by
  rw [t, T46]
  rfl

theorem t_47 : t 47 = 77 := by
  rw [t, T47]
  rfl

theorem t_48 : t 48 = 49 := by
  rw [t, T48]
  rfl

theorem t_49 : t 49 = 31 := by
  rw [t, T49]
  rfl

end OMA.A281369H1

open OMA.A281369H1 OMA.S_oeis_a281369 in
theorem OMA.solution : OMA.R_oeis_a281369_R1.H1 := by
  intro m h1 h25
  interval_cases m
  · refine ⟨1, by norm_num, ?_⟩
    show t (1) = 1
    rw [t_1]
  · refine ⟨1, by norm_num, ?_⟩
    show t (2) = 2
    rw [t_2]
  · refine ⟨2, by norm_num, ?_⟩
    show t (t (3)) = 3
    rw [t_3, t_4]
  · refine ⟨2, by norm_num, ?_⟩
    show t (t (4)) = 4
    rw [t_4, t_3]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (5))))))))) = 5
    rw [t_5, t_6, t_8, t_10, t_9, t_12, t_14, t_11, t_7]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (6))))))))) = 6
    rw [t_6, t_8, t_10, t_9, t_12, t_14, t_11, t_7, t_5]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (7))))))))) = 7
    rw [t_7, t_5, t_6, t_8, t_10, t_9, t_12, t_14, t_11]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (8))))))))) = 8
    rw [t_8, t_10, t_9, t_12, t_14, t_11, t_7, t_5, t_6]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (9))))))))) = 9
    rw [t_9, t_12, t_14, t_11, t_7, t_5, t_6, t_8, t_10]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (10))))))))) = 10
    rw [t_10, t_9, t_12, t_14, t_11, t_7, t_5, t_6, t_8]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (11))))))))) = 11
    rw [t_11, t_7, t_5, t_6, t_8, t_10, t_9, t_12, t_14]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (12))))))))) = 12
    rw [t_12, t_14, t_11, t_7, t_5, t_6, t_8, t_10, t_9]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (13))))))))))))))))))))))) = 13
    rw [t_13, t_16, t_18, t_20, t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23]
  · refine ⟨9, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (14))))))))) = 14
    rw [t_14, t_11, t_7, t_5, t_6, t_8, t_10, t_9, t_12]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (15))))))))))))))))))))))) = 15
    rw [t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20, t_21, t_28, t_19, t_24, t_17]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (16))))))))))))))))))))))) = 16
    rw [t_16, t_18, t_20, t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (17))))))))))))))))))))))) = 17
    rw [t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20, t_21, t_28, t_19, t_24]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (18))))))))))))))))))))))) = 18
    rw [t_18, t_20, t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (19))))))))))))))))))))))) = 19
    rw [t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20, t_21, t_28]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (20))))))))))))))))))))))) = 20
    rw [t_20, t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (21))))))))))))))))))))))) = 21
    rw [t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (22))))))))))))))))))))))) = 22
    rw [t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20, t_21, t_28, t_19, t_24, t_17, t_15]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (23))))))))))))))))))))))) = 23
    rw [t_23, t_13, t_16, t_18, t_20, t_21, t_28, t_19, t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31]
  · refine ⟨23, by norm_num, ?_⟩
    show t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (t (24))))))))))))))))))))))) = 24
    rw [t_24, t_17, t_15, t_22, t_26, t_30, t_32, t_46, t_44, t_39, t_29, t_38, t_48, t_49, t_31, t_23, t_13, t_16, t_18, t_20, t_21, t_28, t_19]
