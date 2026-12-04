import OMAReductions.R_oeis_a000009_R3_H1_R1
import Mathlib

/-! Proof of step `oeis-a000009.R3.H1.R1.H1`. -/

-- Step oeis-a000009.R3.H1.R1.H1: finite clean strict-partition seed q 102
-- Credit: @wqty123

open OMA.S_oeis_a000009

/-- Adding a part of size one injects odd partitions of n into those of n+1. -/
theorem strictCount_monotone_seed : Monotone strictPartitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  let addOne (p : Nat.Partition n) : Nat.Partition (n+1) :=
    ⟨1 ::ₘ p.parts, fun hi => by
      rcases Multiset.mem_cons.mp hi with rfl | h
      · decide
      · exact p.parts_pos h, by simp [p.parts_sum, Nat.add_comm]⟩
  unfold strictPartitionCount
  rw [← Nat.Partition.card_odds_eq_card_distincts, ← Nat.Partition.card_odds_eq_card_distincts]
  apply Finset.card_le_card_of_injOn addOne
  · intro p hp
    change p ∈ Nat.Partition.odds n at hp
    change addOne p ∈ Nat.Partition.odds (n+1)
    simp only [Nat.Partition.odds,Nat.Partition.restricted,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | h
    · decide
    · exact hp j h
  · intro p _ q _ eq
    have parts := congrArg Nat.Partition.parts eq
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp parts)

set_option maxRecDepth 100000 in
theorem qtable102 : (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 102 0)
    (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) 102) =
    [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016] := by
  decide +kernel

theorem qv_1 : strictPartitionCount 1 = 1 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 1 (by omega), qtable102]
  rfl

theorem qv_2 : strictPartitionCount 2 = 1 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 2 (by omega), qtable102]
  rfl

theorem qv_3 : strictPartitionCount 3 = 2 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 3 (by omega), qtable102]
  rfl

theorem qv_4 : strictPartitionCount 4 = 2 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 4 (by omega), qtable102]
  rfl

theorem qv_5 : strictPartitionCount 5 = 3 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 5 (by omega), qtable102]
  rfl

theorem qv_6 : strictPartitionCount 6 = 4 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 6 (by omega), qtable102]
  rfl

theorem qv_7 : strictPartitionCount 7 = 5 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 7 (by omega), qtable102]
  rfl

theorem qv_8 : strictPartitionCount 8 = 6 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 8 (by omega), qtable102]
  rfl

theorem qv_9 : strictPartitionCount 9 = 8 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 9 (by omega), qtable102]
  rfl

theorem qv_10 : strictPartitionCount 10 = 10 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 10 (by omega), qtable102]
  rfl

theorem qv_11 : strictPartitionCount 11 = 12 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 11 (by omega), qtable102]
  rfl

theorem qv_12 : strictPartitionCount 12 = 15 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 12 (by omega), qtable102]
  rfl

theorem qv_13 : strictPartitionCount 13 = 18 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 13 (by omega), qtable102]
  rfl

theorem qv_14 : strictPartitionCount 14 = 22 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 14 (by omega), qtable102]
  rfl

theorem qv_15 : strictPartitionCount 15 = 27 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 15 (by omega), qtable102]
  rfl

theorem qv_16 : strictPartitionCount 16 = 32 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 16 (by omega), qtable102]
  rfl

theorem qv_17 : strictPartitionCount 17 = 38 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 17 (by omega), qtable102]
  rfl

theorem qv_18 : strictPartitionCount 18 = 46 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 18 (by omega), qtable102]
  rfl

theorem qv_19 : strictPartitionCount 19 = 54 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 19 (by omega), qtable102]
  rfl

theorem qv_20 : strictPartitionCount 20 = 64 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 20 (by omega), qtable102]
  rfl

theorem qv_21 : strictPartitionCount 21 = 76 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 21 (by omega), qtable102]
  rfl

theorem qv_22 : strictPartitionCount 22 = 89 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 22 (by omega), qtable102]
  rfl

theorem qv_23 : strictPartitionCount 23 = 104 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 23 (by omega), qtable102]
  rfl

theorem qv_24 : strictPartitionCount 24 = 122 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 24 (by omega), qtable102]
  rfl

theorem qv_25 : strictPartitionCount 25 = 142 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 25 (by omega), qtable102]
  rfl

theorem qv_26 : strictPartitionCount 26 = 165 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 26 (by omega), qtable102]
  rfl

theorem qv_27 : strictPartitionCount 27 = 192 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 27 (by omega), qtable102]
  rfl

theorem qv_28 : strictPartitionCount 28 = 222 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 28 (by omega), qtable102]
  rfl

theorem qv_29 : strictPartitionCount 29 = 256 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 29 (by omega), qtable102]
  rfl

theorem qv_30 : strictPartitionCount 30 = 296 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 30 (by omega), qtable102]
  rfl

theorem qv_31 : strictPartitionCount 31 = 340 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 31 (by omega), qtable102]
  rfl

theorem qv_32 : strictPartitionCount 32 = 390 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 32 (by omega), qtable102]
  rfl

theorem qv_33 : strictPartitionCount 33 = 448 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 33 (by omega), qtable102]
  rfl

theorem qv_34 : strictPartitionCount 34 = 512 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 34 (by omega), qtable102]
  rfl

theorem qv_35 : strictPartitionCount 35 = 585 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 35 (by omega), qtable102]
  rfl

theorem qv_36 : strictPartitionCount 36 = 668 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 36 (by omega), qtable102]
  rfl

theorem qv_37 : strictPartitionCount 37 = 760 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 37 (by omega), qtable102]
  rfl

theorem qv_38 : strictPartitionCount 38 = 864 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 38 (by omega), qtable102]
  rfl

theorem qv_39 : strictPartitionCount 39 = 982 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 39 (by omega), qtable102]
  rfl

theorem qv_40 : strictPartitionCount 40 = 1113 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 40 (by omega), qtable102]
  rfl

theorem qv_41 : strictPartitionCount 41 = 1260 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 41 (by omega), qtable102]
  rfl

theorem qv_42 : strictPartitionCount 42 = 1426 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 42 (by omega), qtable102]
  rfl

theorem qv_43 : strictPartitionCount 43 = 1610 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 43 (by omega), qtable102]
  rfl

theorem qv_44 : strictPartitionCount 44 = 1816 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 44 (by omega), qtable102]
  rfl

theorem qv_45 : strictPartitionCount 45 = 2048 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 45 (by omega), qtable102]
  rfl

theorem qv_46 : strictPartitionCount 46 = 2304 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 46 (by omega), qtable102]
  rfl

theorem qv_47 : strictPartitionCount 47 = 2590 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 47 (by omega), qtable102]
  rfl

theorem qv_48 : strictPartitionCount 48 = 2910 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 48 (by omega), qtable102]
  rfl

theorem qv_49 : strictPartitionCount 49 = 3264 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 49 (by omega), qtable102]
  rfl

theorem qv_50 : strictPartitionCount 50 = 3658 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 50 (by omega), qtable102]
  rfl

theorem qv_51 : strictPartitionCount 51 = 4097 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 51 (by omega), qtable102]
  rfl

theorem qv_52 : strictPartitionCount 52 = 4582 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 52 (by omega), qtable102]
  rfl

theorem qv_53 : strictPartitionCount 53 = 5120 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 53 (by omega), qtable102]
  rfl

theorem qv_54 : strictPartitionCount 54 = 5718 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 54 (by omega), qtable102]
  rfl

theorem qv_55 : strictPartitionCount 55 = 6378 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 55 (by omega), qtable102]
  rfl

theorem qv_56 : strictPartitionCount 56 = 7108 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 56 (by omega), qtable102]
  rfl

theorem qv_57 : strictPartitionCount 57 = 7917 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 57 (by omega), qtable102]
  rfl

theorem qv_58 : strictPartitionCount 58 = 8808 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 58 (by omega), qtable102]
  rfl

theorem qv_59 : strictPartitionCount 59 = 9792 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 59 (by omega), qtable102]
  rfl

theorem qv_60 : strictPartitionCount 60 = 10880 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 60 (by omega), qtable102]
  rfl

theorem qv_61 : strictPartitionCount 61 = 12076 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 61 (by omega), qtable102]
  rfl

theorem qv_62 : strictPartitionCount 62 = 13394 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 62 (by omega), qtable102]
  rfl

theorem qv_63 : strictPartitionCount 63 = 14848 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 63 (by omega), qtable102]
  rfl

theorem qv_64 : strictPartitionCount 64 = 16444 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 64 (by omega), qtable102]
  rfl

theorem qv_65 : strictPartitionCount 65 = 18200 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 65 (by omega), qtable102]
  rfl

theorem qv_66 : strictPartitionCount 66 = 20132 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 66 (by omega), qtable102]
  rfl

theorem qv_67 : strictPartitionCount 67 = 22250 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 67 (by omega), qtable102]
  rfl

theorem qv_68 : strictPartitionCount 68 = 24576 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 68 (by omega), qtable102]
  rfl

theorem qv_69 : strictPartitionCount 69 = 27130 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 69 (by omega), qtable102]
  rfl

theorem qv_70 : strictPartitionCount 70 = 29927 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 70 (by omega), qtable102]
  rfl

theorem qv_71 : strictPartitionCount 71 = 32992 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 71 (by omega), qtable102]
  rfl

theorem qv_72 : strictPartitionCount 72 = 36352 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 72 (by omega), qtable102]
  rfl

theorem qv_73 : strictPartitionCount 73 = 40026 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 73 (by omega), qtable102]
  rfl

theorem qv_74 : strictPartitionCount 74 = 44046 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 74 (by omega), qtable102]
  rfl

theorem qv_75 : strictPartitionCount 75 = 48446 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 75 (by omega), qtable102]
  rfl

theorem qv_76 : strictPartitionCount 76 = 53250 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 76 (by omega), qtable102]
  rfl

theorem qv_77 : strictPartitionCount 77 = 58499 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 77 (by omega), qtable102]
  rfl

theorem qv_78 : strictPartitionCount 78 = 64234 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 78 (by omega), qtable102]
  rfl

theorem qv_79 : strictPartitionCount 79 = 70488 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 79 (by omega), qtable102]
  rfl

theorem qv_80 : strictPartitionCount 80 = 77312 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 80 (by omega), qtable102]
  rfl

theorem qv_81 : strictPartitionCount 81 = 84756 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 81 (by omega), qtable102]
  rfl

theorem qv_82 : strictPartitionCount 82 = 92864 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 82 (by omega), qtable102]
  rfl

theorem qv_83 : strictPartitionCount 83 = 101698 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 83 (by omega), qtable102]
  rfl

theorem qv_84 : strictPartitionCount 84 = 111322 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 84 (by omega), qtable102]
  rfl

theorem qv_85 : strictPartitionCount 85 = 121792 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 85 (by omega), qtable102]
  rfl

theorem qv_86 : strictPartitionCount 86 = 133184 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 86 (by omega), qtable102]
  rfl

theorem qv_87 : strictPartitionCount 87 = 145578 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 87 (by omega), qtable102]
  rfl

theorem qv_88 : strictPartitionCount 88 = 159046 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 88 (by omega), qtable102]
  rfl

theorem qv_89 : strictPartitionCount 89 = 173682 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 89 (by omega), qtable102]
  rfl

theorem qv_90 : strictPartitionCount 90 = 189586 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 90 (by omega), qtable102]
  rfl

theorem qv_91 : strictPartitionCount 91 = 206848 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 91 (by omega), qtable102]
  rfl

theorem qv_92 : strictPartitionCount 92 = 225585 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 92 (by omega), qtable102]
  rfl

theorem qv_93 : strictPartitionCount 93 = 245920 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 93 (by omega), qtable102]
  rfl

theorem qv_94 : strictPartitionCount 94 = 267968 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 94 (by omega), qtable102]
  rfl

theorem qv_95 : strictPartitionCount 95 = 291874 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 95 (by omega), qtable102]
  rfl

theorem qv_96 : strictPartitionCount 96 = 317788 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 96 (by omega), qtable102]
  rfl

theorem qv_97 : strictPartitionCount 97 = 345856 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 97 (by omega), qtable102]
  rfl

theorem qv_98 : strictPartitionCount 98 = 376256 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 98 (by omega), qtable102]
  rfl

theorem qv_99 : strictPartitionCount 99 = 409174 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 99 (by omega), qtable102]
  rfl

theorem qv_100 : strictPartitionCount 100 = 444793 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 100 (by omega), qtable102]
  rfl

theorem qv_101 : strictPartitionCount 101 = 483330 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 101 (by omega), qtable102]
  rfl

theorem qv_102 : strictPartitionCount 102 = 525016 := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 102 (by omega), qtable102]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1.H1 := by
  use 525016
  constructor
  · exact ⟨102, by omega, qv_102.symm⟩
  constructor
  · intro s hq hs18 hs2 hdvd
    obtain ⟨m, hmpos, rfl⟩ := hq
    have hle262 : strictPartitionCount m ≤ 262508 := by omega
    have hm94 : m < 94 := by
      by_contra hnot
      have h94m : 94 ≤ m := by omega
      have hmono := strictCount_monotone_seed h94m
      rw [qv_94] at hmono
      omega
    interval_cases m

    · rw [qv_1] at hs18
      omega

    · rw [qv_2] at hs18
      omega

    · rw [qv_3] at hs18
      omega

    · rw [qv_4] at hs18
      omega

    · rw [qv_5] at hs18
      omega

    · rw [qv_6] at hs18
      omega

    · rw [qv_7] at hs18
      omega

    · rw [qv_8] at hs18
      omega

    · rw [qv_9] at hs18
      omega

    · rw [qv_10] at hs18
      omega

    · rw [qv_11] at hs18
      omega

    · rw [qv_12] at hs18
      omega

    · rw [qv_13] at hdvd
      exact (by norm_num : ¬ 18 ∣ 525016) hdvd

    · rw [qv_14] at hdvd
      exact (by norm_num : ¬ 22 ∣ 525016) hdvd

    · rw [qv_15] at hdvd
      exact (by norm_num : ¬ 27 ∣ 525016) hdvd

    · rw [qv_16] at hdvd
      exact (by norm_num : ¬ 32 ∣ 525016) hdvd

    · rw [qv_17] at hdvd
      exact (by norm_num : ¬ 38 ∣ 525016) hdvd

    · rw [qv_18] at hdvd
      exact (by norm_num : ¬ 46 ∣ 525016) hdvd

    · rw [qv_19] at hdvd
      exact (by norm_num : ¬ 54 ∣ 525016) hdvd

    · rw [qv_20] at hdvd
      exact (by norm_num : ¬ 64 ∣ 525016) hdvd

    · rw [qv_21] at hdvd
      exact (by norm_num : ¬ 76 ∣ 525016) hdvd

    · rw [qv_22] at hdvd
      exact (by norm_num : ¬ 89 ∣ 525016) hdvd

    · rw [qv_23] at hdvd
      exact (by norm_num : ¬ 104 ∣ 525016) hdvd

    · rw [qv_24] at hdvd
      exact (by norm_num : ¬ 122 ∣ 525016) hdvd

    · rw [qv_25] at hdvd
      exact (by norm_num : ¬ 142 ∣ 525016) hdvd

    · rw [qv_26] at hdvd
      exact (by norm_num : ¬ 165 ∣ 525016) hdvd

    · rw [qv_27] at hdvd
      exact (by norm_num : ¬ 192 ∣ 525016) hdvd

    · rw [qv_28] at hdvd
      exact (by norm_num : ¬ 222 ∣ 525016) hdvd

    · rw [qv_29] at hdvd
      exact (by norm_num : ¬ 256 ∣ 525016) hdvd

    · rw [qv_30] at hdvd
      exact (by norm_num : ¬ 296 ∣ 525016) hdvd

    · rw [qv_31] at hdvd
      exact (by norm_num : ¬ 340 ∣ 525016) hdvd

    · rw [qv_32] at hdvd
      exact (by norm_num : ¬ 390 ∣ 525016) hdvd

    · rw [qv_33] at hdvd
      exact (by norm_num : ¬ 448 ∣ 525016) hdvd

    · rw [qv_34] at hdvd
      exact (by norm_num : ¬ 512 ∣ 525016) hdvd

    · rw [qv_35] at hdvd
      exact (by norm_num : ¬ 585 ∣ 525016) hdvd

    · rw [qv_36] at hdvd
      exact (by norm_num : ¬ 668 ∣ 525016) hdvd

    · rw [qv_37] at hdvd
      exact (by norm_num : ¬ 760 ∣ 525016) hdvd

    · rw [qv_38] at hdvd
      exact (by norm_num : ¬ 864 ∣ 525016) hdvd

    · rw [qv_39] at hdvd
      exact (by norm_num : ¬ 982 ∣ 525016) hdvd

    · rw [qv_40] at hdvd
      exact (by norm_num : ¬ 1113 ∣ 525016) hdvd

    · rw [qv_41] at hdvd
      exact (by norm_num : ¬ 1260 ∣ 525016) hdvd

    · rw [qv_42] at hdvd
      exact (by norm_num : ¬ 1426 ∣ 525016) hdvd

    · rw [qv_43] at hdvd
      exact (by norm_num : ¬ 1610 ∣ 525016) hdvd

    · rw [qv_44] at hdvd
      exact (by norm_num : ¬ 1816 ∣ 525016) hdvd

    · rw [qv_45] at hdvd
      exact (by norm_num : ¬ 2048 ∣ 525016) hdvd

    · rw [qv_46] at hdvd
      exact (by norm_num : ¬ 2304 ∣ 525016) hdvd

    · rw [qv_47] at hdvd
      exact (by norm_num : ¬ 2590 ∣ 525016) hdvd

    · rw [qv_48] at hdvd
      exact (by norm_num : ¬ 2910 ∣ 525016) hdvd

    · rw [qv_49] at hdvd
      exact (by norm_num : ¬ 3264 ∣ 525016) hdvd

    · rw [qv_50] at hdvd
      exact (by norm_num : ¬ 3658 ∣ 525016) hdvd

    · rw [qv_51] at hdvd
      exact (by norm_num : ¬ 4097 ∣ 525016) hdvd

    · rw [qv_52] at hdvd
      exact (by norm_num : ¬ 4582 ∣ 525016) hdvd

    · rw [qv_53] at hdvd
      exact (by norm_num : ¬ 5120 ∣ 525016) hdvd

    · rw [qv_54] at hdvd
      exact (by norm_num : ¬ 5718 ∣ 525016) hdvd

    · rw [qv_55] at hdvd
      exact (by norm_num : ¬ 6378 ∣ 525016) hdvd

    · rw [qv_56] at hdvd
      exact (by norm_num : ¬ 7108 ∣ 525016) hdvd

    · rw [qv_57] at hdvd
      exact (by norm_num : ¬ 7917 ∣ 525016) hdvd

    · rw [qv_58] at hdvd
      exact (by norm_num : ¬ 8808 ∣ 525016) hdvd

    · rw [qv_59] at hdvd
      exact (by norm_num : ¬ 9792 ∣ 525016) hdvd

    · rw [qv_60] at hdvd
      exact (by norm_num : ¬ 10880 ∣ 525016) hdvd

    · rw [qv_61] at hdvd
      exact (by norm_num : ¬ 12076 ∣ 525016) hdvd

    · rw [qv_62] at hdvd
      exact (by norm_num : ¬ 13394 ∣ 525016) hdvd

    · rw [qv_63] at hdvd
      exact (by norm_num : ¬ 14848 ∣ 525016) hdvd

    · rw [qv_64] at hdvd
      exact (by norm_num : ¬ 16444 ∣ 525016) hdvd

    · rw [qv_65] at hdvd
      exact (by norm_num : ¬ 18200 ∣ 525016) hdvd

    · rw [qv_66] at hdvd
      exact (by norm_num : ¬ 20132 ∣ 525016) hdvd

    · rw [qv_67] at hdvd
      exact (by norm_num : ¬ 22250 ∣ 525016) hdvd

    · rw [qv_68] at hdvd
      exact (by norm_num : ¬ 24576 ∣ 525016) hdvd

    · rw [qv_69] at hdvd
      exact (by norm_num : ¬ 27130 ∣ 525016) hdvd

    · rw [qv_70] at hdvd
      exact (by norm_num : ¬ 29927 ∣ 525016) hdvd

    · rw [qv_71] at hdvd
      exact (by norm_num : ¬ 32992 ∣ 525016) hdvd

    · rw [qv_72] at hdvd
      exact (by norm_num : ¬ 36352 ∣ 525016) hdvd

    · rw [qv_73] at hdvd
      exact (by norm_num : ¬ 40026 ∣ 525016) hdvd

    · rw [qv_74] at hdvd
      exact (by norm_num : ¬ 44046 ∣ 525016) hdvd

    · rw [qv_75] at hdvd
      exact (by norm_num : ¬ 48446 ∣ 525016) hdvd

    · rw [qv_76] at hdvd
      exact (by norm_num : ¬ 53250 ∣ 525016) hdvd

    · rw [qv_77] at hdvd
      exact (by norm_num : ¬ 58499 ∣ 525016) hdvd

    · rw [qv_78] at hdvd
      exact (by norm_num : ¬ 64234 ∣ 525016) hdvd

    · rw [qv_79] at hdvd
      exact (by norm_num : ¬ 70488 ∣ 525016) hdvd

    · rw [qv_80] at hdvd
      exact (by norm_num : ¬ 77312 ∣ 525016) hdvd

    · rw [qv_81] at hdvd
      exact (by norm_num : ¬ 84756 ∣ 525016) hdvd

    · rw [qv_82] at hdvd
      exact (by norm_num : ¬ 92864 ∣ 525016) hdvd

    · rw [qv_83] at hdvd
      exact (by norm_num : ¬ 101698 ∣ 525016) hdvd

    · rw [qv_84] at hdvd
      exact (by norm_num : ¬ 111322 ∣ 525016) hdvd

    · rw [qv_85] at hdvd
      exact (by norm_num : ¬ 121792 ∣ 525016) hdvd

    · rw [qv_86] at hdvd
      exact (by norm_num : ¬ 133184 ∣ 525016) hdvd

    · rw [qv_87] at hdvd
      exact (by norm_num : ¬ 145578 ∣ 525016) hdvd

    · rw [qv_88] at hdvd
      exact (by norm_num : ¬ 159046 ∣ 525016) hdvd

    · rw [qv_89] at hdvd
      exact (by norm_num : ¬ 173682 ∣ 525016) hdvd

    · rw [qv_90] at hdvd
      exact (by norm_num : ¬ 189586 ∣ 525016) hdvd

    · rw [qv_91] at hdvd
      exact (by norm_num : ¬ 206848 ∣ 525016) hdvd

    · rw [qv_92] at hdvd
      exact (by norm_num : ¬ 225585 ∣ 525016) hdvd

    · rw [qv_93] at hdvd
      exact (by norm_num : ¬ 245920 ∣ 525016) hdvd
  constructor
  · omega
  · omega
