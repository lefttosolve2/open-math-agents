import OMAReductions.R_oeis_a366021_R1

import Mathlib



/-! Proof of step `oeis-a366021.R1.H1`. -/



-- Step oeis-a366021.R1.H1: finite prefix certificate through index 52

-- Credit: @wqty123



open OMA.S_oeis_a366021



def Adm (l : List ℕ) : Set ℕ :=

  {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧

    (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))}



theorem sInf_Adm_eq (l : List ℕ) (m : ℕ)

    (hmem : m ∈ Adm l) (hmin : ∀ y ∈ Adm l, m ≤ y) :

    sInf (Adm l) = m := by

  apply le_antisymm

  · exact Nat.sInf_le hmem

  · exact hmin _ (Nat.sInf_mem ⟨m, hmem⟩)



theorem next_eq_of_Adm (l : List ℕ) (m : ℕ) (h0 : l ≠ []) (h1 : l ≠ [1])

    (hmem : m ∈ Adm l) (hmin : ∀ y ∈ Adm l, m ≤ y) :

    next l = m := by

  unfold next

  rw [if_neg h0, if_neg h1]

  exact sInf_Adm_eq l m hmem hmin



theorem pre_0 : pre 0 = [] := rfl

theorem a_0 : a 0 = 1 := rfl

theorem pre_1 : pre 1 = [1] := rfl

theorem a_1 : a 1 = 2 := rfl

theorem pre_2 : pre 2 = [1, 2] := rfl

theorem a_2 : a 2 = 4 := by
  unfold a
  rw [pre_2]
  refine next_eq_of_Adm [1, 2] 4 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 4 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_3 : pre 3 = [1, 2, 4] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_2, a_2]
  rfl

theorem a_3 : a 3 = 6 := by
  unfold a
  rw [pre_3]
  refine next_eq_of_Adm [1, 2, 4] 6 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 6 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_4 : pre 4 = [1, 2, 4, 6] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_3, a_3]
  rfl

theorem a_4 : a 4 = 8 := by
  unfold a
  rw [pre_4]
  refine next_eq_of_Adm [1, 2, 4, 6] 8 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 8 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_5 : pre 5 = [1, 2, 4, 6, 8] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_4, a_4]
  rfl

theorem a_5 : a 5 = 10 := by
  unfold a
  rw [pre_5]
  refine next_eq_of_Adm [1, 2, 4, 6, 8] 10 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 10 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_6 : pre 6 = [1, 2, 4, 6, 8, 10] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_5, a_5]
  rfl

theorem a_6 : a 6 = 12 := by
  unfold a
  rw [pre_6]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10] 12 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 12 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_7 : pre 7 = [1, 2, 4, 6, 8, 10, 12] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_6, a_6]
  rfl

theorem a_7 : a 7 = 9 := by
  unfold a
  rw [pre_7]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12] 9 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 9 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_8 : pre 8 = [1, 2, 4, 6, 8, 10, 12, 9] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_7, a_7]
  rfl

theorem a_8 : a 8 = 15 := by
  unfold a
  rw [pre_8]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9] 15 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 15 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_9 : pre 9 = [1, 2, 4, 6, 8, 10, 12, 9, 15] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_8, a_8]
  rfl

theorem a_9 : a 9 = 3 := by
  unfold a
  rw [pre_9]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15] 3 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 3 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_10 : pre 10 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_9, a_9]
  rfl

theorem a_10 : a 10 = 18 := by
  unfold a
  rw [pre_10]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3] 18 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 18 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_11 : pre 11 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_10, a_10]
  rfl

theorem a_11 : a 11 = 14 := by
  unfold a
  rw [pre_11]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18] 14 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 14 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_12 : pre 12 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_11, a_11]
  rfl

theorem a_12 : a 12 = 16 := by
  unfold a
  rw [pre_12]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14] 16 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 16 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_13 : pre 13 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_12, a_12]
  rfl

theorem a_13 : a 13 = 20 := by
  unfold a
  rw [pre_13]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16] 20 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 20 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_14 : pre 14 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_13, a_13]
  rfl

theorem a_14 : a 14 = 22 := by
  unfold a
  rw [pre_14]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20] 22 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 22 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_15 : pre 15 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_14, a_14]
  rfl

theorem a_15 : a 15 = 24 := by
  unfold a
  rw [pre_15]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22] 24 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 24 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_16 : pre 16 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_15, a_15]
  rfl

theorem a_16 : a 16 = 21 := by
  unfold a
  rw [pre_16]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24] 21 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 21 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_17 : pre 17 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_16, a_16]
  rfl

theorem a_17 : a 17 = 27 := by
  unfold a
  rw [pre_17]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21] 27 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 27 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_18 : pre 18 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_17, a_17]
  rfl

theorem a_18 : a 18 = 30 := by
  unfold a
  rw [pre_18]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27] 30 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 30 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_19 : pre 19 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_18, a_18]
  rfl

theorem a_19 : a 19 = 25 := by
  unfold a
  rw [pre_19]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30] 25 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 25 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_20 : pre 20 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_19, a_19]
  rfl

theorem a_20 : a 20 = 35 := by
  unfold a
  rw [pre_20]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25] 35 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 35 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_21 : pre 21 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_20, a_20]
  rfl

theorem a_21 : a 21 = 28 := by
  unfold a
  rw [pre_21]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35] 28 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 28 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_22 : pre 22 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_21, a_21]
  rfl

theorem a_22 : a 22 = 26 := by
  unfold a
  rw [pre_22]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28] 26 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 26 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_23 : pre 23 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_22, a_22]
  rfl

theorem a_23 : a 23 = 32 := by
  unfold a
  rw [pre_23]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26] 32 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 32 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_24 : pre 24 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_23, a_23]
  rfl

theorem a_24 : a 24 = 34 := by
  unfold a
  rw [pre_24]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32] 34 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 34 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_25 : pre 25 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_24, a_24]
  rfl

theorem a_25 : a 25 = 36 := by
  unfold a
  rw [pre_25]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34] 36 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 36 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_26 : pre 26 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_25, a_25]
  rfl

theorem a_26 : a 26 = 33 := by
  unfold a
  rw [pre_26]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36] 33 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 33 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_27 : pre 27 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_26, a_26]
  rfl

theorem a_27 : a 27 = 39 := by
  unfold a
  rw [pre_27]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33] 39 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 39 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_28 : pre 28 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_27, a_27]
  rfl

theorem a_28 : a 28 = 42 := by
  unfold a
  rw [pre_28]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39] 42 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 42 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_29 : pre 29 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_28, a_28]
  rfl

theorem a_29 : a 29 = 38 := by
  unfold a
  rw [pre_29]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42] 38 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 38 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_30 : pre 30 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_29, a_29]
  rfl

theorem a_30 : a 30 = 40 := by
  unfold a
  rw [pre_30]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38] 40 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 40 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_31 : pre 31 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_30, a_30]
  rfl

theorem a_31 : a 31 = 44 := by
  unfold a
  rw [pre_31]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40] 44 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 44 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_32 : pre 32 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_31, a_31]
  rfl

theorem a_32 : a 32 = 46 := by
  unfold a
  rw [pre_32]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44] 46 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 46 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_33 : pre 33 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_32, a_32]
  rfl

theorem a_33 : a 33 = 48 := by
  unfold a
  rw [pre_33]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46] 48 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 48 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_34 : pre 34 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_33, a_33]
  rfl

theorem a_34 : a 34 = 45 := by
  unfold a
  rw [pre_34]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48] 45 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 45 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_35 : pre 35 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_34, a_34]
  rfl

theorem a_35 : a 35 = 5 := by
  unfold a
  rw [pre_35]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45] 5 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 5 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_36 : pre 36 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_35, a_35]
  rfl

theorem a_36 : a 36 = 50 := by
  unfold a
  rw [pre_36]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5] 50 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 50 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_37 : pre 37 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_36, a_36]
  rfl

theorem a_37 : a 37 = 52 := by
  unfold a
  rw [pre_37]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50] 52 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 52 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_38 : pre 38 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_37, a_37]
  rfl

theorem a_38 : a 38 = 54 := by
  unfold a
  rw [pre_38]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52] 54 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 54 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_39 : pre 39 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_38, a_38]
  rfl

theorem a_39 : a 39 = 51 := by
  unfold a
  rw [pre_39]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54] 51 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 51 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_40 : pre 40 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_39, a_39]
  rfl

theorem a_40 : a 40 = 57 := by
  unfold a
  rw [pre_40]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51] 57 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 57 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_41 : pre 41 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_40, a_40]
  rfl

theorem a_41 : a 41 = 60 := by
  unfold a
  rw [pre_41]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57] 60 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 60 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_42 : pre 42 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_41, a_41]
  rfl

theorem a_42 : a 42 = 55 := by
  unfold a
  rw [pre_42]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60] 55 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 55 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_43 : pre 43 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_42, a_42]
  rfl

theorem a_43 : a 43 = 65 := by
  unfold a
  rw [pre_43]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55] 65 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 65 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_44 : pre 44 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_43, a_43]
  rfl

theorem a_44 : a 44 = 70 := by
  unfold a
  rw [pre_44]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65] 70 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 70 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_45 : pre 45 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_44, a_44]
  rfl

theorem a_45 : a 45 = 49 := by
  unfold a
  rw [pre_45]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70] 49 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 49 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_46 : pre 46 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_45, a_45]
  rfl

theorem a_46 : a 46 = 56 := by
  unfold a
  rw [pre_46]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49] 56 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 56 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_47 : pre 47 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_46, a_46]
  rfl

theorem a_47 : a 47 = 58 := by
  unfold a
  rw [pre_47]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56] 58 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 58 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_48 : pre 48 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_47, a_47]
  rfl

theorem a_48 : a 48 = 62 := by
  unfold a
  rw [pre_48]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58] 62 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 62 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_49 : pre 49 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_48, a_48]
  rfl

theorem a_49 : a 49 = 64 := by
  unfold a
  rw [pre_49]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62] 64 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 64 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_50 : pre 50 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_49, a_49]
  rfl

theorem a_50 : a 50 = 66 := by
  unfold a
  rw [pre_50]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64] 66 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 66 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_51 : pre 51 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_50, a_50]
  rfl

theorem a_51 : a 51 = 63 := by
  unfold a
  rw [pre_51]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66] 63 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 63 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)

theorem pre_52 : pre 52 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63] := by
  rw [OMA.R_oeis_a366021_R1.pre_succ, pre_51, a_51]
  rfl

theorem a_52 : a 52 = 7 := by
  unfold a
  rw [pre_52]
  refine next_eq_of_Adm [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63] 7 (by decide) (by decide) ?_ ?_
  · unfold Adm
    decide +kernel
  · intro y hy
    by_contra hge
    have hlt : y < 7 := Nat.lt_of_not_ge hge
    have hpos : 0 < y := hy.1
    interval_cases y <;> exact absurd hy (by unfold Adm; decide +kernel)


theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  intro m hm hm10
  interval_cases m
  · exact ⟨0, a_0⟩
  · exact ⟨1, a_1⟩
  · exact ⟨9, a_9⟩
  · exact ⟨2, a_2⟩
  · exact ⟨35, a_35⟩
  · exact ⟨3, a_3⟩
  · exact ⟨52, a_52⟩
  · exact ⟨4, a_4⟩
  · exact ⟨7, a_7⟩
  · exact ⟨5, a_5⟩

