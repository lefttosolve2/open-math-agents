import OMAReductions.R_oeis_a237284_R1_H1_R1
import Mathlib

/-!
For each `21 ≤ n ≤ 278` an explicit prime `p < 2 n` with `2 n - p` and `π(p)` prime is
exhibited; the needed values of `π(p)` are computed by `decide +kernel`.
-/

namespace OMA.P_oeis_a237284_R1_H1_R1_H1

open OMA.S_oeis_a237284

theorem pc_3 : Nat.primeCounting 3 = 2 := by decide +kernel
theorem pc_5 : Nat.primeCounting 5 = 3 := by decide +kernel
theorem pc_11 : Nat.primeCounting 11 = 5 := by decide +kernel
theorem pc_17 : Nat.primeCounting 17 = 7 := by decide +kernel
theorem pc_31 : Nat.primeCounting 31 = 11 := by decide +kernel
theorem pc_41 : Nat.primeCounting 41 = 13 := by decide +kernel
theorem pc_67 : Nat.primeCounting 67 = 19 := by decide +kernel
theorem pc_83 : Nat.primeCounting 83 = 23 := by decide +kernel
theorem pc_109 : Nat.primeCounting 109 = 29 := by decide +kernel
theorem pc_127 : Nat.primeCounting 127 = 31 := by decide +kernel
theorem pc_509 : Nat.primeCounting 509 = 97 := by decide +kernel

theorem mem_of (n p : ℕ) (h1 : p < 2 * n) (h2 : p.Prime) (h3 : (2 * n - p).Prime)
    (h4 : (Nat.primeCounting p).Prime) :
    p ∈ (Finset.range (2 * n)).filter
      (fun p => p.Prime ∧ (2 * n - p).Prime ∧ (Nat.primeCounting p).Prime) := by
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨h1, h2, h3, h4⟩

end OMA.P_oeis_a237284_R1_H1_R1_H1

open OMA.S_oeis_a237284 OMA.P_oeis_a237284_R1_H1_R1_H1 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a237284_R1_H1_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Finset.card_pos.mpr ⟨5, (mem_of 21 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 22 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 23 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 24 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 25 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 26 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 27 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 28 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 29 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 30 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 31 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 32 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 33 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 34 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 35 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 36 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 37 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 38 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 39 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 40 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 41 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 42 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 43 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 44 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 45 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 46 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 47 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 48 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 49 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 50 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 51 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 52 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 53 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 54 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 55 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 56 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 57 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 58 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 59 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 60 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨109, (mem_of 61 109 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_109]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 62 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 63 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 64 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 65 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 66 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 67 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 68 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 69 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 70 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 71 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 72 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 73 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 74 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 75 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 76 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 77 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 78 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 79 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 80 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 81 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 82 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 83 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 84 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 85 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 86 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 87 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 88 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 89 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 90 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 91 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 92 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 93 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 94 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 95 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 96 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 97 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 98 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 99 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 100 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 101 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 102 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 103 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 104 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 105 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 106 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 107 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 108 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 109 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨41, (mem_of 110 41 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_41]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 111 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 112 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 113 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 114 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 115 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 116 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 117 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 118 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 119 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 120 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 121 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 122 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 123 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 124 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 125 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 126 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 127 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 128 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 129 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 130 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 131 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 132 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 133 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 134 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 135 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 136 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 137 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 138 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 139 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 140 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 141 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 142 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 143 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 144 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 145 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 146 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 147 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 148 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 149 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 150 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 151 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 152 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 153 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 154 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 155 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 156 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 157 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 158 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 159 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 160 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 161 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 162 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨127, (mem_of 163 127 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_127]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 164 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 165 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨109, (mem_of 166 109 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_109]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 167 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 168 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 169 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 170 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 171 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 172 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨83, (mem_of 173 83 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_83]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 174 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 175 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 176 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 177 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 178 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 179 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 180 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 181 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 182 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 183 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 184 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 185 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 186 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 187 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 188 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 189 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 190 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 191 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 192 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 193 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 194 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 195 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 196 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 197 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 198 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 199 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 200 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 201 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 202 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 203 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 204 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 205 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 206 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 207 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 208 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 209 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 210 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 211 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 212 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 213 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 214 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 215 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 216 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 217 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 218 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 219 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 220 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 221 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 222 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 223 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 224 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 225 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 226 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 227 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 228 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨109, (mem_of 229 109 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_109]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 230 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 231 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 232 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 233 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 234 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 235 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 236 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 237 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 238 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 239 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 240 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 241 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 242 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 243 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 244 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 245 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 246 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 247 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 248 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 249 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨67, (mem_of 250 67 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_67]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 251 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 252 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 253 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 254 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 255 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 256 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 257 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 258 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 259 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 260 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 261 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 262 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 263 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 264 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 265 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 266 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨11, (mem_of 267 11 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_11]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨127, (mem_of 268 127 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_127]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 269 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨17, (mem_of 270 17 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_17]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨109, (mem_of 271 109 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_109]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 272 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 273 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨109, (mem_of 274 109 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_109]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨3, (mem_of 275 3 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_3]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨5, (mem_of 276 5 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_5]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨31, (mem_of 277 31 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_31]; norm_num))⟩
  · exact Finset.card_pos.mpr ⟨509, (mem_of 278 509 (by norm_num) (by norm_num) (by norm_num) (by rw [pc_509]; norm_num))⟩
