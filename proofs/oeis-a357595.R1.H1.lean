import OMAReductions.R_oeis_a357595_R1

-- Step oeis-a357595.R1.H1: hypothesis H1 of reduction oeis-a357595.R1
-- Credit: @58trgrgy2s-oss
-- Every m in 1..100 occurs among the first 193 terms: pin pre n to an explicit table by induction, each step certified by a kernel-checked Bool minimality scan.

namespace OMA.P_oeis_a357595_R1_H1

open OMA.S_oeis_a357595

/-- Boolean admissibility test (same conjuncts as the set in `next`, reordered). -/
def goodB (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ 1 < Nat.gcd m (l.length + l.getLastD 0) ∧ m ≠ l.length + l.getLastD 0 ∧ m ∉ l)

theorem good_iff (l : List ℕ) (m : ℕ) :
    goodB l m = true ↔ (0 < m ∧ m ∉ l ∧ m ≠ l.length + l.getLastD 0 ∧
      1 < Nat.gcd m (l.length + l.getLastD 0)) := by
  unfold goodB
  rw [decide_eq_true_iff]
  tauto

theorem next_eq_of (l : List ℕ) (h0 : l ≠ []) (v : ℕ)
    (hv : goodB l v = true) (hlt : ∀ m < v, goodB l m = false) : next l = v := by
  unfold next
  rw [if_neg h0]
  have hv' := (good_iff l v).1 hv
  apply le_antisymm
  · exact Nat.sInf_le hv'
  · apply le_csInf ⟨v, hv'⟩
    intro m hm
    by_contra hc
    have h1 := hlt m (by omega)
    have h2 := (good_iff l m).2 hm
    rw [h1] at h2
    exact Bool.false_ne_true h2

def T : List ℕ := [1, 4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9, 46, 122, 15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13, 82, 27, 30, 183, 35, 28, 31, 32, 34, 142, 33, 36, 38, 158, 40, 166, 39, 42, 44, 49, 194, 45, 50, 202, 48, 303, 51, 52, 54, 37, 55, 56, 29, 57, 63, 58, 60, 65, 262, 47, 23, 62, 64, 66, 68, 69, 77, 70, 72, 298, 76, 75, 80, 84, 78, 91, 85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914, 94, 382, 93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106, 108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125, 502, 136, 118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542, 121, 131, 135, 134, 138, 566, 89, 140, 141, 144, 146, 143, 145, 148, 150, 155, 622, 152, 154, 626, 147, 156, 153, 160, 159, 162, 164, 662, 83, 161, 993, 97, 538, 165, 113, 168, 170, 694, 109, 171, 169, 172, 174, 175, 718, 177, 176, 180, 178, 734, 182, 746, 67]

theorem T_len : T.length = 193 := by decide +kernel

def stepB (n : ℕ) : Bool :=
  let l := T.take n
  let v := T.getD n 0
  goodB l v && (List.range v).all fun m => !goodB l m

theorem checkB_true : ((List.range' 1 192).all stepB) = true := by decide +kernel

theorem check_n (n : ℕ) (hn : n < 193) (h1 : 1 ≤ n) :
    goodB (T.take n) (T.getD n 0) = true ∧
      ∀ m < T.getD n 0, goodB (T.take n) m = false := by
  have h := checkB_true
  simp only [List.all_eq_true, List.mem_range'_1] at h
  have hs := h n ⟨h1, by omega⟩
  simp only [stepB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
  refine ⟨hs.1, fun m hm => ?_⟩
  simpa using hs.2 m hm

theorem take_succ' (n : ℕ) (hn : n < 193) : T.take (n + 1) = T.take n ++ [T.getD n 0] := by
  rw [List.take_add_one]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [T_len]; exact hn)]

theorem take_ne_nil (n : ℕ) (hn : n < 193) (h1 : 1 ≤ n) : T.take n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [T_len] at this
  omega

theorem a_eq (n : ℕ) (hn : n < 193) : pre n = T.take n ∧ a n = T.getD n 0 := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    show next [] = T.getD 0 0
    rw [next, if_pos rfl]
    rfl
  | succ k ih =>
    obtain ⟨hp, ha⟩ := ih (by omega)
    have hp' : pre (k + 1) = T.take (k + 1) := by
      rw [pre, hp, take_succ' k (by omega)]
      congr 2
      rw [← ha, a, hp]
    refine ⟨hp', ?_⟩
    rw [a, hp']
    obtain ⟨hv, hlt⟩ := check_n (k + 1) hn (by omega)
    exact next_eq_of _ (take_ne_nil _ hn (by omega)) _ hv hlt

theorem witness (m : ℕ) (h1 : 1 ≤ m) (h100 : m ≤ 100) : ∃ n : ℕ, a n = m := by
  have key : ∀ n, n < 193 → T.getD n 0 = m → ∃ n : ℕ, a n = m :=
    fun n h2 h3 => ⟨n, (a_eq n h2).2.trans h3⟩
  interval_cases m
  · exact key 0 (by norm_num) (by decide)
  · exact key 2 (by norm_num) (by decide)
  · exact key 9 (by norm_num) (by decide)
  · exact key 1 (by norm_num) (by decide)
  · exact key 21 (by norm_num) (by decide)
  · exact key 4 (by norm_num) (by decide)
  · exact key 6 (by norm_num) (by decide)
  · exact key 7 (by norm_num) (by decide)
  · exact key 13 (by norm_num) (by decide)
  · exact key 3 (by norm_num) (by decide)
  · exact key 23 (by norm_num) (by decide)
  · exact key 8 (by norm_num) (by decide)
  · exact key 27 (by norm_num) (by decide)
  · exact key 12 (by norm_num) (by decide)
  · exact key 16 (by norm_num) (by decide)
  · exact key 17 (by norm_num) (by decide)
  · exact key 18 (by norm_num) (by decide)
  · exact key 19 (by norm_num) (by decide)
  · exact key 20 (by norm_num) (by decide)
  · exact key 24 (by norm_num) (by decide)
  · exact key 22 (by norm_num) (by decide)
  · exact key 5 (by norm_num) (by decide)
  · exact key 68 (by norm_num) (by decide)
  · exact key 25 (by norm_num) (by decide)
  · exact key 26 (by norm_num) (by decide)
  · exact key 10 (by norm_num) (by decide)
  · exact key 29 (by norm_num) (by decide)
  · exact key 33 (by norm_num) (by decide)
  · exact key 60 (by norm_num) (by decide)
  · exact key 30 (by norm_num) (by decide)
  · exact key 34 (by norm_num) (by decide)
  · exact key 35 (by norm_num) (by decide)
  · exact key 38 (by norm_num) (by decide)
  · exact key 36 (by norm_num) (by decide)
  · exact key 32 (by norm_num) (by decide)
  · exact key 39 (by norm_num) (by decide)
  · exact key 57 (by norm_num) (by decide)
  · exact key 40 (by norm_num) (by decide)
  · exact key 44 (by norm_num) (by decide)
  · exact key 42 (by norm_num) (by decide)
  · exact key 132 (by norm_num) (by decide)
  · exact key 45 (by norm_num) (by decide)
  · exact key 86 (by norm_num) (by decide)
  · exact key 46 (by norm_num) (by decide)
  · exact key 49 (by norm_num) (by decide)
  · exact key 14 (by norm_num) (by decide)
  · exact key 67 (by norm_num) (by decide)
  · exact key 52 (by norm_num) (by decide)
  · exact key 47 (by norm_num) (by decide)
  · exact key 50 (by norm_num) (by decide)
  · exact key 54 (by norm_num) (by decide)
  · exact key 55 (by norm_num) (by decide)
  · exact key 136 (by norm_num) (by decide)
  · exact key 56 (by norm_num) (by decide)
  · exact key 58 (by norm_num) (by decide)
  · exact key 59 (by norm_num) (by decide)
  · exact key 61 (by norm_num) (by decide)
  · exact key 63 (by norm_num) (by decide)
  · exact key 120 (by norm_num) (by decide)
  · exact key 64 (by norm_num) (by decide)
  · exact key 91 (by norm_num) (by decide)
  · exact key 69 (by norm_num) (by decide)
  · exact key 62 (by norm_num) (by decide)
  · exact key 70 (by norm_num) (by decide)
  · exact key 65 (by norm_num) (by decide)
  · exact key 71 (by norm_num) (by decide)
  · exact key 192 (by norm_num) (by decide)
  · exact key 72 (by norm_num) (by decide)
  · exact key 73 (by norm_num) (by decide)
  · exact key 75 (by norm_num) (by decide)
  · exact key 109 (by norm_num) (by decide)
  · exact key 76 (by norm_num) (by decide)
  · exact key 131 (by norm_num) (by decide)
  · exact key 11 (by norm_num) (by decide)
  · exact key 79 (by norm_num) (by decide)
  · exact key 78 (by norm_num) (by decide)
  · exact key 74 (by norm_num) (by decide)
  · exact key 82 (by norm_num) (by decide)
  · exact key 118 (by norm_num) (by decide)
  · exact key 80 (by norm_num) (by decide)
  · exact key 92 (by norm_num) (by decide)
  · exact key 28 (by norm_num) (by decide)
  · exact key 168 (by norm_num) (by decide)
  · exact key 81 (by norm_num) (by decide)
  · exact key 84 (by norm_num) (by decide)
  · exact key 85 (by norm_num) (by decide)
  · exact key 93 (by norm_num) (by decide)
  · exact key 87 (by norm_num) (by decide)
  · exact key 146 (by norm_num) (by decide)
  · exact key 88 (by norm_num) (by decide)
  · exact key 83 (by norm_num) (by decide)
  · exact key 90 (by norm_num) (by decide)
  · exact key 98 (by norm_num) (by decide)
  · exact key 96 (by norm_num) (by decide)
  · exact key 102 (by norm_num) (by decide)
  · exact key 99 (by norm_num) (by decide)
  · exact key 171 (by norm_num) (by decide)
  · exact key 100 (by norm_num) (by decide)
  · exact key 103 (by norm_num) (by decide)
  · exact key 105 (by norm_num) (by decide)

end OMA.P_oeis_a357595_R1_H1

theorem OMA.solution : OMA.R_oeis_a357595_R1.H1 := by
  intro m h1 h100
  exact OMA.P_oeis_a357595_R1_H1.witness m h1 h100
