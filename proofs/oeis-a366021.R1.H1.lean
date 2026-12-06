import OMAReductions.R_oeis_a366021_R1

-- Step oeis-a366021.R1.H1: hypothesis H1 of reduction oeis-a366021.R1
-- Credit: @58trgrgy2s-oss
-- Every m in 1..10 occurs among the first 53 terms: pin pre n to an explicit table by induction, each step certified by a kernel-checked Bool minimality test.

namespace OMA.P_oeis_a366021_R1_H1

open OMA.S_oeis_a366021

/-- Boolean admissibility test mirroring the set in `next`. -/
def goodB (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
    (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0)))

theorem next_eq_of (l : List ℕ) (h0 : l ≠ []) (h1 : l ≠ [1]) (v : ℕ)
    (hv : goodB l v = true) (hlt : ∀ m < v, goodB l m = false) : next l = v := by
  unfold next
  rw [if_neg h0, if_neg h1]
  have hv' := of_decide_eq_true hv
  apply le_antisymm
  · exact Nat.sInf_le hv'
  · apply le_csInf ⟨v, hv'⟩
    intro m hm
    by_contra hc
    have := hlt m (by omega)
    simp only [goodB, decide_eq_false_iff_not] at this
    exact this hm

def T : List ℕ := [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35,
  28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70,
  49, 56, 58, 62, 64, 66, 63, 7]

theorem T_len : T.length = 53 := by decide

def checkB : Bool :=
  (List.range 53).all fun n =>
    n < 2 || (goodB (T.take n) (T.getD n 0) &&
      (List.range (T.getD n 0)).all fun m => !goodB (T.take n) m)

theorem checkB_true : checkB = true := by decide +kernel

theorem check_n (n : ℕ) (hn : n < 53) (h2 : 2 ≤ n) :
    goodB (T.take n) (T.getD n 0) = true ∧
      ∀ m < T.getD n 0, goodB (T.take n) m = false := by
  have h := checkB_true
  simp only [checkB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h n hn with h | ⟨h1, h2'⟩
  · omega
  · refine ⟨h1, fun m hm => ?_⟩
    simpa using h2' m hm

theorem take_succ (n : ℕ) (hn : n < 53) : T.take (n + 1) = T.take n ++ [T.getD n 0] := by
  rw [List.take_succ]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [T_len]; exact hn)]

theorem take_ne_nil (n : ℕ) (hn : n < 53) (h2 : 2 ≤ n) : T.take n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [T_len] at this
  omega

theorem take_ne_one (n : ℕ) (hn : n < 53) (h2 : 2 ≤ n) : T.take n ≠ [1] := by
  intro h
  have := congrArg List.length h
  simp [T_len] at this
  omega

theorem a_eq (n : ℕ) (hn : n < 53) : pre n = T.take n ∧ a n = T.getD n 0 := by
  induction n with
  | zero => exact ⟨rfl, by simp [a, pre, next, T]⟩
  | succ k ih =>
    obtain ⟨hp, ha⟩ := ih (by omega)
    have hp' : pre (k + 1) = T.take (k + 1) := by
      rw [pre, hp, take_succ k (by omega)]
      congr 2
      rw [← ha, a, hp]
    refine ⟨hp', ?_⟩
    rw [a, hp']
    by_cases h1 : k + 1 = 1
    · rw [h1]; simp [next, T]
    · obtain ⟨hv, hlt⟩ := check_n (k + 1) hn (by omega)
      exact next_eq_of _ (take_ne_nil _ hn (by omega)) (take_ne_one _ hn (by omega)) _ hv hlt

theorem witness (m : ℕ) (h0 : 0 < m) (h10 : m ≤ 10) : ∃ n : ℕ, a n = m := by
  interval_cases m
  · exact ⟨0, (a_eq 0 (by norm_num)).2⟩
  · exact ⟨1, (a_eq 1 (by norm_num)).2⟩
  · exact ⟨9, (a_eq 9 (by norm_num)).2⟩
  · exact ⟨2, (a_eq 2 (by norm_num)).2⟩
  · exact ⟨35, (a_eq 35 (by norm_num)).2⟩
  · exact ⟨3, (a_eq 3 (by norm_num)).2⟩
  · exact ⟨52, (a_eq 52 (by norm_num)).2⟩
  · exact ⟨4, (a_eq 4 (by norm_num)).2⟩
  · exact ⟨7, (a_eq 7 (by norm_num)).2⟩
  · exact ⟨5, (a_eq 5 (by norm_num)).2⟩

end OMA.P_oeis_a366021_R1_H1

theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  intro m h0 h10
  exact OMA.P_oeis_a366021_R1_H1.witness m h0 h10
