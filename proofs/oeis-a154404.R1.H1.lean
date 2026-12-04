import OMAReductions.R_oeis_a154404_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

end PtestCore

namespace OMAFaddatA154404

open PtestCore

def good (n : ℕ) : List ℕ → Bool
  | [p, s, t] => ptest p && (p % 2 == 1) && decide (p ≤ n) && decide (2 ≤ s) && decide (s ≤ n + 1) &&
      decide (1 ≤ t) && decide (t ≤ n) && (p + Nat.fib s + (2 * t).choose t / (t + 1) == n)
  | _ => false

theorem good_sound (n : ℕ) (w : List ℕ) (h : good n w = true) : 0 < OMA.S_oeis_a154404.a n := by
  match w, h with
  | [p, s, t], h =>
    simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, hodd⟩, hpn⟩, hs1⟩, hs2⟩, ht1⟩, ht2⟩, he⟩ := h
    unfold OMA.S_oeis_a154404.a
    apply Finset.card_pos.mpr
    refine ⟨(p, s, t), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, (ptest_iff p).mp hp, Nat.odd_iff.mpr hodd, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      omega
    · rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
      exact he

set_option maxRecDepth 100000 in
def W : List (List ℕ) := [[3,2,1], [3,3,1], [5,2,1], [5,3,1], [7,2,1], [7,3,1], [7,4,1], [3,6,1], [11,2,1], [11,3,1], [13,2,1], [13,3,1], [13,4,1], [13,4,2], [17,2,1], [17,3,1], [19,2,1], [19,3,1], [19,4,1], [19,4,2], [23,2,1], [23,3,1], [23,4,1], [19,6,1], [23,5,1], [23,5,2], [29,2,1], [29,3,1], [31,2,1], [31,3,1], [31,4,1], [31,4,2], [31,5,1], [29,6,1], [37,2,1], [37,3,1], [37,4,1], [7,9,1], [41,2,1], [41,3,1], [43,2,1], [43,3,1], [43,4,1], [13,9,1], [47,2,1], [47,3,1], [47,4,1], [43,6,1], [47,5,1], [19,9,1], [53,2,1], [53,3,1], [53,4,1], [23,9,1], [53,5,1], [53,5,2], [59,2,1], [59,3,1], [61,2,1], [61,3,1], [61,4,1], [31,9,1], [61,5,1], [59,6,1], [67,2,1], [67,3,1], [67,4,1], [37,9,1], [71,2,1], [71,3,1], [73,2,1], [73,3,1], [73,4,1], [43,9,1], [73,5,1], [71,6,1], [79,2,1], [79,3,1], [79,4,1], [79,4,2], [83,2,1], [83,3,1], [83,4,1], [79,6,1], [83,5,1], [83,5,2], [89,2,1], [89,3,1], [89,4,1], [59,9,1], [89,5,1], [61,9,1], [83,7,1], [89,6,1], [97,2,1], [97,3,1], [97,4,1], [67,9,1], [101,2,1], [101,3,1], [103,2,1], [103,3,1], [103,4,1], [73,9,1], [107,2,1], [107,3,1], [109,2,1], [109,3,1], [109,4,1], [79,9,1], [113,2,1], [113,3,1], [113,4,1], [109,6,1], [113,5,1], [113,5,2], [107,7,1], [113,6,1], [109,7,1], [89,9,1], [103,8,1], [103,8,2], [113,7,1], [113,7,2], [127,2,1], [127,3,1], [127,4,1], [97,9,1], [131,2,1], [131,3,1], [131,4,1], [127,6,1], [131,5,1], [103,9,1], [137,2,1], [137,3,1], [139,2,1], [139,3,1], [139,4,1], [109,9,1], [139,5,1], [137,6,1], [137,6,2], [139,6,1], [127,8,1], [5,12,1], [149,2,1], [149,3,1], [151,2,1], [151,3,1], [151,4,1], [11,12,1], [151,5,1], [149,6,1], [157,2,1], [157,3,1], [157,4,1], [127,9,1], [157,5,1], [19,12,1], [163,2,1], [163,3,1], [163,4,1], [23,12,1], [167,2,1], [167,3,1], [167,4,1], [163,6,1], [167,5,1], [139,9,1], [173,2,1], [173,3,1], [173,4,1], [173,4,2], [173,5,1], [173,5,2], [179,2,1], [179,3,1], [181,2,1], [181,3,1], [181,4,1], [151,9,1], [181,5,1], [179,6,1], [167,8,1], [181,6,1], [101,11,1], [157,9,1], [191,2,1], [191,3,1], [193,2,1], [193,3,1], [193,4,1], [163,9,1], [197,2,1], [197,3,1]]

def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

set_option maxRecDepth 100000 in
theorem W_len : W.length = 196 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 5 W = true := by decide +kernel

end OMAFaddatA154404

open OMAFaddatA154404 in
theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n h1 h2
  obtain ⟨w, hw⟩ := checkList_sound W 5 W_ok (n - 5) (by rw [W_len]; omega)
  rw [show 5 + (n - 5) = n by omega] at hw
  exact good_sound n w hw
