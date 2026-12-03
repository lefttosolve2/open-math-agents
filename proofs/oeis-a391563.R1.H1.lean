import OMAReductions.R_oeis_a391563_R1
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

namespace DigCore

/-- Fuel-bounded base-`b` digits (structural recursion, kernel friendly). -/
def dg (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % b :: dg b f (n / b)

theorem dg_eq (b : ℕ) (hb : 2 ≤ b) : ∀ f n, n < b ^ f → dg b f n = Nat.digits b n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have : n = 0 := by simpa using h
    subst this; simp [dg]
  | succ f ih =>
    intro n h
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · rw [dg, if_neg h0, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc n < b ^ (f + 1) := h
        _ = b ^ f * b := pow_succ b f

end DigCore

namespace OMAFaddatA391563

open PtestCore DigCore

def good (n : ℕ) : List ℕ → Bool
  | [p, r] => ptest p && ptest r && decide (r < 10 ^ 5) && (p + Nat.ofDigits 10 (dg 10 5 r).reverse == n)
  | _ => false

theorem good_sound (n : ℕ) (w : List ℕ) (h : good n w = true) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  match w, h with
  | [p, r], h =>
    simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hr⟩, hlt⟩, he⟩ := h
    rw [dg_eq 10 (by norm_num) 5 r hlt] at he
    exact ⟨p, r, (ptest_iff p).mp hp, (ptest_iff r).mp hr, he⟩

set_option maxRecDepth 100000 in
def W : List (List ℕ) := [[7,5], [11,2], [11,3], [13,2], [13,3], [3,41], [13,5], [17,2], [17,3], [19,2], [19,3], [7,61], [19,5], [23,2], [23,3], [13,41], [23,5], [13,61], [23,7], [29,2], [29,3], [31,2], [31,3], [3,23], [31,5], [5,23], [31,7], [37,2], [37,3], [7,43], [37,5], [41,2], [41,3], [43,2], [43,3], [13,43], [43,5], [47,2], [47,3], [19,23], [47,5], [19,43], [47,7], [53,2], [53,3], [43,41], [53,5], [43,61], [53,7], [59,2], [59,3], [61,2], [61,3], [31,43], [61,5], [53,41], [61,7], [67,2], [67,3], [37,43], [67,5], [71,2], [71,3], [73,2], [73,3], [43,43], [73,5], [47,23], [73,7], [79,2], [79,3], [67,61], [79,5], [83,2], [83,3], [73,41], [83,5], [73,61], [83,7], [89,2], [89,3], [2,19], [89,5], [3,29], [89,7], [5,29], [67,13], [97,2], [97,3], [67,43], [97,5], [101,2], [101,3], [103,2], [103,3], [73,43], [103,5], [107,2], [107,3], [109,2], [109,3], [79,43], [109,5], [113,2], [113,3], [103,41], [113,5], [103,61], [113,7], [89,23], [31,19], [31,29], [113,11], [109,61], [113,31], [113,41], [97,13], [127,2], [127,3], [97,43], [127,5], [131,2], [131,3], [103,23], [131,5], [103,43], [131,7], [137,2], [137,3], [139,2], [139,3], [109,43], [139,5], [113,23], [139,7], [113,43], [137,11], [73,67], [139,11], [149,2], [149,3], [151,2], [151,3], [139,61], [151,5], [83,47], [151,7], [157,2], [157,3], [127,43], [157,5], [131,23], [157,7], [163,2], [163,3], [151,61], [163,5], [167,2], [167,3], [139,23], [167,5], [139,43], [167,7], [173,2], [173,3], [163,41], [173,5], [163,61], [173,7], [179,2], [179,3], [181,2], [181,3], [151,43], [181,5], [173,41], [181,7], [157,23], [179,11], [157,43], [181,11], [191,2], [191,3], [193,2], [193,3], [163,43], [193,5], [197,2], [197,3], [199,2], [199,3], [127,67], [199,5], [173,23], [199,7], [193,41], [197,11], [193,61], [199,11], [179,23], [181,13], [211,2], [211,3], [181,43], [211,5], [179,83], [211,7], [127,29], [149,17], [109,211], [211,11], [191,23], [193,13], [223,2], [223,3], [193,43], [223,5], [227,2], [227,3], [229,2], [229,3], [199,43], [229,5], [233,2], [233,3], [223,41], [233,5], [223,61], [233,7], [239,2], [239,3], [241,2], [241,3], [211,43], [241,5], [233,41], [241,7], [157,29], [239,11], [139,211], [241,11], [251,2], [251,3], [223,23], [251,5], [223,43], [251,7], [257,2], [257,3], [229,23], [257,5], [229,43], [257,7], [263,2], [263,3], [233,43], [263,5], [193,67], [263,7], [269,2], [269,3], [271,2], [271,3], [241,43], [271,5], [263,41], [271,7], [277,2], [277,3], [139,241], [277,5], [281,2], [281,3], [283,2], [283,3], [271,61], [283,5], [257,23], [283,7], [199,29], [281,11], [277,61], [283,11], [293,2], [293,3], [283,41], [293,5], [283,61], [293,7]]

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
theorem W_len : W.length = 289 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 12 W = true := by decide +kernel

end OMAFaddatA391563

open OMAFaddatA391563 in
theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  intro n h1 h2
  obtain ⟨w, hw⟩ := checkList_sound W 12 W_ok (n - 12) (by rw [W_len]; omega)
  rw [show 12 + (n - 12) = n by omega] at hw
  exact good_sound n w hw
