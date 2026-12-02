import OMAReductions.R_oeis_a230141_R1
import Mathlib

namespace A230141W
open OMA.S_oeis_a230141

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


def aB (p : ℕ) : Bool := ptest p && ptest (p + 2) && ptest (2 * p - 5)

lemma aB_spec (p : ℕ) (h : aB p = true) : InA230138 p := by
  simp only [aB, Bool.and_eq_true] at h
  exact ⟨(ptest_iff _).mp h.1.1, (ptest_iff _).mp h.1.2, (ptest_iff _).mp h.2⟩

def tbl : List (ℕ × ℕ) := [(1, 1), (1, 1), (2, 1), (1, 2), (1, 1), (1, 2), (2, 2), (3, 2), (1, 5), (1, 1), (1, 2), (1, 1), (2, 1), (3, 1), (5, 2), (1, 5), (1, 1), (2, 1), (3, 1), (5, 5), (5, 1), (12, 2), (12, 1), (1, 2), (1, 1), (1, 2), (2, 2), (3, 2), (1, 5), (2, 5), (1, 2), (1, 3), (2, 3), (1, 2), (2, 2), (1, 12), (1, 5), (2, 5), (1, 2), (2, 2), (3, 2), (12, 2), (5, 2), (1, 12), (1, 23), (1, 17), (2, 17), (3, 17), (5, 23), (5, 17), (1, 5), (2, 5), (3, 5), (1, 3), (1, 23), (2, 23), (1, 25), (2, 25), (3, 25), (1, 23), (1, 10), (1, 25), (2, 25), (3, 25), (1, 33), (2, 33), (1, 30), (2, 30), (1, 23), (2, 23), (1, 25), (1, 1), (2, 1), (3, 1), (1, 38), (1, 5), (2, 5), (3, 5), (5, 38), (5, 5), (10, 1), (12, 25), (12, 1), (10, 38), (10, 5), (12, 38), (12, 5), (17, 1), (1, 38), (2, 38), (3, 38), (17, 5), (5, 38), (1, 23), (2, 23), (3, 23), (23, 38), (5, 23), (25, 38), (1, 1), (1, 2), (1, 3), (2, 3), (1, 2), (2, 2), (3, 2), (33, 38), (5, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (1, 12), (2, 12), (3, 12), (17, 2), (5, 12), (103, 1), (10, 5), (33, 38), (1, 23), (2, 23), (1, 25), (1, 23), (2, 23), (1, 25), (2, 25), (3, 25), (17, 12), (5, 25), (33, 1), (10, 25), (10, 23), (12, 25), (1, 2), (1, 1), (2, 1), (3, 1), (5, 2), (1, 5), (2, 5), (3, 5), (23, 23), (1, 3), (1, 10), (2, 10), (3, 10), (5, 3), (5, 10), (25, 25), (1, 10), (2, 10), (3, 10), (10, 10), (5, 10), (12, 10), (23, 2), (23, 1), (25, 2), (10, 10), (17, 10), (12, 10), (1, 30), (1, 23), (2, 23), (1, 25), (2, 25), (1, 33), (2, 33), (1, 72), (1, 30), (2, 30), (1, 38), (2, 38), (3, 38), (33, 3), (5, 38), (135, 23), (1, 38), (1, 47), (2, 47), (3, 47), (5, 38), (5, 47), (1, 52), (2, 52), (3, 52), (10, 38), (5, 52), (12, 38), (12, 47), (23, 72), (1, 3), (2, 3), (3, 3), (12, 52), (5, 3)]

def okW (n x y : ℕ) : Bool :=
  decide (0 < x) && decide (0 < y) && decide (y ≤ n - x - y) && decide (x + y ≤ n) &&
    aB (6 * x - 1) && aB (6 * y - 1) && aB (6 * (n - x - y) - 1) && ptest (6 * (y + (n - x - y)) + 1)

def okN (n : ℕ) : Bool := okW n (tbl.getD (n - 3) (0, 0)).1 (tbl.getD (n - 3) (0, 0)).2

lemma okW_spec (n x y : ℕ) (h : okW n x y = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧
      InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime := by
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨x, y, n - x - y, h1, h2, h3, by omega, aB_spec _ h5, aB_spec _ h6, aB_spec _ h7,
    (ptest_iff _).mp h8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : ∀ n < 201, 2 < n → okN n = true := by decide +kernel

end A230141W

theorem OMA.solution : OMA.R_oeis_a230141_R1.H1 := by
  intro n hn h200
  exact A230141W.okW_spec _ _ _ (A230141W.all_ok n (by omega) hn)
