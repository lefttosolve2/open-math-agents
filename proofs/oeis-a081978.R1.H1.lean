import OMAReductions.R_oeis_a081978_R1
import Mathlib

/-! Step H1 of oeis-a081978.R1: for `1 < j ≤ 10` some triangular number `m (m + 1) / 2` with `m > 0`
has exactly `2 j` divisors; the file gives `m` and the kernel counts `Nat.divisors`. -/

namespace OMA.A081978H1

open OMA.S_oeis_a081978

def ok (j m : ℕ) : Bool := decide (0 < m) && decide ((Nat.divisors (tri m)).card = 2 * j)

theorem ok_sound (j m : ℕ) (h : ok j m = true) :
    1 < j → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j := by
  intro _
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨m, h.1, h.2⟩

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | j, m :: ws => (decide (j ≤ 1) || ok j m) && chk (j + 1) ws

theorem chk_sound : ∀ (ws : List ℕ) (n : ℕ), chk n ws = true → ∀ j, n ≤ j → j < n + ws.length →
    1 < j → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j := by
  intro ws
  induction ws with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m h1 h2 h3
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h.1 with h' | h'
      · omega
      · exact ok_sound _ w h' h3
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega) h3

set_option maxRecDepth 100000 in
def o : List ℕ := [0, 0, 3, 7, 11, 31, 23, 127, 15, 24, 32]

theorem len : o.length = 11 := rfl

set_option maxRecDepth 100000 in
theorem k : chk 0 o = true := by
  decide +kernel

theorem step : OMA.R_oeis_a081978_R1.H1 := by
  intro j h1 h2
  exact chk_sound o 0 k j (Nat.zero_le _) (by rw [len]; omega) h1

end OMA.A081978H1

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := OMA.A081978H1.step
