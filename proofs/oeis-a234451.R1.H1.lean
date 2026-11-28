import OMAReductions.R_oeis_a234451_R1
import Mathlib

-- Step oeis-a234451.R1.H1: hypothesis H1 of reduction oeis-a234451.R1
-- Credit: @prathameshnium. Finite check for 10 ≤ n ≤ 211.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1073741827.

/-! Step oeis-a234451.R1.H1. -/

namespace OMA.Aoeis_a234451Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `32770` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 32770 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 32770 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m, e] => (decide (0 < k) && (decide (0 < m) && (decide (k + m = n) && (decide (3 * Nat.totient k + Nat.totient m = 6 * e) && isPrimeB (2 ^ e + 3)))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := core n w

/-- `checkList n l`: entry `i` of `l` is a witness that `good (n + i) _` holds. -/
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

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime := by
  unfold core at h
  split at h
  next k m e =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨k, m, e, a0, a1, a2, a3, isPrimeB_sound _ a4⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 10, …, 211`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3, 7, 2], [4, 7, 2], [3, 9, 2], [4, 9, 2], [5, 9, 3], [6, 9, 2], [3, 13, 3], [3, 14, 2], [4, 14, 2], [5, 14, 3], [6, 14, 2], [3, 18, 2], [3, 19, 4], [4, 19, 4], [3, 21, 3], [4, 21, 3], [5, 21, 4], [6, 21, 3], [9, 19, 6], [3, 26, 3], [3, 27, 4], [3, 28, 3], [4, 28, 3], [5, 28, 4], [3, 31, 6]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 10 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[4, 31, 6], [5, 31, 7], [6, 31, 6], [10, 28, 4], [3, 36, 3], [3, 37, 7], [3, 38, 4], [4, 38, 4], [6, 37, 7], [5, 39, 6], [3, 42, 3], [4, 42, 3], [5, 42, 4], [6, 42, 3], [10, 39, 6], [5, 45, 6], [12, 39, 6], [7, 45, 7], [8, 45, 6], [9, 45, 7], [10, 45, 6], [17, 39, 12], [3, 54, 4], [4, 54, 4], [7, 52, 7]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 35 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[3, 57, 7], [4, 57, 7], [10, 52, 6], [6, 57, 7], [8, 56, 6], [3, 62, 6], [3, 63, 7], [4, 63, 7], [6, 62, 6], [6, 63, 7], [3, 67, 12], [4, 67, 12], [10, 62, 7], [6, 67, 12], [12, 62, 7], [5, 70, 6], [13, 63, 12], [3, 74, 7], [4, 74, 7], [3, 76, 7], [4, 76, 7], [9, 72, 7], [5, 77, 12], [5, 78, 6], [5, 79, 15]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 60 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[7, 78, 7], [7, 79, 16], [8, 79, 15], [7, 81, 12], [5, 84, 6], [9, 81, 12], [7, 84, 7], [8, 84, 6], [9, 84, 7], [10, 84, 6], [5, 90, 6], [12, 84, 6], [7, 90, 7], [5, 93, 12], [9, 90, 7], [9, 91, 15], [8, 93, 12], [5, 97, 18], [10, 93, 12], [5, 99, 12], [8, 97, 18], [3, 103, 18], [4, 103, 18], [13, 95, 18], [6, 103, 18]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 85 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[11, 99, 15], [3, 108, 7], [4, 108, 7], [18, 95, 15], [6, 108, 7], [17, 98, 15], [17, 99, 18], [3, 114, 7], [4, 114, 7], [15, 104, 12], [6, 114, 7], [13, 108, 12], [17, 105, 16], [28, 95, 18], [5, 119, 18], [14, 111, 15], [9, 117, 15], [5, 122, 12], [16, 112, 12], [3, 126, 7], [4, 126, 7], [12, 119, 18], [3, 129, 15], [4, 129, 15], [5, 129, 16]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 110 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[6, 129, 15], [12, 124, 12], [3, 134, 12], [4, 134, 12], [10, 129, 16], [6, 134, 12], [12, 129, 16], [7, 135, 15], [21, 122, 16], [9, 135, 15], [11, 134, 16], [16, 130, 12], [17, 130, 16], [13, 135, 18], [14, 135, 15], [3, 147, 15], [4, 147, 15], [5, 147, 16], [6, 147, 15], [20, 134, 15], [7, 148, 15], [16, 140, 12], [9, 148, 15], [5, 153, 18], [5, 154, 12]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 135 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[9, 151, 28], [8, 153, 18], [5, 157, 28], [5, 158, 15], [10, 154, 12], [7, 158, 16], [3, 163, 28], [4, 163, 28], [10, 158, 15], [6, 163, 28], [7, 163, 30], [9, 162, 12], [9, 163, 30], [16, 157, 30], [5, 169, 28], [3, 172, 15], [4, 172, 15], [5, 172, 16], [6, 172, 15], [10, 169, 28], [8, 172, 16], [12, 169, 28], [10, 172, 16], [15, 168, 12], [12, 172, 16]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 160 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[16, 169, 30], [30, 156, 12], [15, 172, 18], [16, 172, 18], [7, 182, 15], [28, 162, 15], [5, 186, 12], [17, 175, 28], [24, 169, 30], [8, 186, 12], [13, 182, 18], [10, 186, 12], [7, 190, 15], [12, 186, 12], [3, 196, 15], [4, 196, 15], [5, 196, 16], [6, 196, 15], [5, 198, 12], [8, 196, 16], [10, 195, 18], [8, 198, 12], [12, 195, 18], [5, 203, 30], [3, 206, 18]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 185 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[4, 206, 18], [8, 203, 30]]
theorem len8 : w8.length = 2 := rfl
theorem ok8 : checkList 210 w8 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `10 ≤ n ≤ 211` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 211) : ∃ x, good n x = true := by
  by_cases c0 : n < 35
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 60
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 85
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 110
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 135
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 160
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 185
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 210
  · exact chunk ok7 len7 (by omega) (by omega)
  exact chunk ok8 len8 (by omega) (by omega)

end OMA.Aoeis_a234451Tab

open OMA.Aoeis_a234451Tab in
theorem OMA.solution : OMA.R_oeis_a234451_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
