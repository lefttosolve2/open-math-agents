import OMAReductions.R_oeis_a133154_R1
import Mathlib
-- Step oeis-a133154.R1.H1: hypothesis H1 of reduction oeis-a133154.R1
-- Credit: @ehsanmok
-- Idea: explicit witness table m(p) for primes 7 <= p <= 2000, checked by a kernel Bool scan of
-- m^j mod p over j in [1, 2p]; non-table n are ruled out by a trial-division compositeness test.

namespace OMA.AA133154

/-- Fuel-bounded scan: `pw` is `m ^ j % p`; checks exponents `j+1 .. j+f`. -/
def loop (p m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, j, pw =>
    (Nat.beq (j + 1) (p - 1) || !(Nat.beq ((pw * m % p + (j + 1)) % p) 0)) &&
      loop p m f (j + 1) (pw * m % p)

def ok (p m : ℕ) : Bool := loop p m (2 * p) 0 (1 % p)

def comp (n : ℕ) : Bool := (List.range' 2 43).any (fun d => decide (d < n) && Nat.beq (n % d) 0)

def good (n m : ℕ) : Bool := comp n || (decide (1 ≤ m) && decide (m ≤ n - 1) && ok n m)

theorem loop_sound (p m : ℕ) : ∀ f j pw, pw = m ^ j % p → loop p m f j pw = true →
    ∀ i, j < i → i ≤ j + f → i ≠ p - 1 → (m ^ i + i) % p ≠ 0 := by
  intro f
  induction f with
  | zero => intro j pw _ _ i h1 h2; omega
  | succ f ih =>
    intro j pw hpw h i h1 h2 hne
    simp only [loop, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h3, h4⟩ := h
    have hpw' : pw * m % p = m ^ (j + 1) % p := by
      rw [hpw, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rcases Nat.lt_or_ge (j + 1) i with hi | hi
    · exact ih (j + 1) _ hpw' h4 i hi (by omega) hne
    · have hij : i = j + 1 := by omega
      subst hij
      rcases h3 with h3 | h3
      · exact absurd (Nat.eq_of_beq_eq_true h3) hne
      · intro h0
        have : (pw * m % p + (j + 1)) % p = 0 := by
          rw [hpw', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h0
        rw [this] at h3
        exact absurd h3 (by decide)

theorem ok_sound (p m : ℕ) (h : ok p m = true) :
    ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  intro j h1 h2 hne hd
  exact loop_sound p m (2 * p) 0 (1 % p) (by simp) h j (by omega) (by omega) hne
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem comp_sound (n : ℕ) (h : comp n = true) : ¬ n.Prime := by
  intro hp
  simp only [comp, List.any_eq_true, List.mem_range', Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, ⟨k, hk, rfl⟩, hlt, hm⟩ := h
  have hdvd : (2 + 1 * k) ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

theorem good_sound (n m : ℕ) (hp : n.Prime) (h : good n m = true) :
    1 ≤ m ∧ m ≤ n - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * n → j ≠ n - 1 → ¬ n ∣ m ^ j + j := by
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd hp (comp_sound n h)
  · exact ⟨h1, h2, ok_sound n m h3⟩

def M0 : List ℕ := [2, 0, 0, 0, 7, 0, 11, 0, 0, 0, 2, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 8, 0, 5, 0, 0, 0, 0, 0, 26, 0, 0, 0, 2, 0, 2, 0, 0, 0, 9, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 6, 0, 14, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2, 0, 13, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 22, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 44, 0, 7, 0, 0, 0, 16, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 22, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 26, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 2, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 9, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 7, 0, 9, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 10, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 16, 0, 0, 0, 9, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 14, 0, 0, 0, 62, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 4, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 17, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 34]

theorem chunk0 : (List.range 751).all (fun i => good (i + 7) (M0.getD i 0)) = true := by
  decide +kernel

theorem cov0 (p : ℕ) (h1 : 7 ≤ p) (h2 : p < 758) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk0 (p - 7) (List.mem_range.mpr (by omega))
  rw [show p - 7 + 7 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

def M1 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 31, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 6, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 15, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 15, 0, 0, 0, 0, 0, 3, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2]

theorem chunk1 : (List.range 340).all (fun i => good (i + 758) (M1.getD i 0)) = true := by
  decide +kernel

theorem cov1 (p : ℕ) (h1 : 758 ≤ p) (h2 : p < 1098) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk1 (p - 758) (List.mem_range.mpr (by omega))
  rw [show p - 758 + 758 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

def M2 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 13, 0, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 10, 0, 12, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2]

theorem chunk2 : (List.range 284).all (fun i => good (i + 1098) (M2.getD i 0)) = true := by
  decide +kernel

theorem cov2 (p : ℕ) (h1 : 1098 ≤ p) (h2 : p < 1382) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk2 (p - 1098) (List.mem_range.mpr (by omega))
  rw [show p - 1098 + 1098 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

def M3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 6, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 10, 0, 2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 11, 0, 0, 0, 6, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2]

theorem chunk3 : (List.range 220).all (fun i => good (i + 1382) (M3.getD i 0)) = true := by
  decide +kernel

theorem cov3 (p : ℕ) (h1 : 1382 ≤ p) (h2 : p < 1602) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk3 (p - 1382) (List.mem_range.mpr (by omega))
  rw [show p - 1382 + 1382 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

def M4 : List ℕ := [0, 0, 0, 0, 0, 6, 0, 16, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0, 9, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 10, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 0, 11, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

theorem chunk4 : (List.range 200).all (fun i => good (i + 1602) (M4.getD i 0)) = true := by
  decide +kernel

theorem cov4 (p : ℕ) (h1 : 1602 ≤ p) (h2 : p < 1802) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk4 (p - 1602) (List.mem_range.mpr (by omega))
  rw [show p - 1602 + 1602 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

def M5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 17, 0, 7, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 0, 3, 0]

theorem chunk5 : (List.range 199).all (fun i => good (i + 1802) (M5.getD i 0)) = true := by
  decide +kernel

theorem cov5 (p : ℕ) (h1 : 1802 ≤ p) (h2 : p < 2001) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  have := List.all_eq_true.mp chunk5 (p - 1802) (List.mem_range.mpr (by omega))
  rw [show p - 1802 + 1802 = p by omega] at this
  exact ⟨_, good_sound p _ hp this⟩

end OMA.AA133154

theorem OMA.solution : OMA.R_oeis_a133154_R1.H1 := by
  intro p hle hp h7
  by_cases h0 : p < 758
  · exact OMA.AA133154.cov0 p (by omega) h0 hp
  by_cases h1 : p < 1098
  · exact OMA.AA133154.cov1 p (by omega) h1 hp
  by_cases h2 : p < 1382
  · exact OMA.AA133154.cov2 p (by omega) h2 hp
  by_cases h3 : p < 1602
  · exact OMA.AA133154.cov3 p (by omega) h3 hp
  by_cases h4 : p < 1802
  · exact OMA.AA133154.cov4 p (by omega) h4 hp
  exact OMA.AA133154.cov5 p (by omega) (by omega) hp
