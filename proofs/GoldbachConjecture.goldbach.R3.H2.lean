import OMAReductions.R_GoldbachConjecture_goldbach_R3
import Mathlib.Tactic
-- Step GoldbachConjecture.goldbach.R3.H2: hypothesis H2 of reduction GoldbachConjecture.goldbach.R3
-- Credit: @ehsanmok
-- Finite Goldbach check: for every even 4 <= n <= 50000 the kernel finds a prime p < 212 with n - p prime.
-- Primality of n - p < 50000 < 225 ^ 2 is certified by trial division by the primes below 225 (whose list
-- is checked complete by decide), walking n structurally.

namespace OMA.AGoldbachR3H2

/-- The primes below 225. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

/-- The primes below 212 (candidate first summands). -/
def PS : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

def compB (q : ℕ) : Bool :=
  Nat.blt q 2 || PL.contains q || (List.range q).any fun d => Nat.ble 2 d && Nat.beq (q % d) 0

theorem compB_all : (List.range 225).all compB = true := by decide +kernel

theorem PL_complete (q : ℕ) (hq : q < 225) (hp : q.Prime) : q ∈ PL := by
  have h := List.all_eq_true.mp compB_all q (List.mem_range.mpr hq)
  simp only [compB, Bool.or_eq_true, Nat.blt_eq, List.contains_iff, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with (h | h) | ⟨d, hd, h2, hmod⟩
  · exact absurd hp.two_le (by omega)
  · exact h
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega

/-- `m` is at least 2 and has no divisor in `PL` other than itself. -/
def primeB (m : ℕ) : Bool := Nat.ble 2 m && PL.all fun q => Nat.beq q m || !(Nat.beq (m % q) 0)

theorem primeB_sound (m : ℕ) (hm : m < 225 ^ 2) (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsq : m.minFac ^ 2 ≤ m := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hlt : m.minFac < 225 := by
    by_contra hc
    push Not at hc
    have : 225 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  rcases hall _ (PL_complete _ hlt hmin) with h | h
  · rw [h] at hmin; exact hnp hmin
  · simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)] at h

/-- Some prime `p` in `PS` with `p <= n` and `n - p` passing `primeB`. -/
def found (n : ℕ) : Bool :=
  PS.any fun p => Nat.ble p n && primeB (n - p)

def allN : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => found n && allN k (n + 2)

theorem allN_sound : ∀ (k n i : ℕ), allN k n = true → i < k → found (n + 2 * i) = true := by
  intro k
  induction k with
  | zero => intro n i _ hi; omega
  | succ k ih =>
    intro n i h hi
    simp only [allN, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 2) i h.2 (by omega)
      rwa [show n + 2 + 2 * i = n + 2 * (i + 1) by ring] at this

theorem chk0 : allN 1000 4 = true := by decide +kernel
theorem chk1 : allN 1000 2004 = true := by decide +kernel
theorem chk2 : allN 1000 4004 = true := by decide +kernel
theorem chk3 : allN 1000 6004 = true := by decide +kernel
theorem chk4 : allN 1000 8004 = true := by decide +kernel
theorem chk5 : allN 1000 10004 = true := by decide +kernel
theorem chk6 : allN 1000 12004 = true := by decide +kernel
theorem chk7 : allN 1000 14004 = true := by decide +kernel
theorem chk8 : allN 1000 16004 = true := by decide +kernel
theorem chk9 : allN 1000 18004 = true := by decide +kernel
theorem chk10 : allN 1000 20004 = true := by decide +kernel
theorem chk11 : allN 1000 22004 = true := by decide +kernel
theorem chk12 : allN 1000 24004 = true := by decide +kernel
theorem chk13 : allN 1000 26004 = true := by decide +kernel
theorem chk14 : allN 1000 28004 = true := by decide +kernel
theorem chk15 : allN 1000 30004 = true := by decide +kernel
theorem chk16 : allN 1000 32004 = true := by decide +kernel
theorem chk17 : allN 1000 34004 = true := by decide +kernel
theorem chk18 : allN 1000 36004 = true := by decide +kernel
theorem chk19 : allN 1000 38004 = true := by decide +kernel
theorem chk20 : allN 1000 40004 = true := by decide +kernel
theorem chk21 : allN 1000 42004 = true := by decide +kernel
theorem chk22 : allN 1000 44004 = true := by decide +kernel
theorem chk23 : allN 1000 46004 = true := by decide +kernel
theorem chk24 : allN 1000 48004 = true := by decide +kernel

theorem check (j : ℕ) (hj : j < 25) : allN 1000 (4 + 2000 * j) = true := by
  interval_cases j
  · exact chk0
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
  · exact chk5
  · exact chk6
  · exact chk7
  · exact chk8
  · exact chk9
  · exact chk10
  · exact chk11
  · exact chk12
  · exact chk13
  · exact chk14
  · exact chk15
  · exact chk16
  · exact chk17
  · exact chk18
  · exact chk19
  · exact chk20
  · exact chk21
  · exact chk22
  · exact chk23
  · exact chk24

theorem PS_prime : ∀ p ∈ PS, p.Prime := by
  intro p hp
  exact primeB_sound p (by simp [PS] at hp; omega) (by revert p; decide +kernel)

end OMA.AGoldbachR3H2

open OMA.AGoldbachR3H2

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3.H2 := by
  intro n h2 he h50
  obtain ⟨k, rfl⟩ := he
  have hj : (k - 2) / 1000 < 25 := by omega
  have hc := check ((k - 2) / 1000) hj
  have h := allN_sound 1000 (4 + 2000 * ((k - 2) / 1000)) ((k - 2) % 1000) hc (Nat.mod_lt _ (by norm_num))
  rw [show 4 + 2000 * ((k - 2) / 1000) + 2 * ((k - 2) % 1000) = k + k by omega] at h
  simp only [found, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨p, hpS, hle, hq⟩ := h
  exact ⟨p, k + k - p, Nat.prime_iff.mp (PS_prime p hpS),
    Nat.prime_iff.mp (primeB_sound _ (by omega) hq), by omega⟩
