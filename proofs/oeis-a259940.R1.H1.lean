import OMAReductions.R_oeis_a259940_R1
import Mathlib

/-! Every `a ≤ 300` with `a ^ 2 + 1` prime and `a > 1` is a sum `b + c` of two such numbers.
Primality is decided by trial division up to the integer square root (proved equivalent to
`Nat.Prime`), and a Boolean search over `b` is evaluated by the kernel. -/

namespace OMA.Helpers.A259940

def trialOk (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k+2 => (n % (k+2) != 0) && trialOk n (k+1)

theorem trialOk_iff (n : ℕ) : ∀ k, trialOk n k = true ↔ ∀ m, 2 ≤ m → m ≤ k → ¬ m ∣ n
  | 0 => by simp only [trialOk, true_iff]; intro m h1 h2; omega
  | 1 => by simp only [trialOk, true_iff]; intro m h1 h2; omega
  | k+2 => by
    simp only [trialOk, Bool.and_eq_true, bne_iff_ne, ne_eq, trialOk_iff n (k+1)]
    constructor
    · rintro ⟨h, h'⟩ m hm1 hm2 hd
      rcases Nat.lt_or_ge m (k+2) with hlt | hge
      · exact h' m hm1 (by omega) hd
      · have e : m = k+2 := by omega
        subst e
        exact h (Nat.mod_eq_zero_of_dvd hd)
    · intro h
      exact ⟨fun hmod => h (k+2) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hmod),
        fun m hm1 hm2 => h m hm1 (by omega)⟩

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && trialOk n (Nat.sqrt n)

theorem primeB_iff (n : ℕ) : primeB n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt, primeB, Bool.and_eq_true, decide_eq_true_iff, trialOk_iff]

/-- Some `b` with `1 ≤ b ≤ k` has `b^2+1` and `(a-b)^2+1` prime. -/
def splitB (a : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => (primeB ((k+1)^2+1) && primeB ((a-(k+1))^2+1)) || splitB a k

theorem splitB_spec (a : ℕ) : ∀ k, splitB a k = true →
    ∃ b, 1 ≤ b ∧ b ≤ k ∧ Nat.Prime (b^2+1) ∧ Nat.Prime ((a-b)^2+1)
  | 0 => by simp [splitB]
  | k+1 => by
    intro h
    simp only [splitB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨k+1, by omega, le_rfl, (primeB_iff _).mp h1, (primeB_iff _).mp h2⟩
    · obtain ⟨b, hb1, hb2, hp1, hp2⟩ := splitB_spec a k h
      exact ⟨b, hb1, by omega, hp1, hp2⟩

def goodB (a : ℕ) : Bool := !primeB (a^2+1) || decide (a ≤ 1) || splitB a (a-1)

def allGood : ℕ → Bool
  | 0 => true
  | N+1 => goodB N && allGood N

theorem allGood_spec : ∀ N, allGood N = true → ∀ a, a < N → goodB a = true
  | 0 => by intro _ a ha; omega
  | N+1 => by
    intro h a ha
    simp only [allGood, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a N with hlt | hge
    · exact allGood_spec N h.2 a hlt
    · have e : a = N := by omega
      subst e
      exact h.1

theorem allGood_301 : allGood 301 = true := by decide +kernel

end OMA.Helpers.A259940

open OMA.Helpers.A259940 in
theorem OMA.solution : OMA.R_oeis_a259940_R1.H1 := by
  intro a ha hA h1
  have hg := allGood_spec 301 allGood_301 a (by omega)
  simp only [goodB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
  rcases hg with (hg | hg) | hg
  · have : primeB (a^2+1) = true := (primeB_iff _).mpr hA
    rw [hg] at this; exact absurd this (by decide)
  · omega
  · obtain ⟨b, hb1, hb2, hp1, hp2⟩ := splitB_spec a (a-1) hg
    exact ⟨b, a - b, hp1, hp2, by omega⟩
