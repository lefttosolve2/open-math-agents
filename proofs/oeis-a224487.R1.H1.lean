import OMAReductions.R_oeis_a224487_R1
import Mathlib

-- Step oeis-a224487.R1.H1: hypothesis H1 of reduction oeis-a224487.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 6: one witness b per n; the kernel recomputes S n b
-- and checks it prime with a verified trial-division test (decide +kernel). Largest number tested: 853211.

/-! Step oeis-a224487.R1.H1. -/

namespace OMA.Aoeis_a224487Tab

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 930 2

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
  have hnd := noDiv_sound p 930 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

open OMA.S_oeis_a224487

/-- Witness `b` for `n`, with `S n b = v` and `v` prime (all checked by the kernel). -/
theorem wit (n b v : ℕ) (h1 : Nat.fib n < b) (h2 : b < Nat.fib (n + 4)) (hv : S n b = v)
    (hp : isPrimeB v = true) : ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime :=
  ⟨b, h1, h2, hv ▸ isPrimeB_sound v hp⟩

end OMA.Aoeis_a224487Tab

open OMA.Aoeis_a224487Tab in
theorem OMA.solution : OMA.R_oeis_a224487_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact wit 2 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wit 3 4 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wit 4 4 229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wit 5 6 7207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wit 6 10 853211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

