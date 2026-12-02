import OMAReductions.R_oeis_a240130_R1
-- Step oeis-a240130.R1.H1: hypothesis H1 of reduction oeis-a240130.R1
-- Credit: @ehsanmok
-- For every 1 <= n <= 500 an explicit k makes n ^ 2 + k ^ 2 prime (certified by trial division and
-- decide +kernel); primes p <= 500 are a special case.

namespace OMA.Aoeis_a240130Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 510 (enough for every number below 510 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 510 2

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
  have hnd := noDiv_sound p 510 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

def W : List ℕ := [
  0, 1, 1, 2, 1, 2, 1, 2, 3, 4, 1, 4, 7, 2, 1, 2, 1, 2, 5, 6,
  1, 4, 5, 8, 1, 4, 1, 2, 5, 4, 11, 4, 3, 2, 5, 2, 1, 2, 3, 10,
  1, 4, 5, 8, 9, 2, 5, 2, 13, 4, 7, 4, 3, 10, 1, 4, 1, 2, 3, 6,
  13, 10, 3, 32, 9, 2, 1, 2, 5, 10, 3, 6, 5, 2, 1, 4, 5, 10, 7, 4,
  7, 4, 3, 18, 1, 2, 9, 2, 3, 4, 1, 4, 7, 8, 1, 2, 5, 2, 3, 4,
  3, 10, 5, 2, 11, 26, 5, 10, 5, 4, 1, 10, 3, 18, 35, 2, 1, 2, 3, 4,
  1, 4, 13, 8, 1, 2, 1, 8, 7, 4, 1, 16, 5, 10, 1, 2, 5, 2, 5, 10,
  3, 40, 3, 10, 11, 6, 1, 2, 5, 14, 1, 4, 23, 8, 5, 2, 1, 10, 5, 16,
  1, 10, 7, 2, 5, 4, 5, 2, 13, 6, 1, 14, 7, 10, 19, 6, 1, 2, 17, 4,
  1, 6, 5, 2, 1, 6, 25, 10, 3, 16, 3, 4, 7, 2, 9, 16, 25, 8, 5, 16,
  3, 14, 3, 2, 1, 6, 1, 2, 7, 6, 1, 4, 3, 8, 5, 2, 5, 2, 3, 4,
  3, 4, 7, 18, 1, 14, 9, 8, 5, 4, 1, 4, 5, 2, 11, 2, 1, 10, 13, 10,
  1, 16, 3, 2, 5, 2, 11, 12, 7, 4, 1, 14, 17, 2, 19, 2, 1, 18, 13, 10,
  1, 20, 5, 8, 1, 2, 11, 2, 5, 10, 1, 6, 15, 20, 19, 2, 19, 2, 15, 20,
  1, 4, 5, 8, 1, 14, 15, 2, 17, 4, 9, 4, 7, 2, 5, 4, 5, 20, 3, 4,
  1, 4, 5, 2, 15, 8, 1, 2, 3, 10, 7, 4, 5, 2, 1, 4, 5, 2, 5, 6,
  3, 10, 25, 8, 11, 12, 1, 8, 5, 16, 7, 6, 3, 10, 5, 4, 5, 20, 5, 10,
  1, 10, 5, 18, 5, 8, 9, 2, 23, 14, 1, 4, 7, 8, 25, 4, 5, 2, 3, 10,
  13, 4, 13, 20, 15, 4, 5, 8, 3, 4, 7, 20, 7, 2, 5, 2, 11, 8, 13, 6,
  3, 4, 3, 12, 1, 2, 1, 20, 15, 4, 17, 4, 5, 20, 9, 4, 1, 18, 5, 16,
  1, 4, 13, 2, 11, 8, 1, 2, 47, 6, 3, 4, 3, 8, 11, 14, 5, 20, 5, 14,
  1, 4, 3, 2, 5, 2, 5, 2, 17, 4, 1, 6, 5, 12, 9, 2, 1, 8, 13, 4,
  1, 10, 5, 28, 1, 14, 5, 2, 3, 10, 7, 4, 5, 2, 9, 2, 11, 12, 5, 40,
  9, 6, 13, 2, 1, 8, 1, 12, 17, 4, 1, 10, 3, 10, 1, 2, 5, 2, 5, 14,
  7, 10, 3, 2, 5, 4, 31, 2, 13, 4, 1, 6, 25, 10, 11, 2, 1, 8, 17, 4,
  7]

theorem check : (List.range 500).all (fun i => isPrimeB ((i + 1) ^ 2 + (W.getD (i + 1) 0) ^ 2)) = true := by
  decide +kernel

end OMA.Aoeis_a240130Tab

open OMA.Aoeis_a240130Tab

theorem OMA.solution : OMA.R_oeis_a240130_R1.H1 := by
  intro p hp h500
  have h := List.all_eq_true.mp check (p - 1) (List.mem_range.mpr (by have := hp.two_le; omega))
  rw [show p - 1 + 1 = p by have := hp.two_le; omega] at h
  exact ⟨_, isPrimeB_sound _ h⟩
