import OMAReductions.R_oeis_a099468_R1
-- Step oeis-a099468.R1.H1: hypothesis H1 of reduction oeis-a099468.R1
-- Credit: @ehsanmok
-- For every odd n <= 400 outside the listed terms an explicit k gives a prime m n k < 2 n, so n is not Good;
-- primality certified by trial division and decide +kernel.

open OMA.S_oeis_a099468

namespace OMA.Aoeis_a099468H1


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 30 (enough for every number below 30 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 30 2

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
  have hnd := noDiv_sound p 30 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Witness `k` for `n` (index `n`; 0 when unused). -/
def K : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, 3, 0, 2, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 5, 0, 3, 0, 6, 0, 2, 0, 3, 0, 0, 0, 8, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 5, 0, 4, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 2, 0, 3, 0, 0, 0, 8, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 5, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 4, 0, 4, 0, 2, 0, 4, 0, 0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 5, 0, 3, 0, 2, 0, 0, 0, 0, 0, 2, 0, 8, 0, 0, 0, 2, 0, 8, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 0, 4, 0, 2, 0, 5, 0, 0, 0, 3, 0, 5, 0, 3, 0, 3, 0, 2, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 8, 0, 4, 0, 3, 0, 2, 0, 4, 0, 0, 0, 2, 0, 3, 0, 0, 0, 5, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2, 0, 5, 0, 0, 0, 3, 0, 2, 0, 4, 0, 0, 0, 2, 0, 3, 0, 0, 0, 2, 0, 3, 0, 0, 0, 5, 0, 0, 0, 2, 0, 8, 0, 0, 0, 5, 0, 2, 0, 4, 0, 0, 0, 5, 0]

def ok (n : ℕ) : Bool :=
  n % 2 == 0 || decide (n ∈ terms) || (Nat.blt (m n (K.getD n 0)) (2 * n) && isPrimeB (m n (K.getD n 0)))

theorem check : (List.range 401).all ok = true := by
  decide +kernel

end OMA.Aoeis_a099468H1

open OMA.Aoeis_a099468H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n h400 hodd hgood
  have h := List.all_eq_true.mp check n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | ⟨hlt, hp⟩
  · exact absurd hodd (by rw [Nat.odd_iff]; omega)
  · exact h
  · exact absurd (isPrimeB_sound _ hp) (hgood _ hlt)
