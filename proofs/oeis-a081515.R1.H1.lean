import OMAReductions.R_oeis_a081515_R1
-- Step oeis-a081515.R1.H1: hypothesis H1 of reduction oeis-a081515.R1
-- Credit: @ehsanmok
-- For 2 <= n <= 70, q is the first prime at or above T = n (n + 1) / 2, and every m in [T, q) has a prime
-- factor r <= n with m + r < T + n + 1; all checked by trial division and decide +kernel.

namespace OMA.Aoeis_a081515Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 60 (enough for every number below 60 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 60 2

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
  have hnd := noDiv_sound p 60 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- First prime at or above `n (n + 1) / 2` for `n = i + 2` (index `i`). -/
def W : List ℕ := [3, 7, 11, 17, 23, 29, 37, 47, 59, 67, 79, 97, 107, 127, 137, 157, 173, 191, 211, 233, 257, 277, 307, 331, 353, 379, 409, 439, 467, 499, 541, 563, 599, 631, 673, 709, 743, 787, 821, 863, 907, 947, 991, 1039, 1087, 1129, 1181, 1229, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1831, 1901, 1973, 2017, 2081, 2153, 2213, 2281, 2347, 2417, 2503]

def good (n q : ℕ) : Bool :=
  isPrimeB q && Nat.ble (n * (n + 1) / 2) q &&
    (List.range (q - n * (n + 1) / 2)).all fun j =>
      (List.range (n + 1)).any fun r =>
        isPrimeB r && Nat.beq ((n * (n + 1) / 2 + j) % r) 0 &&
          Nat.blt (n * (n + 1) / 2 + j + r) (n * (n + 1) / 2 + n + 1)

theorem check : (List.range 69).all (fun i => good (i + 2) (W.getD i 0)) = true := by
  decide +kernel

end OMA.Aoeis_a081515Tab

open OMA.Aoeis_a081515Tab

theorem OMA.solution : OMA.R_oeis_a081515_R1.H1 := by
  intro n h2 h70
  have h := List.all_eq_true.mp check (n - 2) (List.mem_range.mpr (by omega))
  rw [show n - 2 + 2 = n by omega] at h
  simp only [good, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hq, hT⟩, hall⟩ := h
  refine ⟨_, isPrimeB_sound _ hq, hT, fun m hm1 hm2 => ?_⟩
  have h' := hall (m - n * (n + 1) / 2) (by omega)
  rw [show n * (n + 1) / 2 + (m - n * (n + 1) / 2) = m by omega] at h'
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h'
  obtain ⟨r, hr, ⟨hrp, hrm⟩, hlt⟩ := h'
  exact ⟨r, isPrimeB_sound _ hrp, Nat.dvd_of_mod_eq_zero hrm, by omega, hlt⟩
