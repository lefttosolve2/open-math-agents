import OMAReductions.R_oeis_a055078_R1
-- Step oeis-a055078.R1.H1: hypothesis H1 of reduction oeis-a055078.R1
-- Credit: @ehsanmok
-- Explicit lists of at most four primes p >= 5 with sum of (p^2 - 1)/24 equal to n, for every n <= 300;
-- primality certified by trial division and decide +kernel.

namespace OMA.Aoeis_a055078Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 20 (enough for every number below 20 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 20 2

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
  have hnd := noDiv_sound p 20 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Witness list for `n` (index `n`). -/
def W : List (List ℕ) := [
  [], [5], [7], [5, 7], [7, 7], [11], [5, 11], [13], [5, 13], [7, 13],
  [11, 11], [5, 11, 11], [17], [5, 17], [7, 17], [19], [5, 19], [7, 19], [5, 7, 19], [13, 17],
  [11, 19], [5, 11, 19], [23], [5, 23], [7, 23], [5, 7, 23], [7, 7, 23], [11, 23], [5, 11, 23], [13, 23],
  [19, 19], [5, 19, 19], [7, 19, 19], [5, 7, 19, 19], [17, 23], [29], [5, 29], [7, 29], [5, 7, 29], [7, 7, 29],
  [31], [5, 31], [7, 31], [5, 7, 31], [23, 23], [11, 31], [5, 11, 31], [13, 31], [5, 13, 31], [7, 13, 31],
  [19, 29], [5, 19, 29], [17, 31], [5, 17, 31], [7, 17, 31], [19, 31], [5, 19, 31], [37], [5, 37], [7, 37],
  [5, 7, 37], [7, 7, 37], [11, 37], [5, 11, 37], [13, 37], [5, 13, 37], [7, 13, 37], [11, 11, 37], [5, 11, 11, 37], [17, 37],
  [41], [5, 41], [7, 41], [5, 7, 41], [7, 7, 41], [11, 41], [5, 11, 41], [43], [5, 43], [7, 43],
  [31, 31], [5, 31, 31], [11, 43], [5, 11, 43], [13, 43], [19, 41], [5, 19, 41], [7, 19, 41], [5, 7, 19, 41], [17, 43],
  [5, 17, 43], [7, 17, 43], [47], [5, 47], [7, 47], [5, 7, 47], [7, 7, 47], [11, 47], [5, 11, 47], [13, 47],
  [5, 13, 47], [7, 13, 47], [11, 11, 47], [5, 11, 11, 47], [17, 47], [29, 41], [5, 29, 41], [19, 47], [5, 19, 47], [7, 19, 47],
  [31, 41], [5, 31, 41], [29, 43], [5, 29, 43], [23, 47], [5, 23, 47], [7, 23, 47], [53], [5, 53], [7, 53],
  [5, 7, 53], [7, 7, 53], [11, 53], [5, 11, 53], [13, 53], [5, 13, 53], [7, 13, 53], [29, 47], [5, 29, 47], [17, 53],
  [5, 17, 53], [7, 17, 53], [19, 53], [5, 19, 53], [37, 43], [5, 37, 43], [7, 37, 43], [11, 19, 53], [5, 11, 19, 53], [23, 53],
  [41, 41], [5, 41, 41], [7, 41, 41], [5, 7, 41, 41], [11, 23, 53], [59], [5, 59], [7, 59], [5, 7, 59], [37, 47],
  [11, 59], [5, 11, 59], [13, 59], [5, 13, 59], [43, 43], [61], [5, 61], [7, 61], [5, 7, 61], [7, 7, 61],
  [11, 61], [5, 11, 61], [13, 61], [5, 13, 61], [7, 13, 61], [11, 11, 61], [17, 43, 43], [17, 61], [5, 17, 61], [43, 47],
  [19, 61], [5, 19, 61], [7, 19, 61], [5, 7, 19, 61], [37, 53], [5, 37, 53], [7, 37, 53], [23, 61], [5, 23, 61], [7, 23, 61],
  [29, 59], [5, 29, 59], [7, 29, 59], [5, 7, 29, 59], [47, 47], [31, 59], [5, 31, 59], [67], [5, 67], [7, 67],
  [29, 61], [5, 29, 61], [11, 67], [5, 11, 67], [13, 67], [31, 61], [5, 31, 61], [7, 31, 61], [5, 7, 31, 61], [17, 67],
  [5, 17, 67], [7, 17, 67], [19, 67], [5, 19, 67], [7, 19, 67], [19, 29, 61], [13, 17, 67], [11, 19, 67], [5, 11, 19, 67], [23, 67],
  [71], [5, 71], [7, 71], [5, 7, 71], [7, 7, 71], [11, 71], [5, 11, 71], [13, 71], [5, 13, 71], [7, 13, 71],
  [11, 11, 71], [17, 23, 67], [73], [5, 73], [7, 73], [19, 71], [5, 19, 71], [11, 73], [5, 11, 73], [13, 73],
  [5, 13, 73], [7, 13, 73], [23, 71], [5, 23, 71], [17, 73], [5, 17, 73], [7, 17, 73], [19, 73], [5, 19, 73], [7, 19, 73],
  [19, 19, 71], [13, 17, 73], [11, 19, 73], [5, 11, 19, 73], [23, 73], [29, 71], [5, 29, 71], [47, 61], [5, 47, 61], [7, 47, 61],
  [31, 71], [5, 31, 71], [7, 31, 71], [5, 7, 31, 71], [13, 47, 61], [11, 31, 71], [17, 23, 73], [29, 73], [5, 29, 73], [7, 29, 73],
  [79], [5, 79], [7, 79], [5, 7, 79], [43, 67], [11, 79], [5, 11, 79], [13, 79], [5, 13, 79], [7, 13, 79],
  [11, 11, 79], [13, 43, 67], [17, 79], [5, 17, 79], [7, 17, 79], [19, 79], [5, 19, 79], [7, 19, 79], [5, 7, 19, 79], [37, 73],
  [41, 71], [5, 41, 71], [23, 79], [5, 23, 79], [7, 23, 79], [11, 41, 71], [13, 37, 73], [83], [5, 83], [7, 83],
  [59, 59], [5, 59, 59], [11, 83], [5, 11, 83], [13, 83], [29, 79], [5, 29, 79], [7, 29, 79], [5, 7, 29, 79], [17, 83],
  [31, 79]]

def good (n : ℕ) (l : List ℕ) : Bool :=
  Nat.ble l.length 4 && l.all (fun p => isPrimeB p && Nat.ble 5 p) &&
    Nat.beq (l.map (fun p => (p ^ 2 - 1) / 24)).sum n

theorem check : (List.range 301).all (fun n => good n (W.getD n [])) = true := by
  decide +kernel

end OMA.Aoeis_a055078Tab

open OMA.Aoeis_a055078Tab

theorem OMA.solution : OMA.R_oeis_a055078_R1.H1 := by
  intro n hn
  have h := List.all_eq_true.mp check n (List.mem_range.mpr (by omega))
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hall⟩, hs⟩ := h
  refine ⟨_, hl, fun p hp => ?_, hs⟩
  obtain ⟨h1, h2⟩ := hall p hp
  exact ⟨isPrimeB_sound _ h1, h2⟩
