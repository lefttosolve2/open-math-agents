import OMAReductions.R_oeis_a282318_R1

-- Step oeis-a282318.R1.H1: hypothesis H1 of reduction oeis-a282318.R1
-- Credit: @MMace31
-- H1 := ∀ n ≤ 300, 10 < n → ∃ p m, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧ n = p + m
-- For every 10 < n ≤ 300 some squarefree non-prime m ≤ 143 has n - m prime (checked numerically);
-- the kernel checks the witnesses with Bool tests, proved sound below.

namespace OMA.A282318H1

/-- Trial division by d, d+1, ... while d * d ≤ p, with fuel f. -/
def tdiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else tdiv p f (d + 1)

theorem tdiv_spec (p : ℕ) : ∀ f d, tdiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [tdiv] at h
  | succ f ih =>
    intro d h m hdm hm hdiv
    unfold tdiv at h
    split_ifs at h with h1 h2
    · exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul hdm hdm)) (not_lt.2 hm)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h m hlt hm hdiv

/-- Primality test: trial division up to the square root. -/
def primeB (p : ℕ) : Bool := 2 ≤ p && tdiv p p 2

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  rw [sq] at hsq
  exact tdiv_spec p p 2 h.2 p.minFac hq.two_le hsq (Nat.minFac_dvd p)

/-- No square of an integer d ≥ 2 divides m, and m > 0. -/
def sqfB (m : ℕ) : Bool :=
  0 < m && (List.range (m + 1)).all (fun d => d < 2 || m % (d * d) != 0)

theorem sqfB_spec {m : ℕ} (h : sqfB m = true) : Squarefree m := by
  simp only [sqfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  intro x hx
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · interval_cases x
    · rw [zero_mul, Nat.zero_dvd] at hx
      omega
    · exact isUnit_one
  · exfalso
    have hle : x * x ≤ m := Nat.le_of_dvd h.1 hx
    have hxm : x < m + 1 := by nlinarith
    rcases h.2 x hxm with h0 | h0
    · omega
    · exact h0 (Nat.mod_eq_zero_of_dvd hx)

/-- `m` is below 2 or has a divisor `2 ≤ d < m`. -/
def notPrimeB (m : ℕ) : Bool :=
  m < 2 || (List.range m).any (fun d => 2 ≤ d && m % d == 0)

theorem notPrimeB_spec {m : ℕ} (h : notPrimeB m = true) : ¬ m.Prime := by
  simp only [notPrimeB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  intro hp
  rcases h with h | ⟨d, hd, h2, h0⟩
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega

theorem witnesses : ∀ n, n < 301 → 10 < n →
    ∃ m, m < 144 ∧ m < n ∧ sqfB m = true ∧ notPrimeB m = true ∧ primeB (n - m) = true := by
  decide +kernel

end OMA.A282318H1

theorem OMA.solution : OMA.R_oeis_a282318_R1.H1 := by
  intro n hn h10
  obtain ⟨m, -, hmn, hs, hnp, hp⟩ := OMA.A282318H1.witnesses n (by omega) h10
  exact ⟨n - m, m, OMA.A282318H1.primeB_spec hp, OMA.A282318H1.sqfB_spec hs,
    OMA.A282318H1.notPrimeB_spec hnp, by omega⟩
