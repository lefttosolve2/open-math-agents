import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3

-- Reduction Gilbreath.gilbreath_conjecture.R3.H2.R1 of step Gilbreath.gilbreath_conjecture.R3.H2.
-- Credit: @scootermi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The prime-gap cap from the Riemann hypothesis and Dudek's theorem

The step asks that the `j`-th prime gap `p_{j+1} - p_j` (for `j ≥ 1`) is at most
`2 (⌊√q⌋ + 1)(⌊log₂ q⌋ + 1)`, where `q = p_{j+1}`.

Dudek (A. W. Dudek, "On the Riemann hypothesis and the difference between primes",
Int. J. Number Theory 11 (2015), Theorem 1.1) proved that, assuming the Riemann hypothesis,
every real `x ≥ 2` has a prime `p` with `x - (4/π)√x log x < p ≤ x`.

Take `x = q - 1 ≥ 3`. Dudek's prime `p` is below `q`, so it is at most the previous prime `p_j`.
Hence the gap is less than `1 + (4/π)√x log x`. Since `√x < ⌊√q⌋ + 1`,
`log x < (⌊log₂ q⌋ + 1) log 2`, and `4 log 2 < 3 < π`, this is less than
`1 + (⌊√q⌋ + 1)(⌊log₂ q⌋ + 1) ≤ 2 (⌊√q⌋ + 1)(⌊log₂ q⌋ + 1)`.

* `H1`: the Riemann hypothesis (Mathlib's `RiemannHypothesis`). It is not proved in Mathlib;
  a Lean proof is claimed in the external project lsernau/grh-lean.
* `H2`: Dudek's theorem, stated conditionally on the Riemann hypothesis.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1

/-- The Riemann hypothesis. -/
def H1 : Prop := RiemannHypothesis

/-- Dudek (2015, Thm 1.1): under RH, every `x ≥ 2` has a prime in `(x - (4/π)√x log x, x]`. -/
def H2 : Prop := RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R3.H2 := by
  intro h1 h2 j hj
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hdef1 : Gilbreath.d 1 j =
      Int.natAbs ((Gilbreath.d 0 (j + 1) : ℤ) - (Gilbreath.d 0 j : ℤ)) := rfl
  have hq0 : Gilbreath.d 0 (j + 1) = Nat.nth Nat.Prime (j + 1) := rfl
  have hP0 : Gilbreath.d 0 j = Nat.nth Nat.Prime j := rfl
  rw [hdef1, hq0, hP0]
  have hPq : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) := hsm (by omega)
  have hq3 : 3 < Nat.nth Nat.Prime (j + 1) := by
    rw [← Nat.nth_prime_one_eq_three]
    exact hsm (by omega)
  have hle : ∀ p : ℕ, p.Prime → p < Nat.nth Nat.Prime (j + 1) → p ≤ Nat.nth Nat.Prime j := by
    intro p hp hlt
    rw [← Nat.nth_count hp] at hlt ⊢
    have := hsm.lt_iff_lt.mp hlt
    exact hsm.monotone (by omega)
  generalize Nat.nth Nat.Prime (j + 1) = q at *
  generalize Nat.nth Nat.Prime j = P at *
  have habs : Int.natAbs ((q : ℤ) - (P : ℤ)) = q - P := by omega
  rw [habs]
  set s := Nat.sqrt q with hs_def
  set l := Nat.log 2 q with hl_def
  have hs : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
  have hl : q < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq3
  obtain ⟨p, hp, hp1, hp2⟩ := h2 h1 ((q : ℝ) - 1) (by linarith)
  have hpq : p < q := by
    have : (p : ℝ) < q := by linarith
    exact_mod_cast this
  have hpP := hle p hp hpq
  set x : ℝ := (q : ℝ) - 1 with hx
  have hA0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hA : Real.sqrt x ≤ (s : ℝ) + 1 := by
    have hsR : (q : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hs
    have h1' : x ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
    calc Real.sqrt x ≤ Real.sqrt (((s : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1'
      _ = (s : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hB0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hB : Real.log x ≤ ((l : ℝ) + 1) * Real.log 2 := by
    have e : ((l : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (l + 1)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [e]
    apply Real.log_le_log (by linarith)
    have : (q : ℝ) < (2 : ℝ) ^ (l + 1) := by exact_mod_cast hl
    linarith
  have hpi := Real.pi_gt_three
  have hl2 := Real.log_two_lt_d9
  have hAB : Real.sqrt x * Real.log x ≤ ((s : ℝ) + 1) * (((l : ℝ) + 1) * Real.log 2) :=
    mul_le_mul hA hB hB0 (by positivity)
  have hN : (0 : ℝ) ≤ ((s : ℝ) + 1) * ((l : ℝ) + 1) := by positivity
  have hc : 4 / Real.pi * Real.sqrt x * Real.log x ≤ ((s : ℝ) + 1) * ((l : ℝ) + 1) := by
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hN (show (0 : ℝ) ≤ Real.pi - 4 * Real.log 2 by linarith)]
  have hN1 : (1 : ℝ) ≤ ((s : ℝ) + 1) * ((l : ℝ) + 1) := by
    have h0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h0' : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  have hfin : ((q - P : ℕ) : ℝ) < ((2 * (s + 1) * (l + 1) : ℕ) : ℝ) := by
    have hPp : (p : ℝ) ≤ P := by exact_mod_cast hpP
    rw [Nat.cast_sub hPq.le]
    push_cast
    linarith
  exact (Nat.cast_lt.mp hfin).le

end OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1
