import OMAReductions.R_Erdos1052_erdos_1052_R7

/-!
# Erdős 1052: Subbarao–Warren 2-adic valuation floor (`v_2(n) ≥ 6`) for `ω(n) ≥ 5`

We decompose `Erdos1052.erdos_1052.R7.H2` (finiteness of unitary perfect numbers with at least
five distinct prime factors) by proving the classical Subbarao–Warren (1966) eliminations for
`v_2(n) ≤ 3`, `v_2(n) = 4`, and `v_2(n) = 5` in the `ω(n) ≥ 5` regime:

1. `H1`: every unitary perfect number with `5 ≤ ω(n)` satisfies `4 ≤ padicValNat 2 n`
   (the 2-adic valuation balance forces `3 ≤ v_2(n)`, and `v_2(n) = 3` forces `9 ∣ n` with
   three other odd primes, giving product at most `(10/9)(6/5)(8/7)(12/11) = 128/77 < 16/9`).
2. `H2`: no unitary perfect number with `5 ≤ ω(n)` has `padicValNat 2 n = 4`
   (`17 ∣ n` and the 2-adic count `∑ v_2(1 + p^e) = 5` force product `< 32/17`).
3. `H3`: no unitary perfect number with `5 ≤ ω(n)` has `padicValNat 2 n = 5`
   (`33 = 3 * 11 ∣ n` and `∑ v_2(1 + p^e) = 6` force product `< 64/33`).
4. `H4`: finiteness in the remaining core `5 ≤ ω(n) ∧ 6 ≤ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1

/-- Subbarao–Warren `v_2(n) ≤ 3` elimination for unitary perfect numbers with `ω(n) ≥ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n

/-- Subbarao–Warren `v_2(n) = 4` elimination for unitary perfect numbers with `ω(n) ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → padicValNat 2 n ≠ 4

/-- Subbarao–Warren `v_2(n) = 5` elimination for unitary perfect numbers with `ω(n) ≥ 5`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → padicValNat 2 n ≠ 5

/-- Remaining open core: unitary perfect numbers with `5 ≤ ω(n)` and `6 ≤ padicValNat 2 n`. -/
def H4 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 6 ≤ padicValNat 2 n}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R7.H2 := by
  intro h1 h2 h3 h4
  refine h4.subset ?_
  intro n ⟨hn, hcard⟩
  have hge4 := h1 n hn hcard
  have hne4 := h2 n hn hcard
  have hne5 := h3 n hn hcard
  exact ⟨hn, hcard, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1
