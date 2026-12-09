import OMAReductions.R_Erdos699_erdos_699_R3

/-!
# Reduction `R1` of `Erdos699.erdos_699.R3.H2` (`4 i < j ≤ n / 2`)

For `i ≥ 8000` and `n ≤ 10 * i`, `E699N3.nagura10` produces a prime `q ∈ (n - i, n]`, and
`E699B3.window` proves `q ∣ gcd (n.choose i) (n.choose j)` with `q ≥ i` for every
`i < j ≤ n / 2`. This reduces `Erdos699.erdos_699.R3.H2` to:
* `H1`: `i < 8000`;
* `H2`: `8000 ≤ i` and `10 * i < n`.

Credit: @kili1 (building on `@goldjoshua81-dev`'s `R3`).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1

/-- Finite-`i` range `i < 8000` for `4 * i < j ≤ n / 2`. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < 8000 → 4 * i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- Tail range `8000 ≤ i` and `10 * i < n` for `4 * i < j ≤ n / 2`. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 8000 ≤ i → 4 * i < j → j ≤ n / 2 → 10 * i < n →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3.H2 := by
  intro h1 h2 n i j hi h4j hjn
  by_cases hi8 : i < 8000
  · exact h1 n i j hi hi8 h4j hjn
  · have hi8' : 8000 ≤ i := by omega
    by_cases hn10 : n ≤ 10 * i
    · obtain ⟨q, hq, hxq, hq10⟩ := E699N3.nagura10
        (by simpa only [div_one] using E699N3.LB_L1)
        (by simpa only [div_one] using E699N3.UB_U1) (n - i) (by omega)
      exact E699B3.window hi (by omega) hjn hq (by omega) (by omega)
    · exact h2 n i j hi8' h4j hjn (by omega)

end OMA.R_Erdos699_erdos_699_R3_H2_R1
