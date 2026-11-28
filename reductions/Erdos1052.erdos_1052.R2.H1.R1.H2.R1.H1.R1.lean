import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1
-- Credit: @builtfirst-ops

/-!
# Count times size split of the pure core-sink product

Let `W` be the pure core-sink donors: simple odd primes `p` with `1 < ordCompl[2] (p + 1)` and
`ordCompl[2] (p + 1) ∣ c`. The target `gcd(c, prod_{p in W} ordCompl[2] (p + 1))` is at most the
product itself, hence at most `U ^ B` once
- `H1`: the number of pure core-sink donors is uniformly bounded by `B`, and
- `H2`: every pure core-sink odd part `ordCompl[2] (p + 1)` is uniformly bounded by `U`.
The two statements are independent: `H1` is a counting statement about the donor set (the
2-adic budget gives only `W.card ≤ v2(n) + 1`), while `H2` bounds individual shifts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Uniform bound on the number of pure core-sink donors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)).card ≤ B

/-- Uniform bound on the odd part of the shift of each pure core-sink donor. -/
def H2 : Prop :=
  ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1) ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨B, hB⟩ := h1
  obtain ⟨U, hU⟩ := h2
  refine ⟨max 1 U ^ B, fun n hn => ?_⟩
  intro S R c hS hR ha
  have hcard := hB n hn hS hR ha
  have hsize := hU n hn hS hR ha
  have hpos : 0 < ∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
      ordCompl[2] (p + 1) :=
    Finset.prod_pos fun p hp => by
      have := (Finset.mem_filter.mp hp).2.1
      omega
  calc Nat.gcd c (∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1))
      ≤ ∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1) := Nat.gcd_le_right _ hpos
    _ ≤ ∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        max 1 U :=
      Finset.prod_le_prod' fun p hp => le_max_of_le_right (hsize p hp)
    _ = max 1 U ^ (S.filter
          (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)).card :=
      Finset.prod_const _
    _ ≤ max 1 U ^ B := Nat.pow_le_pow_right (by omega) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1
