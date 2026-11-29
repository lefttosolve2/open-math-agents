import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

/-!
# Decompose the sixth-cyclotomic layers by width, 3-adic depth, and per-layer yield

The product `layers` runs over all prime factors `q` of `n` and all indices
`j < v₃(v_q(n))`, multiplying the sixth-cyclotomic factors `x^2 - x + 1` where
`x = (q ^ ordCompl[3](v_q(n))) ^ (3 ^ j)`. A prime `q` only contributes
nontrivial factors when `3 ∣ v_q(n)`.

We split the bound on simple prime factors `p ≠ 3` dividing `layers` into three
orthogonal bounds:
- `H1` (width): at most `A` prime factors `q` of `n` have `3 ∣ v_q(n)`.
- `H2` (3-adic depth): for every prime factor `q` of `n`, `v₃(v_q(n)) ≤ D`.
- `H3` (per-layer yield): each individual sixth-cyclotomic factor `x^2 - x + 1`
  supplies at most `B` simple prime factors `p ≠ 3` of `n`.

Since every factor `x^2 - x + 1` is nonzero, any prime divisor of `layers`
divides at least one layer `(q, j)` with `3 ∣ v_q(n)` and `j < v₃(v_q(n))`.
Applying the union bound over active primes `q` and layers `j` yields the upper
bound `A * (D * B)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R1

/-- Uniformly bound the number of prime factors `q` of a unitary perfect number `n`
whose exponent `v_q(n)` is divisible by `3`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => 3 ∣ n.factorization q)).card ≤ A

/-- Uniformly bound the `3`-adic valuation `v₃(v_q(n))` of every prime exponent
of a unitary perfect number `n`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, (n.factorization q).factorization 3 ≤ D

/-- Uniformly bound the number of simple prime factors `p ≠ 3` of `n` supplied by
any single sixth-cyclotomic layer `x^2 - x + 1`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, ∀ j ∈ Finset.range ((n.factorization q).factorization 3),
      let x := (q ^ (ordCompl[3] (n.factorization q))) ^ (3 ^ j)
      ((x ^ 2 - x + 1).primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨A * (D * B), fun n hn => ?_⟩
  let active := n.primeFactors.filter (fun q => 3 ∣ n.factorization q)
  let layer : ℕ → ℕ → ℕ := fun q j =>
    let x := (q ^ (ordCompl[3] (n.factorization q))) ^ (3 ^ j)
    x ^ 2 - x + 1
  let layers := ∏ q ∈ n.primeFactors,
    ∏ j ∈ Finset.range ((n.factorization q).factorization 3), layer q j
  have hsub :
      layers.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3) ⊆
      active.biUnion (fun q =>
        (Finset.range ((n.factorization q).factorization 3)).biUnion (fun j =>
          (layer q j).primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpl, hp1, hp3⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpl
    have hdvd : p ∣ layers := Nat.dvd_of_mem_primeFactors hpl
    obtain ⟨q, hq, hdvd_q⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdvd
    obtain ⟨j, hj, hdvd_j⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdvd_q
    have hq_ne : n.factorization q ≠ 0 := by
      rw [Nat.mem_primeFactors] at hq
      exact Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr hq |> fun h =>
        Nat.support_factorization n ▸ h)
    have h3_pos : 1 ≤ (n.factorization q).factorization 3 := by
      have hjlt : j < (n.factorization q).factorization 3 := Finset.mem_range.mp hj
      omega
    have h3_dvd : 3 ∣ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hq_ne).mpr h3_pos
    have hq_act : q ∈ active := Finset.mem_filter.mpr ⟨hq, h3_dvd⟩
    have hlayer_ne : layer q j ≠ 0 := Nat.succ_ne_zero _
    have hp_layer : p ∈ (layer q j).primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd_j, hlayer_ne⟩, hp1, hp3⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq_act, Finset.mem_biUnion.mpr ⟨j, hj, hp_layer⟩⟩
  calc
    (layers.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)).card
        ≤ (active.biUnion (fun q =>
            (Finset.range ((n.factorization q).factorization 3)).biUnion (fun j =>
              (layer q j).primeFactors.filter
                (fun p => n.factorization p = 1 ∧ p ≠ 3)))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ q ∈ active,
          ((Finset.range ((n.factorization q).factorization 3)).biUnion (fun j =>
            (layer q j).primeFactors.filter
              (fun p => n.factorization p = 1 ∧ p ≠ 3))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ q ∈ active,
          ∑ j ∈ Finset.range ((n.factorization q).factorization 3),
            ((layer q j).primeFactors.filter
              (fun p => n.factorization p = 1 ∧ p ≠ 3)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ q ∈ active,
          ∑ _j ∈ Finset.range ((n.factorization q).factorization 3), B := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj => ?_
          exact hB n hn q (Finset.mem_filter.mp hq).1 j hj
    _ = ∑ q ∈ active, (n.factorization q).factorization 3 * B := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ _q ∈ active, D * B := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact Nat.mul_le_mul_right B (hD n hn q (Finset.mem_filter.mp hq).1)
    _ = active.card * (D * B) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ A * (D * B) :=
          Nat.mul_le_mul_right (D * B) (hA n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R1
