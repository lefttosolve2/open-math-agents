import OMAReductions.R_Erdos1203_erdos_1203_R1

namespace OMA.R_Erdos1203_erdos_1203_R1_H2_R1

/-- A finite incidence bound. If the union of the families of t-subsets
exceeds the sum of the uniform binomial bounds, some row exceeds b. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (A : ℕ → Finset ℕ) (b t : ℕ),
    I.card * b.choose t < (I.biUnion fun i => (A i).powersetCard t).card →
    ∃ i ∈ I, b < (A i).card

/-- A lower bound for a factorial moment of large prime divisors.
In a block where the binary logarithm is between 2^r and 2^(r+1),
count distinct t-element prime sets occurring together in a shifted term.
Primes larger than the block endpoint cannot occur in two different terms.
The order t may be chosen to detect rare clusters. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ r t : ℕ, 1 ≤ t ∧
      let B : ℕ := 2 ^ (2 ^ (r + 1))
      let I := Finset.Ico (max 3 (2 ^ (2 ^ r))) B
      let b := C * 2 ^ (r + 1) / (r + 1)
      I.card * Nat.choose b t <
        (I.biUnion fun k =>
          ((n + k).primeFactors.filter fun p => B < p).powersetCard t).card

theorem main : H1 → H2 → OMA.R_Erdos1203_erdos_1203_R1.H2 := by
  intro count moments M
  obtain ⟨N, hN⟩ := moments M
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨r, t, _, h⟩ := hN n hn
  let B : ℕ := 2 ^ (2 ^ (r + 1))
  let I : Finset ℕ := Finset.Ico (max 3 (2 ^ (2 ^ r))) B
  let A := fun k : ℕ => (n + k).primeFactors.filter fun p => B < p
  obtain ⟨k, hk, hw⟩ := count I A (M * 2 ^ (r + 1) / (r + 1)) t h
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hk3, low⟩ := max_le_iff.mp lo
  refine ⟨k, hk3, ?_⟩
  have hu : Nat.log 2 k < 2 ^ (r + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hi
  have hl : 2 ^ r ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) low
  have hr : r ≤ Nat.log 2 (Nat.log 2 k) := Nat.le_log_of_pow_le (by decide) hl
  have hc : (A k).card ≤ (n + k).primeFactors.card := Finset.card_filter_le _ _
  exact (Nat.mul_le_mul_left M hu.le).trans
    (((Nat.div_lt_iff_lt_mul (by omega : 0 < r + 1)).mp hw).le.trans
      (Nat.mul_le_mul hc (Nat.succ_le_succ hr)))

end OMA.R_Erdos1203_erdos_1203_R1_H2_R1
