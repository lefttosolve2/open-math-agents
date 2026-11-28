import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R1 of Erdos396.erdos_396.R2.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 396, digit sieve step: large primes read off the cofactor

The step asks, for each prime `p > B` dividing a factor `n - i` (with `n = M (t + 1) - 1` and
`i ≤ k`), for a base-`p` digit of `n` that is at least `p / 2`.

If moreover `p > 2k`, then `n = p m + i` with `m = (n - i) / p` and `2 i < p`. The last base-`p`
digit of `n` is `i`, which is below `p / 2`, and digit `r + 1` of `n` is digit `r` of `m`, since
`n / p ^ (r + 1) = m / p ^ r`. So the digit condition on `n` is the same condition on the
cofactor `m` alone.

* `H1` (a lemma on base-`p` digits, proved separately): for `2 i < p`, `i ≤ n` and `p ∣ n - i`,
  some base-`p` digit of `n` is at least `p / 2` iff some base-`p` digit of `(n - i) / p` is.
* `H2` (the open core, an equivalent form): the step, with the original condition kept at the
  primes `B < p ≤ 2k` and the condition at the primes `p > 2k` stated on the cofactor
  `(n - i) / p`. Given `H1` the two forms are equivalent, so `H2` is not stronger than the step.
  Whether such large sets `G` exist for every `k` is open: it is the arithmetic core of
  Erdős 396.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1

/-- A small last digit does not count: the large digits of `n` are those of the cofactor. -/
def H1 : Prop :=
  ∀ p i n : ℕ, 2 * i < p → i ≤ n → p ∣ n - i →
    ((∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) ↔
      (∃ r : ℕ, p ≤ 2 * ((((n - i) / p) / p ^ r) % p)))

/-- The step with the digit condition at the primes `p > 2k` stated on the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * k → ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) ∧
        (2 * k < p → ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, hM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hMs
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hd => ?_⟩
  obtain ⟨hsmall, hlarge⟩ := hG t ht p hp hBp i hik hd
  rcases le_or_gt p (2 * k) with hpk | hpk
  · exact hsmall hpk
  · have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    exact (h1 p i (M * (t + 1) - 1) (by omega) (by omega) hd).mpr (hlarge hpk)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
