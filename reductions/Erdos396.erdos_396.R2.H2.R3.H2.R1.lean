import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R1 of Erdos396.erdos_396.R2.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396, higher-scale quotient jumps read off the cofactor

Let `p` be a prime dividing `n - i` with `2 i < p`, and let `m = (n - i) / p` be the cofactor,
so that `n = p m + i` and `2 n = p (2 m) + 2 i` with both last digits `i` and `2 i` below `p`.
Then dividing by `p ^ (j + 1)` only sees the cofactor: `n / p ^ (j + 1) = m / p ^ j` and
`(2 n) / p ^ (j + 1) = (2 m) / p ^ j`. So a Legendre quotient jump of `n` at a scale `j ≥ 2`
is exactly a quotient jump of the cofactor `m` at the scale `j - 1 ≥ 1`. A jump at scale
`j ≥ 2` also forces `p ^ 2 ≤ 2 n`, because then `(2 n) / p ^ j ≥ 1`.

* `H1` (a lemma on base-`p` quotients, proved): for a prime `p`, `2 i < p`, `i ≤ n` and
  `p ∣ n - i`, some `j ≥ 2` has `2 * (n / p ^ j) < (2 * n) / p ^ j` iff some `j ≥ 1` has
  `2 * (m / p ^ j) < (2 * m) / p ^ j` with `m = (n - i) / p`.
* `H2` (the open core, an equivalent form): the step, with the condition at the primes
  `p > B ≥ 2 k + 2` dividing some `n - i` stated as a quotient jump of the cofactor
  `(n - i) / p`; the condition `p ^ 2 ≤ 2 n` is dropped because the jump implies it. Since
  every such prime satisfies `2 i ≤ 2 k < p`, given `H1` this `H2` is equivalent to the step,
  not stronger. Whether such large sets `G` exist for every `k` is open: it is the arithmetic
  core of Erdős 396.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

/-- Higher-scale quotient jumps at a prime with a small last digit are jumps of the cofactor. -/
def H1 : Prop :=
  ∀ p i n : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →
    ((∃ j : ℕ, 2 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j) ↔
      ∃ j : ℕ, 1 ≤ j ∧ 2 * (((n - i) / p) / p ^ j) < (2 * ((n - i) / p)) / p ^ j)

/-- The step with the quotient-jump condition stated on the cofactor `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧
            2 * (((M * (t + 1) - 1 - i) / p) / p ^ j) <
              (2 * ((M * (t + 1) - 1 - i) / p)) / p ^ j

theorem e396pf_sq_le_of_jump (n p j : ℕ) (hp : 2 ≤ p) (hj : 2 ≤ j)
    (h : 2 * (n / p ^ j) < (2 * n) / p ^ j) : p ^ 2 ≤ 2 * n := by
  have hpos : 0 < (2 * n) / p ^ j := by omega
  have h1 : p ^ j ≤ 2 * n := by
    rcases Nat.eq_zero_or_pos (2 * n) with h0 | h0
    · rw [h0, Nat.zero_div] at hpos; omega
    · exact (Nat.div_pos_iff.mp hpos).2
  exact le_trans (Nat.pow_le_pow_right (by omega) hj) h1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hB⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsm => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hB M hM hsm
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  have hjump := hG t ht p hp hBp i hik hdvd
  have hi : 2 * i < p := by omega
  have hin : i ≤ M * (t + 1) - 1 := by
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  obtain ⟨j, hj, hj2⟩ := (h1 p i (M * (t + 1) - 1) hp hi hin hdvd).2 hjump
  exact ⟨e396pf_sq_le_of_jump _ p j hp.two_le hj hj2, j, hj, hj2⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
