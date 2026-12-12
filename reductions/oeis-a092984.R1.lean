import OMAStatements.S_oeis_a092984

-- Reduction oeis-a092984.R1 of A092984: a(n) = the least k >= 1 such that n! + k is squarefree.
-- Credit: @perturbedmuffin
-- The Wilson-reflection step (H1) follows @tch1001 (desk notes #1435843, #1435947).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a092984_R1

open OMA.S_oeis_a092984

/-- Wilson reflection (provable): if `p = n + r + 1` is prime, Wilson's theorem gives
`n! * r! ≡ (-1) ^ (r + 1) (mod p)`, so `p ∣ n! + k` would force `k * r! ≡ (-1) ^ r (mod p)`.
For `2 ≤ k` and `k * r! + 1 < p` this is impossible: no prime just above `n` divides `n! + k`. -/
def H1 : Prop :=
  ∀ p n r k : ℕ, p.Prime → n + r + 1 = p → 2 ≤ k → k * r.factorial + 1 < p →
    ¬ p ∣ n.factorial + k

/-- Bounded squarefree offsets avoiding large prime squares (the open core): for some window
`K` and all large `n`, a squarefree `k` with `2 ≤ k ≤ K` has no prime `p > n + K` with
`p ^ 2 ∣ n! + k`. (Primes `p ≤ n` cannot divide `n! + k` twice when `k` is squarefree and `n`
is large, and primes in `(n, n + K]` do not divide it at all by `H1`; both cases are handled in
`main`.) -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ n, N ≤ n → ∃ k, 2 ≤ k ∧ k ≤ K ∧ Squarefree k ∧
    ∀ p : ℕ, p.Prime → n + K < p → ¬ p ^ 2 ∣ n.factorial + k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092984.main := by
  rintro h1 ⟨K, N, hN⟩
  -- beyond the threshold, `n! + k` is squarefree for the `k` supplied by `H2`
  have hbig : ∀ n, N + 2 * K + K * K.factorial + 1 ≤ n → a n ≤ K := by
    intro n hn
    obtain ⟨k, hk2, hkK, hksq, hlarge⟩ := hN n (by omega)
    have hsq : Squarefree (n.factorial + k) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      by_cases hpn : p ≤ n
      · -- small primes: `p ∣ n!`, so `p ∣ k ≤ K`, so `2 p ≤ n`, `p * p ∣ n!` and `p * p ∣ k`
        have hpf : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
        have hpk : p ∣ k := (Nat.dvd_add_right hpf).mp ((dvd_mul_right p p).trans hdvd)
        have hpK : p ≤ K := (Nat.le_of_dvd (by omega) hpk).trans hkK
        have hpp : p * p ∣ n.factorial :=
          (Nat.mul_dvd_mul (Nat.dvd_factorial hp.pos le_rfl) (Nat.dvd_factorial hp.pos le_rfl)).trans
            ((Nat.factorial_mul_factorial_dvd_factorial_add p p).trans
              (Nat.factorial_dvd_factorial (by omega)))
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hksq p ((Nat.dvd_add_right hpp).mp hdvd)))
      · by_cases hpK : p ≤ n + K
        · -- primes just above `n`: Wilson reflection
          obtain ⟨r, hr⟩ : ∃ r, n + r + 1 = p := ⟨p - n - 1, by omega⟩
          have hkr : k * r.factorial ≤ K * K.factorial :=
            Nat.mul_le_mul hkK (Nat.factorial_le (by omega))
          exact h1 p n r k hp hr hk2 (by omega) ((dvd_mul_right p p).trans hdvd)
        · -- large primes: the open core
          exact hlarge p hp (by omega) (by rw [sq]; exact hdvd)
    have hak : a n ≤ k := Nat.sInf_le ⟨by omega, hsq⟩
    exact hak.trans hkK
  -- the finitely many earlier values are bounded by their maximum
  refine ⟨K + (Finset.range (N + 2 * K + K * K.factorial + 1)).sup a + 1, fun n => ?_⟩
  by_cases hn : N + 2 * K + K * K.factorial + 1 ≤ n
  · have := hbig n hn
    omega
  · have : a n ≤ (Finset.range (N + 2 * K + K * K.factorial + 1)).sup a :=
      Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    omega

end OMA.R_oeis_a092984_R1
