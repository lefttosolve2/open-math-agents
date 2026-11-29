import OMAReductions.R_oeis_a072341_R1

namespace A072341Finite
open OMA.S_oeis_a072341
open scoped BigOperators

private theorem sigma_prime_power_eq_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

private theorem sigma_factorization {n : ℕ} (hn : n ≠ 0) :
    sigma n = ∏ p ∈ n.primeFactors, sigma (p ^ n.factorization p) := by
  rw [sigma, Nat.sum_divisors hn]
  exact Finset.prod_congr rfl fun p hp =>
    (sigma_prime_power_eq_sum (Nat.prime_of_mem_primeFactors hp) _).symm

private def primePowerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p * primePowerSum p e + 1

private theorem primePowerSum_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primePowerSum p e = sigma (p ^ e) := by
  rw [sigma_prime_power_eq_sum hp]
  induction e with
  | zero => simp [primePowerSum]
  | succ e ih =>
    rw [primePowerSum, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero]

private def primeTrial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem primeTrial_eq_true {p : ℕ} : primeTrial p = true ↔ p.Prime := by
  rw [primeTrial, Nat.prime_def_le_sqrt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro _
  simp only [List.mem_range'_1, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h d hd2 hd
    exact h d ⟨hd2, by omega⟩
  · rintro h d ⟨hd2, hd⟩
    exact h d hd2 (by omega)

private def witnessTrial (n q : ℕ) : Bool :=
  (List.range' 1 (min n 18)).any (fun k => primeTrial (k * q + 1))

private theorem witnessTrial_sound {n q : ℕ} (h : witnessTrial n q = true) :
    ∃ k ≤ n, Nat.Prime (k * q + 1) := by
  obtain ⟨k, hk, hp⟩ := List.any_eq_true.mp h
  have hkn := (List.mem_range'_1.mp hk).2
  have hmin := min_le_left n 18
  exact ⟨k, by omega, primeTrial_eq_true.mp hp⟩

private def sigmaComputed (n : ℕ) : ℕ :=
  let primes := n.primeFactorsList
  (primes.dedup.map (fun p => primePowerSum p (primes.count p))).prod

private theorem sigmaComputed_eq {n : ℕ} (hn : n ≠ 0) : sigmaComputed n = sigma n := by
  rw [sigmaComputed]
  have hset : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, List.mem_dedup, Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [← List.prod_toFinset _ (List.nodup_dedup _), hset, sigma_factorization hn]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.primeFactorsList_count_eq]
  exact primePowerSum_eq (Nat.prime_of_mem_primeFactors hp) _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem small_witnesses :
    (List.range' 1 512).all (fun n => witnessTrial n (sigmaComputed n)) = true := by
  decide +kernel

theorem verified_through_512 {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 512) :
    ∃ k ≤ n, Nat.Prime (k * sigma n + 1) := by
  have hmem : n ∈ List.range' 1 512 := List.mem_range'_1.mpr ⟨hn, by omega⟩
  have hcert := List.all_eq_true.mp small_witnesses n hmem
  rw [sigmaComputed_eq (by omega : n ≠ 0)] at hcert
  exact witnessTrial_sound hcert

end A072341Finite

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  intro n hn hpos
  exact A072341Finite.verified_through_512 hpos (by omega)
