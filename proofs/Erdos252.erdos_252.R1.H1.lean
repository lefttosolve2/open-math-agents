import OMAReductions.R_Erdos252_erdos_252_R1
import Mathlib

/-!
# Irrationality bridge for Erdős Problem 252 (`Erdos252.erdos_252.R1.H1`)

We prove that if for every `k ≥ 1` and `q ≥ 1` there exists `N ≥ q` such that the `N!`-scaled
factorial tail `∑' m, (N! * σ_k(N + 1 + m)) / (N + 1 + m)!` is not an integer, then
`erdos_252_sum k = ∑' n, σ_k(n) / n!` is irrational for every `k ≥ 1`.

1. Using `σ_k(n) ≤ n^(k + 1) ≤ (2^(k + 1))^n`, comparison with `Real.summable_pow_div_factorial`
   establishes summability of `fun n => (σ k n : ℝ) / (n ! : ℝ)`.
2. Assuming `erdos_252_sum k = (r : ℝ)` for `r : ℚ`, choose `N ≥ r.den`. Then `r.den ∣ N!` and
   `i! ∣ N!` for all `i ≤ N`, so both `N! * erdos_252_sum k` and the `N!`-scaled prefix
   `∑ i ∈ Finset.range (N + 1), N! * (σ k i / i!)` are integers. Their difference is the
   `N!`-scaled tail, contradicting non-integrality.
-/

open Erdos252
open scoped Nat ArithmeticFunction.sigma

private lemma sigma_le_pow_succ (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc
      ∑ d ∈ n.divisors, d ^ k ≤ ∑ _d ∈ n.divisors, n ^ k := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)) k
      _ = n.divisors.card * n ^ k := by simp
      _ ≤ n * n ^ k := by
        refine Nat.mul_le_mul_right (n ^ k) ?_
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
          rw [Finset.mem_Icc]
          have hdvd := Nat.dvd_of_mem_divisors hd
          exact ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      _ = n ^ (k + 1) := by rw [pow_succ']

private lemma summable_sigma_div_factorial (k : ℕ) :
    Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1)))
  have h1 : σ k n ≤ (2 ^ (k + 1)) ^ n := by
    calc
      σ k n ≤ n ^ (k + 1) := sigma_le_pow_succ k n
      _ ≤ (2 ^ n) ^ (k + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) (k + 1)
      _ = (2 ^ (k + 1)) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
  have h1' : (σ k n : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ n := by exact_mod_cast h1
  exact div_le_div_of_nonneg_right h1' (by positivity)

theorem OMA.solution : OMA.R_Erdos252_erdos_252_R1.H1 := by
  intro hcrit k hk
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hq_pos : 1 ≤ r.den := r.pos
  obtain ⟨N, hqN, htail⟩ := hcrit k hk r.den hq_pos
  have hsum : Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) :=
    summable_sigma_div_factorial k
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hmul : (N ! : ℝ) * erdos_252_sum k =
      (∑ i ∈ Finset.range (N + 1), (N ! : ℝ) * ((σ k i : ℝ) / (i ! : ℝ))) +
      ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) := by
    rw [erdos_252_sum, ← hsplit, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m => ?_
    rw [ArithmeticFunction.sigma_apply, add_comm m (N + 1)]
    push_cast
    ring
  have htotal_int : ∃ A : ℤ, (N ! : ℝ) * erdos_252_sum k = (A : ℝ) := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hq_pos hqN
    refine ⟨(c : ℤ) * r.num, ?_⟩
    rw [← hr, Rat.cast_def]
    have hq_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hc' : (N ! : ℝ) = (r.den : ℝ) * (c : ℝ) := by exact_mod_cast hc
    rw [hc']
    push_cast
    field_simp [hq_ne]
  have hprefix_int : ∃ B : ℤ,
      (∑ i ∈ Finset.range (N + 1), (N ! : ℝ) * ((σ k i : ℝ) / (i ! : ℝ))) = (B : ℝ) := by
    refine ⟨∑ i ∈ Finset.range (N + 1), ((N ! / i ! * σ k i : ℕ) : ℤ), ?_⟩
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Int.cast_natCast, Nat.cast_mul]
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdvd : i ! ∣ N ! := Nat.factorial_dvd_factorial hiN
    have hfac_ne : (i ! : ℝ) ≠ 0 := by positivity
    have hdiv : ((N ! / i ! : ℕ) : ℝ) * (i ! : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp [hfac_ne]
    rw [← hdiv]
    ring
  obtain ⟨A, hA⟩ := htotal_int
  obtain ⟨B, hB⟩ := hprefix_int
  have htail_eq :
      (∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ)) =
      ((A - B : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    linarith
  exact htail (A - B) htail_eq
