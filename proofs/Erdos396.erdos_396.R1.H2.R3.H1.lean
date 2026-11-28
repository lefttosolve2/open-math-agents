import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3
import Mathlib

/-!
# Refined Kummer carry criterion for `Erdos396.erdos_396.R1.H2.R3.H1`

By Kummer's theorem (`Nat.factorization_choose'`), `(Nat.centralBinom n).factorization p` equals
the number of base-`p` carries over `1 ≤ j ≤ 2 * n`. Primes `p ≤ k` are bounded by the total
valuation sum, while primes `p > k` can divide at most one factor among `n, n - 1, …, n - k`.
-/

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma not_dvd_other_shift {n k p i j : ℕ} (hnk : k + 1 ≤ n) (hpk : k < p)
    (hi : i < k + 1) (hj : j < k + 1) (hne : i ≠ j) (hdiv : p ∣ n - i) :
    ¬ p ∣ n - j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hdiv
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : p ∣ j - i := ⟨a - b, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ i - j := ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3.H1 := by
  intro k n hkn hsmall hlarge
  have hle : k + 1 ≤ n := by omega
  rw [← Nat.factorization_le_iff_dvd (descFactorial_ne_zero_of_le hle)
    (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_descFactorial_eq_sum hle p]
    have hlhs : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) :=
      Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
    have hlog : Nat.log p (n + n) < 2 * n + 1 := by
      rw [← two_mul]
      exact (Nat.log_le_self p (2 * n)).trans_lt (Nat.lt_succ_self _)
    have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
      (b := 2 * n + 1) hp hlog
    have hset : (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
        (Finset.Ico 1 (2 * n + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      ext j
      simp only [Finset.mem_filter, two_mul]
    rw [hlhs, Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose, ← hset]
    by_cases hpk : p ≤ k
    · exact hsmall p hp hpk
    · have hkp : k < p := by omega
      by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
      · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · exact hlarge p hp hkp i₀ (by have := Finset.mem_range.mp hi₀; omega) hdiv₀
        · intro j hj hne
          rw [← Nat.factorization_def (n - j) hp]
          exact Nat.factorization_eq_zero_of_not_dvd
            (not_dvd_other_shift hle hkp (Finset.mem_range.mp hi₀) (Finset.mem_range.mp hj) hne.symm hdiv₀)
        · intro hnot
          exact absurd hi₀ hnot
      · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [← Nat.factorization_def (n - i) hp]
            exact Nat.factorization_eq_zero_of_not_dvd fun hd => hex ⟨i, hi, hd⟩
        rw [hzero]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
