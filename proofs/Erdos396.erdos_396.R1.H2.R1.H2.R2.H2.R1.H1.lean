import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

namespace E396W46055

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

lemma not_dvd_other_shift {n k p i j : ℕ} (hnk : k + 1 ≤ n) (hpk : k < p)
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

end E396W46055

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n p hn9 hp hp17 hn_cube hcarry
  by_cases hdvd : p ∣ n.descFactorial 9
  · have hc2 : p ^ 2 ≤ 2 * (n % p ^ 2) := hcarry hdvd
    have hlog : Nat.log p (n + n) < 2 * n + 1 := by
      rw [← two_mul]
      exact (Nat.log_le_self p (2 * n)).trans_lt (Nat.lt_succ_self _)
    have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1) hp hlog
    have h2_mem : 2 ∈ (Finset.Ico 1 (2 * n + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      rw [Finset.mem_filter, Finset.mem_Ico, ← two_mul]
      exact ⟨⟨by omega, by omega⟩, hc2⟩
    have hcb_ge1 : 1 ≤ n.centralBinom.factorization p := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
      exact Finset.card_pos.mpr ⟨2, h2_mem⟩
    rw [E396W46055.factorization_descFactorial_eq_sum hn9 p]
    by_cases hex : ∃ i ∈ Finset.range 9, p ∣ n - i
    · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · suffices hv1 : (n - i₀).factorization p ≤ 1 by omega
        by_contra hv_ge2
        have h2le : 2 ≤ (n - i₀).factorization p := by omega
        have hi₀_lt : i₀ < 9 := Finset.mem_range.mp hi₀
        have hpow2 : p ^ 2 ∣ n - i₀ :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr h2le
        obtain ⟨q, hq⟩ := hpow2
        have hp2_ge : 18 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hn_eq : n = i₀ + p ^ 2 * q := by omega
        have hmod : n % p ^ 2 = i₀ := by
          rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hc2
        omega
      · intro j hj hne
        exact Nat.factorization_eq_zero_of_not_dvd
          (E396W46055.not_dvd_other_shift hn9 (by omega)
            (Finset.mem_range.mp hi₀) (Finset.mem_range.mp hj) hne.symm hdiv₀)
      · intro hnot
        exact absurd hi₀ hnot
    · have h0 : ∑ i ∈ Finset.range 9, (n - i).factorization p = 0 :=
        Finset.sum_eq_zero fun i hi =>
          Nat.factorization_eq_zero_of_not_dvd fun hd => hex ⟨i, hi, hd⟩
      rw [h0]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _
