import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
import Mathlib

namespace E396W46339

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

lemma not_dvd_other {n L p i j : ℕ} (hLn : L ≤ n) (hpL : L < p)
    (hi : i < L) (hj : j < L) (hne : i ≠ j) (hdiv : p ∣ n - i) :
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

end E396W46339

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H1 := by
  classical
  intro n L p hLn hp hpL hbound
  rw [E396W46339.factorization_descFactorial_eq_sum hLn p]
  by_cases hex : ∃ i ∈ Finset.range L, p ∣ n - i
  · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · exact hbound i₀ (Finset.mem_range.mp hi₀) hdiv₀
    · intro j hj hne
      exact Nat.factorization_eq_zero_of_not_dvd
        (E396W46339.not_dvd_other hLn hpL (Finset.mem_range.mp hi₀)
          (Finset.mem_range.mp hj) hne.symm hdiv₀)
    · intro hnot
      exact absurd hi₀ hnot
  · have h0 : ∑ i ∈ Finset.range L, (n - i).factorization p = 0 :=
      Finset.sum_eq_zero fun i hi =>
        Nat.factorization_eq_zero_of_not_dvd fun hd => hex ⟨i, hi, hd⟩
    rw [h0]
    exact Nat.zero_le _
