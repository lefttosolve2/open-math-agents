import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H1: Kummer lower bound for the valuation of C(2n, n).

namespace Erdos396Kummer

/-- Kummer: the p-adic valuation of C(2n, n) is the number of carries of n + n in base p. -/
theorem carries_eq {p n : ℕ} (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * n = n + n from two_mul n,
    Nat.factorization_choose' hp (Nat.lt_succ_of_le (Nat.log_le_self p (n + n)))]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [two_mul]

theorem descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : Nat.descFactorial n m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

theorem factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (Nat.descFactorial n m).factorization p =
      ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

theorem sum_factorization_eq_padic {n m p : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.range m, (n - i).factorization p =
      ∑ i ∈ Finset.range m, padicValNat p (n - i) :=
  Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp

theorem not_dvd_other_shift {n k p i j : ℕ} (hpk : k < p)
    (hi : i < k + 1) (hj : j < k + 1) (hne : i ≠ j) (hin : i < n) (hjn : j < n)
    (hdiv : p ∣ n - i) : ¬ p ∣ n - j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hdiv
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : p ∣ j - i := ⟨a - b, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ i - j := ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
    omega

end Erdos396Kummer

open Erdos396Kummer in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  rw [carries_eq hp]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  have hlog := Nat.log_le_self p (2 * n)
  exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
