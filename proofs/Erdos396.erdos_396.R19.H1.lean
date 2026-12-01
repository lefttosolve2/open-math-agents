import OMAReductions.R_Erdos396_erdos_396_R19

open Finset

private theorem telescope (m n : ℕ) (hm : m ≤ n) :
    n.descFactorial m * n.centralBinom =
      2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (n - m).centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ (n - (m + 1))
    rw [show n - (m + 1) + 1 = n - m by omega,
      show 2 * (n - (m + 1)) + 1 = 2 * (n - m) - 1 by omega] at h
    rw [Nat.descFactorial_succ, mul_assoc, ih (by omega), Finset.prod_range_succ, pow_succ]
    linear_combination (norm := ring_nf)
      (2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1))) * h

private theorem coprime_transition (k n p : ℕ) (hkn : k < n) (hp : p.Prime)
    (hlarge : 2 * k + 2 < p) (hd : p ∣ n.descFactorial (k + 1)) :
    Nat.Coprime p (2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) := by
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hj' := Finset.mem_range.mp hj
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).pow_right _
  · apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hdi
    have hd2 : p ∣ 2 * (n - j) := dvd_mul_of_dvd_right hdj 2
    rcases le_total (2 * (n - j)) (2 * (n - i) - 1) with hl | hl
    · have hdif := Nat.dvd_sub hdi hd2
      have := Nat.le_of_dvd (by omega) hdif
      omega
    · have hdif := Nat.dvd_sub hd2 hdi
      have := Nat.le_of_dvd (by omega) hdif
      omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R19.H1 :=
  ⟨telescope, coprime_transition⟩
