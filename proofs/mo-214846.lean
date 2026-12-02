import OMAStatements.S_mo_214846
import Mathlib

open OMA.S_mo_214846

theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have key : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, Nat.gcd i j =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ i ∧ d ∣ j then Nat.totient d else 0 := by
    intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    rw [← Finset.sum_filter]
    conv_lhs => rw [← Nat.sum_totient (Nat.gcd i j)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos h1 (by omega)
      exact ⟨⟨hpos, (Nat.le_of_dvd (by omega) h1).trans hi.2⟩, h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
  unfold G
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => key i hi j hj))]
  have inner : ∀ i, (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
      (if d ∣ i ∧ d ∣ j then Nat.totient d else 0)) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ i then Nat.totient d * (n / d) else 0 := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs with h
    · simp only [h, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, hI, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul,
        mul_comm]
    · simp [h]
  simp only [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, hI, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul]
  ring
