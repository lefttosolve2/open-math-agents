import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro p n hp
  have h1 : ∀ j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)),
      1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    have hrem : p ^ j ≤ 2 * (n % p ^ j) := (Finset.mem_filter.mp hj).2
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have hdiv := Nat.div_add_mod n (p ^ j)
    have hge : p ^ j * (2 * (n / p ^ j) + 1) ≤ 2 * n := by nlinarith
    have hq : 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j :=
      (Nat.le_div_iff_mul_le hpj).mpr (by rw [mul_comm]; exact hge)
    omega
  calc ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card
      = ∑ _j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)), 1 := by simp
    _ ≤ ∑ j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)),
          ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum h1
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
