import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

namespace OMAE396Kum

theorem fac_eq_card (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

theorem carry_eq_sub (d n : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hdiv := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  split_ifs with hc
  · have hq : (2 * n) / d = 2 * (n / d) + 1 := by
      have hmul : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
      have heq : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by omega
      have hrem : 2 * (n % d) - d < d := by omega
      rw [heq, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, add_zero]
    omega
  · have hq : (2 * n) / d = 2 * (n / d) := by
      have hmul : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
      have heq : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by omega
      have hrem : 2 * (n % d) < d := by omega
      rw [heq, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, add_zero]
    omega

theorem fac_eq_sum (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [fac_eq_card p n hp, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (carry_eq_sub (p ^ j) n (pow_pos hp.pos j)).symm

theorem fac_le_ico (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  rw [fac_eq_card p n hp]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hIcc, hc⟩ := Finset.mem_filter.mp hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, ?_⟩, hc⟩
  have hlog : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
  omega

end OMAE396Kum

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1 :=
  fun p n hp => (OMAE396Kum.fac_eq_sum p n hp).ge
