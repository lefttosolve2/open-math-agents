import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := by
  intro p n i v c hp hn hi hv
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def c.centralBinom hp, Nat.centralBinom_eq_two_mul_choose,
    two_mul, padicValNat_choose' (lt_add_one (Nat.log p (c + c)))]
  let Sc := (Ico 1 (Nat.log p (c + c) + 1)).filter fun j => p ^ j ≤ c % p ^ j + c % p ^ j
  let Sn := (Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
  let S0 : Finset ℕ := if p ≤ 2 * i then {1} else ∅
  let sh : ℕ ↪ ℕ := ⟨fun j => v + j, fun _ _ h => Nat.add_left_cancel h⟩
  have hS0_card : S0.card = if p ≤ 2 * i then 1 else 0 := by
    dsimp [S0]
    split_ifs <;> simp
  have hdisj : Disjoint (Sc.map sh) S0 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hk1
    have hj1 : 1 ≤ j := (mem_Ico.mp (mem_filter.mp hj).1).1
    dsimp [S0, sh] at hk2 ⊢
    split_ifs at hk2 with hpi
    · have hk1' : v + j = 1 := mem_singleton.mp hk2
      omega
    · exact notMem_empty _ hk2
  have hsub_map : Sc.map sh ⊆ Sn := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
    obtain ⟨hjIco, hjcarry⟩ := mem_filter.mp hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hjIco).1
    dsimp [sh, Sn]
    have hipv : i < p ^ v := lt_of_lt_of_le hi (by simpa using Nat.pow_le_pow_right hp.pos hv)
    have hrem_lt : c % p ^ j < p ^ j := Nat.mod_lt c (pow_pos hp.pos j)
    have hlow_lt : (c % p ^ j) * p ^ v + i < p ^ (v + j) := by
      calc
        (c % p ^ j) * p ^ v + i < (c % p ^ j) * p ^ v + p ^ v := Nat.add_lt_add_left hipv _
        _ = (c % p ^ j + 1) * p ^ v := by ring
        _ ≤ p ^ j * p ^ v := Nat.mul_le_mul_right _ hrem_lt
        _ = p ^ (v + j) := by rw [pow_add, mul_comm]
    have hn_decomp : n = ((c % p ^ j) * p ^ v + i) + p ^ (v + j) * (c / p ^ j) := by
      have hc_div := (Nat.div_add_mod c (p ^ j)).symm
      calc
        n = c * p ^ v + i := hn
        _ = (p ^ j * (c / p ^ j) + c % p ^ j) * p ^ v + i := by rw [← hc_div]
        _ = ((c % p ^ j) * p ^ v + i) + (p ^ v * p ^ j) * (c / p ^ j) := by ring
        _ = ((c % p ^ j) * p ^ v + i) + p ^ (v + j) * (c / p ^ j) := by rw [pow_add]
    have hn_mod : n % p ^ (v + j) = (c % p ^ j) * p ^ v + i := by
      rw [hn_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
    have hcarry_n : p ^ (v + j) ≤ 2 * (n % p ^ (v + j)) := by
      rw [hn_mod]
      calc
        p ^ (v + j) = (p ^ j) * p ^ v := by rw [pow_add, mul_comm]
        _ ≤ (c % p ^ j + c % p ^ j) * p ^ v := Nat.mul_le_mul_right _ hjcarry
        _ ≤ 2 * ((c % p ^ j) * p ^ v + i) := by nlinarith
    have h2n_ge : p ^ (v + j) ≤ 2 * n :=
      hcarry_n.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ (v + j))))
    have hlog_ge : v + j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n_ge
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨show 1 ≤ v + j by omega, hlog_ge⟩, hcarry_n⟩
  have hsub_0 : S0 ⊆ Sn := by
    intro k hk
    dsimp [S0] at hk
    split_ifs at hk with hpi
    · rw [mem_singleton.mp hk]
      dsimp [Sn]
      have hv1 : v = (v - 1) + 1 := by omega
      have hn1 : n = i + p * (c * p ^ (v - 1)) := by
        conv_lhs => rw [hn, hv1, pow_add, pow_one]
        ring
      have hmod1 : n % p = i := by
        rw [hn1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have hc1 : p ^ 1 ≤ 2 * (n % p ^ 1) := by rw [pow_one, hmod1]; exact hpi
      have h2n1 : p ^ 1 ≤ 2 * n := hc1.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ 1)))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_log_of_pow_le hp.one_lt h2n1⟩, hc1⟩
    · exact (notMem_empty _ hk).elim
  calc
    Sc.card + (if p ≤ 2 * i then 1 else 0)
        = (Sc.map sh).card + S0.card := by rw [card_map, hS0_card]
    _ = (Sc.map sh ∪ S0).card := (card_union_of_disjoint hdisj).symm
    _ ≤ Sn.card := card_le_card (union_subset hsub_map hsub_0)

