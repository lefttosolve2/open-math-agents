import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3
import Mathlib

theorem aux_carry (q n : ℕ) (hq : 0 < q) : (2 * n) / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have h1 := Nat.div_add_mod n q
  have h2 : n % q < q := Nat.mod_lt _ hq
  set a := n / q
  set r := n % q
  have e : 2 * n = q * (2 * a) + 2 * r := by rw [← h1]; ring
  have : (2 * n) / q = 2 * a + (2 * r) / q := by
    rw [e, Nat.mul_add_div hq]
  rw [this]
  split_ifs with h
  · have : (2 * r) / q = 1 := by
      apply le_antisymm
      · have : 2 * r < 2 * q := by omega
        have := Nat.div_lt_of_lt_mul (m := 2*r) (n := q) (k := 2) (by linarith)
        omega
      · exact (Nat.le_div_iff_mul_le hq).2 (by omega)
    omega
  · have : (2 * r) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem sol_carry (n p L : ℕ) (hp : p.Prime) (hn : 0 < n) (hd : p ^ L ∣ n + 1) :
    L ≤ ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have hp2 := hp.two_le
  have hLq : L < p ^ L := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp2 L)
  have hle : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hd
  have hL : L ≤ 2 * n := by omega
  have key : ∀ j ∈ Finset.Ico 1 (L + 1), (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hq : 0 < p ^ j := pow_pos hp.pos j
    rw [aux_carry (p ^ j) n hq]
    have h1 : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
    have h2 : 2 ≤ p ^ j := hp2.trans (Nat.le_self_pow (by omega) p)
    have h3 : n % p ^ j < p ^ j := Nat.mod_lt _ hq
    have h4 : n % p ^ j = p ^ j - 1 := by
      by_contra hne
      have h5 : n % p ^ j + 1 < p ^ j := by omega
      have e1 : (n + 1) % p ^ j = n % p ^ j + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have e2 := Nat.mod_eq_zero_of_dvd h1
      rw [e1] at e2
      exact absurd e2 (Nat.succ_ne_zero _)
    generalize p ^ j = q at *
    rw [if_pos (by rw [h4]; omega)]
  calc L = ∑ j ∈ Finset.Ico 1 (L + 1), 1 := by simp
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_congr rfl (fun j hj => (key j hj).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H2 := fun n p L hp hn hd => sol_carry n p L hp hn hd
