import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2
import Mathlib

open Finset

private lemma high_digit_le_mod {n p r : ℕ} (hp : 0 < p) :
    ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
  let q := n / p ^ r
  have hpr : 0 < p ^ r := pow_pos hp r
  have hlt1 : n % p ^ r < p ^ r := Nat.mod_lt n hpr
  have hlt2 : q % p < p := Nat.mod_lt q hp
  have hlow_lt : (q % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
    calc
      (q % p) * p ^ r + n % p ^ r < (q % p) * p ^ r + p ^ r := Nat.add_lt_add_left hlt1 _
      _ = (q % p + 1) * p ^ r := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt2
      _ = p ^ (r + 1) := by rw [pow_succ']
  have hdecomp : n = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by
    have hn1 := (Nat.div_add_mod n (p ^ r)).symm
    have hq1 := (Nat.div_add_mod q p).symm
    calc
      n = p ^ r * q + n % p ^ r := hn1
      _ = p ^ r * (p * (q / p) + q % p) + n % p ^ r := by rw [← hq1]
      _ = ((q % p) * p ^ r + n % p ^ r) + (p * p ^ r) * (q / p) := by ring
      _ = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by rw [pow_succ']
  have hmod : n % p ^ (r + 1) = (q % p) * p ^ r + n % p ^ r := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
  rw [hmod]
  exact Nat.le_add_right _ _

private lemma carry_dvd_centralBinom (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← pow_one p,
    padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne',
    padicValNat_choose' (lt_add_one (Nat.log p (n + n)))]
  refine Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩, by omega⟩⟩
  have hle : j ≤ Nat.log p (n + n) :=
    Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2.H2 := by
  intro n p r hp hdig
  apply carry_dvd_centralBinom n p (r + 1) hp (Nat.succ_pos r)
  have hmul := high_digit_le_mod (n := n) (r := r) hp.pos
  calc
    p ^ (r + 1) = p * p ^ r := pow_succ' p r
    _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right _ hdig
    _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
    _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmul
