import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R1
import Mathlib

open Finset

namespace OMAR10Lev2Aux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem mod_le (m i p j : ℕ) (hp : 0 < p) (hpm : p ∣ m) (hi : i < p) (hj : 1 ≤ j) :
    m % p ^ j ≤ (m + i) % p ^ j := by
  have hpj : 0 < p ^ j := pow_pos hp j
  have hd : p ∣ m % p ^ j := (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr hpm
  obtain ⟨q, hq⟩ := hd
  have hlt : m % p ^ j < p ^ j := Nat.mod_lt _ hpj
  have hpow : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  have hq2 : q + 1 ≤ p ^ (j - 1) := by
    rw [hq, hpow] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have h3 : m % p ^ j + i < p ^ j := by
    rw [hq, hpow]
    have := Nat.mul_le_mul_left p hq2
    rw [mul_add, mul_one] at this
    omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i) (lt_of_lt_of_le hi (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp hj)), Nat.mod_eq_of_lt h3]
  omega

end OMAR10Lev2Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R1.H2 := by
  intro m i p hp hpm hi
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hlog : Nat.log p (2 * m) ≤ Nat.log p (2 * (m + i)) := Nat.log_mono_right (by omega)
  rw [OMAR10Lev2Aux.kumB p m (Nat.log p (2 * (m + i)) + 1) hp (by omega)]
  apply card_le_card_of_injOn (fun j => j)
  · intro j hj
    rw [mem_coe, mem_filter, mem_Ico] at hj
    rw [mem_coe, mem_filter, mem_Icc]
    obtain ⟨⟨hj1, _⟩, hjc⟩ := hj
    have hle := OMAR10Lev2Aux.mod_le m i p j hp0 hpm hi hj1
    have hj2 : 2 ≤ j := by
      by_contra h
      have hj1' : j = 1 := by omega
      subst hj1'
      rw [pow_one, Nat.mod_eq_zero_of_dvd hpm] at hjc
      omega
    have hjp : j < p ^ j := Nat.lt_pow_self hp1
    have hm : m % p ^ j ≤ m := Nat.mod_le _ _
    show (2 ≤ j ∧ j ≤ 2 * (m + i)) ∧ p ^ j ≤ 2 * ((m + i) % p ^ j)
    refine ⟨⟨hj2, by omega⟩, by omega⟩
  · intro a _ b _ h
    exact h
