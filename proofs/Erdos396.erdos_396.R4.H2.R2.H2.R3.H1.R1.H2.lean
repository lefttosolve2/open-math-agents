import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1
import Mathlib

open Finset

namespace OMAR4BlockAux

theorem digit_mod (p c m r : ℕ) (hp : 0 < p) (hr : r < m) :
    (c % p ^ m) / p ^ r % p = c / p ^ r % p := by
  have h : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem carries_ge (p n D : ℕ) (hp : p.Prime) :
    ((range D).filter (fun r => p ≤ 2 * (n / p ^ r % p))).card ≤ (Nat.centralBinom n).factorization p := by
  rw [kumB p n (max D (Nat.log p (2 * n)) + 1) hp (by omega)]
  refine card_le_card_of_injOn (fun r => r + 1) ?_ ?_
  · intro r hr
    rw [mem_coe, mem_filter, mem_range] at hr
    rw [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨Nat.le_add_left 1 r, Nat.succ_lt_succ (lt_of_lt_of_le hr.1 (le_max_left _ _))⟩, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    calc p ^ r * p = p * p ^ r := by ring
      _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr.2
      _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
      _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  · intro a _ b _ h
    simpa using h

theorem digit_top (p h s : ℕ) (hp : 1 < p) (hs : s < h) : (p ^ h - 1) / p ^ s % p = p - 1 := by
  have hp0 : 0 < p := by omega
  have e2 : p ^ h = p ^ s * p ^ (h - s) := by rw [← pow_add]; congr 1; omega
  have hA : p ≤ p ^ (h - s) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (h - s) := Nat.pow_le_pow_right hp0 (by omega)
  have hB : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp0
  have e3 : (p ^ h - 1) / p ^ s = p ^ (h - s) - 1 := by
    have lo : (p ^ (h - s) - 1) * p ^ s = p ^ h - p ^ s := by
      rw [Nat.sub_one_mul, e2, mul_comm]
    have hi : (p ^ (h - s) - 1 + 1) * p ^ s = p ^ h := by
      rw [Nat.sub_add_cancel (by omega), e2, mul_comm]
    have hph : 1 ≤ p ^ h := Nat.one_le_pow _ _ hp0
    apply Nat.div_eq_of_lt_le
    · rw [lo]; omega
    · rw [hi]; omega
  rw [e3]
  have e4 : p ^ (h - s) = p * p ^ (h - s - 1) := by rw [← pow_succ']; congr 1; omega
  have hC : 1 ≤ p ^ (h - s - 1) := Nat.one_le_pow _ _ hp0
  have e5 : p ^ (h - s) - 1 = (p - 1) + p * (p ^ (h - s - 1) - 1) := by
    rw [e4, Nat.mul_sub_one]
    have : p ≤ p * p ^ (h - s - 1) := Nat.le_mul_of_pos_right p hC
    omega
  rw [e5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end OMAR4BlockAux

open OMAR4BlockAux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H2 := by
  intro p h m j hp hh hm hnd hdig
  have hp1 := hp.one_lt
  have hp0 := hp.pos
  rw [← pow_mul] at hdig
  have hdigit : ∀ s < h, m / p ^ (h * j + s) % p = p - 1 := by
    intro s hs
    have e1 : m / p ^ (h * j + s) = m / p ^ (h * j) / p ^ s := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e1, ← digit_mod p (m / p ^ (h * j)) h s hp0 hs, hdig]
    exact digit_top p h s hp1 hs
  have hc : h ≤ (m.centralBinom).factorization p := by
    calc h = (Ico (h * j) (h * j + h)).card := by simp
      _ ≤ ((range (h * j + h)).filter (fun r => p ≤ 2 * (m / p ^ r % p))).card := by
          apply card_le_card
          intro r hr
          rw [mem_Ico] at hr
          rw [mem_filter, mem_range]
          refine ⟨hr.2, ?_⟩
          have := hdigit (r - h * j) (by omega)
          rw [show h * j + (r - h * j) = r by omega] at this
          rw [this]; omega
      _ ≤ _ := carries_ge p m (h * j + h) hp
  have hvm : m.factorization p < h := by
    by_contra hc'
    push_neg at hc'
    exact hnd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hc')
  intro hdiv
  have hg := Nat.gcd_dvd_left m m.centralBinom
  have hgpos : 0 < Nat.gcd m m.centralBinom := Nat.gcd_pos_of_pos_left _ hm
  have hq : m / Nat.gcd m m.centralBinom ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hg) hgpos).ne'
  have h1 : (m / Nat.gcd m m.centralBinom).factorization p =
      m.factorization p - (Nat.gcd m m.centralBinom).factorization p := by
    rw [Nat.factorization_div hg, Finsupp.tsub_apply]
  have hpm : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have hpc : p ^ m.factorization p ∣ m.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero m)).mpr (by omega)
  have h4 := (hp.pow_dvd_iff_le_factorization hgpos.ne').mp (Nat.dvd_gcd hpm hpc)
  have h3 := (hp.dvd_iff_one_le_factorization hq).mp hdiv
  omega
