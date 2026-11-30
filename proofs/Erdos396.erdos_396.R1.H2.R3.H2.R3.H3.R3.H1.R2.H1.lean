import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R2.H1

Credit: @DPS0340
-/

namespace W17P_Erdos396_R1H2R3H2R3H3R3H1R2H1

open Finset
open scoped BigOperators

private lemma carry_indicator (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hpos : 0 < p ^ j := pow_pos hp j
  set d := p ^ j
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    conv_lhs => rw [hdiv]
    ring
  have hq : (2 * n) / d = 2 * (n / d) + (2 * (n % d)) / d := by
    rw [h2n, Nat.mul_add_div hpos]
  have hlt : n % d < d := Nat.mod_lt n hpos
  rw [hq]
  split_ifs with h
  · have : (2 * (n % d)) / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2.H1 := by
  intro p k n i hp hkp hik hkn hdvd
  set v := padicValNat p (n - i)
  have hni_ne : n - i ≠ 0 := by omega
  have hv_eq : v = (n - i).factorization p := (Nat.factorization_def (n - i) hp).symm
  have hv1 : 1 ≤ v := by
    rw [hv_eq]
    exact (hp.dvd_iff_one_le_factorization hni_ne).mp hdvd
  have hpv_dvd : p ^ v ∣ n - i := by
    rw [hv_eq]
    exact Nat.ordProj_dvd (n - i) p
  have hpv_le : p ^ v ≤ 2 * n := (Nat.le_of_dvd (by omega) hpv_dvd).trans (by omega)
  have hv_log : v ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpv_le
  have hsplit : Finset.Icc 1 (Nat.log p (2 * n)) =
      Finset.Icc 1 v ∪ Finset.Icc (v + 1) (Nat.log p (2 * n)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 v) (Finset.Icc (v + 1) (Nat.log p (2 * n))) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  have hmod_j : ∀ j, 1 ≤ j → j ≤ v → n % p ^ j = i := by
    intro j hj1 hjv
    have hd : p ^ j ∣ n - i := dvd_trans (Nat.pow_dvd_pow p hjv) hpv_dvd
    obtain ⟨m, hm⟩ := hd
    have hneq : n = i + p ^ j * m := by omega
    have hip : i < p ^ j := lt_of_lt_of_le (by omega : i < p) (Nat.le_self_pow (by omega) p)
    rw [hneq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have hsingle : ∑ j ∈ Finset.Icc 1 v, ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      (2 * n) / p ^ 1 - 2 * (n / p ^ 1) := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro j hj hj1
      obtain ⟨h1j, hjv⟩ := Finset.mem_Icc.mp hj
      rw [carry_indicator p n j hp.pos, hmod_j j h1j hjv]
      have h2p : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp.two_le
      have hp2j : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      have hlt : 2 * i < p ^ j := by omega
      simp [not_le.mpr hlt]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hv1⟩) hnot
  rw [hsingle, carry_indicator p n 1 hp.pos, hmod_j 1 le_rfl hv1, pow_one]
  split_ifs with h
  · exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  · exact (Nat.div_eq_of_lt (by omega)).symm

end W17P_Erdos396_R1H2R3H2R3H3R3H1R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2.H1 :=
  W17P_Erdos396_R1H2R3H2R3H3R3H1R2H1.sol
