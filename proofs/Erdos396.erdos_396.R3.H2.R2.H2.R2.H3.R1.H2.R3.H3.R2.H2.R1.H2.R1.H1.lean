import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1
import Mathlib

namespace Erdos396KummerCountH1

theorem mod_of_dvd (n p j : ℕ) (hp : 0 < p) (h : p ^ j ∣ n + 1) : n % p ^ j = p ^ j - 1 := by
  obtain ⟨c, hc⟩ := h
  have hpj : 0 < p ^ j := pow_pos hp j
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      omega
    · exact h0
  have hsplit : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega]
    ring
  have hn : n = (p ^ j - 1) + p ^ j * (c - 1) := by omega
  rw [hn, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

end Erdos396KummerCountH1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1.H1
  intro p k n hp hpk hkn hdiv i hi
  set E := ((2 * (k + 1)).factorial).factorization p with hE
  set v := (i + 1).factorization p with hv
  have hF0 : (2 * (k + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hvE : v ≤ E := (hp.pow_dvd_iff_le_factorization hF0).mp
    ((Nat.ordProj_dvd (i + 1) p).trans (Nat.dvd_factorial (by omega) (by omega)))
  have hE1 : 1 ≤ E := by
    have h1 : p ^ 1 ∣ (2 * (k + 1)).factorial := by
      rw [pow_one]
      exact Nat.dvd_factorial hp.pos hpk
    exact (hp.pow_dvd_iff_le_factorization hF0).mp h1
  have hPow : p ^ (E * (k + 1)) ∣ n + 1 := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ p) (k + 1)).trans hdiv
  have hv1 : v + 1 ≤ E * (k + 1) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hi0 : i = 0 := by omega
      have hv0 : v = 0 := by
        rw [hv, hi0]
        simp
      rw [hk0, zero_add, mul_one]
      omega
    · have h2 : E * 2 ≤ E * (k + 1) := Nat.mul_le_mul_left E (by omega)
      omega
  have hstep1 : (n - i).factorization p ≤ v := by
    by_contra hcon
    push_neg at hcon
    have hni : n - i ≠ 0 := by omega
    have h3 : p ^ (v + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization hni).mpr hcon
    have hpm : p ^ (v + 1) ∣ n + 1 := (pow_dvd_pow p hv1).trans hPow
    have h4 : p ^ (v + 1) ∣ (n + 1) - (n - i) := Nat.dvd_sub hpm h3
    have h5 : (n + 1) - (n - i) = i + 1 := by omega
    rw [h5] at h4
    have h6 := (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).mp h4
    omega
  have hvi : v < i + 1 :=
    lt_of_lt_of_le v.lt_two_pow_self ((Nat.pow_le_pow_left hp.two_le v).trans
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (i + 1) p)))
  have hstep2 : v ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    have hsub : Finset.Icc 1 v ⊆
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ E * (k + 1))).trans hPow
      rw [Erdos396KummerCountH1.mod_of_dvd n p j hp.pos hjd]
      have h2 : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      omega
    have hc := Finset.card_le_card hsub
    simpa using hc
  exact le_trans hstep1 hstep2
