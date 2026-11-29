import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p L i hp hin hiL hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0; simp at hiL
  have hvp_lt : padicValNat p (n - i) < L := by
    by_contra hge
    rw [not_lt] at hge
    have h1 : p ^ L ∣ n - i := (padicValNat_dvd_iff_le (by omega)).mpr hge
    have h2 : (n - i) + (i + 1) = n + 1 := by omega
    have h3 : p ^ L ∣ i + 1 := (Nat.dvd_add_right h1).mp (h2.symm ▸ hdvd)
    have h4 := Nat.le_of_dvd (by omega) h3
    omega
  have hsub : Finset.Ico 1 (L + 1) ⊆
      (Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlog_ge : L - 1 ≤ Nat.log p n := by
      have hpL1 : p ^ (L - 1) ≤ n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hmul : p ^ L = p * p ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        have hpL1_pos : 1 ≤ p ^ (L - 1) := Nat.one_le_pow _ _ hp.pos
        nlinarith
      exact Nat.le_log_of_pow_le hp.one_lt hpL1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ L)).trans hdvd
    obtain ⟨q, hq⟩ := hjdvd
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; omega
    have hpj : p ^ j = p ^ (j - 1) * p := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hpj1_pos : 0 < p ^ (j - 1) := pow_pos hp.pos _
    have hn_eq : n = (p ^ (j - 1) - 1) + p ^ (j - 1) * (p * q - 1) := by
      have h1 : p ^ j * q = p ^ (j - 1) * (p * q) := by rw [hpj]; ring
      have h2 : p ^ (j - 1) * (p * q) = p ^ (j - 1) + p ^ (j - 1) * (p * q - 1) := by
        have hpq1 : 1 ≤ p * q := by nlinarith [hp.two_le]
        conv_lhs => rw [show p * q = 1 + (p * q - 1) by omega]
        rw [mul_add, mul_one]
      omega
    have hdiv : n / p ^ (j - 1) = p * q - 1 := by
      rw [hn_eq, Nat.add_mul_div_left _ _ hpj1_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (p * q - 1) % p = p - 1 := by
      have h1 : p * q - 1 = (p - 1) + p * (q - 1) := by
        have : p * q = p + p * (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by omega]
          rw [mul_add, mul_one]
        have := hp.two_le
        omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
    rw [hdiv, hmod]
    have := hp.two_le
    omega
  have hcard : L ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter
      (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card := by
    calc L = (Finset.Ico 1 (L + 1)).card := by rw [Nat.card_Ico]; omega
      _ ≤ _ := Finset.card_le_card hsub
  omega
