import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib

-- Credit: @prbuckley, retry of PR 63291 (dogaozden) after the parent reduction merged

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro p a n hp hn hdiv
  by_cases ha0 : a = 0
  · subst ha0
    exact Nat.zero_le _
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hpn : 0 < 2 * n := by omega
  have hpow : p ^ a ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdiv
  have hle2n : n + 1 ≤ 2 * n := by omega
  have ha_log : a ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp.one_lt (hpow.trans hle2n)
  have hsub :
      Finset.Icc 1 a ⊆
        (Finset.Icc 1 (Nat.log p (2 * n))).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hja : j ≤ a := (Finset.mem_Icc.mp hj).2
    have hjlog : j ≤ Nat.log p (2 * n) := le_trans hja ha_log
    have hpj_div : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hja).trans hdiv
    have hjpow_pos : 0 < p ^ j := Nat.pow_pos hp.pos
    have hj_pos : 0 < j := lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hj1
    have h1lt : 1 < p ^ j := Nat.one_lt_pow hj_pos.ne' hp.one_lt
    have hmod0 : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hpj_div
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hadd : (n % p ^ j + 1) % p ^ j = 0 := by
        have : 1 % p ^ j = 1 := Nat.mod_eq_of_lt h1lt
        simpa [Nat.add_mod, this] using hmod0
      have hle : n % p ^ j + 1 ≤ p ^ j :=
        Nat.succ_le_of_lt (Nat.mod_lt n hjpow_pos)
      have hne0 : n % p ^ j + 1 ≠ 0 := Nat.succ_ne_zero _
      have : n % p ^ j + 1 = p ^ j := by
        have hx : (n % p ^ j + 1) % p ^ j = 0 := hadd
        have hdiv' : p ^ j ∣ n % p ^ j + 1 := Nat.dvd_of_mod_eq_zero hx
        have hle' : n % p ^ j + 1 ≤ p ^ j := hle
        rcases Nat.le_antisymm hle' (Nat.le_of_dvd (Nat.succ_pos _) hdiv') with h
        · exact h
      omega
    have hineq : p ^ j ≤ 2 * (n % p ^ j) := by
      rw [hmod]
      have : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow hj_pos.ne' p)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjlog⟩, hineq⟩
  have hcard : a ≤ (Finset.Icc 1 a).card := by
    rw [Nat.card_Icc]
    omega
  exact hcard.trans (Finset.card_le_card hsub)
