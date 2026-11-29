import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H2
-- Credit: @drdedge

/-!
If `p` is prime and `p ^ a ∣ n + 1`, then for `n = 0` we have `a = 0`, while for `0 < n`
the low `a` base-`p` digits of `n` are all `p - 1`, giving at least `a` carries in `n + n`
and hence `a ≤ (Nat.centralBinom n).factorization p` by Kummer's theorem.
-/

namespace OMA396R2H2R2H2

open Finset

lemma pow_dvd_succ_carries {p n L : ℕ} (hp : p.Prime) (_hn : 0 < n) (hdvd : p ^ L ∣ n + 1) :
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
    obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm
      · exact hpos
    have hpj_ge2 : 2 ≤ p ^ j :=
      hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
    have hdecomp : n = (p ^ j - 1) + p ^ j * (m - 1) := by
      have hmul : p ^ j * m = p ^ j * (m - 1) + p ^ j := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
      rw [hmod]
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, ?_⟩, hcarry⟩
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
  calc
    L = (Icc 1 L).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_le_card hsub

lemma carries_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      (Nat.centralBinom n).factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hI, hc⟩ := mem_filter.mp hj
  obtain ⟨hj1, hjlog⟩ := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, Nat.lt_succ_of_le hjlog⟩, by omega⟩

end OMA396R2H2R2H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro p a n hp hdvd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.zero_le _
    · exfalso
      exact hp.not_dvd_one ((dvd_pow_self p (by omega : a ≠ 0)).trans hdvd)
  · exact (OMA396R2H2R2H2.pow_dvd_succ_carries hp hn hdvd).trans
      (OMA396R2H2R2H2.carries_le_centralBinom hp)
