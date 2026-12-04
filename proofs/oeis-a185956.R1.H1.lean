import OMAReductions.R_oeis_a185956_R1

-- Step oeis-a185956.R1.H1: hypothesis H1 of reduction oeis-a185956.R1
-- Credit: @green-notes

theorem OMA.solution : OMA.R_oeis_a185956_R1.H1 := by
  intro B Q h2 hQ
  set P := Q.prod with hP_def
  have hP_pos : 0 < P := List.prod_pos (fun s hs => (hQ s hs).pos)
  have h2P : 2 ≤ P := Nat.le_of_dvd hP_pos (List.dvd_prod h2)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 2 P + 1)
  have hq2 : 2 < q := by omega
  have hq_not_dvd : ¬ q ∣ P := fun hd => absurd (Nat.le_of_dvd hP_pos hd) (by omega)
  have hcop_qP : (q ^ 2).Coprime P := (hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd).pow_left 2
  have hq2_ge : 2 < q ^ 2 := by nlinarith
  obtain ⟨a, ha_q, ha_P⟩ := Nat.chineseRemainder hcop_qP (q ^ 2 - 2) (P - 1)
  have ha_q_cop : a.Coprime (q ^ 2) := by
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.symm (hq_prime.coprime_iff_not_dvd.mpr fun hd => ?_))
    have hmod : a ≡ q ^ 2 - 2 [MOD q] := ha_q.of_dvd (dvd_pow_self q (by decide))
    have hd_sub : q ∣ q ^ 2 - 2 :=
      Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hd)
    have hq_dvd_2 : q ∣ 2 :=
      (Nat.dvd_add_right hd_sub).mp (by rw [Nat.sub_add_cancel hq2_ge.le]; exact dvd_pow_self q (by decide))
    exact absurd (Nat.le_of_dvd (by decide) hq_dvd_2) (by omega)
  have ha_P_cop : a.Coprime P := by
    by_contra hnc
    set g := a.gcd P
    have hg1 : g ≠ 1 := hnc
    have hr_prime : g.minFac.Prime := Nat.minFac_prime hg1
    have hrg : g.minFac ∣ g := Nat.minFac_dvd g
    have hra : g.minFac ∣ a := hrg.trans (Nat.gcd_dvd_left a P)
    have hrP : g.minFac ∣ P := hrg.trans (Nat.gcd_dvd_right a P)
    have hmod : a ≡ P - 1 [MOD g.minFac] := ha_P.of_dvd hrP
    have hr_sub : g.minFac ∣ P - 1 :=
      Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hra)
    have hr1 : g.minFac ∣ 1 :=
      (Nat.dvd_add_right hr_sub).mp (by rw [Nat.sub_add_cancel hP_pos]; exact hrP)
    exact hr_prime.not_dvd_one hr1
  have hcop : a.Coprime (q ^ 2 * P) := ha_q_cop.mul_right ha_P_cop
  have hM_ne : q ^ 2 * P ≠ 0 := Nat.mul_ne_zero (by positivity) hP_pos.ne'
  obtain ⟨x, hx_gt, hx_prime, hx_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B (q ^ 2)) hM_ne hcop
  refine ⟨x, by omega, hx_prime, ?_, ?_⟩
  · have hx_q : x ≡ q ^ 2 - 2 [MOD q ^ 2] := (hx_mod.of_dvd (dvd_mul_right _ _)).trans ha_q
    have hx2_q : x + 2 ≡ q ^ 2 [MOD q ^ 2] := by
      simpa [Nat.sub_add_cancel hq2_ge.le] using hx_q.add_right 2
    have hq2_dvd : q ^ 2 ∣ x + 2 := Nat.dvd_of_mod_eq_zero (by rw [hx2_q]; simp)
    have hq_dvd : q ∣ x + 2 := (dvd_pow_self q (by decide)).trans hq2_dvd
    intro hxp
    rcases hxp.eq_one_or_self_of_dvd q hq_dvd with h1 | hself
    · omega
    · have hqx : q ^ 2 < x := lt_of_le_of_lt (le_max_right B (q ^ 2)) hx_gt
      have : q < x + 2 := by nlinarith
      omega
  · intro s hs hsd
    have hsP : s ∣ P := List.dvd_prod hs
    have hx_s : x ≡ P - 1 [MOD s] :=
      ((hx_mod.of_dvd (dvd_mul_left _ _)).trans ha_P).of_dvd hsP
    have hx2_s : x + 2 ≡ P + 1 [MOD s] := by
      rw [show P + 1 = P - 1 + 2 by omega]
      exact hx_s.add_right 2
    have hs_P1 : s ∣ P + 1 :=
      Nat.dvd_of_mod_eq_zero (by rw [← hx2_s]; exact Nat.mod_eq_zero_of_dvd hsd)
    have hs1 : s ∣ 1 := (Nat.dvd_add_right hsP).mp hs_P1
    exact (hQ s hs).not_dvd_one hs1
