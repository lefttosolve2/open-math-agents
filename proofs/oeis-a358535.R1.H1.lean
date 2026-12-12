import OMAReductions.R_oeis_a358535_R1

open OMA.S_oeis_a358535

/-- Multiply the accumulated sum by a prime that is -1 modulo the
new divisor-count sum. The prefix may be arbitrary. -/
theorem OMA.solution : OMA.R_oeis_a358535_R1.H1 := by
  intro S T bound hs
  let M := T + d S * 2
  have hd : 0 < d S := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hs.ne'⟩
  have hm : 0 < M := by dsimp [M]; omega
  have hc : (M - 1).Coprime M :=
    (Nat.coprime_self_sub_left hm).mpr (by simp)
  obtain ⟨p, hgt, hp, heq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max S bound) hm.ne' hc
  have hsp : S < p := lt_of_le_of_lt (le_max_left ..) hgt
  have hbp : bound < p := lt_of_le_of_lt (le_max_right ..) hgt
  have hcop : S.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hs h).not_gt hsp)).symm
  have hpdiv : d p = 2 := by simp [d, Nat.Prime.divisors hp, Ne.symm hp.ne_one]
  have hdp : d (S * p) = d S * 2 := by
    rw [← hpdiv]; exact hcop.card_divisors_mul
  have hmod := heq.add_right 1
  rw [Nat.sub_add_cancel hm] at hmod
  have hmdiv : M ∣ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact hmod.trans (show M ≡ 0 [MOD M] by simp [Nat.ModEq])
  refine ⟨S * p, lt_of_lt_of_le hbp (by nlinarith), ?_⟩
  rw [hdp, show S + S * p = S * (p + 1) by ring]
  exact dvd_mul_of_dvd_right hmdiv S

