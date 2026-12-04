import OMAReductions.R_oeis_a354532_R1

-- Step oeis-a354532.R1.H1: hypothesis H1 of reduction oeis-a354532.R1
-- Credit: @ToshikiShimizu

namespace OMA.P_oeis_a354532_R1_H1

private lemma smooth_eq_three_mul_seven_pow (N : ℕ) (hN : 0 < N)
    (h2 : ¬ 2 ∣ N) (h5 : ¬ 5 ∣ N) (hsm : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ 7) :
    ∃ a b : ℕ, N = 3 ^ a * 7 ^ b := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h1 : N = 1
    · exact ⟨0, 0, by omega⟩
    · have hmin_prime : N.minFac.Prime := Nat.minFac_prime h1
      have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
      have hmin_le : N.minFac ≤ 7 := hsm N.minFac hmin_prime hmin_dvd
      have hmin_eq : N.minFac = 3 ∨ N.minFac = 7 := by
        have hge := hmin_prime.two_le
        interval_cases hq : N.minFac
        · exfalso; exact h2 (hq ▸ hmin_dvd)
        · left; rfl
        · exfalso; norm_num at hmin_prime
        · exfalso; exact h5 (hq ▸ hmin_dvd)
        · exfalso; norm_num at hmin_prime
        · right; rfl
      have hlt : N / N.minFac < N := Nat.div_lt_self hN hmin_prime.one_lt
      have hpos : 0 < N / N.minFac := Nat.div_pos (Nat.le_of_dvd hN hmin_dvd) hmin_prime.pos
      have hdvd_sub : ∀ d, d ∣ N / N.minFac → d ∣ N :=
        fun d hd => hd.trans (Nat.div_dvd_of_dvd hmin_dvd)
      obtain ⟨a, b, hab⟩ := ih (N / N.minFac) hlt hpos
        (fun h => h2 (hdvd_sub 2 h))
        (fun h => h5 (hdvd_sub 5 h))
        (fun q hq hqd => hsm q hq (hdvd_sub q hqd))
      have hmul : N = N.minFac * (N / N.minFac) := (Nat.mul_div_cancel' hmin_dvd).symm
      rcases hmin_eq with h3 | h7
      · refine ⟨a + 1, b, ?_⟩
        rw [hmul, hab, h3, pow_succ']
        ring
      · refine ⟨a, b + 1, ?_⟩
        rw [hmul, hab, h7, pow_succ']
        ring

private lemma zmod_pow_mod {m : ℕ} (a : ZMod m) (d : ℕ) (hd : a ^ d = 1) (e : ℕ) :
    a ^ e = a ^ (e % d) := by
  conv_lhs => rw [← Nat.div_add_mod e d]
  rw [pow_add, pow_mul, hd, one_pow, one_mul]

private lemma pow7_256_mod_2048 : (7 : ZMod 2048) ^ 256 = 1 := by
  rw [show (256 : ℕ) = 16 * 16 by norm_num, pow_mul]
  have h16 : (7 : ZMod 2048) ^ 16 = 1409 := by decide
  rw [h16]
  decide

private lemma pow7_256_mod_257 : (7 : ZMod 257) ^ 256 = 1 := by
  rw [show (256 : ℕ) = 16 * 16 by norm_num, pow_mul]
  have h16 : (7 : ZMod 257) ^ 16 = 128 := by decide
  rw [h16]
  decide

private lemma pow2_16_mod_257 : (2 : ZMod 257) ^ 16 = 1 := by decide

private lemma b_mod_256_aux (q s : Fin 16)
    (h : (3 : ZMod 2048) * (1409 : ZMod 2048) ^ q.val * (7 : ZMod 2048) ^ s.val = 5) :
    q.val = 8 ∧ s.val = 3 := by
  revert q s h
  decide

private lemma b_mod_256 (r : Fin 256) (h : (3 : ZMod 2048) * (7 : ZMod 2048) ^ r.val = 5) :
    r.val = 131 := by
  have h16 : (7 : ZMod 2048) ^ 16 = 1409 := by decide
  have hsplit : (7 : ZMod 2048) ^ r.val = (1409 : ZMod 2048) ^ (r.val / 16) * (7 : ZMod 2048) ^ (r.val % 16) := by
    conv_lhs => rw [← Nat.div_add_mod r.val 16]
    rw [pow_add, pow_mul, h16]
  rw [hsplit, ← mul_assoc] at h
  have hqs := b_mod_256_aux ⟨r.val / 16, by omega⟩ ⟨r.val % 16, Nat.mod_lt _ (by omega)⟩ h
  dsimp only at hqs
  omega

private lemma two_pow_ne_251 (r : Fin 16) : (2 : ZMod 257) ^ r.val ≠ 251 := by
  revert r
  decide

private lemma rhs_mod_257 : (3 : ZMod 257) * (7 : ZMod 257) ^ 131 - 5 = 251 := by
  rw [show (131 : ℕ) = 16 * 8 + 3 by norm_num, pow_add, pow_mul]
  have h16 : (7 : ZMod 257) ^ 16 = 128 := by decide
  rw [h16]
  decide

private lemma two_pow_six_mul_add_four_mod_nine (m : ℕ) :
    (2 ^ (6 * m + 4) + 5) % 9 = 3 := by
  have h1 : (2 : ZMod 9) ^ 6 = 1 := by decide
  have h2 : ((2 ^ (6 * m + 4) + 5 : ℕ) : ZMod 9) = 3 := by
    push_cast
    rw [pow_add, pow_mul, h1, one_pow, one_mul]
    decide
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast] at hval
  exact hval

end OMA.P_oeis_a354532_R1_H1

theorem OMA.solution : OMA.R_oeis_a354532_R1.H1 := by
  intro k hodd h3 hsm
  obtain ⟨t, ht⟩ := h3
  have ht_odd : Odd t := by
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | h
    · exfalso
      obtain ⟨s, hs⟩ := hodd
      omega
    · exact h
  obtain ⟨m, rfl⟩ := ht_odd
  have hk_eq : k = 6 * m + 3 := by omega
  subst hk_eq
  have h2_ndvd : ¬ 2 ∣ 2 ^ (6 * m + 3 + 1) + 5 := by
    intro h
    have hpow : 2 ∣ 2 ^ (6 * m + 3 + 1) := dvd_pow_self 2 (by omega)
    have h5 : 2 ∣ 5 := (Nat.dvd_add_right hpow).mp h
    omega
  have h5_ndvd : ¬ 5 ∣ 2 ^ (6 * m + 3 + 1) + 5 := by
    intro h
    have hpow : 5 ∣ 2 ^ (6 * m + 3 + 1) := (Nat.dvd_add_left (dvd_refl 5)).mp h
    have h2 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hpow
    omega
  obtain ⟨a, b, hab⟩ := OMA.P_oeis_a354532_R1_H1.smooth_eq_three_mul_seven_pow
    (2 ^ (6 * m + 3 + 1) + 5) (by positivity) h2_ndvd h5_ndvd hsm
  have hmod9 : (2 ^ (6 * m + 3 + 1) + 5) % 9 = 3 :=
    OMA.P_oeis_a354532_R1_H1.two_pow_six_mul_add_four_mod_nine m
  have ha : a = 1 := by
    by_contra hne
    rcases a with _ | _ | a'
    · rw [pow_zero, one_mul] at hab
      have h3dvd : 3 ∣ 7 ^ b := by omega
      have h37 : 3 ∣ 7 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h3dvd
      omega
    · exact hne rfl
    · have h9dvd : 9 ∣ 3 ^ (a' + 2) * 7 ^ b := by
        refine dvd_mul_of_dvd_left ?_ _
        rw [pow_add]
        exact dvd_mul_left 9 _
      rw [← hab] at h9dvd
      omega
  subst ha
  rw [pow_one] at hab
  rcases m with _ | _ | m'
  · left; omega
  · right; omega
  · exfalso
    have hge11 : 11 ≤ 6 * (m' + 2) + 3 + 1 := by omega
    have h2048_dvd : 2048 ∣ 2 ^ (6 * (m' + 2) + 3 + 1) := by
      have : 2 ^ 11 ∣ 2 ^ (6 * (m' + 2) + 3 + 1) := Nat.pow_dvd_pow 2 hge11
      simpa using this
    have h2048_eq : (3 : ZMod 2048) * (7 : ZMod 2048) ^ b = 5 := by
      have hcast := congrArg (fun x : ℕ => (x : ZMod 2048)) hab
      push_cast at hcast
      have hzero : ((2 ^ (6 * (m' + 2) + 3 + 1) : ℕ) : ZMod 2048) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr h2048_dvd
      push_cast at hzero
      rw [hzero, zero_add] at hcast
      exact hcast.symm
    rw [OMA.P_oeis_a354532_R1_H1.zmod_pow_mod (7 : ZMod 2048) 256
      OMA.P_oeis_a354532_R1_H1.pow7_256_mod_2048 b] at h2048_eq
    have hb_mod : b % 256 = 131 :=
      OMA.P_oeis_a354532_R1_H1.b_mod_256 ⟨b % 256, Nat.mod_lt b (by omega)⟩ h2048_eq
    have h257_eq : (2 : ZMod 257) ^ (6 * (m' + 2) + 3 + 1) = 251 := by
      have hcast := congrArg (fun x : ℕ => (x : ZMod 257)) hab
      push_cast at hcast
      rw [OMA.P_oeis_a354532_R1_H1.zmod_pow_mod (7 : ZMod 257) 256
        OMA.P_oeis_a354532_R1_H1.pow7_256_mod_257 b, hb_mod] at hcast
      have hsub : (2 : ZMod 257) ^ (6 * (m' + 2) + 3 + 1) =
          (3 : ZMod 257) * (7 : ZMod 257) ^ 131 - 5 := eq_sub_of_add_eq hcast
      rw [hsub, OMA.P_oeis_a354532_R1_H1.rhs_mod_257]
    rw [OMA.P_oeis_a354532_R1_H1.zmod_pow_mod (2 : ZMod 257) 16
      OMA.P_oeis_a354532_R1_H1.pow2_16_mod_257] at h257_eq
    exact OMA.P_oeis_a354532_R1_H1.two_pow_ne_251
      ⟨(6 * (m' + 2) + 3 + 1) % 16, Nat.mod_lt _ (by omega)⟩ h257_eq
