import OMAReductions.R_mo_80550_R1_H1_R1

-- Step mo-80550.R1.H1.R1.H1: hypothesis H1 of reduction mo-80550.R1.H1.R1
-- Credit: @<handle>
-- H1 :=

namespace OMA_mo_80550_R1_H1_R1_H1

open Finset

private lemma prod_range_eq_factorial_mul_choose (z w : ℕ) :
    (∏ k ∈ range w, (z + k + 1)) = w.factorial * (z + w).choose w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    have h2 : (z + w + 1) * (z + w).choose w = (z + w + 1).choose (w + 1) * (w + 1) :=
      Nat.add_one_mul_choose_eq (z + w) w
    have hadd : z + (w + 1) = z + w + 1 := by omega
    rw [hadd]
    calc w.factorial * (z + w).choose w * (z + w + 1)
        = w.factorial * ((z + w + 1) * (z + w).choose w) := by ring
      _ = w.factorial * ((z + w + 1).choose (w + 1) * (w + 1)) := by rw [h2]
      _ = (w + 1) * w.factorial * (z + w + 1).choose (w + 1) := by ring

private lemma padicValNat_choose_pow_le {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) (hn : 0 < n) :
    p ^ padicValNat p (n.choose k) ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : padicValNat p (n.choose k) ≤ Nat.log p n := by
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    rw [padicValNat_choose (b := Nat.log p n + 1) hk hlt]
    calc ((Ico 1 (Nat.log p n + 1)).filter
            (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i)).card
        ≤ (Ico 1 (Nat.log p n + 1)).card := card_filter_le _ _
      _ = Nat.log p n := by simp
  calc p ^ padicValNat p (n.choose k)
      ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.pos hle
    _ ≤ n := Nat.pow_log_le_self p (by omega)

private lemma padicValNat_prod_eq_of_dvd {w j z p : ℕ} (hj : j < w) (hp : p.Prime)
    (hwp : w < p) (hdvd : p ∣ (z + j + 1)) :
    padicValNat p (∏ k ∈ range w, (z + k + 1)) = padicValNat p (z + j + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmem : j ∈ range w := mem_range.mpr hj
  rw [← mul_prod_erase (range w) (fun k => z + k + 1) hmem]
  have hne1 : z + j + 1 ≠ 0 := by omega
  have hne2 : (∏ k ∈ (range w).erase j, (z + k + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun k _ => by omega)
  rw [padicValNat.mul hne1 hne2]
  have hndvd : ¬ p ∣ ∏ k ∈ (range w).erase j, (z + k + 1) := by
    rw [hp.prime.dvd_finsetProd_iff]
    rintro ⟨k, hk, hpk⟩
    have hkj : k ≠ j := ne_of_mem_erase hk
    have hkw : k < w := mem_range.mp (mem_of_mem_erase hk)
    by_cases hlt : k < j
    · have hsub : p ∣ (z + j + 1) - (z + k + 1) := Nat.dvd_sub hdvd hpk
      have heq : (z + j + 1) - (z + k + 1) = j - k := by omega
      rw [heq] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega
    · have hsub : p ∣ (z + k + 1) - (z + j + 1) := Nat.dvd_sub hpk hdvd
      have heq : (z + k + 1) - (z + j + 1) = k - j := by omega
      rw [heq] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

private lemma padicValNat_choose_eq_of_gt {w i r t s p : ℕ} (hw : 1 < w) (hi : i < w) (hr : r < w)
    (hp : p.Prime) (hwp : w < p)
    (heq : (∏ k ∈ range w, (t + k + 1)) * (s + r + 1) ^ w =
           (∏ k ∈ range w, (s + k + 1)) * (t + i + 1) ^ w) :
    padicValNat p ((s + w).choose w) = padicValNat p ((t + w).choose w) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPt_ne : (∏ k ∈ range w, (t + k + 1)) ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => by omega)
  have hPs_ne : (∏ k ∈ range w, (s + k + 1)) ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => by omega)
  have hsr_ne : s + r + 1 ≠ 0 := by omega
  have hti_ne : t + i + 1 ≠ 0 := by omega
  have hv := congrArg (padicValNat p) heq
  rw [padicValNat.mul hPt_ne (pow_ne_zero w hsr_ne),
      padicValNat.mul hPs_ne (pow_ne_zero w hti_ne),
      padicValNat.pow (s + r + 1) w, padicValNat.pow (t + i + 1) w] at hv
  have hvP : padicValNat p (∏ k ∈ range w, (s + k + 1)) =
             padicValNat p (∏ k ∈ range w, (t + k + 1)) := by
    by_cases h1 : p ∣ s + r + 1 <;> by_cases h2 : p ∣ t + i + 1
    · rw [padicValNat_prod_eq_of_dvd hr hp hwp h1,
          padicValNat_prod_eq_of_dvd hi hp hwp h2] at hv ⊢
      nlinarith
    · rw [padicValNat_prod_eq_of_dvd hr hp hwp h1,
          padicValNat.eq_zero_of_not_dvd h2] at hv
      have hpos : 0 < padicValNat p (s + r + 1) := one_le_padicValNat_of_dvd hsr_ne h1
      have : 2 * padicValNat p (s + r + 1) ≤ w * padicValNat p (s + r + 1) :=
        Nat.mul_le_mul_right _ hw
      omega
    · rw [padicValNat_prod_eq_of_dvd hi hp hwp h2,
          padicValNat.eq_zero_of_not_dvd h1] at hv
      have hpos : 0 < padicValNat p (t + i + 1) := one_le_padicValNat_of_dvd hti_ne h2
      have : 2 * padicValNat p (t + i + 1) ≤ w * padicValNat p (t + i + 1) :=
        Nat.mul_le_mul_right _ hw
      omega
    · rw [padicValNat.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2] at hv
      omega
  rw [prod_range_eq_factorial_mul_choose, prod_range_eq_factorial_mul_choose] at hvP
  have hfac_ne : w.factorial ≠ 0 := Nat.factorial_ne_zero w
  have hcs_ne : (s + w).choose w ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hct_ne : (t + w).choose w ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  rw [padicValNat.mul hfac_ne hcs_ne, padicValNat.mul hfac_ne hct_ne] at hvP
  omega

private lemma choose_le_pow_card_primes_mul_choose {w t s : ℕ} (hw : 0 < w)
    (hvp : ∀ p, p.Prime → w < p →
      padicValNat p ((s + w).choose w) = padicValNat p ((t + w).choose w)) :
    (s + w).choose w ≤ (s + w) ^ ((range (w + 1)).filter Nat.Prime).card * (t + w).choose w := by
  set S := (s + w).choose w
  set T := (t + w).choose w
  have hS_ne : S ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hT_ne : T ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hfacS : S.factorization.prod (fun p k => p ^ k) = S :=
    Nat.prod_factorization_pow_eq_self hS_ne
  rw [← hfacS, Finsupp.prod]
  rw [← prod_filter_mul_prod_filter_not S.factorization.support (fun p => p ≤ w)]
  apply Nat.mul_le_mul
  · calc ∏ p ∈ S.factorization.support.filter (fun p => p ≤ w), p ^ S.factorization p
        ≤ ∏ _p ∈ S.factorization.support.filter (fun p => p ≤ w), (s + w) := by
          apply prod_le_prod'
          intro p hp
          have hmem := mem_filter.mp hp
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hmem.1)
          rw [Nat.factorization_def S hprime]
          exact padicValNat_choose_pow_le hprime (by omega) (by omega)
      _ = (s + w) ^ (S.factorization.support.filter (fun p => p ≤ w)).card := prod_const _
      _ ≤ (s + w) ^ ((range (w + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right (by omega)
          apply card_le_card
          intro p hp
          have hmem := mem_filter.mp hp
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hmem.1)
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
  · have hdvd : (∏ p ∈ S.factorization.support.filter (fun p => ¬ p ≤ w), p ^ S.factorization p) ∣ T := by
      have hfacT : T.factorization.prod (fun p k => p ^ k) = T :=
        Nat.prod_factorization_pow_eq_self hT_ne
      rw [← hfacT, Finsupp.prod]
      have hsub : S.factorization.support.filter (fun p => ¬ p ≤ w) ⊆ T.factorization.support := by
        intro p hp
        have hmem := mem_filter.mp hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hmem.1)
        have hpos : 0 < S.factorization p := Finsupp.mem_support_iff.mp hmem.1 |> Nat.pos_of_ne_zero
        rw [Nat.factorization_def S hprime] at hpos
        rw [hvp p hprime (by omega)] at hpos
        rw [← Nat.factorization_def T hprime] at hpos
        exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos)
      have heq_prod :
          (∏ p ∈ S.factorization.support.filter (fun p => ¬ p ≤ w), p ^ S.factorization p) =
          (∏ p ∈ S.factorization.support.filter (fun p => ¬ p ≤ w), p ^ T.factorization p) := by
        apply prod_congr rfl
        intro p hp
        have hmem := mem_filter.mp hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hmem.1)
        rw [Nat.factorization_def S hprime, Nat.factorization_def T hprime, hvp p hprime (by omega)]
      rw [heq_prod]
      exact prod_dvd_prod_of_subset _ _ _ hsub
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hT_ne) hdvd

private lemma card_primes_le_half : ∀ w : ℕ, 13 ≤ w →
    ((range (w + 1)).filter Nat.Prime).card ≤ w / 2 := by
  intro w hw
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h13 : w = 13
    · subst h13; decide
    by_cases h14 : w = 14
    · subst h14; decide
    have hw2 : 13 ≤ w - 2 := by omega
    have hprev := ih (w - 2) (by omega) hw2
    have hsplit : range (w + 1) = insert w (insert (w - 1) (range (w - 1))) := by
      ext x; simp only [mem_range, mem_insert]; omega
    have hnotboth : ¬ (Nat.Prime w ∧ Nat.Prime (w - 1)) := by
      rintro ⟨hp1, hp2⟩
      have h2 : 2 ∣ w ∨ 2 ∣ (w - 1) := by omega
      rcases h2 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp2).mp h; omega
    have hcard : ((range (w + 1)).filter Nat.Prime).card ≤
        ((range (w - 1)).filter Nat.Prime).card + 1 := by
      rw [hsplit, filter_insert, filter_insert]
      by_cases hp1 : Nat.Prime w <;> by_cases hp2 : Nat.Prime (w - 1)
      · exact absurd ⟨hp1, hp2⟩ hnotboth
      · simp [hp1, hp2]
      · simp [hp1, hp2]
      · simp [hp1, hp2]
    have hsub : w - 2 + 1 = w - 1 := by omega
    rw [hsub] at hprev
    omega

private lemma sq_lt_two_pow_sub_half : ∀ w : ℕ, 13 ≤ w →
    w ^ 2 < 2 ^ (w + 1 - w / 2) := by
  intro w hw
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h13 : w = 13
    · subst h13; norm_num
    by_cases h14 : w = 14
    · subst h14; norm_num
    have hprev := ih (w - 2) (by omega) (by omega)
    have hexp : w + 1 - w / 2 = (w - 2 + 1 - (w - 2) / 2) + 1 := by omega
    rw [hexp, pow_succ]
    have hsq : w ^ 2 < 2 * (w - 2) ^ 2 := by
      have hw15 : 15 ≤ w := by omega
      zify [show 2 ≤ w by omega]
      nlinarith
    calc w ^ 2 < 2 * (w - 2) ^ 2 := hsq
      _ < 2 * 2 ^ (w - 2 + 1 - (w - 2) / 2) := by omega
      _ = 2 ^ (w - 2 + 1 - (w - 2) / 2) * 2 := by ring

end OMA_mo_80550_R1_H1_R1_H1

open Finset OMA_mo_80550_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_80550_R1_H1_R1.H1 := by
  intro w hw _hw100 i r t s hir hi hir_lt P A _hPtA hti _hbound heq
  -- Basic inequalities
  have htw_lt : t + w < (i + 1) ^ 2 := by
    have : 1 ≤ r - i := by omega
    nlinarith
  have hi_le : 2 * (i + 1) ≤ w := by omega
  have htw_w2 : 4 * (t + w) < w ^ 2 := by nlinarith
  have hw_sq_lt : w ^ 2 < 2 ^ (w + 1 - w / 2) := sq_lt_two_pow_sub_half w (by omega)
  have h2w_gt_w2 : w ^ 2 < 2 ^ w := by
    calc w ^ 2 < 2 ^ (w + 1 - w / 2) := hw_sq_lt
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  -- Cancel w! from heq
  have hchoose_eq : (t + w).choose w * (s + r + 1) ^ w = (s + w).choose w * (t + i + 1) ^ w := by
    have h1 : w.factorial * ((t + w).choose w * (s + r + 1) ^ w) =
              w.factorial * ((s + w).choose w * (t + i + 1) ^ w) := by
      have hPt : P t = w.factorial * (t + w).choose w := prod_range_eq_factorial_mul_choose t w
      have hPs : P s = w.factorial * (s + w).choose w := prod_range_eq_factorial_mul_choose s w
      dsimp only [A] at heq
      calc w.factorial * ((t + w).choose w * (s + r + 1) ^ w)
          = (w.factorial * (t + w).choose w) * (s + r + 1) ^ w := by ring
        _ = P t * (s + r + 1) ^ w := by rw [hPt]
        _ = P s * (t + i + 1) ^ w := heq
        _ = (w.factorial * (s + w).choose w) * (t + i + 1) ^ w := by rw [hPs]
        _ = w.factorial * ((s + w).choose w * (t + i + 1) ^ w) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos w) h1
  -- Reduce by g = gcd(s + r + 1, t + i + 1)
  set g := Nat.gcd (s + r + 1) (t + i + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set a := (s + r + 1) / g
  set b := (t + i + 1) / g
  have ha_mul : g * a = s + r + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb_mul : g * b = t + i + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hab_eq : (t + w).choose w * a ^ w = (s + w).choose w * b ^ w := by
    have h1 : g ^ w * ((t + w).choose w * a ^ w) = g ^ w * ((s + w).choose w * b ^ w) := by
      calc g ^ w * ((t + w).choose w * a ^ w)
          = (t + w).choose w * (g * a) ^ w := by ring
        _ = (t + w).choose w * (s + r + 1) ^ w := by rw [ha_mul]
        _ = (s + w).choose w * (t + i + 1) ^ w := hchoose_eq
        _ = (s + w).choose w * (g * b) ^ w := by rw [hb_mul]
        _ = g ^ w * ((s + w).choose w * b ^ w) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos w) h1
  -- Deduce s + w ≥ 2 ^ w
  have hsw_ge : 2 ^ w ≤ s + w := by
    rcases lt_trichotomy a b with hab | hab | hab
    · -- a < b => b ≥ 2 => p^w | choose(t+w, w) => 2^w ≤ t+w, contradiction
      have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ha_mul; omega)
      have hb2 : 2 ≤ b := by omega
      obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hbw_dvd : b ^ w ∣ (t + w).choose w := by
        have hcop_w : Nat.Coprime (b ^ w) (a ^ w) := hcop.symm.pow w w
        exact hcop_w.dvd_of_dvd_mul_right ⟨(s + w).choose w, by linarith⟩
      have hpw_dvd : p ^ w ∣ (t + w).choose w := dvd_trans (pow_dvd_pow_of_dvd hpb w) hbw_dvd
      have : Fact p.Prime := ⟨hp⟩
      have hle : w ≤ padicValNat p ((t + w).choose w) :=
        (padicValNat_dvd_iff_le (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp hpw_dvd
      have hpow_le : p ^ w ≤ t + w :=
        le_trans (Nat.pow_le_pow_right hp.pos hle) (padicValNat_choose_pow_le hp (by omega) (by omega))
      have h2_le : 2 ^ w ≤ p ^ w := Nat.pow_le_pow_left hp.two_le w
      omega
    · -- a = b => s + r + 1 = t + i + 1 => P t = P s => t = s => r = i, contradiction
      have hsr_ti : s + r + 1 = t + i + 1 := by rw [← ha_mul, ← hb_mul, hab]
      have hPs_Pt : P t = P s := by
        dsimp only [A] at heq
        rw [hsr_ti] at heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < t + i + 1) w) heq
      have hts : t = s := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : P t < P s :=
            prod_lt_prod_of_nonempty (fun k _ => by omega) (fun k _ => by omega)
              (nonempty_range_iff.mpr (by omega))
          omega
        · have : P s < P t :=
            prod_lt_prod_of_nonempty (fun k _ => by omega) (fun k _ => by omega)
              (nonempty_range_iff.mpr (by omega))
          omega
      omega
    · -- b < a => a ≥ 2 => p^w | choose(s+w, w) => 2^w ≤ s+w
      have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hb_mul; omega)
      have ha2 : 2 ≤ a := by omega
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      have haw_dvd : a ^ w ∣ (s + w).choose w := by
        have hcop_w : Nat.Coprime (a ^ w) (b ^ w) := hcop.pow w w
        exact hcop_w.dvd_of_dvd_mul_right ⟨(t + w).choose w, by linarith⟩
      have hpw_dvd : p ^ w ∣ (s + w).choose w := dvd_trans (pow_dvd_pow_of_dvd hpa w) haw_dvd
      have : Fact p.Prime := ⟨hp⟩
      have hle : w ≤ padicValNat p ((s + w).choose w) :=
        (padicValNat_dvd_iff_le (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp hpw_dvd
      have hpow_le : p ^ w ≤ s + w :=
        le_trans (Nat.pow_le_pow_right hp.pos hle) (padicValNat_choose_pow_le hp (by omega) (by omega))
      exact le_trans (Nat.pow_le_pow_left hp.two_le w) hpow_le
  -- Now use the prime factorization bound
  have hvp : ∀ p, p.Prime → w < p →
      padicValNat p ((s + w).choose w) = padicValNat p ((t + w).choose w) :=
    fun p hp hwp => padicValNat_choose_eq_of_gt (by omega) (by omega) (by omega) hp hwp heq
  have hchoose_le := choose_le_pow_card_primes_mul_choose (by omega) hvp
  set pi_w := ((range (w + 1)).filter Nat.Prime).card
  have hpi_le : pi_w ≤ w / 2 := card_primes_le_half w (by omega)
  have hPs_le : P s ≤ (s + w) ^ pi_w * P t := by
    dsimp only [P]
    rw [prod_range_eq_factorial_mul_choose s w, prod_range_eq_factorial_mul_choose t w]
    calc w.factorial * (s + w).choose w
        ≤ w.factorial * ((s + w) ^ pi_w * (t + w).choose w) :=
          Nat.mul_le_mul_left _ hchoose_le
      _ = (s + w) ^ pi_w * (w.factorial * (t + w).choose w) := by ring
  -- Lower bound on P s: (s + w)^w ≤ 2^w * P s
  have h2s1 : s + w ≤ 2 * (s + 1) := by
    have : 2 * w ≤ 2 ^ w := by
      have : 2 * w ≤ w ^ 2 := by nlinarith
      omega
    omega
  have hsw_pow_le : (s + w) ^ w ≤ 2 ^ w * P s := by
    calc (s + w) ^ w ≤ (2 * (s + 1)) ^ w := Nat.pow_le_pow_left h2s1 w
      _ = 2 ^ w * (s + 1) ^ w := mul_pow 2 (s + 1) w
      _ ≤ 2 ^ w * P s := by
          apply Nat.mul_le_mul_left
          calc (s + 1) ^ w = ∏ _k ∈ range w, (s + 1) := by rw [prod_const, card_range]
            _ ≤ ∏ k ∈ range w, (s + k + 1) := prod_le_prod' (fun k _ => by omega)
  -- Upper bound on 4^w * P t ≤ (w^2)^w
  have hPt_le : 4 ^ w * P t ≤ (w ^ 2) ^ w := by
    calc 4 ^ w * P t
        ≤ 4 ^ w * (t + w) ^ w := by
          apply Nat.mul_le_mul_left
          calc P t = ∏ k ∈ range w, (t + k + 1) := rfl
            _ ≤ ∏ _k ∈ range w, (t + w) := prod_le_prod' (fun k hk => by
                have := mem_range.mp hk; omega)
            _ = (t + w) ^ w := by rw [prod_const, card_range]
      _ = (4 * (t + w)) ^ w := (mul_pow 4 (t + w) w).symm
      _ ≤ (w ^ 2) ^ w := Nat.pow_le_pow_left (by omega) w
  -- Combine: 2^w * (s + w)^w ≤ (s + w)^pi_w * (w^2)^w
  have hcomb : 2 ^ w * (s + w) ^ w ≤ (s + w) ^ pi_w * (w ^ 2) ^ w := by
    calc 2 ^ w * (s + w) ^ w
        ≤ 2 ^ w * (2 ^ w * P s) := Nat.mul_le_mul_left _ hsw_pow_le
      _ = (2 * 2) ^ w * P s := by rw [← mul_assoc, ← mul_pow]
      _ = 4 ^ w * P s := by norm_num
      _ ≤ 4 ^ w * ((s + w) ^ pi_w * P t) := Nat.mul_le_mul_left _ hPs_le
      _ = (s + w) ^ pi_w * (4 ^ w * P t) := by ring
      _ ≤ (s + w) ^ pi_w * (w ^ 2) ^ w := Nat.mul_le_mul_left _ hPt_le
  -- Cancel (s + w)^pi_w
  have hsub_le : 2 ^ w * (s + w) ^ (w - pi_w) ≤ (w ^ 2) ^ w := by
    have hmul : (s + w) ^ pi_w * (2 ^ w * (s + w) ^ (w - pi_w)) ≤
                (s + w) ^ pi_w * (w ^ 2) ^ w := by
      have hpow_add : (s + w) ^ pi_w * (s + w) ^ (w - pi_w) = (s + w) ^ w := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc (s + w) ^ pi_w * (2 ^ w * (s + w) ^ (w - pi_w))
          = 2 ^ w * ((s + w) ^ pi_w * (s + w) ^ (w - pi_w)) := by ring
        _ = 2 ^ w * (s + w) ^ w := by rw [hpow_add]
        _ ≤ (s + w) ^ pi_w * (w ^ 2) ^ w := hcomb
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) pi_w)
  -- Plug in 2^w ≤ s + w
  have hfinal : (2 ^ (w + 1 - w / 2)) ^ w ≤ (w ^ 2) ^ w := by
    calc (2 ^ (w + 1 - w / 2)) ^ w
        ≤ (2 ^ (w + 1 - pi_w)) ^ w := by
          apply Nat.pow_le_pow_left
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ w * (2 ^ w) ^ (w - pi_w) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          have h1 : pi_w ≤ w := by omega
          have h2 : pi_w ≤ w + 1 := by omega
          zify [h1, h2]
          ring
      _ ≤ 2 ^ w * (s + w) ^ (w - pi_w) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsw_ge _)
      _ ≤ (w ^ 2) ^ w := hsub_le
  have hbase : 2 ^ (w + 1 - w / 2) ≤ w ^ 2 := by
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by omega : w ≠ 0)
    omega
  omega
