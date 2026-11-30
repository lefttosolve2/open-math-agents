import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6

theorem OMAdig (p n : ℕ) (hp : p.Prime) :
    ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hlt := Finset.mem_range.mp hr'.1
    have hn : n ≠ 0 := by
      rintro rfl
      have h0 := hr'.2
      simp at h0
      exact hp.ne_zero h0
    have hlog := Nat.log_lt_self p hn
    have hr1 : r + 1 < 2 * n + 1 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos r, hr1⟩, ?_⟩
    show p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))
    rw [Nat.mod_pow_succ, pow_succ]
    have h1 := Nat.mul_le_mul_left (p ^ r) hr'.2
    nlinarith [Nat.zero_le (n % p ^ r)]
  · intro a _ b _ h
    exact Nat.succ_injective h

theorem OMAfac_sum (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

theorem OMAfacA (k n : ℕ) (hkn : k < n) (hdvd : (k + 1).factorial ^ 2 ∣ n + 1) (p : ℕ)
    (hp : p.Prime) (hpk : p ≤ k + 1) :
    p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 ∧
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        padicValNat p (k + 1).factorial + 1 := by
  have := Fact.mk hp
  have hv1 : 1 ≤ padicValNat p (k + 1).factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) ((Nat.Prime.dvd_factorial hp).mpr hpk)
  have hpv : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
    have h1 : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial := pow_padicValNat_dvd
    have h2 : (p ^ padicValNat p (k + 1).factorial) ^ 2 ∣ (k + 1).factorial ^ 2 :=
      pow_dvd_pow_of_dvd h1 2
    rw [← pow_mul] at h2
    exact (pow_dvd_pow p (by omega)).trans (h2.trans hdvd)
  refine ⟨hpv, ?_⟩
  have hle : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    by_contra hcon
    have hcon' : padicValNat p (i + 1) + 1 ≤ padicValNat p (n - i) := by omega
    have hw : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial := by
      have h1 : p ^ padicValNat p (i + 1) ∣ (k + 1).factorial :=
        pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega))
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h1
    have h3 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (padicValNat_dvd_iff_le (by omega)).mpr hcon'
    have h4 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hpv
    have h5 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := by
      have hsplit : n + 1 = (n - i) + (i + 1) := by omega
      rw [hsplit] at h4
      exact (Nat.dvd_add_right h3).mp h4
    have h6 := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp h5
    omega
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := Finset.sum_le_sum hle
    _ = padicValNat p (k + 1).factorial := OMAfac_sum p (k + 1)
    _ ≤ _ := Nat.le_succ _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6.H1 :=
  ⟨fun k n hkn hdvd p hp hpk => OMAfacA k n hkn hdvd p hp hpk, fun p n hp => OMAdig p n hp⟩
