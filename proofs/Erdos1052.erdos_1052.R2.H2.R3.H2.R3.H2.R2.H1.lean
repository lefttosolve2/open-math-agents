import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

private lemma step_mul_le {q r : ℕ} (hr : 3 ≤ r) (h32 : 32 ∣ 1 + q) (heq : ordCompl[2] (1 + q) = r) :
    31 * r ≤ q ∧ r < q := by
  have h1q_ne0 : 1 + q ≠ 0 := by omega
  have h5 : 5 ≤ (1 + q).factorization 2 := by
    have hpow : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mp hpow
  have hpow_ge : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) h5
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q := by
    rw [← heq]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h32r : 32 * r ≤ 1 + q := by
    calc
      32 * r ≤ 2 ^ (1 + q).factorization 2 * r := Nat.mul_le_mul_right r hpow_ge
      _ = 1 + q := hfac
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro L
  induction L with
  | zero =>
    intro f _ _
    exact ⟨by simp, fun i hi => by omega⟩
  | succ L ih =>
    intro f hf3 hstep
    obtain ⟨hdec, hmono⟩ := ih f (fun i hi => hf3 i (by omega)) (fun i hi => hstep i (by omega))
    obtain ⟨h32, heq⟩ := hstep L (Nat.lt_succ_self L)
    obtain ⟨hmul, hlt⟩ := step_mul_le (hf3 (L + 1) (le_refl _)) h32 heq
    refine ⟨?_, ?_⟩
    · calc
        31 ^ (L + 1) * f (L + 1) = 31 ^ L * (31 * f (L + 1)) := by ring
        _ ≤ 31 ^ L * f L := Nat.mul_le_mul_left _ hmul
        _ ≤ f 0 := hdec
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact hmono i hilt
      · exact hlt
