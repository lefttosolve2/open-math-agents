import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1

-- Step Erdos396.erdos_396.R7.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R7.H2.R1
-- Credit: @josusanmartin
-- Because n + 1 is divisible by one more power of p than (k + 1)!, each n - i has the same p-adic valuation as i + 1, and these add up to the valuation of (k + 1)!.

lemma oma_sum_val (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p (Nat.factorial m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
    have hm1 : m + 1 ≠ 0 := by omega
    rw [Finset.sum_range_succ, ih, hf, padicValNat.mul hm1 (Nat.factorial_ne_zero m)]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H1 := by
  intro k n p hp hkn hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← oma_sum_val p (k + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k + 1 := Finset.mem_range.mp hi
  have hx0 : n - i ≠ 0 := by omega
  have hi0 : i + 1 ≠ 0 := by omega
  -- the valuation of i + 1 is at most that of (k + 1)!
  have hle : padicValNat p (i + 1) ≤ padicValNat p (Nat.factorial (k + 1)) := by
    have hd : i + 1 ∣ Nat.factorial (k + 1) := Nat.dvd_factorial (by omega) (by omega)
    have h3 := (Nat.factorization_le_iff_dvd hi0 (Nat.factorial_ne_zero (k + 1))).mpr hd p
    rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h3
  have hsub : (n + 1) - (i + 1) = n - i := by omega
  have hsub2 : (n + 1) - (n - i) = i + 1 := by omega
  -- p ^ t divides n - i, where t is the valuation of i + 1
  have ha : p ^ padicValNat p (i + 1) ∣ n - i := by
    have h1 : p ^ padicValNat p (i + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdiv
    have h2 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    rw [← hsub]
    exact Nat.dvd_sub h1 h2
  -- p ^ (t + 1) does not divide n - i
  have hb : ¬ p ^ (padicValNat p (i + 1) + 1) ∣ n - i := by
    intro h
    have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdiv
    have h2' := Nat.dvd_sub h1 h
    rw [hsub2] at h2'
    have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := h2'
    exact pow_succ_padicValNat_not_dvd hi0 h2
  have h4 := (padicValNat_dvd_iff_le hx0).mp ha
  have h5 : ¬ padicValNat p (i + 1) + 1 ≤ padicValNat p (n - i) := fun h =>
    hb ((padicValNat_dvd_iff_le hx0).mpr h)
  omega
