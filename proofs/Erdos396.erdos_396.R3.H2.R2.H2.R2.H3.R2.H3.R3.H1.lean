import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R3.H1
-- Credit: @LK46DPA

open Finset

private lemma sum_padicValNat_succ (p k : ℕ) [Fact p.Prime] :
    ∑ i ∈ range (k + 1), padicValNat p (i + 1) = padicValNat p (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3.H1 := by
  intro k n p hp hkn _ hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hlt_pow : ∀ i : ℕ, i ≤ k → i + 1 < p ^ (k + 1) := fun i hi =>
    lt_of_le_of_lt (Nat.succ_le_succ hi) (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_left hp.two_le (k + 1)))
  have hval (i : ℕ) (hi : i ∈ range (k + 1)) :
      padicValNat p (n - i) = padicValNat p (i + 1) := by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hni : 0 < n - i := by omega
    set v := padicValNat p (i + 1)
    have hv_le : p ^ v ≤ i + 1 :=
      Nat.le_of_dvd (Nat.succ_pos i) pow_padicValNat_dvd
    have hv_lt : v < k + 1 := by
      by_contra! hge
      have := (Nat.pow_le_pow_right hp.pos hge).trans hv_le
      have := hlt_pow i hik
      omega
    have hd_sub : ∀ m ≤ k + 1, p ^ m ∣ n - i ↔ p ^ m ∣ i + 1 := by
      intro m hm
      have hpm : p ^ m ∣ n + 1 := (Nat.pow_dvd_pow p hm).trans hdvd
      have hsum : n - i + (i + 1) = n + 1 := by omega
      constructor
      · intro h; exact (Nat.dvd_add_right h).mp (hsum ▸ hpm)
      · intro h; exact (Nat.dvd_add_left h).mp (hsum ▸ hpm)
    have h1 : p ^ v ∣ n - i := (hd_sub v hv_lt.le).mpr pow_padicValNat_dvd
    have h2 : ¬ p ^ (v + 1) ∣ n - i := by
      rw [hd_sub (v + 1) hv_lt]
      exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero i)
    refine le_antisymm ?_ ((padicValNat_dvd_iff_le hni.ne').mp h1)
    by_contra! hgt
    exact h2 ((Nat.pow_dvd_pow p hgt).trans pow_padicValNat_dvd)
  rw [Finset.sum_congr rfl hval, sum_padicValNat_succ]
  exact padicValNat_factorial_le p (k + 1)
