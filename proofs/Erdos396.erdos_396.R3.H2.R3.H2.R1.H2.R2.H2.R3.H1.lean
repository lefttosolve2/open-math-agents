import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3
-- Credit: @sn31122

private lemma padicValNat_sub_eq {p k n i : ℕ} (hp : p.Prime) (hi : i ≤ k) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    padicValNat p (n - i) = padicValNat p (i + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  have hv_dvd : p ^ v ∣ i + 1 := pow_padicValNat_dvd
  have hv_lt : v < k + 1 := by
    have h1 : p ^ v ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hv_dvd
    have h2 : i + 1 < p ^ (k + 1) := by
      calc
        i + 1 ≤ k + 1 := by omega
        _ < 2 ^ (k + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    by_contra hge
    have h3 : p ^ (k + 1) ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have h_le : v ≤ padicValNat p (n - i) := by
    have hd1 : p ^ v ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
    have hsub : (n + 1) - (i + 1) = n - i := by omega
    have hd2 : p ^ v ∣ n - i := hsub ▸ Nat.dvd_sub hd1 hv_dvd
    exact (padicValNat_dvd_iff_le (by omega)).mp hd2
  have h_lt : padicValNat p (n - i) < v + 1 := by
    by_contra hge
    have hd1 : p ^ (v + 1) ∣ n - i := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
    have hd2 : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
    have hsub : (n + 1) - (n - i) = i + 1 := by omega
    have hd3 : p ^ (v + 1) ∣ i + 1 := hsub ▸ Nat.dvd_sub hd2 hd1
    have hle' : v + 1 ≤ padicValNat p (i + 1) := (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hd3
    omega
  omega

private lemma sum_padicValNat_range_succ (p m : ℕ) (hp : p.Prime) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hcongr : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact padicValNat_sub_eq hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hkn hdvd
  rw [hcongr, sum_padicValNat_range_succ p (k + 1) hp]
  have hleg := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h1 : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
    Nat.le_mul_of_pos_left _ hp1
  omega
