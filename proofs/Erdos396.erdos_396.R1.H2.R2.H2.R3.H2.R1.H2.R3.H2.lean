import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3

/-! Congruence p^(k+1) | n+1 matches v_p(n - i) = v_p(i + 1), bounding sum by v_p((k+1)!) <= k+1. -/

open Finset

private lemma lt_two_pow (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma padicValNat_sub_eq_add_one {p k n i : ℕ} (hp : p.Prime) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k) :
    padicValNat p (n - i) = padicValNat p (i + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hlt_pow : i + 1 < p ^ (k + 1) := by
    calc i + 1 ≤ k + 1 := by omega
      _ < 2 ^ (k + 1) := lt_two_pow (k + 1)
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
  have hv_lt : padicValNat p (i + 1) < k + 1 := by
    by_contra hge
    push Not at hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (pow_dvd_pow p hge).trans pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1 : padicValNat p (i + 1) ≤ padicValNat p (n - i) := by
    have hd1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have hd2 : p ^ padicValNat p (i + 1) ∣ n + 1 :=
      (pow_dvd_pow p hv_lt.le).trans hdvd
    have hd3 : p ^ padicValNat p (i + 1) ∣ n - i := by
      rw [← hsum] at hd2
      exact (Nat.dvd_add_left hd1).mp hd2
    rw [← Nat.factorization_def (n - i) hp]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd3
  have h2 : padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    by_contra hgt
    push Not at hgt
    have hle : padicValNat p (i + 1) + 1 ≤ k + 1 := by omega
    have hd1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (pow_dvd_pow p hgt).trans pow_padicValNat_dvd
    have hd2 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
      (pow_dvd_pow p hle).trans hdvd
    have hd3 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := by
      rw [← hsum] at hd2
      exact (Nat.dvd_add_right hd1).mp hd2
    have hle' : padicValNat p (i + 1) + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hd3
    rw [Nat.factorization_def _ hp] at hle'
    omega
  omega

private lemma sum_padicValNat_eq_fact (p : ℕ) (hp : p.Prime) :
    ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p (Nat.factorial m) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3.H2 := by
  intro p k n hp hkn hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hcongr : ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ range (k + 1), padicValNat p (i + 1) :=
    Finset.sum_congr rfl fun i hi =>
      padicValNat_sub_eq_add_one hp hkn hdvd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hcongr, sum_padicValNat_eq_fact p hp (k + 1)]
  have hsub := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  calc padicValNat p (Nat.factorial (k + 1))
      ≤ (p - 1) * padicValNat p (Nat.factorial (k + 1)) := Nat.le_mul_of_pos_left _ hp1
    _ = (k + 1) - (p.digits (k + 1)).sum := hsub
    _ ≤ k + 1 := Nat.sub_le _ _
