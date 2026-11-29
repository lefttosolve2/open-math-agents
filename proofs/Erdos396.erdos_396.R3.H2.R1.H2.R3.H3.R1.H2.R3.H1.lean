import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3
-- Credit: @nickolasnielsen23
-- H1 := ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →     ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1
open Finset

theorem fact_sum (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p (Nat.factorial m) := by
  haveI := Fact.mk hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    ring

theorem key (p : ℕ) (hp : p.Prime) (k n i : ℕ) (hkn : k < n) (hd : p ^ (k + 1) ∣ n + 1)
    (hi : i ≤ k) : padicValNat p (n - i) = padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hlt : k + 1 < p ^ (k + 1) := by
    calc k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp2 _
  have hv : padicValNat p (i + 1) < k + 1 := by
    by_contra h
    push Not at h
    have : p ^ (k + 1) ∣ i + 1 := (padicValNat_dvd_iff_le (by omega)).2 h
    have := Nat.le_of_dvd (by omega) this
    omega
  set v := padicValNat p (i + 1) with hvdef
  have h1 : p ^ v ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
  have h2 : p ^ v ∣ i + 1 := pow_padicValNat_dvd
  have h3 : p ^ v ∣ n - i := by
    have : n - i = (n + 1) - (i + 1) := by omega
    rw [this]; exact Nat.dvd_sub h1 h2
  have h4 : ¬ p ^ (v + 1) ∣ n - i := by
    intro h
    have h5 : p ^ (v + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
    have h6 : p ^ (v + 1) ∣ i + 1 := by
      have e : i + 1 = (n + 1) - (n - i) := by omega
      rw [e]; exact Nat.dvd_sub h5 h
    have := (padicValNat_dvd_iff_le (p := p) (by omega)).1 h6
    omega
  have a1 := (padicValNat_dvd_iff_le (p := p) (a := n - i) (by omega) (n := v)).1 h3
  have a2 : ¬ v + 1 ≤ padicValNat p (n - i) := fun h => h4 ((padicValNat_dvd_iff_le (by omega)).2 h)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1
  intro p k n hp hkn hd
  haveI := Fact.mk hp
  rw [sum_congr rfl (fun i hi => key p hp k n i hkn hd (by simpa [Nat.lt_succ_iff] using hi)),
    fact_sum p hp]
  have := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have hp2 := hp.two_le
  have : (p - 1) * padicValNat p (Nat.factorial (k+1)) ≤ k + 1 := by omega
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.zero_le (padicValNat p (Nat.factorial (k+1)))]
