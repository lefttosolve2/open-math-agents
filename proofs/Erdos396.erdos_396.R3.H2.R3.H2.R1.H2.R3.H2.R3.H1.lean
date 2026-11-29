import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H1
-- Credit: @trnorga

open Finset

lemma OMA.sum_fact (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H1 := by
  intro p k n hp hk hd
  haveI := Fact.mk hp
  have hp1 := hp.one_lt
  have hle : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hi' := mem_range.1 hi
    set t := padicValNat p (i + 1)
    have ht : t < k + 1 := by
      have h1 : p ^ t ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp1
      by_contra h
      have := Nat.pow_le_pow_right (by omega : 0 < p) (show k + 1 ≤ t by omega)
      omega
    by_contra hlt
    have hdv : p ^ (t + 1) ∣ n - i := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
    have hdn : p ^ (t + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
    have : p ^ (t + 1) ∣ i + 1 := by
      have := Nat.dvd_sub hdn hdv
      rwa [show n + 1 - (n - i) = i + 1 by omega] at this
    exact pow_succ_padicValNat_not_dvd (by omega) this
  calc _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := sum_le_sum hle
    _ = padicValNat p (k + 1).factorial := OMA.sum_fact p (k + 1)
    _ ≤ k + 1 := by
      have := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
      have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
