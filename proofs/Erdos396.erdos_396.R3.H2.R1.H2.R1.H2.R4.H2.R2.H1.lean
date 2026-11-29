import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H2.R2.H1` -/

open Finset

private lemma sum_padicValNat_succ_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_le {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hdvd_sub : p ^ (v + 1) ∣ n - i :=
    (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega)
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H1 := by
  intro k n p hkn hfac hp hpk
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hv1 : 1 ≤ padicValNat p (k + 1).factorial :=
    one_le_padicValNat_of_dvd hfac_ne0 (Nat.dvd_factorial hp.pos hpk)
  have hpow_fac : p ^ (padicValNat p (k + 1).factorial + 1) ∣ (k + 1).factorial ^ 2 := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
      padicValNat.mul hfac_ne0 hfac_ne0]
    omega
  have hpow_n1 : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := hpow_fac.trans hfac
  refine ⟨hpow_n1, ?_⟩
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i < k + 1 := mem_range.mp hi
        have hi_le : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial :=
          (padicValNat_dvd_iff_le hfac_ne0).mp
            (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
        exact padicValNat_sub_le hp (by omega) hpow_n1 (by omega)
    _ = padicValNat p (k + 1).factorial := sum_padicValNat_succ_eq_fac hp (k + 1)
    _ ≤ padicValNat p (k + 1).factorial + 1 := Nat.le_succ _
