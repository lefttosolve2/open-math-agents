import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R3
-- Credit: @cristianuibar
-- If p^(k+1) | n+1, then v_p(n-i) ≤ v_p(i+1) for i ≤ k, so the sum is ≤ v_p((k+1)!) ≤ k+1.

namespace OMA396Sv

lemma val_le {p k n i : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have hv : padicValNat p (i + 1) < i + 1 :=
    (Nat.lt_pow_self hp.two_le).trans_le (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  have hd : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ i + 1 :=
    (show n + 1 - (n - i) = i + 1 by omega) ▸ Nat.dvd_sub ((pow_dvd_pow p (min_le_right _ _)).trans hdvd)
      ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
  have := (padicValNat_dvd_iff_le (by omega)).mp hd
  omega

lemma sum_succ_val (p : ℕ) [Fact p.Prime] (L : ℕ) :
    ∑ i ∈ Finset.range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero L)]
    omega

lemma fact_val_le (p : ℕ) [hp : Fact p.Prime] (L : ℕ) : padicValNat p L.factorial ≤ L := by
  have := sub_one_mul_padicValNat_factorial (p := p) L
  have := hp.out.two_le
  have : 1 * padicValNat p L.factorial ≤ (p - 1) * padicValNat p L.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end OMA396Sv

open OMA396Sv in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3.H1 := by
  intro k n p hp hkn _ hdvd
  haveI := Fact.mk hp
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_le_sum fun i hi => val_le hp hkn hdvd (by simp at hi; omega)
    _ = _ := sum_succ_val p (k + 1)
    _ ≤ k + 1 := fact_val_le p (k + 1)
