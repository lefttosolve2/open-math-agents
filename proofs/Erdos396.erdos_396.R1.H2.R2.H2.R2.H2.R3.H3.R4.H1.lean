import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R4.H1`

Take `L p := padicValNat p (k + 1)! + 1`. For every prime `p ≤ k + 1`, `1 ≤ padicValNat p (k + 1)!`
so `p ^ L p ∣ (k + 1)! ^ 2 ∣ n + 1`, which forces `padicValNat p (n - i) ≤ padicValNat p (i + 1)`
for all `i ≤ k` and hence `(k + 1)!.factorization p + (n.choose (k + 1)).factorization p ≤ L p`.
-/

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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H1 := by
  intro k n hkn hfac
  refine ⟨fun p => padicValNat p (Nat.factorial (k + 1)) + 1, fun p hp hpk => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne0 : Nat.factorial (k + 1) ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hch_ne0 : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  set L := padicValNat p (Nat.factorial (k + 1)) + 1
  have hv1 : 1 ≤ padicValNat p (Nat.factorial (k + 1)) :=
    one_le_padicValNat_of_dvd hfac_ne0 (Nat.dvd_factorial hp.pos hpk)
  have hpow_fac : p ^ L ∣ (Nat.factorial (k + 1)) ^ 2 := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
      padicValNat.mul hfac_ne0 hfac_ne0]
    dsimp [L]; omega
  have hpow_n1 : p ^ L ∣ n + 1 := hpow_fac.trans hfac
  refine ⟨hpow_n1, ?_⟩
  have hmul_eq : Nat.factorial (k + 1) * Nat.choose n (k + 1) = n.descFactorial (k + 1) :=
    (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)).symm
  have hfac_add : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      (n.descFactorial (k + 1)).factorization p := by
    rw [← hmul_eq, Nat.factorization_mul hfac_ne0 hch_ne0, Finsupp.add_apply]
  rw [hfac_add, Nat.descFactorial_eq_prod_range]
  have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := fun i hi => by
    have := mem_range.mp hi; omega
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  calc ∑ i ∈ range (k + 1), (n - i).factorization p
      = ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
        Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
    _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i < k + 1 := mem_range.mp hi
        have hi_le : padicValNat p (i + 1) ≤ padicValNat p (Nat.factorial (k + 1)) :=
          (padicValNat_dvd_iff_le hfac_ne0).mp
            (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
        exact padicValNat_sub_le hp (by omega) hpow_n1 (by dsimp [L]; omega)
    _ = padicValNat p (Nat.factorial (k + 1)) := sum_padicValNat_succ_eq_fac hp (k + 1)
    _ ≤ L := Nat.le_succ _

