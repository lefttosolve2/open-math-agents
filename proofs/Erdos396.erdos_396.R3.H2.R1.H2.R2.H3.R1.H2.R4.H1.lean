import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R4.H1`

For `2 ≤ B` and `k < B`, `M = (k + 1)! * ∏_{q ≤ B, prime} q` is `B`-smooth, exceeds `k + 1`,
and satisfies `p ^ (padicValNat p (k + 1)! + 1) ∣ M ∣ n + 1` for every prime `p ≤ B`.
Consequently `padicValNat p (n - i) ≤ padicValNat p (i + 1)` for all `i ≤ k`, and summing over
`i ∈ range (k + 1)` gives `padicValNat p (k + 1)! ≤ padicValNat p (k + 1)! + 1`.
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4.H1 := by
  intro k B hB2 hkB
  let P := (range (B + 1)).filter Nat.Prime
  let M := (k + 1).factorial * ∏ q ∈ P, q
  have h2mem : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  have hP_ge2 : 2 ≤ ∏ q ∈ P, q :=
    Nat.le_of_dvd (Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos) (Finset.dvd_prod_of_mem _ h2mem)
  have hfac_ge : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
  have hM_gt : k + 1 < M := by
    have hmul : (k + 1) * 2 ≤ M := Nat.mul_le_mul hfac_ge hP_ge2
    omega
  refine ⟨hM_gt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hprim
    · have hle := hp.dvd_factorial.mp hfac
      omega
    · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq := mem_filter.mp hqP
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
      subst hpeq
      exact Nat.lt_succ_iff.mp (mem_range.mp hq.1)
  · intro t
    let n := M * (t + 1) - 1
    have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hkn : k < n := by dsimp [n]; omega
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    refine ⟨hkn, fun p hp hpB => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hfac_ne0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
    have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hp_dvd_P : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem _ hp_mem
    have hpow_fac : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial := pow_padicValNat_dvd
    have hpow_M : p ^ (padicValNat p (k + 1).factorial + 1) ∣ M := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hpow_fac hp_dvd_P
    have hpow_n1 : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      rw [hn1]
      exact hpow_M.trans (dvd_mul_right M (t + 1))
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

