import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H1
-- Credit: @drdedge

/-!
If `p ^ (k + 1) ∣ n + 1` and `k < n`, then for every `i ≤ k` the `p`-adic valuation of `n - i`
equals that of `i + 1`, so `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1` by Legendre's formula.
-/

namespace OMA396R2H2R2H1

private lemma lt_two_pow_self_aux (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := lt_two_pow_self_aux (k + 1)
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

lemma small_sum_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e]
  have hsum_eq :
      (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by
      rw [Finset.mem_range] at hi
      omega
    exact valuation_sub_eq_of_pow_dvd hp hik hkn hdvd
  rw [hsum_eq, ← factorial_factorization_eq_sum (k + 1) p]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))

end OMA396R2H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2.H1 := by
  intro p k n hp hkn hdvd
  exact OMA396R2H2R2H1.small_sum_le hp hkn hdvd
