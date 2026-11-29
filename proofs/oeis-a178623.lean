import OMAStatements.S_oeis_a178623
import Mathlib

namespace OMA.Proof_oeis_a178623

open Polynomial Finset OMA.S_oeis_a178623

private lemma invBernoulli_eq (j : ℕ) : invBernoulli j = (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := by
  unfold invBernoulli
  have hinv_coeff : PowerSeries.coeff j (bernoulliPowerSeries ℚ)⁻¹ =
      (1 : ℚ) / ((j + 1).factorial : ℚ) := by
    have hpow : bernoulliPowerSeries ℚ *
        PowerSeries.mk (fun k => (1 : ℚ) / ((k + 1).factorial : ℚ)) = 1 := by
      ext k
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (bernoulliPowerSeries ℚ) *
            PowerSeries.coeff b (PowerSeries.mk (fun m => (1 : ℚ) / ((m + 1).factorial : ℚ)))) k]
      have hsum : ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (bernoulliPowerSeries ℚ) *
            PowerSeries.coeff (k - i) (PowerSeries.mk (fun m => (1 : ℚ) / ((m + 1).factorial : ℚ))) =
          (∑ i ∈ Finset.range (k + 1),
            ((k + 1).choose i : ℚ) * _root_.bernoulli i) / ((k + 1).factorial : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [PowerSeries.coeff_mk]
        simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
          RingHom.id_apply]
        have hch : ((k + 1).choose i : ℚ) * (i.factorial : ℚ) * ((k + 1 - i).factorial : ℚ) =
            ((k + 1).factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ k + 1 by omega)
          exact_mod_cast h
        have hsub : k - i + 1 = k + 1 - i := by omega
        rw [hsub]
        have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hki_ne : ((k + 1 - i).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1 - i))
        have hk1_ne : ((k + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        field_simp [hi_ne, hki_ne, hk1_ne]
        rw [← hch]
        ring
      rw [hsum]
      cases k with
      | zero => simp
      | succ m =>
        have hsum0 : ∑ i ∈ Finset.range (m + 1 + 1),
            ((m + 1 + 1).choose i : ℚ) * _root_.bernoulli i = 0 := by
          have h := _root_.sum_bernoulli (m + 2)
          rw [if_neg (by omega)] at h
          exact h
        rw [hsum0, zero_div]
        simp
    have hu : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) ≠ 0 := by
      simp [bernoulliPowerSeries]
    have heq : (bernoulliPowerSeries ℚ)⁻¹ =
        PowerSeries.mk (fun k => (1 : ℚ) / ((k + 1).factorial : ℚ)) := by
      have h1 := congrArg (fun x => (bernoulliPowerSeries ℚ)⁻¹ * x) hpow
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hu, one_mul, mul_one] at h1
      exact h1.symm
    rw [heq, PowerSeries.coeff_mk]
  rw [hinv_coeff, Nat.factorial_succ]
  push_cast
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hj, hj1]

private lemma invBernoulliPoly_coeff (n m : ℕ) (hm : m ≤ n) :
    (invBernoulliPoly n).coeff m = ((n + 1).choose m : ℚ) / ((n + 1 : ℕ) : ℚ) := by
  unfold invBernoulliPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ range (n + 1),
      (monomial (n - j) ((n.choose j : ℚ) * invBernoulli j)).coeff m =
        if j = n - m then (n.choose (n - m) : ℚ) * invBernoulli (n - m) else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_monomial]
    by_cases hjm : j = n - m
    · subst hjm
      rw [if_pos (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg hjm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : n - m ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [if_pos hmem, invBernoulli_eq]
  have hsub : n - m + 1 = n + 1 - m := by omega
  rw [hsub]
  have hch : (n.choose (n - m)) * (n + 1) = (n + 1).choose m * (n + 1 - m) := by
    rw [Nat.choose_symm hm]
    have h1 := Nat.choose_mul_succ_eq n m
    have h2 : (n + 1).choose m * (n + 1 - m) = (n + 1).choose (m) * (n + 1 - m) := rfl
    have h3 : n.choose m * (n + 1) = (n + 1).choose m * (n + 1 - m) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hm
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n + 1 by omega)
      have hmul : n.choose m * (n + 1) * m.factorial * (n - m).factorial =
          (n + 1).choose m * (n + 1 - m) * m.factorial * (n - m).factorial := by
        have hstep1 : (n + 1 - m) * (n - m).factorial = (n + 1 - m).factorial := by
          rw [show n + 1 - m = (n - m) + 1 by omega, Nat.factorial_succ]
        calc n.choose m * (n + 1) * m.factorial * (n - m).factorial
            = (n.choose m * m.factorial * (n - m).factorial) * (n + 1) := by ring
          _ = n.factorial * (n + 1) := by rw [hfac]
          _ = (n + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
          _ = (n + 1).choose m * m.factorial * (n + 1 - m).factorial := hfac1.symm
          _ = (n + 1).choose m * m.factorial * ((n + 1 - m) * (n - m).factorial) := by rw [hstep1]
          _ = (n + 1).choose m * (n + 1 - m) * m.factorial * (n - m).factorial := by ring
      have hpos : 0 < m.factorial * (n - m).factorial :=
        Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n - m))
      have hmul' : n.choose m * (n + 1) * (m.factorial * (n - m).factorial) =
          (n + 1).choose m * (n + 1 - m) * (m.factorial * (n - m).factorial) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hmul'
    exact h3
  have hch_q : (n.choose (n - m) : ℚ) * ((n + 1 : ℕ) : ℚ) =
      ((n + 1).choose m : ℚ) * ((n + 1 - m : ℕ) : ℚ) := by
    exact_mod_cast hch
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((n + 1 - m : ℕ) : ℚ) ≠ 0 := by
    have : 0 < n + 1 - m := by omega
    exact_mod_cast Nat.ne_of_gt this
  field_simp [h1, h2]
  linarith [hch_q]

lemma main_proof :
    ∀ n : ℕ, (n + 1 = 1 ∨ Nat.Prime (n + 1)) →
      T n 0 = n + 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → T n m = 1 := by
  intro n hn
  constructor
  · unfold T
    rw [invBernoulliPoly_coeff n 0 (Nat.zero_le n), Nat.choose_zero_right, Nat.cast_one]
    simpa [one_div] using Rat.inv_natCast_den (n + 1)
  · intro m hm1 hmn
    rcases hn with h1 | hp
    · omega
    · unfold T
      rw [invBernoulliPoly_coeff n m hmn]
      have hdvd : n + 1 ∣ (n + 1).choose m :=
        hp.dvd_choose_self (by omega) (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.cast_mul]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hne]
      exact Rat.den_natCast q

end OMA.Proof_oeis_a178623

theorem OMA.solution : type_of% @OMA.S_oeis_a178623.main :=
  OMA.Proof_oeis_a178623.main_proof
