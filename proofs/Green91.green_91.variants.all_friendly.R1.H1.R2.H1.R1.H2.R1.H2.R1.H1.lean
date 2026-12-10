import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1`

Elementary proof of the near-boundary binomial square-sum bound:
`∑ k ∈ (range (m + 1)).filter (fun k => k < m / 100 ∨ m - m / 100 < k), (m.choose k : ℝ)^2 ≤ (6 / 5)^m`
for all sufficiently large `m`.

Using the binomial theorem `(1 + 1 / 99)^m`, every `k ≤ m / 100` (and symmetrically `k > m - m / 100`)
satisfies `C(m, k) ≤ (100 / 99)^m * 99^(m / 100)`, whose square is at most
`((100 / 99)^100)^2 * (29 / 25)^m`. Summing over at most `m + 1` terms is eventually dominated
by `(6 / 5)^m = (30 / 29)^m * (29 / 25)^m` via the quadratic binomial lower bound on `(1 + 1 / 29)^m`.
-/

namespace Green91NearBinomial

open Finset Filter

private lemma choose_le_of_le_div_hundred {m k : ℕ} (hk : k ≤ m / 100) :
    (m.choose k : ℝ) ≤ ((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ (m / 100) := by
  have hkm : k ≤ m := hk.trans (Nat.div_le_self m 100)
  have hmem : k ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hkm)
  have hbinom : ((100 : ℝ) / 99) ^ m =
      ∑ j ∈ range (m + 1), ((1 : ℝ) / 99) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by
    rw [show ((100 : ℝ) / 99) = (1 : ℝ) / 99 + 1 by norm_num, add_pow]
  have hterm : ((1 : ℝ) / 99) ^ k * (m.choose k : ℝ) ≤ ((100 : ℝ) / 99) ^ m := by
    rw [hbinom]
    simpa only [one_pow, mul_one] using
      Finset.single_le_sum (f := fun j => ((1 : ℝ) / 99) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
        (fun j _ => by positivity) hmem
  have hpow : ((1 : ℝ) / 99) ^ (m / 100) ≤ ((1 : ℝ) / 99) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  have hmul : ((1 : ℝ) / 99) ^ (m / 100) * (m.choose k : ℝ) ≤ ((100 : ℝ) / 99) ^ m :=
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hterm
  have h99pos : (0 : ℝ) < (99 : ℝ) ^ (m / 100) := by positivity
  have hinv : ((1 : ℝ) / 99) ^ (m / 100) * (99 : ℝ) ^ (m / 100) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (m.choose k : ℝ) = (((1 : ℝ) / 99) ^ (m / 100) * (m.choose k : ℝ)) * (99 : ℝ) ^ (m / 100) := by
      rw [mul_right_comm, hinv, one_mul]
    _ ≤ ((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ (m / 100) :=
      mul_le_mul_of_nonneg_right hmul h99pos.le

private lemma base_ineq : ((100 : ℝ) / 99) ^ 200 * (99 : ℝ) ^ 2 ≤ ((29 : ℝ) / 25) ^ 100 := by
  norm_num

private lemma choose_sq_le_near {m k : ℕ} (hkm : k ≤ m)
    (hk : k < m / 100 ∨ m - m / 100 < k) :
    (m.choose k : ℝ) ^ 2 ≤ ((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m := by
  have h1 : (m.choose k : ℝ) ≤ ((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ (m / 100) := by
    rcases hk with hlt | hgt
    · exact choose_le_of_le_div_hundred hlt.le
    · rw [← Nat.choose_symm hkm]
      exact choose_le_of_le_div_hundred (by omega)
  have hsq : (m.choose k : ℝ) ^ 2 ≤ (((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ (m / 100)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  set q := m / 100
  set r := m % 100
  have hqr : 100 * q + r = m := Nat.div_add_mod m 100
  have hr : r ≤ 100 := (Nat.mod_lt m (by norm_num)).le
  have hdecomp : (((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ q) ^ 2 =
      ((100 : ℝ) / 99) ^ (2 * r) * (((100 : ℝ) / 99) ^ 200 * (99 : ℝ) ^ 2) ^ q := by
    rw [← hqr, pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 100 * q * 2 = 200 * q by omega, show q * 2 = 2 * q by omega,
      show r * 2 = 2 * r by omega, pow_mul, pow_mul, pow_mul, mul_right_comm, mul_comm]
  have hr_le : ((100 : ℝ) / 99) ^ (2 * r) ≤ ((100 : ℝ) / 99) ^ 200 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hq_le : (((100 : ℝ) / 99) ^ 200 * (99 : ℝ) ^ 2) ^ q ≤ ((29 : ℝ) / 25) ^ (100 * q) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) base_ineq q
  have hm_le : ((29 : ℝ) / 25) ^ (100 * q) ≤ ((29 : ℝ) / 25) ^ m :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (m.choose k : ℝ) ^ 2 ≤ (((100 : ℝ) / 99) ^ m * (99 : ℝ) ^ q) ^ 2 := hsq
    _ = ((100 : ℝ) / 99) ^ (2 * r) * (((100 : ℝ) / 99) ^ 200 * (99 : ℝ) ^ 2) ^ q := hdecomp
    _ ≤ ((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m :=
      mul_le_mul hr_le (hq_le.trans hm_le) (by positivity) (by positivity)

private lemma pow_thirty_div_twenty_nine_ge {m : ℕ} (hm : 2 ≤ m) :
    ((m.choose 2 : ℝ) * ((1 : ℝ) / 29) ^ 2) ≤ ((30 : ℝ) / 29) ^ m := by
  have hmem : 2 ∈ range (m + 1) := mem_range.mpr (by omega)
  have hbinom : ((30 : ℝ) / 29) ^ m =
      ∑ j ∈ range (m + 1), ((1 : ℝ) / 29) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by
    rw [show ((30 : ℝ) / 29) = (1 : ℝ) / 29 + 1 by norm_num, add_pow]
  rw [hbinom]
  simpa only [one_pow, mul_one, one_mul, mul_comm] using
    Finset.single_le_sum (f := fun j => ((1 : ℝ) / 29) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
      (fun j _ => by positivity) hmem

end Green91NearBinomial

theorem OMA.solution :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  open Finset Filter in
  refine Filter.eventually_atTop.mpr ⟨50000, fun m hm => ?_⟩
  let near := (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k)
  have hsum : (∑ k ∈ near, (m.choose k : ℝ) ^ 2) ≤
      (near.card : ℝ) * (((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m) := by
    calc
      (∑ k ∈ near, (m.choose k : ℝ) ^ 2)
        ≤ ∑ _k ∈ near, (((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m) :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_filter.mp hk
            exact Green91NearBinomial.choose_sq_le_near
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.1)) hk'.2
      _ = (near.card : ℝ) * (((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m) := by simp
  have hcard : (near.card : ℝ) ≤ (m + 1 : ℝ) := by
    have h1 : near.card ≤ (range (m + 1)).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  have hc0 : ((100 : ℝ) / 99) ^ 200 ≤ 8 := by norm_num
  have hquad : (m + 1 : ℝ) * 8 ≤ ((30 : ℝ) / 29) ^ m := by
    have h1 := Green91NearBinomial.pow_thirty_div_twenty_nine_ge (by omega : 2 ≤ m)
    have hch : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have h2 : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have h2r : (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hm1 : 1 ≤ m := by omega
        simpa [Nat.cast_sub hm1] using congrArg (fun x : ℕ => (x : ℝ)) h2
      linarith
    rw [hch] at h1
    have hmR : (50000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hprod : ((30 : ℝ) / 29) ^ m * ((29 : ℝ) / 25) ^ m = ((6 : ℝ) / 5) ^ m := by
    rw [← mul_pow]
    norm_num
  calc
    (∑ k ∈ near, (m.choose k : ℝ) ^ 2)
      ≤ (near.card : ℝ) * (((100 : ℝ) / 99) ^ 200 * ((29 : ℝ) / 25) ^ m) := hsum
    _ ≤ (m + 1 : ℝ) * (8 * ((29 : ℝ) / 25) ^ m) := by gcongr
    _ = ((m + 1 : ℝ) * 8) * ((29 : ℝ) / 25) ^ m := by ring
    _ ≤ ((30 : ℝ) / 29) ^ m * ((29 : ℝ) / 25) ^ m :=
      mul_le_mul_of_nonneg_right hquad (by positivity)
    _ = ((6 : ℝ) / 5) ^ m := hprod
