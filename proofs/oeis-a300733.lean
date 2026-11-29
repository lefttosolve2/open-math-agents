import OMAStatements.S_oeis_a300733
import Mathlib

open PowerSeries
open scoped PowerSeries

private theorem power_coeff_dvd (B : PowerSeries ℤ) (n p d : ℕ) (hp : n ∣ p) :
    (n : ℤ) ∣ (d : ℤ) * coeff d (B^p) := by
  cases d with
  | zero => simp
  | succ d =>
    have h := congrArg (coeff d) (derivative_pow (R := ℤ) B p)
    rw [coeff_derivative, mul_assoc, ← map_natCast (C (R := ℤ)), coeff_C_mul] at h
    have hd : (n : ℤ) ∣ (p : ℤ) *
        coeff d (B^(p-1) * derivative ℤ B) :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hp) _
    rw [← h] at hd
    simpa [mul_comm] using hd

theorem OMA.solution : type_of% @OMA.S_oeis_a300733.main := by
  intro A hA _ hz n hn
  let B := Ring.inverse A
  have hB : constantCoeff B = 1 := by
    have hunit : IsUnit A := isUnit_iff_constantCoeff.mpr (by rw [hA]; exact isUnit_one)
    have h := congrArg (constantCoeff (R := ℤ)) (Ring.mul_inverse_cancel A hunit)
    change constantCoeff (A*B) = constantCoeff 1 at h
    simpa [hA] using h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · simp [hn1]
    have hN : 1 < n := by omega
    have hsubst : HasSubst (X * B^(3*n)) := HasSubst.of_constantCoeff_zero' (by simp)
    have h := hz n hN
    change coeff n (A.subst (X * B^(3*n))) = 0 at h
    rw [coeff_subst' hsubst] at h
    have hcoeff (j : ℕ) :
        coeff n ((X * B^(3*n))^j) =
          if j ≤ n then coeff (n-j) (B^(3*n*j)) else 0 := by
      rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
    simp_rw [smul_eq_mul, hcoeff] at h
    have hs : Function.support (fun j : ℕ =>
        coeff j A * (if j ≤ n then coeff (n-j) (B^(3*n*j)) else 0)) ⊆
        ↑(Finset.range (n+1)) := by
      intro j hj
      show j ∈ Finset.range (n+1)
      by_contra hj'
      have hk : ¬ j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj'
      exact hj (by simp [hk])
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_range_succ] at h
    simp only [le_rfl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow, hB,
      one_pow, mul_one] at h
    have hd : (n : ℤ) ∣ ∑ j ∈ Finset.range n,
        coeff j A * (if j ≤ n then coeff (n-j) (B^(3*n*j)) else 0) := by
      apply Finset.dvd_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      rw [if_pos hjn.le]
      by_cases hj0 : j = 0
      · subst j
        simp [coeff_one, show n ≠ 0 by omega]
      have hp : n ∣ 3*n*j := ⟨3*j, by ring⟩
      let c := coeff (n-j) (B^(3*n*j))
      have h1 : (n : ℤ) ∣ ((n-j : ℕ) : ℤ)*c := power_coeff_dvd B n _ _ hp
      have h2 : (n : ℤ) ∣ (j : ℤ)*c := by
        have h3 : (n : ℤ) ∣ (n : ℤ)*c := dvd_mul_right _ _
        have he : (n : ℤ)*c - ((n-j : ℕ) : ℤ)*c = (j : ℤ)*c := by
          rw [Int.ofNat_sub hjn.le]
          ring
        rw [← he]
        exact dvd_sub h3 h1
      obtain ⟨w,hw⟩ := ih j hjn (by omega)
      change (n : ℤ) ∣ coeff j A * c
      rw [hw, mul_assoc, mul_comm w c, ← mul_assoc]
      exact dvd_mul_of_dvd_left h2 _
    have he : coeff n A = - ∑ j ∈ Finset.range n,
        coeff j A * (if j ≤ n then coeff (n-j) (B^(3*n*j)) else 0) := by omega
    rw [he, dvd_neg]
    exact hd