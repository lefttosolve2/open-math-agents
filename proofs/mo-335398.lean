import OMAStatements.S_mo_335398
import Mathlib

namespace OMA.S_mo_335398
open Finset PowerSeries

lemma constCoeff_exp_subst {A : Type*} [CommRing A] [Algebra ℚ A] {a : PowerSeries A}
    (ha : constantCoeff a = 0) : constantCoeff ((PowerSeries.exp A).subst a) = 1 := by
  have h := constantCoeff_subst (HasSubst.of_constantCoeff_zero' ha) (PowerSeries.exp A)
  rw [finsum_eq_single _ 0] at h
  · have h2 : MvPowerSeries.constantCoeff (subst a (PowerSeries.exp A)) = 1 := by simpa using h
    exact h2
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff a = 0 := ha
    rw [map_pow, h0, zero_pow hd, smul_zero]

lemma constCoeff_schurLog {K : Type*} [Field K] (q : ℕ → K) : constantCoeff (schurLog q) = 0 := by
  simp [schurLog]

lemma coeff_zero_oneRow {K : Type*} [Field K] [CharZero K] (q : ℕ → K) : coeff 0 (oneRow q) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constCoeff_exp_subst (constCoeff_schurLog q)

lemma newton {K : Type*} [Field K] [CharZero K] (q : ℕ → K) (n : ℕ) :
    coeff (n+1) (oneRow q) * ((n:K)+1) =
      ∑ j ∈ range (n+1), q (j+1) * coeff (n-j) (oneRow q) := by
  have hd : derivative K (oneRow q) = derivative K (schurLog q) * oneRow q := by
    rw [oneRow, derivative_subst (HasSubst.of_constantCoeff_zero' (constCoeff_schurLog q)),
      derivative_exp, mul_comm]
  have h := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_derivative]
  congr 1
  simp only [schurLog, coeff_mk]
  rw [if_neg (Nat.succ_ne_zero j)]
  have : ((j+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast at this ⊢
  field_simp

lemma coeff_raise_iter {K : Type*} [Field K] (W : ℕ → K) (hW : ∀ d, W d ≠ 0) (f : PowerSeries K) (k : ℕ) :
    ∀ n, coeff n ((raise W)^[k] f) =
      if k ≤ n then W n / W (n-k) * coeff (n-k) f else 0 := by
  induction k with
  | zero =>
    intro n
    simp [hW n]
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [raise]
    | succ d =>
      have : coeff (d+1) (raise W ((raise W)^[k] f)) = W (d+1) / W d * coeff d ((raise W)^[k] f) := by
        simp [raise]
      rw [this, ih d]
      by_cases hk : k ≤ d
      · rw [if_pos hk, if_pos (Nat.succ_le_succ hk), Nat.succ_sub_succ]
        have := hW d
        field_simp
      · rw [if_neg hk, if_neg (by omega), mul_zero]

lemma key {K : Type*} [Field K] [CharZero K] (q W : ℕ → K) (h : K) (hW : ∀ d, W d ≠ 0) :
    hEuler h (wave q W h) = raisedSum q W h (wave q W h) := by
  ext n
  cases n with
  | zero => simp [hEuler, raisedSum]
  | succ m =>
    have hL : coeff (m+1) (hEuler h (wave q W h)) =
        h * (W (m+1) * h⁻¹ ^ (m+1) * coeff (m+1) (oneRow q) * ((m:K)+1)) := by
      rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
      simp [wave]
    rw [hL, mul_assoc (W (m+1) * h⁻¹ ^ (m+1)), newton, raisedSum, coeff_mk, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ m + 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_raise_iter W hW _ _ _, if_pos hj', Nat.succ_sub_succ]
    have e : h⁻¹ ^ (m+1) = h⁻¹ ^ (j+1) * h⁻¹ ^ (m-j) := by
      rw [← pow_add]
      congr 1
      omega
    have hWd := hW (m-j)
    simp only [wave, coeff_mk]
    rw [e]
    field_simp

lemma schurLog_one : schurLog (fun j : ℕ => if j=1 then (1:ℚ) else 0) = X := by
  ext d
  simp only [schurLog, coeff_mk, coeff_X]
  by_cases h0 : d = 0
  · subst h0; simp
  · by_cases h1 : d = 1
    · subst h1; simp
    · simp [h0, h1]

end OMA.S_mo_335398

theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  open OMA.S_mo_335398 PowerSeries in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext n
    simp [wave, oneRow, schurLog_one]
  · intro h
    have h1 := congrArg (coeff (0+1)) h
    rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, derivative_exp,
      coeff_zero_X_mul] at h1
    simp at h1
  · intro p f h
    have h2 := congrArg (coeff (1+1)) h
    rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_derivative] at h2
    have n0 := newton p 0
    have n1 := newton p 1
    have c0 := coeff_zero_oneRow p
    simp [p, c0] at n0 n1
    simp [f, wave, c0] at h2
    have n1' : coeff 2 (oneRow p) * (1 + 1) = 1 := n1
    generalize coeff 2 (oneRow p) = x at n1' h2
    linarith
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).mpr X_ne_zero
  · intro q w p W
    refine key p W hvar fun d => ?_
    have hc : constantCoeff ((PowerSeries.exp ℂ).subst (potential w d)) = 1 :=
      constCoeff_exp_subst (by simp [potential])
    refine (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).mpr ?_
    intro h0
    rw [h0] at hc
    simp at hc
