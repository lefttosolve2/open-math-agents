import OMAStatements.S_mo_335398
import Mathlib

open Finset PowerSeries OMA.S_mo_335398

lemma c0 {A : Type*} [CommRing A] [Algebra ℚ A] (L : PowerSeries A) (h : constantCoeff L = 0) :
    coeff 0 ((PowerSeries.exp A).subst L) = 1 := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [h, hd]

lemma subX (f : PowerSeries ℚ) : f.subst (X : PowerSeries ℚ) = f := by
  ext e
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' constantCoeff_X), finsum_eq_single _ e]
  · simp [coeff_X_pow]
  · intro d hd
    simp [coeff_X_pow, Ne.symm hd]

lemma sl {K : Type*} [Field K] [CharZero K] (p : ℕ → K) : constantCoeff (schurLog p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, schurLog, coeff_mk, if_pos rfl]

lemma one0 {K : Type*} [Field K] [CharZero K] (p : ℕ → K) : coeff 0 (oneRow p) = 1 :=
  c0 _ (sl p)

lemma grec {K : Type*} [Field K] [CharZero K] (p : ℕ → K) (m : ℕ) :
    coeff (m+1) (oneRow p) * ((m:K)+1)
      = ∑ j ∈ range (m+1), p (j+1) * coeff (m-j) (oneRow p) := by
  have hs : HasSubst (schurLog p) := HasSubst.of_constantCoeff_zero' (sl p)
  have hD : derivative K (oneRow p) = derivative K (schurLog p) * oneRow p := by
    rw [oneRow, derivative_subst hs, derivative_exp, mul_comm]
  rw [← coeff_derivative, hD, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (derivative K (schurLog p)) * coeff b (oneRow p))]
  refine sum_congr rfl fun j _ => ?_
  have : (j:K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [coeff_derivative, schurLog, coeff_mk, if_neg (Nat.succ_ne_zero j), Nat.cast_add_one,
    div_mul_cancel₀ _ this]

lemma raise_it {K : Type*} [Field K] [CharZero K] (W : ℕ → K) (hW : ∀ n, W n ≠ 0)
    (f : PowerSeries K) (k : ℕ) :
    ∀ n, k ≤ n → coeff n ((raise W)^[k] f) = W n / W (n-k) * coeff (n-k) f := by
  induction k with
  | zero =>
    intro n _
    simp [hW n]
  | succ k ih =>
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
    rw [Function.iterate_succ_apply', raise, coeff_mk]
    dsimp only
    rw [ih d (by omega), Nat.add_sub_add_right, ← mul_assoc, div_mul_div_cancel₀ (hW d)]

theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  have hv : hvar ≠ 0 := by
    unfold hvar
    refine (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).2 ?_
    intro h
    simpa using congrArg (coeff 1) h
  refine ⟨?_, ?_, ?_, hv, ?_⟩
  · have hL : schurLog (fun j : ℕ => if j=1 then (1:ℚ) else 0) = X := by
      ext d
      rw [schurLog, coeff_mk, coeff_X]
      by_cases hd : d = 1
      · subst hd
        norm_num
      · simp [hd]
    ext n
    rw [wave, coeff_mk, oneRow, hL, subX]
    simp
  · intro h
    have := congrArg (coeff (0+1)) h
    rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative] at this
    simp [coeff_exp] at this
  · intro p f h
    have hL := sl p
    have hL' : schurLog p = C (1/2 : ℚ) * X^2 := by
      ext d
      simp only [schurLog, coeff_mk, coeff_C_mul, coeff_X_pow]
      by_cases hd : d = 2
      · subst hd
        norm_num [p]
      · simp [p, hd]
    have g2 : coeff 2 (oneRow p) = 1/2 := by
      rw [oneRow, coeff_subst' (HasSubst.of_constantCoeff_zero' hL), finsum_eq_single _ 1]
      · rw [hL']
        norm_num [coeff_exp, coeff_X_pow]
      · intro d hd
        rw [hL', mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow,
          if_neg (show (2:ℕ) ≠ 2*d by omega), mul_zero, smul_zero]
    have f0 : coeff 0 f = 1 := by
      simp only [f, wave, coeff_mk, pow_zero, mul_one, one_mul]
      exact one0 _
    have f2 : coeff (1+1) f = 1/8 := by
      change coeff 2 f = 1/8
      simp only [f, wave, coeff_mk, g2]
      norm_num
    have := congrArg (coeff (1+1)) h
    rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative,
      coeff_succ_X_mul 0, f0, f2] at this
    norm_num at this
  · intro q w p W
    have hW : ∀ n, W n ≠ 0 := by
      intro n
      change diagonal w n ≠ 0
      unfold diagonal
      refine (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).2 ?_
      intro h
      have h1 := c0 (potential w n) (by
        rw [← coeff_zero_eq_constantCoeff_apply, potential, coeff_mk, if_pos rfl])
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    ext n
    cases n with
    | zero => simp [hEuler, raisedSum]
    | succ m =>
      rw [hEuler, raisedSum, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_mk]
      have key : ∀ j ∈ range (m+1),
          (hvar * hvar⁻¹ ^ (j+1)) * p (j+1) * coeff (m+1) ((raise W)^[j+1] (wave p W hvar))
            = (hvar * W (m+1) * hvar⁻¹ ^ (m+1)) * (p (j+1) * coeff (m-j) (oneRow p)) := by
        intro j hj
        have hjm : j < m+1 := Finset.mem_range.1 hj
        rw [raise_it W hW (wave p W hvar) (j+1) (m+1) (by omega), Nat.add_sub_add_right,
          wave, coeff_mk]
        have e : hvar⁻¹ ^ (m+1) = hvar⁻¹ ^ (j+1) * hvar⁻¹ ^ (m-j) := by
          rw [← pow_add]
          congr 1
          omega
        have e2 : W (m+1) / W (m-j) * W (m-j) = W (m+1) := div_mul_cancel₀ _ (hW _)
        rw [e]
        linear_combination (hvar * hvar⁻¹ ^ (j+1) * p (j+1) * hvar⁻¹ ^ (m-j)
          * coeff (m-j) (oneRow p)) * e2
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← grec p m, wave, coeff_mk]
      ring
