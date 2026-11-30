import OMAStatements.S_mo_88524
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_88524.main := by
  intro p d hp hd
  constructor
  · have hg : (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) =
        ∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, map_pow]
    rw [hg]
    have hgeo := geom_sum_mul (C (p : ℤ) * X) d
    have hx : C ((p : ℤ) ^ d) * X * X ^ (d - 1) = (C (p : ℤ) * X) ^ d := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [mul_pow, map_pow, Nat.add_sub_cancel, pow_succ X e]
      ring
    rw [hx]
    linear_combination (-1 : ℤ[X]) * hgeo
  · intro U V h
    have key : ∀ k, U.coeff (k + 1) = (p : ℤ) * U.coeff k - (p : ℤ) ^ d * V.coeff k := by
      intro k
      have h1 := congrArg (fun q : ℤ[X] => q.coeff (k + 1)) h
      simp only [sub_mul, one_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_one, Nat.succ_ne_zero, if_false] at h1
      linarith
    have key0 : U.coeff 0 = 1 := by
      have h1 := congrArg (fun q : ℤ[X] => q.coeff 0) h
      simp only [sub_mul, one_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
        coeff_one_zero, mul_zero, sub_zero, add_zero] at h1
      exact h1
    have hdiv : ∀ k, ((p : ℤ) ^ d) ∣ U.coeff k - (p : ℤ) ^ k := by
      intro k
      induction k with
      | zero => rw [key0]; simp
      | succ k ih =>
        rw [key k]
        obtain ⟨m, hm⟩ := ih
        exact ⟨p * m - V.coeff k, by rw [pow_succ]; linear_combination (p : ℤ) * hm⟩
    have hu : U.coeff (d - 1) ≠ 0 := by
      intro h0
      have h2 := hdiv (d - 1)
      rw [h0, zero_sub, dvd_neg] at h2
      have hpos : (0 : ℤ) < (p : ℤ) ^ (d - 1) := by positivity
      have hle := Int.le_of_dvd hpos h2
      have hlt : (p : ℤ) ^ (d - 1) < (p : ℤ) ^ d :=
        pow_lt_pow_right₀ (by exact_mod_cast hp) (by omega)
      linarith
    refine ⟨le_natDegree_of_ne_zero hu, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hv0 : ∀ k, d - 1 ≤ k → V.coeff k = 0 := fun k hk =>
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hpow : ∀ j, U.coeff (d - 1 + j) = (p : ℤ) ^ j * U.coeff (d - 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show d - 1 + (j + 1) = (d - 1 + j) + 1 by omega, key, hv0 _ (by omega), ih]
        ring
    have hz := hpow (U.natDegree + 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hz
    have hp0 : (p : ℤ) ^ (U.natDegree + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show p ≠ 0 by omega))
    exact hu ((mul_eq_zero.mp hz.symm).resolve_left hp0)
