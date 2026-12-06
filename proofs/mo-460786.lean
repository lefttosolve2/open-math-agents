import OMAStatements.S_mo_460786
import Mathlib

open PowerSeries OMA.S_mo_460786

private noncomputable def F : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => derivative (R := ℚ) (rhs * F n)

private lemma pc (f : PowerSeries ℚ) (q : ℕ) :
    (q.factorial : ℚ) * coeff q (exp ℚ * f) = ∑ j ∈ Finset.range (q + 1), (q.choose j : ℚ) * ((j.factorial : ℚ) * coeff j f) := by
  rw [mul_comm (exp ℚ) f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hfac : (q.choose j : ℚ) * (j.factorial : ℚ) * ((q - j).factorial : ℚ) = (q.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hz : ((q - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (q - j)
  rw [coeff_exp]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; field_simp; rw [← hfac]; ring

private lemma cF (n q : ℕ) : (q.factorial : ℚ) * coeff q (F n) = (R n q : ℚ) := by
  induction n generalizing q with
  | zero => rcases q with _ | q <;> simp [F, R, coeff_one]
  | succ n ih =>
    rw [F, coeff_derivative, rhs, add_mul, one_mul, mul_assoc, map_add, coeff_succ_X_mul]; push_cast [R]
    have hfact : ((q + 1).factorial : ℚ) = (q + 1) * (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_succ q
    rw [← ih (q + 1), hfact]; have hp := pc (F n) q; simp_rw [ih] at hp; rw [← hp]; ring

theorem OMA.solution : type_of% @OMA.S_mo_460786.main := fun A hA hDiff n => by
  have hSub : HasSubst A := .of_constantCoeff_zero' hA
  have cs (f : PowerSeries ℚ) : constantCoeff (f.subst A) = f.constantCoeff := by
    show MvPowerSeries.constantCoeff (f.subst A) = _
    rw [constantCoeff_subst hSub, finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff_apply]
    · intro d hd; rw [map_pow, show MvPowerSeries.constantCoeff A = 0 from hA, zero_pow hd, smul_zero]
  have iter (k : ℕ) : ((derivative (R := ℚ) : PowerSeries ℚ → PowerSeries ℚ)^[k + 1]) A = (rhs * F k).subst A := by
    induction k with
    | zero => simpa [F] using hDiff
    | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_subst hSub, hDiff, F, subst_mul hSub, mul_comm]
  rw [← constantCoeff_iterate_derivative, iter, cs, map_mul, show constantCoeff rhs = 1 by simp [rhs], one_mul, ← coeff_zero_eq_constantCoeff_apply]
  simpa using (cF n 0).symm
