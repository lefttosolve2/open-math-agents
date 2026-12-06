import OMAStatements.S_mo_396048
import Mathlib

/-!
# Reducible `f(t^2)` examples over `ℚ` (MathOverflow 396048)

1. `X - 1` is irreducible over `ℚ`, while `(X - 1).comp (X^2) = (X - 1)(X + 1)` is reducible.
2. `X^2 + 4` is irreducible over `ℚ` (degree 2 with no rational roots), while
   `(X^2 + 4).comp (X^2) = (X^2 + 2X + 2)(X^2 - 2X + 2)` is reducible.
-/

open Polynomial

private lemma not_irreducible_of_mul_nonunit {p q r : ℚ[X]} (heq : p = q * r)
    (hq : q.natDegree ≠ 0) (hr : r.natDegree ≠ 0) : ¬ Irreducible p := by
  intro hirr
  rcases hirr.isUnit_or_isUnit heq with hqu | hru
  · exact hq (Polynomial.natDegree_eq_zero_of_isUnit hqu)
  · exact hr (Polynomial.natDegree_eq_zero_of_isUnit hru)

private lemma isUnit_of_natDegree_zero {p : ℚ[X]} (hp0 : p ≠ 0) (hd : p.natDegree = 0) :
    IsUnit p := by
  have heq : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [heq, h, map_zero])
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Polynomial.irreducible_X_sub_C (1 : ℚ)
  · have hfac : (X - C 1 : ℚ[X]).comp (X ^ 2) = (X - 1) * (X + 1) := by
      simp
      ring
    refine not_irreducible_of_mul_nonunit hfac ?_ ?_
    · have : (X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
    · have : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
  · have hdeg2 : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hp0 : (X ^ 2 + C 4 : ℚ[X]) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg2; omega
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
      have hadd : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
      by_cases ha_deg : a.natDegree = 0
      · left; exact isUnit_of_natDegree_zero ha0 ha_deg
      · by_cases hb_deg : b.natDegree = 0
        · right; exact isUnit_of_natDegree_zero hb0 hb_deg
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have heq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
          have hc1 : a.coeff 1 ≠ 0 := by
            intro h
            have h0 : a = C (a.coeff 0) := by simpa [h] using heq
            have hdeg0 : a.natDegree = 0 := by rw [h0]; simp
            omega
          let r : ℚ := -a.coeff 0 / a.coeff 1
          have har : a.eval r = 0 := by
            rw [heq]
            simp only [eval_add, eval_mul, eval_C, eval_X, r]
            field_simp [hc1]
            ring
          have hpr : (X ^ 2 + C 4 : ℚ[X]).eval r = 0 := by
            rw [hab, eval_mul, har, zero_mul]
          simp only [eval_add, eval_pow, eval_X, eval_C] at hpr
          nlinarith [sq_nonneg r]
  · have hfac : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
        (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
      simp [map_ofNat]
      ring
    refine not_irreducible_of_mul_nonunit hfac ?_ ?_
    · have : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    · have : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
  · simp [map_ofNat]
    ring
