import OMAStatements.S_mo_295150
import Mathlib

/-!
# Proof of `OMA.S_mo_295150.main`

We compute the partial derivatives of each of the four invariants (`v`, `w`, `t + u * v`, and
`x^2 + y^2 + z^2 + 2*w*t*u + v*w*u^2`) via `Derivation.leibniz` and `pderiv_X`, expand each of
the six vector fields `fields 0` .. `fields 5` explicitly, and verify all 24 combinations by
`forall_fin6`, `forall_fin4`, `simp [Fin.ext_iff]`, and `ring`.
-/

namespace OMA.P_mo_295150

open OMA.S_mo_295150 MvPolynomial

private lemma pderiv_sq (k : Fin 7) (a : MvPolynomial (Fin 7) ℝ) :
    pderiv k (a ^ 2) = 2 * a * pderiv k a := by
  rw [sq, Derivation.leibniz]
  ring

private lemma pderiv_two_mul (k : Fin 7) (a : MvPolynomial (Fin 7) ℝ) :
    pderiv k (2 * a) = 2 * pderiv k a := by
  rw [two_mul, map_add, ← two_mul]

private lemma pderiv_var (k m : Fin 7) :
    pderiv k (X m : MvPolynomial (Fin 7) ℝ) = if k = m then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  by_cases h : k = m
  · simp [h]
  · simp [h, Ne.symm h]

private lemma pderiv_v (k : Fin 7) :
    pderiv k v = if k = 2 then 1 else 0 :=
  pderiv_var k 2

private lemma pderiv_w (k : Fin 7) :
    pderiv k w = if k = 3 then 1 else 0 :=
  pderiv_var k 3

private lemma pderiv_s (k : Fin 7) :
    pderiv k (t + u * v) =
      (if k = 0 then 1 else 0) + u * (if k = 2 then 1 else 0) + (if k = 1 then 1 else 0) * v := by
  rw [map_add, Derivation.leibniz]
  simp only [t, u, v, pderiv_var]
  ring

private lemma pderiv_r2 (k : Fin 7) :
    pderiv k (x ^ 2 + y ^ 2 + z ^ 2 + 2 * w * t * u + v * w * u ^ 2) =
      2 * x * (if k = 4 then 1 else 0) +
      2 * y * (if k = 5 then 1 else 0) +
      2 * z * (if k = 6 then 1 else 0) +
      2 * w * t * (if k = 1 then 1 else 0) +
      2 * w * (if k = 0 then 1 else 0) * u +
      2 * (if k = 3 then 1 else 0) * t * u +
      v * w * (2 * u * (if k = 1 then 1 else 0)) +
      v * (if k = 3 then 1 else 0) * u ^ 2 +
      (if k = 2 then 1 else 0) * w * u ^ 2 := by
  rw [map_add, map_add, map_add, map_add, pderiv_sq, pderiv_sq, pderiv_sq]
  rw [Derivation.leibniz (pderiv k) (2 * w * t) u]
  rw [Derivation.leibniz (pderiv k) (2 * w) t, pderiv_two_mul]
  rw [Derivation.leibniz (pderiv k) (v * w) (u ^ 2), pderiv_sq]
  rw [Derivation.leibniz (pderiv k) v w]
  simp only [t, u, v, w, x, y, z, pderiv_var]
  ring

private lemma act_row0 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 0) P = z * pderiv 5 P + (-y) * pderiv 6 P := by
  simp only [act, Fin.sum_univ_seven]
  change (0 : MvPolynomial (Fin 7) ℝ) * pderiv 0 P + 0 * pderiv 1 P + 0 * pderiv 2 P +
    0 * pderiv 3 P + 0 * pderiv 4 P + z * pderiv 5 P + (-y) * pderiv 6 P = _
  ring

private lemma act_row1 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 1) P = (-z) * pderiv 4 P + x * pderiv 6 P := by
  simp only [act, Fin.sum_univ_seven]
  change (0 : MvPolynomial (Fin 7) ℝ) * pderiv 0 P + 0 * pderiv 1 P + 0 * pderiv 2 P +
    0 * pderiv 3 P + (-z) * pderiv 4 P + 0 * pderiv 5 P + x * pderiv 6 P = _
  ring

private lemma act_row2 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 2) P = y * pderiv 4 P + (-x) * pderiv 5 P := by
  simp only [act, Fin.sum_univ_seven]
  change (0 : MvPolynomial (Fin 7) ℝ) * pderiv 0 P + 0 * pderiv 1 P + 0 * pderiv 2 P +
    0 * pderiv 3 P + y * pderiv 4 P + (-x) * pderiv 5 P + 0 * pderiv 6 P = _
  ring

private lemma act_row3 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 3) P = (x * v) * pderiv 0 P + (-x) * pderiv 1 P + (w * t) * pderiv 4 P := by
  simp only [act, Fin.sum_univ_seven]
  change (x * v) * pderiv 0 P + (-x) * pderiv 1 P + 0 * pderiv 2 P + 0 * pderiv 3 P +
    (w * t) * pderiv 4 P + 0 * pderiv 5 P + 0 * pderiv 6 P = _
  ring

private lemma act_row4 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 4) P = (y * v) * pderiv 0 P + (-y) * pderiv 1 P + (w * t) * pderiv 5 P := by
  simp only [act, Fin.sum_univ_seven]
  change (y * v) * pderiv 0 P + (-y) * pderiv 1 P + 0 * pderiv 2 P + 0 * pderiv 3 P +
    0 * pderiv 4 P + (w * t) * pderiv 5 P + 0 * pderiv 6 P = _
  ring

private lemma act_row5 (P : MvPolynomial (Fin 7) ℝ) :
    act (fields 5) P = (z * v) * pderiv 0 P + (-z) * pderiv 1 P + (w * t) * pderiv 6 P := by
  simp only [act, Fin.sum_univ_seven]
  change (z * v) * pderiv 0 P + (-z) * pderiv 1 P + 0 * pderiv 2 P + 0 * pderiv 3 P +
    0 * pderiv 4 P + 0 * pderiv 5 P + (w * t) * pderiv 6 P = _
  ring

private lemma inv0 : invariants 0 = v := rfl
private lemma inv1 : invariants 1 = w := rfl
private lemma inv2 : invariants 2 = t + u * v := rfl
private lemma inv3 : invariants 3 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * w * t * u + v * w * u ^ 2 := rfl

private lemma forall_fin4 (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j := by
  intro j; fin_cases j <;> assumption

private lemma forall_fin6 (P : Fin 6 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i; fin_cases i <;> assumption

end OMA.P_mo_295150

/-- Complete proof of `OMA.S_mo_295150.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  open OMA.S_mo_295150 OMA.P_mo_295150 in
  refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 _ ?_ ?_ ?_ ?_ <;>
    simp only [inv0, inv1, inv2, inv3, act_row0, act_row1, act_row2, act_row3, act_row4, act_row5,
      pderiv_v, pderiv_w, pderiv_s, pderiv_r2, Fin.reduceEq, ↓reduceIte] <;>
    ring
