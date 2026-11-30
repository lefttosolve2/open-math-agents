import OMAStatements.S_mo_105478
import Mathlib

-- Counterexample idea from https://mathoverflow.net/questions/105478:
-- Epstein's reply points to nonassociative commutative division algebras on R^2.
-- Here x * y = conj(x y) on C = R^2: it is commutative with no zero divisors,
-- but it has no two-sided identity.
namespace MO105478

def mul2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := by
  refine LinearMap.mk₂ ℝ
    (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
    ?_ ?_ ?_ ?_
  · intro x y z
    ext i
    fin_cases i <;> simp <;> ring
  · intro a x y
    ext i
    fin_cases i <;> simp <;> ring
  · intro x y z
    ext i
    fin_cases i <;> simp <;> ring
  · intro a x y
    ext i
    fin_cases i <;> simp <;> ring

lemma mul2_apply (x y : Fin 2 → ℝ) :
    mul2 x y = ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)] := rfl

theorem disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  have hcomm : ∀ x y, mul2 x y = mul2 y x := by
    intro x y
    rw [mul2_apply, mul2_apply]
    ext i
    fin_cases i <;> simp <;> ring
  have hzero : ∀ x y, mul2 x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    have h0 : x 0 * y 0 - x 1 * y 1 = 0 := by
      have := congrFun hxy 0
      rw [mul2_apply] at this
      exact this
    have h1 : -(x 0 * y 1 + x 1 * y 0) = 0 := by
      have := congrFun hxy 1
      rw [mul2_apply] at this
      exact this
    have e1 : (x 0 ^ 2 + x 1 ^ 2) * y 0 = 0 := by
      linear_combination x 0 * h0 - x 1 * h1
    have e2 : (x 0 ^ 2 + x 1 ^ 2) * y 1 = 0 := by
      linear_combination -x 1 * h0 - x 0 * h1
    by_cases hn : x 0 ^ 2 + x 1 ^ 2 = 0
    · left
      have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i
      fin_cases i
      · simpa using a0
      · simpa using a1
    · right
      have b0 : y 0 = 0 := (mul_eq_zero.mp e1).resolve_left hn
      have b1 : y 1 = 0 := (mul_eq_zero.mp e2).resolve_left hn
      ext i
      fin_cases i
      · simpa using b0
      · simpa using b1
  obtain ⟨e, he⟩ := ((h 2 mul2 hcomm hzero).2)
  have a : e 0 = 1 := by
    have := congrFun (he ![1, 0]).1 0
    rw [mul2_apply] at this
    simp at this
    linarith
  have b : e 0 = -1 := by
    have := congrFun (he ![0, 1]).1 1
    rw [mul2_apply] at this
    simp at this
    linarith
  linarith

end MO105478

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) :=
  MO105478.disproof
