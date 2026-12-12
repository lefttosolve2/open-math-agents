import OMAStatements.S_mo_350709
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
open OMA.S_mo_350709 Finset
namespace Projected
variable {n : ℕ} (f : Fin (n+1) → ℝ) (g : Fin n → ℝ) (v : Fin n → Fin (n+1) → ℝ)

noncomputable def Q (i k : Fin (n+1)) : ℝ :=
  f i * (if i = k then 1 else 0) - ∑ j, g j * v j i * v j k
lemma diagQ (i) : Q f g v i i = f i - ∑ j, g j * (v j i)^2 := by
  simp [Q, sq, mul_assoc]

lemma symm (i k) : Q f g v k i = Q f g v i k := by
  by_cases h : i = k
  · rw [h]
  simp [Q, h, Ne.symm h, mul_right_comm (g _) (v _ k) (v _ i)]

lemma rankOne (w : Fin (n+1) → ℝ) (c : Fin n → ℝ)
    (complete : ∀ i k, w i * w k + (∑ j, v j i * v j k) = if i = k then 1 else 0)
    (e : ∀ i j, (f i - g j) * v j i = f i * w i * (g j * c j)) (i k) :
    Q f g v i k = f i * w i * (w k + ∑ j, g j * c j * v j k) := by
  rw [Q, ← complete, mul_add, mul_add, add_sub_assoc, mul_sum, mul_sum,
      ← sum_sub_distrib, ← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro j _
  linear_combination v j k * e i j

lemma tr (h : ∀ j l, ∑ k, v j k * v l k = if j = l then 1 else 0) :
    (∑ i, Q f g v i i) = (∑ i, f i) - ∑ j, g j := by
  simp only [Q, if_true, mul_one, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [mul_assoc, ← mul_sum, h, if_true, mul_one]

lemma parseval (h : ∀ j l, ∑ k, v j k * v l k = if j = l then 1 else 0) (x : Fin n → ℝ) :
    ∑ k, (∑ j, x j * v j k)^2 = ∑ j, (x j)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  have e (l : Fin n) :
      (∑ k, x l * v l k * (x j * v j k)) = x j * x l * (if j = l then 1 else 0) := by
    rw [← h, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp [e]

lemma square (h : ∀ j l, ∑ k, v j k * v l k = if j = l then 1 else 0) (i) :
    (∑ k, (Q f g v i k)^2) = (f i)^2 - 2*f i * (∑ j, g j * (v j i)^2) +
      ∑ j, (g j)^2 * (v j i)^2 := by
  simp only [Q, sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [parseval v h (fun j => g j * v j i)]
  simp [mul_ite, ite_mul, sq, mul_assoc]
  exact sum_congr rfl fun _ _ => by ring
end Projected
open Projected

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro n a w b v _ _ h complete ev t ha hb f g D R i
  let c (j : Fin n) := ∑ k, w k * (a k * v j k)
  have diff (i j) : (f i - g j) * v j i = f i * w i * (g j * c j) := by
    have u := sub_ne_zero.mpr (ha i)
    have z := sub_ne_zero.mpr (hb j)
    have he : a i * v j i - w i * c j = b j * v j i := ev j i
    dsimp only [f, g]
    field_simp
    linear_combination he
  have fact := rankOne f g v w c complete diff
  have minor (k) : (Q f g v i k)^2 = Q f g v i i * Q f g v k k := by
    rw [sq]
    conv_lhs => rhs; rw [Projected.symm f g v k i]
    simp only [fact]
    ring
  constructor
  · have e := square f g v h i
    simp_rw [minor] at e
    rw [← mul_sum, tr f g v h, diagQ] at e
    dsimp only [D, R]
    linear_combination e
  · intro k hk
    have e := minor k
    rw [diagQ, diagQ] at e
    simpa only [Q, if_neg hk, mul_zero, zero_sub, neg_sq] using e

