import OMAStatements.S_mo_89054
import Mathlib

/-!
# Proof of mo-89054

Proves:
1. Multiplicativity of `RepQ A B` for all integers `A, B` via the parameterized
   quaternion norm identity.
2. `Rep37 3`, `Rep37 7`, and `¬ Rep37 21` by bounding `x, y, z, w ∈ [-2, 2]`
   and checking finite integer cases.
3. `Rep313 3`, `Rep313 7`, and `¬ Rep313 21` via `5(x² + y² + z² + w²) ≤ 42`,
   forcing `x, y, z, w ∈ [-2, 2]` and deciding finitely.
-/

namespace OMA.P_mo_89054

open OMA.S_mo_89054

private lemma repQ_mul (A B m n : ℤ) (hm : RepQ A B m) (hn : RepQ A B n) :
    RepQ A B (m * n) := by
  rcases hm with ⟨x₁, y₁, z₁, w₁, rfl⟩
  rcases hn with ⟨x₂, y₂, z₂, w₂, rfl⟩
  refine ⟨x₁ * x₂ - A * y₁ * y₂ - B * z₁ * z₂ - A * B * w₁ * w₂,
    x₁ * y₂ + y₁ * x₂ + B * z₁ * w₂ - B * w₁ * z₂,
    x₁ * z₂ - A * y₁ * w₂ + z₁ * x₂ + A * w₁ * y₂,
    x₁ * w₂ + y₁ * z₂ - z₁ * y₂ + w₁ * x₂, ?_⟩
  ring

private lemma check_no_37 :
    ([-2, -1, 0, 1, 2] : List ℤ).all (fun x =>
      ([-2, -1, 0, 1, 2] : List ℤ).all (fun y =>
        ([-2, -1, 0, 1, 2] : List ℤ).all (fun z =>
          ([-2, -1, 0, 1, 2] : List ℤ).all (fun w =>
            decide (3 * x ^ 2 + 7 * y ^ 2 + 3 * z ^ 2 + 7 * w ^ 2 ≠ 21))))) = true := by
  decide

private lemma check_no_313 :
    ([-2, -1, 0, 1, 2] : List ℤ).all (fun x =>
      ([-2, -1, 0, 1, 2] : List ℤ).all (fun y =>
        ([-2, -1, 0, 1, 2] : List ℤ).all (fun z =>
          ([-2, -1, 0, 1, 2] : List ℤ).all (fun w =>
            decide (3 * x ^ 2 + x * y + 3 * y ^ 2 + 3 * z ^ 2 + z * w + 3 * w ^ 2 ≠ 21))))) = true := by
  decide

private lemma sq_le_eight_mem {t : ℤ} (h : t ^ 2 ≤ 8) : t ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
  have hlo : -2 ≤ t := by
    by_contra hlt
    have hle : t ≤ -3 := by omega
    nlinarith
  have hhi : t ≤ 2 := by
    by_contra hlt
    have hge : 3 ≤ t := by omega
    nlinarith
  have hdisj : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma not_rep37_21 : ¬ Rep37 21 := by
  rintro ⟨x, y, z, w, h⟩
  have hx := sq_le_eight_mem (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w] : x ^ 2 ≤ 8)
  have hy := sq_le_eight_mem (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w] : y ^ 2 ≤ 8)
  have hz := sq_le_eight_mem (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w] : z ^ 2 ≤ 8)
  have hw := sq_le_eight_mem (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z] : w ^ 2 ≤ 8)
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_no_37 x hx) y hy) z hz) w hw
  exact (of_decide_eq_true hchk) h

private lemma not_rep313_21 : ¬ Rep313 21 := by
  rintro ⟨x, y, z, w, h⟩
  have hsq : 5 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) + (x + y) ^ 2 + (z + w) ^ 2 = 42 := by
    linarith
  have hx := sq_le_eight_mem
    (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w, sq_nonneg (x + y), sq_nonneg (z + w)] :
      x ^ 2 ≤ 8)
  have hy := sq_le_eight_mem
    (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w, sq_nonneg (x + y), sq_nonneg (z + w)] :
      y ^ 2 ≤ 8)
  have hz := sq_le_eight_mem
    (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w, sq_nonneg (x + y), sq_nonneg (z + w)] :
      z ^ 2 ≤ 8)
  have hw := sq_le_eight_mem
    (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg (x + y), sq_nonneg (z + w)] :
      w ^ 2 ≤ 8)
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_no_313 x hx) y hy) z hz) w hw
  exact (of_decide_eq_true hchk) h

theorem main_proof :
    (∀ A B m n : ℤ, RepQ A B m → RepQ A B n → RepQ A B (m * n)) ∧
    (Rep37 3 ∧ Rep37 7 ∧ ¬ Rep37 21) ∧
    (Rep313 3 ∧ Rep313 7 ∧ ¬ Rep313 21) := by
  refine ⟨repQ_mul, ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 1, 0, 0, by norm_num⟩, not_rep37_21⟩,
    ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨1, 1, 0, 0, by norm_num⟩, not_rep313_21⟩⟩

end OMA.P_mo_89054

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := OMA.P_mo_89054.main_proof
