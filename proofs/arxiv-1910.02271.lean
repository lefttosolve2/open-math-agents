import OMAStatements.S_arxiv_1910_02271
import Mathlib

open OMA.S_arxiv_1910_02271

namespace OMA.P_arxiv_1910_02271

theorem R_neg (x : ℂ) : ∀ n : ℕ, ∀ ν : ℂ, R n ν (-x) = (-1) ^ n * R n ν x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro ν; simp [R]
  | one => intro ν; simp [R, div_neg]
  | more n ih1 ih2 =>
    intro ν
    rw [R, R, ih1, ih2, div_neg]
    ring

theorem R_front (x : ℂ) : ∀ n : ℕ, ∀ ν : ℂ,
    R (n + 2) ν x = 2 * ν / x * R (n + 1) (ν + 1) x - R n (ν + 2) x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro ν; simp [R]; ring
  | one => intro ν; simp [R]; ring
  | more n ih1 ih2 =>
    intro ν
    have h3 : R (n + 3) (ν + 1) x =
        2 * (ν + 1 + (n + 2 : ℕ)) / x * R (n + 2) (ν + 1) x - R (n + 1) (ν + 1) x := R.eq_3 _ _ _
    have h4 : R (n + 2) (ν + 2) x =
        2 * (ν + 2 + (n + 1 : ℕ)) / x * R (n + 1) (ν + 2) x - R n (ν + 2) x := R.eq_3 _ _ _
    have h5 : R (n + 4) ν x =
        2 * (ν + (n + 3 : ℕ)) / x * R (n + 3) ν x - R (n + 2) ν x := R.eq_3 _ _ _
    show R (n + 4) ν x = 2 * ν / x * R (n + 3) (ν + 1) x - R (n + 2) (ν + 2) x
    rw [h5, h3, h4, ih2 ν, ih1 ν]
    push_cast
    ring

theorem R_refl (x : ℂ) : ∀ n : ℕ, ∀ ν : ℂ, R n ν x = (-1) ^ n * R n (1 - n - ν) x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro ν; simp [R]
  | one => intro ν; simp [R]; ring
  | more n ih1 ih2 =>
    intro ν
    rw [R_front x n (1 - ((n + 2 : ℕ) : ℂ) - ν), R, ih2 ν, ih1 ν]
    have e1 : (1 - ((n + 2 : ℕ) : ℂ) - ν) + 1 = 1 - ((n + 1 : ℕ) : ℂ) - ν := by push_cast; ring
    have e2 : (1 - ((n + 2 : ℕ) : ℂ) - ν) + 2 = 1 - (n : ℂ) - ν := by push_cast; ring
    rw [e1, e2]
    push_cast
    ring


theorem R_sym (x : ℂ) (n : ℕ) (ν : ℂ) : (-1) ^ n * R n ν x = R n (1 - n - ν) x := by
  rw [R_refl x n ν, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end OMA.P_arxiv_1910_02271


theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨fun ν x _ => ⟨OMA.P_arxiv_1910_02271.R_neg x n ν, OMA.P_arxiv_1910_02271.R_sym x n ν⟩,
    fun α _ z => ?_⟩
  unfold Q
  rw [OMA.P_arxiv_1910_02271.R_sym]
  congr 1
  ring
