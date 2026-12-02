import OMAStatements.S_arxiv_1910_02271
import Mathlib

open OMA.S_arxiv_1910_02271
theorem OMA.lA (x : ℂ) : ∀ n ν, R n ν (-x) = (-1) ^ n * R n ν x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro ν; simp [R]
    | 1 => intro ν; simp [R, div_neg]
    | n + 2 =>
      intro ν
      rw [R, R, ih (n+1) (by omega), ih n (by omega), div_neg]
      ring

theorem OMA.lB (x : ℂ) : ∀ n ν, R (n+2) ν x = 2 * ν / x * R (n+1) (ν+1) x - R n (ν+2) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro ν; simp [R]; ring
    | 1 => intro ν; simp [R]; ring
    | n + 2 =>
      intro ν
      have e1 : R (n+3) (ν+1) x = 2 * ((ν+1) + ((n+2:ℕ):ℂ)) / x * R (n+2) (ν+1) x - R (n+1) (ν+1) x := by rw [R]
      have e2 : R (n+2) (ν+2) x = 2 * ((ν+2) + ((n+1:ℕ):ℂ)) / x * R (n+1) (ν+2) x - R n (ν+2) x := by rw [R]
      have i1 := ih (n+1) (by omega) ν
      have i2 := ih n (by omega) ν
      rw [R, i1, i2, e1, e2]
      push_cast
      ring

theorem OMA.lC (x : ℂ) : ∀ n ν, (-1) ^ n * R n ν x = R n (1 - n - ν) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro ν; simp [R]
    | 1 => intro ν; simp [R]; ring
    | n + 2 =>
      intro ν
      have h1 : (1 - ((n+2:ℕ):ℂ) - ν) = 1 - ((n+1:ℕ):ℂ) - (ν+1) := by push_cast; ring
      have h2 : (1 - ((n+2:ℕ):ℂ) - ν) = 1 - ((n:ℕ):ℂ) - (ν+2) := by push_cast; ring
      have e : R (n+2) (1 - ((n+2:ℕ):ℂ) - ν) x = 2*((1-((n+2:ℕ):ℂ)-ν) + ((n+1:ℕ):ℂ))/x * R (n+1) (1-((n+2:ℕ):ℂ)-ν) x - R n (1-((n+2:ℕ):ℂ)-ν) x := by rw [R]
      have i1 : R (n+1) (1 - ((n+2:ℕ):ℂ) - ν) x = (-1)^(n+1) * R (n+1) (ν+1) x := by
        rw [h1]; exact (ih (n+1) (by omega) (ν+1)).symm
      have i2 : R n (1 - ((n+2:ℕ):ℂ) - ν) x = (-1)^n * R n (ν+2) x := by
        rw [h2]; exact (ih n (by omega) (ν+2)).symm
      rw [e, i1, i2, OMA.lB]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨fun ν x _ => ⟨OMA.lA x n ν, OMA.lC x n ν⟩, ?_⟩
  intro α _ z
  unfold Q
  have h : (1 - (n:ℂ) - n * -z) / 2 = 1 - n - (1 - n - n * z) / 2 := by ring
  rw [h, ← OMA.lC]
