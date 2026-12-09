import OMAStatements.S_mo_476639
import Mathlib

private lemma dx (y : ℝ) : deriv (fun x : ℝ => 1 - x^2 - y^2) = fun x => -(2*x) := by simp

private lemma dy (x : ℝ) : deriv (fun y : ℝ => 1 - x^2 - y^2) = fun y => -(2*y) := by simp

private lemma dd : deriv (fun x : ℝ => -(2*x)) = fun _ => -2 := by simp

theorem OMA.solution : type_of% @OMA.S_mo_476639.main := by
  refine ⟨?_, ?_, fun x y => 0, fun x y => 1 - x^2 - y^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ h
    dsimp [OMA.S_mo_476639.principalSymbol]
    have hn : ξ.1 ≠ 0 ∨ ξ.2 ≠ 0 := by
      by_contra hh
      aesop
    rcases hn with hn | hn
    · positivity
    · positivity
  · exact ⟨1, by norm_num, by intro ξ; simp [OMA.S_mo_476639.principalSymbol]⟩
  · fun_prop
  · fun_prop
  · simp
  · intro x y h
    simp [OMA.S_mo_476639.L]
  · intro x y h
    simp only [OMA.S_mo_476639.L, dx, dy, dd]
    ring
  · grind
