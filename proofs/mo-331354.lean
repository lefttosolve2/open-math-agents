-- Adapted from lefttosolve2/open-math-agents#74163 (Apache-2.0); modified.
import OMAStatements.S_mo_331354
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

open MvPolynomial OMA.S_mo_331354

theorem OMA.solution : type_of% @OMA.S_mo_331354.main := by
  constructor
  · intro h n A B C F _ _ ε hε
    exact (h ε hε).subset (fun _ hu => hu.1)
  · intro h ε hε
    let F : MvPolynomial (Fin 3) ℤ := X 0 + X 1 - X 2
    have hline : {x : Fin 3 → ℤ | eval x F = 0}.Infinite := by
      let line (z : ℤ) : Fin 3 → ℤ := ![z, 0, z]
      have hinj : Function.Injective line := fun x y he => congrFun he 0
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨z, rfl⟩
      simp [line, F]
    have hid : X 0 + X 1 = X 2 + F := by
      dsimp [F]
      ring
    refine (h 3 (X 0) (X 1) (X 2) F hid hline ε hε).subset ?_
    intro u hu
    have high : HighQuality ε u := hu
    refine ⟨high, ⟨fun i => (u i : ℤ), 1, by decide, ?_, ?_, ?_, ?_⟩⟩
    · have hsum : (u 0 : ℤ) + (u 1 : ℤ) = (u 2 : ℤ) := by exact_mod_cast high.2.2.1
      simp [F, sub_eq_zero.mpr hsum]
    · simp
    · simp
    · simp
