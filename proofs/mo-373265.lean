import OMAStatements.S_mo_373265
import Mathlib

/-!
The statement is false: the conclusion forces `T` to be injective, while only surjectivity
is assumed. Take `E = ℝ`, `F = PUnit` (the zero space) and `T = 0`, which is surjective
since its codomain is a subsingleton. A left inverse `g` would give
`x = g (T x) = g 0 = g (T 0) = 0` for every `x` in the bidual of `ℝ`, which is absurd.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  obtain ⟨g, -, hg⟩ := h ℝ PUnit 0 (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (continuous_of_const fun _ _ => rfl)
  have hx : (NormedSpace.inclusionInDoubleDual ℝ ℝ 1 : StrongDual ℝ (StrongDual ℝ ℝ)) = 0 :=
    (hg _).symm.trans (hg 0)
  have h2 := congrArg (fun φ : StrongDual ℝ (StrongDual ℝ ℝ) => φ (ContinuousLinearMap.id ℝ ℝ)) hx
  simp at h2
