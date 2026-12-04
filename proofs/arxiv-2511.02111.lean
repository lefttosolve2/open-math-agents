import OMAStatements.S_arxiv_2511_02111
import Mathlib

/-!
The linear interpolation `(x, y, t) ↦ (1 - t) x + t y` of the two selected coordinates stays in the
unit interval and restricts to the six prescribed faces: it is `x` at `t = 0`, `y` at `t = 1`,
`y t` at `x = 0`, `1 - (1 - y) t` at `x = 1`, `x (1 - t)` at `y = 0` and `1 - (1 - x)(1 - t)` at
`y = 1`. Composing the given map with it gives the twist.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111.main := by
  intro n X _ h
  have hmem : ∀ x y t : unitInterval,
      (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y t
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) x.2.1) (mul_nonneg t.2.1 y.2.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr x.2.2),
        mul_nonneg t.2.1 (sub_nonneg.mpr y.2.2)]
  refine ⟨⟨fun p => h (p.1, ⟨(1 - (p.2.2.2 : ℝ)) * (p.2.1 : ℝ) + (p.2.2.2 : ℝ) * (p.2.2.1 : ℝ),
    hmem p.2.1 p.2.2.1 p.2.2.2⟩), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.continuous.comp
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
  · intro u x y
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (0 : ℝ)) * (x : ℝ) + (0 : ℝ) * (y : ℝ) = (x : ℝ)
      ring))
  · intro u x y
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (1 : ℝ)) * (x : ℝ) + (1 : ℝ) * (y : ℝ) = (y : ℝ)
      ring))
  · intro u y t
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (y : ℝ) = (y : ℝ) * (t : ℝ)
      ring))
  · intro u y t
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (t : ℝ)) * (1 : ℝ) + (t : ℝ) * (y : ℝ) =
        1 - (1 - (y : ℝ)) * (1 - (1 - (t : ℝ)))
      ring))
  · intro u x t
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (0 : ℝ) = (x : ℝ) * (1 - (t : ℝ))
      ring))
  · intro u x t
    exact congrArg (fun z : unitInterval => h (u, z)) (Subtype.ext (by
      show (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (1 : ℝ) =
        1 - (1 - (x : ℝ)) * (1 - (t : ℝ))
      ring))
