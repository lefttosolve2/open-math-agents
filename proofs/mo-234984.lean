import OMAStatements.S_mo_234984
import Mathlib

/-!
Suppose `f > 0` everywhere.
* Then `f' = f ∘ f > 0`, so `f` is strictly increasing.
* Hence `f'(x) = f(f(x)) > f(0)` for every `x`, since `f(x) > 0`.
* By the mean value theorem on `[-1, 0]`, `f(0) - f(-1) = f'(c) > f(0)` for some `c`, so
  `f(-1) < 0`. This is a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234984.main := by
  intro f hd hf hpos
  have hderiv_pos : ∀ x, 0 < deriv f x := fun x => by rw [hf x]; exact hpos (f x)
  have hmono : StrictMono f := strictMono_of_deriv_pos hderiv_pos
  have hgt : ∀ x, f 0 < deriv f x := fun x => by rw [hf x]; exact hmono (hpos x)
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f (show (-1 : ℝ) < 0 by norm_num)
    hd.continuous.continuousOn hd.differentiableOn
  have h1 := hgt c
  rw [hc] at h1
  have h2 := hpos (-1)
  norm_num at h1
  linarith
