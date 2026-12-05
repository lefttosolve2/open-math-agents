import OMAStatements.S_mo_430750
import Mathlib

/-!
Part one: a quasi-isometric embedding reflects closeness, because the lower bound
turns a bounded distance after postcomposition into a bounded distance before it.

Part two: the identity and the zero map on the real line are coarsely Lipschitz and
become equal after postcomposition with the zero map, yet they are not close.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h hh hclose
    obtain ⟨-, A, B, hA, hB, hlow⟩ := hh
    obtain ⟨C, hC⟩ := hclose
    have hA0 : (0 : ℝ) ≤ A := le_trans zero_le_one hA
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 : dist (f w) (g w) ≤ A * dist (h (f w)) (h (g w)) + B := hlow (f w) (g w)
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have h3 : A * dist (h (f w)) (h (g w)) ≤ A * C := mul_le_mul_of_nonneg_left h2 hA0
    linarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_refl 1, le_refl 0, fun x y => ?_⟩,
      ⟨1, 0, le_refl 1, le_refl 0, fun x y => ?_⟩, ⟨1, 0, le_refl 1, le_refl 0, fun x y => ?_⟩,
      ⟨0, fun x => ?_⟩, ?_⟩
    · simp
    · simpa using dist_nonneg (x := x) (y := y)
    · simpa using dist_nonneg (x := x) (y := y)
    · simp
    · intro hcl
      obtain ⟨C, hC⟩ := hcl
      have h4 : dist (id (|C| + 1)) ((fun _ : ℝ => (0 : ℝ)) (|C| + 1)) ≤ C := hC (|C| + 1)
      have h5 : |C| + 1 ≤ C := by
        have habs : (0 : ℝ) ≤ |C| + 1 := by positivity
        simpa [Real.dist_eq, abs_of_nonneg habs] using h4
      have h6 : C ≤ |C| := le_abs_self C
      linarith

