import OMAStatements.S_mo_198168
import Mathlib

/-!
Choose lifts `x`, `y` of the two classes. By the Leibniz rule the signed expression `u` is the
coboundary of `cupC x y`. Its restriction is `dA (cupA α β) = 0`, and its coboundary vanishes
because `dC ∘ dC = 0`. For other lifts `x'`, `y'`, the cochain `cupC x y - cupC x' y'` restricts
to `cupA α β - cupA α β = 0`, and its coboundary is the difference of the two expressions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_198168.main := by
  intro R _ C A _ _ _ _ dC dA res cupC cupA dSquared resSurj resD resCup leibniz p q α β closedCup
  obtain ⟨x, hx⟩ := resSurj p α
  obtain ⟨y, hy⟩ := resSurj q β
  refine ⟨x, y, hx, hy, ?_⟩
  intro u
  have hu : u = dC (p + q) (cupC p q x y) := (leibniz p q x y).symm
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hu, resD, resCup, hx, hy, closedCup]
  · rw [hu, dSquared]
  · intro x' y' hx' hy'
    refine ⟨cupC p q x y - cupC p q x' y', ?_, ?_⟩
    · rw [map_sub, resCup, resCup, hx, hy, hx', hy', sub_self]
    · rw [hu, map_sub, leibniz p q x' y']
