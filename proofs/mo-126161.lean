import OMAStatements.S_mo_126161
import Mathlib.Tactic

/-!
# Proof for MO 126161 (Interior lattice points in a triangle)

Taking `points = Finset.Icc 1 m ×ˢ Finset.Icc 1 n` gives `m * n` lattice points `(x, y)`
satisfying `1 ≤ x ≤ m` and `1 ≤ y ≤ n`. Hence `(2n + 1) x + (2m + 1) y ≤ (2n + 1) m + (2m + 1) n
= 4 m n + m + n < 4 m n + 2 m + 2 n + 1 = (2m + 1)(2n + 1)`.
-/

/-- Proves `OMA.S_mo_126161.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp [Finset.card_product, Nat.card_Icc]
  · intro z hz
    rcases Finset.mem_product.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_Icc.mp hz1 with ⟨hx1, hxm⟩
    rcases Finset.mem_Icc.mp hz2 with ⟨hy1, hyn⟩
    refine ⟨hx1, hy1, ?_⟩
    nlinarith
