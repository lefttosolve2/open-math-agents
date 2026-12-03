import OMAStatements.S_mo_269021

namespace OMA.P_mo_269021
open OMA.S_mo_269021

theorem solution :
    (∀ x y, (rot x y).1^2 + (rot x y).2^2 = x^2 + y^2) ∧
    (∀ k : ℕ, 0 < k → rot (5*k) 0 = ((3*k : ℝ), (4*k : ℝ)) ∧
      ((3*k : ℝ)^2 + (4*k : ℝ)^2 = (5*k : ℝ)^2) ∧
      ((3*k : ℝ), (4*k : ℝ)) ≠ ((5*k : ℝ), (0 : ℝ))) := by
  constructor
  · intro x y
    dsimp only [rot]
    ring
  · intro k hk
    refine ⟨?_, by ring, ?_⟩
    · dsimp only [rot]; ext <;> ring
    · intro heq
      have h1 : (3 * (k : ℝ)) = 5 * (k : ℝ) := congrArg Prod.fst heq
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      linarith

end OMA.P_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := OMA.P_mo_269021.solution
