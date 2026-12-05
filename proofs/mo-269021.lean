import OMAStatements.S_mo_269021
open OMA.S_mo_269021
namespace OMAAux_S_mo_269021

theorem main_aux :
    (∀ x y, (rot x y).1^2 + (rot x y).2^2 = x^2 + y^2) ∧
    (∀ k : ℕ, 0 < k → rot (5*k) 0 = ((3*k : ℝ), (4*k : ℝ)) ∧
      ((3*k : ℝ)^2 + (4*k : ℝ)^2 = (5*k : ℝ)^2) ∧
      ((3*k : ℝ), (4*k : ℝ)) ≠ ((5*k : ℝ), (0 : ℝ)))  := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [rot]
    ring
  · intro k hk
    refine ⟨?_, by ring, ?_⟩
    · simp only [rot, Prod.mk.injEq]
      constructor <;> ring
    · intro h
      rw [Prod.mk.injEq] at h
      have : (0:ℝ) < k := by exact_mod_cast hk
      linarith [h.2]
end OMAAux_S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by exact @OMAAux_S_mo_269021.main_aux
