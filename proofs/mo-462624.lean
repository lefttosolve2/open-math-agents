import OMAStatements.S_mo_462624
import Mathlib

/-!
Block computation: `Ω M = [[0,0,0],[0,0,-I],[a,I,B]]` and `Mᵀ = [[1,aᵀ,0],[0,I,0],[0,Bᵀ,I]]`,
so `Mᵀ Ω M = [[0,0,-aᵀ],[0,0,-I],[a,I,B-Bᵀ]]`. Comparing with `Ω` entrywise gives `a = 0` and
`B - Bᵀ = 0`; conversely these make every entry agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  constructor
  · intro E
    have h1 : ∀ i, a i = 0 := by
      intro i
      have := congrFun (congrFun E (Sum.inr (Sum.inr i))) (Sum.inl ())
      simpa [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply] using this
    have h2 : ∀ i j, B i j = B j i := by
      intro i j
      have := congrFun (congrFun E (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      simp [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply] at this
      linarith
    refine ⟨funext h1, ?_⟩
    ext i j
    exact (h2 j i)
  · rintro ⟨rfl, hB⟩
    have hB' : ∀ i j, B i j = B j i := fun i j => by
      rw [← Matrix.transpose_apply B j i, hB]
    ext p q
    rcases p with _ | p | p <;> rcases q with _ | q | q <;>
      simp [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
    linarith [hB' p q]
