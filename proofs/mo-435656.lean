import OMAStatements.S_mo_435656

namespace OMA.P_mo_435656
open OMA.S_mo_435656 
open scoped commutatorElement

theorem solution :
    (∀ (G : Type) [Group G], (∃ c : G, ∀ a b : G, ⁅a, b⁆ = c) →
      commutator G = ⊥) ∧
    ¬ ((1 : ℝ) < (1 : ℝ) ^ (2 * 1^2 * (Real.log 1 / Real.log 2))) := by
  constructor
  · intro G _ ⟨c, hc⟩
    have hc1 : c = 1 := by
      have := hc 1 1
      simp only [commutatorElement_def, one_mul, inv_one] at this
      exact this.symm
    rw [eq_bot_iff, commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [hc a b, hc1]
    exact Subgroup.one_mem ⊥
  · simp

end OMA.P_mo_435656

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := OMA.P_mo_435656.solution
