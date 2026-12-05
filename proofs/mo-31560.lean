import OMAStatements.S_mo_31560
open OMA.S_mo_31560
namespace OMAAux_S_mo_31560

theorem main_aux : ∀ (K : Type) [Field K] (A : Set K), A.Nonempty →
    (∀ a ∈ A, a ≠ 0) →
    {z : K | ∃ a ∈ A, a*z = 0} = {0} ∧
    {z : K | ∃ a ∈ A, a*z = 0}ᶜ = {z : K | z ≠ 0}  := by
  intro K _ A hA h0
  have e : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    constructor
    · rintro ⟨a, ha, h⟩
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (h0 a ha)
      · exact h1
    · intro hz
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, by rw [Set.mem_singleton_iff.mp hz, mul_zero]⟩
  refine ⟨e, ?_⟩
  rw [e]
  rfl
end OMAAux_S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by exact @OMAAux_S_mo_31560.main_aux
