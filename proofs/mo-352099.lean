import OMAStatements.S_mo_352099
open OMA.S_mo_352099
namespace OMAAux_S_mo_352099

theorem main_aux : ∀ n : ℕ,
    let r : Fin n → ℝ := fun i => (i.val : ℝ) + 1
    let C : Fin n → Set (ℝ × ℝ) := fun i => {p | p.1 ^ 2 + p.2 ^ 2 = r i ^ 2}
    (∀ i, 0 < r i) ∧ Function.Injective C ∧
    (∀ i j, dist (0 : ℝ × ℝ) 0 / (r i + r j) = 0)  := by
  intro n r C
  have hr : ∀ i, 0 < r i := fun i => by positivity
  refine ⟨hr, ?_, ?_⟩
  · intro i j h
    have : (r i, (0:ℝ)) ∈ C i := by simp [C]
    rw [h] at this
    simp only [C, Set.mem_setOf_eq] at this
    have e : r i = r j := by
      have h1 := hr i
      have h2 := hr j
      nlinarith
    simp only [r] at e
    ext
    exact_mod_cast add_right_cancel e
  · intro i j
    simp
end OMAAux_S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by exact @OMAAux_S_mo_352099.main_aux
