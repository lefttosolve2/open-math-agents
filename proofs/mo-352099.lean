import OMAStatements.S_mo_352099

namespace OMA.P_mo_352099

open OMA.S_mo_352099

theorem solution : ∀ n : ℕ,
    let r : Fin n → ℝ := fun i => (i.val : ℝ) + 1
    let C : Fin n → Set (ℝ × ℝ) := fun i => {p | p.1 ^ 2 + p.2 ^ 2 = r i ^ 2}
    (∀ i, 0 < r i) ∧ Function.Injective C ∧
    (∀ i j, dist (0 : ℝ × ℝ) 0 / (r i + r j) = 0) := by
  intro n
  dsimp only
  refine ⟨fun i => by positivity, ?_, fun i j => by simp⟩
  intro i j hij
  dsimp only at hij
  have hmem : ((i.val : ℝ) + 1, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2} := by
    simp
  rw [hij] at hmem
  simp only [Set.mem_setOf_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hmem
  have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hj : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have heq : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := by nlinarith
  have hval : i.val = j.val := by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  exact Fin.ext hval

end OMA.P_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := OMA.P_mo_352099.solution
