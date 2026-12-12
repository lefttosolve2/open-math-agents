import OMAStatements.S_mo_500770
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-! In the acyclic orientation of the triangle, an extending source has
two paths to the sink. The corresponding projective has dimension two at the
sink, where the primitive null root has entry one. -/

open OMA.S_mo_500770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500770.main) := by
  intro h
  let arrows : Fin 3 → Fin 3 → ℕ := fun i j => if i < j then 1 else 0
  let δ : Fin 3 → ℕ := fun _ => 1
  let p : Fin 3 → ℕ := fun i => if i = 2 then 2 else 1
  have hacyclic : Acyclic arrows := by
    refine ⟨Fin.val, ?_⟩
    intro i j hij
    by_contra hn
    have hn' : ¬ i < j := hn
    simp [arrows, hn'] at hij
  have hconnected : Connected arrows := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact Relation.ReflTransGen.refl |
      exact Relation.ReflTransGen.single (by decide)
  have hδ : NullRoot arrows δ := by
    refine ⟨fun _ => Nat.zero_lt_one, ?_⟩
    intro i
    fin_cases i <;> dsimp only [arrows, δ] <;> decide
  have hp : ProjectiveDimension arrows 0 p := by
    intro i
    fin_cases i <;> dsimp only [arrows, p] <;> decide
  obtain ⟨I, _, hd, _⟩ := @h ℂ _ _ 3 arrows hacyclic hconnected δ hδ 0 rfl p hp
  have hsink : 2 + I.dim 2 = 1 := hd 2
  have hle := Nat.le_add_right 2 (I.dim 2)
  rw [hsink] at hle
  exact Nat.not_succ_le_self 1 hle
