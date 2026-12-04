import OMAStatements.S_mo_248806

namespace OMA.P_mo_248806
open OMA.S_mo_248806

theorem solution :
    let wins : ℕ → List ℕ → Prop := fun a L =>
      L.count a = 1 ∧ ∀ b < a, L.count b ≠ 1
    (∀ k : ℕ, 1 ≤ k → ¬ wins k [k,1]) ∧
      ¬ wins 1 [1,1,1] ∧ wins 2 [2,1,1] := by
  dsimp only
  refine ⟨fun k hk h => ?_, by decide, by decide⟩
  rcases h with ⟨hcount, hmin⟩
  by_cases hk1 : k = 1
  · subst hk1; simp at hcount
  · have h1lt : 1 < k := by omega
    have h1 := hmin 1 h1lt
    have hcount1 : [k, 1].count 1 = 1 := by
      simp [List.count_cons, hk1]
    exact h1 hcount1

end OMA.P_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := OMA.P_mo_248806.solution
