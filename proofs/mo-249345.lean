import OMAStatements.S_mo_249345

open OMA.S_mo_249345

namespace OMA.P_mo_249345

def bestMax : Fin 6 → Fin 3 := ![0,1,1,2,2,2]
def bestSquare : Fin 6 → Fin 3 := ![0,1,2,0,1,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma all_cases : ∀ a b c d e f : Fin 3,
    let σ : Fin 6 → Fin 3 := ![a,b,c,d,e,f]
    18 ≤ makespan σ ∧ 811 ≤ sumsq σ ∧
    (sumsq σ = 811 → makespan σ ≤ 19) := by
  decide

lemma all_assignments (σ : Fin 6 → Fin 3) :
    18 ≤ makespan σ ∧ 811 ≤ sumsq σ ∧
    (sumsq σ = 811 → makespan σ ≤ 19) := by
  have h : σ = ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] := by
    funext i
    fin_cases i <;> rfl
  have h' := all_cases (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)
  change 18 ≤ makespan ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] ∧
    811 ≤ sumsq ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] ∧
    (sumsq ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] = 811 →
      makespan ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] ≤ 19) at h'
  rwa [← h] at h'

end OMA.P_mo_249345

open OMA.P_mo_249345

theorem OMA.solution : type_of% @OMA.S_mo_249345.main := by
  have hw : sumsq bestSquare = 811 := by decide
  refine ⟨⟨bestMax, by decide⟩, fun σ => (all_assignments σ).1,
    bestSquare, ?_, by decide, ?_⟩
  · intro τ
    rw [hw]
    exact (all_assignments τ).2.1
  · intro τ hτ
    exact (all_assignments τ).2.2 (hτ.trans hw)
