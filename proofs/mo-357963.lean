import OMAStatements.S_mo_357963

open OMA.S_mo_357963

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n hn₁ hn₂
  have h : ∀ k : Fin 61, 1 ≤ k.val → delta k.val % 4 = (if 4 ∣ k.val then 1 else 0) := by
    decide
  exact h ⟨n, by omega⟩ hn₁
