import OMAStatements.S_mo_64037
import Mathlib

open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64037.main) := by
  intro h
  let q : OMA.S_mo_64037.Chart :=
    (fun _ => 0, fun _ => 1)
  have hq : q ∈ OMA.S_mo_64037.strictTransformChart := by
    change OMA.S_mo_64037.blowupChartMap q.1 q.2 ∈ OMA.S_mo_64037.X
    simp [OMA.S_mo_64037.X, OMA.S_mo_64037.blowupChartMap, q]
  have hr := h q hq
  obtain ⟨i, hi | hi⟩ := hr
  · simp [q] at hi
  · simp [q] at hi
