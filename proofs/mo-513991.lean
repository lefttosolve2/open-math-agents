import OMAStatements.S_mo_513991

/-!
Proof by kernel evaluation for each `k ≤ 7`.
-/

open OMA.S_mo_513991 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k hk1 hk7
  interval_cases k
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
