import OMAStatements.S_mo_357764

open Set OMA.S_mo_357764
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, lt_sSup_iff]
  constructor
  · rintro ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hrs⟩
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hrs, hC⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hrs, hC⟩, hx⟩
    exact ⟨↑α, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hrs⟩
