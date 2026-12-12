import OMAStatements.S_mo_444233

open OMA.S_mo_444233

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444233.main) := by
  intro h
  obtain ⟨u, v, ⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩, huv⟩ :=
    h 1 1 (by decide) (by decide) (by decide)
  norm_num at hu₁ hu₂ hv₁ hv₂ huv
  omega
