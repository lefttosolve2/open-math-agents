import OMAStatements.S_mo_379520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, e4⟩
    refine ⟨a, c, hac, ?_⟩
    refine Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1, e2.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e4.symm, e3⟩
  · rintro ⟨a, c, hac, h⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    obtain ⟨hab, hcb⟩ := hb
    obtain ⟨had, hcd⟩ := hd
    exact ⟨a, b, c, d, G.ne_of_adj hab, hac, G.ne_of_adj had, (G.ne_of_adj hcb).symm, hbd,
      G.ne_of_adj hcd, hab, hcb.symm, hcd, had.symm⟩
