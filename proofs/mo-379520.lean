import OMAStatements.S_mo_379520
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, habG, hbcG, hcdG, hdaG⟩
    refine ⟨a, c, hac, ?_⟩
    have hb : b ∈ Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨habG, hbcG.symm⟩
    have hd : d ∈ Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hdaG.symm, hcdG⟩
    exact Finset.one_lt_card.2 ⟨b, hb, d, hd, hbd⟩
  · rintro ⟨a, c, hac, hcard⟩
    let S := Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)
    have hS : 1 < S.card := by simpa [S] using hcard
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.1 hS
    have hba : G.Adj a b := (Finset.mem_filter.1 hb).2.1
    have hbc : G.Adj b c := (Finset.mem_filter.1 hb).2.2.symm
    have hda : G.Adj d a := (Finset.mem_filter.1 hd).2.1.symm
    have hcd : G.Adj c d := (Finset.mem_filter.1 hd).2.2
    exact ⟨a, b, c, d, hba.ne, hac, (Ne.symm hda.ne), hbc.ne, hbd, hcd.ne,
      hba, hbc, hcd, hda⟩
