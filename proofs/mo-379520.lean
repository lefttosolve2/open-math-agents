import OMAStatements.S_mo_379520
import Mathlib

/-!
A four-cycle a-b-c-d-a makes b and d two distinct common neighbours of a and c. Conversely, two
distinct common neighbours b, d of distinct vertices a, c give the cycle a-b-c-d-a; the other
distinctness conditions come from irreflexivity of adjacency.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, Finset.one_lt_card.2 ⟨b, ?_, d, ?_, hbd⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h4.symm, h3⟩
  · rintro ⟨a, c, hac, h⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.1 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm, hbd,
      G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
