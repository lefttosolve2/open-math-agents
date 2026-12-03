import OMAStatements.S_mo_379520

namespace OMA.P_mo_379520
open OMA.S_mo_379520

theorem solution : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ↔
    (∃ a c : V, a ≠ c ∧ 1 < (Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)).card) := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨b, ?_, d, ?_, hbd⟩
    · simp [hab, hbc.symm]
    · simp [hda.symm, hcd]
  · rintro ⟨a, c, hac, hcard⟩
    rw [Finset.one_lt_card] at hcard
    obtain ⟨b, hb, d, hd, hbd⟩ := hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    refine ⟨a, b, c, d,
      G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1,
      G.ne_of_adj hb.2.symm, hbd, G.ne_of_adj hd.2,
      hb.1, hb.2.symm, hd.2, hd.1.symm⟩

end OMA.P_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := OMA.P_mo_379520.solution
