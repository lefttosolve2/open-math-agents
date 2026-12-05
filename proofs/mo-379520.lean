import OMAStatements.S_mo_379520
import Mathlib.Tactic

/-!
# Proof of common-neighbour detection criterion for `C₄` (`mo-379520`)

A finite simple graph contains a 4-cycle `a - b - c - d - a` with four distinct
vertices if and only if two distinct vertices `a ≠ c` share at least two common
neighbours `b ≠ d`.
-/

namespace OMA.P_mo_379520

private lemma solve_main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ↔
    (∃ a c : V, a ≠ c ∧ 1 < (Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)).card) := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda.symm, hcd⟩
  · rintro ⟨a, c, hac, hcard⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm,
      hbd, G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩

end OMA.P_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main :=
  OMA.P_mo_379520.solve_main
