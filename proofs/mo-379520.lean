import OMAStatements.S_mo_379520
open OMA.S_mo_379520
namespace OMAAux_S_mo_379520

theorem main_aux : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ↔
    (∃ a c : V, a ≠ c ∧ 1 < (Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)).card)  := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, e4⟩
    refine ⟨a, c, hac, Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1, e2.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e4.symm, e3⟩
  · rintro ⟨a, c, hac, h⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp h
    rw [Finset.mem_filter] at hb hd
    obtain ⟨-, ab, cb⟩ := hb
    obtain ⟨-, ad, cd⟩ := hd
    exact ⟨a, b, c, d, ab.ne, hac, ad.ne, cb.ne', hbd, cd.ne, ab, cb.symm, cd, ad.symm⟩
end OMAAux_S_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by exact @OMAAux_S_mo_379520.main_aux
