import OMAReductions.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1

-- Step PetersenColoringConjecture.petersen_coloring_conjecture.R1.H1: hypothesis H1 of reduction PetersenColoringConjecture.petersen_coloring_conjecture.R1
-- Credit: @dogaozden

open SimpleGraph PetersenColoringConjecture

theorem OMA.PetersenH1.inc :
    petersenGraph.incidenceFinset ⟨{0, 1}, by decide⟩ =
      Finset.univ.image (![s(⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩), s(⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩),
      s(⟨{0, 1}, by decide⟩, ⟨{3, 4}, by decide⟩)] : Fin 3 → Sym2 PetersenVertex) := by
  decide

theorem OMA.PetersenH1.inj : Function.Injective (![s(⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩), s(⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩),
      s(⟨{0, 1}, by decide⟩, ⟨{3, 4}, by decide⟩)] : Fin 3 → Sym2 PetersenVertex) := by
  decide

theorem OMA.solution : OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1.H1 := by
  intro V _ _ G _ hdeg ⟨c, hc⟩
  refine ⟨fun e => (![s(⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩), s(⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩),
      s(⟨{0, 1}, by decide⟩, ⟨{3, 4}, by decide⟩)] : Fin 3 → Sym2 PetersenVertex) (c e), fun v => ⟨⟨{0, 1}, by decide⟩, ?_, ?_⟩⟩
  · have hU : (G.incidenceFinset v).image c = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (hc v), G.card_incidenceFinset_eq_degree, hdeg v]
      rfl
    rw [OMA.PetersenH1.inc, ← hU, Finset.image_image]
    rfl
  · intro x hx y hy hxy
    exact hc v hx hy (OMA.PetersenH1.inj hxy)
