import OMAStatements.S_mo_397550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro H x1 x2 hx
    have hP : OMA.S_mo_397550.LiftsAgainstTerminal f PUnit := by
      intro g y hy
      exact ⟨g PUnit.unit, hy _, fun a => by cases a; rfl⟩
    have hS := H _ _ hP hP
    obtain ⟨x, -, hgx⟩ := hS
      ⟨Sum.elim (fun _ => x1) (fun _ => x2),
        continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩ (f x1) (by
      intro s
      cases s with
      | inl a => rfl
      | inr b => exact hx.symm)
    have h1 := hgx (Sum.inl PUnit.unit)
    have h2 := hgx (Sum.inr PUnit.unit)
    exact h1.trans h2.symm
  · intro hinj A B _ _ hA _ g y hy
    obtain ⟨x0, hx0, hgx0⟩ := hA (g.comp ⟨Sum.inl, continuous_inl⟩) y (fun a => hy (Sum.inl a))
    refine ⟨x0, hx0, ?_⟩
    intro s
    cases s with
    | inl a => exact hgx0 a
    | inr b => exact hinj ((hy (Sum.inr b)).trans hx0.symm)
