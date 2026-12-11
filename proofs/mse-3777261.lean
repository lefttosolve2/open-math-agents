import OMAStatements.S_mse_3777261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3777261.main := by
  intro α A0 A1 A2 h21 h10 ⟨e⟩
  have inj1 : Function.Injective (fun x : A1 => (⟨x.1, h10 x.2⟩ : A0)) := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : A0 => z.1) hxy)
  have inj2 : Function.Injective (fun y : A0 => (⟨(e.symm y).1, h21 (e.symm y).2⟩ : A1)) := by
    intro x y hxy
    exact e.symm.injective (Subtype.ext (congrArg (fun z : A1 => z.1) hxy))
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein inj1 inj2
  exact ⟨Equiv.ofBijective h hh⟩
