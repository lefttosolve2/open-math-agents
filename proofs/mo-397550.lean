import OMAStatements.S_mo_397550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro h x1 x2 hx
    have hP : OMA.S_mo_397550.LiftsAgainstTerminal f PUnit := by
      intro g y hg
      exact ⟨g PUnit.unit, hg _, fun a => by cases a; rfl⟩
    have h2 := h PUnit PUnit hP hP
    obtain ⟨x, -, hx'⟩ := h2
      ⟨Sum.elim (fun _ => x1) (fun _ => x2), continuous_of_discreteTopology⟩ (f x1)
      (by
        rintro (a | a)
        · rfl
        · exact hx.symm)
    have e1 : x1 = x := hx' (Sum.inl PUnit.unit)
    have e2 : x2 = x := hx' (Sum.inr PUnit.unit)
    rw [e1, e2]
  · intro hf A B _ _ hA hB g y hg
    obtain ⟨xa, hxa, ha⟩ := hA (g.comp ⟨Sum.inl, continuous_inl⟩) y (fun a => hg _)
    obtain ⟨xb, hxb, hb⟩ := hB (g.comp ⟨Sum.inr, continuous_inr⟩) y (fun b => hg _)
    have hab : xa = xb := hf (hxa.trans hxb.symm)
    refine ⟨xa, hxa, ?_⟩
    rintro (a | b)
    · exact ha a
    · rw [hab]
      exact hb b
