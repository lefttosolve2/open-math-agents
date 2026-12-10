import OMAStatements.S_mo_389219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  have hb : Function.Bijective OMA.S_mo_389219.F := by
    let G : ℂ × ℂ → ℂ × ℂ := fun q => (q.2, 5 * (q.2 ^ 2 - 1 - q.1))
    have hl : Function.LeftInverse G OMA.S_mo_389219.F := by
      intro p
      simp only [G, OMA.S_mo_389219.F]
      ext <;> simp <;> ring
    have hr : Function.RightInverse G OMA.S_mo_389219.F := by
      intro p
      simp only [G, OMA.S_mo_389219.F]
      ext <;> simp <;> ring
    exact ⟨hl.injective, hr.surjective⟩
  have hn : Function.Bijective (OMA.S_mo_389219.F^[n]) :=
    ⟨hb.1.iterate n, hb.2.iterate n⟩
  obtain ⟨p, hp⟩ := hn.2 (0, 0)
  exact ⟨p, hp, fun q hq => hn.1 (hq.trans hp.symm)⟩
