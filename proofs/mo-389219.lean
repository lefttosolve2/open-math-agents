import OMAStatements.S_mo_389219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  have hl : Function.LeftInverse (fun q : ℂ × ℂ => (q.2, 5 * (q.2 ^ 2 - 1 - q.1))) OMA.S_mo_389219.F := by
    intro p
    obtain ⟨z, w⟩ := p
    simp only [OMA.S_mo_389219.F]
    ext <;> simp <;> ring
  have hr : Function.RightInverse (fun q : ℂ × ℂ => (q.2, 5 * (q.2 ^ 2 - 1 - q.1))) OMA.S_mo_389219.F := by
    intro p
    obtain ⟨u, v⟩ := p
    simp only [OMA.S_mo_389219.F]
    ext <;> simp <;> ring
  have hb : Function.Bijective OMA.S_mo_389219.F := Function.bijective_iff_has_inverse.mpr ⟨_, hl, hr⟩
  intro n
  exact (hb.iterate n).existsUnique (0, 0)
