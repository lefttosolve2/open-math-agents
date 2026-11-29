import OMAStatements.S_mo_378744
import Mathlib

open OMA.S_mo_378744

/- DISPROOF for the full symmetric group S4 (the reading the statement takes). An equivariant
bijection sends points fixed by every permutation to such points. The empty subset is fixed by
every permutation (its image under Option.map is empty), so its preimage (a, c) would be fixed by
every permutation; but the transposition swapping a and a + 1 moves a. Comparing orbit sizes
(4 + 12 on pairs against 1 + 4 + 6 + 4 + 1 on even subsets) shows the same obstruction. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378744.main) := by
  rintro ⟨f, hf⟩
  set x := f.symm ⟨∅, by decide⟩ with hx
  have hfx : f x = ⟨∅, by decide⟩ := by rw [hx, Equiv.apply_symm_apply]
  set σ := Equiv.swap x.1 (x.1 + 1) with hσ
  have h1 : f (σ x.1, σ x.2) = f x := by
    apply Subtype.ext
    rw [hf σ x, hfx]
    simp
  have h2 := congrArg Prod.fst (f.injective h1)
  simp only [hσ, Equiv.swap_apply_left] at h2
  have h3 : x.1 + 1 ≠ x.1 := by
    intro h
    have := congrArg (fun y : Fin 4 => y - x.1) h
    simp at this
  exact h3 h2
