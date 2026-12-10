import OMAStatements.S_mo_389219
namespace Henon
noncomputable abbrev F := OMA.S_mo_389219.F
noncomputable def H (p : ℂ × ℂ) : ℂ × ℂ := (p.2, 5 * (p.2 ^ 2 - p.1 - 1))
lemma left_inverse : Function.LeftInverse H F := by
  intro p
  apply Prod.ext
  · rfl
  · dsimp [H, F, OMA.S_mo_389219.F]
    ring
lemma right_inverse : Function.RightInverse H F := by
  intro p
  apply Prod.ext
  · dsimp [H, F, OMA.S_mo_389219.F]
    ring
  · rfl
lemma bijective : Function.Bijective F :=
  ⟨left_inverse.injective, right_inverse.surjective⟩
lemma unique (n : ℕ) (q : ℂ × ℂ) : ∃! p, (F^[n]) p = q := by
  have hb := bijective.iterate n
  obtain ⟨p,hp⟩ := hb.surjective q
  exact ⟨p,hp,fun y hy => hb.injective (hy.trans hp.symm)⟩
end Henon
theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  exact Henon.unique n (0, 0)

