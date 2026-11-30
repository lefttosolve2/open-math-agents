import OMAStatements.S_mo_158121
import Mathlib

-- Credit: argument from https://mathoverflow.net/questions/158121
-- (Fernando Martin's comment: 3 • 2 = 2 • 3, so the columns 2 and 3 are not independent.)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158121.main) := by
  intro h
  have h2 := h.2.2
  have hle : OMA.S_mo_158121.crkPlus (!![(2 : ℤ), 3] : Matrix (Fin 1) (Fin 2) ℤ) ≤ 1 := by
    apply csSup_le'
    rintro s ⟨S, hsub, hind, rfl⟩
    by_contra hcard
    push_neg at hcard
    have key : ∀ u ∈ S, ∀ v ∈ S, v ≠ u → ∀ k l : ℤ, k ≠ 0 → k • u = l • v → False := by
      intro u hu v hv hne k l hk heq
      refine hind u hu k hk ⟨fun w => if w = v then l else 0, ?_⟩
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        exact heq
      · intro w _ hw
        simp [hw]
      · intro hv'
        exfalso
        apply hv'
        simp [hv, hne]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    have ha' := hsub ha
    have hb' := hsub hb
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := hb'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hab
    · exact key _ ha _ hb (Ne.symm hab) 3 2 (by norm_num)
        (by funext x; fin_cases x <;> simp)
    · exact key _ hb _ ha hab 3 2 (by norm_num)
        (by funext x; fin_cases x <;> simp)
    · exact absurd rfl hab
  omega
