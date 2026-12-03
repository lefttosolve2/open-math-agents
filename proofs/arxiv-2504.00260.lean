import OMAStatements.S_arxiv_2504_00260
import Mathlib

/-!
The order is defined by `x ≤ y` iff `y - x = (T ∘ A) c` with `c ≤ 0`. Reflexivity uses `c = 0`,
transitivity adds the witnesses, and antisymmetry uses injectivity of `T ∘ A`: the two witnesses
sum to zero while both are nonpositive, so both vanish. The transport statement is applying `T.symm`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hinj T A
  have hTA : Function.Injective (T.toAddMonoidHom.comp A) := T.injective.comp hinj
  refine ⟨{ le := fun x y => OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) x y,
            lt := fun x y => OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) x y ∧
              ¬ OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) y x,
            lt_iff_le_not_ge := fun _ _ => Iff.rfl,
            le_refl := ?_, le_trans := ?_, le_antisymm := ?_ }, fun x y => ⟨Iff.rfl, ?_⟩⟩
  · intro x
    show OMA.S_arxiv_2504_00260.Precedes _ x x
    exact ⟨0, fun _ => le_rfl, by rw [map_zero, sub_self]⟩
  · intro x y z hxy hyz
    obtain ⟨c, hc, h1⟩ := hxy
    obtain ⟨c', hc', h2⟩ := hyz
    show OMA.S_arxiv_2504_00260.Precedes _ x z
    refine ⟨c + c', fun i => ?_, ?_⟩
    · rw [Finsupp.add_apply]
      linarith [hc i, hc' i]
    · rw [map_add, ← h1, ← h2]
      abel
  · intro x y hxy hyx
    obtain ⟨c, hc, h1⟩ := hxy
    obtain ⟨c', hc', h2⟩ := hyx
    have h3 : (T.toAddMonoidHom.comp A) (c + c') = (T.toAddMonoidHom.comp A) 0 := by
      rw [map_add, map_zero, ← h1, ← h2]
      abel
    have h4 := hTA h3
    have h5 : c = 0 := by
      ext i
      have h6 := Finsupp.ext_iff.mp h4 i
      rw [Finsupp.add_apply, Finsupp.zero_apply] at h6
      rw [Finsupp.zero_apply]
      linarith [hc i, hc' i]
    rw [h5, map_zero, sub_eq_zero] at h1
    exact h1.symm
  · constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      rw [← map_sub, h]
      simp
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      rw [AddMonoidHom.comp_apply, ← h, map_sub]
      simp
