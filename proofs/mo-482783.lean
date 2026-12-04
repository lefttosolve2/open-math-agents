import OMAStatements.S_mo_482783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, hunit, hmul⟩
    refine ⟨⟨f ∅⟩, ⟨fun a b => ?_⟩⟩
    have key : ∀ x : X, x = f Set.univ := by
      intro x
      have h1 := hmul {{x}, Set.univ}
      rw [Set.sInter_pair, Set.image_pair, Set.inter_univ, hunit] at h1
      by_contra hx
      have e : ({x, f Set.univ} : Set X) ∩ {f Set.univ} = {f Set.univ} :=
        Set.inter_eq_right.mpr (by simp)
      have h2 := hmul {{x, f Set.univ}, {f Set.univ}}
      rw [Set.sInter_pair, e, Set.image_pair, hunit, ← h1] at h2
      exact hx (h1.trans h2.symm)
    rw [key a, key b]
  · rintro ⟨⟨p⟩, hs⟩
    exact ⟨fun _ => p, fun x => Subsingleton.elim _ _, fun U => rfl⟩
