import OMAStatements.S_mo_343379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have := h (f b)
      have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun x => f x = f b) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab]
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      omega
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  · intro hb y
    apply Finset.card_le_one.mpr
    intro a ha b hb'
    simp only [Finset.mem_filter] at ha hb'
    exact hb.1 (ha.2.trans hb'.2.symm)
