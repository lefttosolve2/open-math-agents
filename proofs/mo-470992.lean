import OMAStatements.S_mo_470992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  refine ⟨![false, false, true], id, CompleteLatticeHom.setPreimage ![false, true, true], ?_, ?_, ?_, ?_⟩
  · intro b; cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · exact Function.surjective_id
  · intro A B h
    have hsurj : Function.Surjective (![false, true, true] : Fin 3 → Bool) := by
      intro b; cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    exact (Set.preimage_injective.mpr hsurj) h
  · rintro ⟨k, hk, hS⟩
    have h1 := hS {true}
    have e1 : (CompleteLatticeHom.setPreimage (![false, true, true] : Fin 3 → Bool)) {true}
        = ({1} : Set (Fin 3)) ⊔ {2} := by
      ext x; fin_cases x <;> simp [CompleteLatticeHom.setPreimage_apply]
    have e2 : ((![false, false, true] : Fin 3 → Bool) ∘ id) ⁻¹' {true} = ({2} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp
    rw [e1, e2, map_sup] at h1
    have hb : k ⊥ = ⊥ := map_bot k
    have a1 : k {1} ⊆ {2} := (le_sup_left : k {1} ≤ k {1} ⊔ k {2}).trans h1.le
    have a2 : k {2} ⊆ {2} := (le_sup_right : k {2} ≤ k {1} ⊔ k {2}).trans h1.le
    have n1 : k {1} ≠ ∅ := by
      intro h
      have : ({1} : Set (Fin 3)) = ⊥ := hk (h.trans hb.symm)
      exact Set.singleton_ne_empty _ this
    have n2 : k {2} ≠ ∅ := by
      intro h
      have : ({2} : Set (Fin 3)) = ⊥ := hk (h.trans hb.symm)
      exact Set.singleton_ne_empty _ this
    have c1 := (Set.subset_singleton_iff_eq.mp a1).resolve_left n1
    have c2 := (Set.subset_singleton_iff_eq.mp a2).resolve_left n2
    have := hk (c1.trans c2.symm)
    have h12 : (1 : Fin 3) = 2 := Set.singleton_eq_singleton_iff.mp this
    exact absurd h12 (by decide)
