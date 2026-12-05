import OMAStatements.S_mo_470992
import Mathlib

/-!
Take q = id, p = ![false, false, true] and j = preimage under r = ![false, true, true].
If k were an injective complete lattice hom with k (j S) = p ⁻¹' S, then k {0} = {0, 1}.
The images k {0}, k {1}, k {2} are pairwise disjoint and cover Fin 3, so 2 lies in exactly one
of k {1}, k {2}, and the other one is empty, that is equal to k ∅, against injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  refine ⟨![false, false, true], id, CompleteLatticeHom.setPreimage ![false, true, true],
    ?_, Function.surjective_id, ?_, ?_⟩
  · intro b
    cases b
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  · refine Set.preimage_injective.mpr ?_
    intro b
    cases b
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨k, hk, hS⟩
    have hdis : ∀ a b : Fin 3, a ≠ b → ∀ x, x ∈ k {a} → x ∈ k {b} → False := by
      intro a b hab x ha hb
      have h1 : k ({a} ⊓ {b}) = ⊥ := by
        rw [disjoint_iff.mp (Set.disjoint_singleton.mpr hab), map_bot]
      have h2 : x ∈ k ({a} ⊓ {b}) := by
        rw [map_inf]
        exact ⟨ha, hb⟩
      rw [h1] at h2
      simp at h2
    have hcov : ∀ x, x ∈ k {0} ∨ x ∈ k {1} ∨ x ∈ k {2} := by
      intro x
      have hu : (⊤ : Set (Fin 3)) = {0} ⊔ ({1} ⊔ {2}) :=
        Set.ext fun y => ⟨fun _ => by fin_cases y <;> simp, fun _ => Set.mem_univ y⟩
      have h2 : x ∈ k ⊤ := by
        rw [map_top]
        exact Set.mem_univ x
      rw [hu, map_sup, map_sup] at h2
      exact h2
    have hj : (CompleteLatticeHom.setPreimage ![false, true, true]) {false} = ({0} : Set (Fin 3)) := by
      ext x
      fin_cases x <;> simp
    have h0 := hS {false}
    rw [hj] at h0
    have m0 : (0 : Fin 3) ∈ k {0} := by
      rw [h0]
      simp
    have m1 : (1 : Fin 3) ∈ k {0} := by
      rw [h0]
      simp
    have n2 : (2 : Fin 3) ∉ k {0} := by
      rw [h0]
      simp
    have hne : ∀ a : Fin 3, k {a} ≠ ⊥ := by
      intro a ha
      have h3 := hk (ha.trans (map_bot k).symm)
      have h4 := Set.mem_singleton a
      rw [h3] at h4
      simp at h4
    rcases hcov 2 with h | h | h
    · exact n2 h
    · refine hne 2 (eq_bot_iff.mpr fun x hx => ?_)
      fin_cases x
      · exact (hdis 0 2 (by decide) 0 m0 hx).elim
      · exact (hdis 0 2 (by decide) 1 m1 hx).elim
      · exact (hdis 1 2 (by decide) 2 h hx).elim
    · refine hne 1 (eq_bot_iff.mpr fun x hx => ?_)
      fin_cases x
      · exact (hdis 0 1 (by decide) 0 m0 hx).elim
      · exact (hdis 0 1 (by decide) 1 m1 hx).elim
      · exact (hdis 2 1 (by decide) 2 h hx).elim
