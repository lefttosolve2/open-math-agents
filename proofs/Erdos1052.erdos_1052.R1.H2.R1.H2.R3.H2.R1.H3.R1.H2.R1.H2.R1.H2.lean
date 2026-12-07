import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2 of Erdos Problem 1052.
-- Proof by induction on k, generalizing the family G. Fix one witness (j0, C0) for the
-- empty exception set. An exception set D either misses C0, and then j0 works, or meets C0
-- in some allowed x. For each such x, apply the induction hypothesis to the family
-- G j C with x not in C, which avoids every set of at most k exceptions (add x to it).
-- The bound is the maximum of j0 and the finitely many bounds for x in C0.

namespace OMA.Erdos1052StepUniformAvoid

theorem key (allowed : ℕ → Prop) : ∀ (k : ℕ) (G : ℕ → Finset ℕ → Prop),
    (∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) → ∃ j C, G j C ∧ Disjoint C D) →
    ∃ B : ℕ, ∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) →
      ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C D := by
  classical
  intro k
  induction k with
  | zero =>
    intro G h
    obtain ⟨j0, C0, hG0, -⟩ := h ∅ (by simp) (by simp)
    refine ⟨j0, fun D hD _ => ⟨j0, le_rfl, C0, hG0, ?_⟩⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
    subst hD0
    exact Finset.disjoint_empty_right _
  | succ k ih =>
    intro G h
    obtain ⟨j0, C0, hG0, -⟩ := h ∅ (by simp) (by simp)
    have hx : ∀ x ∈ C0, ∃ Bx : ℕ, ∀ D : Finset ℕ, allowed x → D.card ≤ k →
        (∀ p ∈ D, allowed p) → ∃ j ≤ Bx, ∃ C : Finset ℕ, (G j C ∧ x ∉ C) ∧ Disjoint C D := by
      intro x _
      by_cases ax : allowed x
      · obtain ⟨Bx, hBx⟩ := ih (fun j C => G j C ∧ x ∉ C) (by
          intro D hD hall
          obtain ⟨j, C, hG, hdis⟩ := h (insert x D)
            ((Finset.card_insert_le _ _).trans (by omega)) (by
              intro p hp
              rcases Finset.mem_insert.mp hp with hpx | hp'
              · rw [hpx]
                exact ax
              · exact hall p hp')
          exact ⟨j, C, ⟨hG, fun hxC => Finset.disjoint_left.mp hdis hxC (Finset.mem_insert_self _ _)⟩,
            hdis.mono_right (Finset.subset_insert _ _)⟩)
        exact ⟨Bx, fun D _ => hBx D⟩
      · exact ⟨0, fun _ h' => absurd h' ax⟩
    choose! f hf using hx
    refine ⟨max j0 (C0.sup f), ?_⟩
    intro D hD hall
    by_cases hdis : Disjoint C0 D
    · exact ⟨j0, le_max_left _ _, C0, hG0, hdis⟩
    · obtain ⟨x, hxC, hxD⟩ := Finset.not_disjoint_iff.mp hdis
      obtain ⟨j, hj, C, ⟨hG, hxC'⟩, hdis'⟩ := hf x hxC (D.erase x) (hall x hxD)
        (by rw [Finset.card_erase_of_mem hxD]; omega)
        (fun p hp => hall p (Finset.mem_of_mem_erase hp))
      refine ⟨j, le_trans hj (le_trans (Finset.le_sup (f := f) hxC) (le_max_right _ _)),
        C, hG, ?_⟩
      rw [Finset.disjoint_left]
      intro p hpC hpD
      by_cases hpx : p = x
      · rw [hpx] at hpC
        exact hxC' hpC
      · exact Finset.disjoint_left.mp hdis' hpC (Finset.mem_erase.mpr ⟨hpx, hpD⟩)

end OMA.Erdos1052StepUniformAvoid

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro k allowed G h
  exact OMA.Erdos1052StepUniformAvoid.key allowed k G h
