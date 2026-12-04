import OMAStatements.S_arxiv_2507_14033
import Mathlib

/-!
The grade of a minimal element is zero, and the grade of an element covering `y` is the grade of
`y` plus one. An order isomorphism preserves minimal elements and the covering relation, so by
well-founded induction it preserves the grade. It also restricts to a bijection between the
elements covered by the two top elements.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  have hminE : ∀ x : I, IsMin x → IsMin (e x) := by
    intro x hmin b hb
    have h1 : e.symm b ≤ x := by
      have h2 := e.symm.monotone hb
      rw [e.symm_apply_apply] at h2
      exact h2
    exact (e.le_symm_apply).mp (hmin h1)
  refine ⟨fun x => ?_, ?_⟩
  · refine WellFoundedLT.induction (motive := fun x => grade ℕ x = grade ℕ (e x)) x fun x ih0 => ?_
    have ih : ∀ y, y < x → grade ℕ y = grade ℕ (e y) := ih0
    show grade ℕ x = grade ℕ (e x)
    by_cases hmin : IsMin x
    · rw [isMin_iff_eq_bot.mp (hmin.grade ℕ), isMin_iff_eq_bot.mp ((hminE x hmin).grade ℕ)]
    · obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedGT hmin
      have h1 := Nat.covBy_iff_add_one_eq.mp (hy.grade ℕ)
      have h2 := Nat.covBy_iff_add_one_eq.mp (((apply_covBy_apply_iff e).mpr hy).grade ℕ)
      rw [← h1, ← h2, ih y hy.lt]
  · exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
      rw [show (⊤ : J) = e ⊤ from (map_top e).symm]
      exact (apply_covBy_apply_iff e).symm)
