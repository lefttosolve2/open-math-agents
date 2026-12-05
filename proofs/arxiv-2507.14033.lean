import OMAStatements.S_arxiv_2507_14033
import Mathlib

lemma OMA.grade_unique {α : Type} [PartialOrder α] [OrderBot α] [Finite α] (f g : α → ℕ)
    (hf0 : f ⊥ = 0) (hg0 : g ⊥ = 0)
    (hf : ∀ a b : α, a ⋖ b → f b = f a + 1) (hg : ∀ a b : α, a ⋖ b → g b = g a + 1) :
    ∀ x, f x = g x := by
  intro x
  refine WellFoundedLT.induction (motive := fun x => f x = g x) x ?_
  intro x ih
  by_cases hx : x = ⊥
  · rw [hx, hf0, hg0]
  · obtain ⟨y, -, hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hx)
    rw [hf y x hy, hg y x hy, ih y hy.lt]

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  refine ⟨?_, ?_⟩
  · refine OMA.grade_unique (fun x => grade ℕ x) (fun x => grade ℕ (e x)) ?_ ?_ ?_ ?_
    · show grade ℕ (⊥ : I) = 0
      rw [grade_bot, Nat.bot_eq_zero]
    · show grade ℕ (e (⊥ : I)) = 0
      rw [map_bot, grade_bot, Nat.bot_eq_zero]
    · intro a b hab
      exact (Order.covBy_iff_add_one_eq.1 (hab.grade ℕ)).symm
    · intro a b hab
      have h1 : e a ⋖ e b := (apply_covBy_apply_iff e).2 hab
      exact (Order.covBy_iff_add_one_eq.1 (h1.grade ℕ)).symm
  · refine Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => ⟨fun h => ?_, fun h => ?_⟩))
    · have h1 : e x ⋖ e ⊤ := (apply_covBy_apply_iff e).2 h
      rw [map_top] at h1
      exact h1
    · apply (apply_covBy_apply_iff e).1
      rw [map_top]
      exact h
