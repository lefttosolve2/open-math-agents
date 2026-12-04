import OMAStatements.S_mo_416771
import Mathlib

/-! Joining with `a` preserves least upper bounds of nonempty sets, sends `⊥` to `a ≠ ⊥` and fixes
`b`. -/

theorem OMA.solution : type_of% @OMA.S_mo_416771.main := by
  intro α _ _ a b ha hab
  have h1 : (⊥ : α) ⊔ a = a := bot_sup_eq a
  have h2 : b ⊔ a = b := sup_eq_left.mpr hab.le
  refine ⟨fun x => x ⊔ a, ?_, fun x => rfl, ?_, h2, ⟨⊥, b, ?_⟩, ⟨⊥, ?_⟩⟩
  · intro d hd _ s hs
    refine And.intro ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact sup_le_sup_right (hs.1 hx) a
    · intro u hu
      obtain ⟨x0, hx0⟩ := hd
      have hau : a ≤ u := le_sup_right.trans (hu (Set.mem_image_of_mem _ hx0))
      have hsu : s ≤ u :=
        hs.2 fun x hx => le_sup_left.trans (hu (Set.mem_image_of_mem _ hx))
      exact sup_le hsu hau
  · show (⊥ : α) ⊔ a ≠ ⊥
    rw [h1]
    exact ha.ne'
  · show (⊥ : α) ⊔ a ≠ b ⊔ a
    rw [h1, h2]
    exact hab.ne
  · show (⊥ : α) ⊔ a ≠ ⊥
    rw [h1]
    exact ha.ne'
