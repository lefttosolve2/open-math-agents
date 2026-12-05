import OMAStatements.S_mo_476950
import Mathlib

/-!
Everything is pointwise algebra with the three hypotheses
f (f x) = f x, g (g x) = g x and f (g x) = g (f x).
The key simplification is g (f (g x)) = f (g x), which makes the composite idempotent
and identifies its range with the common fixed points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  have hfx : ∀ x, f (f x) = f x := fun x => DFunLike.congr_fun hf x
  have hgx : ∀ x, g (g x) = g x := fun x => DFunLike.congr_fun hg x
  have hfgx : ∀ x, f (g x) = g (f x) := fun x => DFunLike.congr_fun hfg x
  have key : ∀ x, g (f (g x)) = f (g x) := by
    intro x
    rw [← hfgx (g x), hgx]
  have keyf : ∀ x, f (g (f x)) = f (g x) := by
    intro x
    rw [← hfgx x, hfx]
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    show f (g (f (g x))) = f (g x)
    rw [key x, hfx]
  · ext y
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨?_, ?_⟩
      · show f (f (g z)) = f (g z)
        exact hfx _
      · show g (f (g z)) = f (g z)
        exact key z
    · rintro ⟨h1, h2⟩
      refine ⟨y, ?_⟩
      show f (g y) = y
      rw [h2, h1]
  · ext x
    show f (g (f x)) = f (g x)
    exact keyf x
  · ext x
    show f (g (g x)) = f (g x)
    rw [hgx]
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      show q (f (g x)) = q x
      have e1 : q (f (g x)) = q (g x) := DFunLike.congr_fun h1 (g x)
      have e2 : q (g x) = q x := DFunLike.congr_fun h2 x
      rw [e1, e2]
    · intro h
      have hp : ∀ x, q (f (g x)) = q x := fun x => DFunLike.congr_fun h x
      refine ⟨?_, ?_⟩
      · ext x
        show q (f x) = q x
        have e2 : q (f (g (f x))) = q (f x) := hp (f x)
        rw [keyf x] at e2
        rw [← e2]
        exact hp x
      · ext x
        show q (g x) = q x
        have e2 : q (f (g (g x))) = q (g x) := hp (g x)
        rw [hgx x] at e2
        rw [← e2]
        exact hp x

