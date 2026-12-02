import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hff hgg hfg
  have ff (x : X) : f (f x) = f x := DFunLike.congr_fun hff x
  have gg (x : X) : g (g x) = g x := DFunLike.congr_fun hgg x
  have fg (x : X) : f (g x) = g (f x) := DFunLike.congr_fun hfg x
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change f (g (f (g x))) = f (g x)
    rw [← fg, ff, gg]
  · ext x
    change (∃ y, f (g y) = x) ↔ f x = x ∧ g x = x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨ff _, by rw [← fg, gg]⟩
    · rintro ⟨hf, hg⟩
      exact ⟨x, by rw [hg, hf]⟩
  · ext x
    change f (g (f x)) = f (g x)
    rw [← fg, ff]
  · ext x
    exact congrArg f (gg x)
  · intro Y _ q
    constructor
    · rintro ⟨hf, hg⟩
      ext x
      change q (f (g x)) = q x
      exact (DFunLike.congr_fun hf (g x)).trans (DFunLike.congr_fun hg x)
    · intro h
      have hq (x : X) : q (f (g x)) = q x := DFunLike.congr_fun h x
      constructor
      · ext x
        change q (f x) = q x
        rw [← hq (f x), ← fg, ff, hq]
      · ext x
        change q (g x) = q x
        rw [← hq (g x), gg, hq]
