import OMAStatements.S_mse_5274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5274.main := by
  intro f
  refine ⟨(fun x => (f x + f (-x)) / 2, fun x => (f x - f (-x)) / 2), ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · dsimp only
    rw [neg_neg]
    ring
  · dsimp only
    rw [neg_neg]
    ring
  · dsimp only
    ring
  · rintro ⟨g, h⟩ ⟨hg, hh, hf⟩
    have hg' : ∀ x, g (-x) = g x := hg
    have hh' : ∀ x, h (-x) = -h x := hh
    have hf' : ∀ x, f x = g x + h x := hf
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · show g x = (f x + f (-x)) / 2
      have h1 := hf' x
      have h2 := hf' (-x)
      rw [hg', hh'] at h2
      linarith
    · show h x = (f x - f (-x)) / 2
      have h1 := hf' x
      have h2 := hf' (-x)
      rw [hg', hh'] at h2
      linarith
