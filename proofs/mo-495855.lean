import OMAStatements.S_mo_495855
import Mathlib

namespace OMA.S_mo_495855.Pf

open Set

theorem fwd (g g' : ℝ → ℝ) (C : ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, |g' t| ≤ C * |g t|) (h0 : g 0 = 0) : ∀ t, 0 ≤ t → g t = 0 := by
  intro t ht
  have hcont : ContinuousOn g (Icc 0 t) := fun s _ => (hg s).continuousAt.continuousWithinAt
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := 0) (K := C)
    (ε := 0) hcont (fun s _ => (hg s).hasDerivWithinAt) (by simp [h0])
    (fun s _ => by simpa [Real.norm_eq_abs] using hb s) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

theorem all_zero (g g' : ℝ → ℝ) (C : ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, |g' t| ≤ C * |g t|) (h0 : g 0 = 0) : ∀ t, g t = 0 := by
  intro t
  rcases le_total 0 t with ht | ht
  · exact fwd g g' C hg hb h0 t ht
  · have hh : ∀ s, HasDerivAt (fun s => g (-s)) (g' (-s) * (-1)) s := fun s =>
      (hg (-s)).comp s (hasDerivAt_neg s)
    have := fwd (fun s => g (-s)) (fun s => g' (-s) * (-1)) C hh
      (fun s => by simpa [abs_mul] using hb (-s)) (by simpa using h0) (-t) (by linarith)
    simpa using this

end OMA.S_mo_495855.Pf

open OMA.S_mo_495855 OMA.S_mo_495855.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  constructor
  · rintro ⟨x, hx0, hx⟩ ⟨C, _, hbound⟩
    refine ⟨x, ⟨hx0, hx⟩, ?_⟩
    have hg : ∀ t, HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x t) (F (x t))) t := fun t =>
      (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)
    exact all_zero (fun t => G (x t)) (fun t => fderiv ℝ G (x t) (F (x t))) C hg
      (fun t => by simpa [Real.norm_eq_abs] using hbound (x t)) (by simp [hx0, hG0])
  · rintro hne ⟨x, ⟨hx0, hx⟩, hzero⟩
    have hg : HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hx 0)
    have hfun : (fun t => G (x t)) = fun _ => (0 : ℝ) := funext hzero
    rw [hfun] at hg
    have := hg.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hx0] at this
    exact hne this
