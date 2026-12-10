import OMAStatements.S_arxiv_2002_04804
import Mathlib

open Set OMA.S_arxiv_2002_04804

lemma oma2002_const (f f' : ℝ → ℝ) (a b : ℝ) (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (h0 : ∀ s ∈ Icc a b, f' s = 0) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s = f t := by
  have hc := constant_of_has_deriv_right_zero (f := f) (a := a) (b := b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      have := (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt (s := Ici x)
      rwa [h0 x (Ico_subset_Icc_self hx)] at this)
  intro s hs t ht
  rw [hc s hs, hc t ht]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04804.main := by
  intro a b N X V₁ V₂ Ψ hΨ hX hV₁ hV₂ s hs t ht
  have hE := oma2002_const (fun s => V₁ s ^ 2 + V₂ s ^ 2)
    (fun s => 2 * V₁ s * (V₂ s / gamma (V₁ s) (V₂ s) * (N * deriv Ψ (N * X s))) +
      2 * V₂ s * (-(V₁ s / gamma (V₁ s) (V₂ s)) * (N * deriv Ψ (N * X s)))) a b
    (fun s hs => (((hV₁ s hs).pow 2).add ((hV₂ s hs).pow 2)).congr_deriv (by norm_num))
    (fun s hs => by ring)
  have hG := oma2002_const (fun s => Ψ (N * X s) + V₂ s)
    (fun s => deriv Ψ (N * X s) * (N * (V₁ s / gamma (V₁ s) (V₂ s))) +
      -(V₁ s / gamma (V₁ s) (V₂ s)) * (N * deriv Ψ (N * X s))) a b
    (fun s hs => ((hΨ s hs).hasDerivAt.comp s ((hX s hs).const_mul N)).add (hV₂ s hs))
    (fun s hs => by ring)
  refine ⟨hE s hs t ht, ?_⟩
  have := hG s hs t ht
  try simp only at this
  linarith
