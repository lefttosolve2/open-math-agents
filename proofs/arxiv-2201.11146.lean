import OMAStatements.S_arxiv_2201_11146
import Mathlib

namespace OMA.PMsd

open MeasureTheory Set OMA.S_arxiv_2201_11146

lemma shift (f : ℝ → ℝ) (x₀ ξ : ℝ) (hf : Integrable f)
    (hfq : Integrable (fun x => f x * (x - x₀)))
    (hfq2 : Integrable (fun x => f x * (x - x₀) ^ 2)) :
    Integrable (fun x => f (x + ξ) * (x - x₀) ^ 2) ∧
    ∫ x, f (x + ξ) * (x - x₀) ^ 2 =
      (∫ x, f x * (x - x₀) ^ 2) - 2 * ξ * (∫ x, f x * (x - x₀)) + ξ ^ 2 * ∫ x, f x := by
  set g : ℝ → ℝ := fun y => f y * (y - ξ - x₀) ^ 2 with hgdef
  have heq : g = (fun y => f y * (y - x₀) ^ 2 - (2 * ξ) * (f y * (y - x₀)) + ξ ^ 2 * f y) := by
    funext y; simp only [hgdef]; ring
  have hg : Integrable g := by
    rw [heq]; exact (hfq2.sub (hfq.const_mul _)).add (hf.const_mul _)
  have h2 : (fun x => f (x + ξ) * (x - x₀) ^ 2) = fun x => g (x + ξ) := by
    funext x; simp only [hgdef, add_sub_cancel_right]
  refine ⟨?_, ?_⟩
  · rw [h2]; exact hg.comp_add_right ξ
  · rw [h2, integral_add_right_eq_self g ξ, heq, integral_add, integral_sub,
      integral_const_mul, integral_const_mul]
    · exact hfq2
    · exact hfq.const_mul _
    · exact hfq2.sub (hfq.const_mul _)
    · exact hf.const_mul _

lemma key (f ω : ℝ → ℝ) (ν : Measure ℝ) [SFinite ν] (m x₀ : ℝ) (hm : ∫ x, f x = m)
    (hf : Integrable f)
    (hfq : Integrable (fun x => f x * (x - x₀)))
    (hfq2 : Integrable (fun x => f x * (x - x₀) ^ 2))
    (hω1 : Integrable (fun ξ => ω ξ * ξ) ν)
    (hω2 : Integrable (fun ξ => ω ξ * ξ ^ 2) ν)
    (hF : Integrable (fun p : ℝ × ℝ => interaction f ω p.1 p.2 * (p.1 - x₀) ^ 2)
      (volume.prod ν))
    (h0 : ∫ ξ, ω ξ * ξ ∂ν = 0) :
    ∫ x, (∫ ξ, interaction f ω x ξ ∂ν) * (x - x₀) ^ 2 = m * ∫ ξ, ω ξ * ξ ^ 2 ∂ν := by
  set P := ∫ x, f x * (x - x₀) with hP
  have hin : ∀ ξ : ℝ, ∫ x, interaction f ω x ξ * (x - x₀) ^ 2 =
      m * (ω ξ * ξ ^ 2) - 2 * P * (ω ξ * ξ) := by
    intro ξ
    obtain ⟨hI, hE⟩ := shift f x₀ ξ hf hfq hfq2
    have e1 : (fun x => interaction f ω x ξ * (x - x₀) ^ 2) =
        fun x => ω ξ * (f (x + ξ) * (x - x₀) ^ 2 - f x * (x - x₀) ^ 2) := by
      funext x; simp only [interaction]; ring
    rw [e1, integral_const_mul, integral_sub hI hfq2, hE, hm]
    ring
  calc ∫ x, (∫ ξ, interaction f ω x ξ ∂ν) * (x - x₀) ^ 2
      = ∫ x, (∫ ξ, interaction f ω x ξ * (x - x₀) ^ 2 ∂ν) := by
        congr 1; funext x; rw [integral_mul_const]
    _ = ∫ ξ, (∫ x, interaction f ω x ξ * (x - x₀) ^ 2) ∂ν := by
        exact integral_integral_swap
          (f := fun x ξ => interaction f ω x ξ * (x - x₀) ^ 2) hF
    _ = ∫ ξ, (m * (ω ξ * ξ ^ 2) - 2 * P * (ω ξ * ξ)) ∂ν := by
        congr 1; funext ξ; exact hin ξ
    _ = m * (∫ ξ, ω ξ * ξ ^ 2 ∂ν) - 2 * P * ∫ ξ, ω ξ * ξ ∂ν := by
        rw [integral_sub (hω2.const_mul _) (hω1.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = m * ∫ ξ, ω ξ * ξ ^ 2 ∂ν := by rw [h0]; ring

end OMA.PMsd

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146.main := by
  intro c ω t δ mass x₀ ν q hmass hm0 hf hfq hfq2 hω1 hω2 hF hω0 hderiv
  have hk := OMA.PMsd.key (c t) ω ν mass x₀ hmass hf hfq hfq2 hω1 hω2 hF hω0
  have hv : (∫ x, (∫ ξ, OMA.S_arxiv_2201_11146.interaction (c t) ω x ξ ∂ν) * q x ^ 2) / mass
      = ∫ ξ, ω ξ * ξ ^ 2 ∂ν := by
    simp only [q]
    rw [hk, mul_div_cancel_left₀ _ hm0]
  rw [hv] at hderiv
  exact hderiv
