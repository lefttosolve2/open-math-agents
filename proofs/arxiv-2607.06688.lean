import OMAStatements.S_arxiv_2607_06688
import Mathlib

/-!
By the chain rule the derivative is `df (-(J v)) = -ω v (J v)`. Since `ω w w = 0` for all `w`, the
form is antisymmetric: `ω (J v) v = -ω v (J v)`. With `J (J v) = -v` this gives
`metricSq = (ω v (J v) - ω (J v) v) / 2 = ω v (J v)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _ J hJ ω hω _ μ p t hp df v hd hdual hflow
  have hcomp := hd.comp_hasDerivAt t hflow
  have hanti : ω (p t) (J v) v = -(ω (p t) v (J v)) := by
    have h1 := hω (p t) hp (v + J v)
    have h2 := hω (p t) hp v
    have h3 := hω (p t) hp (J v)
    simp only [map_add, add_apply] at h1
    linarith
  have hval : df (-(J v))
      = -OMA.S_arxiv_2607_06688.metricSq J (ω (p t) v) (ω (p t) (J v)) v := by
    unfold OMA.S_arxiv_2607_06688.metricSq
    rw [← hdual, map_neg, hJ v, map_neg, hanti]
    ring
  rw [← hval]
  exact hcomp
