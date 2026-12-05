import OMAStatements.S_mo_289154
import Mathlib
open OMA.S_mo_289154 Bornology

theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have hc (g : F →L[𝕜] 𝕜) : Continuous (g.toLinearMap.comp f) := by
      apply h
      intro s hs
      change IsVonNBounded 𝕜 (((g : F → 𝕜) ∘ (f : E → F)) '' s)
      rw [Set.image_comp]
      exact (hf s hs).image g
    have he : {p : E × F | f p.1 = p.2} = ⋂ g : F →L[𝕜] 𝕜, {p | g (f p.1) = g p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro e g; rw [e]
      · intro hh
        exact SeparatingDual.eq_iff_forall_dual_eq.mpr hh
    rw [he]
    exact isClosed_iInter fun g => isClosed_eq ((hc g).comp continuous_fst) (g.continuous.comp continuous_snd)
  · intro h f hf
    have hg := h 𝕜 f hf
    have hk : IsClosed (f.ker : Set E) := hg.preimage (continuous_id.prodMk (continuous_const (y := (0 : 𝕜))))
    exact f.continuous_of_isClosed_ker hk
