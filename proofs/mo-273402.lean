import OMAStatements.S_mo_273402
import Mathlib
open OMA.S_mo_273402
theorem OMA.solution : type_of% @OMA.S_mo_273402.main := by
  constructor
  · intro n F q hF hs
    have : HasFDerivAt (fun u => F (u,0)) _ q := hF.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q 0)
    rw [this.fderiv, ← codisjoint_iff, ← Submodule.map_eq_range_iff,
      LinearMap.range_eq_top.2 hs, ← LinearMap.range_comp, LinearMap.range_eq_top]
    rfl
  · refine ⟨Prod.snd, contDiff_snd, fun x y => ⟨(0,y), ?_⟩, ?_, fun q h => ?_⟩
    · change fderiv ℝ Prod.snd x (0,y) = y; rw [fderiv_snd]; rfl
    · ext x; exact ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, by rintro ⟨q,rfl⟩; rfl⟩
    · obtain ⟨a,ha⟩ := h 1
      change deriv (fun _ : ℝ => (0:ℝ)) q * a = 1 at ha
      simp at ha
