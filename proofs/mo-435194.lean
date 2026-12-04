import OMAStatements.S_mo_435194
import Mathlib

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n H _ _ ρ _
  haveI : Invertible (Nat.card H : ℝ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set V := ρ.invariants with hV
  set d := Module.finrank ℝ V with hd
  refine ⟨d, (Representation.card_inv_mul_sum_char_eq_finrank ρ).symm, ?_⟩
  have hfr : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) := by simp [hd]
  let L : V ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfr
  set s : Set (Fin d → ℝ) := L '' closedBall (0 : V) 1 with hs
  set t : Set (Fin d → ℝ) := closedBall (0 : Fin d → ℝ) 1 with ht
  have hs' : s = L.symm ⁻¹' closedBall (0 : V) 1 := by
    ext x; rw [hs, Set.mem_preimage]; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨L.symm x, hx, by simp⟩
  have hsc : Convex ℝ s := (convex_closedBall (0 : V) 1).linear_image L.toLinearMap
  have hs0 : s ∈ nhds (0 : Fin d → ℝ) := by
    rw [hs']
    apply L.symm.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]; exact closedBall_mem_nhds _ one_pos
  have hscomp : IsCompact s := (isCompact_closedBall (0 : V) 1).image L.continuous
  have hsb : Bornology.IsVonNBounded ℝ s :=
    NormedSpace.isVonNBounded_iff ℝ |>.mpr hscomp.isBounded
  have htc : Convex ℝ t := convex_closedBall _ _
  have ht0 : t ∈ nhds (0 : Fin d → ℝ) := closedBall_mem_nhds _ one_pos
  have htb : Bornology.IsVonNBounded ℝ t :=
    NormedSpace.isVonNBounded_iff ℝ |>.mpr isBounded_closedBall
  let Φ := gaugeRescaleHomeomorph s t hsc hs0 hsb htc ht0 htb
  have himg := image_gaugeRescaleHomeomorph_closure hsc hs0 hsb htc ht0 htb
  rw [hscomp.isClosed.closure_eq, isClosed_closedBall.closure_eq] at himg
  let e : V ≃ₜ (Fin d → ℝ) := L.toHomeomorph.trans Φ
  have he : e '' closedBall (0 : V) 1 = t := by
    show e '' _ = closedBall (0 : Fin d → ℝ) 1
    rw [← himg]; exact Set.image_comp (⇑Φ) (⇑L) (closedBall (0 : V) 1)
  exact ⟨(e.image (closedBall (0 : V) 1)).trans (Homeomorph.setCongr he)⟩
