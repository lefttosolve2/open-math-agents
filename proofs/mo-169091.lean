import OMAStatements.S_mo_169091
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set
open scoped Pointwise

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hscale hdisjoint
  let B := Metric.closedBall (0 : V) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- Encode the subspace parameter in the compact unit ball.
  let F : WeakDual ℝ X × B → WeakDual ℝ X :=
    fun p => (1 - ‖(p.2 : V)‖) • p.1 - T (p.2 : V)
  have hcoe : Continuous (fun p : WeakDual ℝ X × B => (p.2 : V)) :=
    continuous_subtype_val.comp continuous_snd
  have hF : Continuous F :=
    ((continuous_const.sub hcoe.norm).smul continuous_fst).sub (T.continuous.comp hcoe)
  have hclosed : IsClosed (Prod.fst '' (F ⁻¹' C)) :=
    isClosedMap_fst_of_compactSpace _ (hC.preimage hF)
  suffices heq : C + range T = Prod.fst '' (F ⁻¹' C) by
    rw [heq]
    exact hclosed
  ext x
  constructor
  · rintro ⟨c, hc, _, ⟨v, rfl⟩, rfl⟩
    let a : ℝ := (1 + ‖v‖)⁻¹
    have hden : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    have ha : 0 < a := inv_pos.mpr hden
    have hnorm : ‖a • v‖ = ‖v‖ / (1 + ‖v‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv]
      exact mul_comm _ _
    have hball : a • v ∈ B := by
      change dist (a • v) 0 ≤ 1
      rw [dist_zero_right, hnorm]
      exact le_of_lt ((div_lt_one hden).2 (by linarith))
    have hfactor : 1 - ‖a • v‖ = a := by
      rw [hnorm]
      change 1 - ‖v‖ / (1 + ‖v‖) = (1 + ‖v‖)⁻¹
      field_simp
      ring
    refine ⟨(c + T v, ⟨a • v, hball⟩), ?_, rfl⟩
    change (1 - ‖a • v‖) • (c + T v) - T (a • v) ∈ C
    rw [hfactor, map_smul, smul_add, add_sub_cancel_right]
    exact hscale a ha c hc
  · rintro ⟨⟨y, u⟩, hu, rfl⟩
    change (1 - ‖(u : V)‖) • y - T (u : V) ∈ C at hu
    have hle : ‖(u : V)‖ ≤ 1 := by
      have hb := u.property
      change dist (u : V) 0 ≤ 1 at hb
      simpa only [dist_zero_right] using hb
    -- The boundary would give a nonzero vector in the intersection.
    have hlt : ‖(u : V)‖ < 1 := by
      refine lt_of_le_of_ne hle (fun heq => ?_)
      rw [heq, sub_self, zero_smul, zero_sub] at hu
      have hz := hdisjoint _ hu ⟨-(u : V), map_neg T _⟩
      have hu0 : (u : V) = 0 := hT (by simpa using hz)
      simp [hu0] at heq
    let b : ℝ := 1 - ‖(u : V)‖
    have hb : 0 < b := sub_pos.mpr hlt
    have hc := hscale b⁻¹ (inv_pos.mpr hb) _ hu
    refine ⟨_, hc, T (b⁻¹ • (u : V)), ⟨_, rfl⟩, ?_⟩
    change b⁻¹ • (b • y - T (u : V)) + T (b⁻¹ • (u : V)) = y
    rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, sub_add_cancel]
