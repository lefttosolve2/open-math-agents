import OMAStatements.S_mo_428763
import Mathlib

-- Problem: mo-428763
-- Upstream: https://mathoverflow.net/questions/428763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace NNReal ContDiff


namespace OMA.Aux_mo_428763

open OMA.S_mo_428763

private theorem zeroBoundary_le : Z ≤ H :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (by
    rintro u ⟨f, hf, hjet, _⟩
    exact ⟨f, hf, hjet⟩))

local instance : CompleteSpace Z :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private noncomputable def reactionLift {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (u : E) : E :=
  PiLp.single 2 0 (hb.compLp hb0 (u 0))

private theorem reactionLift_bound {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (u v : E) :
    ‖reactionLift hb hb0 u - reactionLift hb hb0 v‖ ≤ (q : ℝ) * ‖u - v‖ := by
  have heq : reactionLift hb hb0 u - reactionLift hb hb0 v =
      (PiLp.single 2 0 (hb.compLp hb0 (u 0) - hb.compLp hb0 (v 0)) : E) := by
    ext i
    by_cases hi : i = 0 <;> simp [reactionLift, hi]
  rw [heq, PiLp.norm_single]
  exact (hb.norm_compLp_sub_le hb0 (u 0) (v 0)).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0) q.coe_nonneg)

private theorem weak_iff_orthogonal {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (g u : E) :
    weak b g u ↔ u ∈ H ∧ u - g ∈ Z ∧ u - reactionLift hb hb0 u ∈ Zᗮ := by
  let r : L := u 0 - hb.compLp hb0 (u 0)
  have hr : ∀ᵐ x ∂μ, r x = u 0 x - b (u 0 x) := by
    filter_upwards [Lp.coeFn_sub (u 0) (hb.compLp hb0 (u 0)),
      hb.coeFn_compLp hb0 (u 0)] with x hx hy
    exact hx.trans (congrArg (u 0 x - ·) hy)
  have hinner (v : E) :
      ⟪v, u - reactionLift hb hb0 u⟫_ℂ =
        ⟪v 1, u 1⟫_ℂ + ⟪v 2, u 2⟫_ℂ + ⟪v 0, r⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [reactionLift, r, add_comm, add_assoc]
  constructor
  · rintro ⟨hu, hug, s, hs, htest⟩
    have hrs : s = r := by
      apply Lp.ext
      filter_upwards [hs, hr] with x hx hy
      exact hx.trans hy.symm
    refine ⟨hu, hug, (Z.mem_orthogonal _).2 fun v hv => ?_⟩
    rw [hinner, ← hrs]
    exact htest v hv
  · rintro ⟨hu, hug, horth⟩
    exact ⟨hu, hug, r, hr, fun v hv => (hinner v).symm.trans
      ((Z.mem_orthogonal _).1 horth v hv)⟩

private noncomputable def update {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (g u : E) : E :=
  Zᗮ.starProjection g + Z.starProjection (reactionLift hb hb0 u)

private theorem weak_iff_fixed {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (g u : E) (hg : g ∈ H) :
    weak b g u ↔ Function.IsFixedPt (update hb hb0 g) u := by
  rw [weak_iff_orthogonal hb hb0]
  change _ ↔ update hb hb0 g u = u
  rw [update, Submodule.starProjection_orthogonal_val]
  constructor
  · rintro ⟨_, hug, horth⟩
    have hz := Z.starProjection_eq_self_iff.mpr hug
    have ho := Z.starProjection_apply_eq_zero_iff.mpr horth
    rw [map_sub] at hz ho
    have hp := sub_eq_zero.mp ho
    calc
      _ = g + (Z.starProjection u - Z.starProjection g) := by
        rw [hp]
        abel
      _ = u := by
        rw [hz]
        abel
  · intro h
    have hz : u - g = Z.starProjection (reactionLift hb hb0 u) - Z.starProjection g := by
      conv_lhs => rw [← h]
      abel
    have hug : u - g ∈ Z := by
      rw [hz]
      exact Z.sub_mem (Z.starProjection_apply_mem _) (Z.starProjection_apply_mem _)
    refine ⟨?_, hug, ?_⟩
    · simpa only [sub_add_cancel] using H.add_mem (zeroBoundary_le hug) hg
    · have heq : u - reactionLift hb hb0 u =
          (g - Z.starProjection g) -
            (reactionLift hb hb0 u - Z.starProjection (reactionLift hb hb0 u)) := by
        calc
          _ = (g - Z.starProjection g + Z.starProjection (reactionLift hb hb0 u)) -
                reactionLift hb hb0 u := congrArg (· - reactionLift hb hb0 u) h.symm
          _ = _ := by abel
      rw [heq]
      exact Zᗮ.sub_mem (Z.sub_starProjection_mem_orthogonal _) (Z.sub_starProjection_mem_orthogonal _)

private theorem projected_reaction_bound {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (u v : E) :
    ‖Z.starProjection (reactionLift hb hb0 u) - Z.starProjection (reactionLift hb hb0 v)‖ ≤
      (q : ℝ) * ‖u - v‖ := by
  rw [← map_sub]
  exact (Z.norm_starProjection_apply_le _).trans (reactionLift_bound hb hb0 u v)

private theorem update_contracts {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) (hq : q < 1) (g : E) : ContractingWith q (update hb hb0 g) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  simpa only [dist_eq_norm, update, add_sub_add_left_eq_sub] using
    projected_reaction_bound hb hb0 u v

private theorem stability {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b)
    (hb0 : b 0 = 0) {g h u v : E} (hg : g ∈ H) (hh : h ∈ H)
    (hu : weak b g u) (hv : weak b h v) (w : E) (hw : w ∈ Z) :
    (1 - (q : ℝ)) * ‖u - v‖ ≤ ‖g - h - w‖ := by
  have hpu : update hb hb0 g u = u := (weak_iff_fixed hb hb0 g u hg).mp hu
  have hpv : update hb hb0 h v = v := (weak_iff_fixed hb hb0 h v hh).mp hv
  have hw0 : Zᗮ.starProjection w = 0 :=
    Zᗮ.starProjection_apply_eq_zero_iff.mpr (Z.le_orthogonal_orthogonal hw)
  have heq : u - v = Zᗮ.starProjection (g - h - w) +
      (Z.starProjection (reactionLift hb hb0 u) - Z.starProjection (reactionLift hb hb0 v)) := by
    conv_lhs => rw [← hpu, ← hpv]
    simp only [update, map_sub, hw0, sub_zero]
    abel
  have hbound : ‖u - v‖ ≤ ‖g - h - w‖ + (q : ℝ) * ‖u - v‖ := by
    conv_lhs => rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (Zᗮ.norm_starProjection_apply_le _)
      (projected_reaction_bound hb hb0 u v))
  rw [sub_mul, one_mul]
  exact sub_le_iff_le_add.mpr hbound

end OMA.Aux_mo_428763

open OMA.Aux_mo_428763 in
theorem OMA.solution : type_of% @OMA.S_mo_428763.main := by
  intro b q hb0 hq hb
  constructor
  · intro g hg
    have hc := update_contracts hb hb0 hq g
    refine ⟨hc.fixedPoint, (weak_iff_fixed hb hb0 g _ hg).mpr hc.fixedPoint_isFixedPt, ?_⟩
    intro u hu
    exact hc.fixedPoint_unique ((weak_iff_fixed hb hb0 g u hg).mp hu)
  · intro g hg h hh u v hu hv w hw
    exact stability hb hb0 hg hh hu hv w hw
