import OMAStatements.S_mo_428763

open OMA.S_mo_428763
open MeasureTheory Function
open scoped InnerProductSpace NNReal

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_428763.main := by
  intro b q hb hq hl
  have hZH : Z ≤ H := by
    unfold Z H
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro u ⟨f, hf, hj, _⟩
    exact ⟨f, hf, hj⟩
  have hClosed : IsClosed (Z : Set E) := by
    unfold Z
    exact Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace Z := hClosed.isComplete.completeSpace_coe
  let P := Z.starProjection
  let B : E → E := fun u => PiLp.single 2 0 (hl.compLp hb (u 0))
  let F : E → E → E := fun g u => g + P (B u - g)
  have hB (u v : E) : ‖B u - B v‖ ≤ (q : ℝ) * ‖u - v‖ := by
    change ‖(PiLp.single 2 (0 : Fin 3) (hl.compLp hb (u 0)) : E) -
      PiLp.single 2 0 (hl.compLp hb (v 0))‖ ≤ _
    rw [← PiLp.single_sub, PiLp.norm_single]
    calc
      _ ≤ (q : ℝ) * ‖u 0 - v 0‖ := hl.norm_compLp_sub_le hb _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0) q.coe_nonneg
  have hF (g : E) : ContractingWith q (F g) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖g + P (B u - g) - (g + P (B v - g))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact (Z.norm_starProjection_apply_le _).trans (hB u v)
  have hReaction (u : E) :
      ∀ᵐ x ∂μ, (u 0 - hl.compLp hb (u 0)) x = u 0 x - b (u 0 x) := by
    filter_upwards [Lp.coeFn_sub (u 0) (hl.compLp hb (u 0)), hl.coeFn_compLp hb (u 0)]
      with x hx hbx
    simpa only [Pi.sub_apply, Function.comp_apply, hbx] using hx
  have hInner (v u : E) :
      ⟪v, u - B u⟫_ℂ =
        ⟪v 1, u 1⟫_ℂ + ⟪v 2, u 2⟫_ℂ + ⟪v 0, u 0 - hl.compLp hb (u 0)⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [B, PiLp.sub_apply, add_comm, add_left_comm, add_assoc]
  have hWeak (g : E) (hg : g ∈ H) (u : E) : weak b g u ↔ IsFixedPt (F g) u := by
    constructor
    · rintro ⟨_, huz, r, hr, ht⟩
      have hre : r = u 0 - hl.compLp hb (u 0) := by
        apply Lp.ext
        filter_upwards [hr, hReaction u] with x hx hy
        exact hx.trans hy.symm
      subst r
      have hort : B u - g - (u - g) ∈ Zᗮ := by
        rw [sub_sub_sub_cancel_right, ← neg_sub, Submodule.neg_mem_iff]
        exact (Z.mem_orthogonal _).2 fun v hv => (hInner v u).trans (ht v hv)
      have hp := Submodule.eq_starProjection_of_mem_orthogonal (K := Z) huz hort
      change g + P (B u - g) = u
      rw [show P (B u - g) = u - g from hp]
      abel
    · intro hf
      have he : g + P (B u - g) = u := hf
      have hz : u - g ∈ Z := by
        rw [← he, add_sub_cancel_left]
        exact Z.starProjection_apply_mem _
      refine ⟨?_, hz, u 0 - hl.compLp hb (u 0), hReaction u, fun v hv => ?_⟩
      · rw [← he]
        exact H.add_mem hg (hZH (Z.starProjection_apply_mem _))
      · rw [← hInner]
        have hort : u - B u ∈ Zᗮ := by
          have heq : u - B u = -(B u - g - P (B u - g)) := calc
            u - B u = (g + P (B u - g)) - B u :=
              congrArg (fun x => x - B u) he.symm
            _ = _ := by abel
          rw [heq]
          exact Zᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal (K := Z) _)
        exact (Z.mem_orthogonal _).1 hort v hv
  refine ⟨?_, ?_⟩
  · intro g hg
    refine ⟨(hF g).fixedPoint (F g),
      (hWeak g hg _).2 (hF g).fixedPoint_isFixedPt, fun v hv => ?_⟩
    exact (hF g).fixedPoint_unique ((hWeak g hg v).1 hv)
  · intro g hg h hh u v hu hv w hw
    have hu' : g + P (B u - g) = u := (hWeak g hg u).1 hu
    have hv' : h + P (B v - h) = v := (hWeak h hh v).1 hv
    have hPw : P w = w := Z.starProjection_eq_self_iff.mpr hw
    have hdecomp : u - v = Zᗮ.starProjection (g - h - w) + P (B u - B v) := by
      rw [Submodule.starProjection_orthogonal_val]
      change u - v = g - h - w - P (g - h - w) + P (B u - B v)
      calc
        u - v = (g + P (B u - g)) - (h + P (B v - h)) :=
          congrArg₂ (· - ·) hu'.symm hv'.symm
        _ = _ := by
          simp only [map_sub, hPw]
          abel
    have hn : ‖u - v‖ ≤ ‖g - h - w‖ + (q : ℝ) * ‖u - v‖ := by
      calc
        ‖u - v‖ = _ := congrArg norm hdecomp
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (Zᗮ.norm_starProjection_apply_le _)
          ((Z.norm_starProjection_apply_le _).trans (hB u v))
    rw [sub_mul, one_mul]
    linarith
