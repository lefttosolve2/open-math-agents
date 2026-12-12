import OMAStatements.S_mo_428763

/- Crux: For every complex submodule K of E with an orthogonal projection,
every g : E, every q : ℝ≥0 with q < 1, and every F : E → E with
LipschitzWith q F, there exists exactly one u : E such that
P_{Kᗮ}(g) + P_K(F(u)) = u, where P_M is orthogonal projection onto M. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace NNReal
open OMA.S_mo_428763

private theorem projected_fixed_point
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (g : E)
    {q : ℝ≥0} {F : E → E} (hq : q < 1) (hF : LipschitzWith q F) :
    ∃! u : E, Kᗮ.starProjection g + K.starProjection (F u) = u := by
  let T : E → E := fun u => Kᗮ.starProjection g + K.starProjection (F u)
  have hT : ContractingWith q T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa [T] using (K.lipschitzWith_starProjection.comp hF).dist_le_mul x y
  exact ⟨hT.fixedPoint T, hT.fixedPoint_isFixedPt, fun _ hy => hT.fixedPoint_unique hy⟩

private theorem projected_eq_iff
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {g a u : E} :
    Kᗮ.starProjection g + K.starProjection a = u ↔ u - g ∈ K ∧ u - a ∈ Kᗮ := by
  constructor
  · intro hu
    have hg : u - g = K.starProjection (a - g) := by
      rw [← hu, K.starProjection_orthogonal_val, map_sub]
      abel
    have ha : u - a = Kᗮ.starProjection (g - a) := by
      rw [← hu, map_sub, K.starProjection_orthogonal_val, K.starProjection_orthogonal_val]
      abel
    exact ⟨hg ▸ K.starProjection_apply_mem _, ha ▸ Kᗮ.starProjection_apply_mem _⟩
  · rintro ⟨hg, ha⟩
    have hp : K.starProjection (a - g) = u - g := by
      apply K.eq_starProjection_of_mem_orthogonal hg
      have he : a - g - (u - g) = -(u - a) := by abel
      rw [he]
      exact Kᗮ.neg_mem ha
    calc
      Kᗮ.starProjection g + K.starProjection a = g + K.starProjection (a - g) := by
        rw [K.starProjection_orthogonal_val, map_sub]
        abel
      _ = u := by
        rw [hp]
        abel

private def liftedReaction {b : ℂ → ℂ} {q : ℝ≥0}
    (h0 : b 0 = 0) (hb : LipschitzWith q b) (u : E) : E :=
  PiLp.single 2 0 (hb.compLp h0 (u 0))

private theorem liftedReaction_lipschitz {b : ℂ → ℂ} {q : ℝ≥0}
    (h0 : b 0 = 0) (hb : LipschitzWith q b) : LipschitzWith q (liftedReaction h0 hb) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, liftedReaction, ← PiLp.single_sub, PiLp.norm_single]
  exact (hb.norm_compLp_sub_le h0 _ _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0) q.coe_nonneg)

private theorem weak_iff_orthogonal {b : ℂ → ℂ} {q : ℝ≥0}
    (h0 : b 0 = 0) (hb : LipschitzWith q b) {g u : E} :
    weak b g u ↔ u ∈ H ∧ u - g ∈ Z ∧ u - liftedReaction h0 hb u ∈ Zᗮ := by
  let r : L := u 0 - hb.compLp h0 (u 0)
  have hr : ∀ᵐ x ∂μ, r x = u 0 x - b (u 0 x) := by
    filter_upwards [Lp.coeFn_sub (u 0) (hb.compLp h0 (u 0)), hb.coeFn_compLp h0 (u 0)]
      with x hsub hcomp
    exact hsub.trans (congrArg (fun y : ℂ => u 0 x - y) hcomp)
  have hi (v : E) :
      ⟪v, u - liftedReaction h0 hb u⟫_ℂ =
        ⟪v 1, u 1⟫_ℂ + ⟪v 2, u 2⟫_ℂ + ⟪v 0, r⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [liftedReaction, r]
    abel
  constructor
  · rintro ⟨hu, hug, r', hr', hw⟩
    have he : r' = r := by
      apply Lp.ext
      filter_upwards [hr', hr] with x hx hy
      exact hx.trans hy.symm
    refine ⟨hu, hug, (Z.mem_orthogonal _).2 fun v hv => ?_⟩
    rw [hi, ← he]
    exact hw v hv
  · rintro ⟨hu, hug, horth⟩
    exact ⟨hu, hug, r, hr, fun v hv => (hi v).symm.trans ((Z.mem_orthogonal _).1 horth v hv)⟩

theorem OMA.solution : type_of% @OMA.S_mo_428763.main := by
  intro b q h0 hq hb
  have hZH : Z ≤ H := by
    unfold Z H
    exact Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨f, hf, hj, _⟩ => ⟨f, hf, hj⟩)
  letI : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let B : E → E := liftedReaction h0 hb
  have hB : LipschitzWith q B := liftedReaction_lipschitz h0 hb
  have weakProjected {g : E} (hg : g ∈ H) (u : E) :
      weak b g u ↔ Zᗮ.starProjection g + Z.starProjection (B u) = u := by
    rw [weak_iff_orthogonal h0 hb]
    constructor
    · exact fun hu => (projected_eq_iff Z).2 hu.2
    · intro hp
      obtain ⟨hzg, hzo⟩ := (projected_eq_iff Z).1 hp
      exact ⟨by simpa using H.add_mem (hZH hzg) hg, hzg, hzo⟩
  constructor
  · intro g hg
    obtain ⟨u, hu, huniq⟩ := projected_fixed_point Z g hq hB
    exact ⟨u, (weakProjected hg u).2 hu, fun v hv => huniq v ((weakProjected hg v).1 hv)⟩
  · intro g hg h hh u v hu hv w hw
    have hpu := (weakProjected hg u).1 hu
    have hpv := (weakProjected hh v).1 hv
    have hpw : Zᗮ.starProjection w = 0 := by
      rw [Z.starProjection_orthogonal_val, Z.starProjection_eq_self_iff.mpr hw, sub_self]
    have hd :
        u - v = Zᗮ.starProjection (g - h - w) + Z.starProjection (B u - B v) := by
      simp only [map_sub, hpw, sub_zero]
      calc
        u - v = (Zᗮ.starProjection g + Z.starProjection (B u)) -
            (Zᗮ.starProjection h + Z.starProjection (B v)) := congrArg₂ (· - ·) hpu.symm hpv.symm
        _ = _ := by abel
    have hL : ‖B u - B v‖ ≤ (q : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using hB.dist_le_mul u v
    have hnorm : ‖u - v‖ ≤ ‖g - h - w‖ + (q : ℝ) * ‖u - v‖ := calc
      ‖u - v‖ = ‖Zᗮ.starProjection (g - h - w) + Z.starProjection (B u - B v)‖ :=
        congrArg norm hd
      _ ≤ ‖Zᗮ.starProjection (g - h - w)‖ + ‖Z.starProjection (B u - B v)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (Zᗮ.norm_starProjection_apply_le _)
        ((Z.norm_starProjection_apply_le _).trans hL)
    rw [sub_mul, one_mul]
    exact sub_le_iff_le_add.mpr hnorm
