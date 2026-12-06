import OMAStatements.S_mo_501459

/-!
# Proof of OMA.S_mo_501459.main

For `S1`, since `D` is bounded, `ν = volume.restrict D` is a finite measure, so composition
with any `g ∈ BC(ℝ, ℝ)` sends `u ∈ L²(ν)` into `L²(ν)` and defines a continuous map
`Φ : BC(ℝ, ℝ) → L²(ν)` (bounding the `L²` distance by `‖g₁ - g₂‖_∞ * ν(univ)^{1/2}`).
Composing `Φ` with `f` preserves `AEStronglyMeasurable`.
For `¬ S2`, take `n = 1`, `D = ball 0 1`, `Ω = Unit`, `μ = dirac ()`, and the `1`-Lipschitz
bounded continuous clamp function `s ↦ max 0 (min s 1)`. If `f () ∘ u = a + b u` a.e.
with `b` linear, testing `u = 0`, `const (1/2)`, and `4 • const (1/2)` forces `1 = 2` a.e.
on the positive-measure ball `D`.
-/

namespace OMA.P_mo_501459

open MeasureTheory

private lemma memLp_comp_bcf {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (u : Lp ℝ 2 (volume.restrict D))
    (g : BoundedContinuousFunction ℝ ℝ) :
    MemLp (fun x => g (u x)) 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD_bdd.measure_lt_top⟩
  refine MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖ ?_
  exact Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (u x)

private noncomputable def composeOp {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (u : Lp ℝ 2 (volume.restrict D))
    (g : BoundedContinuousFunction ℝ ℝ) : Lp ℝ 2 (volume.restrict D) :=
  (memLp_comp_bcf hD_bdd u g).toLp (fun x => g (u x))

private lemma continuous_composeOp {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded D) (u : Lp ℝ 2 (volume.restrict D)) :
    Continuous (composeOp hD_bdd u) := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD_bdd.measure_lt_top⟩
  rw [Metric.continuous_iff]
  intro g₁ ε hε
  let M : ℝ := (volume D).toReal ^ (1 / 2 : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun g₂ hg => ?_⟩
  have hae : (fun x => ⇑(composeOp hD_bdd u g₂ - composeOp hD_bdd u g₁) x) =ᵐ[volume.restrict D]
      fun x => g₂ (u x) - g₁ (u x) := by
    have h1 := MemLp.coeFn_toLp (memLp_comp_bcf hD_bdd u g₁)
    have h2 := MemLp.coeFn_toLp (memLp_comp_bcf hD_bdd u g₂)
    have hsub := Lp.coeFn_sub (composeOp hD_bdd u g₂) (composeOp hD_bdd u g₁)
    filter_upwards [h1, h2, hsub] with x hx1 hx2 hxs
    simp only [Pi.sub_apply] at hxs
    dsimp only [composeOp] at hxs hx1 hx2
    dsimp only [composeOp]
    rw [hxs, hx2, hx1]
  have hbound : ∀ᵐ x ∂(volume.restrict D), ‖g₂ (u x) - g₁ (u x)‖ ≤ ‖g₂ - g₁‖ := by
    refine Filter.Eventually.of_forall fun x => ?_
    exact (g₂ - g₁).norm_coe_le_norm (u x)
  have help : eLpNorm (fun x => g₂ (u x) - g₁ (u x)) 2 (volume.restrict D) ≤
      ((volume.restrict D) Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal ‖g₂ - g₁‖ :=
    eLpNorm_le_of_ae_bound hbound
  have hnorm_le : dist (composeOp hD_bdd u g₂) (composeOp hD_bdd u g₁) ≤
      ‖g₂ - g₁‖ * (volume D).toReal ^ (1 / 2 : ℝ) := by
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae]
    have hreal : (eLpNorm (fun x => g₂ (u x) - g₁ (u x)) 2 (volume.restrict D)).toReal ≤
        (((volume.restrict D) Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal ‖g₂ - g₁‖).toReal := by
      refine ENNReal.toReal_mono ?_ help
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top
    calc
      (eLpNorm (fun x => g₂ (u x) - g₁ (u x)) 2 (volume.restrict D)).toReal
        ≤ (((volume.restrict D) Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal ‖g₂ - g₁‖).toReal := hreal
      _ = ((volume.restrict D) Set.univ).toReal ^ (1 / (2 : ℝ)) * ‖g₂ - g₁‖ := by
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _),
              ENNReal.toReal_ofNat, one_div]
      _ = ‖g₂ - g₁‖ * (volume D).toReal ^ (1 / 2 : ℝ) := by
            simp [mul_comm]
  have hdist : ‖g₂ - g₁‖ < ε / M := by
    rwa [← dist_eq_norm]
  calc
    dist (composeOp hD_bdd u g₂) (composeOp hD_bdd u g₁)
      ≤ ‖g₂ - g₁‖ * (volume D).toReal ^ (1 / 2 : ℝ) := hnorm_le
    _ ≤ ‖g₂ - g₁‖ * M := by
          gcongr
          linarith
    _ < (ε / M) * M := by gcongr
    _ = ε := div_mul_cancel₀ ε hM.ne'

private def clampReal (s : ℝ) : ℝ := max 0 (min s 1)

private lemma clampReal_nonneg (s : ℝ) : 0 ≤ clampReal s :=
  le_max_left 0 (min s 1)

private lemma clampReal_le_one (s : ℝ) : clampReal s ≤ 1 :=
  max_le zero_le_one (min_le_right s 1)

private lemma clampReal_sub_le {s t : ℝ} (h : s ≤ t) :
    0 ≤ clampReal t - clampReal s ∧ clampReal t - clampReal s ≤ t - s := by
  unfold clampReal
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

private lemma clampReal_lipschitz (s t : ℝ) : |clampReal s - clampReal t| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · obtain ⟨h0, h1⟩ := clampReal_sub_le hst
    rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h1
  · obtain ⟨h0, h1⟩ := clampReal_sub_le hts
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h1

private noncomputable def clampBCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨clampReal, continuous_const.max (continuous_id.min continuous_const)⟩
    1 (fun s t => by
      rw [Real.dist_eq]
      change |clampReal s - clampReal t| ≤ 1
      rw [abs_le]
      constructor <;> linarith [clampReal_nonneg s, clampReal_le_one s,
        clampReal_nonneg t, clampReal_le_one t])

private lemma clampBCF_apply (s : ℝ) : clampBCF s = clampReal s := rfl

end OMA.P_mo_501459

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  constructor
  · intro n D _ hD_bdd Ω _ μ f hf u
    refine ⟨fun ω => OMA.P_mo_501459.composeOp hD_bdd u (f ω), ?_, ?_⟩
    · intro ω
      exact MeasureTheory.MemLp.coeFn_toLp (OMA.P_mo_501459.memLp_comp_bcf hD_bdd u (f ω))
    · exact (OMA.P_mo_501459.continuous_composeOp hD_bdd u).comp_aestronglyMeasurable hf
  · intro hS2
    let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume.restrict D
    have hD_open : IsOpen D := Metric.isOpen_ball
    have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball
    have : MeasureTheory.IsFiniteMeasure ν := ⟨by simpa [ν, D] using hD_bdd.measure_lt_top⟩
    have hD_pos : 0 < ν Set.univ := by
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact hD_open.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let μ : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
    let f : Unit → BoundedContinuousFunction ℝ ℝ := fun _ => OMA.P_mo_501459.clampBCF
    have hf_ae : MeasureTheory.AEStronglyMeasurable f μ :=
      MeasureTheory.aestronglyMeasurable_const
    have hLip : ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : MeasureTheory.Lp ℝ 2 ν,
        MeasureTheory.eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 ν ≤
          ENNReal.ofReal K * MeasureTheory.eLpNorm (fun x => u x - v x) 2 ν := by
      refine Filter.Eventually.of_forall fun ω => ⟨1, fun u v => ?_⟩
      rw [ENNReal.ofReal_one, one_mul]
      refine MeasureTheory.eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [f]
      rw [OMA.P_mo_501459.clampBCF_apply, OMA.P_mo_501459.clampBCF_apply, Real.norm_eq_abs]
      exact OMA.P_mo_501459.clampReal_lipschitz (u x) (v x)
    have haff := hS2 1 D hD_open hD_bdd Unit μ f hf_ae hLip
    rw [MeasureTheory.ae_dirac_eq, Filter.eventually_pure] at haff
    rcases haff with ⟨a, b, hab⟩
    have ha0 : (a : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] 0 := by
      have h0 := hab 0
      have hb0 : (b 0 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] 0 := by
        rw [map_zero]
        exact MeasureTheory.Lp.coeFn_zero ℝ 2 ν
      have hu0 : (0 : MeasureTheory.Lp ℝ 2 ν) =ᵐ[ν] 0 := MeasureTheory.Lp.coeFn_zero ℝ 2 ν
      filter_upwards [h0, hb0, hu0] with x hx hbx hux
      simp only [Pi.zero_apply] at hbx hux
      have hf0 : f () ((0 : MeasureTheory.Lp ℝ 2 ν) x) = 0 := by
        rw [hux]
        dsimp only [f]
        rw [OMA.P_mo_501459.clampBCF_apply]
        norm_num [OMA.P_mo_501459.clampReal]
      rw [hf0, hbx, add_zero] at hx
      exact hx.symm
    have hhalf_mem : MeasureTheory.MemLp (fun _ : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ)) 2 ν :=
      MeasureTheory.memLp_const (1 / 2 : ℝ)
    let u1 : MeasureTheory.Lp ℝ 2 ν := hhalf_mem.toLp (fun _ => 1 / 2)
    have hu1_ae : (u1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] fun _ => 1 / 2 :=
      MeasureTheory.MemLp.coeFn_toLp hhalf_mem
    have hbu1 : (b u1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] fun _ => 1 / 2 := by
      have h1 := hab u1
      filter_upwards [h1, ha0, hu1_ae] with x hx hax hux
      simp only [Pi.zero_apply] at hax
      have hf1 : f () (u1 x) = 1 / 2 := by
        rw [hux]
        dsimp only [f]
        rw [OMA.P_mo_501459.clampBCF_apply]
        norm_num [OMA.P_mo_501459.clampReal]
      rw [hf1, hax, zero_add] at hx
      exact hx.symm
    let u4 : MeasureTheory.Lp ℝ 2 ν := (4 : ℝ) • u1
    have hu4_ae : (u4 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] fun _ => 2 := by
      have hsmul := MeasureTheory.Lp.coeFn_smul (4 : ℝ) u1
      filter_upwards [hsmul, hu1_ae] with x hx hux
      dsimp only [u4]
      rw [hx]
      simp only [Pi.smul_apply, smul_eq_mul, hux]
      norm_num
    have hbu4 : (b u4 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] fun _ => 2 := by
      have hsmul := MeasureTheory.Lp.coeFn_smul (4 : ℝ) (b u1)
      have hmap : b u4 = (4 : ℝ) • b u1 := map_smul b 4 u1
      filter_upwards [hsmul, hbu1] with x hx hbx
      rw [hmap, hx]
      simp only [Pi.smul_apply, smul_eq_mul, hbx]
      norm_num
    have hcontra : ∀ᵐ x ∂ν, (1 : ℝ) = 2 := by
      have h4 := hab u4
      filter_upwards [h4, ha0, hu4_ae, hbu4] with x hx hax hux hbx
      simp only [Pi.zero_apply] at hax
      have hf4 : f () (u4 x) = 1 := by
        rw [hux]
        dsimp only [f]
        rw [OMA.P_mo_501459.clampBCF_apply]
        norm_num [OMA.P_mo_501459.clampReal]
      rw [hf4, hax, zero_add, hbx] at hx
      exact hx
    have hne_bot : (MeasureTheory.ae ν).NeBot :=
      MeasureTheory.ae_neBot.mpr (fun h => hD_pos.ne' (by simp [h]))
    obtain ⟨_, h12⟩ := hcontra.exists
    norm_num at h12
