import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of Spatial Translation and Parabolic Leray Scaling Normalization for 3D Navier–Stokes

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1.H1` by
composing two exact symmetries of the unforced unit-viscosity 3D Navier–Stokes equations:

1. **Spatial translation (`x ↦ x + x₀`)**: shifts a point `x₀` with `u₀ x₀ ≠ 0` to the origin,
   preserving `InitialVelocityConditionDecay`, global finite-energy solutions, and finite-time
   blow-up strong solutions with unchanged Sobolev norms.
2. **Parabolic Leray scaling (`u'(x) = λ • u₁(λ • x)`, `λ = ‖u₁ 0‖⁻¹ > 0`)**: normalizes
   `‖u' 0‖ = 1` and transports both global solutions `v(x, t) = μ • v'(μ • x, μ² t)`,
   `p(x, t) = μ² p'(μ • x, μ² t)` (`μ = λ⁻¹`) and local blow-up solutions on `[0, T' / μ²)` with
   explicitly rescaled `L²` Sobolev bounds.
-/

namespace OMA.NavierStokesR1H1R1H2R1H1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma slice_x_Ici {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) : ContDiff ℝ ∞ (fun x => w x s) :=
  contDiffOn_univ.mp <|
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨mem_univ _, hs⟩)

private lemma slice_t_Ici {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (fun t => w x t) (Ici 0) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)

private lemma slice_x_Ico {w : ℝ³ → ℝ → F} {T : ℝ} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T))
    {s : ℝ} (hs : s ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => w x s) :=
  contDiffOn_univ.mp <|
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨mem_univ _, hs⟩)

private lemma slice_t_Ico {w : ℝ³ → ℝ → F} {T : ℝ} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T))
    (x : ℝ³) : ContDiffOn ℝ ∞ (fun t => w x t) (Ico 0 T) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)

private lemma laplacian_comp_sub (f : ℝ³ → ℝ³) (x₀ x : ℝ³) :
    Δ (fun y => f (y - x₀)) x = Δ f (x - x₀) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_comp_sub 2 x₀ x]

private lemma laplacian_const_smul_comp_smul {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f)
    (μ : ℝ) (x : ℝ³) :
    Δ (fun y => μ • f (μ • y)) x = μ • (μ ^ 2 • Δ f (μ • x)) := by
  have hf2 : ContDiff ℝ 2 f := contDiff_infty.1 hf 2
  have hcomp2 : ContDiff ℝ 2 (fun y : ℝ³ => f (μ • y)) :=
    hf2.comp (contDiff_id.const_smul μ)
  have h1 : Δ (fun y : ℝ³ => μ • f (μ • y)) x = μ • Δ (fun y : ℝ³ => f (μ • y)) x := by
    change Δ (μ • fun y : ℝ³ => f (μ • y)) x = _
    exact laplacian_smul μ hcomp2.contDiffAt
  rw [h1]
  congr 1
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [congrFun (iteratedFDeriv_comp_const_smul μ hf2) x]
  simp only [smul_apply]

private lemma decay_translate {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) (x₀ : ℝ³) :
    InitialVelocityConditionDecay (fun x => u₀ (x + x₀)) where
  div_free x := by
    rw [divergence, fderiv_comp_add_right x₀]
    exact hu₀.div_free (x + x₀)
  smooth := hu₀.smooth.comp (contDiff_id.add contDiff_const)
  decay m K := by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      simp only [norm_zero, add_zero, Real.one_rpow, div_one] at h0
      exact le_trans (norm_nonneg _) h0
    let a : ℝ := 1 + ‖x₀‖
    have ha_pos : 0 < a := by dsimp [a]; positivity
    by_cases hK : 0 ≤ K
    · refine ⟨a ^ K * C, fun x => ?_⟩
      rw [iteratedFDeriv_comp_add_right m x₀ x]
      have htri : 1 + ‖x‖ ≤ a * (1 + ‖x + x₀‖) := by
        have hnx : ‖x‖ ≤ ‖x + x₀‖ + ‖x₀‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (x + x₀) x₀
        have hprod : 0 ≤ ‖x₀‖ * ‖x + x₀‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        dsimp [a]
        nlinarith
      have hpow : (1 + ‖x‖) ^ K ≤ a ^ K * (1 + ‖x + x₀‖) ^ K := by
        rw [← Real.mul_rpow ha_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) htri hK
      have hpx : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      have hpy : 0 < (1 + ‖x + x₀‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      refine (hC (x + x₀)).trans ?_
      rw [div_le_div_iff₀ hpy hpx]
      nlinarith
    · have hKneg : 0 ≤ -K := by linarith
      refine ⟨a ^ (-K) * C, fun x => ?_⟩
      rw [iteratedFDeriv_comp_add_right m x₀ x]
      have htri : 1 + ‖x + x₀‖ ≤ a * (1 + ‖x‖) := by
        have hnx : ‖x + x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_add_le x x₀
        have hprod : 0 ≤ ‖x₀‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        dsimp [a]
        nlinarith
      have hpow : (1 + ‖x + x₀‖) ^ (-K) ≤ a ^ (-K) * (1 + ‖x‖) ^ (-K) := by
        rw [← Real.mul_rpow ha_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) htri hKneg
      refine (hC (x + x₀)).trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
        ← Real.rpow_neg (by positivity)]
      calc
        C * (1 + ‖x + x₀‖) ^ (-K) ≤ C * (a ^ (-K) * (1 + ‖x‖) ^ (-K)) :=
          mul_le_mul_of_nonneg_left hpow hC0
        _ = a ^ (-K) * C * (1 + ‖x‖) ^ (-K) := by ring

private lemma decay_scale {u₁ : ℝ³ → ℝ³} (hu₁ : InitialVelocityConditionDecay u₁) {c : ℝ}
    (hc : 0 < c) : InitialVelocityConditionDecay (fun x => c • u₁ (c • x)) where
  div_free x := by
    have hd : DifferentiableAt ℝ (fun y : ℝ³ => u₁ (c • y)) x :=
      ((hu₁.smooth.comp (contDiff_id.const_smul c)).differentiable (by simp)).differentiableAt
    rw [divergence_smul c hd, divergence, fderiv_comp_smul c]
    have h0 : LinearMap.trace ℝ ℝ³ (fderiv ℝ u₁ (c • x)).toLinearMap = 0 := hu₁.div_free (c • x)
    simp [h0]
  smooth := (hu₁.smooth.comp (contDiff_id.const_smul c)).const_smul c
  decay m K := by
    obtain ⟨C, hC⟩ := hu₁.decay m K
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      simp only [norm_zero, add_zero, Real.one_rpow, div_one] at h0
      exact le_trans (norm_nonneg _) h0
    have hfm : ContDiff ℝ m u₁ := contDiff_infty.1 hu₁.smooth m
    have hcomp_m : ContDiff ℝ m (fun y : ℝ³ => u₁ (c • y)) :=
      hfm.comp (contDiff_id.const_smul c)
    have hnorm_deriv : ∀ x : ℝ³,
        ‖iteratedFDeriv ℝ m (fun y : ℝ³ => c • u₁ (c • y)) x‖ =
          c ^ (m + 1) * ‖iteratedFDeriv ℝ m u₁ (c • x)‖ := by
      intro x
      rw [iteratedFDeriv_const_smul_apply' hcomp_m.contDiffAt,
        congrFun (iteratedFDeriv_comp_const_smul c hfm) x, norm_smul, norm_smul,
        Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (pow_nonneg hc.le m), ← mul_assoc,
        ← pow_succ']
    by_cases hK : 0 ≤ K
    · let b : ℝ := min 1 c
      have hb_pos : 0 < b := lt_min zero_lt_one hc
      have hbK_pos : 0 < b ^ K := Real.rpow_pos_of_pos hb_pos K
      refine ⟨c ^ (m + 1) * C / b ^ K, fun x => ?_⟩
      rw [hnorm_deriv x]
      have hlow : b * (1 + ‖x‖) ≤ 1 + ‖c • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        have hb1 : b ≤ 1 := min_le_left 1 c
        have hbc : b ≤ c := min_le_right 1 c
        nlinarith [norm_nonneg x]
      have hpow : b ^ K * (1 + ‖x‖) ^ K ≤ (1 + ‖c • x‖) ^ K := by
        rw [← Real.mul_rpow hb_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hlow hK
      have hpx : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      have hpcx : 0 < (1 + ‖c • x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      calc
        c ^ (m + 1) * ‖iteratedFDeriv ℝ m u₁ (c • x)‖
            ≤ c ^ (m + 1) * (C / (1 + ‖c • x‖) ^ K) :=
              mul_le_mul_of_nonneg_left (hC (c • x)) (pow_nonneg hc.le _)
        _ = (c ^ (m + 1) * C) / (1 + ‖c • x‖) ^ K := by ring
        _ ≤ (c ^ (m + 1) * C / b ^ K) / (1 + ‖x‖) ^ K := by
              rw [div_div, div_le_div_iff₀ hpcx (mul_pos hbK_pos hpx)]
              exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hc.le _) hC0)
    · have hKneg : 0 ≤ -K := by linarith
      let B : ℝ := max 1 c
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
      refine ⟨c ^ (m + 1) * B ^ (-K) * C, fun x => ?_⟩
      rw [hnorm_deriv x]
      have hhi : 1 + ‖c • x‖ ≤ B * (1 + ‖x‖) := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        have hB1 : 1 ≤ B := le_max_left 1 c
        have hBc : c ≤ B := le_max_right 1 c
        nlinarith [norm_nonneg x]
      have hpow : (1 + ‖c • x‖) ^ (-K) ≤ B ^ (-K) * (1 + ‖x‖) ^ (-K) := by
        rw [← Real.mul_rpow hB_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hhi hKneg
      calc
        c ^ (m + 1) * ‖iteratedFDeriv ℝ m u₁ (c • x)‖
            ≤ c ^ (m + 1) * (C / (1 + ‖c • x‖) ^ K) :=
              mul_le_mul_of_nonneg_left (hC (c • x)) (pow_nonneg hc.le _)
        _ = c ^ (m + 1) * C * (1 + ‖c • x‖) ^ (-K) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring
        _ ≤ c ^ (m + 1) * C * (B ^ (-K) * (1 + ‖x‖) ^ (-K)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hc.le _) hC0)
        _ = c ^ (m + 1) * B ^ (-K) * C / (1 + ‖x‖) ^ K := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring

private lemma translate_global {u₀ : ℝ³ → ℝ³} (x₀ : ℝ³) {v p}
    (h : NavierStokesExistenceAndSmoothnessRn 1 (fun x => u₀ (x + x₀)) 0 v p) :
    NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 (fun x t => v (x - x₀) t)
      (fun x t => p (x - x₀) t) := by
  have hφ : MapsTo (fun z : ℝ³ × ℝ => (z.1 - x₀, z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - x₀, z.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  refine
    { navier_stokes := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => ?_
      velocity_smooth := h.velocity_smooth.comp hφc.contDiffOn hφ
      pressure_smooth := h.pressure_smooth.comp hφc.contDiffOn hφ
      integrable := fun t ht => ?_
      globally_bounded_energy := ?_ }
  · have hns := h.navier_stokes (x - x₀) t ht
    show derivWithin (fun s => v (x - x₀) s) (Ici 0) t +
        fderiv ℝ (fun y => v (y - x₀) t) x (v (x - x₀) t) =
      (1 : ℝ) • Δ (fun y => v (y - x₀) t) x - gradient (fun y => p (y - x₀) t) x + 0
    rw [fderiv_comp_sub (f := fun z => v z t) x₀, laplacian_comp_sub (fun z => v z t) x₀ x]
    have hgrad : gradient (fun y => p (y - x₀) t) x = gradient (p · t) (x - x₀) := by
      simp only [gradient, fderiv_comp_sub (f := fun z => p z t) x₀]
    rw [hgrad]
    exact hns
  · show ∇⬝ (fun y => v (y - x₀) t) x = 0
    rw [divergence, fderiv_comp_sub (f := fun z => v z t) x₀]
    exact h.div_free (x - x₀) t ht
  · simpa [sub_add_cancel] using h.initial_condition (x - x₀)
  · exact (h.integrable t ht).comp_measurePreserving (measurePreserving_sub_right volume x₀)
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    refine ⟨E, fun t ht => ?_⟩
    simpa only [integral_sub_right_eq_self (fun y : ℝ³ => ‖v y t‖ ^ 2) x₀] using hE t ht

private lemma translate_local {u₀ : ℝ³ → ℝ³} (x₀ : ℝ³) {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    {p : ℝ³ → ℝ → ℝ}
    (hT : T > 0)
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ (x + x₀))
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hsob : ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞))
    (hblow : ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖) :
    ∃ T' > (0 : ℝ), ∃ (v' : ℝ³ → ℝ → ℝ³) (p' : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T', derivWithin (v' x ·) (Ici 0) t + fderiv ℝ (v' · t) x (v' x t) =
          Δ (v' · t) x - gradient (p' · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T', ∇⬝ (v' · t) x = 0) ∧ (∀ x, v' x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v') (univ ×ˢ Ico 0 T') ∧ ContDiffOn ℝ ∞ (↿p') (univ ×ˢ Ico 0 T') ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T' * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v' · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T', (k : ℝ) < ‖v' x t‖ := by
  have hφ : MapsTo (fun z : ℝ³ × ℝ => (z.1 - x₀, z.2)) (univ ×ˢ Ico 0 T) (univ ×ˢ Ico 0 T) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - x₀, z.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  let eSub : ℝ³ ≃ᵐ ℝ³ :=
    { toFun := fun x => x - x₀
      invFun := fun x => x + x₀
      left_inv := fun x => sub_add_cancel x x₀
      right_inv := fun x => add_sub_cancel_right x x₀
      measurable_toFun := measurable_id.sub measurable_const
      measurable_invFun := measurable_id.add measurable_const }
  refine ⟨T, hT, fun x t => v (x - x₀) t, fun x t => p (x - x₀) t, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x t ht
    dsimp only
    rw [fderiv_comp_sub (f := fun z => v z t) x₀, laplacian_comp_sub (fun z => v z t) x₀ x]
    have hgrad : gradient (fun y => p (y - x₀) t) x = gradient (p · t) (x - x₀) := by
      simp only [gradient, fderiv_comp_sub (f := fun z => p z t) x₀]
    rw [hgrad]
    exact hns (x - x₀) t ht
  · intro x t ht
    dsimp only
    rw [divergence, fderiv_comp_sub (f := fun z => v z t) x₀]
    exact hdiv (x - x₀) t ht
  · intro x
    simpa [sub_add_cancel] using hinit (x - x₀)
  · exact hv.comp hφc.contDiffOn hφ
  · exact hp.comp hφc.contDiffOn hφ
  · intro m k
    obtain ⟨C, hC⟩ := hsob m k
    refine ⟨C, fun t ht => ?_⟩
    have hfun : iteratedFDeriv ℝ m (fun y => v (y - x₀) t) =
        (iteratedFDeriv ℝ m (v · t)) ∘ eSub := by
      funext x
      exact iteratedFDeriv_comp_sub (f := fun z => v z t) m x₀ x
    rw [hfun, ← eSub.measurableEmbedding.eLpNorm_map_measure]
    have hmap : Measure.map eSub volume = volume :=
      (measurePreserving_sub_right (volume : Measure ℝ³) x₀).map_eq
    rw [hmap]
    exact hC t ht
  · intro k
    obtain ⟨y, t, ht, hlt⟩ := hblow k
    exact ⟨y + x₀, t, ht, by simpa [add_sub_cancel_right] using hlt⟩

private lemma scale_global {u₁ : ℝ³ → ℝ³} {c : ℝ} (hc : 0 < c) {v p}
    (h : NavierStokesExistenceAndSmoothnessRn 1 (fun x => c • u₁ (c • x)) 0 v p) :
    NavierStokesExistenceAndSmoothnessRn 1 u₁ 0
      (fun x t => c⁻¹ • v (c⁻¹ • x) ((c⁻¹) ^ 2 * t))
      (fun x t => (c⁻¹) ^ 2 * p (c⁻¹ • x) ((c⁻¹) ^ 2 * t)) := by
  let μ : ℝ := c⁻¹
  have hμ : 0 < μ := inv_pos.mpr hc
  have hμc : μ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hcμ : c * μ = 1 := mul_inv_cancel₀ hc.ne'
  have hv := h.velocity_smooth
  have hp := h.pressure_smooth
  have hφ : MapsTo (fun z : ℝ³ × ℝ => (μ • z.1, μ ^ 2 * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun z hz => ⟨mem_univ _, mul_nonneg (sq_nonneg μ) hz.2⟩
  have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (μ • z.1, μ ^ 2 * z.2)) :=
    (contDiff_fst.const_smul μ).prodMk (contDiff_const.mul contDiff_snd)
  let eSmul : ℝ³ ≃ᵐ ℝ³ :=
    { toFun := fun x => μ • x
      invFun := fun x => c • x
      left_inv := fun x => by dsimp; rw [smul_smul, hcμ, one_smul]
      right_inv := fun x => by dsimp; rw [smul_smul, hμc, one_smul]
      measurable_toFun := measurable_const_smul μ
      measurable_invFun := measurable_const_smul c }
  refine
    { navier_stokes := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => ?_
      velocity_smooth := (hv.comp hφc.contDiffOn hφ).const_smul μ
      pressure_smooth := (contDiffOn_const (c := μ ^ 2)).mul (hp.comp hφc.contDiffOn hφ)
      integrable := fun t ht => ?_
      globally_bounded_energy := ?_ }
  · have ht' : 0 ≤ μ ^ 2 * t := mul_nonneg (sq_nonneg μ) ht
    have hns := h.navier_stokes (μ • x) (μ ^ 2 * t) ht'
    have hdt : HasDerivWithinAt (fun s => v (μ • x) s)
        (derivWithin (fun s => v (μ • x) s) (Ici 0) (μ ^ 2 * t)) (Ici 0) (μ ^ 2 * t) :=
      ((slice_t_Ici hv (μ • x)).differentiableOn (by simp) _ ht').hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s => μ • v (μ • x) (μ ^ 2 * s))
        (μ • (μ ^ 2 • derivWithin (fun s => v (μ • x) s) (Ici 0) (μ ^ 2 * t))) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ => μ ^ 2 * s) (μ ^ 2) (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul (μ ^ 2)
      exact (hdt.scomp t h1 (fun s hs => mul_nonneg (sq_nonneg μ) hs)).const_smul μ
    have hxs : ContDiff ℝ ∞ (fun y => v y (μ ^ 2 * t)) := slice_x_Ici hv ht'
    have hqs : ContDiff ℝ ∞ (fun y => p y (μ ^ 2 * t)) := slice_x_Ici hp ht'
    have hdiff_v : DifferentiableAt ℝ (fun y : ℝ³ => v (μ • y) (μ ^ 2 * t)) x :=
      ((hxs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    have hdiff_p : DifferentiableAt ℝ (fun y : ℝ³ => p (μ • y) (μ ^ 2 * t)) x :=
      ((hqs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ (fun y : ℝ³ => μ • v (μ • y) (μ ^ 2 * t)) x =
        μ • (μ • fderiv ℝ (fun y => v y (μ ^ 2 * t)) (μ • x)) := by
      rw [fderiv_fun_const_smul hdiff_v μ, fderiv_comp_smul (f := fun z => v z (μ ^ 2 * t)) μ]
    have hlap : Δ (fun y : ℝ³ => μ • v (μ • y) (μ ^ 2 * t)) x =
        μ • (μ ^ 2 • Δ (fun y => v y (μ ^ 2 * t)) (μ • x)) :=
      laplacian_const_smul_comp_smul hxs μ x
    have hgrad : gradient (fun y : ℝ³ => μ ^ 2 * p (μ • y) (μ ^ 2 * t)) x =
        μ ^ 2 • (μ • gradient (fun y => p y (μ ^ 2 * t)) (μ • x)) := by
      simp only [gradient]
      have hfp : fderiv ℝ (fun y : ℝ³ => μ ^ 2 * p (μ • y) (μ ^ 2 * t)) x =
          μ ^ 2 • (μ • fderiv ℝ (fun y => p y (μ ^ 2 * t)) (μ • x)) := by
        change fderiv ℝ (fun y : ℝ³ => (μ ^ 2) • p (μ • y) (μ ^ 2 * t)) x = _
        rw [fderiv_fun_const_smul hdiff_p (μ ^ 2),
          fderiv_comp_smul (f := fun z => p z (μ ^ 2 * t)) μ]
      rw [hfp, map_smul, map_smul]
    show derivWithin (fun s => μ • v (μ • x) (μ ^ 2 * s)) (Ici 0) t +
        fderiv ℝ (fun y => μ • v (μ • y) (μ ^ 2 * t)) x (μ • v (μ • x) (μ ^ 2 * t)) =
      (1 : ℝ) • Δ (fun y => μ • v (μ • y) (μ ^ 2 * t)) x -
        gradient (fun y => μ ^ 2 * p (μ • y) (μ ^ 2 * t)) x + 0
    rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht), hfd, hlap, hgrad]
    simp only [Pi.zero_apply, add_zero, one_smul] at hns ⊢
    simp only [smul_apply, map_smul]
    linear_combination (norm := module) (μ ^ 3) • hns
  · have ht' : 0 ≤ μ ^ 2 * t := mul_nonneg (sq_nonneg μ) ht
    have hxs : ContDiff ℝ ∞ (fun y => v y (μ ^ 2 * t)) := slice_x_Ici hv ht'
    have hdiff_v : DifferentiableAt ℝ (fun y : ℝ³ => v (μ • y) (μ ^ 2 * t)) x :=
      ((hxs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    show ∇⬝ (fun y => μ • v (μ • y) (μ ^ 2 * t)) x = 0
    rw [divergence_smul μ hdiff_v, divergence, fderiv_comp_smul (f := fun z => v z (μ ^ 2 * t)) μ]
    have h0 : LinearMap.trace ℝ ℝ³
        (fderiv ℝ (fun z => v z (μ ^ 2 * t)) (μ • x)).toLinearMap = 0 :=
      h.div_free (μ • x) (μ ^ 2 * t) ht'
    simp [h0]
  · show μ • v (μ • x) (μ ^ 2 * 0) = u₁ x
    rw [mul_zero, h.initial_condition (μ • x), smul_smul, smul_smul, hμc, hcμ, one_smul, one_smul]
  · have ht' : 0 ≤ μ ^ 2 * t := mul_nonneg (sq_nonneg μ) ht
    have hmem : MemLp (fun y : ℝ³ => ‖v y (μ ^ 2 * t)‖) 2 (Measure.map eSmul volume) := by
      have hmap : Measure.map eSmul volume =
          ENNReal.ofReal |(μ ^ Module.finrank ℝ ℝ³)⁻¹| • (volume : Measure ℝ³) :=
        Measure.map_addHaar_smul (volume : Measure ℝ³) hμ.ne'
      rw [hmap]
      exact (h.integrable (μ ^ 2 * t) ht').smul_measure ENNReal.ofReal_ne_top
    have hcomp : MemLp ((fun y : ℝ³ => ‖v y (μ ^ 2 * t)‖) ∘ eSmul) 2 volume :=
      eSmul.memLp_map_measure_iff.mp hmem
    have hscale := hcomp.const_smul μ
    refine hscale.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp [eSmul, norm_smul, μ, abs_of_pos hc]
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    have hfac_pos : 0 < μ ^ 2 * (μ ^ Module.finrank ℝ ℝ³)⁻¹ := by positivity
    refine ⟨μ ^ 2 * (μ ^ Module.finrank ℝ ℝ³)⁻¹ * E, fun t ht => ?_⟩
    have ht' : 0 ≤ μ ^ 2 * t := mul_nonneg (sq_nonneg μ) ht
    have hint : (∫ x : ℝ³, ‖μ • v (μ • x) (μ ^ 2 * t)‖ ^ 2) =
        μ ^ 2 * (μ ^ Module.finrank ℝ ℝ³)⁻¹ * ∫ y : ℝ³, ‖v y (μ ^ 2 * t)‖ ^ 2 := by
      simp_rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ³)
          (fun y : ℝ³ => ‖v y (μ ^ 2 * t)‖ ^ 2) μ (hR := hμ.le),
        smul_eq_mul, mul_assoc]
    rw [hint]
    exact mul_lt_mul_of_pos_left (hE (μ ^ 2 * t) ht') hfac_pos

private lemma scale_local {u₁ : ℝ³ → ℝ³} {c : ℝ} (hc : 0 < c) {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    {p : ℝ³ → ℝ → ℝ}
    (hT : T > 0)
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = c • u₁ (c • x))
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hsob : ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞))
    (hblow : ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖) :
    ∃ T' > (0 : ℝ), ∃ (v' : ℝ³ → ℝ → ℝ³) (p' : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T', derivWithin (v' x ·) (Ici 0) t + fderiv ℝ (v' · t) x (v' x t) =
          Δ (v' · t) x - gradient (p' · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T', ∇⬝ (v' · t) x = 0) ∧ (∀ x, v' x 0 = u₁ x) ∧
        ContDiffOn ℝ ∞ (↿v') (univ ×ˢ Ico 0 T') ∧ ContDiffOn ℝ ∞ (↿p') (univ ×ˢ Ico 0 T') ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T' * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v' · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T', (k : ℝ) < ‖v' x t‖ := by
  let μ : ℝ := c⁻¹
  have hμ : 0 < μ := inv_pos.mpr hc
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hμc : μ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hcμ : c * μ = 1 := mul_inv_cancel₀ hc.ne'
  let T' : ℝ := T / μ ^ 2
  have hT' : 0 < T' := div_pos hT hμ2
  have hmaps_t : ∀ t ∈ Ico 0 T', μ ^ 2 * t ∈ Ico 0 T := by
    intro t ⟨ht0, ht1⟩
    refine ⟨mul_nonneg hμ2.le ht0, ?_⟩
    have := mul_lt_mul_of_pos_left ht1 hμ2
    rwa [mul_div_cancel₀ T hμ2.ne'] at this
  have hφ : MapsTo (fun z : ℝ³ × ℝ => (μ • z.1, μ ^ 2 * z.2))
      (univ ×ˢ Ico 0 T') (univ ×ˢ Ico 0 T) :=
    fun z hz => ⟨mem_univ _, hmaps_t z.2 hz.2⟩
  have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (μ • z.1, μ ^ 2 * z.2)) :=
    (contDiff_fst.const_smul μ).prodMk (contDiff_const.mul contDiff_snd)
  let eSmul : ℝ³ ≃ᵐ ℝ³ :=
    { toFun := fun x => μ • x
      invFun := fun x => c • x
      left_inv := fun x => by dsimp; rw [smul_smul, hcμ, one_smul]
      right_inv := fun x => by dsimp; rw [smul_smul, hμc, one_smul]
      measurable_toFun := measurable_const_smul μ
      measurable_invFun := measurable_const_smul c }
  refine ⟨T', hT', fun x t => μ • v (μ • x) (μ ^ 2 * t),
    fun x t => μ ^ 2 * p (μ • x) (μ ^ 2 * t), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x t ht
    have hs : μ ^ 2 * t ∈ Ico 0 T := hmaps_t t ht
    have hns_pt := hns (μ • x) (μ ^ 2 * t) hs
    have hdiff_t : DifferentiableWithinAt ℝ (fun s => v (μ • x) s) (Ico 0 T) (μ ^ 2 * t) :=
      (slice_t_Ico hv (μ • x)).differentiableOn (by simp) _ hs
    have hderiv_ico : HasDerivWithinAt (fun s => v (μ • x) s)
        (derivWithin (fun s => v (μ • x) s) (Ico 0 T) (μ ^ 2 * t))
        (Ici 0 ∩ Iio T) (μ ^ 2 * t) := by
      simpa only [Set.Ici_inter_Iio] using hdiff_t.hasDerivWithinAt
    have hderiv_ici := (hasDerivWithinAt_inter (isOpen_Iio.mem_nhds hs.2)).mp hderiv_ico
    have hdeq : derivWithin (fun s => v (μ • x) s) (Ico 0 T) (μ ^ 2 * t) =
        derivWithin (fun s => v (μ • x) s) (Ici 0) (μ ^ 2 * t) :=
      (hderiv_ici.derivWithin (uniqueDiffOn_Ici 0 _ hs.1)).symm
    have hdt : HasDerivWithinAt (fun s => v (μ • x) s)
        (derivWithin (fun s => v (μ • x) s) (Ici 0) (μ ^ 2 * t)) (Ici 0) (μ ^ 2 * t) :=
      hdeq ▸ hderiv_ici
    have hcomp : HasDerivWithinAt (fun s => μ • v (μ • x) (μ ^ 2 * s))
        (μ • (μ ^ 2 • derivWithin (fun s => v (μ • x) s) (Ici 0) (μ ^ 2 * t))) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ => μ ^ 2 * s) (μ ^ 2) (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul (μ ^ 2)
      exact (hdt.scomp t h1 (fun s hs0 => mul_nonneg hμ2.le hs0)).const_smul μ
    have hxs : ContDiff ℝ ∞ (fun y => v y (μ ^ 2 * t)) := slice_x_Ico hv hs
    have hqs : ContDiff ℝ ∞ (fun y => p y (μ ^ 2 * t)) := slice_x_Ico hp hs
    have hdiff_v : DifferentiableAt ℝ (fun y : ℝ³ => v (μ • y) (μ ^ 2 * t)) x :=
      ((hxs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    have hdiff_p : DifferentiableAt ℝ (fun y : ℝ³ => p (μ • y) (μ ^ 2 * t)) x :=
      ((hqs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ (fun y : ℝ³ => μ • v (μ • y) (μ ^ 2 * t)) x =
        μ • (μ • fderiv ℝ (fun y => v y (μ ^ 2 * t)) (μ • x)) := by
      rw [fderiv_fun_const_smul hdiff_v μ, fderiv_comp_smul (f := fun z => v z (μ ^ 2 * t)) μ]
    have hlap : Δ (fun y : ℝ³ => μ • v (μ • y) (μ ^ 2 * t)) x =
        μ • (μ ^ 2 • Δ (fun y => v y (μ ^ 2 * t)) (μ • x)) :=
      laplacian_const_smul_comp_smul hxs μ x
    have hgrad : gradient (fun y : ℝ³ => μ ^ 2 * p (μ • y) (μ ^ 2 * t)) x =
        μ ^ 2 • (μ • gradient (fun y => p y (μ ^ 2 * t)) (μ • x)) := by
      simp only [gradient]
      have hfp : fderiv ℝ (fun y : ℝ³ => μ ^ 2 * p (μ • y) (μ ^ 2 * t)) x =
          μ ^ 2 • (μ • fderiv ℝ (fun y => p y (μ ^ 2 * t)) (μ • x)) := by
        change fderiv ℝ (fun y : ℝ³ => (μ ^ 2) • p (μ • y) (μ ^ 2 * t)) x = _
        rw [fderiv_fun_const_smul hdiff_p (μ ^ 2),
          fderiv_comp_smul (f := fun z => p z (μ ^ 2 * t)) μ]
      rw [hfp, map_smul, map_smul]
    rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht.1), hfd, hlap, hgrad]
    simp only [smul_apply, map_smul]
    linear_combination (norm := module) (μ ^ 3) • hns_pt
  · intro x t ht
    have hs : μ ^ 2 * t ∈ Ico 0 T := hmaps_t t ht
    have hxs : ContDiff ℝ ∞ (fun y => v y (μ ^ 2 * t)) := slice_x_Ico hv hs
    have hdiff_v : DifferentiableAt ℝ (fun y : ℝ³ => v (μ • y) (μ ^ 2 * t)) x :=
      ((hxs.comp (contDiff_id.const_smul μ)).differentiable (by simp)).differentiableAt
    rw [divergence_smul μ hdiff_v, divergence, fderiv_comp_smul (f := fun z => v z (μ ^ 2 * t)) μ]
    have h0 : LinearMap.trace ℝ ℝ³
        (fderiv ℝ (fun z => v z (μ ^ 2 * t)) (μ • x)).toLinearMap = 0 :=
      hdiv (μ • x) (μ ^ 2 * t) hs
    simp [h0]
  · intro x
    dsimp only
    rw [mul_zero, hinit (μ • x), smul_smul, smul_smul, hμc, hcμ, one_smul, one_smul]
  · exact (hv.comp hφc.contDiffOn hφ).const_smul μ
  · exact (contDiffOn_const (c := μ ^ 2)).mul (hp.comp hφc.contDiffOn hφ)
  · intro m k
    obtain ⟨C, hC⟩ := hsob m k
    let q : ℝ := (1 / (2 : ℝ≥0∞)).toReal
    have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
    let factor : ℝ := μ ^ (m + 1) * |(μ ^ Module.finrank ℝ ℝ³)⁻¹| ^ q
    have hfactor_nn : 0 ≤ factor := by dsimp [factor]; positivity
    refine ⟨⌈factor * (C : ℝ)⌉₊, fun t ht => ?_⟩
    have ht_lt : t < T' := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      have hmul : T' * ((k : ℝ) + 1) / ((k : ℝ) + 2) < T' := by
        rw [mul_div_assoc]
        simpa using mul_lt_mul_of_pos_left hfrac hT'
      exact lt_of_le_of_lt ht.2 hmul
    have hs_ico : μ ^ 2 * t ∈ Ico 0 T := hmaps_t t ⟨ht.1, ht_lt⟩
    have hs_icc : μ ^ 2 * t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      refine ⟨mul_nonneg hμ2.le ht.1, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left ht.2 hμ2.le
      have heq : μ ^ 2 * (T' * ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          T * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        dsimp [T']
        field_simp [hμ2.ne']
      rwa [heq] at hmul
    have hxs : ContDiff ℝ ∞ (fun y => v y (μ ^ 2 * t)) := slice_x_Ico hv hs_ico
    have hfm : ContDiff ℝ m (fun y => v y (μ ^ 2 * t)) := contDiff_infty.1 hxs m
    have hcomp_m : ContDiff ℝ m (fun y : ℝ³ => v (μ • y) (μ ^ 2 * t)) :=
      hfm.comp (contDiff_id.const_smul μ)
    have hderiv_eq : iteratedFDeriv ℝ m (fun y : ℝ³ => μ • v (μ • y) (μ ^ 2 * t)) =
        (μ ^ (m + 1)) • ((iteratedFDeriv ℝ m (fun y => v y (μ ^ 2 * t))) ∘ eSmul) := by
      funext x
      simp only [Pi.smul_apply, Function.comp_apply, eSmul, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      rw [iteratedFDeriv_const_smul_apply' hcomp_m.contDiffAt,
        congrFun (iteratedFDeriv_comp_const_smul μ hfm) x, smul_smul, ← pow_succ']
    rw [hderiv_eq, eLpNorm_const_smul, ← eSmul.measurableEmbedding.eLpNorm_map_measure]
    have hmap : Measure.map eSmul volume =
        ENNReal.ofReal |(μ ^ Module.finrank ℝ ℝ³)⁻¹| • (volume : Measure ℝ³) :=
      Measure.map_addHaar_smul (volume : Measure ℝ³) hμ.ne'
    rw [hmap, eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), smul_eq_mul,
      Real.enorm_eq_ofReal (pow_nonneg hμ.le _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_nn, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hμ.le _)]
    change ENNReal.ofReal factor * eLpNorm (iteratedFDeriv ℝ m (v · (μ ^ 2 * t))) 2 volume ≤ _
    calc
      ENNReal.ofReal factor * eLpNorm (iteratedFDeriv ℝ m (v · (μ ^ 2 * t))) 2 volume
          ≤ ENNReal.ofReal factor * (C : ℝ≥0∞) := by
            gcongr
            exact hC (μ ^ 2 * t) hs_icc
      _ = ENNReal.ofReal (factor * (C : ℝ)) := by
            rw [← ENNReal.ofReal_natCast C, ← ENNReal.ofReal_mul hfactor_nn]
      _ ≤ (⌈factor * (C : ℝ)⌉₊ : ℝ≥0∞) :=
            ENNReal.ofReal_le_natCast.mpr (Nat.le_ceil _)
  · intro k
    let k₂ : ℕ := ⌈(k : ℝ) / μ⌉₊ + 1
    obtain ⟨y, s, hs, hlt⟩ := hblow k₂
    refine ⟨c • y, c ^ 2 * s, ?_, ?_⟩
    · refine ⟨mul_nonneg (sq_nonneg c) hs.1, ?_⟩
      have heq : T' = c ^ 2 * T := by
        dsimp [T', μ]
        field_simp [hc.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hc)
    · have hcx : μ • (c • y) = y := by rw [smul_smul, hμc, one_smul]
      have hct : μ ^ 2 * (c ^ 2 * s) = s := by
        calc
          μ ^ 2 * (c ^ 2 * s) = (μ * c) ^ 2 * s := by ring
          _ = s := by rw [hμc, one_pow, one_mul]
      dsimp only
      rw [hcx, hct, norm_smul, Real.norm_of_nonneg hμ.le]
      have hk_le : (k : ℝ) / μ ≤ (k₂ : ℝ) := by
        dsimp [k₂]
        push_cast
        linarith [Nat.le_ceil ((k : ℝ) / μ)]
      have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hk_le hlt) hμ
      rwa [mul_div_cancel₀ (k : ℝ) hμ.ne'] at hmul

end OMA.NavierStokesR1H1R1H2R1H1

open scoped EuclideanGeometry in
theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1.H1]
  intro u₀ hu₀ ⟨x₀, hx₀⟩
  let u₁ : ℝ³ → ℝ³ := fun x => u₀ (x + x₀)
  have hu₁ : NavierStokes.InitialVelocityConditionDecay u₁ :=
    OMA.NavierStokesR1H1R1H2R1H1.decay_translate hu₀ x₀
  have hu₁0 : u₁ 0 ≠ 0 := by simpa [u₁] using hx₀
  let c : ℝ := ‖u₁ 0‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hu₁0)
  let u₂ : ℝ³ → ℝ³ := fun x => c • u₁ (c • x)
  refine ⟨u₂, OMA.NavierStokesR1H1R1H2R1H1.decay_scale hu₁ hc, ?_, ?_, ?_⟩
  · dsimp [u₂, c]
    rw [smul_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁0)]
  · rintro ⟨v, p, hv⟩
    exact ⟨_, _, OMA.NavierStokesR1H1R1H2R1H1.translate_global x₀
      (OMA.NavierStokesR1H1R1H2R1H1.scale_global hc hv)⟩
  · rintro ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hv, hp, hsob⟩, hblow⟩
    obtain ⟨T₁, hT₁, v₁, p₁, ⟨hns₁, hdiv₁, hinit₁, hv₁, hp₁, hsob₁⟩, hblow₁⟩ :=
      OMA.NavierStokesR1H1R1H2R1H1.scale_local hc hT hns hdiv hinit hv hp hsob hblow
    exact OMA.NavierStokesR1H1R1H2R1H1.translate_local x₀ hT₁ hns₁ hdiv₁ hinit₁ hv₁ hp₁ hsob₁ hblow₁
