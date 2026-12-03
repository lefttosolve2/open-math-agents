import OMAStatements.S_mo_501459
import Mathlib

/-!
Proof of MathOverflow 501459 as stated: `S1 ∧ ¬ S2`.

**S1.** Fix `u ∈ L²(D)`. `D` is bounded, so `volume.restrict D` is finite. For a bounded
continuous `g` the function `g ∘ u` is in `L²`, and `Φ g = [g ∘ u]` is Lipschitz from
`BC(ℝ)` to `L²(D)`: `‖g ∘ u - h ∘ u‖₂ ≤ μ(D)^{1/2} ‖g - h‖_∞`. Hence `ω ↦ Φ (f ω)` is
`AEStronglyMeasurable` whenever `f` is.

**¬ S2.** Take `n = 1`, `D` the unit ball, `Ω` a point and `f = sin`. Since
`|sin s - sin t| ≤ |s - t|`, the Nemytskii operator is `1`-Lipschitz on `L²`. If
`sin ∘ u = a + b u` for all `u` with `b` linear, apply it to the constants `0`, `π` and `π/2`.
This gives `a = 0`, then `b 1 = 0`, then `1 = 0` almost everywhere on `D`, which has positive
measure.
-/

open OMA.S_mo_501459
open MeasureTheory

namespace OMA.P501459

section part1

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (volume.restrict D)]

lemma memLp_comp (u : Lp ℝ 2 (volume.restrict D)) (g : BoundedContinuousFunction ℝ ℝ) :
    MemLp (fun x => g (u x)) 2 (volume.restrict D) :=
  MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
    (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm _)

/-- `g ↦ [g ∘ u]`. -/
noncomputable def Φ (u : Lp ℝ 2 (volume.restrict D)) (g : BoundedContinuousFunction ℝ ℝ) :
    Lp ℝ 2 (volume.restrict D) :=
  (memLp_comp u g).toLp _

lemma Φ_ae (u : Lp ℝ 2 (volume.restrict D)) (g : BoundedContinuousFunction ℝ ℝ) :
    (Φ u g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D] fun x => g (u x) :=
  MemLp.coeFn_toLp _

lemma Φ_cont (u : Lp ℝ 2 (volume.restrict D)) : Continuous (Φ u) := by
  have hc0 : 0 ≤ ((volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹).toReal :=
    ENNReal.toReal_nonneg
  have hfin : (volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ Set.univ)
  refine (LipschitzWith.of_dist_le_mul
    (K := ((volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹).toReal.toNNReal)
    fun g h => ?_).continuous
  rw [Lp.dist_def, Real.coe_toNNReal _ hc0]
  have he : eLpNorm (⇑(Φ u g) - ⇑(Φ u h)) 2 (volume.restrict D) =
      eLpNorm (fun x => g (u x) - h (u x)) 2 (volume.restrict D) :=
    eLpNorm_congr_ae ((Φ_ae u g).sub (Φ_ae u h))
  rw [he]
  have hb : eLpNorm (fun x => g (u x) - h (u x)) 2 (volume.restrict D) ≤
      (volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal (dist g h) := by
    apply eLpNorm_le_of_ae_bound
    refine Filter.Eventually.of_forall fun x => ?_
    rw [← dist_eq_norm]
    exact g.dist_coe_le_dist _
  calc (eLpNorm (fun x => g (u x) - h (u x)) 2 (volume.restrict D)).toReal
      ≤ ((volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹ *
          ENNReal.ofReal (dist g h)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hb
    _ = ((volume.restrict D) Set.univ ^ (2 : ENNReal).toReal⁻¹).toReal * dist g h := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg]

end part1

/-- `sin` as a bounded continuous function. -/
noncomputable def sinB : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2 fun x y => by
    rw [Real.dist_eq]
    calc |Real.sin x - Real.sin y| ≤ |Real.sin x| + |Real.sin y| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one x) (Real.abs_sin_le_one y)
      _ = 2 := by norm_num

lemma sinB_apply (t : ℝ) : sinB t = Real.sin t := rfl

end OMA.P501459

open OMA.P501459 in
theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  refine ⟨fun n D _ hDb Ω _ μ f hf u => ?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.2 hDb.measure_lt_top.ne
    exact ⟨fun ω => Φ u (f ω), fun ω => Φ_ae u (f ω), (Φ_cont u).comp_aestronglyMeasurable hf⟩
  · intro H
    set D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1 with hD
    have : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
    have hlip : ∀ᵐ ω ∂(Measure.dirac ()), ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
        eLpNorm (fun x => (fun _ : Unit => sinB) ω (u x) - (fun _ : Unit => sinB) ω (v x)) 2
            (volume.restrict D) ≤
          ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D) := by
      refine Filter.Eventually.of_forall fun ω => ⟨1, fun u v => ?_⟩
      rw [ENNReal.ofReal_one, one_mul]
      refine eLpNorm_mono fun x => ?_
      simp only [sinB_apply, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le _ _
    have h := H 1 D Metric.isOpen_ball Metric.isBounded_ball Unit (Measure.dirac ())
      (fun _ => sinB) aestronglyMeasurable_const hlip
    rw [ae_dirac_eq, Filter.eventually_pure] at h
    obtain ⟨a, b, hab⟩ := h
    let u1 : Lp ℝ 2 (volume.restrict D) := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have hu1 : (u1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict D] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
    have key : ∀ c : ℝ, ∀ᵐ x ∂(volume.restrict D), Real.sin c = a x + c * (b u1) x := by
      intro c
      have h1 := hab (c • u1)
      have h2 : ⇑(b (c • u1)) =ᵐ[volume.restrict D] c • ⇑(b u1) := by
        rw [map_smul]; exact Lp.coeFn_smul c (b u1)
      have h3 : ⇑(c • u1) =ᵐ[volume.restrict D] c • ⇑u1 := Lp.coeFn_smul c u1
      filter_upwards [h1, h2, h3, hu1] with x e1 e2 e3 e4
      rw [e3, Pi.smul_apply, e4, smul_eq_mul, mul_one, e2, Pi.smul_apply, smul_eq_mul] at e1
      exact e1
    have hbad : ∀ᵐ x ∂(volume.restrict D), False := by
      filter_upwards [key 0, key Real.pi, key (Real.pi / 2)] with x h0 h1 h2
      simp only [Real.sin_zero, zero_mul, add_zero, Real.sin_pi, Real.sin_pi_div_two] at h0 h1 h2
      have hβ : (b u1) x = 0 := by
        have : Real.pi * (b u1) x = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h Real.pi_ne_zero
        · exact h
      rw [hβ] at h2
      linarith
    have h0 : volume.restrict D = 0 := by
      rwa [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hbad
    rw [Measure.restrict_eq_zero] at h0
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne' h0
