import OMAStatements.S_mo_304640
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace OMA.S_mo_304640

private abbrev Vector (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev RationalParameters (d : ℕ) := (Fin d → ℚ) × ℚ

private def rationalVector {d : ℕ} (q : Fin d → ℚ) : Vector d :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

private def halfspace {d : ℕ} (z : Vector d) (s : ℝ) : Set (Vector d) :=
  {x | ⟪x, z⟫_ℝ ≤ s}

private theorem measurableSet_halfspace {d : ℕ} (z : Vector d) (s : ℝ) :
    MeasurableSet (halfspace z s) :=
  measurableSet_le (measurable_id.inner measurable_const) measurable_const

private theorem denseRange_rationalVector (d : ℕ) : DenseRange (@rationalVector d) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm
  have h : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin d => fun r : ℚ => (r : ℝ))
      (fun _ => Rat.denseRange_cast)
  exact e.surjective.denseRange.comp h e.continuous

-- The threshold buffer dominates the change of normal at each fixed point.
private theorem rationalHalfspaces {d : ℕ} (z : Vector d) (s : ℝ) :
    ∃ q : ℕ → RationalParameters d, ∀ x : Vector d,
      ∀ᶠ n in atTop,
        x ∈ halfspace (rationalVector (q n).1) ((q n).2 : ℝ) ↔ x ∈ halfspace z s := by
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnormal (n : ℕ) : ∃ v : Fin d → ℚ, ‖rationalVector v - z‖ < ε n ^ 2 := by
    obtain ⟨v, hv⟩ := (denseRange_rationalVector d).exists_dist_lt z (sq_pos_of_pos (hε n))
    exact ⟨v, by rwa [← dist_eq_norm, dist_comm]⟩
  have hthreshold (n : ℕ) : ∃ r : ℚ, s + ε n < (r : ℝ) ∧ (r : ℝ) < s + 2 * ε n :=
    exists_rat_btwn (by linarith [hε n])
  choose v hv using hnormal
  choose r hr using hthreshold
  refine ⟨fun n => (v n, r n), ?_⟩
  intro x
  have hscaled : Tendsto (fun n => ‖x‖ * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul ‖x‖
  have herr : ∀ᶠ n in atTop, |⟪x, rationalVector (v n)⟫_ℝ - ⟪x, z⟫_ℝ| < ε n := by
    filter_upwards [hscaled.eventually_lt_const zero_lt_one] with n hsmall
    calc
      |⟪x, rationalVector (v n)⟫_ℝ - ⟪x, z⟫_ℝ|
          = ‖⟪x, rationalVector (v n) - z⟫_ℝ‖ := by
              rw [Real.norm_eq_abs, inner_sub_right]
      _ ≤ ‖x‖ * ‖rationalVector (v n) - z‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ε n ^ 2 := mul_le_mul_of_nonneg_left (hv n).le (norm_nonneg _)
      _ < ε n := by
        simpa only [pow_two, ← mul_assoc, one_mul] using
          mul_lt_mul_of_pos_right hsmall (hε n)
  by_cases hx : ⟪x, z⟫_ℝ ≤ s
  · filter_upwards [herr] with n hn
    change (⟪x, rationalVector (v n)⟫_ℝ ≤ (r n : ℝ)) ↔ ⟪x, z⟫_ℝ ≤ s
    exact iff_of_true (by linarith [(abs_lt.mp hn).2, (hr n).1]) hx
  · have hgap : Tendsto (fun n => 3 * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε_lim.const_mul (3 : ℝ)
    filter_upwards [herr, hgap.eventually_lt_const (sub_pos.mpr (lt_of_not_ge hx))] with n hn hlarge
    change (⟪x, rationalVector (v n)⟫_ℝ ≤ (r n : ℝ)) ↔ ⟪x, z⟫_ℝ ≤ s
    exact iff_of_false (by linarith [(abs_lt.mp hn).1, (hr n).2]) hx

private theorem norm_indicator_one_le {α : Type*} (S : Set α) (x : α) :
    ‖S.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private noncomputable def halfspaceIntegral {d : ℕ} (ν : Measure (Vector d))
    (z : Vector d) (s : ℝ) : ℝ :=
  ∫ x, (halfspace z s).indicator (fun _ => (1 : ℝ)) x ∂ν

private theorem halfspaceIntegral_tendsto {d : ℕ} (ν : Measure (Vector d)) [IsFiniteMeasure ν]
    {z : Vector d} {s : ℝ} {q : ℕ → RationalParameters d}
    (hq : ∀ x : Vector d, ∀ᶠ n in atTop,
      x ∈ halfspace (rationalVector (q n).1) ((q n).2 : ℝ) ↔ x ∈ halfspace z s) :
    Tendsto (fun n => halfspaceIntegral ν (rationalVector (q n).1) ((q n).2 : ℝ))
      atTop (𝓝 (halfspaceIntegral ν z s)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (stronglyMeasurable_const.indicator (measurableSet_halfspace _ _)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (norm_indicator_one_le _)) ?_
  refine ae_of_all _ fun x => ?_
  have heq : (fun n =>
      (halfspace (rationalVector (q n).1) ((q n).2 : ℝ)).indicator (fun _ => (1 : ℝ)) x)
      =ᶠ[atTop] fun _ => (halfspace z s).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hq x] with n hn
    by_cases hx : x ∈ halfspace z s
    · simp [hx, hn.mpr hx]
    · have hn' : x ∉ halfspace (rationalVector (q n).1) ((q n).2 : ℝ) := hx ∘ hn.mp
      simp [hx, hn']
  exact (tendsto_congr' heq).2 tendsto_const_nhds

-- A copy of the sample space carries the conditioning sigma algebra.
private structure Conditioning {Ω : Type*} (F : MeasurableSpace Ω) where
  val : Ω

private instance {Ω : Type*} (F : MeasurableSpace Ω) : MeasurableSpace (Conditioning F) :=
  F.comap Conditioning.val

private def toConditioning {Ω : Type*} (F : MeasurableSpace Ω) (ω : Ω) : Conditioning F := ⟨ω⟩

private theorem condExp_halfspace {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : MeasurableSpace Ω} (hF : F ≤ m₀)
    {d : ℕ} {W U : Ω → Vector d} (hW : @Measurable Ω (Vector d) m₀ inferInstance W)
    (hU : @Measurable Ω (Vector d) F inferInstance U) (s : ℝ) :
    μ[({ω | ⟪W ω, U ω⟫_ℝ ≤ s} : Set Ω).indicator (fun _ => (1 : ℝ)) | F] =ᵐ[μ]
      fun ω => halfspaceIntegral (condDistrib W (toConditioning F) μ (toConditioning F ω)) (U ω) s := by
  let UF : Conditioning F → Vector d := U ∘ Conditioning.val
  have hUF : Measurable UF := hU.comp (comap_measurable (m := F) Conditioning.val)
  have hcomap : (inferInstance : MeasurableSpace (Conditioning F)).comap (toConditioning F) = F := by
    change (F.comap Conditioning.val).comap (toConditioning F) = F
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have hId : @Measurable Ω (Conditioning F) m₀ inferInstance (toConditioning F) :=
    measurable_iff_comap_le.mpr (by simpa only [hcomap] using hF)
  let A : Set (Conditioning F × Vector d) := {p | ⟪p.2, UF p.1⟫_ℝ ≤ s}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_snd.inner (hUF.comp measurable_fst)) measurable_const
  let φ := A.indicator (fun _ => (1 : ℝ))
  have hφ : StronglyMeasurable φ := stronglyMeasurable_const.indicator hA
  have hInt : Integrable (fun ω => φ (toConditioning F ω, W ω)) μ :=
    Integrable.of_bound (hφ.comp_measurable (hId.prodMk hW)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_indicator_one_le A (toConditioning F ω, W ω))
  have h := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hId hW.aemeasurable hφ hInt
  rw [hcomap] at h
  have hdiag : (fun ω => φ (toConditioning F ω, W ω)) =
      ({ω | ⟪W ω, U ω⟫_ℝ ≤ s} : Set Ω).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp only [φ, Set.indicator_apply, A, Set.mem_ofPred_eq, UF, Function.comp_apply, toConditioning]
  rw [hdiag] at h
  filter_upwards [h] with ω hω
  refine hω.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [φ, Set.indicator_apply, A, halfspace, Set.mem_ofPred_eq, UF, Function.comp_apply, toConditioning]

end OMA.S_mo_304640

open OMA.S_mo_304640

theorem OMA.solution : type_of% @OMA.S_mo_304640.main := by
  intro Ω m₀ μ hμ F hF d X Y Z hX hY hZ
  let diff (a b : Set Ω) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal
      |(μ[a.indicator (fun _ => (1 : ℝ)) | F]) ω -
        (μ[b.indicator (fun _ => (1 : ℝ)) | F]) ω|
  let D (z : Vector d) (s : ℝ) :=
    diff {ω | ⟪X ω, z⟫_ℝ ≤ s} {ω | ⟪Y ω, z⟫_ℝ ≤ s}
  let B (ω : Ω) := ⨆ q : RationalParameters d, D (rationalVector q.1) (q.2 : ℝ) ω
  change (∀ z s, D z s ≤ᵐ[μ] B) ∧
    (∀ g : Ω → ℝ≥0∞, (∀ z s, D z s ≤ᵐ[μ] g) → B ≤ᵐ[μ] g) ∧
    (∀ t : ℝ, diff {ω | ⟪X ω, Z ω⟫_ℝ ≤ t} {ω | ⟪Y ω, Z ω⟫_ℝ ≤ t} ≤ᵐ[μ] B)
  let KX (ω : Ω) := condDistrib X (toConditioning F) μ (toConditioning F ω)
  let KY (ω : Ω) := condDistrib Y (toConditioning F) μ (toConditioning F ω)
  let K (ω : Ω) (z : Vector d) (s : ℝ) :=
    ENNReal.ofReal |halfspaceIntegral (KX ω) z s - halfspaceIntegral (KY ω) z s|
  have hVersion (U : Ω → Vector d) (hU : @Measurable Ω (Vector d) F inferInstance U) (s : ℝ) :
      diff {ω | ⟪X ω, U ω⟫_ℝ ≤ s} {ω | ⟪Y ω, U ω⟫_ℝ ≤ s} =ᵐ[μ]
        fun ω => K ω (U ω) s := by
    have hx := condExp_halfspace (m₀ := m₀) μ hF hX hU s
    have hy := condExp_halfspace (m₀ := m₀) μ hF hY hU s
    filter_upwards [hx, hy] with ω hx hy
    simp only [diff, K, KX, KY, hx, hy]
  have hFixed (z : Vector d) (s : ℝ) : D z s =ᵐ[μ] fun ω => K ω z s :=
    hVersion (fun _ => z) measurable_const s
  have hRational : ∀ᵐ ω ∂μ, ∀ q : RationalParameters d,
      D (rationalVector q.1) (q.2 : ℝ) ω = K ω (rationalVector q.1) (q.2 : ℝ) :=
    ae_all_iff.mpr fun q => hFixed (rationalVector q.1) (q.2 : ℝ)
  have hSimultaneous : ∀ᵐ ω ∂μ, ∀ z s, K ω z s ≤ B ω := by
    filter_upwards [hRational] with ω hω z s
    obtain ⟨q, hq⟩ := rationalHalfspaces z s
    have hx := halfspaceIntegral_tendsto
      (condDistrib X (toConditioning F) μ (toConditioning F ω)) hq
    have hy := halfspaceIntegral_tendsto
      (condDistrib Y (toConditioning F) μ (toConditioning F ω)) hq
    have hlim : Tendsto (fun n => K ω (rationalVector (q n).1) ((q n).2 : ℝ))
        atTop (𝓝 (K ω z s)) :=
      ENNReal.tendsto_ofReal (hx.sub hy).abs
    refine le_of_tendsto' hlim (fun n => ?_)
    rw [← hω (q n)]
    exact le_iSup (fun p : RationalParameters d => D (rationalVector p.1) (p.2 : ℝ) ω) (q n)
  refine ⟨?_, ?_, ?_⟩
  · intro z s
    filter_upwards [hFixed z s, hSimultaneous] with ω hω hBound
    exact hω.le.trans (hBound z s)
  · intro g hg
    have hRationalUpper : ∀ᵐ ω ∂μ, ∀ q : RationalParameters d,
        D (rationalVector q.1) (q.2 : ℝ) ω ≤ g ω :=
      ae_all_iff.mpr fun q => hg (rationalVector q.1) (q.2 : ℝ)
    filter_upwards [hRationalUpper] with ω hω
    exact iSup_le hω
  · intro t
    filter_upwards [hVersion Z hZ t, hSimultaneous] with ω hω hBound
    exact hω.le.trans (hBound (Z ω) t)
