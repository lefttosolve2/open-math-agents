import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2
import Mathlib
-- uses note #477950

/-! The Haar cubature, sphere cosine law, and matrix representation of orthogonal
actions are due to Yu Masumoto (masmt555), open-math-agents PR 115319, revision
123aebd81244864c00781c08a899512abe68793f. Its orbit-law argument is adapted below.
We sample once on the product of a bounded frequency ball with the whole unit sphere,
so the finite list is independent of the particular lattice shell and its radius. -/

open MeasureTheory Matrix Set Filter TopologicalSpace WithLp
open scoped InnerProductSpace

namespace Davies704ShellR2.Child

def sqVec (u : (Fin 4 → ℝ)) : ℝ := ∑ i, (u i)^2

noncomputable def omega4 (r : ℝ) : ℝ :=
  (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
  (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))


private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev O4 := Matrix.unitaryGroup (Fin 4) ℝ

private noncomputable def matrixOfIsometry : (E4 ≃ₗᵢ[ℝ] E4) ≃* O4 :=
  let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)).symm
  let e : (E4 →L[ℝ] E4) ≃⋆* Matrix (Fin 4) (Fin 4) ℝ :=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := h.map_star' }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv e).toMulEquiv

private theorem matrixOfIsometry_apply (e : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixOfIsometry e).val x = e x := by
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 4)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

private theorem unit_orbit_cosine [MeasurableSpace O4] [BorelSpace O4]
    (μ : Measure O4) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (u v : E4) (hv : ‖v‖ = 1) :
    (∫ A, Real.cos (2*Real.pi*inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val v)) ∂μ) =
      omega4 ‖u‖ := by
  let orbit (A : O4) := Matrix.toEuclideanCLM (𝕜 := ℝ) A.val v
  have hc : Continuous orbit :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  let ν := μ.map orbit
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hs : ∀ᵐ x ∂ν, ‖x‖=1 := by
    apply (ae_map_iff hc.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
    apply ae_of_all
    intro A
    obtain ⟨e,rfl⟩ := matrixOfIsometry.surjective A
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) _ v‖ = 1
    rw [matrixOfIsometry_apply, e.norm_map, hv]
  have hi (e : E4 ≃ₗᵢ[ℝ] E4) : MeasurePreserving e ν ν := by
    let H := matrixOfIsometry e
    have eq (A : O4) : e (orbit A) = orbit (H*A) := by
      change e _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (H.val*A.val) v
      rw [map_mul]
      exact (matrixOfIsometry_apply e (orbit A)).symm
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
    rw [Measure.map_map e.continuous.measurable hc.measurable, show e ∘ orbit =
        orbit ∘ (fun A => H*A) from funext eq,
      ← Measure.map_map hc.measurable (by fun_prop), map_mul_left_eq_self]
  have h := Davies704ShellR2.SphereMoment.sphere_cosine_projection (0 : Fin 4) (by decide) ν hs hi
    (2*Real.pi) u
  change (∫ x, Real.cos (2*Real.pi*inner ℝ u x) ∂μ.map orbit) = _ at h
  rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
  exact h

/-- One nonempty equal-weight rational orthogonal sample works for every unit direction and
every frequency in the ball, independently of any integer shell. -/
theorem uniform_shell_cubature (T e : ℝ) (_hT : 0 < T) (he : 0 < e) :
    ∃ n : ℕ, 0<n ∧ ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
      ∀ u v : Fin 4 → ℝ, sqVec u ≤ T → sqVec v = 1 →
        |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
          omega4 (Real.sqrt (sqVec u))| ≤ e := by
  classical
  let ball := Metric.closedBall (0 : E4) (Real.sqrt T)
  let sphere := Metric.sphere (0 : E4) 1
  let : CompactSpace ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := ball × sphere
  let : CompactSpace P := inferInstanceAs (CompactSpace (ball × sphere))
  letI : MeasurableSpace O4 := borel _
  let : BorelSpace O4 := ⟨rfl⟩
  let K : C(O4 × P,ℝ) := ⟨fun z =>
    Real.cos (2*Real.pi*inner ℝ (z.2.1:E4) (Matrix.toEuclideanCLM (𝕜 := ℝ) z.1.val (z.2.2:E4))), by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
  obtain ⟨μ,hμ,hprob,hsample⟩ := Davies704ShellR2.Radial.haar_rational_cubature (T:=P) 4
  let : μ.IsHaarMeasure := hμ
  let : IsProbabilityMeasure μ := hprob
  obtain ⟨n,hn,O,hO,hclose⟩ := hsample K e he
  refine ⟨n,hn,O,hO,?_⟩
  intro u v hu hv
  let U : E4 := toLp 2 u
  let V : E4 := toLp 2 v
  have normSq (w : Fin 4 → ℝ) : ‖(toLp 2 w : E4)‖ = Real.sqrt (sqVec w) := by
    dsimp only [sqVec]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 w),Real.sqrt_sq (norm_nonneg _)]
  have hU : U ∈ ball := by
    change dist (toLp 2 u) (0:E4) ≤ Real.sqrt T
    rw [dist_zero_right,normSq]
    exact Real.sqrt_le_sqrt hu
  have hV : ‖V‖=1 := by simpa [V,normSq,hv]
  have hVs : V ∈ sphere := by
    change dist V (0:E4) = 1
    simpa only [dist_zero_right] using hV
  let p : P := (⟨U,hU⟩,⟨V,hVs⟩)
  have hi := unit_orbit_cosine μ U V hV
  have approx := hclose p
  change |(n:ℝ)⁻¹ * (∑ i, Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) (O i).val V))) -
    (∫ A, Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val V)) ∂μ)| < e at approx
  rw [hi] at approx
  have hend (A : O4) : inner ℝ U (Matrix.toEuclideanCLM (𝕜 := ℝ) A.val V) =
      ∑ k, u k * (A.val *ᵥ v) k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
    change (A.val *ᵥ v) ⬝ᵥ star u = _
    simp [dotProduct,mul_comm]
  simpa only [hend, U, normSq] using approx.le


end Davies704ShellR2.Child

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2.H2 :=
  Davies704ShellR2.Child.uniform_shell_cubature
