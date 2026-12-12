import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1
import Mathlib.Tactic

/-!
# A Gaussian test at a single null momentum for a lower Yang–Mills gap

Author: Ethan (@Ethant35). See also LTS notes #2421044 and #2421045.
This is a reduction of the lower-gap step. Both field estimates remain open.

For a cyclic word w, average its real-time translation autocorrelation
against a standard spacetime Gaussian modulated at k=(1,0,0,1).
H1 asks for Gaussian decrease on a subsequence for each word separately.
H2 asks for one reference word whose averages at n dominate those of each
word at 2n up to a constant, again on separate subsequences.
No common rate, common prefactor, or simultaneous good indices are required.

The proof identifies these observables by Fourier inversion of the Gaussian.
An individual sparse estimate removes a neighborhood from that word's
spectral support, hence gives a bound at every scale. Applying the comparison
then excludes one ball about k for all words. Cyclicity kills its projection.
The coordinate laws alone give the dual Lorentz action on diagonal measures.
Two explicit symmetric boosts handle even opposite null directions, so
every sufficiently light future orbit meets the excluded neighborhood.
-/

noncomputable section
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Set ProbabilityTheory
open scoped Topology InnerProductSpace

/-- A separate scale and a separate unbounded subsequence for each word. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let k : Spacetime := WithLp.toLp 2
      (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp (1:ℝ))
    let F := fun (w : List (T.labels.carrier × YangMills.TestFunction)) (n : ℕ) =>
      let ψ := (T.theory.fields.vector w).1
      (∫ x : Spacetime, Complex.exp (((-inner ℝ k ((n:ℝ) • x) : ℝ) : ℂ) * Complex.I) *
        inner ℂ ψ (T.theory.translations.operator ((n:ℝ) • x) ψ) ∂stdGaussian Spacetime).re
    ∀ w, ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, ∃ᶠ n : ℕ in atTop,
      F w n ≤ A * Real.exp (-((n:ℝ)^2*r^2)/2)

/-- A single slow word, with the comparison allowed only on sparse scales. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let k : Spacetime := WithLp.toLp 2
      (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp (1:ℝ))
    let F := fun (w : List (T.labels.carrier × YangMills.TestFunction)) (n : ℕ) =>
      let ψ := (T.theory.fields.vector w).1
      (∫ x : Spacetime, Complex.exp (((-inner ℝ k ((n:ℝ) • x) : ℝ) : ℂ) * Complex.I) *
        inner ℂ ψ (T.theory.translations.operator ((n:ℝ) • x) ψ) ∂stdGaussian Spacetime).re
    ∃ u, ∀ w, ∃ A : ℝ, 0 ≤ A ∧ ∃ᶠ n : ℕ in atTop, F w (2*n) ≤ A * F u n

variable {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)

/-! ## Covariance of diagonal measures and spectral support -/

lemma move (A : ProperLorentz) (B : (Spacetime →L[ℝ] Spacetime)) (h : ∀ x, A.val.val (B x) = x) :
    ∃ U : H.carrier →ₗᵢ[ℂ] H.carrier, ∀ x ψ,
      W.translations.operator x (U ψ) = U (W.translations.operator (B x) ψ) := by
  let P := W.poincare
  obtain ⟨a,ha⟩ := P.coordinates.surjective (A,0)
  let U : H.carrier →ₗᵢ[ℂ] H.carrier := ⟨(P.onStates a).toLinearMap, P.unitary a⟩
  refine ⟨U,fun x ψ => ?_⟩
  have e : P.pureTranslation x * a = a * P.pureTranslation (B x) := by
    apply P.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(P.productCoordinates _ _).1,(P.productCoordinates _ _).1,
        (P.translationCoordinates _).1,(P.translationCoordinates _).1,one_mul,mul_one]
    · rw [(P.productCoordinates _ _).2,(P.productCoordinates _ _).2,
        (P.translationCoordinates _).1,(P.translationCoordinates _).2,
        (P.translationCoordinates _).2,ha]
      change (1 : (Spacetime →L[ℝ] Spacetime)) 0 + x = A.val.val (B x) + 0
      simp [h]
  have ho := congrArg P.onStates e
  rw [P.composition,P.composition] at ho
  rw [← W.translationCompatibility, ← W.translationCompatibility]
  exact DFunLike.congr_fun ho ψ

lemma diagonal_covariance (hw : W.W0) (A : ProperLorentz) (B : (Spacetime →L[ℝ] Spacetime))
    (h : ∀ x, A.val.val (B x) = x) (ψ : H.carrier) :
    ∃ φ, W.energyMomentum.diagonal φ =
      (W.energyMomentum.diagonal ψ).map (ContinuousLinearMap.adjoint B) := by
  obtain ⟨U,hU⟩ := move W A B h
  refine ⟨U ψ, Measure.ext_of_charFun (funext fun x => ?_)⟩
  rw [hw.spectralRepresentation,hU,U.inner_map_map,← hw.spectralRepresentation]
  rw [charFun_apply,charFun_apply, integral_map (ContinuousLinearMap.adjoint B).continuous.aemeasurable
    (by exact (show Continuous (fun p : Spacetime => Complex.exp ((inner ℝ p x : ℂ) * Complex.I)) by
      fun_prop).aestronglyMeasurable)]
  simp_rw [ContinuousLinearMap.adjoint_inner_left]

lemma seen_of_transform (hw : W.W0) (A : ProperLorentz) (B : (Spacetime →L[ℝ] Spacetime))
    (h : ∀ x, A.val.val (B x) = x) (hs : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y))
    {p : Spacetime} (hp : (∃ ψ, p ∈ (W.energyMomentum.diagonal ψ).support)) :
    (∃ ψ, B p ∈ (W.energyMomentum.diagonal ψ).support) := by
  obtain ⟨ψ,hp⟩ := hp
  obtain ⟨φ,hφ⟩ := diagonal_covariance W hw A B h ψ
  have hb : ContinuousLinearMap.adjoint B = B := by
    ext x : 1
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, hs]
  rw [hb] at hφ
  refine ⟨φ, ?_⟩
  rw [hφ, Measure.mem_support_iff_forall]
  intro s hs
  obtain ⟨t,ht,hto,hpt⟩ := mem_nhds_iff.mp hs
  apply lt_of_lt_of_le _ (measure_mono ht)
  rw [Measure.map_apply B.continuous.measurable hto.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hp _ (B.continuous.continuousAt (hto.mem_nhds hpt))

lemma projection_null {s : Set Spacetime} (hs : MeasurableSet s) :
    W.energyMomentum.projection s = 0 ↔ ∀ ψ, W.energyMomentum.diagonal ψ s = 0 := by
  let E := W.energyMomentum
  constructor
  · intro h ψ
    apply (measureReal_eq_zero_iff).mp
    apply Complex.ofReal_injective
    rw [E.diagonalIdentity hs, show E.projection s = 0 from h]
    simp
  · intro h
    refine ContinuousLinearMap.ext fun ψ => ?_
    change E.projection s ψ = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right (E.projection s), E.selfAdjoint hs,
      ← ContinuousLinearMap.comp_apply,E.intersection hs hs,Set.inter_self,
      ← E.diagonalIdentity hs,(measureReal_eq_zero_iff).mpr (h ψ)]
    simp

lemma unobserved {s : Set Spacetime} (hs : IsOpen s) :
    W.energyMomentum.projection s = 0 ↔ ∀ p, (∃ ψ, p ∈ (W.energyMomentum.diagonal ψ).support) → p ∉ s := by
  rw [projection_null W hs.measurableSet]
  constructor
  · rintro h p ⟨ψ,hp⟩ hps
    exact ((Measure.mem_support_iff_forall _).mp hp s (hs.mem_nhds hps)).ne' (h ψ)
  · intro h ψ
    exact measure_mono_null (fun p hp hps => h p ⟨ψ,hps⟩ hp) Measure.measure_compl_support

lemma continuous_time : Continuous time := (EuclideanSpace.proj (𝕜 := ℝ) timeAxis).continuous

lemma continuous_spatial : Continuous spatial := by
  let f : Spacetime →ₗ[ℝ] Space := {
    toFun := spatial
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact f.continuous_of_finiteDimensional

lemma seen_future (hw : W.W0) {p} (hp : (∃ ψ, p ∈ (W.energyMomentum.diagonal ψ).support)) : p ∈ forwardCone := by
  have hclosed : IsClosed forwardCone := isClosed_le continuous_spatial.norm continuous_time
  exact not_not.mp ((unobserved W hclosed.isOpen_compl).mp hw.positiveEnergy p hp)

@[local simp] lemma time_e : time (EuclideanSpace.single timeAxis (1:ℝ)) = 1 := by simp [time]
@[local simp] lemma time_add (x y : Spacetime) : time (x+y) = time x + time y := rfl
@[local simp] lemma time_sub (x y : Spacetime) : time (x-y) = time x - time y := rfl
@[local simp] lemma time_smul (a : ℝ) (x : Spacetime) : time (a • x) = a * time x := rfl
@[local simp] lemma spatial_add (x y : Spacetime) : spatial (x+y) = spatial x + spatial y := rfl
@[local simp] lemma spatial_sub (x y : Spacetime) : spatial (x-y) = spatial x - spatial y := rfl
@[local simp] lemma spatial_smul (a : ℝ) (x : Spacetime) : spatial (a • x) = a • spatial x := rfl
@[local simp] lemma spatial_e : spatial (EuclideanSpace.single timeAxis (1:ℝ)) = 0 := by
  ext i
  change (EuclideanSpace.single timeAxis (1:ℝ)) i.castSucc = 0
  rw [EuclideanSpace.single, PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]
lemma inner_split (x y : Spacetime) :
    inner ℝ x y = inner ℝ (spatial x) (spatial y) + time x * time y := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  congr 1
  exact Real.inner_apply _ _
lemma Q_le (x : Spacetime) : minkowskiSquare x ≤ time x ^ 2 := sub_le_self _ (sq_nonneg _)
lemma cone_iff (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ minkowskiSquare x ∧ 0 ≤ time x := by
  change ‖spatial x‖ ≤ time x ↔ 0 ≤ time x ^ 2 - ‖spatial x‖ ^ 2 ∧ _
  exact ⟨fun hx => ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2),
    (norm_nonneg _).trans hx⟩, fun h => le_of_sq_le_sq (sub_nonneg.mp h.1) h.2⟩

/-! ## Explicit boosts as products of two reflections -/

lemma det_update (f : Spacetime →L[ℝ] ℝ) (v : Spacetime) :
    LinearMap.det ((1 : (Spacetime →L[ℝ] Spacetime)) + f.smulRight v).toLinearMap = 1 + f v := by
  let b := Module.finBasis ℝ Spacetime
  rw [← LinearMap.det_toMatrix b]
  have he : LinearMap.toMatrix b b ((1 : (Spacetime →L[ℝ] Spacetime)) + f.smulRight v).toLinearMap =
      1 + Matrix.replicateCol Unit (fun i => b.repr v i) *
        Matrix.replicateRow Unit (fun j => f (b j)) := by
    change LinearMap.toMatrix b b (LinearMap.id + f.toLinearMap.smulRight v) = _
    rw [map_add,LinearMap.toMatrix_id]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  rw [he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hf := congrArg (fun x => f x) (b.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at hf
  exact congrArg (1 + ·) (by simpa [dotProduct,mul_comm] using hf)

set_option maxHeartbeats 1800000 in
/-- When the Euclidean pairing is strictly positive, the single boost with
    timelike axis q − Kp carries p to q. Here K reverses time. -/
lemma raise_to (hw : W.W0) {p q : Spacetime} (hp : (∃ ψ, p ∈ (W.energyMomentum.diagonal ψ).support)) (ht : 0 < time q)
    (he : minkowskiSquare p = minkowskiSquare q) (hip : 0 < inner ℝ q p) :
    (∃ ψ, q ∈ (W.energyMomentum.diagonal ψ).support) := by
  let e : Spacetime := EuclideanSpace.single timeAxis 1
  let K : (Spacetime →L[ℝ] Spacetime) := 1 + ((-2 : ℝ) • EuclideanSpace.proj timeAxis).smulRight e
  have K_spec (x : Spacetime) : K x = x + (-2 * time x) • e := rfl
  have K_time (x : Spacetime) : time (K x) = -time x := by
    rw [K_spec,time_add,time_smul,time_e]
    ring
  have K_spatial (x : Spacetime) : spatial (K x) = spatial x := by
    rw [K_spec,spatial_add,spatial_smul,spatial_e,smul_zero,add_zero]
  have K_sq (x : Spacetime) : K (K x) = x := by
    rw [K_spec (K x),K_time,K_spec,add_assoc,← add_smul]
    ring_nf
    simp
  have K_symm (x y : Spacetime) : inner ℝ (K x) y = inner ℝ x (K y) := by
    rw [inner_split,inner_split x,K_time,K_time,K_spatial,K_spatial]
    ring
  have K_det : LinearMap.det K.toLinearMap = -1 := by
    unfold K
    rw [det_update]
    change 1 + -2 * time e = -1
    rw [time_e]
    norm_num
  have K_form (x : Spacetime) : inner ℝ x (K x) = -minkowskiSquare x := by
    rw [inner_split,K_time,K_spatial,real_inner_self_eq_norm_sq]
    unfold minkowskiSquare
    ring

  let reflect (v : Spacetime) : (Spacetime →L[ℝ] Spacetime) :=
    1 + ((2 / minkowskiSquare v) • ((innerSL ℝ v).comp K)).smulRight v
  have reflect_apply (v x : Spacetime) :
      reflect v x = x + (2 / minkowskiSquare v * inner ℝ v (K x)) • v := rfl
  have reflect_sq {v : Spacetime} (hv : 0 < minkowskiSquare v) (x : Spacetime) :
      reflect v (reflect v x) = x := by
    rw [reflect_apply v (reflect v x),reflect_apply v x,map_add,map_smul,inner_add_right,
      real_inner_smul_right,K_form]
    rw [add_assoc,← add_smul,show (2 / minkowskiSquare v * inner ℝ v (K x) +
        2 / minkowskiSquare v * (inner ℝ v (K x) + 2 / minkowskiSquare v * inner ℝ v (K x) * -minkowskiSquare v)) = 0 by
      field_simp; ring,zero_smul,add_zero]
  have reflect_det {v : Spacetime} (hv : 0 < minkowskiSquare v) :
      LinearMap.det (reflect v).toLinearMap = -1 := by
    unfold reflect
    rw [det_update]
    change 1 + 2 / minkowskiSquare v * inner ℝ v (K v) = -1
    rw [K_form]
    field_simp
    ring

  let boost (v : Spacetime) : (Spacetime →L[ℝ] Spacetime) := reflect v * K
  have boost_apply (v x : Spacetime) :
      boost v x = K x + (2 / minkowskiSquare v * inner ℝ v x) • v := by
    rw [show boost v = reflect v * K from rfl,mul_apply_eq_comp,reflect_apply,K_sq]
  have boost_symm (v x y : Spacetime) : inner ℝ (boost v x) y = inner ℝ x (boost v y) := by
    rw [boost_apply,boost_apply,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,K_symm,real_inner_comm v x]
    ring
  have boost_Q {v : Spacetime} (hv : 0 < minkowskiSquare v) (x : Spacetime) :
      minkowskiSquare (boost v x) = minkowskiSquare x := by
    apply neg_injective
    rw [← K_form,← K_form x,boost_apply,map_add,map_smul,K_sq,inner_add_left,inner_add_right,
      inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_right,K_form,real_inner_comm x (K x),K_symm x,K_sq,real_inner_comm v x]
    field_simp
    ring
  have boost_time_pos {v x : Spacetime} (hv : 0 < minkowskiSquare v) (ht : 0 < time v)
      (hx : x ∈ forwardCone) (h : 0 < time x) : 0 < time (boost v x) := by
    have vl : ‖spatial v‖ < time v := (sq_lt_sq₀ (norm_nonneg _) ht.le).mp (sub_pos.mp hv)
    have hi : -(‖spatial v‖ * time x) ≤ inner ℝ (spatial v) (spatial x) := by
      apply neg_le.mp
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    rw [boost_apply,time_add,K_time,time_smul,inner_split]
    field_simp
    unfold minkowskiSquare
    nlinarith only [mul_pos (sq_pos_of_pos (sub_pos.mpr vl)) h, mul_le_mul_of_nonneg_right hi ht.le]

  have boost_cone {v : Spacetime} (hv : 0 < minkowskiSquare v) (ht : 0 < time v) (x : Spacetime) :
      boost v x ∈ forwardCone ↔ x ∈ forwardCone := by
    rw [cone_iff,cone_iff, boost_Q hv]
    constructor
    · rintro ⟨hq,hx⟩
      refine ⟨hq,le_of_not_gt fun hn => ?_⟩
      have hn' : -x ∈ forwardCone := by
        change ‖-spatial x‖ ≤ -time x
        rw [norm_neg]
        exact le_of_sq_le_sq (by rw [neg_sq];exact sub_nonneg.mp hq) (neg_nonneg.mpr hn.le)
      have hp := boost_time_pos hv ht hn' (neg_pos.mpr hn)
      rw [map_neg] at hp
      exact not_lt_of_ge hx (neg_pos.mp hp)
    · rintro ⟨hq,hx⟩
      refine ⟨hq,?_⟩
      rcases hx.eq_or_lt with he|hl
      · have hz : spatial x = 0 := by
          apply norm_eq_zero.mp
          apply le_antisymm _ (norm_nonneg _)
          exact ((cone_iff x).mpr ⟨hq,hx⟩ : ‖spatial x‖ ≤ time x) |>.trans he.ge
        rw [boost_apply,time_add,K_time,time_smul,inner_split,hz,inner_zero_right,← he]
        simp
      · exact (boost_time_pos hv ht ((cone_iff x).mpr ⟨hq,hx⟩) hl).le

  have raise {v : Spacetime} (hv : 0 < minkowskiSquare v) (ht : 0 < time v)
      {x : Spacetime} (hx : (∃ ψ, x ∈ (W.energyMomentum.diagonal ψ).support)) :
      (∃ ψ, boost v x ∈ (W.energyMomentum.diagonal ψ).support) := by
    let A := K * reflect v
    have h₁ : ∀ y, A (boost v y) = y := by
      intro y
      change K (reflect v (reflect v (K y))) = y
      rw [reflect_sq hv,K_sq]
    have h₂ : ∀ y, boost v (A y) = y := by
      intro y
      change reflect v (K (K (reflect v y))) = y
      rw [K_sq,reflect_sq hv]
    let u : (Spacetime →L[ℝ] Spacetime)ˣ := ⟨A,boost v,ContinuousLinearMap.ext h₁,ContinuousLinearMap.ext h₂⟩
    have ha : LinearMap.det A.toLinearMap = 1 := by
      change LinearMap.det (K.toLinearMap.comp (reflect v).toLinearMap) = 1
      rw [LinearMap.det_comp,K_det,reflect_det hv]
      norm_num
    let L' : ProperLorentz := ⟨u,ha,fun y => by
      change minkowskiSquare (A y) = minkowskiSquare y
      rw [← boost_Q hv (A y),h₂],fun y => by
      change A y ∈ forwardCone ↔ y ∈ forwardCone
      rw [← boost_cone hv ht (A y),h₂]⟩
    exact seen_of_transform W hw L' _ h₁ (boost_symm v) hx

  have hcp := (cone_iff p).mp (seen_future W hw hp)
  let v := q - K p
  have htime : 0 < time v := by
    rw [show v = q - K p from rfl,time_sub,K_time]
    linarith [hcp.2]
  have hdot : inner ℝ v p = inner ℝ q p + minkowskiSquare p := by
    rw [show v = q - K p from rfl,inner_sub_left,real_inner_comm p (K p),K_form,sub_neg_eq_add]
  have hq : minkowskiSquare v = 2 * inner ℝ v p := by
    apply neg_injective
    rw [← K_form,hdot,show v = q - K p from rfl,map_sub,K_sq,inner_sub_left,
       inner_sub_right,inner_sub_right,K_form,K_symm p,K_sq,real_inner_comm p q,
       real_inner_comm p (K p),K_form,he]
    ring
  have hv : 0 < minkowskiSquare v := by rw [hq,hdot]; linarith [hcp.1]
  have h1 : 2 / minkowskiSquare v * inner ℝ v p = 1 := by field_simp; linarith
  have hr := raise hv htime hp
  rwa [boost_apply,h1,one_smul,show v = q - K p from rfl,add_sub_cancel] at hr

@[local simp] lemma time_chart (v : Space) (t : ℝ) : time ((WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) = t := by
  exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) t v.ofLp
@[local simp] lemma spatial_chart (v : Space) (t : ℝ) : spatial ((WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) = v := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) t v.ofLp i
lemma chart_cont (v : Space) : Continuous (fun t : ℝ => (WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) := by
  have h : (fun t : ℝ => (WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) =
      fun t => (WithLp.toLp 2 (Fin.snoc v.ofLp 0) : Spacetime) + t • (EuclideanSpace.single timeAxis (1:ℝ)) := by
    ext t i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change time ((WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) =
        time ((WithLp.toLp 2 (Fin.snoc v.ofLp 0) : Spacetime) + t • (EuclideanSpace.single timeAxis (1:ℝ)))
      simp
    · change spatial ((WithLp.toLp 2 (Fin.snoc v.ofLp t) : Spacetime)) j =
        spatial ((WithLp.toLp 2 (Fin.snoc v.ofLp 0) : Spacetime) + t • (EuclideanSpace.single timeAxis (1:ℝ))) j
      simp
  rw [h]
  fun_prop

@[local simp] lemma axis_norm (i : SpaceAxis) : ‖(EuclideanSpace.single (i : SpaceAxis) (1 : ℝ))‖ = 1 := by simp
lemma orthogonal : inner ℝ (EuclideanSpace.single (0 : SpaceAxis) (1 : ℝ))
    (EuclideanSpace.single (1 : SpaceAxis) (1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_left]
lemma timelike_pair {p v : Spacetime} (hp : p ∈ forwardCone) (ht : 0 < time p)
    (hv : ‖spatial v‖ < time v) : 0 < inner ℝ v p := by
  rw [inner_split]
  have h := (neg_le_abs (inner ℝ (spatial v) (spatial p))).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (show ‖spatial p‖ ≤ time p from hp) (norm_nonneg _)))
  linarith [mul_lt_mul_of_pos_right hv ht]

/-- Each positive-energy orbit meets a fixed continuous transversal, including
    the null orbit. Using a second axis avoids a singular denominator. -/
lemma seen_anchor (hw : W.W0) {p : Spacetime}
    (h : ∃ ψ, p ∈ (W.energyMomentum.diagonal ψ).support) (ht : 0 < time p) :
    ∃ ψ, (WithLp.toLp 2 (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp
        (Real.sqrt (1 + minkowskiSquare p))) : Spacetime) ∈ (W.energyMomentum.diagonal ψ).support := by
  have hp := seen_future W hw h
  let m := minkowskiSquare p
  have hn : 0 ≤ m := ((cone_iff p).mp hp).1
  let t := Real.sqrt (1 + m)
  let a : Spacetime := WithLp.toLp 2 (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp t)
  let b : Spacetime := WithLp.toLp 2 (Fin.snoc (EuclideanSpace.single (1 : SpaceAxis) (1:ℝ)).ofLp t)
  have hta : time a = t := time_chart _ _
  have htb : time b = t := time_chart _ _
  have hsa : spatial a = EuclideanSpace.single (0 : SpaceAxis) 1 := spatial_chart _ _
  have hsb : spatial b = EuclideanSpace.single (1 : SpaceAxis) 1 := spatial_chart _ _
  have h1 : 1 ≤ t := le_of_sq_le_sq
    (by dsimp [t]; rw [Real.sq_sqrt (by linarith)];linarith) (Real.sqrt_nonneg _)
  have h2 : t^2 = 1 + m := Real.sq_sqrt (by linarith)
  have qa : minkowskiSquare a = m := by rw [minkowskiSquare,hta,hsa,axis_norm,h2];ring
  have qb : minkowskiSquare b = m := by rw [minkowskiSquare,htb,hsb,axis_norm,h2];ring
  have hab : 0 < inner ℝ a b := by
    rw [inner_split,hsa,hsb,orthogonal,hta,htb]
    nlinarith
  have htogether : ‖spatial (a+b)‖ < time (a+b) := by
    rw [time_add,spatial_add,hta,htb]
    apply lt_of_lt_of_le (b := 2) _ (by linarith)
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),norm_add_sq_real,
      hsa,hsb,orthogonal,axis_norm,axis_norm]
    norm_num
  have hh := timelike_pair hp ht htogether
  rw [inner_add_left] at hh
  by_cases hpa : 0 < inner ℝ a p
  · exact raise_to W hw h (show 0 < time a by linarith) qa.symm hpa
  · have hpb : 0 < inner ℝ b p := by linarith
    exact raise_to W hw (raise_to W hw h (show 0 < time b by linarith) qb.symm hpb)
      (show 0 < time a by linarith) (qb.trans qa.symm) hab

lemma gap_of_patch (hw : W.W0) (U : Set Spacetime) (hU : IsOpen U)
    (h0 : (WithLp.toLp 2 (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp
        (1:ℝ)) : Spacetime) ∈ U) (hpr : W.energyMomentum.projection U = 0) :
    ∃ k : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k:ℝ)+1)} = 0 := by
  let a := fun m : ℝ => (WithLp.toLp 2
    (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp (Real.sqrt (1+m))) : Spacetime)
  have ha : Continuous a :=
    (chart_cont (EuclideanSpace.single 0 1)).comp
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  have ha0 : a 0 ∈ U := by simpa only [a,add_zero,Real.sqrt_one] using h0
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (ha.continuousAt.preimage_mem_nhds (hU.mem_nhds ha0))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hr)
  let d := 1 / ((k:ℝ)+1)
  have ho : IsOpen {p | 0 < time p ∧ time p < d} :=
    (isOpen_lt continuous_const continuous_time).inter (isOpen_lt continuous_time continuous_const)
  refine ⟨k,(unobserved W ho).mpr fun p hp ht => ?_⟩
  have hc := seen_future W hw hp
  apply (unobserved W hU).mp hpr (a (minkowskiSquare p)) (seen_anchor W hw hp ht.1)
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ((cone_iff p).mp hc).1]
  have hs := (sq_lt_sq₀ ht.1.le (Real.sqrt_nonneg r)).mpr (ht.2.trans hk)
  rw [Real.sq_sqrt hr.le] at hs
  exact (Q_le p).trans_lt hs

/-! ## Gaussian translations on the cyclic field domain -/

lemma null_words (hw : W.W1) {s : Set Spacetime} (hs : MeasurableSet s) :
    W.energyMomentum.projection s = 0 ↔ ∀ w : List (L.carrier × YangMills.TestFunction),
      W.energyMomentum.diagonal ((W.fields.vector w).1) s = 0 := by
  constructor
  · exact fun h w => (projection_null W hs).mp h _
  intro h
  let E := W.energyMomentum
  let P := E.projection s
  have hsub : W.fields.domain ≤ LinearMap.ker P.toLinearMap := by
    rw [hw.domain.cyclicVacuum,Submodule.span_le,Set.range_subset_iff]
    intro w
    change E.projection s ((W.fields.vector w).1) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right (E.projection s), E.selfAdjoint hs,
      ← ContinuousLinearMap.comp_apply,E.intersection hs hs,Set.inter_self,
      ← E.diagonalIdentity hs,(measureReal_eq_zero_iff).mpr (h w)]
    simp
  refine ContinuousLinearMap.ext fun ψ => ?_
  exact (closure_minimal hsub P.isClosed_ker) (hw.domain.denseDomain ψ)

lemma pulse_formula (hw : W.W0) (ψ : H.carrier) (k : Spacetime) (n : ℕ) :
    (∫ x : Spacetime, Complex.exp (((-inner ℝ k ((n:ℝ) • x) : ℝ) : ℂ) * Complex.I) *
      inner ℂ ψ (W.translations.operator ((n:ℝ) • x) ψ) ∂stdGaussian Spacetime).re =
       ∫ p, Real.exp (-((n:ℝ)^2 * dist p k ^ 2) / 2) ∂W.energyMomentum.diagonal ψ := by
  let μ := W.energyMomentum.diagonal ψ
  let f := fun (x p : Spacetime) => Complex.exp ((inner ℝ x ((n : ℝ) • (p-k)) : ℂ) * Complex.I)
  have hi : Integrable (Function.uncurry f) ((stdGaussian Spacetime).prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (show Continuous (Function.uncurry f) by unfold Function.uncurry f; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have eq (x : Spacetime) :
      Complex.exp (((-inner ℝ k ((n:ℝ) • x) : ℝ) : ℂ) * Complex.I) *
        inner ℂ ψ (W.translations.operator ((n:ℝ) • x) ψ) = ∫ p, f x p ∂μ := by
    rw [← hw.spectralRepresentation,charFun_apply,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only [f]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,inner_sub_right,real_inner_comm k x,
      real_inner_comm p x]
    ring_nf
  have eq' (p : Spacetime) : ∫ x, f x p ∂stdGaussian Spacetime = (Real.exp (-((n:ℝ)^2 * dist p k ^ 2) / 2) : ℂ) := by
    change charFun (stdGaussian Spacetime) ((n:ℝ) • (p-k)) = _
    rw [charFun_stdGaussian,norm_smul,Real.norm_eq_abs,Nat.abs_cast,dist_eq_norm,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [eq]
  rw [integral_integral_swap hi]
  simp_rw [eq']
  rw [integral_complex_ofReal,Complex.ofReal_re]

lemma kernel_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (k : Spacetime) (n : ℕ) :
    Integrable (fun p : Spacetime => Real.exp (-((n:ℝ)^2 * dist p k ^ 2) / 2)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (show Continuous (fun p : Spacetime => Real.exp (-((n:ℝ)^2 * dist p k ^ 2) / 2)) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

lemma lower_ball (μ : Measure Spacetime) [IsFiniteMeasure μ] (k : Spacetime)
    {r : ℝ} (_hr : 0 < r) (n : ℕ) :
    μ.real (Metric.ball k r) * Real.exp (-((n:ℝ)^2*r^2)/2) ≤
      ∫ p, Real.exp (-((n:ℝ)^2*dist p k^2)/2) ∂μ := by
  let f := fun p : Spacetime => Real.exp (-((n:ℝ)^2*dist p k^2)/2)
  have hi : Integrable f μ := kernel_integrable μ k n
  calc
    _ = ∫ _p in Metric.ball k r, Real.exp (-((n:ℝ)^2*r^2)/2) ∂μ := by
      rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ p in Metric.ball k r, f p ∂μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
        Metric.isOpen_ball.measurableSet
      intro p hp
      apply Real.exp_le_exp.mpr
      have hdist : dist p k ≤ r := (Metric.mem_ball.mp hp).le
      gcongr
    _ ≤ ∫ p, f p ∂μ := by
      rw [← setIntegral_univ (f := f) (μ := μ)]
      exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ =>
        (Real.exp_pos _).le) (Eventually.of_forall (subset_univ _))

lemma upper_off_ball (μ : Measure Spacetime) [IsFiniteMeasure μ] (k : Spacetime)
    {r : ℝ} (hr : 0 < r) (hn : μ (Metric.ball k r) = 0) (n : ℕ) :
    (∫ p, Real.exp (-((n:ℝ)^2*dist p k^2)/2) ∂μ) ≤ μ.real univ * Real.exp (-((n:ℝ)^2*r^2)/2) := by
  calc
    _ ≤ ∫ _p, Real.exp (-((n:ℝ)^2*r^2)/2) ∂μ := by
      apply integral_mono_ae (kernel_integrable μ _ _) (integrable_const _)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with p hp
      have hl : r ≤ dist p k := le_of_not_gt (fun e => hp (Metric.mem_ball.mpr e))
      apply Real.exp_le_exp.mpr
      gcongr
    _ = _ := by rw [integral_const,smul_eq_mul]

lemma small_ball (μ : Measure Spacetime) [IsFiniteMeasure μ] (k : Spacetime)
    {r : ℝ} (hr : 0 < r) (C : ℝ) (h : ∃ᶠ n : ℕ in atTop,
      (∫ p, Real.exp (-((n:ℝ)^2*dist p k^2)/2) ∂μ) ≤
        C * Real.exp (-((n:ℝ)^2*r^2)/2)) : μ (Metric.ball k (r/2)) = 0 := by
  by_contra hn
  let B := Metric.ball k (r/2)
  have hpos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm
    (fun h0 => hn ((measureReal_eq_zero_iff).mp h0)))
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (μ.real B * (3*r^2/8)))
  obtain ⟨n,hn',hlarge⟩ := (h.and_eventually (eventually_ge_atTop (N+1))).exists
  have hnN : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show N ≤ n^2 by nlinarith)
  have hquot : μ.real B * Real.exp ((n:ℝ)^2*(3*r^2/8)) ≤ C := by
    rw [show (n:ℝ)^2*(3*r^2/8) = -((n:ℝ)^2*(r/2)^2)/2 - (-((n:ℝ)^2*r^2)/2) by ring,
      Real.exp_sub,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    exact (lower_ball μ k (half_pos hr) n).trans hn'
  have lt : C < (n:ℝ)^2 * (μ.real B * (3*r^2/8)) :=
    (div_lt_iff₀ (by positivity)).mp (hN.trans_le hnN)
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)^2*(3*r^2/8))) hpos.le]

/-- Comparison with a slowest probe can be imposed without any loss.
    The forward direction chooses one word near the infimal distance.
    The reverse direction first makes its sparse bound valid at all scales. -/
lemma comparison_iff {ι : Type} [Nonempty ι] (μ : ι → Measure Spacetime)
    [∀ i, IsFiniteMeasure (μ i)] (k : Spacetime) (F : ι → ℕ → ℝ)
    (he : ∀ i n, F i n = ∫ p, Real.exp (-((n:ℝ)^2*dist p k^2)/2) ∂μ i) :
    (∃ r : ℝ, 0 < r ∧ ∀ i, μ i (Metric.ball k r) = 0) ↔
      (∀ i, ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, ∃ᶠ n : ℕ in atTop,
        F i n ≤ A * Real.exp (-((n:ℝ)^2*r^2)/2)) ∧
      (∃ u, ∀ i, ∃ A : ℝ, 0 ≤ A ∧ ∃ᶠ n : ℕ in atTop, F i (2*n) ≤ A * F u n) := by
  constructor
  · rintro ⟨r,hr,hole⟩
    constructor
    · intro i
      refine ⟨r,hr,(μ i).real univ,Frequently.of_forall fun n => ?_⟩
      rw [he]
      exact upper_off_ball (μ i) k hr (hole i) n
    by_cases hall : ∀ i, μ i = 0
    · obtain ⟨u⟩ := ‹Nonempty ι›
      refine ⟨u,fun i => ⟨0,le_rfl,Frequently.of_forall fun n => ?_⟩⟩
      simp [he,hall]
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    obtain ⟨p,hp⟩ := Measure.nonempty_support hi
    let S : Set ℝ := {s | ∃ j, μ j (Metric.ball k s) ≠ 0}
    have hne : S.Nonempty := ⟨dist p k + 1,i,
      ((Measure.mem_support_iff_forall _).mp hp _ (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.mpr (lt_add_one _)))).ne'⟩
    have hl : r ∈ lowerBounds S := by
      rintro s ⟨j,hj⟩
      exact le_of_not_gt fun h => hj (measure_mono_null (Metric.ball_subset_ball h.le) (hole j))
    have hb : BddBelow S := ⟨r,hl⟩
    have hd : 0 < sInf S := hr.trans_le (le_csInf hne hl)
    let b := 3 * sInf S / 4
    have hb0 : 0 < b := by dsimp [b]; positivity
    have hclear (j : ι) : μ j (Metric.ball k b) = 0 := by
      by_contra h
      have hl' : sInf S ≤ b := csInf_le hb ⟨j,h⟩
      dsimp [b] at hl'
      linarith
    obtain ⟨s,⟨u,hu⟩,hs⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2*b by dsimp [b];linarith)
    have hu' : μ u (Metric.ball k (2*b)) ≠ 0 := fun h =>
      hu (measure_mono_null (Metric.ball_subset_ball hs.le) h)
    let M := (μ u).real (Metric.ball k (2*b))
    have hM : 0 < M := lt_of_le_of_ne measureReal_nonneg
      (Ne.symm (fun e => hu' ((measureReal_eq_zero_iff).mp e)))
    refine ⟨u,fun j => ⟨(μ j).real univ / M,div_nonneg measureReal_nonneg hM.le,
      Frequently.of_forall fun n => ?_⟩⟩
    rw [he,he]
    apply (upper_off_ball (μ j) k hb0 (hclear j) (2*n)).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (lower_ball (μ u) k (show 0 < 2*b by positivity) n) (div_nonneg measureReal_nonneg hM.le))
    change _ ≤ (μ j).real univ / M * (M * _)
    rw [← mul_assoc,div_mul_cancel₀ _ hM.ne']
    push_cast
    apply le_of_eq
    ring_nf
  · rintro ⟨hind,u,compare⟩
    obtain ⟨r,hr,A,hA⟩ := hind u
    simp_rw [he] at hA
    have hu := small_ball (μ u) k hr A hA
    refine ⟨(r/4)/2,by positivity,fun i => ?_⟩
    obtain ⟨B,hB,hc⟩ := compare i
    apply small_ball (μ i) k (show 0 < r/4 by positivity) (B * (μ u).real univ)
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,hcomp⟩ := frequently_atTop.mp hc N
    refine ⟨2*n,by omega,?_⟩
    rw [← he]
    apply hcomp.trans
    rw [he,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((upper_off_ball (μ u) k (half_pos hr) hu n).trans ?_) hB
    push_cast
    apply le_of_eq
    ring_nf

/-- The complementary implication uses a rest point for positive mass
    and a positive rescaling along the ray in the lightlike case. -/
lemma light_of_gap (hw : W.W0) {d : ℝ} (hd : 0 < d)
    (h : W.energyMomentum.projection {p | 0 < time p ∧ time p < d} = 0) :
    W.energyMomentum.projection {p | 0 < time p ∧ minkowskiSquare p < d^2} = 0 := by
  have hq : Continuous minkowskiSquare :=
    (continuous_time.pow 2).sub (continuous_spatial.norm.pow 2)
  have ho : IsOpen {p | 0 < time p ∧ minkowskiSquare p < d^2} :=
    (isOpen_lt continuous_const continuous_time).inter (isOpen_lt hq continuous_const)
  have he : IsOpen {p | 0 < time p ∧ time p < d} :=
    (isOpen_lt continuous_const continuous_time).inter (isOpen_lt continuous_time continuous_const)
  have hn := (unobserved W he).mp h
  refine (unobserved W ho).mpr fun p hp hlow => ?_
  have ht : 0 < time p := hlow.1
  have hm : minkowskiSquare p < d^2 := hlow.2
  rcases ((cone_iff p).mp (seen_future W hw hp)).1.eq_or_lt with hz|hpos
  · let c := d / (2*time p)
    have hc : 0 < c := by unfold c; positivity
    have htp : time (c • p) = d/2 := by rw [time_smul]; dsimp [c]; field_simp
    have heq : minkowskiSquare p = minkowskiSquare (c • p) := by
      have hsc : minkowskiSquare (c • p) = c^2 * minkowskiSquare p := by
        simp only [minkowskiSquare,time_smul,spatial_smul,norm_smul,Real.norm_eq_abs,
          abs_of_pos hc]
        ring
      rw [hsc, ← hz,mul_zero]
    have hne : p ≠ 0 := fun h0 => ht.ne' (congrArg time h0)
    have hip : 0 < inner ℝ (c • p) p := by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hgt : 0 < time (c • p) := by linarith
    exact hn _ (raise_to W hw hp hgt heq hip) ⟨hgt,show time (c • p) < d by linarith⟩
  · let t := Real.sqrt (minkowskiSquare p)
    let q := t • (EuclideanSpace.single timeAxis (1:ℝ))
    have htq : time q = t := by simp [q]
    have hsq : spatial q = 0 := by simp [q]
    have hs : t^2 = minkowskiSquare p := Real.sq_sqrt hpos.le
    have hgt : 0 < time q := htq.symm ▸ (Real.sqrt_pos.mpr hpos)
    have hlt : time q < d := (sq_lt_sq₀ hgt.le hd.le).mp (by rwa [htq,hs])
    have heq : minkowskiSquare p = minkowskiSquare q := by
      change minkowskiSquare p = time q ^ 2 - ‖spatial q‖ ^ 2
      rw [htq,hs,hsq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    have hip : 0 < inner ℝ q p := by
      rw [inner_split,hsq,inner_zero_left,zero_add]
      exact mul_pos hgt ht
    exact hn _ (raise_to W hw hp hgt heq hip) ⟨hgt,hlt⟩

/-- Spectral exclusion at the selected null point is equivalent to the
    lower gap with its prescribed reciprocal discretization. -/
lemma gap_iff_ball (hw : W.W0) (h₁ : W.W1) :
    let k : Spacetime := WithLp.toLp 2
      (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp (1:ℝ))
    (∃ j : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((j:ℝ)+1)} = 0) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ w : List (L.carrier × YangMills.TestFunction),
        W.energyMomentum.diagonal (W.fields.vector w).1 (Metric.ball k r) = 0 := by
  intro k
  constructor
  · rintro ⟨j,hj⟩
    let d := 1 / ((j:ℝ)+1)
    have hd : 0 < d := by unfold d; positivity
    let U := {p | 0 < time p ∧ minkowskiSquare p < d^2}
    have hq : Continuous minkowskiSquare :=
      (continuous_time.pow 2).sub (continuous_spatial.norm.pow 2)
    have ho : IsOpen U :=
      (isOpen_lt continuous_const continuous_time).inter (isOpen_lt hq continuous_const)
    have hk : k ∈ U := by
      change 0 < time k ∧ minkowskiSquare k < d^2
      have ht : time k = 1 := time_chart _ _
      have hs : spatial k = EuclideanSpace.single (0 : SpaceAxis) 1 := spatial_chart _ _
      rw [minkowskiSquare,ht,hs,axis_norm,sub_self]
      exact ⟨one_pos,sq_pos_of_pos hd⟩
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hk)
    exact ⟨r,hr,fun w => measure_mono_null hsub
      ((null_words W h₁ ho.measurableSet).mp (light_of_gap W hw hd hj) w)⟩
  · rintro ⟨r,hr,hwords⟩
    exact gap_of_patch W hw _ Metric.isOpen_ball (Metric.mem_ball_self hr)
      ((null_words W h₁ Metric.isOpen_ball.measurableSet).mpr hwords)

/-- The two estimates characterize the lower gap and have no assumptions
    about absolute continuity, a mass shell atom, or the disintegration of
    the translation spectrum. -/
theorem criterion (hw : W.W0) (h₁ : W.W1) :
    let k : Spacetime := WithLp.toLp 2
      (Fin.snoc (EuclideanSpace.single (0 : SpaceAxis) (1:ℝ)).ofLp (1:ℝ))
    let F := fun (w : List (L.carrier × YangMills.TestFunction)) (n : ℕ) =>
      let ψ := (W.fields.vector w).1
      (∫ x : Spacetime, Complex.exp (((-inner ℝ k ((n:ℝ) • x) : ℝ) : ℂ) * Complex.I) *
        inner ℂ ψ (W.translations.operator ((n:ℝ) • x) ψ) ∂stdGaussian Spacetime).re
    (∃ j : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((j:ℝ)+1)} = 0) ↔
      (∀ w, ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, ∃ᶠ n : ℕ in atTop,
        F w n ≤ A * Real.exp (-((n:ℝ)^2*r^2)/2)) ∧
      (∃ u, ∀ w, ∃ A : ℝ, 0 ≤ A ∧ ∃ᶠ n : ℕ in atTop, F w (2*n) ≤ A * F u n) := by
  intro k F
  let μ := fun w : List (L.carrier × YangMills.TestFunction) =>
    W.energyMomentum.diagonal (W.fields.vector w).1
  have : ∀ w, IsFiniteMeasure (μ w) := fun w => W.energyMomentum.finite _
  exact (gap_iff_ball W hw h₁).trans
    (comparison_iff μ k F (fun w n => pulse_formula W hw _ k n))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 := by
  intro indiv compare g C order T hn hg hr ho hT hc hs
  have hw := hT.reconstruction.wightman
  exact (criterion T.theory hw.w0 hw.w1).mpr
    ⟨indiv g C order T hn hg hr ho hT hc hs, compare g C order T hn hg hr ho hT hc hs⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1
