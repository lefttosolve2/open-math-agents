import OMAStatements.S_mo_123556
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

open scoped MatrixOrder
open Set Metric MeasureTheory ProbabilityTheory
open OMA.S_mo_123556
namespace C123556
variable {d N : ℕ}
lemma bary_apply (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i, w i • X i.succ := by
  simp [barycenter]
lemma bary_cont (X : Sample d N) : Continuous (barycenter X) :=
  (barycenter X).continuous_of_finiteDimensional
lemma compact_hull (X : Sample d N) : IsCompact (hull X) :=
  (isCompact_stdSimplex ℝ (Fin N)).image (bary_cont X)
lemma convex_hull (X : Sample d N) : Convex ℝ (hull X) :=
  (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)
lemma single_mem (X : Sample d N) (i : Fin N) : X i.succ ∈ hull X := by
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  simp [bary_apply]
lemma nonempty_hull [NeZero N] (X : Sample d N) : (hull X).Nonempty :=
  ⟨X (0 : Fin N).succ, single_mem X 0⟩
lemma bary_dist_le (X Y : Sample d N) {w : Fin N → ℝ} (hw : w ∈ stdSimplex ℝ (Fin N)) :
    dist (barycenter X w) (barycenter Y w) ≤ dist X Y := by
  rw [dist_eq_norm,bary_apply,bary_apply,← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (w i • X i.succ - w i • Y i.succ)‖ = ‖∑ i, w i • (X i.succ-Y i.succ)‖ := by
      simp only [smul_sub]
    _ ≤ ∑ i, ‖w i • (X i.succ-Y i.succ)‖ := norm_sum_le _ _
    _ = ∑ i, w i * dist (X i.succ) (Y i.succ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw.1 i),dist_eq_norm]
    _ ≤ ∑ i : Fin N, w i * dist X Y := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y i.succ) (hw.1 i)
    _ = dist X Y := by rw [← Finset.sum_mul,hw.2,one_mul]
lemma distance_le [NeZero N] (X Y : Sample d N) (s : Vec d) :
    hullDist X s ≤ hullDist Y s + 2*dist X Y := by
  obtain ⟨b,hb,hmin⟩ := (compact_hull Y).exists_infDist_eq_dist (nonempty_hull Y) (Y 0+s)
  rcases hb with ⟨w,hw,rfl⟩
  have hb := bary_dist_le Y X hw
  rw [dist_comm Y X] at hb
  have h0 : dist (X 0+s) (Y 0+s) ≤ dist X Y := by
    simpa only [dist_add_right] using dist_le_pi_dist X Y 0
  have ht1 := dist_triangle (X 0+s) (Y 0+s) (barycenter X w)
  have ht2 := dist_triangle (Y 0+s) (barycenter Y w) (barycenter X w)
  have hh : infDist (X 0+s) (hull X) ≤ dist (X 0+s) (barycenter X w) :=
    infDist_le_dist_of_mem (show barycenter X w ∈ hull X from ⟨w,hw,rfl⟩)
  dsimp [hullDist]
  rw [hmin]
  linarith
lemma distance_lipschitz [NeZero N] (s : Vec d) : LipschitzWith 2 (fun X : Sample d N => hullDist X s) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq,abs_sub_le_iff]
  have h1 := distance_le X Y s
  have h2 := distance_le Y X s
  rw [dist_comm Y X] at h2
  norm_num only [NNReal.coe_ofNat]
  constructor <;> linarith
lemma midpoint [NeZero N] (X : Sample d N) (s : Vec d) :
    2*hullDist X 0 ≤ hullDist X s + hullDist X (-s) := by
  obtain ⟨a,ha,hea⟩ := (compact_hull X).exists_infDist_eq_dist (nonempty_hull X) (X 0+s)
  obtain ⟨b,hb,heb⟩ := (compact_hull X).exists_infDist_eq_dist (nonempty_hull X) (X 0-s)
  have hm : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ hull X :=
    (convex_hull X) ha hb (by norm_num) (by norm_num) (by norm_num)
  have hd := infDist_le_dist_of_mem (x := X 0) hm
  have he : X 0 - ((1/2 : ℝ) • a + (1/2 : ℝ) • b) =
      (1/2 : ℝ) • (X 0+s-a) + (1/2 : ℝ) • (X 0-s-b) := by module
  have ht := norm_add_le ((1/2 : ℝ) • (X 0+s-a)) ((1/2 : ℝ) • (X 0-s-b))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at ht
  rw [dist_eq_norm,he] at hd
  have he' : hullDist X 0 = infDist (X 0) (hull X) := by simp [hullDist]
  rw [he']
  dsimp [hullDist]
  rw [hea,show X 0 + -s = X 0-s by module,heb]
  simp only [dist_eq_norm]
  linarith
lemma hull_neg (X : Sample d N) : hull (-X) = Neg.neg '' hull X := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨barycenter X w,⟨w,hw,rfl⟩,?_⟩
    simp [bary_apply,Finset.sum_neg_distrib]
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    refine ⟨w,hw,?_⟩
    simp [bary_apply,Finset.sum_neg_distrib]
lemma distance_neg (X : Sample d N) (s : Vec d) : hullDist (-X) s = hullDist X (-s) := by
  dsimp [hullDist]
  rw [hull_neg]
  have he : -X 0+s = -(X 0 + -s) := by module
  rw [he]
  exact infDist_image (LinearIsometryEquiv.neg ℝ (E := Vec d)).isometry
lemma gaussian_neg (cov : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian (0 : Vec d) cov).map (fun x => -x) = multivariateGaussian 0 cov := by
  let L : Vec d →L[ℝ] Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (CFC.sqrt cov)
  have hs : (stdGaussian (Vec d)).map (fun x => -x) = stdGaussian (Vec d) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Vec d))
  change ((stdGaussian (Vec d)).map (fun x => 0+L x)).map (fun x => -x) =
    (stdGaussian (Vec d)).map (fun x => 0+L x)
  simp only [zero_add]
  calc
    ((stdGaussian (Vec d)).map L).map (fun x => -x) =
        (stdGaussian (Vec d)).map ((fun x => -x) ∘ L) :=
      Measure.map_map (by fun_prop) (by fun_prop)
    _ = (stdGaussian (Vec d)).map (L ∘ (fun x => -x)) := by
      congr 1
      funext x
      simp
    _ = ((stdGaussian (Vec d)).map (fun x => -x)).map L :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (stdGaussian (Vec d)).map L := by rw [hs]
lemma joint_neg (cov : Matrix (Fin d) (Fin d) ℝ) :
    (joint N cov).map (fun X => -X) = joint N cov := by
  change (Measure.pi fun _ : Fin (N+1) => multivariateGaussian (0 : Vec d) cov).map
    (fun X i => -(X i)) = Measure.pi fun _ : Fin (N+1) => multivariateGaussian (0 : Vec d) cov
  rw [Measure.pi_map_pi (fun _ => Measurable.aemeasurable (by fun_prop))]
  simp_rw [gaussian_neg]
lemma distance_integrable [NeZero N] (cov : Matrix (Fin d) (Fin d) ℝ) (s : Vec d) :
    Integrable (fun X : Sample d N => hullDist X s) (joint N cov) := by
  letI : IsProbabilityMeasure (joint N cov) := by unfold joint; infer_instance
  have hi (i : Fin (N+1)) : Integrable (fun X : Sample d N => X i) (joint N cov) :=
    integrable_eval (IsGaussian.integrable_id (μ := multivariateGaussian (0 : Vec d) cov))
  have hb (X : Sample d N) :
      ‖hullDist X s‖ ≤ ‖X 0‖+‖X (0 : Fin N).succ‖+‖s‖ := by
    dsimp [hullDist]
    rw [abs_of_nonneg infDist_nonneg]
    have h := infDist_le_dist_of_mem (x := X 0+s) (single_mem X (0 : Fin N))
    have hsub := norm_sub_le (X 0+s) (X (0 : Fin N).succ)
    have hadd := norm_add_le (X 0) s
    rw [dist_eq_norm] at h
    linarith
  exact (((hi 0).norm.add (hi (0 : Fin N).succ).norm).add (integrable_const ‖s‖)).mono'
    (distance_lipschitz s).continuous.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma compare [NeZero N] (cov : Matrix (Fin d) (Fin d) ℝ) (s : Vec d) :
    (∫ X, hullDist X 0 ∂(joint N cov)) ≤ (∫ X, hullDist X s ∂(joint N cov)) := by
  have h0 := distance_integrable (N := N) cov (0 : Vec d)
  have hs := distance_integrable (N := N) cov s
  have hms := distance_integrable (N := N) cov (-s)
  have hneg : (∫ X, hullDist X (-s) ∂(joint N cov)) =
      (∫ X, hullDist X s ∂(joint N cov)) := by
    have hm := integral_map (μ := joint N cov) (φ := fun X : Sample d N => -X)
      (f := fun X => hullDist X s) (Measurable.aemeasurable (by fun_prop))
      (distance_lipschitz s).continuous.aestronglyMeasurable
    rw [joint_neg] at hm
    simp_rw [distance_neg] at hm
    exact hm.symm
  have hi := integral_mono (h0.const_mul 2) (hs.add hms) (fun X => midpoint X s)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add hs hms,hneg] at hi
  linarith
lemma whole : ∀ (d N : ℕ), 0 < d → 0 < N →
    ∀ (cov : Matrix (Fin d) (Fin d) ℝ), cov.PosDef → ∀ shift : Vec d,
      Integrable (fun X => hullDist X 0) (joint N cov) ∧
      Integrable (fun X => hullDist X shift) (joint N cov) ∧
      (∫ X, hullDist X 0 ∂(joint N cov)) ≤ (∫ X, hullDist X shift ∂(joint N cov)) := by
  intro d N hd hN cov hcov shift
  letI : NeZero N := ⟨by omega⟩
  exact ⟨distance_integrable cov 0,distance_integrable cov shift,compare cov shift⟩

end C123556

theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  exact C123556.whole
