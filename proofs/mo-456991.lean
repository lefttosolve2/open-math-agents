import OMAStatements.S_mo_456991
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_mo_456991

namespace OMA.D456991

section general
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_of_bdd (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℝ) (hf : Continuous f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable K (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hK x)

theorem sInt_sub (s t : SignedMeasure X) (f : X → ℝ) (hf : Continuous f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : sInt (s - t) f = sInt s f - sInt t f := by
  set P := (s - t).toJordanDecomposition.posPart
  set N := (s - t).toJordanDecomposition.negPart
  set p1 := s.toJordanDecomposition.posPart
  set n1 := s.toJordanDecomposition.negPart
  set p2 := t.toJordanDecomposition.posPart
  set n2 := t.toJordanDecomposition.negPart
  have key : ∀ A, MeasurableSet A →
      P.real A + n1.real A + p2.real A = N.real A + p1.real A + n2.real A := by
    intro A hA
    have e0 : (s - t) A = s A - t A := by rw [VectorMeasure.sub_apply]
    have e1 := congrArg (fun r : SignedMeasure X => r A)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition (s - t))
    have e2 := congrArg (fun r : SignedMeasure X => r A)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition s)
    have e3 := congrArg (fun r : SignedMeasure X => r A)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition t)
    simp only [JordanDecomposition.toSignedMeasure, VectorMeasure.sub_apply,
      Measure.toSignedMeasure_apply_measurable hA] at e1 e2 e3
    linarith
  have hmeas : P + n1 + p2 = N + p1 + n2 := by
    ext A hA
    have := key A hA
    simp only [Measure.real] at this
    simp only [Measure.add_apply]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [measure_ne_top]) (by simp [measure_ne_top])]
    rw [ENNReal.toReal_add (by simp [measure_ne_top]) (by simp [measure_ne_top]),
      ENNReal.toReal_add (by simp [measure_ne_top]) (by simp [measure_ne_top]),
      ENNReal.toReal_add (by simp [measure_ne_top]) (by simp [measure_ne_top]),
      ENNReal.toReal_add (by simp [measure_ne_top]) (by simp [measure_ne_top])]
    exact this
  have hI := congrArg (fun ν : Measure X => ∫ x, f x ∂ν) hmeas
  rw [integral_add_measure (integrable_of_bdd _ f hf K hK) (integrable_of_bdd _ f hf K hK),
    integral_add_measure (integrable_of_bdd _ f hf K hK) (integrable_of_bdd _ f hf K hK),
    integral_add_measure (integrable_of_bdd _ f hf K hK) (integrable_of_bdd _ f hf K hK),
    integral_add_measure (integrable_of_bdd _ f hf K hK) (integrable_of_bdd _ f hf K hK)] at hI
  unfold sInt
  linarith

theorem sInt_abs_le (s : SignedMeasure X) (f : X → ℝ) (hf : Continuous f) (B : Set X)
    (hB : MeasurableSet B) (c : ℝ) (hc : 0 ≤ c) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ B.indicator (fun _ => c) x) :
    |sInt s f| ≤ c * (s.totalVariation B).toReal := by
  have hK : ∀ x, |f x| ≤ c := fun x => by
    rw [abs_of_nonneg (h0 x)]
    refine (h1 x).trans ?_
    by_cases hx : x ∈ B <;> simp [hx, hc]
  set p := s.toJordanDecomposition.posPart
  set n := s.toJordanDecomposition.negPart
  have hp : ∫ x, f x ∂p ≤ c * (p B).toReal := by
    calc ∫ x, f x ∂p ≤ ∫ x, B.indicator (fun _ => c) x ∂p :=
          integral_mono (integrable_of_bdd _ f hf c hK) ((integrable_const c).indicator hB) h1
      _ = c * (p B).toReal := by
          rw [integral_indicator_const _ hB, smul_eq_mul, Measure.real, mul_comm]
  have hn : ∫ x, f x ∂n ≤ c * (n B).toReal := by
    calc ∫ x, f x ∂n ≤ ∫ x, B.indicator (fun _ => c) x ∂n :=
          integral_mono (integrable_of_bdd _ f hf c hK) ((integrable_const c).indicator hB) h1
      _ = c * (n B).toReal := by
          rw [integral_indicator_const _ hB, smul_eq_mul, Measure.real, mul_comm]
  have hp0 : 0 ≤ ∫ x, f x ∂p := integral_nonneg h0
  have hn0 : 0 ≤ ∫ x, f x ∂n := integral_nonneg h0
  have htv : (s.totalVariation B).toReal = (p B).toReal + (n B).toReal := by
    simp only [SignedMeasure.totalVariation, Measure.add_apply]
    exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  unfold sInt
  rw [abs_le, htv]
  constructor <;> nlinarith

/-- The Jordan decomposition of `(δ_a - δ_b)/2`. -/
noncomputable def jd (a b : X) (hab : a ≠ b) : JordanDecomposition X where
  posPart := (1/2 : NNReal) • Measure.dirac a
  negPart := (1/2 : NNReal) • Measure.dirac b
  mutuallySingular := by
    refine ⟨{a}ᶜ, (measurableSet_singleton a).compl, ?_, ?_⟩
    · simp [Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    · rw [compl_compl]
      simp [Measure.dirac_apply' _ (measurableSet_singleton a), hab.symm]

theorem tv_jd (a b : X) (hab : a ≠ b) : (jd a b hab).toSignedMeasure.totalVariation =
    (1/2 : NNReal) • Measure.dirac a + (1/2 : NNReal) • Measure.dirac b := by
  rw [SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  rfl

theorem innerReg (a b : X) : ((1/2 : NNReal) • Measure.dirac a +
    (1/2 : NNReal) • Measure.dirac b : Measure X).InnerRegular := by
  constructor
  intro U hU r hr
  refine ⟨U ∩ {a, b}, Set.inter_subset_left,
    ((Set.toFinite ({a, b} : Set X)).subset Set.inter_subset_right).isCompact, ?_⟩
  have hm : MeasurableSet (U ∩ {a, b}) := hU.inter (Set.toFinite _).measurableSet
  have : ((1/2 : NNReal) • Measure.dirac a + (1/2 : NNReal) • Measure.dirac b : Measure X)
      (U ∩ {a, b}) = ((1/2 : NNReal) • Measure.dirac a + (1/2 : NNReal) • Measure.dirac b :
        Measure X) U := by
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm,
      Measure.dirac_apply' _ hU]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb, Set.indicator]
  rwa [this]

theorem sInt_jd (a b : X) (hab : a ≠ b) (f : X → ℝ) :
    sInt (jd a b hab).toSignedMeasure f = (1/2) * f a - (1/2) * f b := by
  unfold sInt
  rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  simp only [jd]
  rw [integral_smul_nnreal_measure, integral_dirac, integral_smul_nnreal_measure, integral_dirac]
  simp [NNReal.smul_def]

theorem mem_M (x0 y : X) (h : y ≠ x0) (hd : dist y x0 ≤ 2) :
    (jd y x0 h).toSignedMeasure ∈ M x0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tv_jd]; exact innerReg y x0
  · simp only [JordanDecomposition.toSignedMeasure, jd, VectorMeasure.sub_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    simp
  · rw [tv_jd]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ]
    rw [← ENNReal.coe_one]
    norm_num
    rw [ENNReal.inv_two_add_inv_two]
  · rw [tv_jd, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, dist_self, ENNReal.ofReal_zero, smul_zero, add_zero,
      ENNReal.smul_def, smul_eq_mul]
    have h2 : ENNReal.ofReal (dist y x0) ≤ 2 := by
      rw [show (2:ENNReal) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hd
    calc ((1/2 : NNReal) : ENNReal) * ENNReal.ofReal (dist y x0)
        ≤ ((1/2 : NNReal) : ENNReal) * 2 := by gcongr
      _ = 1 := by
        rw [one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem notKR (x0 : X) (y : ℕ → X) (hy0 : ∀ n, dist (y n) x0 = 1)
    (hyy : ∀ n m, n ≠ m → 1 ≤ dist (y n) (y m)) : ¬ KRCompact X x0 := by
  intro hK
  have hne : ∀ n, y n ≠ x0 := fun n h => by
    have := hy0 n
    rw [h, dist_self] at this
    norm_num at this
  let u : ℕ → SignedMeasure X := fun n => (jd (y n) x0 (hne n)).toSignedMeasure
  have hu : ∀ n, u n ∈ M x0 := fun n => mem_M x0 (y n) (hne n) (by rw [hy0 n]; norm_num)
  obtain ⟨μ, hμ, φ, hφ, hlim⟩ := hK u hu
  let g : ℕ → X → ℝ := fun n x => max 0 (1/2 - dist x (y n))
  have g_lip : ∀ n, LipschitzWith 1 (g n) := by
    intro n
    have h1 : LipschitzWith 1 (fun x => 1/2 - dist x (y n)) := by
      refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul,
        show 1/2 - dist x (y n) - (1/2 - dist x' (y n)) = dist x' (y n) - dist x (y n) by ring]
      exact abs_dist_sub_le x' x (y n) |>.trans (le_of_eq (dist_comm _ _))
    exact h1.const_max 0
  have g_x0 : ∀ n, g n x0 = 0 := by
    intro n
    simp only [g, dist_comm x0, hy0 n]
    norm_num
  have g_nonneg : ∀ n x, 0 ≤ g n x := fun n x => le_max_left _ _
  have g_ind : ∀ n x, g n x ≤ (Metric.ball (y n) (1/2)).indicator (fun _ => (1/2:ℝ)) x := by
    intro n x
    by_cases hx : x ∈ Metric.ball (y n) (1/2)
    · rw [Set.indicator_of_mem hx]
      exact max_le (by norm_num) (by linarith [dist_nonneg (x := x) (y := y n)])
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_ball, not_lt] at hx
      exact max_le le_rfl (by linarith)
  have g_bd : ∀ n x, |g n x| ≤ 1/2 := by
    intro n x
    rw [abs_of_nonneg (g_nonneg n x)]
    exact max_le (by norm_num) (by linarith [dist_nonneg (x := x) (y := y n)])
  have hsu : ∀ n, sInt (u n) (g n) = 1/4 := by
    intro n
    simp only [u]
    rw [sInt_jd, g_x0]
    simp only [g, dist_self]
    norm_num
  set ν := μ.totalVariation with hν
  have hνfin : ν Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ.2.2.1
  have hdisj : Pairwise (Function.onFun Disjoint fun n => Metric.ball (y n) (1/2)) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    rw [Metric.mem_ball] at hx1 hx2
    have := dist_triangle_left (y n) (y m) x
    have := hyy n m hnm
    linarith
  have hsum : ∑' n, ν (Metric.ball (y n) (1/2)) ≠ ⊤ := by
    rw [← measure_iUnion hdisj (fun n => measurableSet_ball)]
    exact ne_top_of_le_ne_top hνfin (measure_mono (Set.subset_univ _))
  have hto0 : Tendsto (fun n => ν (Metric.ball (y n) (1/2))) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  have hto0' : Tendsto (fun n => (ν (Metric.ball (y (φ n)) (1/2))).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hto0.comp hφ.tendsto_atTop)
    rw [ENNReal.toReal_zero] at this
    exact this
  have ev1 : ∀ᶠ n in atTop, (ν (Metric.ball (y (φ n)) (1/2))).toReal < 1/4 :=
    hto0'.eventually (gt_mem_nhds (by norm_num))
  have ev2 : ∀ᶠ n in atTop, KR x0 (u (φ n) - μ) < ((1/8 : ℝ) : EReal) :=
    hlim.eventually (gt_mem_nhds (by exact_mod_cast (by norm_num : (0:ℝ) < 1/8)))
  obtain ⟨n, h1, h2⟩ := (ev1.and ev2).exists
  have hb := sInt_abs_le μ (g (φ n)) (g_lip _).continuous (Metric.ball (y (φ n)) (1/2))
    measurableSet_ball (1/2) (by norm_num) (g_nonneg _) (g_ind _)
  have hlin : sInt (u (φ n) - μ) (g (φ n)) = 1/4 - sInt μ (g (φ n)) := by
    rw [sInt_sub _ _ _ (g_lip _).continuous (1/2) (g_bd _), hsu]
  have hKR : ((sInt (u (φ n) - μ) (g (φ n)) : ℝ) : EReal) ≤ KR x0 (u (φ n) - μ) := by
    unfold KR
    exact le_iSup (fun f : {f : X → ℝ // LipschitzWith 1 f ∧ f x0 = 0} =>
      ((sInt (u (φ n) - μ) f.1 : ℝ) : EReal)) ⟨g (φ n), g_lip _, g_x0 _⟩
  have h3 : sInt (u (φ n) - μ) (g (φ n)) < 1/8 := by
    have := lt_of_le_of_lt hKR h2
    exact_mod_cast this
  rw [abs_le] at hb
  rw [← hν] at hb
  linarith

end general

/-- The Hilbert space of square-summable real sequences. -/
abbrev E2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The unit vectors of `E2`. -/
noncomputable def e (n : ℕ) : E2 := lp.single 2 n (1:ℝ)

theorem e_norm (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  simp

theorem e_inner (n m : ℕ) (h : n ≠ m) : inner ℝ (e n) (e m) = 0 := by
  rw [e, lp.inner_single_left, e, lp.single_apply_ne _ _ _ h]
  simp

theorem e_dist (n m : ℕ) (h : n ≠ m) : 1 ≤ ‖e n - e m‖ := by
  have h2 := norm_sub_sq_real (e n) (e m)
  rw [e_norm, e_norm, e_inner n m h] at h2
  have h0 := norm_nonneg (e n - e m)
  nlinarith

end OMA.D456991

open OMA.D456991 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  letI : MeasurableSpace E2 := borel E2
  haveI : BorelSpace E2 := ⟨rfl⟩
  rintro (h | h | h)
  · -- a locally compact counterexample: the discrete set {0} ∪ {e n}
    let S : Set E2 := {x | x = 0 ∨ ∃ n, x = e n}
    have hS : Pairwise (fun a b : S => 1 ≤ dist a b) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rw [Subtype.dist_eq, dist_eq_norm]
      rcases ha with rfl | ⟨n, rfl⟩ <;> rcases hb with rfl | ⟨m, rfl⟩
      · exact absurd rfl hab
      · rw [zero_sub, norm_neg, e_norm]
      · rw [sub_zero, e_norm]
      · have hnm : n ≠ m := fun h' => hab (by subst h'; rfl)
        exact e_dist n m hnm
    haveI : DiscreteTopology S := DiscreteTopology.of_forall_le_dist one_pos hS
    refine notKR (X := S) ⟨0, Or.inl rfl⟩ (fun n => ⟨e n, Or.inr ⟨n, rfl⟩⟩) ?_ ?_ (h S _)
    · intro n
      rw [Subtype.dist_eq, dist_zero_right, e_norm]
    · intro n m hnm
      rw [Subtype.dist_eq, dist_eq_norm]
      exact e_dist n m hnm
  · refine notKR (X := Metric.closedBall (0 : E2) 1) _
      (fun n => ⟨e n, by rw [Metric.mem_closedBall, dist_zero_right, e_norm]⟩) ?_ ?_ (h E2)
    · intro n
      rw [Subtype.dist_eq, dist_zero_right, e_norm]
    · intro n m hnm
      rw [Subtype.dist_eq, dist_eq_norm]
      exact e_dist n m hnm
  · refine notKR (X := E2) 0 e ?_ ?_ (h E2)
    · intro n
      rw [dist_zero_right, e_norm]
    · intro n m hnm
      rw [dist_eq_norm]
      exact e_dist n m hnm
