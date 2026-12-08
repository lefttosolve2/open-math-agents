import OMAStatements.S_mo_483957

open MeasureTheory Set Function Filter MeasurableSpace
open scoped ENNReal BigOperators

namespace OMA.X_mo_483957

def increasing (n : ℕ) : Set (Fin n → ℝ) := {t | StrictMono t}

theorem measurable_increasing (n : ℕ) : MeasurableSet (increasing n) := by
  classical
  rw [show increasing n = ⋂ i : Fin n, ⋂ j : Fin n,
      if i < j then {t | t i < t j} else univ by
    ext t
    simp only [increasing, mem_ofPred_eq, mem_iInter]
    constructor
    · intro ht i j
      split <;> simp_all [StrictMono]
    · intro ht i j hij
      simpa [hij] using ht i j]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split
  · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · exact MeasurableSet.univ

def reordered (n : ℕ) (e : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) ⁻¹' increasing n

theorem mem_reordered {n : ℕ} {e : Equiv.Perm (Fin n)} {t : Fin n → ℝ}
    (ht : t ∈ reordered n e) : StrictMono (t ∘ e) := by
  have h : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) t = t ∘ e := by
    funext i
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm t (e i)
    simpa using he
  change StrictMono ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) t) at ht
  rwa [h] at ht

theorem reordered_disjoint (n : ℕ) : Pairwise (Disjoint on reordered n) := by
  intro e f hef
  refine Set.disjoint_left.mpr fun t ht ht' => hef ?_
  have he := mem_reordered ht
  have hf := mem_reordered ht'
  have hm : StrictMono (e.symm ∘ f) := by
    intro i j hij
    have h₁ : (t ∘ f) i < (t ∘ f) j := hf hij
    apply he.lt_iff_lt.mp
    simpa [Function.comp_def] using h₁
  apply Equiv.ext
  intro i
  have h := congrFun hm.eq_id i
  change e.symm (f i) = i at h
  calc
    e i = e (e.symm (f i)) := congrArg e h.symm
    _ = f i := e.apply_symm_apply _

/-- The strict ordering regions indexed by permutations are disjoint and have equal mass. -/
theorem factorial_mass_bound (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (n.factorial : ℝ≥0∞) * (Measure.pi fun _ : Fin n => μ) (increasing n) ≤
      μ univ ^ n := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hmass (e : Equiv.Perm (Fin n)) : ν (reordered n e) = ν (increasing n) := by
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm).measure_preimage
      (measurable_increasing n).nullMeasurableSet
  have hmeas (e : Equiv.Perm (Fin n)) : MeasurableSet (reordered n e) :=
    (measurable_increasing n).preimage (MeasurableEquiv.piCongrLeft _ e.symm).measurable
  have hsum := measure_iUnion (μ := ν) (reordered_disjoint n) hmeas
  have hle := measure_mono (μ := ν) (subset_univ (⋃ e, reordered n e))
  rw [hsum, tsum_fintype] at hle
  simp_rw [hmass] at hle
  simpa [ν, Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, Measure.pi_univ] using hle

theorem pi_mono {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  apply OuterMeasure.le_pi.mpr ?_ s
  intro t _
  exact (OuterMeasure.pi_pi_le _ t).trans
    (Finset.prod_le_prod' fun i _ => Measure.le_iff'.mp (h i) (t i))

theorem pi_smul {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) :
    Measure.pi (fun i => a i • μ i) = (∏ i, a i) • Measure.pi μ := by
  let (i : ι) : IsFiniteMeasure (a i • μ i) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ha i).lt_top (measure_lt_top _ _)
  apply Measure.pi_eq
  intro t _
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

noncomputable def jordanPart (μ : SignedMeasure ℝ) (b : Bool) : Measure ℝ :=
  if b then μ.toJordanDecomposition.negPart else μ.toJordanDecomposition.posPart

instance (μ : SignedMeasure ℝ) (b : Bool) : IsFiniteMeasure (jordanPart μ b) := by
  cases b <;> unfold jordanPart <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    infer_instance

noncomputable def signedProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → SignedMeasure ℝ) :
    SignedMeasure (ι → ℝ) :=
  ∑ b : ι → Bool, (∏ i, if b i then (-1 : ℝ) else 1) •
    (Measure.pi fun i => jordanPart (μ i) (b i)).toSignedMeasure

theorem signedProduct_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → SignedMeasure ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    signedProduct μ s = ∑ b : ι → Bool, (∏ i, if b i then (-1 : ℝ) else 1) *
      (Measure.pi fun i => jordanPart (μ i) (b i)).real s := by
  let ev : SignedMeasure (ι → ℝ) →+ ℝ :=
    (Pi.evalAddMonoidHom (fun _ : Set (ι → ℝ) => ℝ) s).comp (FunLike.coeAddMonoidHom _ _ _)
  change ev (∑ b : ι → Bool, _) = _
  rw [map_sum]
  simp [ev, Measure.toSignedMeasure_apply_measurable hs]

/-- On measurable rectangles the Jordan expansion is the ordinary product of signed masses. -/
theorem signedProduct_box {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → SignedMeasure ℝ)
    (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    signedProduct μ (Set.univ.pi s) = ∏ i, μ i (s i) := by
  classical
  rw [signedProduct_apply μ (.univ_pi hs)]
  simp_rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
    Fintype.piFinset_univ.symm]
  rw [Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i b =>
    (if b then (-1 : ℝ) else 1) * ((jordanPart (μ i) b) (s i)).toReal)]
  apply Finset.prod_congr rfl
  intro i _
  conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition (μ i)]
  simp [jordanPart, JordanDecomposition.toSignedMeasure,
    Measure.toSignedMeasure_apply_measurable (hs i), measureReal_def, sub_eq_add_neg, add_comm]

def replaceFactor {ι : Type*} [LinearOrder ι] (μ ν : ι → SignedMeasure ℝ) (i j : ι) :
    SignedMeasure ℝ :=
  if j < i then ν j else if j = i then μ j - ν j else μ j

/-- Prove the telescoping identity on generating rectangles and extend it to signed measures. -/
theorem signedProduct_sub {ι : Type*} [Fintype ι] [LinearOrder ι] (μ ν : ι → SignedMeasure ℝ) :
    signedProduct μ - signedProduct ν = ∑ i, signedProduct (replaceFactor μ ν i) := by
  classical
  let C : Set (Set (ι → ℝ)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ => {s : Set ℝ | MeasurableSet s})
  suffices h : ∀ s : ι → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (signedProduct μ - signedProduct ν) (Set.univ.pi s) =
        (∑ i, signedProduct (replaceFactor μ ν i)) (Set.univ.pi s) by
    apply VectorMeasure.ext_of_generateFrom C
    · rintro _ ⟨s, hs, rfl⟩
      exact h s (fun i => hs i (mem_univ _))
    · exact generateFrom_pi.symm
    · exact isPiSystem_pi
    · simpa using h (fun _ => univ) (fun _ => MeasurableSet.univ)
  intro s hs
  let ev : SignedMeasure (ι → ℝ) →+ ℝ :=
    (Pi.evalAddMonoidHom (fun _ : Set (ι → ℝ) => ℝ) (Set.univ.pi s)).comp
      (FunLike.coeAddMonoidHom _ _ _)
  change ev (_ - _) = ev (∑ i, _)
  rw [map_sub, map_sum]
  simp only [ev, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
    FunLike.coeAddMonoidHom_apply, signedProduct_box _ s hs]
  have ht := Finset.prod_sub_ordered (Finset.univ : Finset ι)
    (fun i => μ i (s i)) (fun i => μ i (s i) - ν i (s i))
  simp only [sub_sub_cancel] at ht
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs =>
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun j => j < i),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun j => ¬ j < i)
        (fun j => j = i)]
  have he : (Finset.univ.filter (fun j : ι => ¬ j < i)).filter (· = i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ lt_irrefl i, h⟩⟩
  have hg : (Finset.univ.filter (fun j : ι => ¬ j < i)).filter (· ≠ i) =
      Finset.univ.filter (fun j => i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [lt_iff_le_and_ne, ne_comm]
  rw [he, hg, Finset.prod_singleton]
  simp only [replaceFactor, lt_irrefl, ↓reduceIte, _root_.sub_apply]
  rw [mul_comm ((μ i) (s i) - (ν i) (s i)), mul_assoc]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  · congr 1
    exact Finset.prod_congr rfl fun j hj => by
      have hij := (Finset.mem_filter.mp hj).2
      simp [hij.asymm, hij.ne']

def expanding (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) n

theorem expanding_mono : Monotone expanding := by
  intro m n h
  have hn : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Ioc_subset_Ioc (neg_le_neg hn) hn

theorem expanding_union : ⋃ n, expanding n = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n, lt_of_lt_of_le (neg_lt_neg hn) (neg_abs_le x),
    (le_abs_self x).trans hn.le⟩

theorem signedMeasure_ext_Ioc {μ ν : SignedMeasure ℝ}
    (h : ∀ a b, a ≤ b → μ (Ioc a b) = ν (Ioc a b)) : μ = ν := by
  have hm (n : ℕ) : MeasurableSet (expanding n) := measurableSet_Ioc
  have hmn (n : ℕ) : μ (expanding n) = ν (expanding n) := by
    exact h _ _ ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))
  have hμ := μ.tendsto_vectorMeasure_iUnion_atTop_nat expanding_mono hm
  have hν := ν.tendsto_vectorMeasure_iUnion_atTop_nat expanding_mono hm
  simp_rw [expanding_union] at hμ hν
  simp_rw [hmn] at hμ
  apply VectorMeasure.ext_of_generateFrom {s | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b}
  · rintro s ⟨a, b, hab, rfl⟩
    exact h a b hab
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc_le ℝ]
    congr 1
    ext s
    simp only [mem_ofPred_eq]
    simp_rw [eq_comm (a := s)]
  · exact IsSetSemiring.Ioc.isPiSystem
  · exact tendsto_nhds_unique hμ hν

/-- The variation function gives a Stieltjes measure that dominates the coordinate measure. -/
theorem vectorMeasure_variation_le {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    hf.vectorMeasure.variation univ ≤ eVariationOn f univ := by
  let A := hf.stieltjesFunctionRightLim 0
  have hA (u v : ℝ) (huv : u ≤ v) :
      A.measure (Ioc u v) = eVariationOn f.rightLim (Icc u v) := by
    rw [StieltjesFunction.measure_Ioc]
    change ENNReal.ofReal (variationOnFromTo f.rightLim univ 0 v -
      variationOnFromTo f.rightLim univ 0 u) = _
    rw [← variationOnFromTo.add hf.rightLim.locallyBoundedVariationOn
      (mem_univ (0 : ℝ)) (mem_univ u) (mem_univ v)]
    simp only [add_sub_cancel_left, variationOnFromTo, huv, ↓reduceIte, univ_inter]
    exact ENNReal.ofReal_toReal
      ((eVariationOn.mono _ (subset_univ _)).trans_lt hf.rightLim.lt_top).ne
  let : IsFiniteMeasure A.measure :=
    A.isFiniteMeasure_of_forall_abs_le (fun x =>
      variationOnFromTo.abs_le_eVariationOn hf.rightLim (a := 0) (b := x))
  let content := AddContent.onIoc f.rightLim
  have hcontent : ∀ s ∈ {s | ∃ u v : ℝ, u ≤ v ∧ s = Ioc u v},
      ‖content s‖ₑ ≤ A.measure s := by
    rintro s ⟨u, v, huv, rfl⟩
    rw [show content (Ioc u v) = f.rightLim v - f.rightLim u from
      AddContent.onIoc_apply huv, hA _ _ huv, ← edist_eq_enorm_sub]
    exact eVariationOn.edist_le _ (by simp [huv]) (by simp [huv])
  have hB : Real.measurableSpace = generateFrom {s | ∃ u v : ℝ, u ≤ v ∧ s = Ioc u v} := by
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc_le ℝ]
    congr 1
    ext s
    simp only [mem_ofPred_eq]
    simp_rw [eq_comm (a := s)]
  obtain ⟨m, hm, hdom⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
      IsSetSemiring.Ioc hcontent hB
  have hEq : hf.vectorMeasure = m := by
    apply signedMeasure_ext_Ioc
    intro a b hab
    rw [hf.vectorMeasure_Ioc hab, hm _ ⟨a, b, hab, rfl⟩]
    exact (AddContent.onIoc_apply hab).symm
  rw [hEq]
  refine (VectorMeasure.variation_le_of_forall_enorm_le (fun s _ => hdom s) univ).trans ?_
  conv_lhs => rw [← expanding_union, expanding_mono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hn : (-(n : ℝ)) ≤ n := (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  rw [expanding, hA _ _ hn]
  exact (eVariationOn.mono _ (subset_univ _)).trans (eVariationOn.eVariationOn_rightLim_le isOpen_univ)

theorem jordanPart_le_totalVariation (μ : SignedMeasure ℝ) (b : Bool) :
    jordanPart μ b ≤ μ.totalVariation := by
  cases b
  · exact Measure.le_add_right le_rfl
  · exact Measure.le_add_left le_rfl

theorem real_mass_bound (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s : Set (Fin n → ℝ)} (hs : s ⊆ increasing n) :
    (Measure.pi fun _ : Fin n => ν).real s ≤ (ν.real univ) ^ n / n.factorial := by
  have h : (n.factorial : ℝ≥0∞) * (Measure.pi fun _ : Fin n => ν) s ≤ ν univ ^ n :=
    le_trans (by gcongr)  (factorial_mass_bound n ν)
  have ht := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top ν univ)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at ht
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  simpa only [measureReal_def, mul_comm] using ht

theorem signedProduct_bound (n : ℕ) (μ : Fin n → SignedMeasure ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (a : Fin n → ℝ≥0∞)
    (ha : ∀ i, a i ≠ ∞) (h : ∀ i, (μ i).totalVariation ≤ a i • ν)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) (hsi : s ⊆ increasing n) :
    |signedProduct μ s| ≤
      (2 * ν.real univ) ^ n * (∏ i, (a i).toReal) / n.factorial := by
  rw [signedProduct_apply μ hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (b : Fin n → Bool) :
      |(∏ i, if b i then (-1 : ℝ) else 1) *
        (Measure.pi fun i => jordanPart (μ i) (b i)).real s| ≤
      (∏ i, (a i).toReal) * ((ν.real univ) ^ n / n.factorial) := by
    rw [abs_mul, Finset.abs_prod, abs_of_nonneg measureReal_nonneg]
    have hsign : (∏ i : Fin n, |if b i then (-1 : ℝ) else 1|) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      cases b i <;> norm_num
    rw [hsign, one_mul]
    have hμ := pi_mono (fun i => (jordanPart_le_totalVariation (μ i) (b i)).trans (h i))
    rw [pi_smul _ a ha] at hμ
    refine (ENNReal.toReal_mono ?_ (Measure.le_iff'.mp hμ s)).trans ?_
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => ha i) (measure_ne_top _ _)
    · simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
      exact mul_le_mul_of_nonneg_left (real_mass_bound n ν hsi) (by positivity)
  refine (Finset.sum_le_sum fun b _ => hterm b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  ring

open OMA.S_mo_483957

theorem variation_sub_le {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]
    {f g : α → E} {s : Set α} :
    eVariationOn (fun t => f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
        edist (g (u (i + 1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [sub_eq_add_neg] using
        (edist_add_add_le (f (u (i + 1))) (-g (u (i + 1))) (f (u i)) (-g (u i)))
    _ ≤ eVariationOn f s + eVariationOn g s := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

def subPath {d : ℕ} {T : ℝ} (X Y : Path d T) : Path d T :=
  ⟨X.val - Y.val, ((variation_sub_le (f := X.val) (g := Y.val)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨X.property.lt_top, Y.property.lt_top⟩)).ne⟩

theorem coordinateVariation_bound {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (i : Fin d) :
    (coordinateMeasure hT X i).totalVariation univ ≤ eVariationOn X.val univ := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  let g := X.val ∘ projIcc 0 T hT
  have h1 : eVariationOn g univ ≤ eVariationOn X.val univ :=
    eVariationOn.comp_le_of_monotoneOn X.val (projIcc 0 T hT)
      ((monotone_projIcc hT).monotoneOn Set.univ) (mapsTo_univ _ _)
  have hLip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact PiLp.norm_apply_le (x - y) i
  have h2 : eVariationOn (p ∘ g) univ ≤ eVariationOn g univ := by
    simpa using hLip.lipschitzOnWith.comp_eVariationOn_le (g := g)
      (s := univ) (mapsTo_univ g univ)
  rw [SignedMeasure.totalVariation_eq_variation]
  apply le_trans (vectorMeasure_variation_le (f := p ∘ g) _)
  exact h2.trans h1

theorem coordinateMeasure_Ioc {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (i : Fin d) {a b : ℝ} (hab : a ≤ b) :
    coordinateMeasure hT X i (Ioc a b) =
      (X.val (projIcc 0 T hT b)) i - (X.val (projIcc 0 T hT a)) i := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  let g := p ∘ X.val ∘ projIcc 0 T hT
  have hg : Continuous g :=
    p.continuous.comp (X.val.continuous.comp continuous_projIcc)
  have h (t : ℝ) : g.rightLim t = g t := (hg.continuousAt.continuousWithinAt).rightLim_eq
  unfold coordinateMeasure
  rw [BoundedVariationOn.vectorMeasure_Ioc _ hab]
  change g.rightLim b - g.rightLim a = _
  rw [h, h]
  rfl

theorem coordinateMeasure_sub {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X Y : Path d T) (i : Fin d) :
    coordinateMeasure hT (subPath X Y) i =
      coordinateMeasure hT X i - coordinateMeasure hT Y i := by
  apply signedMeasure_ext_Ioc
  intro a b hab
  simp only [_root_.sub_apply, coordinateMeasure_Ioc _ _ _ hab]
  change
    ((X.val (projIcc 0 T hT b)) i - (Y.val (projIcc 0 T hT b)) i) -
      ((X.val (projIcc 0 T hT a)) i - (Y.val (projIcc 0 T hT a)) i) = _
  abel

def simplex (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ i, t i ∈ Ioc 0 T}

theorem measurable_simplex (n : ℕ) (T : ℝ) : MeasurableSet (simplex n T) := by
  have h : simplex n T = increasing n ∩ univ.pi (fun _ : Fin n => Ioc 0 T) := by
    ext t
    simp [simplex, increasing]
  rw [h]
  exact (measurable_increasing n).inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem signatureCoordinate_succ {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (n : ℕ) (word : Fin (n + 1) → Fin d) :
    signatureCoordinate hT X (n + 1) word =
      signedProduct (fun i => coordinateMeasure hT X (word i)) (simplex (n + 1) T) := by
  rw [signedProduct_apply _ (measurable_simplex _ _)]
  rfl

theorem norm_le_card_mul {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) {A : ℝ}
    (hA : ∀ i, |x i| ≤ A) : ‖x‖ ≤ Fintype.card ι * A := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset ι))
    (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  rw [← EuclideanSpace.real_norm_sq_eq] at h
  have hsum : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    ‖x‖ ≤ ∑ i, |x i| := le_of_sq_le_sq h hsum
    _ ≤ ∑ _i : ι, A := Finset.sum_le_sum fun i _ => hA i
    _ = _ := by simp [nsmul_eq_mul]

theorem measure_smul_le {a : ℝ≥0∞} {μ ν : Measure ℝ} (h : μ ≤ ν) :
    a • μ ≤ a • ν := by
  apply Measure.le_iff'.mpr
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

/-- Include a normalized copy of each difference measure so the total mass stays uniformly bounded. -/
theorem commonControl {d : ℕ} (u v w : Fin d → Measure ℝ) {m c : ℝ≥0∞}
    (hm : m ≠ ∞) (hc : c ≠ ∞) (hu : ∀ i, u i univ ≤ m)
    (hv : ∀ i, v i univ ≤ m) (hw : ∀ i, w i univ ≤ c) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      ν univ ≤ d * (m + m + 1) ∧
      (∀ i, u i ≤ ν) ∧ (∀ i, v i ≤ ν) ∧ (∀ i, w i ≤ c • ν) := by
  let q : ℝ≥0∞ := if c = 0 then 1 else c
  have hq : q ≠ 0 := by by_cases h : c = 0 <;> simp [q, h]
  have hqt : q ≠ ∞ := by by_cases h : c = 0 <;> simp [q, h, hc]
  have hqc : c ≤ q := by by_cases h : c = 0 <;> simp [q, h]
  let f (i : Fin d) : Measure ℝ := u i + v i + q⁻¹ • w i
  let ν := Measure.sum f
  have hbound : ν univ ≤ d * (m + m + 1) := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    calc
      ∑ i, f i univ ≤ ∑ _i : Fin d, (m + m + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [f, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        refine add_le_add (add_le_add (hu i) (hv i)) ?_
        calc
          q⁻¹ * w i univ ≤ q⁻¹ * q := by gcongr; exact (hw i).trans hqc
          _ = 1 := ENNReal.inv_mul_cancel hq hqt
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have ht : d * (m + m + 1) ≠ ∞ := by finiteness
  refine ⟨ν, ⟨hbound.trans_lt ht.lt_top⟩, hbound, ?_, ?_, ?_⟩
  · intro i
    exact (Measure.le_add_right (Measure.le_add_right le_rfl)).trans (Measure.le_sum f i)
  · intro i
    exact (Measure.le_add_right (Measure.le_add_left le_rfl)).trans (Measure.le_sum f i)
  · intro i
    have hqf : q⁻¹ • w i ≤ ν := (Measure.le_add_left le_rfl).trans (Measure.le_sum f i)
    by_cases hcz : c = 0
    · have hz : w i = 0 := by simpa [hcz] using hw i
      simp [hz, hcz]
    · apply le_trans _ (measure_smul_le (a := c) hqf)
      rw [smul_smul, show q = c from if_neg hcz, ENNReal.mul_inv_cancel hcz hc, one_smul]

theorem coordinate_bound {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {B : ℝ} (hB : ν.real univ ≤ B)
    (hX : ∀ i, (coordinateMeasure hT X i).totalVariation ≤ ν)
    (n : ℕ) (word : Fin n → Fin d) :
    |signatureCoordinate hT X n word| ≤ (4 * B) ^ n / n.factorial := by
  cases n with
  | zero => simp [signatureCoordinate]
  | succ n =>
    rw [signatureCoordinate_succ]
    have h := signedProduct_bound (n + 1)
      (fun i => coordinateMeasure hT X (word i)) ν (fun _ => 1)
      (fun _ => ENNReal.one_ne_top) (fun i => by simpa using hX (word i))
      (measurable_simplex _ T) (fun _ ht => ht.1)
    simp only [ENNReal.toReal_one, Finset.prod_const_one, mul_one] at h
    apply h.trans
    gcongr
    have hB₀ := measureReal_nonneg (μ := ν) (s := univ)
    linarith

theorem coordinate_diff_bound {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X Y : Path d T) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {B : ℝ} (hB : ν.real univ ≤ B) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hX : ∀ i, (coordinateMeasure hT X i).totalVariation ≤ ν)
    (hY : ∀ i, (coordinateMeasure hT Y i).totalVariation ≤ ν)
    (hZ : ∀ i, (coordinateMeasure hT (subPath X Y) i).totalVariation ≤ c • ν)
    (n : ℕ) (word : Fin n → Fin d) :
    |signatureCoordinate hT X n word - signatureCoordinate hT Y n word| ≤
      c.toReal * (4 * B) ^ n / n.factorial := by
  cases n with
  | zero => simp [signatureCoordinate, ENNReal.toReal_nonneg]
  | succ n =>
    rw [signatureCoordinate_succ, signatureCoordinate_succ]
    let k := n + 1
    let μ i := coordinateMeasure hT X (word i)
    let η i := coordinateMeasure hT Y (word i)
    let s := simplex k T
    let ev : SignedMeasure (Fin k → ℝ) →+ ℝ :=
      (Pi.evalAddMonoidHom (fun _ : Set (Fin k → ℝ) => ℝ) s).comp
        (FunLike.coeAddMonoidHom _ _ _)
    change |ev (signedProduct μ) - ev (signedProduct η)| ≤ _
    rw [← map_sub, signedProduct_sub, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (i : Fin k) :
        |ev (signedProduct (replaceFactor μ η i))| ≤
          (2 * ν.real univ) ^ k * c.toReal / k.factorial := by
      let a (j : Fin k) : ℝ≥0∞ := if j = i then c else 1
      have ha (j : Fin k) : a j ≠ ∞ := by
        by_cases hij : j = i <;> simp [a, hij, hc]
      have ht (j : Fin k) : (replaceFactor μ η i j).totalVariation ≤ a j • ν := by
        rcases lt_trichotomy j i with hij | rfl | hij
        · simpa [replaceFactor, hij, hij.ne, μ, η, a] using hY (word j)
        · simpa [replaceFactor, μ, η, a, ← coordinateMeasure_sub] using hZ (word j)
        · simpa [replaceFactor, hij.asymm, hij.ne', μ, η, a] using hX (word j)
      have hp : (∏ j, (a j).toReal) = c.toReal := by
        simp [a, apply_ite ENNReal.toReal, Finset.prod_ite_eq']
      have hb := signedProduct_bound k (replaceFactor μ η i) ν a ha ht
        (measurable_simplex _ T) (fun _ ht => ht.1)
      rw [hp] at hb
      exact hb
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (k : ℝ) * ((2 * ν.real univ) ^ k * c.toReal / k.factorial) ≤
      c.toReal * (4 * B) ^ k / k.factorial
    have hk : (k : ℝ) ≤ 2 ^ k := by
      exact_mod_cast (Nat.lt_pow_self (n := k) (by decide : 1 < (2 : ℕ))).le
    have hB₀ := measureReal_nonneg (μ := ν) (s := univ)
    calc
      _ ≤ (2 : ℝ) ^ k * ((2 * B) ^ k * c.toReal / k.factorial) := by gcongr
      _ = _ := by
        conv_rhs => rw [show (4 : ℝ) * B = 2 * (2 * B) by ring, mul_pow]
        ring

noncomputable def majorant (q : ℝ) (n : ℕ) : ℝ := q ^ n / n.factorial

theorem majorant_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ majorant q n := by
  unfold majorant
  positivity

/-- Factorial decay gives a summable majorant and therefore a square-summable one. -/
theorem mem_majorant {q : ℝ} (hq : 0 ≤ q) :
    Memℓp (E := fun _ : ℕ => ℝ) (majorant q) 2 := by
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  apply memℓp_gen
  have hs : Summable (majorant q) := Real.summable_pow_div_factorial q
  apply hs.congr
  intro n
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (majorant_nonneg hq n)]

theorem full_signature :
    ∀ (d : ℕ) (T : ℝ) (hT : 0 ≤ T) (M : ℝ), 0 < M → ∃ C : ℝ,
      ∀ X Y : Path d T, variation X.val ≤ M → variation Y.val ≤ M →
        ∃ (hX : Memℓp (signature hT X) 2) (hY : Memℓp (signature hT Y) 2),
          ‖(⟨signature hT X, hX⟩ : SignatureHilbert d) -
            (⟨signature hT Y, hY⟩ : SignatureHilbert d)‖ ≤
              C * variation (fun t => X.val t - Y.val t) := by
  intro d T hT M hM
  let B : ℝ := d * (M + M + 1)
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  let q : ℝ := (d : ℝ) * (4 * B)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let A : lp (fun _ : ℕ => ℝ) 2 := ⟨majorant q, mem_majorant hq⟩
  refine ⟨‖A‖, ?_⟩
  intro X Y hXM hYM
  let Z := subPath X Y
  let c := eVariationOn Z.val univ
  let m := ENNReal.ofReal M
  have hc : c ≠ ∞ := Z.property
  have hm : m ≠ ∞ := ENNReal.ofReal_ne_top
  have hmass (U : Path d T) (hU : variation U.val ≤ M) (i : Fin d) :
      (coordinateMeasure hT U i).totalVariation univ ≤ m := by
    apply (coordinateVariation_bound hT U i).trans
    rw [← ENNReal.ofReal_toReal U.property]
    exact ENNReal.ofReal_le_ofReal hU
  obtain ⟨ν, hν, hνbound, hX, hY, hZ⟩ := commonControl
    (fun i => (coordinateMeasure hT X i).totalVariation)
    (fun i => (coordinateMeasure hT Y i).totalVariation)
    (fun i => (coordinateMeasure hT Z i).totalVariation)
    hm hc (hmass X hXM) (hmass Y hYM) (coordinateVariation_bound hT Z)
  have hB : ν.real univ ≤ B := by
    have ht : (d : ℝ≥0∞) * (m + m + 1) ≠ ∞ := by finiteness
    have h := ENNReal.toReal_mono ht hνbound
    have hmm : m + m ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hm, hm⟩
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add hmm ENNReal.one_ne_top,
      ENNReal.toReal_add hm hm, ENNReal.toReal_one, ENNReal.toReal_ofReal hM.le] at h
  have hmem (U : Path d T) (hU : ∀ i, (coordinateMeasure hT U i).totalVariation ≤ ν) :
      Memℓp (signature hT U) 2 := by
    apply (mem_majorant hq).mono
    intro n
    have h := norm_le_card_mul (signature hT U n) (coordinate_bound hT U ν hB hU n)
    calc
      _ ≤ _ := h
      _ = _ := by
        simp [q, majorant, mul_pow, mul_div_assoc]
  let SX : SignatureHilbert d := ⟨signature hT X, hmem X hX⟩
  let SY : SignatureHilbert d := ⟨signature hT Y, hmem Y hY⟩
  refine ⟨SX.property, SY.property, ?_⟩
  change ‖SX - SY‖ ≤ ‖A‖ * c.toReal
  calc
    _ ≤ ‖c.toReal • A‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      have h := norm_le_card_mul (signature hT X n - signature hT Y n)
        (coordinate_diff_bound hT X Y ν hB hc hX hY hZ n)
      have hnonneg := majorant_nonneg hq n
      rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Real.norm_eq_abs,
        smul_eq_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hnonneg)]
      change ‖signature hT X n - signature hT Y n‖ ≤ c.toReal * majorant q n
      refine h.trans_eq ?_
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, q, majorant, mul_pow]
      ring
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]

end OMA.X_mo_483957

theorem OMA.solution : type_of% @OMA.S_mo_483957.main := by
  exact OMA.X_mo_483957.full_signature
