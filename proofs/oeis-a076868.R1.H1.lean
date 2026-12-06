import OMAReductions.R_oeis_a076868_R1

-- Step oeis-a076868.R1.H1: hypothesis H1 of reduction oeis-a076868.R1
-- Credit: @Greenwoodyy

/-! The trivial terms a(0) = 1, a(1) = 2 of A076868 (spherical designs on S^2). One point is a
0-design and the empty set is no design (test f = 1). An antipodal pair {p, -p} is a 1-design: the
surface measure is invariant under x ↦ -x (negation preserves volume), so odd monomials integrate
to 0. A single point q is no 1-design: some coordinate q_i ≠ 0, but x_i integrates to 0. -/

namespace WBDesign

open MeasureTheory OMA.S_oeis_a076868 MvPolynomial
open scoped Pointwise

noncomputable def negS (x : S2) : S2 := ⟨-(x : EuclideanSpace ℝ (Fin 3)), by
  have h := x.2
  simp only [Metric.mem_sphere, dist_zero_right, norm_neg] at h ⊢
  exact h⟩

lemma negS_val (x : S2) : ((negS x : S2) : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3)) := rfl

lemma negS_negS (x : S2) : negS (negS x) = x := Subtype.ext (neg_neg _)

lemma continuous_negS : Continuous negS := Continuous.subtype_mk (continuous_subtype_val.neg) _

lemma measurable_negS : Measurable negS := continuous_negS.measurable

lemma map_negS : σ.map negS = σ := by
  ext s hs
  rw [Measure.map_apply measurable_negS hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (measurable_negS hs)]
  congr 1
  have key : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (negS ⁻¹' s)) =
      -(Set.Ioo (0:ℝ) 1 • ((Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨negS x, hx, rfl⟩, by simp [negS_val]⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨r, hr, _, ⟨negS x, ?_, rfl⟩, ?_⟩
      · rwa [negS_negS]
      · rw [negS_val, smul_neg, hy, neg_neg]
  rw [key]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) volume :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).measurePreserving
  exact hmp.measure_preimage_equiv _

lemma continuous_ev (f : MvPolynomial (Fin 3) ℝ) : Continuous (ev f) := by
  unfold ev
  exact (MvPolynomial.continuous_eval f).comp
    (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

lemma integrable_ev (f : MvPolynomial (Fin 3) ℝ) : Integrable (ev f) σ := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (continuous_ev f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_negS (g : S2 → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂σ = ∫ x, g (negS x) ∂σ := by
  conv_lhs => rw [← map_negS]
  rw [integral_map measurable_negS.aemeasurable hg.aestronglyMeasurable]

/-- The monomial function `x ↦ ∏ x_i ^ d_i`. -/
noncomputable def mono (d : Fin 3 →₀ ℕ) (x : S2) : ℝ :=
  ∏ i, ((x : EuclideanSpace ℝ (Fin 3)) i) ^ d i

lemma ev_eq (f : MvPolynomial (Fin 3) ℝ) (x : S2) :
    ev f x = ∑ d ∈ f.support, f.coeff d * mono d x := by
  unfold ev mono
  rw [eval_eq']

lemma continuous_mono (d : Fin 3 →₀ ℕ) : Continuous (mono d) := by
  unfold mono
  exact continuous_finsetProd _ fun i _ =>
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow _

lemma mono_negS (d : Fin 3 →₀ ℕ) (x : S2) :
    mono d (negS x) = (-1) ^ (∑ i, d i) * mono d x := by
  unfold mono
  rw [negS_val, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [show ((-(x : EuclideanSpace ℝ (Fin 3))) i) = -((x : EuclideanSpace ℝ (Fin 3)) i) from rfl,
    neg_pow]

lemma degree_sum (d : Fin 3 →₀ ℕ) : (d.sum fun _ e => e) = ∑ i, d i := by
  rw [Finsupp.sum_fintype]
  intro i; rfl

lemma mono_zero_deg (d : Fin 3 →₀ ℕ) (h : ∑ i, d i = 0) (x : S2) : mono d x = 1 := by
  unfold mono
  apply Finset.prod_eq_one
  intro i _
  have : d i = 0 := by
    have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)
    exact this
  rw [this, pow_zero]

lemma integral_mono_odd (d : Fin 3 →₀ ℕ) (h : ∑ i, d i = 1) : ∫ x, mono d x ∂σ = 0 := by
  have h1 := integral_negS (mono d) (continuous_mono d)
  simp only [mono_negS, h, pow_one, neg_one_mul, integral_neg] at h1
  linarith

lemma total_pos : 0 < (σ Set.univ).toReal := by
  apply ENNReal.toReal_pos
  · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  · exact measure_ne_top _ _

lemma p_ne_negS (p : S2) : p ≠ negS p := by
  intro h
  have h2 : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h3 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hp := p.2
  simp only [Metric.mem_sphere, dist_zero_right, h3, norm_zero] at hp
  norm_num at hp

/-- A centrally symmetric pair `{p, -p}` averages every polynomial of degree ≤ 1 correctly. -/
lemma pair_design (p : S2) (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) :
    ((({p, negS p} : Finset S2).card : ℝ))⁻¹ * ∑ x ∈ ({p, negS p} : Finset S2), ev f x =
      (σ Set.univ).toReal⁻¹ * ∫ x, ev f x ∂σ := by
  have hne := p_ne_negS p
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  have hint : ∫ x, ev f x ∂σ = ∑ d ∈ f.support, f.coeff d * ∫ x, mono d x ∂σ := by
    simp_rw [ev_eq]
    rw [integral_finsetSum]
    · congr 1; ext d; rw [integral_const_mul]
    · intro d _
      exact ((continuous_mono d).integrable_of_hasCompactSupport
        (by have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
            exact HasCompactSupport.of_compactSpace _)).const_mul _
  rw [hint, ev_eq, ev_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i ≤ 1 := by
    have := le_totalDegree hd
    rw [degree_sum] at this
    omega
  have hT := total_pos
  rcases Nat.lt_or_ge (∑ i, d i) 1 with h0 | h1
  · have h0' : ∑ i, d i = 0 := by omega
    simp only [mono_zero_deg d h0', integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def]
    field_simp
    ring
  · have h1' : ∑ i, d i = 1 := by omega
    rw [integral_mono_odd d h1', mono_negS, h1']
    ring

lemma exists_point : ∃ p : S2, (p : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := by
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
  simp

theorem H1_proof : ((∃ X : Finset S2, X.card = 1 ∧ IsDesign 0 X) ∧
      ∀ X : Finset S2, IsDesign 0 X → 1 ≤ X.card) ∧
    ((∃ X : Finset S2, X.card = 2 ∧ IsDesign 1 X) ∧
      ∀ X : Finset S2, IsDesign 1 X → 2 ≤ X.card) := by
  obtain ⟨p, -⟩ := exists_point
  have hT := total_pos
  -- the empty set is never a design (test with the constant 1)
  have nonempty : ∀ t (X : Finset S2), IsDesign t X → 1 ≤ X.card := by
    intro t X hX
    by_contra hc
    have h0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
    have := hX 1 (by simp)
    subst h0
    simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero] at this
    have hev : ∀ x, ev 1 x = 1 := fun x => by simp [ev]
    simp only [hev, integral_const, smul_eq_mul, mul_one, measureReal_def] at this
    field_simp at this
    norm_num at this
  refine ⟨⟨⟨{p}, Finset.card_singleton p, ?_⟩, nonempty 0⟩, ⟨⟨{p, negS p}, ?_, ?_⟩, ?_⟩⟩
  · intro f hf
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    have hev : ∀ x, ev (C c) x = c := fun x => by simp [ev]
    simp only [hev, Finset.card_singleton, Finset.sum_singleton, integral_const, smul_eq_mul,
      measureReal_def, Nat.cast_one, inv_one, one_mul]
    field_simp
  · exact Finset.card_pair (p_ne_negS p)
  · intro f hf
    exact pair_design p f hf
  · intro X hX
    have h1 := nonempty 1 X hX
    by_contra hc
    obtain ⟨q, rfl⟩ : ∃ q, X = {q} := Finset.card_eq_one.mp (by omega)
    have hq : (q : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0
      have := q.2
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at this
      norm_num at this
    obtain ⟨i, hi⟩ : ∃ i, (q : EuclideanSpace ℝ (Fin 3)) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq (PiLp.ext hall)
    have := hX (X i) (by simp [totalDegree_X])
    have hm : ev (X i) = mono (Finsupp.single i 1) := by
      ext x; simp [ev, mono, Finsupp.single_apply]
    rw [hm, integral_mono_odd _ (by simp)] at this
    simp [mono, Finsupp.single_apply] at this
    exact hi this

end WBDesign

theorem OMA.solution : OMA.R_oeis_a076868_R1.H1 := WBDesign.H1_proof
