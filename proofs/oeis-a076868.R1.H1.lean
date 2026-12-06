import OMAReductions.R_oeis_a076868_R1
import Mathlib

/-!
Spherical `0`- and `1`-designs on `S^2 ⊂ ℝ^3` (`OMA.R_oeis_a076868_R1.H1`):
- `a(0) = 1`: every degree-`0` polynomial is constant, so any singleton `{e₀}` is a `0`-design,
  whereas `∅` fails on `f = 1` because `σ(S^2) > 0`.
- `a(1) = 2`: antipodal inversion `x ↦ -x` preserves `σ`, so every odd function on `S^2`
  integrates to `0`. Hence `{e₀, -e₀}` is a `1`-design, while any singleton `{x₀}` fails on
  the linear functional `∑ i, x₀ i * X i`.
-/

open OMA.S_oeis_a076868 MeasureTheory
open scoped Pointwise

section Helpers

private noncomputable def e0 : S2 :=
  ⟨WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp⟩

private noncomputable def negS2 (x : S2) : S2 :=
  ⟨-x.1, mem_sphere_zero_iff_norm.mpr (by simpa [norm_neg] using mem_sphere_zero_iff_norm.mp x.2)⟩

private lemma e0_ne_neg_e0 : e0 ≠ negS2 e0 := by
  intro h
  have hc := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 0) h
  simp only [e0, negS2, PiLp.neg_apply] at hc
  norm_num at hc

private noncomputable def negEquiv : S2 ≃ᵐ S2 where
  toFun := negS2
  invFun := negS2
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  measurable_toFun := (Continuous.subtype_mk continuous_subtype_val.neg _).measurable
  measurable_invFun := (Continuous.subtype_mk continuous_subtype_val.neg _).measurable

private lemma negEquiv_measurePreserving : MeasurePreserving negEquiv σ σ := by
  refine ⟨negEquiv.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply negEquiv.measurable hs,
    Measure.toSphere_apply' _ (hs.preimage negEquiv.measurable), Measure.toSphere_apply' _ hs]
  have himg : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (negEquiv ⁻¹' s)) =
      (-1 : ℝ) • (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [← Set.image2_smul, ← Set.image_smul, ← Set.image2_smul]
    ext y
    simp only [Set.mem_image2, Set.mem_image, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r • (negS2 x).1, ⟨r, hr, (negS2 x).1, ⟨negS2 x, hx, rfl⟩, rfl⟩, ?_⟩
      simp [negS2, smul_neg]
    · rintro ⟨w, ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨r, hr, (negS2 x).1, ⟨negS2 x, ?_, rfl⟩, ?_⟩
      · have hneg : negEquiv (negS2 x) = x := Subtype.ext (neg_neg x.1)
        rw [hneg]
        exact hx
      · simp [negS2, smul_neg]
  rw [himg, Measure.addHaar_smul]
  simp [abs_pow]

private lemma σ_univ_pos : 0 < (σ Set.univ).toReal := by
  have hne : σ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  exact ENNReal.toReal_pos hne (measure_ne_top σ Set.univ)

private lemma continuous_ev (f : MvPolynomial (Fin 3) ℝ) : Continuous (ev f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : ev (MvPolynomial.C a) = fun _ => a := by ext x; simp [ev]
    rw [this]
    exact continuous_const
  | add p q hp hq =>
    have : ev (p + q) = fun x => ev p x + ev q x := by ext x; simp [ev]
    rw [this]
    exact hp.add hq
  | mul_X p i hp =>
    have : ev (p * MvPolynomial.X i) = fun x => ev p x * (x : EuclideanSpace ℝ (Fin 3)) i := by
      ext x; simp [ev]
    rw [this]
    exact hp.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) i).comp continuous_subtype_val)

private lemma integrable_ev (f : MvPolynomial (Fin 3) ℝ) : Integrable (ev f) σ := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hc : HasCompactSupport (ev f) :=
    HasCompactSupport.intro isCompact_univ fun _ hx => False.elim (hx (Set.mem_univ _))
  exact (continuous_ev f).integrable_of_hasCompactSupport hc

private lemma integral_odd_eq_zero {g : S2 → ℝ} (_hg : Integrable g σ)
    (hodd : ∀ x, g (negS2 x) = -g x) : ∫ x, g x ∂σ = 0 := by
  have h1 : ∫ x, g (negEquiv x) ∂σ = ∫ x, g x ∂σ :=
    negEquiv_measurePreserving.integral_comp' g
  have h2 : ∫ x, g (negEquiv x) ∂σ = -∫ x, g x ∂σ := by
    calc ∫ x, g (negEquiv x) ∂σ
        = ∫ x, -g x ∂σ := integral_congr_ae (ae_of_all _ hodd)
      _ = -∫ x, g x ∂σ := integral_neg g
  linarith

private lemma ev_neg_add_self {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 1) (x : S2) :
    ev f (negS2 x) + ev f x = 2 * f.coeff 0 := by
  have hsum : ∀ y : S2, ev f y =
      ∑ m ∈ f.support,
        (MvPolynomial.monomial m (f.coeff m)).eval (fun i => (y : EuclideanSpace ℝ (Fin 3)) i) := by
    intro y
    rw [ev]
    conv_lhs => rhs; rw [MvPolynomial.as_sum f]
    exact map_sum _ _ _
  rw [hsum (negS2 x), hsum x, ← Finset.sum_add_distrib]
  have hzero :
      (MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (f.coeff 0)).eval
          (fun i => ((negS2 x : EuclideanSpace ℝ (Fin 3)) i)) +
        (MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (f.coeff 0)).eval
          (fun i => ((x : EuclideanSpace ℝ (Fin 3)) i)) = 2 * f.coeff 0 := by
    simp
    ring
  have hrest : ∀ m ∈ f.support, m ≠ 0 →
      (MvPolynomial.monomial m (f.coeff m)).eval
          (fun i => ((negS2 x : EuclideanSpace ℝ (Fin 3)) i)) +
        (MvPolynomial.monomial m (f.coeff m)).eval
          (fun i => ((x : EuclideanSpace ℝ (Fin 3)) i)) = 0 := by
    intro m hm hm0
    have hdeg_le : m.sum (fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hf
    have hdeg_pos : 0 < m.sum (fun _ e => e) := by
      have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
      exact Finset.sum_pos (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hne
    have hdeg1 : ∑ i : Fin 3, m i = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg_le hdeg_pos
      omega
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      negS2, PiLp.neg_apply]
    have hprod : ∏ i : Fin 3, (-((x : EuclideanSpace ℝ (Fin 3)) i)) ^ m i =
        -(∏ i : Fin 3, ((x : EuclideanSpace ℝ (Fin 3)) i) ^ m i) := by
      have h1 : ∀ i : Fin 3, (-((x : EuclideanSpace ℝ (Fin 3)) i)) ^ m i =
          (-1 : ℝ) ^ m i * ((x : EuclideanSpace ℝ (Fin 3)) i) ^ m i := by
        intro i; rw [neg_eq_neg_one_mul, mul_pow]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg1, pow_one, neg_one_mul]
    rw [hprod]
    ring
  by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single_of_mem 0 h0 hrest]
    exact hzero
  · have hc0 : f.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
    rw [Finset.sum_eq_zero (fun m hm => hrest m hm (fun heq => h0 (heq ▸ hm))), hc0, mul_zero]

private lemma design_nonempty {t : ℕ} {X : Finset S2} (hX : IsDesign t X) : 1 ≤ X.card := by
  by_contra hlt
  have hcard : X.card = 0 := by omega
  have h1 := hX (1 : MvPolynomial (Fin 3) ℝ) (by simp)
  have hσ_ne : (σ Set.univ).toReal ≠ 0 := σ_univ_pos.ne'
  have hev1 : (fun x : S2 => ev 1 x) = fun _ => (1 : ℝ) := by ext x; simp [ev]
  rw [hcard, hev1] at h1
  simp only [Nat.cast_zero, inv_zero, zero_mul, integral_const, smul_eq_mul, mul_one,
    Measure.real_def] at h1
  rw [inv_mul_cancel₀ hσ_ne] at h1
  norm_num at h1

end Helpers

theorem OMA.solution : OMA.R_oeis_a076868_R1.H1 := by
  have hσ_ne : (σ Set.univ).toReal ≠ 0 := σ_univ_pos.ne'
  refine ⟨⟨?_, fun X hX => design_nonempty hX⟩, ⟨?_, ?_⟩⟩
  · refine ⟨{e0}, Finset.card_singleton e0, fun f hf => ?_⟩
    have hf0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hf
    have hc : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0
    rw [hc]
    have hevc : (fun x : S2 => ev (MvPolynomial.C (f.coeff 0)) x) = fun _ => f.coeff 0 := by
      ext x; simp [ev]
    rw [hevc, Finset.card_singleton, Finset.sum_singleton, integral_const, smul_eq_mul,
      Measure.real_def]
    simp only [Nat.cast_one, inv_one, one_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hσ_ne, one_mul]
  · refine ⟨{e0, negS2 e0}, Finset.card_pair e0_ne_neg_e0, fun f hf => ?_⟩
    have hlhs : ({e0, negS2 e0} : Finset S2).card = 2 := Finset.card_pair e0_ne_neg_e0
    have hsum_pair : ∑ x ∈ ({e0, negS2 e0} : Finset S2), ev f x = 2 * f.coeff 0 := by
      rw [Finset.sum_pair e0_ne_neg_e0, add_comm]
      exact ev_neg_add_self hf e0
    have hint_diff : ∫ x, (ev f x - f.coeff 0) ∂σ = 0 := by
      refine integral_odd_eq_zero ((integrable_ev f).sub (integrable_const _)) (fun x => ?_)
      have h := ev_neg_add_self hf x
      linarith
    have hint_eq : ∫ x, ev f x ∂σ = (σ Set.univ).toReal * f.coeff 0 := by
      have hi : ∫ x, (ev f x - f.coeff 0) ∂σ = (∫ x, ev f x ∂σ) - ∫ _x, f.coeff 0 ∂σ :=
        integral_sub (integrable_ev f) (integrable_const _)
      rw [hint_diff, integral_const, smul_eq_mul, Measure.real_def] at hi
      linarith
    rw [hlhs, hsum_pair, hint_eq]
    push_cast
    rw [← mul_assoc (2 : ℝ)⁻¹, inv_mul_cancel₀ (by norm_num), one_mul]
    rw [← mul_assoc (σ Set.univ).toReal⁻¹, inv_mul_cancel₀ hσ_ne, one_mul]
  · intro X hX
    by_contra hlt
    have hge1 : 1 ≤ X.card := design_nonempty hX
    have hcard1 : X.card = 1 := by omega
    obtain ⟨x0, rfl⟩ := Finset.card_eq_one.mp hcard1
    let f : MvPolynomial (Fin 3) ℝ :=
      ∑ i : Fin 3, MvPolynomial.C ((x0 : EuclideanSpace ℝ (Fin 3)) i) * MvPolynomial.X i
    have hdeg : f.totalDegree ≤ 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    have hev_lin : ∀ x : S2,
        ev f x = ∑ i : Fin 3, (x0 : EuclideanSpace ℝ (Fin 3)) i * (x : EuclideanSpace ℝ (Fin 3)) i := by
      intro x
      simp [f, ev]
    have hx0_eval : ev f x0 = 1 := by
      rw [hev_lin x0]
      have hsq : ∑ i : Fin 3, (x0 : EuclideanSpace ℝ (Fin 3)) i * (x0 : EuclideanSpace ℝ (Fin 3)) i =
          ‖(x0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hnorm : ‖(x0 : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp x0.2
      rw [hsq, hnorm, one_pow]
    have hint0 : ∫ x, ev f x ∂σ = 0 := by
      refine integral_odd_eq_zero (integrable_ev f) (fun x => ?_)
      rw [hev_lin (negS2 x), hev_lin x, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [negS2, mul_neg]
    have hdesign := hX f hdeg
    rw [Finset.card_singleton, Finset.sum_singleton, hx0_eval, hint0] at hdesign
    norm_num at hdesign
