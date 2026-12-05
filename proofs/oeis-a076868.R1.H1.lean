import OMAReductions.R_oeis_a076868_R1
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open OMA.S_oeis_a076868 MeasureTheory
open scoped Pointwise

namespace A076

lemma sum_ev (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v f + MvPolynomial.eval (fun i => -v i) f
      = 2 * MvPolynomial.eval (fun _ => (0 : ℝ)) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdeg : ∑ i, d i ≤ 1 := by
    have h := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype] at h
    · exact h.trans hf
    · intro _
      rfl
  have hneg : ∏ i, (-v i) ^ d i = (-1) ^ (∑ i, d i) * ∏ i, v i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => neg_pow _ _)
  rw [hneg]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h | h
  · have h0 : ∀ i, d i = 0 := fun i =>
      Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    simp [h0]
    ring
  · have hz : ∏ i, (0 : ℝ) ^ d i = 0 := by
      have : ∃ i, d i ≠ 0 := by
        by_contra hc
        have : ∑ i, d i = 0 := Finset.sum_eq_zero (fun i _ => by
          by_contra h0
          exact hc ⟨i, h0⟩)
        omega
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [h, hz]
    ring

noncomputable def c (f : MvPolynomial (Fin 3) ℝ) : ℝ := MvPolynomial.eval (fun _ => (0 : ℝ)) f

lemma ev_add (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) (x : S2) :
    ev f x + ev f (-x) = 2 * c f :=
  sum_ev f hf (fun i => (x : EuclideanSpace ℝ (Fin 3)) i)

lemma neg_pres : MeasurePreserving (fun x : S2 => -x) σ σ := by
  have hm : Measurable (fun x : S2 => -x) := continuous_neg.measurable
  refine ⟨hm, Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply hm hs]
  unfold σ
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  have e : (Subtype.val '' ((fun x : S2 => -x) ⁻¹' s) : Set (EuclideanSpace ℝ (Fin 3)))
      = -(Subtype.val '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, rfl⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨-x, by rwa [neg_neg], ?_⟩
      show -(x : EuclideanSpace ℝ (Fin 3)) = y
      rw [h, neg_neg]
  rw [e, Set.smul_neg, Measure.measure_neg]

lemma ev_cont (f : MvPolynomial (Fin 3) ℝ) : Continuous (ev f) := by
  unfold ev
  refine (MvPolynomial.continuous_eval f).comp ?_
  refine continuous_pi (fun i => ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val

lemma integral_ev (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) :
    ∫ x, ev f x ∂σ = c f * (σ Set.univ).toReal := by
  have hi : Integrable (ev f) σ :=
    (ev_cont f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => ev f (-x)) σ :=
    ((ev_cont f).comp continuous_neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ x, ev f (-x) ∂σ = ∫ x, ev f x ∂σ :=
    neg_pres.integral_comp (Homeomorph.neg S2).measurableEmbedding (ev f)
  have h2 : ∫ x, (ev f x + ev f (-x)) ∂σ = ∫ _x : S2, 2 * c f ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => ev_add f hf x))
  rw [integral_add hi hi2, h1, integral_const, smul_eq_mul, measureReal_def] at h2
  linarith

lemma sigma_ne : (σ Set.univ).toReal ≠ 0 := by
  have h : σ Set.univ ≠ 0 := by
    unfold σ
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  have h2 : σ Set.univ ≠ ⊤ := by
    unfold σ
    exact measure_ne_top _ _
  exact (ENNReal.toReal_pos h h2).ne'

lemma rhs (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) :
    (σ Set.univ).toReal⁻¹ * ∫ x, ev f x ∂σ = c f := by
  rw [integral_ev f hf, mul_comm (c f), inv_mul_cancel_left₀ sigma_ne]

lemma nonempty_of_design (t : ℕ) (X : Finset S2) (h : IsDesign t X) : X.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have h1 := h 1 (by simp)
  rw [rhs 1 (by simp)] at h1
  simp [c] at h1

noncomputable def p0 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

lemma ne_neg (p : S2) : p ≠ -p := by
  intro h
  have h1 : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h2 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h1]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have h3 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

end A076

theorem OMA.solution : OMA.R_oeis_a076868_R1.H1 := by
  classical
  refine ⟨⟨⟨{A076.p0}, Finset.card_singleton _, ?_⟩, ?_⟩, ⟨{A076.p0, -A076.p0}, ?_, ?_⟩, ?_⟩
  · intro f hf
    have hf1 : f.totalDegree ≤ 1 := hf.trans zero_le_one
    rw [A076.rhs f hf1, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
    have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hf)
    unfold ev A076.c
    rw [h0]
    simp
  · intro X hX
    exact (A076.nonempty_of_design 0 X hX).card_pos
  · exact Finset.card_pair (A076.ne_neg _)
  · intro f hf
    rw [A076.rhs f hf, Finset.card_pair (A076.ne_neg _), Finset.sum_pair (A076.ne_neg _),
      A076.ev_add f hf]
    push_cast
    ring
  · intro X hX
    have h1 := (A076.nonempty_of_design 1 X hX).card_pos
    by_contra hc
    have h2 : X.card = 1 := by omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h2
    have : ∃ i : Fin 3, (p : EuclideanSpace ℝ (Fin 3)) i ≠ 0 := by
      by_contra h
      have h0 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
        ext i
        by_contra hi
        exact h ⟨i, hi⟩
      have h3 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
      rw [h0, norm_zero] at h3
      exact zero_ne_one h3
    obtain ⟨i, hi⟩ := this
    have hd : (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    have h := hX (MvPolynomial.X i) hd
    rw [A076.rhs _ hd, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one,
      one_mul] at h
    unfold ev A076.c at h
    rw [MvPolynomial.eval_X, MvPolynomial.eval_X] at h
    exact hi h
