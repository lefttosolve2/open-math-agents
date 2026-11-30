import OMAStatements.S_mo_147419
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Moments of a matrix conjugated by independent circular complex Gaussians:
expansion of matrix powers as sums over walks, coordinate factorization via
independence, and derivation of all complex Gaussian moments
E[conj(z)^a z^b] = δ_{a,b} v^a a! via Gaussian integration by parts.
-/

namespace Mo147419Proof

open MeasureTheory ProbabilityTheory
open OMA.S_mo_147419
open scoped BigOperators

private noncomputable def γ (v : NNReal) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))

private def mkC (p : ℝ × ℝ) : ℂ := Complex.mk p.1 p.2

private def outCount {d k : ℕ} (a : Fin (k + 1) → Fin d) (l : Fin d) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : Fin k => a r.castSucc = l).card

private def inCount {d k : ℕ} (a : Fin (k + 1) → Fin d) (l : Fin d) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : Fin k => a r.succ = l).card

private lemma matrix_pow_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (i j : Fin d) :
    (M ^ k) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Fin d => a 0 = i ∧ a (Fin.last k) = j),
        ∏ r : Fin k, M (a r.castSucc) (a r.succ) := by
  classical
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hf : (Finset.univ.filter fun a : Fin (0 + 1) → Fin d => a 0 = i ∧ a (Fin.last 0) = i) =
          {fun _ => i} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.last_zero]
        constructor
        · intro h
          exact funext fun r => by fin_cases r; exact h.1
        · rintro rfl
          exact ⟨rfl, rfl⟩
      rw [hf, Finset.sum_singleton]
      simp
    · have hf : (Finset.univ.filter fun a : Fin (0 + 1) → Fin d => a 0 = i ∧ a (Fin.last 0) = j) =
          ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, Fin.last_zero]
        intro h0 hj
        exact hij (h0.symm.trans hj)
      rw [hf, Finset.sum_empty, if_neg hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hpull : ∀ m : Fin d,
        (∑ a' ∈ Finset.univ.filter (fun a' : Fin (k + 1) → Fin d => a' 0 = i ∧ a' (Fin.last k) = m),
          ∏ r : Fin k, M (a' r.castSucc) (a' r.succ)) * M m j =
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin (k + 1) → Fin d => a' 0 = i ∧ a' (Fin.last k) = m),
          (∏ r : Fin k, M (a' r.castSucc) (a' r.succ)) * M (a' (Fin.last k)) j := by
      intro m
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [(Finset.mem_filter.mp ha').2.2]
    simp_rw [hpull]
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin d))
      (fun m => Finset.univ.filter (fun a' : Fin (k + 1) → Fin d => a' 0 = i ∧ a' (Fin.last k) = m))
      (fun p => (∏ r : Fin k, M (p.2 r.castSucc) (p.2 r.succ)) * M (p.2 (Fin.last k)) j)]
    refine Finset.sum_bij'
      (fun p _ => @Fin.snoc (k + 1) (fun _ => Fin d) p.2 j)
      (fun a _ => ⟨a (Fin.last k).castSucc, Fin.init a⟩) ?_ ?_ ?_ ?_ ?_
    · intro ⟨m, a'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
      refine ⟨?_, ?_⟩
      · change @Fin.snoc (k + 1) (fun _ => Fin d) a' j (0 : Fin (k + 1)).castSucc = i
        rw [@Fin.snoc_castSucc (k + 1) (fun _ => Fin d) j a' 0]
        exact hp.1
      · exact @Fin.snoc_last (k + 1) (fun _ => Fin d) j a'
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨?_, rfl⟩
      change a (0 : Fin (k + 1)).castSucc = i
      exact ha.1
    · intro ⟨m, a'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      apply Sigma.ext
      · change (@Fin.snoc (k + 1) (fun _ => Fin d) a' j) (Fin.last k).castSucc = m
        rw [@Fin.snoc_castSucc (k + 1) (fun _ => Fin d) j a' (Fin.last k)]
        exact hp.2
      · simp [Fin.init_snoc]
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [← ha.2]
      exact Fin.snoc_init_self a
    · intro ⟨m, a'⟩ _
      symm
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        have h1 : (@Fin.snoc (k + 1) (fun _ => Fin d) a' j) r.castSucc.castSucc = a' r.castSucc :=
          @Fin.snoc_castSucc (k + 1) (fun _ => Fin d) j a' r.castSucc
        have h2 : (@Fin.snoc (k + 1) (fun _ => Fin d) a' j) r.castSucc.succ = a' r.succ := by
          have : r.castSucc.succ = r.succ.castSucc := rfl
          rw [this]
          exact @Fin.snoc_castSucc (k + 1) (fun _ => Fin d) j a' r.succ
        rw [h1, h2]
      · have h1 : (@Fin.snoc (k + 1) (fun _ => Fin d) a' j) (Fin.last k).castSucc = a' (Fin.last k) :=
          @Fin.snoc_castSucc (k + 1) (fun _ => Fin d) j a' (Fin.last k)
        have h2 : (@Fin.snoc (k + 1) (fun _ => Fin d) a' j) (Fin.last k).succ = j := by
          have : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [this]
          exact @Fin.snoc_last (k + 1) (fun _ => Fin d) j a'
        rw [h1, h2]

private lemma walk_prod_scaled {d k : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (x : Samples d)
    (a : Fin (k + 1) → Fin d) :
    ∏ r : Fin k, scaled d T x (a r.castSucc) (a r.succ) =
      (∏ r : Fin k, T (a r.castSucc) (a r.succ)) *
        ∏ l : Fin d, (star (z d x l)) ^ (outCount a l) * (z d x l) ^ (inCount a l) := by
  classical
  unfold scaled
  simp_rw [mul_assoc, Finset.prod_mul_distrib]
  rw [← mul_assoc, mul_comm (∏ r : Fin k, star (z d x (a r.castSucc))), mul_assoc]
  congr 1
  congr 1
  · have h1 : (∏ l : Fin d, ∏ _r ∈ Finset.univ.filter (fun r : Fin k => a r.castSucc = l),
        star (z d x l)) = ∏ r : Fin k, star (z d x (a r.castSucc)) :=
      Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
        (g := fun r : Fin k => a r.castSucc) (fun _ _ => Finset.mem_univ _)
        (fun l => star (z d x l))
    rw [← h1]
    apply Finset.prod_congr rfl
    intro l _
    rw [Finset.prod_const, outCount]
  · have h2 : (∏ l : Fin d, ∏ _r ∈ Finset.univ.filter (fun r : Fin k => a r.succ = l),
        z d x l) = ∏ r : Fin k, z d x (a r.succ) :=
      Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
        (g := fun r : Fin k => a r.succ) (fun _ _ => Finset.mem_univ _)
        (fun l => z d x l)
    rw [← h2]
    apply Finset.prod_congr rfl
    intro l _
    rw [Finset.prod_const, inCount]

private lemma walk_counts_relation {d k : ℕ} {a : Fin (k + 1) → Fin d} {i j : Fin d}
    (ha0 : a 0 = i) (hal : a (Fin.last k) = j) (l : Fin d) :
    outCount a l + (if j = l then 1 else 0) = inCount a l + (if i = l then 1 else 0) := by
  classical
  let f : Fin (k + 1) → ℕ := fun r => if a r = l then 1 else 0
  have h1 : ∑ r : Fin (k + 1), f r = outCount a l + (if j = l then 1 else 0) := by
    rw [Fin.sum_univ_castSucc f]
    congr 1
    · rw [outCount, Finset.card_filter]
    · simp [f, hal]
  have h2 : ∑ r : Fin (k + 1), f r = (if i = l then 1 else 0) + inCount a l := by
    rw [Fin.sum_univ_succ f]
    congr 1
    · simp [f, ha0]
    · rw [inCount, Finset.card_filter]
  omega

private lemma sum_outCount {d k : ℕ} (a : Fin (k + 1) → Fin d) :
    ∑ l : Fin d, outCount a l = k := by
  classical
  simp only [outCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private def coordEquiv (d : ℕ) : Samples d ≃ᵐ (Fin d → ℝ × ℝ) where
  toFun x l := (x (l, 0), x (l, 1))
  invFun y p := if p.2 = 0 then (y p.1).1 else (y p.1).2
  left_inv x := by
    funext p
    rcases p with ⟨l, b⟩
    fin_cases b <;> rfl
  right_inv y := by
    funext l
    ext <;> rfl
  measurable_toFun := measurable_pi_lambda _ fun l =>
    (measurable_pi_apply (l, 0)).prodMk (measurable_pi_apply (l, 1))
  measurable_invFun := measurable_pi_lambda _ fun p => by
    change Measurable fun y : Fin d → ℝ × ℝ => if p.2 = 0 then (y p.1).1 else (y p.1).2
    split_ifs
    · exact measurable_fst.comp (measurable_pi_apply p.1)
    · exact measurable_snd.comp (measurable_pi_apply p.1)

private lemma measurePreserving_coordEquiv_symm (d : ℕ) (v : NNReal) :
    MeasurePreserving (coordEquiv d).symm (Measure.pi fun _ : Fin d => γ v) (sampleMeasure d v) := by
  have hprob_g : IsProbabilityMeasure (gaussianReal 0 (v / 2)) := inferInstance
  have hprob_γ : IsProbabilityMeasure (γ v) := Measure.prod.instIsProbabilityMeasure _ _
  refine ⟨(coordEquiv d).symm.measurable, ?_⟩
  unfold sampleMeasure
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (coordEquiv d).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (coordEquiv d).symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun l => s (l, 0) ×ˢ s (l, 1)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h l
      exact ⟨by simpa [coordEquiv] using h (l, 0), by simpa [coordEquiv] using h (l, 1)⟩
    · intro h ⟨l, b⟩
      fin_cases b
      · simpa [coordEquiv] using (h l).1
      · simpa [coordEquiv] using (h l).2
  rw [hpre, Measure.pi_pi]
  simp_rw [γ, Measure.prod_prod]
  have h2 : ∀ l : Fin d,
      gaussianReal 0 (v / 2) (s (l, 0)) * gaussianReal 0 (v / 2) (s (l, 1)) =
        ∏ b : Fin 2, gaussianReal 0 (v / 2) (s (l, b)) := fun l => by
    rw [Fin.prod_univ_two]
  simp_rw [h2]
  rw [Fintype.prod_prod_type]

private lemma z_eq_mkC {d : ℕ} (x : Samples d) (l : Fin d) :
    z d x l = mkC (coordEquiv d x l) := rfl

private lemma integral_prod_complex_coords {d : ℕ} (v : NNReal) (g : Fin d → ℂ → ℂ)
    (_hg : ∀ l, AEStronglyMeasurable (fun p : ℝ × ℝ => g l (mkC p)) (γ v)) :
    ∫ x : Samples d, (∏ l : Fin d, g l (z d x l)) ∂(sampleMeasure d v) =
      ∏ l : Fin d, ∫ p : ℝ × ℝ, g l (mkC p) ∂(γ v) := by
  have hprob_γ : IsProbabilityMeasure (γ v) := Measure.prod.instIsProbabilityMeasure _ _
  have hmp : MeasurePreserving (coordEquiv d) (sampleMeasure d v) (Measure.pi fun _ : Fin d => γ v) :=
    (measurePreserving_coordEquiv_symm d v).symm
  simp_rw [z_eq_mkC]
  have hcomp : ∫ x : Samples d, (∏ l : Fin d, g l (mkC (coordEquiv d x l))) ∂(sampleMeasure d v) =
      ∫ y : Fin d → ℝ × ℝ, (∏ l : Fin d, g l (mkC (y l))) ∂(Measure.pi fun _ : Fin d => γ v) :=
    hmp.integral_comp' (fun y : Fin d → ℝ × ℝ => ∏ l : Fin d, g l (mkC (y l)))
  rw [hcomp, MeasureTheory.integral_fintype_prod_eq_prod (fun l p => g l (mkC p))]

private lemma integrable_prod_complex_coords {d : ℕ} (v : NNReal) (g : Fin d → ℂ → ℂ)
    (hg : ∀ l, Integrable (fun p : ℝ × ℝ => g l (mkC p)) (γ v)) :
    Integrable (fun x : Samples d => ∏ l : Fin d, g l (z d x l)) (sampleMeasure d v) := by
  have hprob_γ : IsProbabilityMeasure (γ v) := Measure.prod.instIsProbabilityMeasure _ _
  have hmp : MeasurePreserving (coordEquiv d) (sampleMeasure d v) (Measure.pi fun _ : Fin d => γ v) :=
    (measurePreserving_coordEquiv_symm d v).symm
  simp_rw [z_eq_mkC]
  have hprod : Integrable (fun y : Fin d → ℝ × ℝ => ∏ l : Fin d, g l (mkC (y l)))
      (Measure.pi fun _ : Fin d => γ v) :=
    MeasureTheory.Integrable.fintype_prod (f := fun l p => g l (mkC p)) hg
  exact (hmp.integrable_comp_emb (coordEquiv d).measurableEmbedding
    (g := fun y : Fin d → ℝ × ℝ => ∏ l : Fin d, g l (mkC (y l)))).mpr hprod

private lemma integrable_abs_pow_gaussianReal (σ2 : NNReal) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 σ2) := by
  cases n with
  | zero =>
    exact (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 σ2))
  | succ n =>
    have hmem : MemLp (id : ℝ → ℝ) ((n + 1 : ℕ) : NNReal) (gaussianReal 0 σ2) :=
      memLp_id_gaussianReal ((n + 1 : ℕ) : NNReal)
    have hint := hmem.integrable_norm_pow (Nat.succ_ne_zero n)
    simpa [Real.norm_eq_abs] using hint

private lemma norm_mkC_le (p : ℝ × ℝ) : ‖mkC p‖ ≤ |p.1| + |p.2| := by
  have h : mkC p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [mkC]
  rw [h]
  calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
      ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |p.1| + |p.2| := by simp [Complex.norm_real]

private lemma integrable_star_pow_mul_pow (v : NNReal) (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b) (γ v) := by
  have hprob_g : IsProbabilityMeasure (gaussianReal 0 (v / 2)) := inferInstance
  have hm : Measurable (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b) := by
    have hmk_eq : mkC = fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [mkC]
    have hmk : Measurable mkC := by
      rw [hmk_eq]
      exact ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
    exact ((continuous_star.measurable.comp hmk).pow_const a).mul (hmk.pow_const b)
  have hdom : Integrable (fun p : ℝ × ℝ => (2 : ℝ) ^ (a + b) * (|p.1| ^ (a + b) + |p.2| ^ (a + b))) (γ v) := by
    refine (Integrable.add
      ((integrable_abs_pow_gaussianReal (v / 2) (a + b)).comp_fst (ν := gaussianReal 0 (v / 2)))
      ((integrable_abs_pow_gaussianReal (v / 2) (a + b)).comp_snd (μ := gaussianReal 0 (v / 2)))).const_mul _
  refine hdom.mono hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h1 : ‖(star (mkC p)) ^ a * (mkC p) ^ b‖ = ‖mkC p‖ ^ (a + b) := by
    rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add]
  have h2 : (|p.1| + |p.2|) ^ (a + b) ≤ (2 : ℝ) ^ (a + b) * (|p.1| ^ (a + b) + |p.2| ^ (a + b)) := by
    rcases le_total |p.1| |p.2| with hle | hle
    · calc (|p.1| + |p.2|) ^ (a + b)
          ≤ (2 * |p.2|) ^ (a + b) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (a + b) * |p.2| ^ (a + b) := mul_pow _ _ _
        _ ≤ 2 ^ (a + b) * (|p.1| ^ (a + b) + |p.2| ^ (a + b)) := by
            refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc (|p.1| + |p.2|) ^ (a + b)
          ≤ (2 * |p.1|) ^ (a + b) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (a + b) * |p.1| ^ (a + b) := mul_pow _ _ _
        _ ≤ 2 ^ (a + b) * (|p.1| ^ (a + b) + |p.2| ^ (a + b)) := by
            refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hnn : 0 ≤ (2 : ℝ) ^ (a + b) * (|p.1| ^ (a + b) + |p.2| ^ (a + b)) := by positivity
  rw [h1, Real.norm_of_nonneg hnn]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_mkC_le p) _) h2

private lemma hasDerivAt_gaussianPDFReal_complex {σ2 : NNReal} (hσ : σ2 ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (gaussianPDFReal 0 σ2 t : ℂ))
      ((-(x : ℂ) / (σ2 : ℂ)) * (gaussianPDFReal 0 σ2 x : ℂ)) x := by
  have hσ_pos : (0 : ℝ) < σ2 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hreal : HasDerivAt (fun t : ℝ => gaussianPDFReal 0 σ2 t)
      ((-x / (σ2 : ℝ)) * gaussianPDFReal 0 σ2 x) x := by
    have hpow : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (σ2 : ℝ))) (-x / (σ2 : ℝ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - 0) 1 x := (hasDerivAt_id x).sub_const 0
      have h2 : HasDerivAt (fun t : ℝ => (t - 0) ^ 2) (2 * (x - 0) ^ 1 * 1) x := h1.pow 2
      have h3 := (h2.neg).div_const (2 * (σ2 : ℝ))
      exact h3.congr_deriv (by field_simp; ring)
    have hexp := hpow.exp
    have hmul := hexp.const_mul (√(2 * Real.pi * (σ2 : ℝ)))⁻¹
    have heq : (fun t : ℝ => gaussianPDFReal 0 σ2 t) =
        fun t => (√(2 * Real.pi * (σ2 : ℝ)))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * (σ2 : ℝ))) := by
      funext t
      simp [gaussianPDFReal_def]
    rw [heq]
    exact hmul.congr_deriv (by rw [gaussianPDFReal_def]; ring)
  have hc := hreal.ofReal_comp
  exact hc.congr_deriv (by simp)

private lemma tendsto_poly_mul_gaussianPDFReal {σ2 : NNReal} (hσ : σ2 ≠ 0)
    (f : ℝ → ℂ) (C : ℝ) (N : ℕ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + |x|) ^ N) :
    Filter.Tendsto (fun x : ℝ => f x * (gaussianPDFReal 0 σ2 x : ℂ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => f x * (gaussianPDFReal 0 σ2 x : ℂ)) Filter.atBot (nhds 0) := by
  have hσ_pos : (0 : ℝ) < σ2 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hbase : Filter.Tendsto (fun y : ℝ => y ^ N * Real.exp (-y)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hscale : Filter.Tendsto (fun x : ℝ => |x| / (2 * (σ2 : ℝ))) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b * (2 * (σ2 : ℝ))), fun x hx => ?_⟩
    rw [abs_of_nonneg (le_trans (le_max_left _ _) hx)]
    exact (le_div_iff₀ (by positivity)).mpr (le_trans (le_max_right _ _) hx)
  have hscale_bot : Filter.Tendsto (fun x : ℝ => |x| / (2 * (σ2 : ℝ))) Filter.atBot Filter.atTop := by
    refine Filter.tendsto_atBot_atTop.mpr fun b => ⟨min 0 (-(b * (2 * (σ2 : ℝ)))), fun x hx => ?_⟩
    rw [abs_of_nonpos (le_trans hx (min_le_left _ _))]
    rw [le_div_iff₀ (by positivity)]
    linarith [le_trans hx (min_le_right 0 (-(b * (2 * (σ2 : ℝ)))))]
  let K : ℝ := max C 0 * 2 ^ N * (2 * (σ2 : ℝ)) ^ N * (√(2 * Real.pi * (σ2 : ℝ)))⁻¹
  have hbound : ∀ x, 1 ≤ |x| →
      ‖f x * (gaussianPDFReal 0 σ2 x : ℂ)‖ ≤
        K * ((|x| / (2 * (σ2 : ℝ))) ^ N * Real.exp (-(|x| / (2 * (σ2 : ℝ))))) := by
    intro x hx1
    have hpdf_nonneg : 0 ≤ gaussianPDFReal 0 σ2 x := gaussianPDFReal_nonneg _ _ _
    have h1x : 1 + |x| ≤ 2 * |x| := by linarith
    have hxsq : |x| ≤ x ^ 2 := by
      have : |x| * 1 ≤ |x| * |x| := mul_le_mul_of_nonneg_left hx1 (abs_nonneg x)
      simpa [sq, sq_abs] using this
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (σ2 : ℝ))) ≤
        Real.exp (-(|x| / (2 * (σ2 : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have : -(|x| / (2 * (σ2 : ℝ))) = -|x| / (2 * (σ2 : ℝ)) := by ring
      rw [this, sub_zero]
      exact div_le_div_of_nonneg_right (neg_le_neg hxsq) (by positivity)
    have hK_eq : max C 0 * (2 * |x|) ^ N =
        (max C 0 * 2 ^ N * (2 * (σ2 : ℝ)) ^ N) * (|x| / (2 * (σ2 : ℝ))) ^ N := by
      rw [mul_pow, div_pow]
      field_simp
    calc ‖f x * (gaussianPDFReal 0 σ2 x : ℂ)‖
        = ‖f x‖ * gaussianPDFReal 0 σ2 x := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpdf_nonneg]
      _ ≤ (max C 0 * (1 + |x|) ^ N) * gaussianPDFReal 0 σ2 x := by
          refine mul_le_mul_of_nonneg_right ?_ hpdf_nonneg
          exact le_trans (hf x) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ (max C 0 * (2 * |x|) ^ N) * gaussianPDFReal 0 σ2 x := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1x _) (le_max_right _ _))
            hpdf_nonneg
      _ ≤ (max C 0 * (2 * |x|) ^ N) *
            ((√(2 * Real.pi * (σ2 : ℝ)))⁻¹ * Real.exp (-(|x| / (2 * (σ2 : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [gaussianPDFReal_def]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = K * ((|x| / (2 * (σ2 : ℝ))) ^ N * Real.exp (-(|x| / (2 * (σ2 : ℝ))))) := by
          rw [hK_eq]
          dsimp [K]
          ring
  constructor
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (hbase.comp hscale).const_mul K)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun x hx => hbound x (by rw [abs_of_nonneg (by linarith)]; linarith)⟩))
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (hbase.comp hscale_bot).const_mul K)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atBot.mpr ⟨-1, fun x hx => hbound x (by rw [abs_of_nonpos (by linarith)]; linarith)⟩))

private lemma gaussianReal_stein {σ2 : NNReal} (hσ : σ2 ≠ 0)
    {f f' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf_int : Integrable (fun x : ℝ => (x : ℂ) * f x) (gaussianReal 0 σ2))
    (hf'_int : Integrable f' (gaussianReal 0 σ2))
    (htop : Filter.Tendsto (fun x : ℝ => f x * (gaussianPDFReal 0 σ2 x : ℂ)) Filter.atTop (nhds 0))
    (hbot : Filter.Tendsto (fun x : ℝ => f x * (gaussianPDFReal 0 σ2 x : ℂ)) Filter.atBot (nhds 0)) :
    ∫ x : ℝ, (x : ℂ) * f x ∂(gaussianReal 0 σ2) =
      (σ2 : ℂ) * ∫ x : ℝ, f' x ∂(gaussianReal 0 σ2) := by
  have hσ_pos : (0 : ℝ) < σ2 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hpdf_meas : Measurable (gaussianPDF 0 σ2) := measurable_gaussianPDF _ _
  have hpdf_lt : ∀ᵐ x ∂volume, gaussianPDF 0 σ2 x < ⊤ :=
    Filter.Eventually.of_forall fun _ => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (gaussianPDF 0 σ2 x).toReal = gaussianPDFReal 0 σ2 x := fun x => by
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  have hg1 : Integrable (fun x : ℝ => ((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ)) volume := by
    have h1 := hf_int
    rw [gaussianReal_of_var_ne_zero 0 hσ,
      integrable_withDensity_iff_integrable_smul' hpdf_meas hpdf_lt] at h1
    exact h1.congr (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [htoReal, Complex.real_smul]; ring)
  have hg2 : Integrable (fun x : ℝ => f' x * (gaussianPDFReal 0 σ2 x : ℂ)) volume := by
    have h2 := hf'_int
    rw [gaussianReal_of_var_ne_zero 0 hσ,
      integrable_withDensity_iff_integrable_smul' hpdf_meas hpdf_lt] at h2
    exact h2.congr (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [htoReal, Complex.real_smul]; ring)
  have hint1 : ∫ x : ℝ, (x : ℂ) * f x ∂(gaussianReal 0 σ2) =
      ∫ x : ℝ, ((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ) := by
    rw [gaussianReal_of_var_ne_zero 0 hσ,
      integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [htoReal, Complex.real_smul]
    ring
  have hint2 : ∫ x : ℝ, f' x ∂(gaussianReal 0 σ2) =
      ∫ x : ℝ, f' x * (gaussianPDFReal 0 σ2 x : ℂ) := by
    rw [gaussianReal_of_var_ne_zero 0 hσ,
      integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [htoReal, Complex.real_smul]
    ring
  have hprod_deriv : ∀ x, HasDerivAt (fun t : ℝ => f t * (gaussianPDFReal 0 σ2 t : ℂ))
      (f' x * (gaussianPDFReal 0 σ2 x : ℂ) -
        ((σ2 : ℂ)⁻¹ * (((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ)))) x := fun x => by
    have hc := (hderiv x).mul (hasDerivAt_gaussianPDFReal_complex hσ x)
    exact hc.congr_deriv (by simp only [div_eq_mul_inv]; ring)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv
    (hg2.sub (hg1.const_mul (σ2 : ℂ)⁻¹)) hbot htop
  rw [sub_self] at hftc
  rw [integral_sub hg2 (hg1.const_mul (σ2 : ℂ)⁻¹), integral_const_mul] at hftc
  rw [hint1, hint2]
  have hσC : (σ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have heq : (σ2 : ℂ)⁻¹ * ∫ x : ℝ, ((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ) =
      ∫ x : ℝ, f' x * (gaussianPDFReal 0 σ2 x : ℂ) := by
    linear_combination -hftc
  calc ∫ x : ℝ, ((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ)
      = (σ2 : ℂ) * ((σ2 : ℂ)⁻¹ * ∫ x : ℝ, ((x : ℂ) * f x) * (gaussianPDFReal 0 σ2 x : ℂ)) := by
          field_simp
    _ = (σ2 : ℂ) * ∫ x : ℝ, f' x * (gaussianPDFReal 0 σ2 x : ℂ) := by rw [heq]

private noncomputable def M (v : NNReal) (a b : ℕ) : ℂ :=
  ∫ p : ℝ × ℝ, (star (mkC p)) ^ a * (mkC p) ^ b ∂(γ v)

private lemma complex_moment_succ_left {v : NNReal} (hv : v ≠ 0) (a b : ℕ) :
    M v (a + 1) b = (v : ℂ) * (b : ℂ) * (if b = 0 then 0 else M v a (b - 1)) := by
  let σ2 : NNReal := v / 2
  have hσ : σ2 ≠ 0 := by
    intro h
    apply hv
    have : (v : ℝ) / 2 = 0 := congrArg NNReal.toReal h
    have hv0 : (v : ℝ) = 0 := by linarith
    exact NNReal.coe_eq_zero.mp hv0
  have hprob_g : IsProbabilityMeasure (gaussianReal 0 σ2) := inferInstance
  have hstar_eq : ∀ x y : ℝ, star (mkC (x, y)) = (x : ℂ) - Complex.I * (y : ℂ) := fun x y => by
    apply Complex.ext <;> simp [mkC]
  have hmk_eq : ∀ x y : ℝ, mkC (x, y) = (x : ℂ) + Complex.I * (y : ℂ) := fun x y => by
    apply Complex.ext <;> simp [mkC]
  let P : ℝ → ℝ → ℂ := fun x y => (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ b
  have hPx_deriv : ∀ y x : ℝ, HasDerivAt (fun t => P t y)
      ((a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
        (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) x := by
    intro y x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - Complex.I * (y : ℂ)) 1 x :=
      ((hasDerivAt_id x).ofReal_comp).sub_const _
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) + Complex.I * (y : ℂ)) 1 x :=
      ((hasDerivAt_id x).ofReal_comp).add_const _
    have h1p : HasDerivAt (fun t : ℝ => ((t : ℂ) - Complex.I * (y : ℂ)) ^ a)
        ((a : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)) ^ (a - 1) * 1) x := h1.pow a
    have h2p : HasDerivAt (fun t : ℝ => ((t : ℂ) + Complex.I * (y : ℂ)) ^ b)
        ((b : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (b - 1) * 1) x := h2.pow b
    have hP_eq : (fun t : ℝ => P t y) = fun t : ℝ =>
        ((t : ℂ) - Complex.I * (y : ℂ)) ^ a * ((t : ℂ) + Complex.I * (y : ℂ)) ^ b := by
      funext t; dsimp [P]; simp only [← Complex.star_def]; rw [hstar_eq, hmk_eq]
    rw [hP_eq]
    exact (h1p.mul h2p).congr_deriv (by simp only [← hstar_eq, ← hmk_eq]; ring)
  have hQy_deriv : ∀ x y : ℝ, HasDerivAt (fun t => P x t)
      (-Complex.I * (a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
        Complex.I * (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) y := by
    intro x y
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) - Complex.I * (t : ℂ)) (-Complex.I) y := by
      have hc := ((hasDerivAt_id y).ofReal_comp).const_mul Complex.I
      exact ((hasDerivAt_const y (x : ℂ)).sub hc).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + Complex.I * (t : ℂ)) Complex.I y := by
      have hc := ((hasDerivAt_id y).ofReal_comp).const_mul Complex.I
      exact ((hasDerivAt_const y (x : ℂ)).add hc).congr_deriv (by simp)
    have h1p : HasDerivAt (fun t : ℝ => ((x : ℂ) - Complex.I * (t : ℂ)) ^ a)
        ((a : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)) ^ (a - 1) * (-Complex.I)) y := h1.pow a
    have h2p : HasDerivAt (fun t : ℝ => ((x : ℂ) + Complex.I * (t : ℂ)) ^ b)
        ((b : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (b - 1) * Complex.I) y := h2.pow b
    have hP_eq : (fun t : ℝ => P x t) = fun t : ℝ =>
        ((x : ℂ) - Complex.I * (t : ℂ)) ^ a * ((x : ℂ) + Complex.I * (t : ℂ)) ^ b := by
      funext t; dsimp [P]; simp only [← Complex.star_def]; rw [hstar_eq, hmk_eq]
    rw [hP_eq]
    exact (h1p.mul h2p).congr_deriv (by simp only [← hstar_eq, ← hmk_eq]; ring)
  have hint_P : Integrable (fun p : ℝ × ℝ => P p.1 p.2) (γ v) := integrable_star_pow_mul_pow v a b
  have hint_xP : Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) * P p.1 p.2) (γ v) := by
    have heq : (fun p : ℝ × ℝ => (p.1 : ℂ) * P p.1 p.2) =
        fun p => 2⁻¹ * (star (mkC p) ^ (a + 1) * mkC p ^ b + star (mkC p) ^ a * mkC p ^ (b + 1)) := by
      funext p
      have hp : mkC (p.1, p.2) = mkC p := rfl
      dsimp [P]
      rw [hp]
      have hre : (p.1 : ℂ) = 2⁻¹ * (star (mkC p) + mkC p) := by
        apply Complex.ext <;> (simp [mkC]; try ring)
      rw [hre, pow_succ, pow_succ]
      simp only [Complex.star_def]
      ring
    rw [heq]
    exact ((integrable_star_pow_mul_pow v (a + 1) b).add
      (integrable_star_pow_mul_pow v a (b + 1))).const_mul _
  have hint_yP : Integrable (fun p : ℝ × ℝ => (p.2 : ℂ) * P p.1 p.2) (γ v) := by
    have heq : (fun p : ℝ × ℝ => (p.2 : ℂ) * P p.1 p.2) =
        fun p => (2 * Complex.I)⁻¹ * (star (mkC p) ^ a * mkC p ^ (b + 1) - star (mkC p) ^ (a + 1) * mkC p ^ b) := by
      funext p
      have hp : mkC (p.1, p.2) = mkC p := rfl
      dsimp [P]
      rw [hp]
      have him : (p.2 : ℂ) = (2 * Complex.I)⁻¹ * (mkC p - star (mkC p)) := by
        apply Complex.ext <;> (simp [mkC]; try ring)
      rw [him, pow_succ, pow_succ]
      simp only [Complex.star_def]
      ring
    rw [heq]
    exact ((integrable_star_pow_mul_pow v a (b + 1)).sub
      (integrable_star_pow_mul_pow v (a + 1) b)).const_mul _
  have hstein_x : ∫ p : ℝ × ℝ, (p.1 : ℂ) * P p.1 p.2 ∂(γ v) =
      (σ2 : ℂ) * ((a : ℂ) * (if a = 0 then 0 else M v (a - 1) b) +
        (b : ℂ) * (if b = 0 then 0 else M v a (b - 1))) := by
    have hprod_x : ∫ p : ℝ × ℝ, (p.1 : ℂ) * P p.1 p.2 ∂(γ v) =
        ∫ y : ℝ, (∫ x : ℝ, (x : ℂ) * P x y ∂(gaussianReal 0 σ2)) ∂(gaussianReal 0 σ2) := by
      exact integral_prod_symm _ hint_xP
    have hae_xP : ∀ᵐ y ∂(gaussianReal 0 σ2),
        Integrable (fun x : ℝ => (x : ℂ) * P x y) (gaussianReal 0 σ2) :=
      hint_xP.prod_left_ae
    have hint_Pa : Integrable (fun p : ℝ × ℝ => (a : ℂ) * (star (mkC p)) ^ (a - 1) * (mkC p) ^ b) (γ v) := by
      simpa only [mul_assoc] using (integrable_star_pow_mul_pow v (a - 1) b).const_mul (a : ℂ)
    have hint_Pb : Integrable (fun p : ℝ × ℝ => (b : ℂ) * (star (mkC p)) ^ a * (mkC p) ^ (b - 1)) (γ v) := by
      simpa only [mul_assoc] using (integrable_star_pow_mul_pow v a (b - 1)).const_mul (b : ℂ)
    have hae_P' : ∀ᵐ y ∂(gaussianReal 0 σ2),
        Integrable (fun x : ℝ =>
          (a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
          (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) (gaussianReal 0 σ2) :=
      (hint_Pa.add hint_Pb).prod_left_ae
    have hslice : ∀ᵐ y ∂(gaussianReal 0 σ2),
        ∫ x : ℝ, (x : ℂ) * P x y ∂(gaussianReal 0 σ2) =
          (σ2 : ℂ) * ∫ x : ℝ,
            ((a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
              (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) ∂(gaussianReal 0 σ2) := by
      filter_upwards [hae_xP, hae_P'] with y hy1 hy2
      have hdec := tendsto_poly_mul_gaussianPDFReal hσ (fun x => P x y) ((1 + |y|) ^ (a + b)) (a + b)
        (fun x => by
          have h1 : ‖P x y‖ ≤ (|x| + |y|) ^ (a + b) := by
            dsimp [P]
            rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_mkC_le (x, y)) _
          have h2 : |x| + |y| ≤ (1 + |y|) * (1 + |x|) := by nlinarith [abs_nonneg x, abs_nonneg y]
          calc ‖P x y‖ ≤ (|x| + |y|) ^ (a + b) := h1
            _ ≤ ((1 + |y|) * (1 + |x|)) ^ (a + b) := pow_le_pow_left₀ (by positivity) h2 _
            _ = (1 + |y|) ^ (a + b) * (1 + |x|) ^ (a + b) := mul_pow _ _ _)
      exact gaussianReal_stein hσ (hPx_deriv y) hy1 hy2 hdec.1 hdec.2
    rw [hprod_x, integral_congr_ae hslice, integral_const_mul]
    congr 1
    have hsum := integral_prod_symm
      (fun p : ℝ × ℝ => (a : ℂ) * (star (mkC p)) ^ (a - 1) * (mkC p) ^ b +
        (b : ℂ) * (star (mkC p)) ^ a * (mkC p) ^ (b - 1))
      (hint_Pa.add hint_Pb)
    have hadd := integral_add hint_Pa hint_Pb
    dsimp only [γ] at hadd
    rw [← hsum, hadd]
    congr 1
    · rcases a with _ | a
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        simpa [M, γ, mul_assoc] using integral_const_mul ((a + 1 : ℕ) : ℂ)
          (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b)
    · rcases b with _ | b
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        simpa [M, γ, mul_assoc] using integral_const_mul ((b + 1 : ℕ) : ℂ)
          (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b)
  have hstein_y : ∫ p : ℝ × ℝ, (p.2 : ℂ) * P p.1 p.2 ∂(γ v) =
      (σ2 : ℂ) * (-Complex.I * (a : ℂ) * (if a = 0 then 0 else M v (a - 1) b) +
        Complex.I * (b : ℂ) * (if b = 0 then 0 else M v a (b - 1))) := by
    have hprod_y : ∫ p : ℝ × ℝ, (p.2 : ℂ) * P p.1 p.2 ∂(γ v) =
        ∫ x : ℝ, (∫ y : ℝ, (y : ℂ) * P x y ∂(gaussianReal 0 σ2)) ∂(gaussianReal 0 σ2) := by
      exact integral_prod _ hint_yP
    have hae_yP : ∀ᵐ x ∂(gaussianReal 0 σ2),
        Integrable (fun y : ℝ => (y : ℂ) * P x y) (gaussianReal 0 σ2) :=
      hint_yP.prod_right_ae
    have hint_Pa : Integrable (fun p : ℝ × ℝ => -Complex.I * (a : ℂ) * (star (mkC p)) ^ (a - 1) * (mkC p) ^ b) (γ v) := by
      simpa only [mul_assoc] using (integrable_star_pow_mul_pow v (a - 1) b).const_mul (-Complex.I * (a : ℂ))
    have hint_Pb : Integrable (fun p : ℝ × ℝ => Complex.I * (b : ℂ) * (star (mkC p)) ^ a * (mkC p) ^ (b - 1)) (γ v) := by
      simpa only [mul_assoc] using (integrable_star_pow_mul_pow v a (b - 1)).const_mul (Complex.I * (b : ℂ))
    have hae_P' : ∀ᵐ x ∂(gaussianReal 0 σ2),
        Integrable (fun y : ℝ =>
          -Complex.I * (a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
          Complex.I * (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) (gaussianReal 0 σ2) :=
      (hint_Pa.add hint_Pb).prod_right_ae
    have hslice : ∀ᵐ x ∂(gaussianReal 0 σ2),
        ∫ y : ℝ, (y : ℂ) * P x y ∂(gaussianReal 0 σ2) =
          (σ2 : ℂ) * ∫ y : ℝ,
            (-Complex.I * (a : ℂ) * (star (mkC (x, y))) ^ (a - 1) * (mkC (x, y)) ^ b +
              Complex.I * (b : ℂ) * (star (mkC (x, y))) ^ a * (mkC (x, y)) ^ (b - 1)) ∂(gaussianReal 0 σ2) := by
      filter_upwards [hae_yP, hae_P'] with x hx1 hx2
      have hdec := tendsto_poly_mul_gaussianPDFReal hσ (fun y => P x y) ((1 + |x|) ^ (a + b)) (a + b)
        (fun y => by
          have h1 : ‖P x y‖ ≤ (|x| + |y|) ^ (a + b) := by
            dsimp [P]
            rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_mkC_le (x, y)) _
          have h2 : |x| + |y| ≤ (1 + |x|) * (1 + |y|) := by nlinarith [abs_nonneg x, abs_nonneg y]
          calc ‖P x y‖ ≤ (|x| + |y|) ^ (a + b) := h1
            _ ≤ ((1 + |x|) * (1 + |y|)) ^ (a + b) := pow_le_pow_left₀ (by positivity) h2 _
            _ = (1 + |x|) ^ (a + b) * (1 + |y|) ^ (a + b) := mul_pow _ _ _)
      exact gaussianReal_stein hσ (hQy_deriv x) hx1 hx2 hdec.1 hdec.2
    rw [hprod_y, integral_congr_ae hslice, integral_const_mul]
    congr 1
    have hsum := integral_prod
      (fun p : ℝ × ℝ => -Complex.I * (a : ℂ) * (star (mkC p)) ^ (a - 1) * (mkC p) ^ b +
        Complex.I * (b : ℂ) * (star (mkC p)) ^ a * (mkC p) ^ (b - 1))
      (hint_Pa.add hint_Pb)
    have hadd := integral_add hint_Pa hint_Pb
    dsimp only [γ] at hadd
    rw [← hsum, hadd]
    congr 1
    · rcases a with _ | a
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        simpa [M, γ, mul_assoc] using integral_const_mul (-Complex.I * ((a + 1 : ℕ) : ℂ))
          (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b)
    · rcases b with _ | b
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        simpa [M, γ, mul_assoc] using integral_const_mul (Complex.I * ((b + 1 : ℕ) : ℂ))
          (fun p : ℝ × ℝ => (star (mkC p)) ^ a * (mkC p) ^ b)
  have hcomb : M v (a + 1) b =
      (∫ p : ℝ × ℝ, (p.1 : ℂ) * P p.1 p.2 ∂(γ v)) -
        Complex.I * ∫ p : ℝ × ℝ, (p.2 : ℂ) * P p.1 p.2 ∂(γ v) := by
    rw [← integral_const_mul, ← integral_sub hint_xP (hint_yP.const_mul Complex.I)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hp : mkC (p.1, p.2) = mkC p := rfl
    dsimp [M, P]
    rw [hp, pow_succ']
    have hst : (starRingEnd ℂ) (mkC p) = (p.1 : ℂ) - Complex.I * (p.2 : ℂ) := hstar_eq p.1 p.2
    rw [hst]
    ring
  rw [hcomb, hstein_x, hstein_y]
  have hv2 : (v : ℂ) = 2 * (σ2 : ℂ) := by
    dsimp [σ2]
    push_cast
    ring
  rw [hv2]
  set A := if a = 0 then 0 else M v (a - 1) b
  set B := if b = 0 then 0 else M v a (b - 1)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (σ2 : ℂ) * ((a : ℂ) * A + (b : ℂ) * B) -
        Complex.I * ((σ2 : ℂ) * (-Complex.I * (a : ℂ) * A + Complex.I * (b : ℂ) * B))
      = (σ2 : ℂ) * (a : ℂ) * A + (σ2 : ℂ) * (b : ℂ) * B +
          (Complex.I * Complex.I) * ((σ2 : ℂ) * (a : ℂ) * A) -
          (Complex.I * Complex.I) * ((σ2 : ℂ) * (b : ℂ) * B) := by ring
    _ = 2 * (σ2 : ℂ) * (b : ℂ) * B := by rw [hI2]; ring

private lemma complex_moment_zero_succ (v : NNReal) (b : ℕ) :
    M v 0 (b + 1) = 0 := by
  have hmk0 : mkC (0, 0) = 0 := Complex.ext rfl rfl
  by_cases hv : v = 0
  · subst hv
    have h0 : γ 0 = Measure.dirac (0, 0) := by
      simp [γ, Measure.dirac_prod_dirac]
    simp [M, h0, hmk0]
  · have hleft : M v (b + 1) 0 = 0 := by
      rw [complex_moment_succ_left hv b 0]
      simp
    have hconj : star (M v (b + 1) 0) = M v 0 (b + 1) := by
      dsimp [M]
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp
    rw [← hconj, hleft, star_zero]

private lemma complex_gaussian_moment (v : NNReal) (a b : ℕ) :
    M v a b = if a = b then (v : ℂ) ^ a * (a.factorial : ℂ) else 0 := by
  have hmk0 : mkC (0, 0) = 0 := Complex.ext rfl rfl
  by_cases hv : v = 0
  · subst hv
    have h0 : γ 0 = Measure.dirac (0, 0) := by
      simp [γ, Measure.dirac_prod_dirac]
    dsimp [M]
    rw [h0, integral_dirac, hmk0]
    cases a <;> cases b <;> simp
  · induction a generalizing b with
    | zero =>
      cases b with
      | zero =>
        have hprob : IsProbabilityMeasure (γ v) := Measure.prod.instIsProbabilityMeasure _ _
        simp [M]
      | succ b =>
        simpa using complex_moment_zero_succ v b
    | succ a ih =>
      cases b with
      | zero =>
        rw [complex_moment_succ_left hv a 0]
        simp
      | succ b =>
        rw [complex_moment_succ_left hv a (b + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih b]
        by_cases hab : a = b
        · subst hab
          simp [Nat.factorial_succ, pow_succ]
          ring
        · simp [hab]

theorem solution : type_of% @OMA.S_mo_147419.main := by
  intro d k T v i j
  have hexp : ∀ x : Samples d,
      ((scaled d T x) ^ k) i j =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Fin d => a 0 = i ∧ a (Fin.last k) = j),
          (∏ r : Fin k, T (a r.castSucc) (a r.succ)) *
            ∏ l : Fin d, (star (z d x l)) ^ (outCount a l) * (z d x l) ^ (inCount a l) := by
    intro x
    rw [matrix_pow_apply]
    refine Finset.sum_congr rfl fun a _ => walk_prod_scaled T x a
  simp_rw [hexp]
  have hint_term : ∀ a : Fin (k + 1) → Fin d,
      Integrable (fun x : Samples d =>
        (∏ r : Fin k, T (a r.castSucc) (a r.succ)) *
          ∏ l : Fin d, (star (z d x l)) ^ (outCount a l) * (z d x l) ^ (inCount a l))
        (sampleMeasure d v) := by
    intro a
    refine Integrable.const_mul ?_ _
    exact integrable_prod_complex_coords v (fun l w => (star w) ^ (outCount a l) * w ^ (inCount a l))
      (fun l => integrable_star_pow_mul_pow v (outCount a l) (inCount a l))
  rw [integral_finsetSum _ (fun a _ => hint_term a)]
  have hterm_eq : ∀ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Fin d => a 0 = i ∧ a (Fin.last k) = j),
      ∫ x : Samples d,
        (∏ r : Fin k, T (a r.castSucc) (a r.succ)) *
          ∏ l : Fin d, (star (z d x l)) ^ (outCount a l) * (z d x l) ^ (inCount a l)
        ∂(sampleMeasure d v) =
      if i = j then
        (v : ℂ) ^ k * ((∏ r : Fin k, T (a r.castSucc) (a r.succ)) *
          ∏ l : Fin d, ((outCount a l).factorial : ℂ))
      else 0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases ha.2 with ⟨ha0, hal⟩
    rw [integral_const_mul]
    have hm_coord : ∀ l : Fin d,
        AEStronglyMeasurable (fun p : ℝ × ℝ => (star (mkC p)) ^ (outCount a l) * (mkC p) ^ (inCount a l)) (γ v) :=
      fun l => (integrable_star_pow_mul_pow v (outCount a l) (inCount a l)).aestronglyMeasurable
    rw [integral_prod_complex_coords v (fun l w => (star w) ^ (outCount a l) * w ^ (inCount a l)) hm_coord]
    have hmom : ∀ l : Fin d,
        ∫ p : ℝ × ℝ, (star (mkC p)) ^ (outCount a l) * (mkC p) ^ (inCount a l) ∂(γ v) =
          M v (outCount a l) (inCount a l) := fun _ => rfl
    simp_rw [hmom, complex_gaussian_moment]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hcounts : ∀ l : Fin d, outCount a l = inCount a l := fun l => by
        have hrel := walk_counts_relation ha0 hal l
        omega
      have hprod_eq : ∏ l : Fin d,
          (if outCount a l = inCount a l then (v : ℂ) ^ (outCount a l) * ((outCount a l).factorial : ℂ) else 0) =
          (v : ℂ) ^ k * ∏ l : Fin d, ((outCount a l).factorial : ℂ) := by
        have h1 : ∀ l : Fin d,
            (if outCount a l = inCount a l then (v : ℂ) ^ (outCount a l) * ((outCount a l).factorial : ℂ) else 0) =
              (v : ℂ) ^ (outCount a l) * ((outCount a l).factorial : ℂ) := fun l => by
          rw [if_pos (hcounts l)]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_outCount]
      rw [hprod_eq]
      ring
    · rw [if_neg hij]
      have hne : outCount a i ≠ inCount a i := by
        have hrel := walk_counts_relation ha0 hal i
        have hi1 : (if i = i then (1 : ℕ) else 0) = 1 := if_pos rfl
        have hj0 : (if j = i then (1 : ℕ) else 0) = 0 := if_neg (Ne.symm hij)
        rw [hi1, hj0] at hrel
        omega
      have hzero : ∏ l : Fin d,
          (if outCount a l = inCount a l then (v : ℂ) ^ (outCount a l) * ((outCount a l).factorial : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [if_neg hne]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm_eq]
  by_cases hij : i = j
  · subst hij
    unfold closedWalkMoment
    simp only [ite_true, ← Finset.mul_sum]
    rfl
  · simp [hij]

end Mo147419Proof

theorem OMA.solution : type_of% @OMA.S_mo_147419.main :=
  Mo147419Proof.solution
