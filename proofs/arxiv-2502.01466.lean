import OMAStatements.S_arxiv_2502_01466
import Mathlib

/-
Disproof. The statement compares regions by area only. Take D1 = the unit disk and a bump
function supported inside it: for k large the quadratic form is negative, so D1 is not
subcritical at k. Take D2 = the thin long ellipse x^2/(20k)^2 + (4ky)^2 < 1: its area is
at least 5 > 4 >= area(D1), and it lies in the strip |y| <= 1/(4k), where the one
dimensional estimate k g(y)^2 <= int (g'^2 + k^2 g^2) plus Fubini gives subcriticality.
-/

open MeasureTheory Set Function
open OMA.S_arxiv_2502_01466

namespace Aux250201466

def ell (a b : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 ^ 2 + b * p.2 ^ 2 < 1}

lemma ell_cont (a b : ℝ) : Continuous (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) := by
  fun_prop

lemma ell_open (a b : ℝ) : IsOpen (ell a b) :=
  isOpen_lt (ell_cont a b) continuous_const

lemma ell_bdd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Bornology.IsBounded (ell a b) := by
  have hsub : ell a b ⊆ Icc (-(1 + 1 / a)) (1 + 1 / a) ×ˢ Icc (-(1 + 1 / b)) (1 + 1 / b) := by
    rintro ⟨x, y⟩ hp
    have hp' : a * x ^ 2 + b * y ^ 2 < 1 := hp
    have hx : x ^ 2 < 1 / a := by
      rw [lt_div_iff₀ ha]
      nlinarith [mul_nonneg hb.le (sq_nonneg y)]
    have hy : y ^ 2 < 1 / b := by
      rw [lt_div_iff₀ hb]
      nlinarith [mul_nonneg ha.le (sq_nonneg x)]
    have ha' : 0 < 1 / a := by positivity
    have hb' : 0 < 1 / b := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> nlinarith
  exact ((Metric.isBounded_Icc _ _).prod (Metric.isBounded_Icc _ _)).subset hsub

lemma ell_conn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsConnected (ell a b) := by
  have h0 : (0 : ℝ × ℝ) ∈ ell a b := by simp [ell]
  have hstar : StarConvex ℝ (0 : ℝ × ℝ) (ell a b) := by
    rintro ⟨x, y⟩ hp s t hs ht hst
    have hp' : a * x ^ 2 + b * y ^ 2 < 1 := hp
    show a * (s • (0 : ℝ × ℝ) + t • (x, y)).1 ^ 2 + b * (s • (0 : ℝ × ℝ) + t • (x, y)).2 ^ 2 < 1
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
    have ht1 : t ≤ 1 := by linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ a * x ^ 2 + b * y ^ 2 := by positivity
    nlinarith
  exact (hstar.isPathConnected h0).isConnected

lemma ell_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : AnalyticRegion (ell a b) := by
  refine ⟨ell_open a b, ell_bdd ha hb, ell_conn ha hb, ?_⟩
  intro p hp
  refine ⟨univ, isOpen_univ, mem_univ _, fun p => a * p.1 ^ 2 + b * p.2 ^ 2 - 1, ?_, ?_, ?_⟩
  · intro z _
    exact ((analyticAt_const.mul (analyticAt_fst.pow 2)).add
      (analyticAt_const.mul (analyticAt_snd.pow 2))).sub analyticAt_const
  · rw [(ell_open a b).frontier_eq] at hp
    have h1 : a * p.1 ^ 2 + b * p.2 ^ 2 ≤ 1 :=
      closure_lt_subset_le (ell_cont a b) continuous_const hp.1
    have h2 : ¬ a * p.1 ^ 2 + b * p.2 ^ 2 < 1 := hp.2
    have h3 : a * p.1 ^ 2 + b * p.2 ^ 2 = 1 := le_antisymm h1 (not_lt.mp h2)
    have hd : HasFDerivAt (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2 - 1) _ p :=
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).const_mul a).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).const_mul b)).sub_const 1
    intro h0
    have h4 := hd.fderiv
    rw [h0] at h4
    have h5 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L p) h4
    simp at h5
    nlinarith
  · ext z
    simp only [ell, mem_inter_iff, Set.mem_ofPred_eq, mem_univ, and_true]
    constructor <;> intro h <;> linarith

lemma exists_bump : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
    (∀ p, p ∉ ell 1 1 → f p = 0) ∧ 0 < ∫ p, f p ^ 2 := by
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, ?_, ?_⟩
  · intro p hp
    apply φ.zero_of_le_dist
    show (1 / 2 : ℝ) ≤ dist p 0
    rw [dist_zero_right]
    by_contra hlt0
    have hlt : ‖p‖ < 1 / 2 := not_le.mp hlt0
    have h1 : |p.1| < 1 / 2 := lt_of_le_of_lt (norm_fst_le p) hlt
    have h2 : |p.2| < 1 / 2 := lt_of_le_of_lt (norm_snd_le p) hlt
    apply hp
    show 1 * p.1 ^ 2 + 1 * p.2 ^ 2 < 1
    have h3 := abs_lt.mp h1
    have h4 := abs_lt.mp h2
    nlinarith
  · have hc : Continuous (fun p : ℝ × ℝ => φ p ^ 2) := φ.continuous.pow 2
    have hs : HasCompactSupport (fun p : ℝ × ℝ => φ p ^ 2) :=
      φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun p => sq_nonneg _)
      (x := 0) ?_
    have : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [this]

lemma disk_not_sub : ∃ k : ℝ, 0 < k ∧ ¬ IsSubcritical (ell 1 1) k := by
  obtain ⟨f, hf1, hf2, hf3, hB⟩ := exists_bump
  set A : ℝ := ∫ p, energyDensity f p with hA
  set B : ℝ := ∫ p, f p ^ 2 with hBdef
  refine ⟨max 1 ((|A| + 1) / B), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro hsub
  have hQ := hsub f hf1 hf2
  have hin : ∫ p in ell 1 1, f p ^ 2 = B := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    simp [hf3 p hp]
  unfold quadraticForm at hQ
  rw [hin, ← hA, ← hBdef] at hQ
  set k : ℝ := max 1 ((|A| + 1) / B) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk2 : (|A| + 1) / B ≤ k := le_max_right _ _
  have hk3 : |A| + 1 ≤ k * B := (div_le_iff₀ hB).mp hk2
  have hk5 : k ≤ k ^ 2 := by nlinarith
  have hk4 : k * B ≤ k ^ 2 * B := mul_le_mul_of_nonneg_right hk5 hB.le
  have hA' : A ≤ |A| := le_abs_self A
  nlinarith

lemma ell_vol_le : volume (ell 1 1) ≤ 4 := by
  have hsub : ell 1 1 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ hp
    have hp' : 1 * x ^ 2 + 1 * y ^ 2 < 1 := hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> nlinarith
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

lemma ell_vol_ge {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h : a * s ^ 2 + b * t ^ 2 < 1) : ENNReal.ofReal (4 * s * t) ≤ volume (ell a b) := by
  have hsub : Icc (-s) s ×ˢ Icc (-t) t ⊆ ell a b := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    simp only at hx1 hx2 hy1 hy2
    show a * x ^ 2 + b * y ^ 2 < 1
    have hx : x ^ 2 ≤ s ^ 2 := by nlinarith
    have hy : y ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  refine le_trans ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  apply le_of_eq
  congr 1
  ring

lemma oneD {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) {k : ℝ} (hk : 0 < k)
    (y : ℝ) : k * g y ^ 2 ≤ ∫ t, (deriv g t ^ 2 + k ^ 2 * g t ^ 2) := by
  have h2 : ContDiff ℝ 1 (fun t => g t ^ 2) := hg.pow 2
  have hc2 : HasCompactSupport (fun t => g t ^ 2) :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have key := hc2.integral_Iic_deriv_eq h2 y
  have hd : ∀ t, deriv (fun t => g t ^ 2) t = 2 * g t * deriv g t := by
    intro t
    have h : HasDerivAt (fun t => g t ^ 2) _ t :=
      (hg.differentiable one_ne_zero t).hasDerivAt.pow 2
    have := h.deriv
    simpa using this
  have hcd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hcg : Continuous g := hg.continuous
  have hF : Integrable (fun t => deriv g t ^ 2 + k ^ 2 * g t ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hc.deriv.comp₂_left hc (m := fun a b : ℝ => a ^ 2 + k ^ 2 * b ^ 2) (by simp)
  have hG : Integrable (fun t => k * deriv (fun t => g t ^ 2) t) := by
    have : (fun t => k * deriv (fun t => g t ^ 2) t) = fun t => k * (2 * g t * deriv g t) := by
      funext t; rw [hd]
    rw [this]
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hc.deriv.comp₂_left hc (m := fun a b : ℝ => k * (2 * b * a)) (by simp)
  calc k * g y ^ 2 = k * ∫ x in Iic y, deriv (fun t => g t ^ 2) x := by rw [key]
    _ = ∫ x in Iic y, k * deriv (fun t => g t ^ 2) x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in Iic y, (deriv g x ^ 2 + k ^ 2 * g x ^ 2) := by
        apply setIntegral_mono hG.integrableOn hF.integrableOn
        intro t
        show k * deriv (fun t => g t ^ 2) t ≤ deriv g t ^ 2 + k ^ 2 * g t ^ 2
        rw [hd]
        nlinarith [sq_nonneg (deriv g t - k * g t)]
    _ ≤ ∫ x, (deriv g x ^ 2 + k ^ 2 * g x ^ 2) := by
        apply setIntegral_le_integral hF
        exact ae_of_all _ (fun t => by positivity)

lemma section_props {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => f (x, t)) ∧ HasCompactSupport (fun t : ℝ => f (x, t)) ∧
      ∀ t, deriv (fun t : ℝ => f (x, t)) t = fderiv ℝ f (x, t) (0, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hf.comp (contDiff_const.prodMk contDiff_id)
  · apply HasCompactSupport.intro (hc.isCompact.image continuous_snd)
    intro t ht
    by_contra hne
    exact ht ⟨(x, t), subset_tsupport f hne, rfl⟩
  · intro t
    have h1 : HasFDerivAt f (fderiv ℝ f (x, t)) (x, t) :=
      (hf.differentiable one_ne_zero (x, t)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (h1.comp_hasDerivAt t h2).deriv

lemma strip_sub {D : Set (ℝ × ℝ)} {k q : ℝ} (hk : 0 < k) (hq : 0 ≤ q) (hkq : 4 * k * q ≤ 1)
    (hD : ∀ p ∈ D, |p.2| ≤ q) : IsSubcritical D k := by
  intro f hf hc
  have hcf : Continuous f := hf.continuous
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hc1 : Continuous (fun p => fderiv ℝ f p (1, 0)) := hcd.clm_apply continuous_const
  have hc2 : Continuous (fun p => fderiv ℝ f p (0, 1)) := hcd.clm_apply continuous_const
  have hs1 : HasCompactSupport (fun p => fderiv ℝ f p (1, 0)) := hc.fderiv_apply ℝ (1, 0)
  have hs2 : HasCompactSupport (fun p => fderiv ℝ f p (0, 1)) := hc.fderiv_apply ℝ (0, 1)
  have hE : Integrable (energyDensity f) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold energyDensity; fun_prop
    · exact hs1.comp₂_left hs2 (m := fun a b : ℝ => a ^ 2 + b ^ 2) (by simp)
  have hf2 : Integrable (fun p => f p ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hF : Integrable (fun p => fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hs2.comp₂_left hc (m := fun a b : ℝ => a ^ 2 + k ^ 2 * b ^ 2) (by simp)
  -- step 1
  have h1 : ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) ≤
      (∫ p, energyDensity f p) + k ^ 2 * ∫ p, f p ^ 2 := by
    rw [← integral_const_mul, ← integral_add hE (hf2.const_mul _)]
    apply integral_mono hF (hE.add (hf2.const_mul _))
    intro p
    show fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2 ≤ energyDensity f p + k ^ 2 * f p ^ 2
    unfold energyDensity
    nlinarith [sq_nonneg (fderiv ℝ f p (1, 0))]
  have h0 : 0 ≤ ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) :=
    integral_nonneg (fun p => by positivity)
  -- step 2
  have h2 : k * ∫ p in D, f p ^ 2 ≤
      2 * q * ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) := by
    have hDS : D ⊆ univ ×ˢ Icc (-q) q := by
      intro p hp
      exact ⟨mem_univ _, abs_le.mp (hD p hp)⟩
    have hmono : ∫ p in D, f p ^ 2 ≤ ∫ p in univ ×ˢ Icc (-q) q, f p ^ 2 :=
      setIntegral_mono_set hf2.integrableOn (ae_of_all _ (fun p => sq_nonneg _))
        (Filter.Eventually.of_forall hDS)
    have hprod : ∫ p in univ ×ˢ Icc (-q) q, f p ^ 2 =
        ∫ x, ∫ y in Icc (-q) q, f (x, y) ^ 2 := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hf2.integrableOn]
      simp
    have hprodF : ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) =
        ∫ x, ∫ y, (fderiv ℝ f (x, y) (0, 1) ^ 2 + k ^ 2 * f (x, y) ^ 2) := by
      rw [Measure.volume_eq_prod, integral_prod _ hF]
    have hFx : Integrable
        (fun x => ∫ y, (fderiv ℝ f (x, y) (0, 1) ^ 2 + k ^ 2 * f (x, y) ^ 2)) :=
      hF.integral_prod_left
    have hpt : ∀ x, k * ∫ y in Icc (-q) q, f (x, y) ^ 2 ≤
        2 * q * ∫ y, (fderiv ℝ f (x, y) (0, 1) ^ 2 + k ^ 2 * f (x, y) ^ 2) := by
      intro x
      obtain ⟨hg1, hg2, hg3⟩ := section_props hf hc x
      set C : ℝ := ∫ y, (fderiv ℝ f (x, y) (0, 1) ^ 2 + k ^ 2 * f (x, y) ^ 2) with hC
      have hb : ∀ y, k * f (x, y) ^ 2 ≤ C := by
        intro y
        have := oneD hg1 hg2 hk y
        simp only [hg3] at this
        exact this
      have hint : IntegrableOn (fun y => k * f (x, y) ^ 2) (Icc (-q) q) :=
        Continuous.integrableOn_Icc (by fun_prop)
      calc k * ∫ y in Icc (-q) q, f (x, y) ^ 2 = ∫ y in Icc (-q) q, k * f (x, y) ^ 2 :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ y in Icc (-q) q, C :=
            setIntegral_mono hint (integrableOn_const (by simp)) hb
        _ = 2 * q * C := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    calc k * ∫ p in D, f p ^ 2 ≤ k * ∫ p in univ ×ˢ Icc (-q) q, f p ^ 2 :=
          mul_le_mul_of_nonneg_left hmono hk.le
      _ = ∫ x, k * ∫ y in Icc (-q) q, f (x, y) ^ 2 := by
          rw [hprod, integral_const_mul]
      _ ≤ ∫ x, 2 * q * ∫ y, (fderiv ℝ f (x, y) (0, 1) ^ 2 + k ^ 2 * f (x, y) ^ 2) := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ (fun x => mul_nonneg hk.le
              (integral_nonneg (fun y => sq_nonneg _)))
          · exact hFx.const_mul _
          · exact ae_of_all _ hpt
      _ = 2 * q * ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) := by
          rw [integral_const_mul, hprodF]
  unfold quadraticForm
  have h3 : k * (k * ∫ p in D, f p ^ 2) ≤
      k * (2 * q * ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 hk.le
  have h4 : (4 * k * q) * ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) ≤
      1 * ∫ p, (fderiv ℝ f p (0, 1) ^ 2 + k ^ 2 * f p ^ 2) :=
    mul_le_mul_of_nonneg_right hkq h0
  nlinarith

end Aux250201466

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro h
  obtain ⟨k, hk, hns⟩ := Aux250201466.disk_not_sub
  have ha : (0 : ℝ) < 1 / (400 * k ^ 2) := by positivity
  have hb : (0 : ℝ) < 16 * k ^ 2 := by positivity
  have hR1 := Aux250201466.ell_region (a := 1) (b := 1) one_pos one_pos
  have hR2 := Aux250201466.ell_region ha hb
  have hvol : volume (Aux250201466.ell 1 1) <
      volume (Aux250201466.ell (1 / (400 * k ^ 2)) (16 * k ^ 2)) := by
    have h1 := Aux250201466.ell_vol_le
    have h2 := Aux250201466.ell_vol_ge (a := 1 / (400 * k ^ 2)) (b := 16 * k ^ 2)
      (s := 10 * k) (t := 1 / (8 * k)) ha.le hb.le (by positivity)
      (by field_simp; norm_num)
    have h3 : (4 : ENNReal) < ENNReal.ofReal (4 * (10 * k) * (1 / (8 * k))) := by
      have h5 : 4 * (10 * k) * (1 / (8 * k)) = 5 := by field_simp; norm_num
      rw [h5]
      norm_num
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
  have hsub : IsSubcritical (Aux250201466.ell (1 / (400 * k ^ 2)) (16 * k ^ 2)) k := by
    apply Aux250201466.strip_sub hk (q := 1 / (4 * k)) (by positivity)
      (by field_simp; norm_num)
    intro p hp
    have hp' : 1 / (400 * k ^ 2) * p.1 ^ 2 + 16 * k ^ 2 * p.2 ^ 2 < 1 := hp
    have h1 : 0 ≤ 1 / (400 * k ^ 2) * p.1 ^ 2 := by positivity
    have h2 : (4 * k * p.2) ^ 2 < 1 ^ 2 := by nlinarith
    have h3 : |4 * k * p.2| < 1 := by
      have := sq_lt_sq.mp h2
      simpa using this
    have h4 : |4 * k * p.2| = |p.2| * (4 * k) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * k)]
      ring
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hns (h _ _ hR1 hR2 hvol k hk hsub)
