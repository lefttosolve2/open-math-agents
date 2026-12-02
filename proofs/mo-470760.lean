import OMAStatements.S_mo_470760
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_470760
open scoped ContDiff
namespace MyPf

lemma heat_le (f : ℝ → ℝ) (M : ℝ) (h : ∀ x, |f x| ≤ M) (t x : ℝ) : |heat f t x| ≤ M := by
  unfold heat
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (2*t.toNNReal)) (f := fun y => f (x+y)) (C:=M) (Filter.Eventually.of_forall fun y => by simpa using h (x+y))
  simpa using this

lemma bdd (f : ℝ → ℝ) (M : ℝ) (h : ∀ x, |f x| ≤ M) (k : ℕ) : BddAbove (heatValues k f) := by
  refine ⟨M, ?_⟩
  rintro a ⟨t, x, ht, ht1, rfl⟩
  have h1 := heat_le f M h t x
  have h2 : t^k ≤ 1 := pow_le_one₀ ht.le ht1
  calc t^k * |heat f t x| ≤ 1 * M := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = M := one_mul _

lemma gcos : ∫ y, Real.cos y ∂gaussianReal 0 (2*(1:ℝ).toNNReal) = Real.exp (-1) := by
  have h := charFun_gaussianReal (μ:=0) (v:=2*(1:ℝ).toNNReal) (t:=1)
  have h2 := congrArg Complex.re h
  rw [charFun_apply_real] at h2
  have hint : Integrable (fun x : ℝ => Complex.exp (((1:ℝ):ℂ) * (x:ℂ) * Complex.I)) (gaussianReal 0 (2*(1:ℝ).toNNReal)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [show ((1:ℝ):ℂ) * (x:ℂ) = ((1*x:ℝ):ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h3 : (∫ x : ℝ, Complex.exp (((1:ℝ):ℂ) * (x:ℂ) * Complex.I) ∂(gaussianReal 0 (2*(1:ℝ).toNNReal))).re = ∫ x, Real.cos x ∂gaussianReal 0 (2*(1:ℝ).toNNReal) := by
    have h4 := integral_re hint
    simp only [RCLike.re_to_complex] at h4
    rw [← h4]
    congr 1
    funext x
    rw [show ((1:ℝ):ℂ) * (x:ℂ) = ((1*x:ℝ):ℂ) by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    simp
  rw [h3] at h2
  rw [h2]
  have : (-(((2*(1:ℝ).toNNReal : NNReal) : ℝ) : ℂ) * 1^2 / 2 : ℂ) = ((-1:ℝ):ℂ) := by
    simp
  simp [Real.toNNReal_one]
  have e1 : (-1:ℂ) = ((-1:ℝ):ℂ) := by simp
  rw [e1, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

lemma bump : ∃ ρ : ℝ → ℝ, IsMollifier ρ ∧ 0 < ρ (1/4) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let n : ℝ → ℝ := b.normed volume
  have hsup : Function.support n ⊆ Set.Icc (-1) 1 := by
    rw [b.support_normed_eq]
    intro z hz
    simp [b] at hz
    exact ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩
  have hz0 : ∀ z, z ∉ Set.Icc (-1:ℝ) 1 → n z = 0 := fun z hz => by
    by_contra h; exact hz (hsup h)
  have hnint : Integrable n := (b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  refine ⟨fun z => (n z + n (-z)) / 2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (b.contDiff_normed.add (b.contDiff_normed.comp contDiff_neg)).div_const 2
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) (fun z hz => ?_)
    have h1 := hz0 z hz
    have h2 := hz0 (-z) (fun h => hz ⟨by linarith [h.2], by linarith [h.1]⟩)
    simp [h1, h2]
  · intro z; have := b.nonneg_normed (μ := volume) z; have := b.nonneg_normed (μ := volume) (-z); show 0 ≤ (n z + n (-z))/2; linarith
  · intro z; simp [add_comm]
  · intro z hz
    by_contra hc
    apply hz
    have h1 := hz0 z hc
    have h2 := hz0 (-z) (fun h => hc ⟨by linarith [h.2], by linarith [h.1]⟩)
    simp [h1, h2]
  · rw [integral_div, integral_add hnint (hnint.comp_neg), integral_neg_eq_self n volume]
    have : ∫ x, n x = 1 := b.integral_normed
    rw [this]; norm_num
  · have h1 : 0 < n (1/4) := by
      show 0 < b (1/4) / ∫ x, b x ∂volume
      have : b (1/4) = 1 := b.one_of_mem_closedBall (by simp [b, abs_of_pos]; norm_num)
      rw [this]
      exact div_pos one_pos (b.integral_pos)
    have h2 := b.nonneg_normed (μ := volume) (-(1/4))
    show 0 < (n (1/4) + n (-(1/4)))/2
    linarith

lemma int_mul (ρ : ℝ → ℝ) (hc : Continuous ρ) (hs : HasCompactSupport ρ) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun z => ρ z * g z) :=
  (hc.mul hg).integrable_of_hasCompactSupport (by first | exact hs.mul_right | exact hs.mul_left)

lemma moll (ρ : ℝ → ℝ) (hρ : IsMollifier ρ) (δ x : ℝ) :
    mollify ρ Real.cos δ x = (∫ z, ρ z * Real.cos (δ*z)) * Real.cos x := by
  have hc := hρ.1.continuous
  have hs := hρ.2.1
  have e : ∀ z, ρ z * Real.cos (x - δ*z) = Real.cos x * (ρ z * Real.cos (δ*z)) + Real.sin x * (ρ z * Real.sin (δ*z)) := by
    intro z; rw [Real.cos_sub]; ring
  unfold mollify
  simp_rw [e]
  have i1 := int_mul ρ hc hs (fun z => Real.cos (δ*z)) (by fun_prop)
  have i2 := int_mul ρ hc hs (fun z => Real.sin (δ*z)) (by fun_prop)
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have h := integral_neg_eq_self (fun z => ρ z * Real.sin (δ*z)) volume
  simp only [hρ.2.2.2.1, mul_neg, Real.sin_neg, integral_neg] at h
  have h0 : ∫ z, ρ z * Real.sin (δ*z) = 0 := by linarith
  rw [h0]; ring

lemma lower (ρ : ℝ → ℝ) (hρ : IsMollifier ρ) (δ : ℝ) (hδ : δ ≤ 1) (hδ0 : 0 < δ) :
    δ^2/4 * (∫ z, ρ z * z^2) ≤ 1 - ∫ z, ρ z * Real.cos (δ*z) := by
  have hc := hρ.1.continuous
  have hs := hρ.2.1
  have i1 := int_mul ρ hc hs (fun z => Real.cos (δ*z)) (by fun_prop)
  have i0 : Integrable ρ := hc.integrable_of_hasCompactSupport hs
  have i2 := int_mul ρ hc hs (fun z => z^2) (by fun_prop)
  have e1 : 1 - ∫ z, ρ z * Real.cos (δ*z) = ∫ z, ρ z * (1 - Real.cos (δ*z)) := by
    have : ∀ z, ρ z * (1 - Real.cos (δ*z)) = ρ z - ρ z * Real.cos (δ*z) := fun z => by ring
    simp_rw [this]
    rw [integral_sub i0 i1, hρ.2.2.2.2.2]
  rw [e1, ← integral_const_mul]
  refine integral_mono (i2.const_mul _) (int_mul ρ hc hs (fun z => 1 - Real.cos (δ*z)) (by fun_prop)) (fun z => ?_)
  show δ^2/4 * (ρ z * z^2) ≤ ρ z * (1 - Real.cos (δ*z))
  by_cases hz : z ∈ Set.Icc (-1:ℝ) 1
  · have hρ0 := hρ.2.2.1 z
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
    have hw : |δ*z| ≤ 1 := by
      rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_nonneg z]
    have hb := Real.cos_bound hw
    have hw2 : (δ*z)^2 ≤ 1 := by
      have := sq_abs (δ*z); nlinarith [abs_nonneg (δ*z)]
    have h4 : |δ*z|^4 = ((δ*z)^2)^2 := by
      have := sq_abs (δ*z)
      calc |δ*z|^4 = (|δ*z|^2)^2 := by ring
        _ = _ := by rw [this]
    have h5 : ((δ*z)^2)^2 ≤ (δ*z)^2 := by nlinarith [sq_nonneg (δ*z)]
    have hlo := (abs_le.mp hb).2
    have key : δ^2/4 * z^2 ≤ 1 - Real.cos (δ*z) := by
      rw [h4] at hlo
      nlinarith [sq_nonneg (δ*z)]
    calc δ^2/4 * (ρ z * z^2) = ρ z * (δ^2/4 * z^2) := by ring
      _ ≤ ρ z * (1 - Real.cos (δ*z)) := mul_le_mul_of_nonneg_left key hρ0
  · have h0 : ρ z = 0 := by
      by_contra h; exact hz (hρ.2.2.2.2.1 (Function.mem_support.mpr h))
    simp [h0]

lemma I_pos (ρ : ℝ → ℝ) (hρ : IsMollifier ρ) (hp : 0 < ρ (1/4)) : 0 < ∫ z, ρ z * z^2 :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1/4)
    (hρ.1.continuous.mul (by fun_prop))
    (by first | exact hρ.2.1.mul_right | exact hρ.2.1.mul_left)
    (fun z => mul_nonneg (hρ.2.2.1 z) (sq_nonneg z))
    (mul_pos hp (by norm_num)).ne'

lemma norm1 (u : ℝ → ℝ) (h : ∀ x, |u x| ≤ 1) : heatNorm 1 u ≤ 1 := by
  refine csSup_le ⟨_, 1, 0, one_pos, le_rfl, rfl⟩ ?_
  rintro a ⟨t, x, ht, ht1, rfl⟩
  have h1 := heat_le u 1 h t x
  have h2 : t^1 ≤ 1 := pow_le_one₀ ht.le ht1
  calc t^1 * |heat u t x| ≤ 1 * 1 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _

lemma exp_gt : 1/3 < Real.exp (-1) := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-1)
  have h4 := Real.exp_pos 1
  nlinarith

end MyPf
open MyPf in
theorem OMA.solution : type_of% @OMA.S_mo_470760.main := by
  obtain ⟨ρ, hρ, hp⟩ := bump
  have hI := I_pos ρ hρ hp
  set I := ∫ z, ρ z * z^2 with hIdef
  have hf : ∀ δ, (fun x => Real.cos x - mollify ρ Real.cos δ x) =
      fun x => (1 - ∫ z, ρ z * Real.cos (δ*z)) * Real.cos x := by
    intro δ; funext x; rw [moll ρ hρ]; ring
  have hbd : ∀ δ, BddAbove (heatValues 3 (fun x => Real.cos x - mollify ρ Real.cos δ x)) := by
    intro δ
    rw [hf δ]
    refine bdd _ (|1 - ∫ z, ρ z * Real.cos (δ*z)|) (fun x => ?_) 3
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  refine ⟨ρ, Real.cos, hρ, Real.contDiff_cos, Real.abs_cos_le_one, bdd _ 1 Real.abs_cos_le_one 1, fun δ _ => hbd δ, ?_⟩
  intro C η hC hη
  have hδdef : 0 < min (η/2) (min 1 (I/(12*C+1))) := by
    have : 0 < I/(12*C+1) := by positivity
    simp only [lt_min_iff]; exact ⟨by linarith, one_pos, this⟩
  set δ := min (η/2) (min 1 (I/(12*C+1))) with hδ
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ I/(12*C+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ η/2 := min_le_left _ _
  refine ⟨δ, hδdef, by linarith, ?_⟩
  have hlow := lower ρ hρ δ hδ1 hδdef
  have hδ4 : δ * (12*C+1) ≤ I := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 12*C+1)).mp hδ2
    exact this
  have hnorm1 := norm1 Real.cos Real.abs_cos_le_one
  set M := ∫ z, ρ z * Real.cos (δ*z) with hM
  have hge : (1 - M) * Real.exp (-1) ≤ heatNorm 3 (fun x => Real.cos x - mollify ρ Real.cos δ x) := by
    refine le_csSup (hbd δ) ⟨1, 0, one_pos, le_rfl, ?_⟩
    rw [hf δ]
    have : heat (fun x => (1 - M) * Real.cos x) 1 0 = (1 - M) * Real.exp (-1) := by
      unfold heat
      simp only [zero_add]
      rw [integral_const_mul, gcos]
    rw [this]
    have h1M : 0 ≤ 1 - M := by have := mul_nonneg (sq_nonneg δ) hI.le; linarith
    rw [abs_of_nonneg (mul_nonneg h1M (Real.exp_pos _).le)]
    ring
  have he := exp_gt
  have hδpos := hδdef
  have hd2 : δ^2 ≤ δ := by nlinarith
  have s1 : 12 * C * δ < I := by
    have : δ*(12*C+1) = 12*C*δ+δ := by ring
    linarith
  have s2 : C * δ^2 < I/12 := by
    have := mul_le_mul_of_nonneg_left hd2 hC.le
    linarith
  have hδ2pos : 0 < δ^2 := by positivity
  have s3 : C * δ^4 < δ^2 * I / 12 := by
    have := mul_lt_mul_of_pos_left s2 hδ2pos
    have e2 : δ^2 * (C*δ^2) = C*δ^4 := by ring
    have e3 : δ^2 * (I/12) = δ^2 * I / 12 := by ring
    linarith
  have s4 : δ^2 * I / 12 ≤ (1 - M) * Real.exp (-1) := by
    have h1 : δ^2/4 * I ≤ 1 - M := hlow
    have a := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-1)).le
    have b := mul_le_mul_of_nonneg_left he.le (by positivity : (0:ℝ) ≤ δ^2/4 * I)
    linarith
  have s5 : C * δ^4 * heatNorm 1 Real.cos ≤ C * δ^4 :=
    mul_le_of_le_one_right (by positivity) hnorm1
  linarith
