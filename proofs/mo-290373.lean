import OMAStatements.S_mo_290373
import Mathlib

open OMA.S_mo_290373
open MeasureTheory

lemma hv15_pt (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    a ^ 2 + b ^ 2 - 1 - a ^ 2 * b ^ 2 ≤ 2 * M * |a + b| := by
  have h1 : |(|a| - |b|)| ≤ |a + b| := by
    have := abs_abs_sub_abs_le_abs_sub a (-b)
    rwa [abs_neg, sub_neg_eq_add] at this
  have h2 : |(|a| - |b|)| ≤ |a| + |b| := by
    rw [abs_le]; constructor <;> linarith [abs_nonneg a, abs_nonneg b]
  have h3 : (|a| - |b|) ^ 2 ≤ |a + b| * (2 * M) := by
    rw [← sq_abs]
    calc |(|a| - |b|)| ^ 2 = |(|a| - |b|)| * |(|a| - |b|)| := by ring
      _ ≤ |a + b| * (|a| + |b|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ ≤ |a + b| * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h4 : 2 * |a * b| ≤ 1 + a ^ 2 * b ^ 2 := by
    have := sq_nonneg (|a * b| - 1)
    have e : a ^ 2 * b ^ 2 = |a * b| ^ 2 := by rw [sq_abs]; ring
    nlinarith
  have e2 : (|a| - |b|) ^ 2 = a ^ 2 + b ^ 2 - 2 * |a * b| := by
    rw [abs_mul]; ring_nf; rw [sq_abs, sq_abs]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ hM hθ0 hθ1 hf hg hfM hgM hf2 hg2 hfg
  have bd : ∀ (h : α → ℝ), Measurable h → ∀ C : ℝ, (∀ x, |h x| ≤ C) → Integrable h μ :=
    fun h hm C hC => Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hfM' : ∀ x, f x ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2
  have hgM' : ∀ x, g x ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgM x) 2
  have iF2 : Integrable (fun x => f x ^ 2) μ := bd _ (hf.pow_const 2) (M ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hfM' x
  have iG2 : Integrable (fun x => g x ^ 2) μ := bd _ (hg.pow_const 2) (M ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hgM' x
  have iFG : Integrable (fun x => (f x * g x) ^ 2) μ := bd _ ((hf.mul hg).pow_const 2) (M ^ 2 * M ^ 2)
    fun x => by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul (hfM' x) (hgM' x) (sq_nonneg _) (sq_nonneg _)
  have iS : Integrable (fun x => |f x + g x|) μ := bd _ (hf.add hg).abs (2 * M) fun x => by
    rw [abs_abs]; linarith [abs_add_le (f x) (g x), hfM x, hgM x]
  have iF : Integrable (fun x => |f x|) μ := bd _ hf.abs M fun x => by rw [abs_abs]; exact hfM x
  have iG : Integrable (fun x => |g x|) μ := bd _ hg.abs M fun x => by rw [abs_abs]; exact hgM x
  have hone : ∫ _x, (1 : ℝ) ∂μ = 1 := by simp
  -- M ≥ 1
  have hM1 : 1 ≤ M := by
    have : ∫ x, f x ^ 2 ∂μ ≤ ∫ _x, M ^ 2 ∂μ := integral_mono iF2 (integrable_const _) hfM'
    have h1 : 1 ≤ M ^ 2 := by
      rw [hf2, integral_const, probReal_univ, one_smul] at this
      exact this
    nlinarith
  -- key inequality
  have key : 1 - θ ≤ 2 * M * ∫ x, |f x + g x| ∂μ := by
    have hmono : ∫ x, (f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) ∂μ
        ≤ ∫ x, 2 * M * |f x + g x| ∂μ := by
      apply integral_mono (((iF2.add iG2).sub (integrable_const _)).sub iFG) (iS.const_mul _)
      intro x
      have := hv15_pt (f x) (g x) M (hfM x) (hgM x)
      have e := mul_pow (f x) (g x) 2
      show f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2 ≤ 2 * M * |f x + g x|
      linarith
    have i3 : Integrable (fun x => f x ^ 2 + g x ^ 2 - 1) μ := (iF2.add iG2).sub (integrable_const _)
    have i4 : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := iF2.add iG2
    rw [integral_sub i3 iFG, integral_sub i4 (integrable_const _), integral_add iF2 iG2, hf2, hg2,
      hone, integral_const_mul] at hmono
    linarith
  have hL1 : ∀ h : α → ℝ, Integrable (fun x => h x ^ 2) μ → Integrable (fun x => |h x|) μ →
      ∫ x, h x ^ 2 ∂μ = 1 → ∫ x, |h x| ∂μ ≤ 1 := by
    intro h i2 i1 h2
    have : ∫ x, |h x| ∂μ ≤ ∫ x, (h x ^ 2 + 1) / 2 ∂μ := by
      apply integral_mono i1 ((i2.add (integrable_const _)).div_const 2)
      intro x
      have := sq_nonneg (|h x| - 1)
      have e : h x ^ 2 = |h x| ^ 2 := (sq_abs _).symm
      show |h x| ≤ (h x ^ 2 + 1) / 2
      nlinarith
    rw [integral_div, integral_add i2 (integrable_const _), h2, hone] at this
    linarith
  have hA := hL1 f iF2 iF hf2
  have hB := hL1 g iG2 iG hg2
  have hpos : 0 ≤ (1 - θ) / (4 * M ^ 2) := div_nonneg (by linarith) (by positivity)
  calc (1 - θ) / (4 * M ^ 2) * ((∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ)
      ≤ (1 - θ) / (4 * M ^ 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) hpos
    _ ≤ (1 - θ) / (2 * M) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ 1 - θ := by linarith
        have := mul_nonneg (mul_nonneg this hM.le) (sub_nonneg.mpr hM1)
        nlinarith
    _ ≤ ∫ x, |f x + g x| ∂μ := by
        rw [div_le_iff₀ (by positivity)]; linarith
