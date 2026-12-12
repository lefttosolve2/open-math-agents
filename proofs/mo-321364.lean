import OMAStatements.S_mo_321364
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory InformationTheory Real Filter OMA.S_mo_321364
namespace Validate

lemma young (x s : ℝ) (hx : 0 ≤ x) :
    x*s ≤ klFun x + exp s - 1 := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    unfold klFun
    linarith [exp_pos s]
  have h := Real.log_le_sub_one_of_pos (div_pos (exp_pos s) hx)
  rw [log_div (exp_pos s).ne' hx.ne', log_exp] at h
  have t := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at t
  unfold klFun
  linarith

lemma cert (μ ν : Measure Pair) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Pair → ℝ) (hs : Integrable s μ) (he : Integrable (fun z => exp (s z)) ν)
    (hle : (∫ z, exp (s z) ∂ν) ≤ 1) :
    ENNReal.ofReal (∫ z, s z ∂μ) ≤ klDiv μ ν := by
  classical
  have : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [klDiv_eq_integral_klFun]
  split
  next h =>
    apply ENNReal.ofReal_le_ofReal
    have hk := (integrable_klFun_rnDeriv_iff h.1).mpr h.2
    have bound := integral_mono ((integrable_toReal_rnDeriv_mul_iff h.1).mpr hs)
      ((hk.add he).sub (integrable_const (1 : ℝ)))
      (fun z => young _ _ ENNReal.toReal_nonneg)
    rw [integral_toReal_rnDeriv_mul h.1, integral_sub' (hk.add he) (integrable_const _),
        integral_add' hk he] at bound
    simp only [integral_const,probReal_univ,one_smul] at bound
    linarith
  next => exact le_top


lemma lower (μ : Measure Pair) [IsProbabilityMeasure μ] (s : Pair → ℝ) (a b : ℝ)
    (hs : Measurable s) (hb : ∀ z, s z ∈ Set.Icc a b)
    (hn : ∀ d, (∫ c, exp (s (c,d)) ∂μ.fst) ≤ 1) :
    ENNReal.ofReal (∫ z, s z ∂μ) ≤ MI μ := by
  have he : Integrable (fun z => exp (s z)) (μ.fst.prod μ.snd) :=
    Integrable.of_mem_Icc 0 (exp b) hs.exp.aemeasurable
      (Eventually.of_forall fun z => ⟨(exp_pos _).le, exp_le_exp.mpr (hb z).2⟩)
  apply cert μ _ s (Integrable.of_mem_Icc a b hs.aemeasurable (Eventually.of_forall hb)) he
  rw [integral_prod_symm _ he]
  simpa using integral_mono he.integral_prod_right (integrable_const (1 : ℝ)) hn

lemma prob (μ : Measure Pair) [IsProbabilityMeasure μ] (s : Pair → ℝ) (a b : ℝ)
    (hab : a < b) (hs : Measurable s) (hb : ∀ z, s z ∈ Set.Icc a b)
    (hl : ENNReal.ofReal (∫ z, s z ∂μ) ≤ MI μ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (Z : Fin n → Ω → Pair)
    (hi : iIndepFun Z P) (hz : ∀ i, HasLaw (Z i) μ P) (ε : ℝ) (hε : 0 ≤ ε) :
    P.real {ω | MI μ < ENNReal.ofReal ((∑ i, s (Z i ω)) / n - ε)} ≤
        exp (-(n * ε)^2 / (2 * n * ((b-a)/2)^2)) := by
  let t := ∫ z, s z ∂μ
  let X := fun i ω => s (Z i ω) - t
  have hI : iIndepFun X P := hi.comp (fun _ z => s z - t) (fun _ => hs.sub_const _)
  have hS (i : Fin n) : HasSubgaussianMGF (X i) ((‖b-a‖₊ / 2)^2) P := by
    have r := hasSubgaussianMGF_of_mem_Icc (hs.comp_aemeasurable (hz i).aemeasurable)
      (Eventually.of_forall (fun ω => hb (Z i ω)))
    rw [(hz i).integral_comp hs.aestronglyMeasurable] at r
    exact r
  have bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hI
    (s := Finset.univ) (c := fun _ => (‖b-a‖₊ / 2)^2) (fun i _ => hS i)
    (mul_nonneg (Nat.cast_nonneg n) hε)
  refine le_trans (measureReal_mono ?_) (le_trans bound ?_)
  · intro ω hω
    have ht : t < (∑ i, s (Z i ω)) / n - ε :=
      lt_of_not_ge fun h => (not_lt_of_ge ((ENNReal.ofReal_le_ofReal h).trans hl)) hω
    have v := (lt_div_iff₀ (show (0 : ℝ) < n by positivity)).mp (lt_sub_iff_add_lt.mp ht)
    change n * ε ≤ ∑ i, (s (Z i ω) - t)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · simp [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab),mul_assoc]
end Validate

theorem OMA.solution : type_of% @OMA.S_mo_321364.main := by
  intro μ _ s a b hab hs hb hn
  have hl := Validate.lower μ s a b hs hb hn
  exact ⟨hl, Validate.prob μ s a b hab hs hb hl⟩


