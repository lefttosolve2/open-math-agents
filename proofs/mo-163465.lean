import OMAStatements.S_mo_163465
import Mathlib

open MeasureTheory Set OMA.S_mo_163465

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hpos h1 h2 hm t ht
  have hc (c : ℝ) : Integrable (fun x : ℝ => (x-c)^2) P := by
    have H := (h2.sub (h1.const_mul (2*c))).add (integrable_const (μ := P) (c^2))
    apply H.congr
    filter_upwards with x
    change x^2 - (2*c)*x + c^2 = (x-c)^2
    ring
  have bound (s : Set ℝ) (hs : MeasurableSet s) (c d : ℝ)
      (h : ∀ x ∈ s, d*x ≤ t*(x-c)^2) :
      d * (∫ x in s, x ∂P) ≤ t * secondAbout P c := by
    have H : (∫ x in s, d*x ∂P) ≤ ∫ x in s, t*(x-c)^2 ∂P :=
      setIntegral_mono_on (μ := P) ((h1.const_mul d).integrableOn (s := s))
        (((hc c).const_mul t).integrableOn (s := s)) hs h
    have K : (∫ x in s, t*(x-c)^2 ∂P) ≤ ∫ x, t*(x-c)^2 ∂P :=
      setIntegral_le_integral ((hc c).const_mul t) (Filter.Eventually.of_forall fun x => mul_nonneg ht (sq_nonneg _))
    unfold secondAbout
    rw [← integral_const_mul, ← integral_const_mul]
    exact H.trans K
  unfold tailShare
  refine ⟨⟨div_nonneg (setIntegral_nonneg_of_ae hpos) hm.le, (div_le_one hm).2 (setIntegral_le_integral h1 hpos)⟩, ?_, ?_⟩
  · intro a ha hat
    have D : 0 < (t-a)^2 := sq_pos_of_pos (sub_pos.mpr hat)
    rw [← div_div]
    apply (div_le_div_iff_of_pos_right hm).2
    apply (le_div_iff₀ D).2
    rw [mul_comm]
    apply bound _ measurableSet_Ici
    intro x hx
    change t ≤ x at hx
    have K := mul_le_mul hat.le (hat.le.trans hx) ha ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ t*x-a^2 by nlinarith)]
  · intro b hb
    have D : 0 < (b-t)^2 := sq_pos_of_pos (sub_pos.mpr hb)
    have H := bound (Ici t)ᶜ measurableSet_Ici.compl b ((b-t)^2) (by
      intro x hx
      have hxt : x ≤ t := le_of_lt (lt_of_not_ge hx)
      have K : (b-t)^2 ≤ (x-b)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ 2*b-t-x by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (sq_nonneg (b-t)), mul_le_mul_of_nonneg_left K ht])
    have E : (∫ x in Ici t, x ∂P) + (∫ x in (Ici t)ᶜ, x ∂P) = mean P := integral_add_compl measurableSet_Ici h1
    rw [← div_div, ← div_self hm.ne', ← sub_div]
    apply (div_le_div_iff_of_pos_right hm).2
    have L : (∫ x in (Ici t)ᶜ, x ∂P) ≤ t * secondAbout P b / (b-t)^2 := (le_div_iff₀ D).2 (by linarith only [H])
    linarith
