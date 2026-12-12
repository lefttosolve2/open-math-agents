import OMAStatements.S_mo_192210
import Mathlib

/-!
The same smooth density and observation point are used throughout.
Moving the chart origin sends s to s−5/4 on the contributing arc,
so the parameter gap changes from s to s−2. Subtract the two complex
integrals before integrating by parts. The special functions cancel
pointwise and the two unequal coefficients are incompatible.
-/

namespace OMA.S_mo_192210
open Set Real Filter
open scoped ContDiff Topology
noncomputable section

lemma smoothDensity : ContDiff ℝ ∞ density := by
  exact (expNegInvGlue.contDiff.comp contDiff_snd).mul
    (expNegInvGlue.contDiff.comp contDiff_fst.neg)

lemma smoothBump : ContDiff ℝ ∞ bump := by
  exact smoothDensity.comp (show ContDiff ℝ ∞ point by unfold point; fun_prop)

lemma tangent_speed (t : ℝ) :
    HasDerivAt point (tangent t) t ∧ dot (tangent t) (tangent t) = π^2 := by
  have h := (hasDerivAt_id' t).const_mul π
  constructor
  · convert h.cos.prodMk h.sin using 1
    · rfl
    · simp [tangent,mul_comm]
  · unfold dot tangent
    dsimp
    linear_combination π^2 * Real.sin_sq_add_cos_sq (π*t)

lemma repeatTwo (s : ℝ) : point (s-2) = point s ∧ tangent (s-2) = tangent s := by
  simp [point,tangent,mul_sub, mul_comm π 2,Real.sin_sub_two_pi,Real.cos_sub_two_pi]

lemma repeatBump (s : ℝ) : bump (s-2) = bump s := by
  simp only [bump,(repeatTwo s).1]

lemma repeatD (s : ℝ) : deriv bump (s-2) = deriv bump s := by
  have he : (fun x => bump (x-2)) = bump := funext repeatBump
  rw [← deriv_comp_sub_const bump 2 s,he]

lemma flat (s : ℝ) (hs : s ∈ Icc (-1:ℝ) (1/2)) : bump s = 0 := by
  unfold bump density point
  dsimp
  have hp := Real.pi_pos
  rcases le_total s 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith) (by nlinarith [hs.1])),zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith [hs.2]))),mul_zero]

lemma flatD (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) (1/2)) : deriv bump s = 0 := by
  have h : bump =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact flat x ⟨hx.1.le,hx.2.le⟩
  rw [h.deriv_eq]
  simp

lemma bumpPos : 0 < bump (3/4) := by
  have hp := Real.pi_pos
  exact mul_pos (expNegInvGlue.pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith)))
    (expNegInvGlue.pos_of_pos (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith) (by linarith))))

lemma bumpOne : bump 1 = 0 := by simp [bump,density,point,expNegInvGlue.zero]
lemma bumpQuarter : bump (1/4) = 0 := flat _ (by norm_num)
end
end OMA.S_mo_192210

namespace OMA.S_mo_192210
open Real Set intervalIntegral
noncomputable section

def mass (d : ℝ) := ∫ s in (1/4:ℝ)..1, bump s / (s-d)^2
def singular (d s : ℝ) := 1/(2*π)*deriv bump s/(s-d) - (1/π/(s-d)^2)*bump s

lemma cb : Continuous bump := smoothBump.continuous

lemma integrate (d : ℝ) (hd : ∀ s ∈ Icc (1/4:ℝ) 1, s-d ≠ 0) :
    IntervalIntegrable (singular d) MeasureTheory.volume (1/4) 1 ∧
    (∫ s in (1/4:ℝ)..1, singular d s) = (1/(2*π)-1/π)*mass d := by
  have hl : (1/4:ℝ) ≤ 1 := by norm_num
  let g (s : ℝ) := deriv bump s / (s-d) - bump s / (s-d)^2
  have cd : Continuous (deriv bump) := smoothBump.continuous_deriv (by simp)
  have c1 : ContinuousOn (fun s => bump s / (s-d)^2) (Icc (1/4:ℝ) 1) :=
    cb.continuousOn.div (by fun_prop) (fun s hs => pow_ne_zero _ (hd s hs))
  have cg : ContinuousOn g (Icc (1/4:ℝ) 1) :=
    (cd.continuousOn.div (by fun_prop) hd).sub c1
  have zero : (∫ s in (1/4:ℝ)..1, g s) = 0 := by
    have hg (s) (hs : s ∈ uIcc (1/4:ℝ) 1) :
        HasDerivAt (fun x => bump x / (x-d)) (g s) s := by
      rw [uIcc_of_le hl] at hs
      have n := hd s hs
      have f := (smoothBump.differentiable (by simp) s).hasDerivAt
      convert f.div ((hasDerivAt_id' s).sub_const d) n using 1 <;> first | rfl | (unfold g; field_simp)
    rw [integral_eq_sub_of_hasDerivAt hg (cg.intervalIntegrable_of_Icc hl)]
    simp only [bumpQuarter,bumpOne,zero_div,sub_zero]
  have e : singular d =
      fun s => (1/(2*π)-1/π) * (bump s / (s-d)^2) + 1/(2*π) * g s := by
    funext s
    unfold singular g
    ring
  have h1 := (c1.intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) hl).const_mul (1/(2*π)-1/π)
  have h2 := (cg.intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) hl).const_mul (1/(2*π))
  rw [e]
  refine ⟨h1.add h2,?_⟩
  unfold mass
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,zero,mul_zero,add_zero]

lemma mlt : mass 2 < mass 0 := by
  have h (d : ℝ) (hd : d=0 ∨ d=2) :
      ContinuousOn (fun s => bump s / (s-d)^2) (Icc (1/4:ℝ) 1) := by
    apply cb.continuousOn.div (by fun_prop)
    intro s hs
    apply pow_ne_zero
    rcases hd with rfl|rfl <;> linarith [hs.1,hs.2]
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (h 2 (.inr rfl)) (h 0 (.inl rfl))
  · intro s hs
    have hp : 0 < s := by linarith [hs.1]
    exact div_le_div_of_nonneg_left (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
      (by rw [sub_zero]; positivity) (by nlinarith [hs.2])
  · refine ⟨3/4,by norm_num,?_⟩
    exact div_lt_div_of_pos_left bumpPos (by norm_num) (by norm_num)

end
end OMA.S_mo_192210

namespace OMA.S_mo_192210
open Set Real intervalIntegral MeasureTheory
noncomputable section
variable (h₀ h₁ : ℝ → ℂ) (k : ℝ)

lemma missing (t u : ℝ) (h : t-u ∈ Ioo (-1:ℝ) (1/2)) :
    integrand h₀ h₁ k u t = 0 := by
  have hd : deriv (fun z => density (point (z-u))) t = 0 :=
    (deriv_comp_sub_const bump u t).trans (flatD _ h)
  have hb : density (point (t-u)) = 0 := flat _ ⟨h.1.le,h.2.le⟩
  simp [integrand,hd,hb]

lemma chartSub (s : ℝ) :
    integrand h₀ h₁ k 0 s - integrand h₀ h₁ k (3/4) (s-5/4) =
      ((singular 0 s - singular 2 s : ℝ) : ℂ) := by
  have he : s-5/4-3/4 = s-2 := by ring
  have hd (t u : ℝ) : deriv (fun z => density (point (z-u))) t = deriv bump (t-u) :=
    deriv_comp_sub_const bump u t
  simp only [integrand,hd]
  simp only [he,sub_self,sub_zero,repeatD,(repeatTwo s).1,(repeatTwo s).2,
    singular,bump]
  push_cast
  ring

lemma trim (u a b : ℝ) (left : -1 ≤ a) (mid : a ≤ b) (right : b ≤ 1)
    (h : IntervalIntegrable (integrand h₀ h₁ k u) volume (-1) 1)
    (outside : ∀ s ∈ Ioo (-1:ℝ) a ∪ Ioo b 1, s-u ∈ Ioo (-1:ℝ) (1/2)) :
    (∫ t in (-1:ℝ)..1, integrand h₀ h₁ k u t) = ∫ t in a..b, integrand h₀ h₁ k u t := by
  let f := integrand h₀ h₁ k u
  have small {x y : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ y) (h3 : y ≤ 1) :
      IntervalIntegrable f volume x y := by
    apply h.mono_set
    rw [uIcc_of_le h2,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc h1 h3
  have zeroL : (∫ t in (-1:ℝ)..a, f t) = ∫ _ in (-1:ℝ)..a, (0:ℂ) :=
    integral_congr_Ioo_of_le left fun t ht => missing _ _ _ _ _ (outside t (Or.inl ht))
  have zeroR : (∫ t in b..(1:ℝ), f t) = ∫ _ in b..(1:ℝ), (0:ℂ) :=
    integral_congr_Ioo_of_le right fun t ht => missing _ _ _ _ _ (outside t (Or.inr ht))
  change (∫ t in (-1:ℝ)..1, f t) = _
  rw [← integral_add_adjacent_intervals (small le_rfl (left.trans mid) right)
    (small (left.trans mid) right le_rfl),← integral_add_adjacent_intervals
    (small le_rfl left (mid.trans right)) (small left mid right), zeroL,zeroR]
  simp [f]

lemma moved (h : IntervalIntegrable (integrand h₀ h₁ k (3/4)) volume (-1) 1) :
    IntervalIntegrable (fun t => integrand h₀ h₁ k (3/4) (t-5/4)) volume (1/4) 1 ∧
    (∫ t in (-1:ℝ)..1, integrand h₀ h₁ k (3/4) t) =
    ∫ t in (1/4:ℝ)..1, integrand h₀ h₁ k (3/4) (t-5/4) := by
  constructor
  · apply (h.comp_sub_right (5/4)).mono_set
    rw [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1),
      uIcc_of_le (by norm_num : (-1:ℝ)+5/4 ≤ 1+5/4)]
    exact Icc_subset_Icc (by norm_num) (by norm_num)
  · rw [integral_comp_sub_right]
    apply trim _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) h
    rintro s (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith

end
end OMA.S_mo_192210

open OMA.S_mo_192210 Real Set MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_192210.main := by
  refine ⟨smoothDensity,tangent_speed,fun s hs => flat s ⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
  rintro k _ H J ⟨v,⟨h,l⟩,⟨h',r⟩⟩
  have e := (div_left_inj' (show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)).mp (l.symm.trans r)
  have h0 : IntervalIntegrable (integrand H J k 0) volume (1/4) 1 :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1),uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨h2,r2⟩ := moved H J k h'
  have r0 := trim H J k 0 (1/4) 1 (by norm_num) (by norm_num) le_rfl h
    (by rintro s (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith)
  rw [r0,r2] at e
  have zero := sub_eq_zero.mpr e
  rw [← intervalIntegral.integral_sub h0 h2] at zero
  simp only [chartSub, intervalIntegral.integral_ofReal, Complex.ofReal_eq_zero] at zero
  obtain ⟨i,j⟩ := integrate 0 (by intro s hs; linarith [hs.1])
  obtain ⟨p,q⟩ := integrate 2 (by intro s hs; linarith [hs.2])
  rw [intervalIntegral.integral_sub i p,j,q,← mul_sub] at zero
  have hpi := Real.pi_pos
  have z : (1:ℝ)/(2*π) - 1/π ≠ 0 := by field_simp; norm_num
  exact (mul_ne_zero z (sub_ne_zero.mpr mlt.ne')) zero
