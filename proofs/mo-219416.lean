import OMAStatements.S_mo_219416

open MeasureTheory Set Filter
open scoped Topology
namespace ClampedGreen
noncomputable def g (s t : ℝ) : ℝ :=
  min s t - s*t - s*(1-s)^2 + s*(1-s)*(1-2*s)*t
noncomputable def poly (C D t x : ℝ) : ℝ :=
  C*x+D-x*(1-x)^2+x*(1-x)*(1-2*x)*t
lemma poly_deriv (C D t x : ℝ) : HasDerivAt (poly C D t)
    (C-(1-x)^2+2*x*(1-x)+((1-2*x)^2-2*x*(1-x))*t) x := by
  have hi := hasDerivAt_id x
  have hj := (hasDerivAt_const x (1:ℝ)).sub hi
  have hk := (hasDerivAt_const x (1:ℝ)).sub (hi.const_mul 2)
  convert! (((hi.const_mul C).add_const D).sub (hi.mul (hj.pow 2))).add
    (((hi.mul hj).mul hk).mul_const t) using 1 <;> dsimp [poly] <;> ring
lemma int_affine (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (a b C D : ℝ) :
    (∫ t in a..b, (C*t+D)*(-deriv (deriv f) t)) =
      (C*f b-(C*b+D)*deriv f b)-(C*f a-(C*a+D)*deriv f a) := by
  have hc2 : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from hf.deriv').continuous_deriv_one
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => C*f t-(C*t+D)*deriv f t)
  · intro x hx
    convert! (((hf.differentiable (by norm_num) x).hasDerivAt.const_mul C).sub
      ((((hasDerivAt_id x).const_mul C).add_const D).mul
        (hf.differentiable_deriv_two x).hasDerivAt)) using 1 <;> dsimp only [id] <;> ring
  · exact (((continuous_const.mul continuous_id).add continuous_const).mul
      hc2.neg).intervalIntegrable a b
lemma representation (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0=0) (hf1 : f 1=0) (hd0 : deriv f 0=0) (hd1 : deriv f 1=0)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    f s=∫ t in (0:ℝ)..1, g s t*(-deriv (deriv f) t) := by
  let A := s*(1-s)^2
  let B := s*(1-s)*(1-2*s)
  have hc2 : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from hf.deriv').continuous_deriv_one
  have hc : Continuous (fun t => g s t*(-deriv (deriv f) t)) := by
    unfold g
    fun_prop
  have hl : (∫ t in (0:ℝ)..s, g s t*(-deriv (deriv f) t)) =
      (1-s+B)*f s-((1-s+B)*s-A)*deriv f s := by
    calc
      _ = ∫ t in (0:ℝ)..s, ((1-s+B)*t-A)*(-deriv (deriv f) t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hts : t ≤ s := (show t∈Icc 0 s from (uIcc_of_le hs.1) ▸ ht).2
        change (min s t-s*t-s*(1-s)^2+s*(1-s)*(1-2*s)*t)*(-deriv (deriv f) t) = _
        rw [min_eq_right hts]
        dsimp [A,B]
        congr 1
        ring
      _ = _ := by simpa [hf0,hd0,sub_eq_add_neg] using int_affine f hf 0 s (1-s+B) (-A)
  have hr : (∫ t in s..(1:ℝ), g s t*(-deriv (deriv f) t)) =
      -((B-s)*f s-((B-s)*s+s-A)*deriv f s) := by
    calc
      _ = ∫ t in s..(1:ℝ), ((B-s)*t+(s-A))*(-deriv (deriv f) t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hst : s ≤ t := (show t∈Icc s 1 from (uIcc_of_le hs.2) ▸ ht).1
        change (min s t-s*t-s*(1-s)^2+s*(1-s)*(1-2*s)*t)*(-deriv (deriv f) t) = _
        rw [min_eq_left hst]
        dsimp [A,B]
        congr 1
        ring
      _ = _ := by
        have h := int_affine f hf s 1 (B-s) (s-A)
        simp only [hf1,hd1,mul_zero,sub_self,zero_sub] at h
        convert h using 1 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s 1)
  rw [hl,hr] at hsplit
  nlinarith only [hsplit]
lemma boundary (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    g 0 t=0 ∧ g 1 t=0 ∧
    HasDerivWithinAt (fun s=>g s t) 0 (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun s=>g s t) 0 (Icc 0 1) 1 := by
  refine ⟨by simp [g,min_eq_left ht.1.le],by simp [g,min_eq_right ht.2.le],?_,?_⟩
  · have hd : HasDerivAt (poly (1-t) 0 t) 0 0 := by
      convert! poly_deriv (1-t) 0 t 0 using 1 <;> norm_num <;> ring
    apply (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [eventually_lt_nhds ht.1] with x hx
    dsimp [g,poly]
    rw [min_eq_left hx.le]
    ring
  · have hd : HasDerivAt (poly (-t) t t) 0 1 := by
      convert! poly_deriv (-t) t t 1 using 1 <;> norm_num <;> ring
    apply (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [eventually_gt_nhds ht.2] with x hx
    dsimp [g,poly]
    rw [min_eq_right hx.le]
    ring
lemma whole : ∃ G : ℝ → ℝ → ℝ,
    (∀ s t : ℝ, G s t=min s t-s*t-s*(1-s)^2+s*(1-s)*(1-2*s)*t) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0=0 → f 1=0 → deriv f 0=0 → deriv f 1=0 →
      ∀ s∈Icc (0:ℝ) 1, f s=∫ t in (0:ℝ)..1,G s t*(-deriv (deriv f) t)) ∧
    (∀ t∈Ioo (0:ℝ) 1, G 0 t=0 ∧ G 1 t=0 ∧
      HasDerivWithinAt (fun s=>G s t) 0 (Icc 0 1) 0 ∧
      HasDerivWithinAt (fun s=>G s t) 0 (Icc 0 1) 1) := by
  exact ⟨g,fun _ _=>rfl,representation,boundary⟩
end ClampedGreen

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := ClampedGreen.whole
