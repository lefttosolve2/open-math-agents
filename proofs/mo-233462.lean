import OMAStatements.S_mo_233462
import Mathlib

open OMA.S_mo_233462 MeasureTheory Filter Set
open scoped Topology

namespace OMA.S_mo_233462

open Set MeasureTheory

lemma measurable_abs_rpow (a : ℝ) : Measurable (fun x : ℝ => |x| ^ a) := by
  have hf : Measurable (fun x : ℝ => if x = 0 then (0:ℝ)^a else Real.exp (Real.log |x| * a)) := by
    apply Measurable.ite (measurableSet_singleton 0)
    · exact measurable_const
    · exact Real.measurable_exp.comp ((Real.measurable_log.comp measurable_abs).mul_const a)
  convert hf using 1
  ext x
  by_cases hx : x=0
  · simp [hx]
  · simp only [if_neg hx]
    exact Real.rpow_def_of_pos (abs_pos.mpr hx) a

lemma kernel_first_bound (H K x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hK : K < 1) :
    (x*y) ^ (2*H-1) * (x^(2*H)+y^(2*H))^(K-2) ≤
      2^(K-2) * (x*y)^(H*K-1) := by
  have hx0 : 0 ≤ x := hx.le
  have hy0 : 0 ≤ y := hy.le
  have hp : 0 < (x*y)^H := Real.rpow_pos_of_pos (mul_pos hx hy) H
  have hxy : 2*(x*y)^H ≤ x^(2*H)+y^(2*H) := by
    have hh := sq_nonneg (x^H-y^H)
    rw [Real.mul_rpow hx0 hy0]
    rw [show 2*H = H*2 by ring, Real.rpow_mul hx0, Real.rpow_mul hy0]
    norm_num at hh ⊢
    nlinarith
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hp) hxy (by linarith : K-2 ≤ 0)
  have hc := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (mul_nonneg hx0 hy0) (2*H-1))
  have hident : (x*y) ^ (2*H-1) * (2*(x*y)^H)^(K-2) =
      2^(K-2) * (x*y)^(H*K-1) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, ← Real.rpow_mul (mul_nonneg hx0 hy0)]
    rw [show (x*y)^(2*H-1) * (2^(K-2) * (x*y)^(H*(K-2))) =
      2^(K-2) * ((x*y)^(2*H-1) * (x*y)^(H*(K-2))) by ring]
    rw [← Real.rpow_add (mul_pos hx hy)]
    congr 1
    ring
  exact hc.trans_eq hident

noncomputable def extKernel (H K : ℝ) (p : ℝ × ℝ) : ℝ :=
  |(|p.1*p.2|)^(2*H-1) * (|p.1|^(2*H)+|p.2|^(2*H))^(K-2) +
    (2*H*K-1) * |p.1-p.2|^(2*H*K-2)|

lemma extKernel_measurable (H K : ℝ) : Measurable (extKernel H K) := by
  have h1 := (measurable_abs_rpow (2*H-1)).comp (measurable_fst.mul measurable_snd)
  have hx : Measurable (fun p : ℝ × ℝ => |p.1|^(2*H)) := (measurable_abs_rpow (2*H)).comp measurable_fst
  have hy : Measurable (fun p : ℝ × ℝ => |p.2|^(2*H)) := (measurable_abs_rpow (2*H)).comp measurable_snd
  have hsum : Measurable (fun p : ℝ × ℝ => (|p.1|^(2*H)+|p.2|^(2*H))^(K-2)) := by
    have h := (measurable_abs_rpow (K-2)).comp (hx.add hy)
    convert h using 1
    ext p
    simp only [Function.comp_apply, Pi.add_apply]
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
  have hd := (measurable_abs_rpow (2*H*K-2)).comp (measurable_fst.sub measurable_snd)
  exact (h1.mul hsum |>.add (measurable_const.mul hd)).abs


open Filter
open scoped Topology

lemma tendsto_integral_exp_neg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f q : α → ℝ) (hf : Integrable f μ) (hq : Measurable q)
    (hqpos : ∀ᵐ x ∂μ, 0 < q x) :
    Tendsto (fun T : ℝ => ∫ x, Real.exp (-T*q x) * f x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun T x => Real.exp (-T*q x) * f x) (f := fun _ => 0) (fun x => ‖f x‖)
    ?_ ?_ hf.norm ?_
  · simpa using h
  · filter_upwards with T
    exact ((Real.measurable_exp.comp (measurable_const.mul hq)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    filter_upwards [hqpos] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-T * q x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    nlinarith [norm_nonneg (f x)]
  · filter_upwards [hqpos] with x hx
    have ht : Tendsto (fun T : ℝ => -T*q x) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hx).mpr tendsto_id) using 1
      ext T
      simp only [Function.comp_apply, id_eq]
      ring
    simpa using (Real.tendsto_exp_atBot.comp ht).mul_const (f x)

lemma kernel_scale (H K T x y : ℝ) (hT : 0 < T) :
    extKernel H K (T*x,T*y) = T^(2*H*K-2) * extKernel H K (x,y) := by
  have hT0 : 0 ≤ T := hT.le
  have hTpow : 0 ≤ T^(2*H) := Real.rpow_nonneg hT0 _
  have hpow1 : T^(2*H-1) * T^(2*H-1) * (T^(2*H))^(K-2) = T^(2*H*K-2) := by
    rw [← Real.rpow_mul hT0, ← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 1
    ring
  have hpow2 : T^(2*H*K-2) ≥ 0 := Real.rpow_nonneg hT0 _
  unfold extKernel
  simp only [Prod.fst, Prod.snd, abs_mul, abs_of_pos hT, show T*x-T*y=T*(x-y) by ring,
    Real.mul_rpow (mul_nonneg hT0 (abs_nonneg x)) (mul_nonneg hT0 (abs_nonneg y)),
    Real.mul_rpow hT0 (abs_nonneg x), Real.mul_rpow hT0 (abs_nonneg y),
    Real.mul_rpow hT0 (abs_nonneg (x-y))]
  have hsum : T^(2*H)*|x|^(2*H)+T^(2*H)*|y|^(2*H) =
      T^(2*H)*(|x|^(2*H)+|y|^(2*H)) := by ring
  rw [hsum, Real.mul_rpow hTpow (add_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg (abs_nonneg y) _))]
  conv_rhs => rw [← abs_of_nonneg hpow2, ← abs_mul]
  congr 1
  rw [Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  calc
    (T^(2*H-1)*|x|^(2*H-1))*(T^(2*H-1)*|y|^(2*H-1)) *
        ((T^(2*H))^(K-2)*(|x|^(2*H)+|y|^(2*H))^(K-2)) +
          (2*H*K-1)*(T^(2*H*K-2)*|x-y|^(2*H*K-2)) =
      (T^(2*H-1)*T^(2*H-1)*(T^(2*H))^(K-2)) *
        (|x|^(2*H-1)*|y|^(2*H-1)*(|x|^(2*H)+|y|^(2*H))^(K-2)) +
          T^(2*H*K-2)*((2*H*K-1)*|x-y|^(2*H*K-2)) := by ring
    _ = T^(2*H*K-2) *
        (|x|^(2*H-1)*|y|^(2*H-1)*(|x|^(2*H)+|y|^(2*H))^(K-2)+
          (2*H*K-1)*|x-y|^(2*H*K-2)) := by rw [hpow1]; ring

lemma integrable_abs_power_general (a : ℝ) (ha : -1 < a) (R : ℝ) :
    IntegrableOn (fun x : ℝ => |x|^a) (Icc (-R) R) := by
  have loc : LocallyIntegrable (fun x : ℝ => |x|^a) volume := by
    apply locallyIntegrable_of_norm_le_rpow (μ := volume) (E := ℝ) (C := 1) (α := -a) (by simp)
    · norm_num; linarith
    · filter_upwards with x
      simp only [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]; rfl
    · have hm : AEStronglyMeasurable (fun x : ℝ => Real.exp (Real.log |x| * a)) volume := by
        exact (Real.measurable_exp.comp ((Real.measurable_log.comp measurable_abs).mul_const a)).aestronglyMeasurable
      apply hm.congr
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
      exact (Real.rpow_def_of_pos (abs_pos.mpr hx) a).symm
  exact (locallyIntegrable_iff.mp loc) _ isCompact_Icc

lemma integrable_diagonal_power_general (a : ℝ) (ha : -1 < a) (R : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => |p.2-p.1|^a)
      (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R) (volume.prod volume) := by
  have h1 : IntegrableOn (fun x : ℝ => |x|^a) (Icc (-R) R) := by
    have loc : LocallyIntegrable (fun x : ℝ => |x|^a) volume := by
      apply locallyIntegrable_of_norm_le_rpow (μ := volume) (E := ℝ) (C := 1) (α := -a) (by simp)
      · norm_num; linarith
      · filter_upwards with x
        simp only [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]; rfl
      · have hm : AEStronglyMeasurable (fun x : ℝ => Real.exp (Real.log |x| * a)) volume := by
          exact (Real.measurable_exp.comp ((Real.measurable_log.comp measurable_abs).mul_const a)).aestronglyMeasurable
        apply hm.congr
        filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
        exact (Real.rpow_def_of_pos (abs_pos.mpr hx) a).symm
    exact (locallyIntegrable_iff.mp loc) _ isCompact_Icc
  have hrect : IntegrableOn (fun p : ℝ × ℝ => |p.2|^a)
      (Icc (0:ℝ) R ×ˢ Icc (-R) R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact h1.comp_snd _
  have hpre : IntegrableOn (fun p : ℝ × ℝ => |p.2-p.1|^a)
      ((fun p : ℝ × ℝ => (p.1,p.2-p.1)) ⁻¹' (Icc (0:ℝ) R ×ˢ Icc (-R) R))
      (volume.prod volume) := by
    exact ((measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.shearSubRight ℝ).measurableEmbedding).mpr hrect
  apply hpre.mono_set
  intro p hp
  simp only [mem_preimage, mem_prod, mem_Icc] at hp ⊢
  constructor
  · exact hp.1
  · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]


lemma integrable_extKernel_general (H K R : ℝ) (hH : 0 < H) (hH1 : H < 1)
    (hK : 0 < K) (hK1 : K < 1) (hHK : 1 < 2*H*K) :
    IntegrableOn (extKernel H K) (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R) (volume.prod volume) := by
  have hprod : 0 < H*K := mul_pos hH hK
  have ha : -1 < H*K-1 := by linarith
  have hb : -1 < 2*H*K-2 := by linarith
  have hh : 0 < 2*H-1 := by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hK1.le)]
  have hi : IntegrableOn (fun x : ℝ => |x|^(H*K-1)) (Icc (0:ℝ) R) :=
    (integrable_abs_power_general (H*K-1) ha R).mono_set (by intro x hx; simp only [mem_Icc] at hx ⊢; constructor <;> linarith)
  have hij : IntegrableOn (fun p : ℝ × ℝ => |p.1|^(H*K-1) * |p.2|^(H*K-1))
      (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hi.mul_prod hi
  have hd := integrable_diagonal_power_general (2*H*K-2) hb R
  have hup := (hij.const_mul (2^(K-2))).add (hd.const_mul (2*H*K-1))
  apply hup.mono' (extKernel_measurable H K).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rcases hp with ⟨hx, hy⟩
  have hx0 : 0 ≤ p.1 := hx.1
  have hy0 : 0 ≤ p.2 := hy.1
  have hcoef : 0 ≤ 2*H*K-1 := by linarith
  have hd0 : 0 ≤ (2*H*K-1) * |p.2-p.1|^(2*H*K-2) :=
    mul_nonneg hcoef (Real.rpow_nonneg (abs_nonneg _) _)
  have hf0 : 0 ≤ (p.1*p.2)^(2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hx0 hy0) _) (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hy0 _)) _)
  have hfirst : (p.1*p.2)^(2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) ≤
      2^(K-2) * (p.1*p.2)^(H*K-1) := by
    rcases eq_or_lt_of_le hx0 with hxz | hxp
    · simp [← hxz, Real.zero_rpow (ne_of_gt hh)]; positivity
    rcases eq_or_lt_of_le hy0 with hyz | hyp
    · simp [← hyz, Real.zero_rpow (ne_of_gt hh)]; positivity
    exact kernel_first_bound H K p.1 p.2 hxp hyp hK1
  simp only [Pi.add_apply, Pi.mul_apply, extKernel, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg hx0, abs_of_nonneg hy0, abs_of_nonneg (mul_nonneg hx0 hy0), abs_sub_comm p.1 p.2]
  rw [abs_of_nonneg (add_nonneg hf0 hd0)]
  simp only [Real.mul_rpow hx0 hy0] at hfirst ⊢
  linarith

lemma integrable_kernel_box (H K T : ℝ) (hH : 0 < H) (hH1 : H < 1)
    (hK : 0 < K) (hK1 : K < 1) (hHK : 1 < 2*H*K) :
    IntegrableOn (kernel H K) (square T) (volume.prod volume) := by
  have h := integrable_extKernel_general H K T hH hH1 hK hK1 hHK
  apply h.congr_fun _ (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hx : 0 ≤ p.1 := hp.1.1
  have hy : 0 ≤ p.2 := hp.2.1
  simp [extKernel, kernel, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]

lemma integrable_original (H K θ T : ℝ) (hH : 0 < H) (hH1 : H < 1)
    (hK : 0 < K) (hK1 : K < 1) (hHK : 1 < 2*H*K) :
    IntegrableOn (integrand H K θ) (square T ×ˢ square T)
      ((volume.prod volume).prod (volume.prod volume)) := by
  have hk := integrable_kernel_box H K T hH hH1 hK hK1 hHK
  have h4 : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => kernel H K z.1 * kernel H K z.2)
      (square T ×ˢ square T) ((volume.prod volume).prod (volume.prod volume)) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hk.mul_prod hk
  have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (θ*(z.1.1-z.2.1)) * Real.exp (θ*(z.1.2-z.2.2))) := by fun_prop
  have hs : IsCompact (square T ×ˢ square T) := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  convert IntegrableOn.continuousOn_mul hc.continuousOn h4 hs using 1 <;> ext z <;> simp [integrand] <;> ring

noncomputable def limitKernel (H K : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  kernel H K z.1 * kernel H K z.2

def unitBox : Set ((ℝ × ℝ) × (ℝ × ℝ)) := square 1 ×ˢ square 1

def decay (θ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  θ * (2 - z.1.1 - z.1.2 + z.2.1 + z.2.2)

lemma limitKernel_integrable (H K : ℝ) (hH : 0 < H) (hH1 : H < 1)
    (hK : 0 < K) (hK1 : K < 1) (hHK : 1 < 2*H*K) :
    IntegrableOn (limitKernel H K) unitBox ((volume.prod volume).prod (volume.prod volume)) := by
  have hk := integrable_kernel_box H K 1 hH hH1 hK hK1 hHK
  rw [IntegrableOn, unitBox, ← Measure.prod_restrict]
  exact hk.mul_prod hk

lemma decay_pos_ae (θ : ℝ) (hθ : 0 < θ) :
    ∀ᵐ z ∂(((volume.prod volume).prod (volume.prod volume)).restrict unitBox), 0 < decay θ z := by
  have heq : (((volume.prod volume).prod (volume.prod volume)).restrict unitBox) =
      (((volume.prod volume).prod (volume.prod volume)).restrict
        ((Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1))) := by
    apply Measure.restrict_congr_set
    exact (Measure.set_prod_ae_eq (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
      (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)).symm
  rw [heq]
  filter_upwards [ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod
    (measurableSet_Ioo.prod measurableSet_Ioo))] with z hz
  simp only [mem_prod, mem_Ioo] at hz
  unfold decay
  apply mul_pos hθ
  linarith [hz.1.1.2, hz.1.2.2, hz.2.1.1, hz.2.2.1]

lemma normalized_limit (H K θ : ℝ) (hH : 0 < H) (hH1 : H < 1)
    (hK : 0 < K) (hK1 : K < 1) (hHK : 1 < 2*H*K) (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => ∫ z in unitBox, Real.exp (-T * decay θ z) * limitKernel H K z
      ∂((volume.prod volume).prod (volume.prod volume))) atTop (𝓝 0) := by
  apply tendsto_integral_exp_neg
  · exact limitKernel_integrable H K hH hH1 hK hK1 hHK
  · have hc : Continuous (decay θ) := by unfold decay; fun_prop
    exact hc.measurable
  · exact decay_pos_ae θ hθ

open scoped Pointwise

lemma box_scale (T : ℝ) (hT : 0 < T) : T • unitBox = square T ×ˢ square T := by
  unfold unitBox square
  rw [smul_set_prod, smul_set_prod]
  simp [LinearOrderedField.smul_Icc hT]

lemma kernel_scale_box (H K T : ℝ) (hT : 0 < T) (p : ℝ × ℝ) (hp : p ∈ square 1) :
    kernel H K (T • p) = T^(2*H*K-2) * kernel H K p := by
  have hx : 0 ≤ p.1 := hp.1.1
  have hy : 0 ≤ p.2 := hp.2.1
  have htx : 0 ≤ T*p.1 := mul_nonneg hT.le hx
  have hty : 0 ≤ T*p.2 := mul_nonneg hT.le hy
  have heq := kernel_scale H K T p.1 p.2 hT
  simpa [kernel, extKernel, abs_of_nonneg hx, abs_of_nonneg hy,
    abs_of_nonneg (mul_nonneg hx hy), abs_of_nonneg htx, abs_of_nonneg hty,
    abs_of_nonneg (mul_nonneg htx hty), Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using heq

lemma integrand_scale (H K θ T : ℝ) (hT : 0 < T) (z : (ℝ × ℝ) × (ℝ × ℝ))
    (hz : z ∈ unitBox) :
    integrand H K θ (T • z) =
      Real.exp (2*θ*T) * T^(4*H*K-4) *
        (Real.exp (-T * decay θ z) * limitKernel H K z) := by
  have ht := kernel_scale_box H K T hT z.1 hz.1
  have hs := kernel_scale_box H K T hT z.2 hz.2
  have hp : T^(2*H*K-2) * T^(2*H*K-2) = T^(4*H*K-4) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have he : Real.exp (θ*(T*z.1.1-T*z.2.1)) * Real.exp (θ*(T*z.1.2-T*z.2.2)) =
      Real.exp (2*θ*T) * Real.exp (-T * decay θ z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold decay
    ring
  simp only [integrand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ht, hs]
  rw [he]
  unfold limitKernel
  calc
    (Real.exp (2*θ*T) * Real.exp (-T*decay θ z)) *
        (T^(2*H*K-2)*kernel H K z.1) * (T^(2*H*K-2)*kernel H K z.2) =
      Real.exp (2*θ*T) * (T^(2*H*K-2)*T^(2*H*K-2)) *
        (Real.exp (-T*decay θ z) * (kernel H K z.1 * kernel H K z.2)) := by ring
    _ = _ := by rw [hp]

lemma integralValue_scaled (H K θ σ C T : ℝ) (hT : 0 < T) :
    integralValue H K θ σ C T = (σ^4*C^2/4) *
      ∫ z in unitBox, Real.exp (-T * decay θ z) * limitKernel H K z
        ∂((volume.prod volume).prod (volume.prod volume)) := by
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod (volume.prod volume)
  letI : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  letI : μ.IsAddHaarMeasure := by
    dsimp [μ]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hscale := Measure.setIntegral_comp_smul_of_pos μ (integrand H K θ) unitBox hT
  rw [box_scale T hT] at hscale
  simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd, smul_eq_mul] at hscale
  have hscaled : (∫ z in unitBox, integrand H K θ (T • z) ∂μ) =
      (Real.exp (2*θ*T) * T^(4*H*K-4)) *
        ∫ z in unitBox, Real.exp (-T*decay θ z) * limitKernel H K z ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Icc).prod
      (measurableSet_Icc.prod measurableSet_Icc))
    exact fun z hz => integrand_scale H K θ T hT z hz
  have hp : T^4 * T^(4*H*K-4) = T^(4*H*K) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hT]
    congr 1
    ring
  have hTpow : T^(4*H*K) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hT _)
  have hT4 : T^4 ≠ 0 := pow_ne_zero 4 hT.ne'
  have hexp : Real.exp (2*θ*T) ≠ 0 := ne_of_gt (Real.exp_pos _)
  unfold integralValue
  change (σ^4*C^2)/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
    (∫ z in square T ×ˢ square T, integrand H K θ z ∂μ) = _
  rw [hscaled] at hscale
  field_simp at hscale
  rw [← hscale]
  have hp' : T^4 * T^(4*(H*K-1)) = T^(4*H*K) := by
    convert hp using 1 <;> congr 1 <;> ring
  field_simp
  rw [← hp']
  ring

end OMA.S_mo_233462

theorem OMA.solution : type_of% OMA.S_mo_233462.main := by
  intro H K θ σ C hH hH1 hK hK1 hHK hθ
  refine ⟨fun T _ => integrable_original H K θ T hH hH1 hK hK1 hHK, ⟨0, ?_⟩⟩
  have ht := (normalized_limit H K θ hH hH1 hK hK1 hHK hθ).const_mul (σ^4*C^2/4)
  have ht' : Tendsto (fun T : ℝ => (σ^4*C^2/4) *
      ∫ z in unitBox, Real.exp (-T*decay θ z) * limitKernel H K z
        ∂((volume.prod volume).prod (volume.prod volume))) atTop (𝓝 0) := by simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (integralValue_scaled H K θ σ C T hT).symm
