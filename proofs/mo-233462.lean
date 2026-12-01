import OMAStatements.S_mo_233462
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

namespace Mo233462Proof

private lemma kernel_nonneg (H K : ℝ) (p : ℝ × ℝ) :
    0 ≤ OMA.S_mo_233462.kernel H K p :=
  abs_nonneg _

private lemma measurable_kernel (H K : ℝ) :
    Measurable (OMA.S_mo_233462.kernel H K) := by
  unfold OMA.S_mo_233462.kernel
  have h1 : Measurable fun p : ℝ × ℝ => (p.1 * p.2) ^ (2 * H - 1) :=
    (measurable_fst.mul measurable_snd).pow_const _
  have h2 : Measurable fun p : ℝ × ℝ => (p.1 ^ (2 * H) + p.2 ^ (2 * H)) ^ (K - 2) :=
    ((measurable_fst.pow_const _).add (measurable_snd.pow_const _)).pow_const _
  have h3 : Measurable fun p : ℝ × ℝ => (2 * H * K - 1) * |p.1 - p.2| ^ (2 * H * K - 2) :=
    measurable_const.mul ((measurable_fst.sub measurable_snd).abs.pow_const _)
  exact ((h1.mul h2).add h3).abs

private lemma kernel_le_pos {H K x y : ℝ}
    (hK : K < 1) (hHK : 1 < 2 * H * K) (hx : 0 < x) (hy : 0 < y) :
    OMA.S_mo_233462.kernel H K (x, y) ≤
      2 ^ (K - 2) * (x ^ (H * K - 1) * y ^ (H * K - 1)) +
        (2 * H * K - 1) * |x - y| ^ (2 * H * K - 2) := by
  have hx2 : (x ^ H) ^ 2 = x ^ (2 * H) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  have hy2 : (y ^ H) ^ 2 = y ^ (2 * H) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1; push_cast; ring
  have hxyH : (x * y) ^ H = x ^ H * y ^ H := Real.mul_rpow hx.le hy.le
  have hamgm : 2 * (x * y) ^ H ≤ x ^ (2 * H) + y ^ (2 * H) := by
    nlinarith [sq_nonneg (x ^ H - y ^ H), hx2, hy2, hxyH]
  have hK2 : K - 2 ≤ 0 := by linarith
  have hpow : (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2) ≤ (2 * (x * y) ^ H) ^ (K - 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hamgm hK2
  have hrhs : (2 * (x * y) ^ H) ^ (K - 2) = 2 ^ (K - 2) * (x * y) ^ (H * (K - 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  have hterm1 :
      (x * y) ^ (2 * H - 1) * (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2) ≤
        2 ^ (K - 2) * (x ^ (H * K - 1) * y ^ (H * K - 1)) := by
    calc (x * y) ^ (2 * H - 1) * (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2)
        ≤ (x * y) ^ (2 * H - 1) * (2 ^ (K - 2) * (x * y) ^ (H * (K - 2))) :=
          mul_le_mul_of_nonneg_left (hrhs ▸ hpow) (Real.rpow_nonneg (by positivity) _)
      _ = 2 ^ (K - 2) * ((x * y) ^ (2 * H - 1) * (x * y) ^ (H * (K - 2))) := by ring
      _ = 2 ^ (K - 2) * (x * y) ^ (H * K - 1) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2; ring
      _ = 2 ^ (K - 2) * (x ^ (H * K - 1) * y ^ (H * K - 1)) := by
          rw [Real.mul_rpow hx.le hy.le]
  have hnn1 : 0 ≤ (x * y) ^ (2 * H - 1) * (x ^ (2 * H) + y ^ (2 * H)) ^ (K - 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hnn2 : 0 ≤ (2 * H * K - 1) * |x - y| ^ (2 * H * K - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [OMA.S_mo_233462.kernel, abs_of_nonneg (add_nonneg hnn1 hnn2)]
  linarith

private lemma integrableOn_rpow_Icc {α T : ℝ} (hα : -1 < α) (hT : 0 < T) :
    IntegrableOn (fun x : ℝ => x ^ α) (Icc 0 T) volume ∧
      ∫ x in Icc 0 T, x ^ α = T ^ (α + 1) / (α + 1) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ α) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hint_Ioc : IntegrableOn (fun x : ℝ => x ^ α) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint
  refine ⟨hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm, ?_⟩
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_abs_rpow_Icc {R β : ℝ} (hR : 0 < R) (hβ : -1 < β) :
    IntervalIntegrable (fun u : ℝ => |u| ^ β) volume (-R) R ∧
      ∫ u in (-R)..R, |u| ^ β = 2 * R ^ (β + 1) / (β + 1) := by
  have hpos_int : IntervalIntegrable (fun u : ℝ => |u| ^ β) volume 0 R := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) hβ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at h1 ⊢
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioc
    rw [abs_of_pos hu.1]
  have hpos_val : ∫ u in (0 : ℝ)..R, |u| ^ β = R ^ (β + 1) / (β + 1) := by
    rw [intervalIntegral.integral_of_le hR.le]
    have hcongr : ∫ u in Ioc (0 : ℝ) R, |u| ^ β = ∫ u in Ioc (0 : ℝ) R, u ^ β :=
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => by rw [abs_of_pos hu.1])
    rw [hcongr, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith), sub_zero]
  have hneg_int : IntervalIntegrable (fun u : ℝ => |u| ^ β) volume (-R) 0 := by
    have h1 := (hpos_int.comp_sub_left (0 : ℝ)).symm
    have h2 : IntervalIntegrable (fun u : ℝ => |0 - u| ^ β) volume (-R) 0 := by
      simpa only [sub_zero, zero_sub] using h1
    exact h2.congr (fun u _ => by simp only [zero_sub, abs_neg])
  have hneg_val : ∫ u in (-R)..(0 : ℝ), |u| ^ β = R ^ (β + 1) / (β + 1) := by
    have h1 : ∫ u in (-R)..(0 : ℝ), |u| ^ β = ∫ u in (-R)..(0 : ℝ), |-u| ^ β := by
      simp only [abs_neg]
    rw [h1, intervalIntegral.integral_comp_neg (f := fun u : ℝ => |u| ^ β)]
    simpa only [neg_zero, neg_neg] using hpos_val
  refine ⟨hneg_int.trans hpos_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int, hneg_val, hpos_val]
  ring

private lemma integrableOn_abs_sub_rpow_Icc (x : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : -1 < β) :
    IntegrableOn (fun y : ℝ => |x - y| ^ β) (Icc (x - R) (x + R)) volume ∧
      ∫ y in Icc (x - R) (x + R), |x - y| ^ β = 2 * R ^ (β + 1) / (β + 1) := by
  have ⟨habs_int, habs_val⟩ := integrableOn_abs_rpow_Icc hR hβ
  have hsub_int : IntervalIntegrable (fun y : ℝ => |x - y| ^ β) volume (x - R) (x + R) := by
    have h1 := (habs_int.comp_sub_left x).symm
    have hhi : x - -R = x + R := by ring
    simpa only [hhi] using h1
  have hle : x - R ≤ x + R := by linarith
  have hint_Ioc : IntegrableOn (fun y : ℝ => |x - y| ^ β) (Ioc (x - R) (x + R)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hsub_int
  refine ⟨hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm, ?_⟩
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => |u| ^ β) x]
  have hlo : x - (x + R) = -R := by ring
  have hhi : x - (x - R) = R := by ring
  rw [hlo, hhi, habs_val]

private lemma integrableOn_exp_neg_Icc {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    IntegrableOn (fun u : ℝ => Real.exp (-θ * u)) (Icc 0 T) volume ∧
      ∫ u in Icc 0 T, Real.exp (-θ * u) ≤ 1 / θ := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc, ?_⟩
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hθ.ne'),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  have hexp_pos : 0 < Real.exp (-θ * T) := Real.exp_pos _
  have hcalc : (-θ)⁻¹ * (Real.exp (-θ * T) - 1) = (1 - Real.exp (-θ * T)) / θ := by
    field_simp [hθ.ne']; ring
  rw [hcalc]
  exact div_le_div_of_nonneg_right (by linarith) hθ.le

private lemma integrableOn_abs_sub_rpow_square {T β : ℝ} (hT : 0 < T) (hβ : -1 < β) :
    IntegrableOn (fun p : ℝ × ℝ => |p.1 - p.2| ^ β) (OMA.S_mo_233462.square T)
      (volume.prod volume) ∧
      ∫ p in OMA.S_mo_233462.square T, |p.1 - p.2| ^ β ∂(volume.prod volume) ≤
        (2 / (β + 1)) * T ^ (β + 2) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |p.1 - p.2| ^ β)
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) :=
    ((measurable_fst.sub measurable_snd).abs.pow_const β).aestronglyMeasurable
  have hinner : ∀ x ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun y : ℝ => |x - y| ^ β) (Icc 0 T) volume ∧
        ∫ y in Icc 0 T, |x - y| ^ β ≤ 2 * T ^ (β + 1) / (β + 1) := by
    intro x hx
    have hsub : Icc (0 : ℝ) T ⊆ Icc (x - T) (x + T) := fun y hy =>
      ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have ⟨hbig_int, hbig_val⟩ := integrableOn_abs_sub_rpow_Icc x hT hβ
    refine ⟨hbig_int.mono_set hsub, ?_⟩
    calc ∫ y in Icc (0 : ℝ) T, |x - y| ^ β
        ≤ ∫ y in Icc (x - T) (x + T), |x - y| ^ β :=
          setIntegral_mono_set hbig_int
            (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallyLE
      _ = 2 * T ^ (β + 1) / (β + 1) := hbig_val
  have hprod_int : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ β)
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hinner x hx).1
    · have hconst : IntegrableOn (fun _ : ℝ => 2 * T ^ (β + 1) / (β + 1)) (Icc 0 T) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine hconst.mono' (hmeas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      have heq : (∫ y in Icc (0 : ℝ) T, ‖|x - y| ^ β‖) = ∫ y in Icc (0 : ℝ) T, |x - y| ^ β :=
        setIntegral_congr_fun measurableSet_Icc (fun y _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
      rw [heq]
      exact (hinner x hx).2
  have hsq_meas : (volume.prod volume).restrict (OMA.S_mo_233462.square T) =
      (volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T)) := by
    rw [OMA.S_mo_233462.square, Measure.prod_restrict]
  refine ⟨by rw [IntegrableOn, hsq_meas]; exact hprod_int, ?_⟩
  rw [hsq_meas, integral_prod _ hprod_int]
  have hbound_outer :
      ∫ x in Icc (0 : ℝ) T, (∫ y in Icc (0 : ℝ) T, |x - y| ^ β) ≤
        ∫ _ in Icc (0 : ℝ) T, (2 * T ^ (β + 1) / (β + 1)) := by
    refine setIntegral_mono_on (hprod_int.integral_prod_left)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (fun x hx => (hinner x hx).2)
  calc ∫ x in Icc (0 : ℝ) T, (∫ y in Icc (0 : ℝ) T, |x - y| ^ β)
      ≤ ∫ _ in Icc (0 : ℝ) T, (2 * T ^ (β + 1) / (β + 1)) := hbound_outer
    _ = T * (2 * T ^ (β + 1) / (β + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT.le, sub_zero]
    _ = (2 / (β + 1)) * (T ^ (1 : ℝ) * T ^ (β + 1)) := by rw [Real.rpow_one]; ring
    _ = (2 / (β + 1)) * T ^ (β + 2) := by
        rw [← Real.rpow_add hT]; congr 2; ring

private lemma ae_mem_Ioo_square {T : ℝ} :
    ∀ᵐ p ∂((volume.prod volume).restrict (OMA.S_mo_233462.square T)),
      p ∈ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T := by
  have hsq : (volume.prod volume).restrict (OMA.S_mo_233462.square T) =
      (volume.prod volume).restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T) := by
    rw [OMA.S_mo_233462.square, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [hsq]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma integrableOn_kernel_square {H K T : ℝ}
    (hK : K < 1) (hHK : 1 < 2 * H * K) (hT : 0 < T) :
    IntegrableOn (OMA.S_mo_233462.kernel H K) (OMA.S_mo_233462.square T)
      (volume.prod volume) ∧
      ∫ p in OMA.S_mo_233462.square T, OMA.S_mo_233462.kernel H K p ∂(volume.prod volume) ≤
        (2 ^ (K - 2) / (H * K) ^ 2 + 2) * T ^ (2 * H * K) := by
  have hα : -1 < H * K - 1 := by linarith
  have hβ : -1 < 2 * H * K - 2 := by linarith
  have ⟨hrpow_int, hrpow_val⟩ := integrableOn_rpow_Icc hα hT
  have ⟨hsub_int, hsub_val⟩ := integrableOn_abs_sub_rpow_square hT hβ
  have hprod_rpow_int : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1))
      (OMA.S_mo_233462.square T) (volume.prod volume) := by
    rw [IntegrableOn, OMA.S_mo_233462.square, ← Measure.prod_restrict]
    exact hrpow_int.mul_prod hrpow_int
  have hdom_int : IntegrableOn
      (fun p : ℝ × ℝ =>
        2 ^ (K - 2) * (p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1)) +
          (2 * H * K - 1) * |p.1 - p.2| ^ (2 * H * K - 2))
      (OMA.S_mo_233462.square T) (volume.prod volume) :=
    (hprod_rpow_int.const_mul _).add (hsub_int.const_mul _)
  have hae_le : ∀ᵐ p ∂((volume.prod volume).restrict (OMA.S_mo_233462.square T)),
      OMA.S_mo_233462.kernel H K p ≤
        2 ^ (K - 2) * (p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1)) +
          (2 * H * K - 1) * |p.1 - p.2| ^ (2 * H * K - 2) := by
    filter_upwards [ae_mem_Ioo_square] with p hp
    exact kernel_le_pos hK hHK hp.1.1 hp.2.1
  have hker_int : IntegrableOn (OMA.S_mo_233462.kernel H K) (OMA.S_mo_233462.square T)
      (volume.prod volume) := by
    refine hdom_int.mono' (measurable_kernel H K).aestronglyMeasurable ?_
    filter_upwards [hae_le] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg H K p)]
    exact hp
  refine ⟨hker_int, ?_⟩
  have hprod_val :
      ∫ p in OMA.S_mo_233462.square T, p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1) ∂(volume.prod volume) =
        T ^ (2 * H * K) / (H * K) ^ 2 := by
    rw [OMA.S_mo_233462.square,
      setIntegral_prod_mul (f := fun x : ℝ => x ^ (H * K - 1)) (g := fun y : ℝ => y ^ (H * K - 1)),
      hrpow_val]
    have hpow2 : T ^ (H * K - 1 + 1) * T ^ (H * K - 1 + 1) = T ^ (2 * H * K) := by
      rw [← Real.rpow_add hT]; congr 1; ring
    have h1 : H * K - 1 + 1 = H * K := by ring
    calc T ^ (H * K - 1 + 1) / (H * K - 1 + 1) * (T ^ (H * K - 1 + 1) / (H * K - 1 + 1))
        = (T ^ (H * K - 1 + 1) * T ^ (H * K - 1 + 1)) / (H * K - 1 + 1) ^ 2 := by ring
      _ = T ^ (2 * H * K) / (H * K) ^ 2 := by rw [hpow2, h1]
  have h2HK_sub_pos : 0 < 2 * H * K - 1 := by linarith
  have h2HK_eq : 2 * H * K - 2 + 1 = 2 * H * K - 1 := by ring
  have h2HK_eq2 : 2 * H * K - 2 + 2 = 2 * H * K := by ring
  calc ∫ p in OMA.S_mo_233462.square T, OMA.S_mo_233462.kernel H K p ∂(volume.prod volume)
      ≤ ∫ p in OMA.S_mo_233462.square T,
          (2 ^ (K - 2) * (p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1)) +
            (2 * H * K - 1) * |p.1 - p.2| ^ (2 * H * K - 2)) ∂(volume.prod volume) :=
        integral_mono_ae hker_int hdom_int hae_le
    _ = 2 ^ (K - 2) *
          (∫ p in OMA.S_mo_233462.square T, p.1 ^ (H * K - 1) * p.2 ^ (H * K - 1)
            ∂(volume.prod volume)) +
          (2 * H * K - 1) *
            (∫ p in OMA.S_mo_233462.square T, |p.1 - p.2| ^ (2 * H * K - 2)
              ∂(volume.prod volume)) := by
        rw [integral_add (hprod_rpow_int.const_mul _) (hsub_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (K - 2) * (T ^ (2 * H * K) / (H * K) ^ 2) +
          (2 * H * K - 1) * ((2 / (2 * H * K - 2 + 1)) * T ^ (2 * H * K - 2 + 2)) := by
        rw [hprod_val]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_val h2HK_sub_pos.le)
    _ = (2 ^ (K - 2) / (H * K) ^ 2 + 2) * T ^ (2 * H * K) := by
        rw [h2HK_eq, h2HK_eq2]
        have hmul : (2 * H * K - 1) * (2 / (2 * H * K - 1)) = 2 :=
          mul_div_cancel₀ 2 h2HK_sub_pos.ne'
        rw [← mul_assoc (2 * H * K - 1), hmul]
        ring

private lemma integral_exp_neg_mul_rpow_le {θ α T : ℝ}
    (hθ : 0 < θ) (hα_gt : -1 < α) (hα_lt : α < 0) (hT : 0 < T) :
    IntegrableOn (fun u : ℝ => Real.exp (-θ * u) * u ^ α) (Icc 0 T) volume ∧
      ∫ u in Icc 0 T, Real.exp (-θ * u) * u ^ α ≤ 1 / (α + 1) + 1 / θ := by
  have ⟨hrpow_int, _⟩ := integrableOn_rpow_Icc hα_gt hT
  have ⟨hexp_int, hexp_le⟩ := integrableOn_exp_neg_Icc hθ hT
  have ⟨hrpow1_int, hrpow1_val⟩ := integrableOn_rpow_Icc hα_gt (by norm_num : (0 : ℝ) < 1)
  have hf_int : IntegrableOn (fun u : ℝ => Real.exp (-θ * u) * u ^ α) (Icc 0 T) volume := by
    refine hrpow_int.mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_id.pow_const α)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1 _))]
    have hexp1 : Real.exp (-θ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    calc Real.exp (-θ * u) * u ^ α ≤ 1 * u ^ α :=
          mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg hu.1 _)
      _ = u ^ α := one_mul _
  refine ⟨hf_int, ?_⟩
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun u => u ^ α)
  have hg_int : IntegrableOn g (Icc 0 T) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Icc]
    exact hrpow1_int.mono_set inter_subset_left
  have hle_pt : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) T)),
      Real.exp (-θ * u) * u ^ α ≤ g u + Real.exp (-θ * u) := by
    have hIoo : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) T)), u ∈ Ioo (0 : ℝ) T := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hIoo] with u hu
    by_cases hu1 : u ≤ 1
    · have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu1⟩
      have hexp1 : Real.exp (-θ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      have hterm : Real.exp (-θ * u) * u ^ α ≤ u ^ α := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg hu.1.le _)
      have hgu : g u = u ^ α := indicator_of_mem hmem _
      linarith [Real.exp_pos (-θ * u)]
    · push Not at hu1
      have hrpow_le1 : u ^ α ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hu1.le hα_lt.le
      have hterm : Real.exp (-θ * u) * u ^ α ≤ Real.exp (-θ * u) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le1 (Real.exp_pos _).le
      have hg_nn : 0 ≤ g u := indicator_nonneg (fun x hx => Real.rpow_nonneg hx.1 _) u
      linarith
  have hg_le : ∫ u in Icc (0 : ℝ) T, g u ≤ 1 / (α + 1) := by
    rw [setIntegral_indicator measurableSet_Icc]
    calc ∫ u in Icc (0 : ℝ) T ∩ Icc (0 : ℝ) 1, u ^ α
        ≤ ∫ u in Icc (0 : ℝ) 1, u ^ α :=
          setIntegral_mono_set hrpow1_int
            (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => Real.rpow_nonneg hu.1 _)
            inter_subset_right.eventuallyLE
      _ = 1 / (α + 1) := by rw [hrpow1_val, Real.one_rpow]
  calc ∫ u in Icc (0 : ℝ) T, Real.exp (-θ * u) * u ^ α
      ≤ ∫ u in Icc (0 : ℝ) T, (g u + Real.exp (-θ * u)) :=
        integral_mono_ae hf_int (hg_int.add hexp_int) hle_pt
    _ = (∫ u in Icc (0 : ℝ) T, g u) + ∫ u in Icc (0 : ℝ) T, Real.exp (-θ * u) :=
        integral_add hg_int hexp_int
    _ ≤ 1 / (α + 1) + 1 / θ := add_le_add hg_le hexp_le

private lemma integral_exp_neg_mul_abs_sub_rpow_le {θ β T : ℝ}
    (hθ : 0 < θ) (hβ_gt : -1 < β) (hβ_lt : β < 0) (hT : 0 < T) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp (-θ * (p.1 + p.2)) * |p.1 - p.2| ^ β)
      (OMA.S_mo_233462.square T) (volume.prod volume) ∧
      ∫ p in OMA.S_mo_233462.square T,
          Real.exp (-θ * (p.1 + p.2)) * |p.1 - p.2| ^ β ∂(volume.prod volume) ≤
        (2 / (β + 1) + 1 / θ) * (1 / θ) := by
  have ⟨hsub_int, _⟩ := integrableOn_abs_sub_rpow_square hT hβ_gt
  have ⟨hexp_int, hexp_le⟩ := integrableOn_exp_neg_Icc hθ hT
  have hmeas_f : Measurable fun p : ℝ × ℝ => Real.exp (-θ * (p.1 + p.2)) * |p.1 - p.2| ^ β :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_fst.add measurable_snd))).mul
      ((measurable_fst.sub measurable_snd).abs.pow_const β)
  have hf_int : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-θ * (p.1 + p.2)) * |p.1 - p.2| ^ β)
      (OMA.S_mo_233462.square T) (volume.prod volume) := by
    refine hsub_int.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
    have hexp1 : Real.exp (-θ * (p.1 + p.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hp.1.1, hp.2.1])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨hf_int, ?_⟩
  have hinner_bound : ∀ x ∈ Icc (0 : ℝ) T,
      ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * y) * |x - y| ^ β ≤ 2 / (β + 1) + 1 / θ := by
    intro x hx
    have ⟨hbig_int, hbig_val⟩ := integrableOn_abs_sub_rpow_Icc x (by norm_num : (0 : ℝ) < 1) hβ_gt
    have ⟨hsub_x, _⟩ := integrableOn_abs_sub_rpow_Icc x hT hβ_gt
    have hsub_set : Icc (0 : ℝ) T ⊆ Icc (x - T) (x + T) := fun y hy =>
      ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have hy_int : IntegrableOn (fun y : ℝ => Real.exp (-θ * y) * |x - y| ^ β) (Icc 0 T) volume := by
      refine (hsub_x.mono_set hsub_set).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((measurable_const.sub measurable_id).abs.pow_const β)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
      have hexp1 : Real.exp (-θ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg (abs_nonneg _) _)
    let g : ℝ → ℝ := (Icc (x - 1) (x + 1)).indicator (fun y => |x - y| ^ β)
    have hg_int : IntegrableOn g (Icc 0 T) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Icc]
      exact hbig_int.mono_set inter_subset_left
    have hpt : ∀ y ∈ Icc (0 : ℝ) T, Real.exp (-θ * y) * |x - y| ^ β ≤ g y + Real.exp (-θ * y) := by
      intro y hy
      by_cases hxy : |x - y| ≤ 1
      · have hmem : y ∈ Icc (x - 1) (x + 1) := by
          rw [abs_le] at hxy
          exact ⟨by linarith, by linarith⟩
        have hexp1 : Real.exp (-θ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
        have hterm : Real.exp (-θ * y) * |x - y| ^ β ≤ |x - y| ^ β := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg (abs_nonneg _) _)
        have hgy : g y = |x - y| ^ β := indicator_of_mem hmem _
        linarith [Real.exp_pos (-θ * y)]
      · push Not at hxy
        have hrpow_le1 : |x - y| ^ β ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hxy.le hβ_lt.le
        have hterm : Real.exp (-θ * y) * |x - y| ^ β ≤ Real.exp (-θ * y) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le1 (Real.exp_pos _).le
        have hg_nn : 0 ≤ g y := indicator_nonneg (fun z _ => Real.rpow_nonneg (abs_nonneg _) _) y
        linarith
    have hg_le : ∫ y in Icc (0 : ℝ) T, g y ≤ 2 / (β + 1) := by
      rw [setIntegral_indicator measurableSet_Icc]
      calc ∫ y in Icc (0 : ℝ) T ∩ Icc (x - 1) (x + 1), |x - y| ^ β
          ≤ ∫ y in Icc (x - 1) (x + 1), |x - y| ^ β :=
            setIntegral_mono_set hbig_int
              (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)
              inter_subset_right.eventuallyLE
        _ = 2 / (β + 1) := by rw [hbig_val, Real.one_rpow, mul_one]
    calc ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * y) * |x - y| ^ β
        ≤ ∫ y in Icc (0 : ℝ) T, (g y + Real.exp (-θ * y)) :=
          setIntegral_mono_on hy_int (hg_int.add hexp_int) measurableSet_Icc hpt
      _ = (∫ y in Icc (0 : ℝ) T, g y) + ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * y) :=
          integral_add hg_int hexp_int
      _ ≤ 2 / (β + 1) + 1 / θ := add_le_add hg_le hexp_le
  have hsq_meas : (volume.prod volume).restrict (OMA.S_mo_233462.square T) =
      (volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T)) := by
    rw [OMA.S_mo_233462.square, Measure.prod_restrict]
  have hf_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-θ * (p.1 + p.2)) * |p.1 - p.2| ^ β)
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) := by
    rwa [IntegrableOn, hsq_meas] at hf_int
  rw [hsq_meas, integral_prod _ hf_prod]
  have hsplit : ∀ x,
      ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * (x + y)) * |x - y| ^ β =
        Real.exp (-θ * x) * ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * y) * |x - y| ^ β := by
    intro x
    rw [← integral_const_mul]
    congr 1; ext y
    rw [mul_add, Real.exp_add]; ring
  calc ∫ x in Icc (0 : ℝ) T, ∫ y in Icc (0 : ℝ) T, Real.exp (-θ * (x + y)) * |x - y| ^ β
      ≤ ∫ x in Icc (0 : ℝ) T, Real.exp (-θ * x) * (2 / (β + 1) + 1 / θ) := by
        refine setIntegral_mono_on (hf_prod.integral_prod_left) (hexp_int.mul_const _)
          measurableSet_Icc (fun x hx => ?_)
        rw [hsplit x]
        exact mul_le_mul_of_nonneg_left (hinner_bound x hx) (Real.exp_pos _).le
    _ = (∫ x in Icc (0 : ℝ) T, Real.exp (-θ * x)) * (2 / (β + 1) + 1 / θ) :=
        integral_mul_const _ _
    _ ≤ (1 / θ) * (2 / (β + 1) + 1 / θ) :=
        mul_le_mul_of_nonneg_right hexp_le
          (add_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity))
    _ = (2 / (β + 1) + 1 / θ) * (1 / θ) := by ring

private noncomputable def fPlus (H K θ : ℝ) (t : ℝ × ℝ) : ℝ :=
  Real.exp (θ * (t.1 + t.2)) * OMA.S_mo_233462.kernel H K t

private noncomputable def fMinus (H K θ : ℝ) (s : ℝ × ℝ) : ℝ :=
  Real.exp (-θ * (s.1 + s.2)) * OMA.S_mo_233462.kernel H K s

private lemma integrand_eq_mul (H K θ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    OMA.S_mo_233462.integrand H K θ z = fPlus H K θ z.1 * fMinus H K θ z.2 := by
  unfold OMA.S_mo_233462.integrand fPlus fMinus
  have hexp :
      Real.exp (θ * (z.1.1 - z.2.1)) * Real.exp (θ * (z.1.2 - z.2.2)) =
        Real.exp (θ * (z.1.1 + z.1.2)) * Real.exp (-θ * (z.2.1 + z.2.2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp (θ * (z.1.1 - z.2.1)) * Real.exp (θ * (z.1.2 - z.2.2)) *
          OMA.S_mo_233462.kernel H K z.1 * OMA.S_mo_233462.kernel H K z.2
      = (Real.exp (θ * (z.1.1 + z.1.2)) * Real.exp (-θ * (z.2.1 + z.2.2))) *
          OMA.S_mo_233462.kernel H K z.1 * OMA.S_mo_233462.kernel H K z.2 := by rw [hexp]
    _ = (Real.exp (θ * (z.1.1 + z.1.2)) * OMA.S_mo_233462.kernel H K z.1) *
          (Real.exp (-θ * (z.2.1 + z.2.2)) * OMA.S_mo_233462.kernel H K z.2) := by ring

private lemma fPlus_integrable_and_bound {H K θ T : ℝ}
    (hK : K < 1) (hHK : 1 < 2 * H * K) (hθ : 0 < θ) (hT : 0 < T) :
    IntegrableOn (fPlus H K θ) (OMA.S_mo_233462.square T) (volume.prod volume) ∧
      ∫ t in OMA.S_mo_233462.square T, fPlus H K θ t ∂(volume.prod volume) ≤
        Real.exp (2 * θ * T) * ((2 ^ (K - 2) / (H * K) ^ 2 + 2) * T ^ (2 * H * K)) := by
  have ⟨hker_int, hker_le⟩ := integrableOn_kernel_square hK hHK hT
  have hmeas : Measurable (fPlus H K θ) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_fst.add measurable_snd))).mul
      (measurable_kernel H K)
  have hae_le : ∀ᵐ t ∂((volume.prod volume).restrict (OMA.S_mo_233462.square T)),
      fPlus H K θ t ≤ Real.exp (2 * θ * T) * OMA.S_mo_233462.kernel H K t := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with t ht
    unfold fPlus
    have hexp_le : Real.exp (θ * (t.1 + t.2)) ≤ Real.exp (2 * θ * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1.2, ht.2.2])
    exact mul_le_mul_of_nonneg_right hexp_le (kernel_nonneg H K t)
  have hf_int : IntegrableOn (fPlus H K θ) (OMA.S_mo_233462.square T) (volume.prod volume) := by
    refine (hker_int.const_mul (Real.exp (2 * θ * T))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fPlus H K θ t from
      mul_nonneg (Real.exp_pos _).le (kernel_nonneg H K t))]
    exact ht
  refine ⟨hf_int, ?_⟩
  calc ∫ t in OMA.S_mo_233462.square T, fPlus H K θ t ∂(volume.prod volume)
      ≤ ∫ t in OMA.S_mo_233462.square T,
          Real.exp (2 * θ * T) * OMA.S_mo_233462.kernel H K t ∂(volume.prod volume) :=
        integral_mono_ae hf_int (hker_int.const_mul _) hae_le
    _ = Real.exp (2 * θ * T) *
          ∫ t in OMA.S_mo_233462.square T, OMA.S_mo_233462.kernel H K t ∂(volume.prod volume) :=
        integral_const_mul _ _
    _ ≤ Real.exp (2 * θ * T) * ((2 ^ (K - 2) / (H * K) ^ 2 + 2) * T ^ (2 * H * K)) :=
        mul_le_mul_of_nonneg_left hker_le (Real.exp_pos _).le

private lemma fMinus_integrable_and_bound {H K θ T : ℝ}
    (hH : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : 1 < 2 * H * K) (hθ : 0 < θ) (hT : 0 < T) :
    IntegrableOn (fMinus H K θ) (OMA.S_mo_233462.square T) (volume.prod volume) ∧
      ∫ s in OMA.S_mo_233462.square T, fMinus H K θ s ∂(volume.prod volume) ≤
        2 ^ (K - 2) * (1 / (H * K) + 1 / θ) ^ 2 +
          (2 * H * K - 1) * ((2 / (2 * H * K - 1) + 1 / θ) * (1 / θ)) := by
  have ⟨hker_int, _⟩ := integrableOn_kernel_square hK1 hHK hT
  have hmeas : Measurable (fMinus H K θ) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_fst.add measurable_snd))).mul
      (measurable_kernel H K)
  have hf_int : IntegrableOn (fMinus H K θ) (OMA.S_mo_233462.square T) (volume.prod volume) := by
    refine hker_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with s hs
    unfold fMinus
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (kernel_nonneg H K s))]
    have hexp1 : Real.exp (-θ * (s.1 + s.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1.1, hs.2.1])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (kernel_nonneg H K s)
  refine ⟨hf_int, ?_⟩
  have hHK_lt1 : H * K < 1 := by nlinarith
  have hα_gt : -1 < H * K - 1 := by linarith
  have hα_lt : H * K - 1 < 0 := by linarith
  have hβ_gt : -1 < 2 * H * K - 2 := by linarith
  have hβ_lt : 2 * H * K - 2 < 0 := by linarith
  have ⟨hu_int, hu_le⟩ := integral_exp_neg_mul_rpow_le hθ hα_gt hα_lt hT
  have ⟨hv_int, hv_le⟩ := integral_exp_neg_mul_abs_sub_rpow_le hθ hβ_gt hβ_lt hT
  have hprod_u_int : IntegrableOn
      (fun s : ℝ × ℝ =>
        (Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1)))
      (OMA.S_mo_233462.square T) (volume.prod volume) := by
    rw [IntegrableOn, OMA.S_mo_233462.square, ← Measure.prod_restrict]
    exact hu_int.mul_prod hu_int
  have hdom_int : IntegrableOn
      (fun s : ℝ × ℝ =>
        2 ^ (K - 2) *
            ((Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))) +
          (2 * H * K - 1) * (Real.exp (-θ * (s.1 + s.2)) * |s.1 - s.2| ^ (2 * H * K - 2)))
      (OMA.S_mo_233462.square T) (volume.prod volume) :=
    (hprod_u_int.const_mul _).add (hv_int.const_mul _)
  have hae_le : ∀ᵐ s ∂((volume.prod volume).restrict (OMA.S_mo_233462.square T)),
      fMinus H K θ s ≤
        2 ^ (K - 2) *
            ((Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))) +
          (2 * H * K - 1) * (Real.exp (-θ * (s.1 + s.2)) * |s.1 - s.2| ^ (2 * H * K - 2)) := by
    filter_upwards [ae_mem_Ioo_square] with s hs
    have hker := kernel_le_pos hK1 hHK hs.1.1 hs.2.1
    have hexp_split : Real.exp (-θ * (s.1 + s.2)) = Real.exp (-θ * s.1) * Real.exp (-θ * s.2) := by
      rw [mul_add, Real.exp_add]
    unfold fMinus
    calc Real.exp (-θ * (s.1 + s.2)) * OMA.S_mo_233462.kernel H K s
        ≤ Real.exp (-θ * (s.1 + s.2)) *
            (2 ^ (K - 2) * (s.1 ^ (H * K - 1) * s.2 ^ (H * K - 1)) +
              (2 * H * K - 1) * |s.1 - s.2| ^ (2 * H * K - 2)) :=
          mul_le_mul_of_nonneg_left hker (Real.exp_pos _).le
      _ = 2 ^ (K - 2) *
            ((Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))) +
          (2 * H * K - 1) * (Real.exp (-θ * (s.1 + s.2)) * |s.1 - s.2| ^ (2 * H * K - 2)) := by
          rw [mul_add]; congr 1
          · rw [hexp_split]; ring
          · ring
  have hprod_u_le :
      ∫ s in OMA.S_mo_233462.square T,
          (Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))
          ∂(volume.prod volume) ≤
        (1 / (H * K) + 1 / θ) ^ 2 := by
    rw [OMA.S_mo_233462.square,
      setIntegral_prod_mul (f := fun u : ℝ => Real.exp (-θ * u) * u ^ (H * K - 1))
        (g := fun u : ℝ => Real.exp (-θ * u) * u ^ (H * K - 1)), ← sq]
    have hnn : 0 ≤ ∫ u in Icc (0 : ℝ) T, Real.exp (-θ * u) * u ^ (H * K - 1) :=
      setIntegral_nonneg measurableSet_Icc (fun u hu =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1 _))
    have h1 : H * K - 1 + 1 = H * K := by ring
    rw [h1] at hu_le
    exact pow_le_pow_left₀ hnn hu_le 2
  have h2HK_eq : 2 * H * K - 2 + 1 = 2 * H * K - 1 := by ring
  rw [h2HK_eq] at hv_le
  calc ∫ s in OMA.S_mo_233462.square T, fMinus H K θ s ∂(volume.prod volume)
      ≤ ∫ s in OMA.S_mo_233462.square T,
          (2 ^ (K - 2) *
              ((Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))) +
            (2 * H * K - 1) * (Real.exp (-θ * (s.1 + s.2)) * |s.1 - s.2| ^ (2 * H * K - 2)))
            ∂(volume.prod volume) :=
        integral_mono_ae hf_int hdom_int hae_le
    _ = 2 ^ (K - 2) *
          (∫ s in OMA.S_mo_233462.square T,
            (Real.exp (-θ * s.1) * s.1 ^ (H * K - 1)) * (Real.exp (-θ * s.2) * s.2 ^ (H * K - 1))
              ∂(volume.prod volume)) +
        (2 * H * K - 1) *
          (∫ s in OMA.S_mo_233462.square T,
            Real.exp (-θ * (s.1 + s.2)) * |s.1 - s.2| ^ (2 * H * K - 2)
              ∂(volume.prod volume)) := by
        rw [integral_add (hprod_u_int.const_mul _) (hv_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (K - 2) * (1 / (H * K) + 1 / θ) ^ 2 +
          (2 * H * K - 1) * ((2 / (2 * H * K - 1) + 1 / θ) * (1 / θ)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hprod_u_le (by positivity))
          (mul_le_mul_of_nonneg_left hv_le (by linarith))

end Mo233462Proof

theorem OMA.solution : type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH0 hH1 hK0 hK1 hHK hθ
  refine ⟨?_, ?_⟩
  · intro T hT
    have ⟨hp_int, _⟩ := Mo233462Proof.fPlus_integrable_and_bound hK1 hHK hθ hT
    have ⟨hm_int, _⟩ := Mo233462Proof.fMinus_integrable_and_bound hH0 hH1 hK0 hK1 hHK hθ hT
    have hprod : IntegrableOn
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Mo233462Proof.fPlus H K θ z.1 * Mo233462Proof.fMinus H K θ z.2)
        (OMA.S_mo_233462.square T ×ˢ OMA.S_mo_233462.square T)
        ((volume.prod volume).prod (volume.prod volume)) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hp_int.mul_prod hm_int
    exact hprod.congr (ae_of_all _ fun z => (Mo233462Proof.integrand_eq_mul H K θ z).symm)
  · refine ⟨0, ?_⟩
    set C₁ : ℝ := 2 ^ (K - 2) / (H * K) ^ 2 + 2
    set C₂ : ℝ := 2 ^ (K - 2) * (1 / (H * K) + 1 / θ) ^ 2 +
      (2 * H * K - 1) * ((2 / (2 * H * K - 1) + 1 / θ) * (1 / θ))
    set M : ℝ := (σ ^ 4 * C ^ 2 / 4) * C₁ * C₂
    have hlow : ∀ᶠ T : ℝ in atTop, 0 ≤ OMA.S_mo_233462.integralValue H K θ σ C T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      unfold OMA.S_mo_233462.integralValue
      refine mul_nonneg (by positivity) ?_
      refine setIntegral_nonneg
        ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))
        (fun z _ => ?_)
      rw [Mo233462Proof.integrand_eq_mul]
      exact mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Mo233462Proof.kernel_nonneg H K z.1))
        (mul_nonneg (Real.exp_pos _).le (Mo233462Proof.kernel_nonneg H K z.2))
    have hup : ∀ᶠ T : ℝ in atTop,
        OMA.S_mo_233462.integralValue H K θ σ C T ≤ M * T ^ (-(2 * H * K)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have ⟨_, hp_le⟩ := Mo233462Proof.fPlus_integrable_and_bound hK1 hHK hθ hT
      have ⟨_, hm_le⟩ := Mo233462Proof.fMinus_integrable_and_bound hH0 hH1 hK0 hK1 hHK hθ hT
      have hInt_eq :
          ∫ z in OMA.S_mo_233462.square T ×ˢ OMA.S_mo_233462.square T,
              OMA.S_mo_233462.integrand H K θ z ∂((volume.prod volume).prod (volume.prod volume)) =
            (∫ t in OMA.S_mo_233462.square T, Mo233462Proof.fPlus H K θ t ∂(volume.prod volume)) *
              (∫ s in OMA.S_mo_233462.square T, Mo233462Proof.fMinus H K θ s ∂(volume.prod volume)) := by
        have hcongr :
            ∫ z in OMA.S_mo_233462.square T ×ˢ OMA.S_mo_233462.square T,
                OMA.S_mo_233462.integrand H K θ z ∂((volume.prod volume).prod (volume.prod volume)) =
              ∫ z in OMA.S_mo_233462.square T ×ˢ OMA.S_mo_233462.square T,
                Mo233462Proof.fPlus H K θ z.1 * Mo233462Proof.fMinus H K θ z.2
                  ∂((volume.prod volume).prod (volume.prod volume)) :=
          integral_congr_ae (ae_of_all _ fun z => Mo233462Proof.integrand_eq_mul H K θ z)
        rw [hcongr, setIntegral_prod_mul]
      have hp_nn :
          0 ≤ ∫ t in OMA.S_mo_233462.square T, Mo233462Proof.fPlus H K θ t ∂(volume.prod volume) :=
        setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) (fun t _ =>
          mul_nonneg (Real.exp_pos _).le (Mo233462Proof.kernel_nonneg H K t))
      have hm_nn :
          0 ≤ ∫ s in OMA.S_mo_233462.square T, Mo233462Proof.fMinus H K θ s ∂(volume.prod volume) :=
        setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) (fun s _ =>
          mul_nonneg (Real.exp_pos _).le (Mo233462Proof.kernel_nonneg H K s))
      have hC₁_nn : 0 ≤ C₁ := by positivity
      have hprod_le :
          (∫ t in OMA.S_mo_233462.square T, Mo233462Proof.fPlus H K θ t ∂(volume.prod volume)) *
              (∫ s in OMA.S_mo_233462.square T, Mo233462Proof.fMinus H K θ s ∂(volume.prod volume)) ≤
            (Real.exp (2 * θ * T) * (C₁ * T ^ (2 * H * K))) * C₂ :=
        mul_le_mul hp_le hm_le hm_nn (by positivity)
      unfold OMA.S_mo_233462.integralValue
      rw [hInt_eq]
      have hpow4 : T ^ (4 * H * K) = T ^ (2 * H * K) * T ^ (2 * H * K) := by
        rw [← Real.rpow_add hT]; congr 1; ring
      have hexp_ne : Real.exp (2 * θ * T) ≠ 0 := (Real.exp_pos _).ne'
      have hT2_ne : T ^ (2 * H * K) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
      calc σ ^ 4 * C ^ 2 / (4 * T ^ (4 * H * K) * Real.exp (2 * θ * T)) *
              ((∫ t in OMA.S_mo_233462.square T, Mo233462Proof.fPlus H K θ t ∂(volume.prod volume)) *
                (∫ s in OMA.S_mo_233462.square T, Mo233462Proof.fMinus H K θ s ∂(volume.prod volume)))
          ≤ σ ^ 4 * C ^ 2 / (4 * T ^ (4 * H * K) * Real.exp (2 * θ * T)) *
              ((Real.exp (2 * θ * T) * (C₁ * T ^ (2 * H * K))) * C₂) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = M * (T ^ (2 * H * K))⁻¹ := by
            rw [hpow4]
            dsimp only [M]
            field_simp [hexp_ne, hT2_ne]
        _ = M * T ^ (-(2 * H * K)) := by rw [Real.rpow_neg hT.le]
    have hlim : Tendsto (fun T : ℝ => M * T ^ (-(2 * H * K))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T ^ (-(2 * H * K))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simpa only [mul_zero] using h1.const_mul M
    exact squeeze_zero' hlow hup hlim
