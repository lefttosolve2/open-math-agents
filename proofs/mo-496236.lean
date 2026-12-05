import OMAStatements.S_mo_496236
import Mathlib

/-!
# Proof for MathOverflow 496236: Change of rectifiable curves under a metric change

Proves `OMA.S_mo_496236.main` on the 1-dimensional manifold `M = EuclideanSpace ℝ (Fin 1)`:
- `m₀` is the standard Euclidean metric on `M`.
- `mCube` is the pullback of the Euclidean metric on `ℝ` via the cube homeomorphism
  `psiHomeo x = (x 0) ^ 3`.
- Both `m₀` and `mCube` are complete and induce the manifold topology `t`, and `L = clen mCube`
  is a Burago–Burago–Ivanov length structure on `m₀`-rectifiable curves whose intrinsic metric
  equals `mCube`.
- The curve `c t = coordEquiv.symm (if t ≤ 0 then 0 else t * sin (π / t))` is continuous on `[0, 1]`;
  `psiHomeo ∘ c` is `15`-Lipschitz on `[0, 1]` (giving finite `mCube`-length), whereas `c` has
  unbounded `m₀`-variation at `1 / (k + 1/2)`.
-/

namespace OMA.P_mo_496236

open Set Filter Topology ENNReal OMA.S_mo_496236

abbrev M1 := EuclideanSpace ℝ (Fin 1)

noncomputable def coord (x : M1) : ℝ := x 0

noncomputable def coordEquiv : M1 ≃ₜ ℝ where
  toFun x := x 0
  invFun r := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv r := rfl
  continuous_toFun := (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  continuous_invFun := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ => continuous_id)

lemma dist_m0_eq (x y : M1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma edist_m0_eq (x y : M1) : edist x y = edist (x 0) (y 0) := by
  rw [edist_dist, edist_dist, dist_m0_eq, Real.dist_eq]

lemma clen_m0_eq (γ : ℝ → M1) (a b : ℝ) :
    clen (inferInstance : MetricSpace M1) γ a b = eVariationOn (coord ∘ γ) (Icc a b) := by
  unfold clen eVariationOn
  congr 1
  ext p
  refine Finset.sum_congr rfl fun i _ => ?_
  exact edist_m0_eq (γ (p.2.1 (i + 1))) (γ (p.2.1 i))

noncomputable def cubeInv (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

lemma abs_cubeInv (y : ℝ) : |cubeInv y| = |y| ^ (1 / 3 : ℝ) := by
  unfold cubeInv
  split_ifs with hy
  · rw [abs_of_nonneg (Real.rpow_nonneg hy _), abs_of_nonneg hy]
  · have hyn : y < 0 := lt_of_not_ge hy
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_neg hyn]

noncomputable def cubeHomeo : ℝ ≃ₜ ℝ where
  toFun x := x ^ 3
  invFun := cubeInv
  left_inv x := by
    dsimp only [cubeInv]
    by_cases hx : 0 ≤ x
    · have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      rw [if_pos hx3, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
      norm_num
    · have hxn : x < 0 := lt_of_not_ge hx
      have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hxn
      rw [if_neg (not_le_of_gt hx3)]
      have hneg : (-x) ^ 3 = -(x ^ 3) := by ring
      rw [← hneg, ← Real.rpow_natCast (-x) 3, ← Real.rpow_mul (by linarith)]
      norm_num
  right_inv y := by
    dsimp only [cubeInv]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, ← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy]
      norm_num
    · have hyn : y < 0 := lt_of_not_ge hy
      have hneg : (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      rw [if_neg hy, hneg, ← Real.rpow_natCast ((-y) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
      norm_num
  continuous_toFun := continuous_pow 3
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hcont : ContinuousAt (fun z : ℝ => -((-z) ^ (1 / 3 : ℝ))) y :=
        ((continuousAt_id.neg).rpow_const (Or.inr (by norm_num))).neg
      have hev : (fun z : ℝ => -((-z) ^ (1 / 3 : ℝ))) =ᶠ[𝓝 y] cubeInv := by
        filter_upwards [Iio_mem_nhds hy_neg] with z hz
        simp [cubeInv, not_le_of_gt (mem_Iio.mp hz)]
      exact hcont.congr hev
    · have ht0 : Tendsto (fun z : ℝ => |z| ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℝ => |z| ^ (1 / 3 : ℝ)) 0 :=
          (continuous_abs.continuousAt).rpow_const (Or.inr (by norm_num))
        simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hc.tendsto
      have hnorm : Tendsto (fun z : ℝ => ‖cubeInv z‖) (𝓝 0) (𝓝 0) := by
        simpa only [Real.norm_eq_abs, abs_cubeInv] using ht0
      have h0 : cubeInv 0 = 0 := by simp [cubeInv, Real.zero_rpow]
      rw [ContinuousAt, h0]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · have hcont : ContinuousAt (fun z : ℝ => z ^ (1 / 3 : ℝ)) y :=
        continuousAt_id.rpow_const (Or.inr (by norm_num))
      have hev : (fun z : ℝ => z ^ (1 / 3 : ℝ)) =ᶠ[𝓝 y] cubeInv := by
        filter_upwards [Ioi_mem_nhds hy_pos] with z hz
        simp [cubeInv, le_of_lt (mem_Ioi.mp hz)]
      exact hcont.congr hev

noncomputable def psiHomeo : M1 ≃ₜ ℝ := coordEquiv.trans cubeHomeo

lemma clen_mCube_eq (γ : ℝ → M1) (a b : ℝ) :
    clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)) γ a b =
      eVariationOn (psiHomeo ∘ γ) (Icc a b) :=
  rfl

private lemma complete_induced {α : Type*} (e : α ≃ ℝ) :
    @CompleteSpace α
      (MetricSpace.induced e e.injective inferInstance).toPseudoMetricSpace.toUniformSpace := by
  let : MetricSpace α := MetricSpace.induced e e.injective inferInstance
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  have hc : CauchySeq (e ∘ x) := by
    have hiso : Isometry e := fun a b => rfl
    exact hiso.uniformContinuous.comp_cauchySeq hx
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e.symm y, ?_⟩
  have he : Tendsto (fun n => dist (e (x n)) y) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hy
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [show ∀ n, dist (x n) (e.symm y) = dist (e (x n)) y from fun n => by
    change dist (e (x n)) (e (e.symm y)) = dist (e (x n)) y
    rw [e.apply_symm_apply]] using he

lemma mCube_compatComplete :
    CompatComplete (inferInstance : TopologicalSpace M1)
      (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)) :=
  ⟨psiHomeo.isInducing.eq_induced.symm, complete_induced psiHomeo.toEquiv⟩

lemma mCube_rect_of_m0_rect {γ : ℝ → M1} {a b : ℝ}
    (hrect : Rect (inferInstance : TopologicalSpace M1) inferInstance γ a b) :
    BoundedVariationOn (psiHomeo ∘ γ) (Icc a b) := by
  rcases hrect with ⟨_, hcont, hfin⟩
  have hcomp : IsCompact ((coord ∘ γ) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn
      ((coordEquiv.continuous.comp_continuousOn hcont))
  obtain ⟨R, hR_nonneg, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc a b, |coord (γ s)| ≤ R := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun s hs => ?_⟩
    have hm : coord (γ s) ∈ Metric.closedBall 0 R := hR ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (le_max_left _ _)
  let K : NNReal := ⟨3 * R ^ 2, by positivity⟩
  have hLip : LipschitzOnWith K (fun z : ℝ => z ^ 3) (Icc (-R) R) := by
    intro u hu v hv
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have hdiff : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    have huR : |u| ≤ R := abs_le.mpr hu
    have hvR : |v| ≤ R := abs_le.mpr hv
    have hquad : |u ^ 2 + u * v + v ^ 2| ≤ 3 * R ^ 2 := by
      calc
        |u ^ 2 + u * v + v ^ 2|
          ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
        _ ≤ |u ^ 2| + |u * v| + |v ^ 2| := by linarith [abs_add_le (u ^ 2) (u * v)]
        _ = |u| ^ 2 + |u| * |v| + |v| ^ 2 := by simp [abs_mul, sq_abs]
        _ ≤ R ^ 2 + R * R + R ^ 2 := by gcongr
        _ = 3 * R ^ 2 := by ring
    have hbd : |u ^ 3 - v ^ 3| ≤ 3 * R ^ 2 * |u - v| := by
      rw [hdiff, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hquad (abs_nonneg _)
    calc
      ENNReal.ofReal |(fun z : ℝ => z ^ 3) u - (fun z : ℝ => z ^ 3) v|
        ≤ ENNReal.ofReal (3 * R ^ 2 * |u - v|) := ENNReal.ofReal_le_ofReal hbd
      _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal |u - v| := by
          rw [ENNReal.ofReal_mul (by positivity)]
          rfl
      _ = ↑K * ENNReal.ofReal |u - v| := by rw [ENNReal.ofReal_coe_nnreal]
  have hmaps : MapsTo (coord ∘ γ) (Icc a b) (Icc (-R) R) := fun s hs => abs_le.mp (hR s hs)
  have hle := hLip.comp_eVariationOn_le hmaps
  change eVariationOn (psiHomeo ∘ γ) (Icc a b) ≤ ↑K * eVariationOn (coord ∘ γ) (Icc a b) at hle
  rw [← clen_m0_eq] at hle
  have htop : eVariationOn (psiHomeo ∘ γ) (Icc a b) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  exact htop

lemma eVariationOn_Icc_continuousOn {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hbv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (fun s => eVariationOn f (Icc a s)) (Icc a b) := by
  intro x hx
  have hFb : eVariationOn f (Icc a b) ≠ ⊤ := hbv
  have hFx_le : eVariationOn f (Icc a x) ≤ eVariationOn f (Icc a b) :=
    eVariationOn.mono f (Icc_subset_Icc_right hx.2)
  have hFx_ne : eVariationOn f (Icc a x) ≠ ⊤ := ne_top_of_le_ne_top hFb hFx_le
  have hsplit : Icc a b = (Icc a b ∩ Iic x) ∪ (Icc a b ∩ Ici x) := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    constructor
    · intro hy
      rcases le_total y x with hyx | hxy
      · exact Or.inl ⟨hy, hyx⟩
      · exact Or.inr ⟨hy, hxy⟩
    · rintro (h | h) <;> exact h.1
  rw [ContinuousWithinAt, hsplit, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · have hleft := hbv.tendsto_eVariationOn_Icc_zero_left
      (hcont.mono inter_subset_left x ⟨hx, mem_Iic.mpr le_rfl⟩)
    have hleft' : Tendsto (fun y => eVariationOn f (Icc a x) - eVariationOn f (Icc a b ∩ Icc y x))
        (𝓝[Icc a b ∩ Iic x] x) (𝓝 (eVariationOn f (Icc a x) - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds
        (hleft.mono_left (nhdsWithin_mono _ inter_subset_left)) (Or.inl hFx_ne)
    rw [tsub_zero] at hleft'
    refine hleft'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hay : a ≤ y := hy.1.1
    have hyx : y ≤ x := hy.2
    have hadd : eVariationOn f (Icc a y) + eVariationOn f (Icc y x) = eVariationOn f (Icc a x) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hay hyx trivial
    have hinter : Icc a b ∩ Icc y x = Icc y x := by
      refine inter_eq_right.mpr (Icc_subset_Icc hay hx.2)
    rw [hinter, ← hadd, ENNReal.add_sub_cancel_right
      (ne_top_of_le_ne_top hFx_ne (eVariationOn.mono f (Icc_subset_Icc_left hay)))]
  · have hright := hbv.tendsto_eVariationOn_Icc_zero_right x
      (hcont.mono inter_subset_left x ⟨hx, mem_Ici.mpr le_rfl⟩)
    have hright' : Tendsto (fun y => eVariationOn f (Icc a x) + eVariationOn f (Icc a b ∩ Icc x y))
        (𝓝[Icc a b ∩ Ici x] x) (𝓝 (eVariationOn f (Icc a x) + 0)) :=
      tendsto_const_nhds.add (hright.mono_left (nhdsWithin_mono _ inter_subset_left))
    rw [add_zero] at hright'
    refine hright'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hxy : x ≤ y := hy.2
    have hyb : y ≤ b := hy.1.2
    have hadd : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) = eVariationOn f (Icc a y) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hx.1 hxy trivial
    have hinter : Icc a b ∩ Icc x y = Icc x y := by
      refine inter_eq_right.mpr (Icc_subset_Icc hx.1 hyb)
    rw [hinter, hadd]

lemma antitoneOn_eVariationOn_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f a - f b) := by
  have hneg_mono : MonotoneOn (-f) (Icc a b) := fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)
  have heq : eVariationOn (-f) (Icc a b) = eVariationOn f (Icc a b) := by
    unfold eVariationOn
    congr 1
    ext p
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [edist_neg]
  rw [← heq]
  have hm := hneg_mono.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [inter_self, sub_neg_eq_add, neg_add_eq_sub] using hm

lemma seg_m0_intrinsic (x y : M1) :
    ENNReal.ofReal (dist x y) =
      pathDist (inferInstance : TopologicalSpace M1) inferInstance
        (clen (inferInstance : MetricSpace M1)) x y := by
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
    rcases h with ⟨⟨hab, _, _⟩, rfl, rfl⟩
    rw [← edist_dist]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  · let γ : ℝ → M1 := fun s => coordEquiv.symm ((1 - s) * x 0 + s * y 0)
    have hcont : ContinuousOn γ (Icc 0 1) := by
      refine (coordEquiv.symm.continuous.comp ?_).continuousOn
      fun_prop
    have hcoord : ∀ s, coord (γ s) = (1 - s) * x 0 + s * y 0 := fun s => rfl
    have hlen : clen (inferInstance : MetricSpace M1) γ 0 1 = ENNReal.ofReal (dist x y) := by
      rw [clen_m0_eq, dist_m0_eq]
      rcases le_total (x 0) (y 0) with hxy | hyx
      · have hmono : MonotoneOn (coord ∘ γ) (Icc 0 1) := by
          intro s _ t _ hst
          change (1 - s) * x 0 + s * y 0 ≤ (1 - t) * x 0 + t * y 0
          nlinarith
        have hv := hmono.eVariationOn_eq (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        rw [inter_self] at hv
        rw [hv]
        simp only [Function.comp_apply]
        rw [hcoord 1, hcoord 0, abs_sub_comm (x 0) (y 0), abs_of_nonneg (sub_nonneg.mpr hxy)]
        ring_nf
      · have hanti : AntitoneOn (coord ∘ γ) (Icc 0 1) := by
          intro s _ t _ hst
          change (1 - t) * x 0 + t * y 0 ≤ (1 - s) * x 0 + s * y 0
          nlinarith
        have hv := antitoneOn_eVariationOn_eq zero_le_one hanti
        rw [hv]
        simp only [Function.comp_apply]
        rw [hcoord 0, hcoord 1, abs_of_nonneg (sub_nonneg.mpr hyx)]
        ring_nf
    have hrect : Rect (inferInstance : TopologicalSpace M1) inferInstance γ 0 1 := by
      refine ⟨zero_le_one, hcont, ?_⟩
      rw [hlen]
      exact ENNReal.ofReal_ne_top
    have hγ0 : γ 0 = x := by
      apply coordEquiv.injective
      simp [γ, coordEquiv]
    have hγ1 : γ 1 = y := by
      apply coordEquiv.injective
      simp [γ, coordEquiv]
    calc
      pathDist (inferInstance : TopologicalSpace M1) inferInstance
          (clen (inferInstance : MetricSpace M1)) x y
        ≤ clen (inferInstance : MetricSpace M1) γ 0 1 :=
          iInf₂_le_of_le γ 0 (iInf₂_le_of_le 1 ⟨hrect, hγ0, hγ1⟩ le_rfl)
      _ = ENNReal.ofReal (dist x y) := hlen

lemma mCube_pathDist (x y : M1) :
    ENNReal.ofReal (@dist M1
      (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)).toPseudoMetricSpace.toDist x y) =
      pathDist (inferInstance : TopologicalSpace M1) inferInstance
        (clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ))) x y := by
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
    rcases h with ⟨⟨hab, _, _⟩, rfl, rfl⟩
    rw [clen_mCube_eq]
    have hed : ENNReal.ofReal (@dist M1
        (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)).toPseudoMetricSpace.toDist
        (γ a) (γ b)) = edist (psiHomeo (γ a)) (psiHomeo (γ b)) := by
      rw [edist_dist]
      rfl
    rw [hed]
    exact eVariationOn.edist_le (psiHomeo ∘ γ) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  · let γ : ℝ → M1 := fun s => coordEquiv.symm ((1 - s) * x 0 + s * y 0)
    have hcont : ContinuousOn γ (Icc 0 1) :=
      (coordEquiv.symm.continuous.comp (by fun_prop)).continuousOn
    have hcoord : ∀ s, coord (γ s) = (1 - s) * x 0 + s * y 0 := fun s => rfl
    have hlen_m0 : clen (inferInstance : MetricSpace M1) γ 0 1 ≠ ⊤ := by
      rw [clen_m0_eq]
      rcases le_total (x 0) (y 0) with hxy | hyx
      · have hmono : MonotoneOn (coord ∘ γ) (Icc 0 1) := fun s _ t _ hst => by
          change (1 - s) * x 0 + s * y 0 ≤ (1 - t) * x 0 + t * y 0
          nlinarith
        have hv := hmono.eVariationOn_eq (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        rw [inter_self] at hv
        rw [hv]
        exact ENNReal.ofReal_ne_top
      · have hanti : AntitoneOn (coord ∘ γ) (Icc 0 1) := fun s _ t _ hst => by
          change (1 - t) * x 0 + t * y 0 ≤ (1 - s) * x 0 + s * y 0
          nlinarith
        rw [antitoneOn_eVariationOn_eq zero_le_one hanti]
        exact ENNReal.ofReal_ne_top
    have hrect : Rect (inferInstance : TopologicalSpace M1) inferInstance γ 0 1 :=
      ⟨zero_le_one, hcont, hlen_m0⟩
    have hγ0 : γ 0 = x := by
      apply coordEquiv.injective
      simp [γ, coordEquiv]
    have hγ1 : γ 1 = y := by
      apply coordEquiv.injective
      simp [γ, coordEquiv]
    have hpsi : ∀ s, (psiHomeo ∘ γ) s = ((1 - s) * x 0 + s * y 0) ^ 3 := fun s => rfl
    have hlen_mCube :
        clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)) γ 0 1 =
        ENNReal.ofReal (@dist M1
          (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)).toPseudoMetricSpace.toDist x y) := by
      rw [clen_mCube_eq]
      change eVariationOn (psiHomeo ∘ γ) (Icc 0 1) = ENNReal.ofReal |psiHomeo x - psiHomeo y|
      have hcube_mono : ∀ u v : ℝ, u ≤ v → u ^ 3 ≤ v ^ 3 := fun u v huv => by
        have hfac : v ^ 3 - u ^ 3 = (v - u) * ((u + v / 2) ^ 2 + 3 / 4 * v ^ 2) := by ring
        nlinarith [sq_nonneg (u + v / 2), sq_nonneg v]
      rcases le_total (x 0) (y 0) with hxy | hyx
      · have hmono : MonotoneOn (psiHomeo ∘ γ) (Icc 0 1) := fun s _ t _ hst => by
          rw [hpsi s, hpsi t]
          exact hcube_mono _ _ (by nlinarith)
        have hv := hmono.eVariationOn_eq (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        rw [inter_self] at hv
        have hpxy : psiHomeo x ≤ psiHomeo y := hcube_mono _ _ hxy
        rw [hv]
        simp only [Function.comp_apply]
        rw [hγ1, hγ0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpxy)]
      · have hanti : AntitoneOn (psiHomeo ∘ γ) (Icc 0 1) := fun s _ t _ hst => by
          rw [hpsi s, hpsi t]
          exact hcube_mono _ _ (by nlinarith)
        rw [antitoneOn_eVariationOn_eq zero_le_one hanti]
        simp only [Function.comp_apply]
        rw [hγ0, hγ1]
        have hpyx : psiHomeo y ≤ psiHomeo x := hcube_mono _ _ hyx
        rw [abs_of_nonneg (sub_nonneg.mpr hpyx)]
    calc
      pathDist (inferInstance : TopologicalSpace M1) inferInstance
          (clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ))) x y
        ≤ clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)) γ 0 1 :=
          iInf₂_le_of_le γ 0 (iInf₂_le_of_le 1 ⟨hrect, hγ0, hγ1⟩ le_rfl)
      _ = ENNReal.ofReal (@dist M1
          (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)).toPseudoMetricSpace.toDist x y) := hlen_mCube

lemma mCube_lengthStructure :
    IsLengthStructure (inferInstance : TopologicalSpace M1) inferInstance
      (clen (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ))) where
  congr _ _ _ _ h := by
    rw [clen_mCube_eq, clen_mCube_eq]
    exact eVariationOn.congr (fun s hs => congrArg psiHomeo (h hs))
  additive γ a b c hrect hc := by
    rcases hrect with ⟨hab, _, _⟩
    rw [clen_mCube_eq, clen_mCube_eq, clen_mCube_eq]
    have hadd := eVariationOn.Icc_add_Icc (psiHomeo ∘ γ) (s := univ) hc.1 hc.2 trivial
    simpa only [univ_inter] using hadd.symm
  cont γ a b hrect := by
    have hbv := mCube_rect_of_m0_rect hrect
    rcases hrect with ⟨hab, hcont, _⟩
    have hcont_psi : ContinuousOn (psiHomeo ∘ γ) (Icc a b) :=
      psiHomeo.continuous.comp_continuousOn hcont
    simpa only [clen_mCube_eq] using eVariationOn_Icc_continuousOn hab hcont_psi hbv
  reparam γ a b φ a' b' hrect ha'b' hφ hdir := by
    rcases hrect with ⟨hab, _, _⟩
    rw [clen_mCube_eq, clen_mCube_eq]
    rcases hdir with ⟨hmono, ha', hb'⟩ | ⟨hanti, ha', hb'⟩
    · have him : φ '' Icc a' b' = Icc a b := by
        refine Subset.antisymm ?_ ?_
        · rintro y ⟨s, hs, rfl⟩
          exact ⟨ha' ▸ hmono.monotoneOn (left_mem_Icc.mpr ha'b') hs hs.1,
            hb' ▸ hmono.monotoneOn hs (right_mem_Icc.mpr ha'b') hs.2⟩
        · intro y hy
          rw [← ha', ← hb'] at hy
          exact intermediate_value_Icc ha'b' hφ hy
      rw [← Function.comp_assoc,
        eVariationOn.comp_eq_of_monotoneOn (psiHomeo ∘ γ) φ hmono.monotoneOn, him]
    · have him : φ '' Icc a' b' = Icc a b := by
        refine Subset.antisymm ?_ ?_
        · rintro y ⟨s, hs, rfl⟩
          exact ⟨hb' ▸ hanti.antitoneOn hs (right_mem_Icc.mpr ha'b') hs.2,
            ha' ▸ hanti.antitoneOn (left_mem_Icc.mpr ha'b') hs hs.1⟩
        · intro y hy
          rw [← ha', ← hb'] at hy
          exact intermediate_value_Icc' ha'b' hφ hy
      rw [← Function.comp_assoc,
        eVariationOn.comp_eq_of_antitoneOn (psiHomeo ∘ γ) φ hanti.antitoneOn, him]
  nhds_sep x U hU := by
    have hU' : psiHomeo '' U ∈ 𝓝 (psiHomeo x) :=
      (psiHomeo.isOpenMap.image_mem_nhds hU)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU'
    refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr_pos, ?_⟩
    intro γ a b hrect hga hgb
    rcases hrect with ⟨hab, _, _⟩
    have hnot : psiHomeo (γ b) ∉ Metric.ball (psiHomeo x) r := by
      intro hmem
      obtain ⟨u, huU, hu_eq⟩ := hr_sub hmem
      exact hgb (psiHomeo.injective hu_eq ▸ huU)
    have hle : r ≤ dist (psiHomeo (γ a)) (psiHomeo (γ b)) := by
      rw [hga, dist_comm]
      exact not_lt.mp (by simpa [Metric.mem_ball] using hnot)
    have hed : ENNReal.ofReal r ≤ edist (psiHomeo (γ a)) (psiHomeo (γ b)) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hle
    rw [clen_mCube_eq]
    exact hed.trans (eVariationOn.edist_le (psiHomeo ∘ γ) (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab))

noncomputable def c0 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * Real.sin (Real.pi / s)

lemma c0_continuous : Continuous c0 := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] c0 := by
      filter_upwards [Iio_mem_nhds hs_neg] with z hz
      simp [c0, le_of_lt (mem_Iio.mp hz)]
    exact continuousAt_const.congr hev
  · have hc0 : c0 0 = 0 := by simp [c0]
    rw [ContinuousAt, hc0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun z : ℝ => |z|) (fun z => norm_nonneg _) ?_ ?_
    · intro z
      rw [Real.norm_eq_abs]
      unfold c0
      split_ifs with hz
      · rw [abs_zero]
        exact abs_nonneg z
      · have hzp : 0 < z := lt_of_not_ge hz
        rw [abs_mul, abs_of_pos hzp]
        exact mul_le_of_le_one_right hzp.le (Real.abs_sin_le_one _)
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · have hcont : ContinuousAt (fun z : ℝ => z * Real.sin (Real.pi / z)) s := by
      refine continuousAt_id.mul (Real.continuous_sin.continuousAt.comp ?_)
      exact continuousAt_const.div continuousAt_id (ne_of_gt hs_pos)
    have hev : (fun z : ℝ => z * Real.sin (Real.pi / z)) =ᶠ[𝓝 s] c0 := by
      filter_upwards [Ioi_mem_nhds hs_pos] with z hz
      simp [c0, not_le_of_gt (mem_Ioi.mp hz)]
    exact hcont.congr hev

lemma psi_c_lipschitz :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(c0 s) ^ 3 - (c0 t) ^ 3| ≤ 15 * |s - t| := by
  let f : ℝ → ℝ := fun z => (c0 z) ^ 3
  let g : ℝ → ℝ := fun z => z ^ 3 * (Real.sin (Real.pi / z)) ^ 3
  let dg : ℝ → ℝ := fun z =>
    3 * z ^ 2 * (Real.sin (Real.pi / z)) ^ 3 -
      3 * Real.pi * z * (Real.sin (Real.pi / z)) ^ 2 * Real.cos (Real.pi / z)
  have hg_deriv : ∀ z : ℝ, 0 < z → z ≤ 1 → HasDerivAt g (dg z) z ∧ |dg z| ≤ 15 := by
    intro z hz0 hz1
    have hdiv : HasDerivAt (fun w : ℝ => Real.pi / w) (-Real.pi / z ^ 2) z :=
      ((hasDerivAt_const z Real.pi).div (hasDerivAt_id z) (ne_of_gt hz0)).congr_deriv (by
        change (0 * z - Real.pi * 1) / z ^ 2 = -Real.pi / z ^ 2
        ring)
    have hsin : HasDerivAt (fun w : ℝ => Real.sin (Real.pi / w))
        (Real.cos (Real.pi / z) * (-Real.pi / z ^ 2)) z :=
      (Real.hasDerivAt_sin (Real.pi / z)).comp z hdiv
    have hsin3 : HasDerivAt (fun w : ℝ => (Real.sin (Real.pi / w)) ^ 3)
        (3 * (Real.sin (Real.pi / z)) ^ 2 * (Real.cos (Real.pi / z) * (-Real.pi / z ^ 2))) z :=
      (hsin.pow 3).congr_deriv (by
        change ((3 : ℕ) : ℝ) * Real.sin (Real.pi / z) ^ (3 - 1) *
          (Real.cos (Real.pi / z) * (-Real.pi / z ^ 2)) =
          3 * Real.sin (Real.pi / z) ^ 2 * (Real.cos (Real.pi / z) * (-Real.pi / z ^ 2))
        push_cast
        ring)
    have hz3 : HasDerivAt (fun w : ℝ => w ^ 3) (3 * z ^ 2) z :=
      ((hasDerivAt_id z).pow 3).congr_deriv (by
        change ((3 : ℕ) : ℝ) * z ^ (3 - 1) * 1 = 3 * z ^ 2
        push_cast
        ring)
    have hg : HasDerivAt g (dg z) z :=
      (hz3.mul hsin3).congr_deriv (by
        dsimp [dg]
        field_simp [ne_of_gt hz0]
        ring)
    refine ⟨hg, ?_⟩
    have h1 : |3 * z ^ 2 * (Real.sin (Real.pi / z)) ^ 3| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_pow, abs_of_pos hz0]
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      have hs3 : |Real.sin (Real.pi / z)| ^ 3 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      calc
        3 * z ^ 2 * |Real.sin (Real.pi / z)| ^ 3 ≤ 3 * 1 * 1 := by gcongr
        _ = 3 := by norm_num
    have h2 : |3 * Real.pi * z * (Real.sin (Real.pi / z)) ^ 2 * Real.cos (Real.pi / z)| ≤ 12 := by
      have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos Real.pi_pos, abs_of_pos hz0, abs_pow]
      have hs2 : |Real.sin (Real.pi / z)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have hc1 : |Real.cos (Real.pi / z)| ≤ 1 := Real.abs_cos_le_one _
      calc
        3 * Real.pi * z * |Real.sin (Real.pi / z)| ^ 2 * |Real.cos (Real.pi / z)|
          ≤ 3 * 4 * 1 * 1 * 1 := by gcongr
        _ = 12 := by norm_num
    dsimp [dg]
    calc
      |3 * z ^ 2 * (Real.sin (Real.pi / z)) ^ 3 -
          3 * Real.pi * z * (Real.sin (Real.pi / z)) ^ 2 * Real.cos (Real.pi / z)|
        ≤ |3 * z ^ 2 * (Real.sin (Real.pi / z)) ^ 3| +
          |3 * Real.pi * z * (Real.sin (Real.pi / z)) ^ 2 * Real.cos (Real.pi / z)| :=
          abs_sub _ _
      _ ≤ 3 + 12 := add_le_add h1 h2
      _ = 15 := by norm_num
  have hordered : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |f b - f a| ≤ 15 * (b - a) := by
    intro a b ha0 hab hb1
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rcases eq_or_lt_of_le hab with rfl | hb_pos
      · simp
      · have hf0 : f 0 = 0 := by simp [f, c0]
        rw [hf0, sub_zero, sub_zero]
        have hfb : f b = b ^ 3 * (Real.sin (Real.pi / b)) ^ 3 := by
          simp [f, c0, not_le_of_gt hb_pos, mul_pow]
        rw [hfb, abs_mul, abs_pow, abs_pow, abs_of_pos hb_pos]
        have hs3 : |Real.sin (Real.pi / b)| ^ 3 ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
        have hb2 : b ^ 2 ≤ 1 := by nlinarith
        have hb3 : b ^ 3 ≤ b := by
          calc
            b ^ 3 = b * b ^ 2 := by ring
            _ ≤ b * 1 := mul_le_mul_of_nonneg_left hb2 hb_pos.le
            _ = b := mul_one b
        calc
          b ^ 3 * |Real.sin (Real.pi / b)| ^ 3 ≤ b * 1 := by gcongr
          _ ≤ 15 * b := by linarith
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hcont_g : ContinuousOn g (Icc a b) := by
          intro z hz
          refine ContinuousAt.continuousWithinAt ?_
          have hzpos : 0 < z := lt_of_lt_of_le ha_pos hz.1
          fun_prop (disch := exact ne_of_gt hzpos)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g dg hlt hcont_g
          (fun z hz => (hg_deriv z (lt_trans ha_pos hz.1) (le_trans (le_of_lt hz.2) hb1)).1)
        have hdg_bd : |dg ξ| ≤ 15 :=
          (hg_deriv ξ (lt_trans ha_pos hξ.1) (le_trans (le_of_lt hξ.2) hb1)).2
        have hfa : f a = g a := by simp [f, g, c0, not_le_of_gt ha_pos, mul_pow]
        have hfb : f b = g b := by
          simp [f, g, c0, not_le_of_gt (lt_trans ha_pos hlt), mul_pow]
        have hdiff_eq : g b - g a = dg ξ * (b - a) := by
          rw [hslope]
          field_simp [ne_of_gt (sub_pos.mpr hlt)]
        rw [hfa, hfb, hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hdg_bd (sub_nonneg.mpr hab)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_comm]
    exact hordered s t hs.1 hst ht.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hordered t s ht.1 hts hs.2

lemma c0_unbounded_var : eVariationOn c0 (Icc (0 : ℝ) 1) = ⊤ := by
  by_contra hfin
  let V : ℝ := (eVariationOn c0 (Icc (0 : ℝ) 1)).toReal
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ))
      atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N₀, hN₀⟩ := (htend.eventually (eventually_gt_atTop (V + 1))).exists
  let N : ℕ := N₀
  have hN : V < ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 2 : ℝ) := by
    have hsplit : ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k + 1 : ℝ) =
        1 + ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 2 : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, div_one, add_comm (1 : ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    linarith [hN₀, show ∑ k ∈ Finset.range N₀, (1 : ℝ) / (k + 1 : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k + 1 : ℝ) from
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        (fun _ _ _ => by positivity)]
  let u : ℕ → ℝ := fun i => if i ≤ N then 1 / ((N - i : ℕ) + (3 / 2 : ℝ)) else 1
  have hu_pos : ∀ i ≤ N, (0 : ℝ) < u i ∧ u i ≤ 1 := by
    intro i hi
    simp only [u, hi, ↓reduceIte]
    have hden : (3 / 2 : ℝ) ≤ (N - i : ℕ) + (3 / 2 : ℝ) := by
      linarith [(Nat.cast_nonneg (N - i) : (0 : ℝ) ≤ (N - i : ℕ))]
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hu_mem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
    intro i
    by_cases hi : i ≤ N
    · exact ⟨le_of_lt (hu_pos i hi).1, (hu_pos i hi).2⟩
    · simp [u, hi]
  have hu_mono : Monotone u := by
    intro i j hij
    by_cases hj : j ≤ N
    · have hi : i ≤ N := le_trans hij hj
      simp only [u, hi, hj, ↓reduceIte]
      have hsub : (N - j : ℕ) ≤ (N - i : ℕ) := Nat.sub_le_sub_left hij N
      have hsubr : ((N - j : ℕ) : ℝ) ≤ (N - i : ℕ) := Nat.cast_le.mpr hsub
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · by_cases hi : i ≤ N
      · simpa only [u, hi, hj, ↓reduceIte] using (hu_pos i hi).2
      · simp [u, hi, hj]
  have hsum_le : ∑ i ∈ Finset.range N, edist (c0 (u (i + 1))) (c0 (u i)) ≤
      eVariationOn c0 (Icc (0 : ℝ) 1) := eVariationOn.sum_le hu_mono hu_mem
  have hc0_node : ∀ m : ℕ,
      c0 (1 / ((m : ℝ) + 3 / 2)) = (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 3 / 2) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 3 / 2) := by positivity
    simp only [c0, not_le_of_gt hpos, ↓reduceIte]
    have hpi : Real.pi / (1 / ((m : ℝ) + 3 / 2)) = Real.pi / 2 + ((m + 1 : ℕ) : ℝ) * Real.pi := by
      rw [div_div_eq_mul_div, div_one]
      push_cast
      ring
    rw [hpi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    ring
  have hterm : ∀ i ∈ Finset.range N,
      (1 : ℝ) / (((N - 1 - i : ℕ) : ℝ) + 2) ≤ |c0 (u (i + 1)) - c0 (u i)| := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hi_le : i ≤ N := le_of_lt hiN
    have hi1_le : i + 1 ≤ N := hiN
    have hsub1 : N - (i + 1) = N - 1 - i := by omega
    have hsub2 : N - i = (N - 1 - i) + 1 := by omega
    simp only [u, hi_le, hi1_le, ↓reduceIte, hsub1, hsub2]
    push_cast
    set m : ℕ := N - 1 - i
    have hc1 : c0 (1 / ((m : ℝ) + 3 / 2)) = (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 3 / 2) := hc0_node m
    have hc2 : c0 (1 / ((m : ℝ) + 1 + 3 / 2)) =
        (-1 : ℝ) ^ (m + 2) / ((m : ℝ) + 1 + 3 / 2) := by
      simpa [add_assoc] using hc0_node (m + 1)
    rw [hc1, hc2]
    have hsign : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
      rw [pow_succ]
      ring
    rw [hsign]
    have hden1 : (0 : ℝ) < (m : ℝ) + 3 / 2 := by positivity
    have hden2 : (0 : ℝ) < (m : ℝ) + 1 + 3 / 2 := by positivity
    have hdiff : (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 3 / 2) -
        (-((-1 : ℝ) ^ (m + 1))) / ((m : ℝ) + 1 + 3 / 2) =
        (-1 : ℝ) ^ (m + 1) * (1 / ((m : ℝ) + 3 / 2) + 1 / ((m : ℝ) + 1 + 3 / 2)) := by
      ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 3 / 2) :=
      one_div_le_one_div_of_le hden1 (by linarith)
    linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1 + 3 / 2) by positivity]
  have hsum_real_le : ∑ i ∈ Finset.range N, (1 : ℝ) / (((N - 1 - i : ℕ) : ℝ) + 2) ≤
      ∑ i ∈ Finset.range N, |c0 (u (i + 1)) - c0 (u i)| :=
    Finset.sum_le_sum hterm
  have hsum_eq : ∑ i ∈ Finset.range N, (1 : ℝ) / (((N - 1 - i : ℕ) : ℝ) + 2) =
      ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 2 : ℝ) :=
    Finset.sum_range_reflect (fun k => (1 : ℝ) / (k + 2 : ℝ)) N
  have hed_eq : ∑ i ∈ Finset.range N, edist (c0 (u (i + 1))) (c0 (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range N, |c0 (u (i + 1)) - c0 (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, Real.dist_eq]
  have hV_eq : eVariationOn c0 (Icc (0 : ℝ) 1) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin).symm
  rw [hed_eq, hV_eq] at hsum_le
  have hreal : ∑ i ∈ Finset.range N, |c0 (u (i + 1)) - c0 (u i)| ≤ V :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_le
  linarith

lemma solution_aux : type_of% @OMA.S_mo_496236.main := by
  refine ⟨1, M1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (inferInstance : MetricSpace M1),
    MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ),
    OMA.S_mo_496236.clen
      (MetricSpace.induced psiHomeo psiHomeo.injective (inferInstance : MetricSpace ℝ)), ?_⟩
  refine ⟨⟨rfl, inferInstance⟩, seg_m0_intrinsic, mCube_lengthStructure,
    mCube_pathDist, mCube_compatComplete, ?_⟩
  refine ⟨fun s => coordEquiv.symm (c0 s), ?_, ?_⟩
  · refine ⟨zero_le_one, (coordEquiv.symm.continuous.comp c0_continuous).continuousOn, ?_⟩
    rw [clen_mCube_eq]
    have hLip : LipschitzOnWith 15 (fun s => (c0 s) ^ 3) (Set.Icc 0 1) := by
      intro s hs t ht
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      calc
        ENNReal.ofReal |(fun s => c0 s ^ 3) s - (fun s => c0 s ^ 3) t|
          ≤ ENNReal.ofReal (15 * |s - t|) := ENNReal.ofReal_le_ofReal (psi_c_lipschitz s hs t ht)
        _ = ENNReal.ofReal ((15 : NNReal) : ℝ) * ENNReal.ofReal |s - t| := by
            rw [ENNReal.ofReal_mul (by norm_num)]
            rfl
        _ = (15 : NNReal) * ENNReal.ofReal |s - t| := by rw [ENNReal.ofReal_coe_nnreal]
    have hle := hLip.comp_eVariationOn_le (Set.mapsTo_id (Set.Icc (0 : ℝ) 1))
    rw [eVariationOn_id_Icc 0 1] at hle
    exact ne_top_of_le_ne_top (by simp) hle
  · rintro ⟨_, _, hfin⟩
    rw [clen_m0_eq] at hfin
    exact hfin c0_unbounded_var

end OMA.P_mo_496236

theorem OMA.solution : type_of% @OMA.S_mo_496236.main := OMA.P_mo_496236.solution_aux
