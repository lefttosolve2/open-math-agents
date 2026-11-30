import OMAStatements.S_mo_289869
import Mathlib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace OMA.S_mo_289869_Proof

private noncomputable def dyadic (j k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j))

private lemma two_zpow_pos (j : ℤ) : (0 : ℝ) < (2 : ℝ) ^ j :=
  zpow_pos (by norm_num) j

private lemma dyadic_measurableSet (j k : ℤ) : MeasurableSet (dyadic j k) :=
  measurableSet_Ico

private lemma dyadic_volume (j k : ℤ) :
    volume (dyadic j k) = ENNReal.ofReal ((2 : ℝ) ^ (-j)) := by
  unfold dyadic
  rw [Real.volume_Ico]
  congr 1
  ring

private lemma dyadic_volume_ne_top (j k : ℤ) : volume (dyadic j k) ≠ ⊤ := by
  rw [dyadic_volume]
  exact ENNReal.ofReal_ne_top

private lemma dyadic_real_volume (j k : ℤ) :
    volume.real (dyadic j k) = (2 : ℝ) ^ (-j) := by
  rw [Measure.real, dyadic_volume, ENNReal.toReal_ofReal (two_zpow_pos (-j)).le]

private lemma ico_disjoint_of_le {a b c d : ℝ} (h : b ≤ c) :
    Disjoint (Set.Ico a b) (Set.Ico c d) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge (h.trans hx2.1) hx1.2

private lemma dyadic_split_union (j k : ℤ) :
    dyadic j k = dyadic (j + 1) (2 * k) ∪ dyadic (j + 1) (2 * k + 1) := by
  unfold dyadic
  have h1 : ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) = (k : ℝ) * (2 : ℝ) ^ (-j) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have h2 : (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) = ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have hmid : (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) =
      ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
    push_cast
    ring
  rw [h1, h2, ← hmid]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(j + 1)) := two_zpow_pos _
  have ha : (k : ℝ) * (2 : ℝ) ^ (-j) ≤ (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by
    rw [← h1]
    nlinarith
  have hb : (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := by
    rw [← h2, hmid]
    nlinarith
  exact (Set.Ico_union_Ico_eq_Ico ha hb).symm

private lemma dyadic_split_disjoint (j k : ℤ) :
    Disjoint (dyadic (j + 1) (2 * k)) (dyadic (j + 1) (2 * k + 1)) := by
  unfold dyadic
  have hmid : (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) =
      ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
    push_cast
    ring
  exact ico_disjoint_of_le hmid.le

private lemma dyadic_disjoint_same (j k₁ k₂ : ℤ) (h : k₁ ≠ k₂) :
    Disjoint (dyadic j k₁) (dyadic j k₂) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-j) := two_zpow_pos (-j)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : ((k₁ : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (k₂ : ℝ) * (2 : ℝ) ^ (-j) := by
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      exact mul_le_mul_of_nonneg_right this hp.le
    exact ico_disjoint_of_le hle
  · have hle : ((k₂ : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (k₁ : ℝ) * (2 : ℝ) ^ (-j) := by
      have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      exact mul_le_mul_of_nonneg_right this hp.le
    exact (ico_disjoint_of_le hle).symm

private lemma dyadic_subset_or_disjoint {j₁ j₂ : ℤ} (h : j₁ ≤ j₂) (k₁ k₂ : ℤ) :
    dyadic j₂ k₂ ⊆ dyadic j₁ k₁ ∨ Disjoint (dyadic j₂ k₂) (dyadic j₁ k₁) := by
  set n : ℕ := (j₂ - j₁).toNat
  have hj : j₂ = j₁ + (n : ℤ) := by omega
  let d : ℤ := (2 : ℤ) ^ n
  have hd_pos : 0 < d := by positivity
  let q : ℤ := k₂ / d
  have hsub_q : dyadic j₂ k₂ ⊆ dyadic j₁ q := by
    have hrem1 : 0 ≤ k₂ % d := Int.emod_nonneg k₂ hd_pos.ne'
    have hrem2 : k₂ % d < d := Int.emod_lt_of_pos k₂ hd_pos
    have hdiv : d * q + k₂ % d = k₂ := Int.mul_ediv_add_emod k₂ d
    have hlo : d * q ≤ k₂ := by linarith
    have hhi : k₂ + 1 ≤ d * (q + 1) := by linarith
    have hpow : (2 : ℝ) ^ (-j₁) = (d : ℝ) * (2 : ℝ) ^ (-j₂) := by
      have hd_cast : (d : ℝ) = (2 : ℝ) ^ (n : ℤ) := by
        simp [d]
      rw [hd_cast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    intro x hx
    unfold dyadic at hx ⊢
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-j₂) := two_zpow_pos (-j₂)
    have hlo_r : (q : ℝ) * (2 : ℝ) ^ (-j₁) ≤ (k₂ : ℝ) * (2 : ℝ) ^ (-j₂) := by
      rw [hpow, ← mul_assoc]
      have : (q : ℝ) * (d : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by linarith : q * d ≤ k₂)
      exact mul_le_mul_of_nonneg_right this hp.le
    have hhi_r : ((k₂ : ℝ) + 1) * (2 : ℝ) ^ (-j₂) ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (-j₁) := by
      rw [hpow, ← mul_assoc]
      have : (k₂ : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast (by linarith : k₂ + 1 ≤ (q + 1) * d)
      exact mul_le_mul_of_nonneg_right this hp.le
    exact ⟨hlo_r.trans hx.1, lt_of_lt_of_le hx.2 hhi_r⟩
  by_cases hq : q = k₁
  · left
    rwa [← hq]
  · right
    exact (dyadic_disjoint_same j₁ q k₁ hq).mono_left hsub_q

private noncomputable def haarFun (j k : ℤ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ j) *
    ((dyadic (j + 1) (2 * k)).indicator (fun _ => (1 : ℝ)) x -
     (dyadic (j + 1) (2 * k + 1)).indicator (fun _ => (1 : ℝ)) x)

private lemma haarFun_eq_zero_of_notMem {j k : ℤ} {x : ℝ} (hx : x ∉ dyadic j k) :
    haarFun j k x = 0 := by
  rw [dyadic_split_union] at hx
  have h1 : x ∉ dyadic (j + 1) (2 * k) := fun h => hx (Or.inl h)
  have h2 : x ∉ dyadic (j + 1) (2 * k + 1) := fun h => hx (Or.inr h)
  simp [haarFun, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma haarFun_memLp (j k : ℤ) (p : ℝ≥0∞) : MemLp (haarFun j k) p volume := by
  have h1 : MemLp ((dyadic (j + 1) (2 * k)).indicator (fun _ => (1 : ℝ))) p volume :=
    memLp_indicator_const p (dyadic_measurableSet _ _) 1 (Or.inr (dyadic_volume_ne_top _ _))
  have h2 : MemLp ((dyadic (j + 1) (2 * k + 1)).indicator (fun _ => (1 : ℝ))) p volume :=
    memLp_indicator_const p (dyadic_measurableSet _ _) 1 (Or.inr (dyadic_volume_ne_top _ _))
  exact (h1.sub h2).const_mul _

private lemma haarFun_integral_zero (j k : ℤ) : ∫ x, haarFun j k x = 0 := by
  unfold haarFun
  rw [integral_const_mul]
  have h1 : Integrable ((dyadic (j + 1) (2 * k)).indicator (fun _ => (1 : ℝ))) volume :=
    (memLp_one_iff_integrable).mp (memLp_indicator_const 1 (dyadic_measurableSet _ _) 1
      (Or.inr (dyadic_volume_ne_top _ _)))
  have h2 : Integrable ((dyadic (j + 1) (2 * k + 1)).indicator (fun _ => (1 : ℝ))) volume :=
    (memLp_one_iff_integrable).mp (memLp_indicator_const 1 (dyadic_measurableSet _ _) 1
      (Or.inr (dyadic_volume_ne_top _ _)))
  rw [integral_sub h1 h2, integral_indicator_const _ (dyadic_measurableSet _ _),
    integral_indicator_const _ (dyadic_measurableSet _ _), smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, dyadic_real_volume, dyadic_real_volume, sub_self, mul_zero]

private lemma haarFun_mul_self_integral (j k : ℤ) :
    ∫ x, haarFun j k x * haarFun j k x = 1 := by
  have hdisj := dyadic_split_disjoint j k
  have hsq : ∀ x, haarFun j k x * haarFun j k x =
      (2 : ℝ) ^ j * (dyadic j k).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    unfold haarFun
    have hmul_sqrt : Real.sqrt ((2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ j) = (2 : ℝ) ^ j :=
      Real.mul_self_sqrt (two_zpow_pos j).le
    rw [dyadic_split_union j k]
    by_cases hx1 : x ∈ dyadic (j + 1) (2 * k)
    · have hx2 : x ∉ dyadic (j + 1) (2 * k + 1) := Set.disjoint_left.mp hdisj hx1
      have h12 : x ∈ dyadic (j + 1) (2 * k) ∪ dyadic (j + 1) (2 * k + 1) := Or.inl hx1
      rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, Set.indicator_of_mem h12]
      linarith
    · by_cases hx2 : x ∈ dyadic (j + 1) (2 * k + 1)
      · have h12 : x ∈ dyadic (j + 1) (2 * k) ∪ dyadic (j + 1) (2 * k + 1) := Or.inr hx2
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, Set.indicator_of_mem h12]
        linarith
      · have hx12 : x ∉ dyadic (j + 1) (2 * k) ∪ dyadic (j + 1) (2 * k + 1) := by
          simp [hx1, hx2]
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, Set.indicator_of_notMem hx12]
        ring
  simp_rw [hsq]
  rw [integral_const_mul, integral_indicator_const _ (dyadic_measurableSet j k),
    smul_eq_mul, mul_one, dyadic_real_volume, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero]

private lemma haarFun_mul_integral_zero_of_lt {j₁ j₂ : ℤ} (hlt : j₁ < j₂) (k₁ k₂ : ℤ) :
    ∫ x, haarFun j₁ k₁ x * haarFun j₂ k₂ x = 0 := by
  have hle : j₁ + 1 ≤ j₂ := by omega
  have hconst : ∃ c : ℝ, ∀ x ∈ dyadic j₂ k₂, haarFun j₁ k₁ x = c := by
    rcases dyadic_subset_or_disjoint hle (2 * k₁) k₂ with hsub1 | hdisj1
    · refine ⟨Real.sqrt ((2 : ℝ) ^ j₁), fun x hx => ?_⟩
      have hx1 : x ∈ dyadic (j₁ + 1) (2 * k₁) := hsub1 hx
      have hx2 : x ∉ dyadic (j₁ + 1) (2 * k₁ + 1) :=
        Set.disjoint_left.mp (dyadic_split_disjoint j₁ k₁) hx1
      simp [haarFun, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2]
    · rcases dyadic_subset_or_disjoint hle (2 * k₁ + 1) k₂ with hsub2 | hdisj2
      · refine ⟨-Real.sqrt ((2 : ℝ) ^ j₁), fun x hx => ?_⟩
        have hx1 : x ∉ dyadic (j₁ + 1) (2 * k₁) := Set.disjoint_left.mp hdisj1 hx
        have hx2 : x ∈ dyadic (j₁ + 1) (2 * k₁ + 1) := hsub2 hx
        simp [haarFun, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2]
      · refine ⟨0, fun x hx => ?_⟩
        have hx1 : x ∉ dyadic (j₁ + 1) (2 * k₁) := Set.disjoint_left.mp hdisj1 hx
        have hx2 : x ∉ dyadic (j₁ + 1) (2 * k₁ + 1) := Set.disjoint_left.mp hdisj2 hx
        simp [haarFun, Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
  obtain ⟨c, hc⟩ := hconst
  have hprod : ∀ x, haarFun j₁ k₁ x * haarFun j₂ k₂ x = c * haarFun j₂ k₂ x := by
    intro x
    by_cases hx : x ∈ dyadic j₂ k₂
    · rw [hc x hx]
    · rw [haarFun_eq_zero_of_notMem hx, mul_zero, mul_zero]
  simp_rw [hprod]
  rw [integral_const_mul, haarFun_integral_zero, mul_zero]

private noncomputable def haarLp (j k : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (haarFun_memLp j k 2).toLp (haarFun j k)

private lemma haarLp_inner (j₁ k₁ j₂ k₂ : ℤ) :
    ⟪haarLp j₁ k₁, haarLp j₂ k₂⟫_ℝ = ∫ x, haarFun j₂ k₂ x * haarFun j₁ k₁ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(haarFun_memLp j₁ k₁ 2).coeFn_toLp, (haarFun_memLp j₂ k₂ 2).coeFn_toLp]
    with x hx1 hx2
  simp [haarLp, hx1, hx2, RCLike.inner_apply]

private lemma haarLp_orthonormal : Orthonormal ℝ (fun p : ℤ × ℤ => haarLp p.1 p.2) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [haarLp_inner]
  by_cases hpq : p = q
  · subst hpq
    simp [haarFun_mul_self_integral]
  · simp only [hpq, ↓reduceIte]
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · rw [show (fun x => haarFun q.1 q.2 x * haarFun p.1 p.2 x) =
          (fun x => haarFun p.1 p.2 x * haarFun q.1 q.2 x) by ext x; ring]
      exact haarFun_mul_integral_zero_of_lt hlt p.2 q.2
    · have hk : p.2 ≠ q.2 := fun h => hpq (Prod.ext heq h)
      have hdisj : Disjoint (dyadic p.1 p.2) (dyadic q.1 q.2) := by
        rw [← heq]
        exact dyadic_disjoint_same p.1 p.2 q.2 hk
      have hzero : ∀ x, haarFun q.1 q.2 x * haarFun p.1 p.2 x = 0 := by
        intro x
        by_cases hx : x ∈ dyadic p.1 p.2
        · have hxq : x ∉ dyadic q.1 q.2 := Set.disjoint_left.mp hdisj hx
          rw [haarFun_eq_zero_of_notMem hxq, zero_mul]
        · rw [haarFun_eq_zero_of_notMem hx, mul_zero]
      simp [hzero]
    · exact haarFun_mul_integral_zero_of_lt hgt q.2 p.2

private lemma integrableOn_of_memLp_two {f : Lp ℝ 2 (volume : Measure ℝ)} {s : Set ℝ}
    (hs : volume s < ⊤) : IntegrableOn f s volume := by
  have h1 : MemLp f 2 (volume.restrict s) := (Lp.memLp f).restrict s
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
  exact (memLp_one_iff_integrable).mp (h1.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private lemma setIntegral_dyadic_bound (f : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    |∫ x in dyadic j k, f x| ≤ Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖ := by
  let ind : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (dyadic_measurableSet j k) (dyadic_volume_ne_top j k) (1 : ℝ)
  have hinner : ⟪ind, f⟫_ℝ = ∫ x in dyadic j k, f x := by
    rw [L2.inner_def]
    have hcongr : (fun x => ⟪ind x, f x⟫_ℝ) =ᵐ[volume]
        (dyadic j k).indicator (fun x => f x) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume)
        (hs := dyadic_measurableSet j k) (hμs := dyadic_volume_ne_top j k) (c := (1 : ℝ))]
        with x hx
      rw [hx]
      by_cases hxm : x ∈ dyadic j k <;> simp [hxm, RCLike.inner_apply]
    rw [integral_congr_ae hcongr, integral_indicator (dyadic_measurableSet j k)]
  have hnorm : ‖ind‖ = Real.sqrt ((2 : ℝ) ^ (-j)) := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat, norm_one]
    rw [one_mul, dyadic_real_volume, Real.sqrt_eq_rpow]
  rw [← hinner, ← hnorm]
  exact abs_real_inner_le_norm ind f

private lemma sqrt_two_pow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma haarLp_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range fun p : ℤ × ℤ => haarLp p.1 p.2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ j k : ℤ, ⟪haarLp j k, f⟫_ℝ = 0 := by
    intro j k
    exact hf (haarLp j k) (Submodule.subset_span ⟨(j, k), rfl⟩)
  have heq_halves : ∀ j k : ℤ,
      ∫ x in dyadic (j + 1) (2 * k), f x = ∫ x in dyadic (j + 1) (2 * k + 1), f x := by
    intro j k
    have h0 := horth j k
    rw [L2.inner_def] at h0
    have hcongr : (fun x => ⟪haarLp j k x, f x⟫_ℝ) =ᵐ[volume]
        (fun x => Real.sqrt ((2 : ℝ) ^ j) *
          ((dyadic (j + 1) (2 * k)).indicator (fun x => f x) x -
           (dyadic (j + 1) (2 * k + 1)).indicator (fun x => f x) x)) := by
      filter_upwards [(haarFun_memLp j k 2).coeFn_toLp] with x hx
      rw [show haarLp j k x = haarFun j k x from hx]
      simp only [RCLike.inner_apply, conj_trivial, haarFun]
      by_cases h1 : x ∈ dyadic (j + 1) (2 * k) <;>
        by_cases h2 : x ∈ dyadic (j + 1) (2 * k + 1) <;>
        simp [h1, h2] <;> ring
    rw [integral_congr_ae hcongr, integral_const_mul] at h0
    have hsq_ne : Real.sqrt ((2 : ℝ) ^ j) ≠ 0 := (Real.sqrt_pos.mpr (two_zpow_pos j)).ne'
    have hsub0 : ∫ x, ((dyadic (j + 1) (2 * k)).indicator (fun x => f x) x -
        (dyadic (j + 1) (2 * k + 1)).indicator (fun x => f x) x) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hsq_ne
    have hint1 : Integrable ((dyadic (j + 1) (2 * k)).indicator (fun x => f x)) volume :=
      (integrable_indicator_iff (dyadic_measurableSet _ _)).mpr
        (integrableOn_of_memLp_two (lt_top_iff_ne_top.mpr (dyadic_volume_ne_top _ _)))
    have hint2 : Integrable ((dyadic (j + 1) (2 * k + 1)).indicator (fun x => f x)) volume :=
      (integrable_indicator_iff (dyadic_measurableSet _ _)).mpr
        (integrableOn_of_memLp_two (lt_top_iff_ne_top.mpr (dyadic_volume_ne_top _ _)))
    rw [integral_sub hint1 hint2, integral_indicator (dyadic_measurableSet _ _),
      integral_indicator (dyadic_measurableSet _ _)] at hsub0
    linarith
  have hstep : ∀ j k : ℤ,
      ∫ x in dyadic j k, f x = (1 / 2 : ℝ) * ∫ x in dyadic (j - 1) (k / 2), f x := by
    intro j k
    set q : ℤ := k / 2
    have hunion := dyadic_split_union (j - 1) q
    have hdisj := dyadic_split_disjoint (j - 1) q
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hunion hdisj
    have hadd : ∫ x in dyadic (j - 1) q, f x =
        (∫ x in dyadic j (2 * q), f x) + ∫ x in dyadic j (2 * q + 1), f x := by
      rw [hunion, setIntegral_union hdisj (dyadic_measurableSet _ _)
        (integrableOn_of_memLp_two (lt_top_iff_ne_top.mpr (dyadic_volume_ne_top _ _)))
        (integrableOn_of_memLp_two (lt_top_iff_ne_top.mpr (dyadic_volume_ne_top _ _)))]
    have heq := heq_halves (j - 1) q
    rw [hsub] at heq
    have hcases : k = 2 * q ∨ k = 2 * q + 1 := by omega
    rcases hcases with hk | hk <;> rw [hk] <;> linarith
  have hiter : ∀ (m : ℕ) (j k : ℤ),
      ∃ q : ℤ, ∫ x in dyadic j k, f x = (1 / 2 : ℝ) ^ m * ∫ x in dyadic (j - m) q, f x := by
    intro m
    induction m with
    | zero =>
      intro j k
      exact ⟨k, by simp⟩
    | succ m ih =>
      intro j k
      obtain ⟨q, hq⟩ := ih j k
      refine ⟨q / 2, ?_⟩
      rw [hq, hstep (j - m) q]
      have hsub : (j - ↑m) - 1 = j - ↑(m + 1) := by push_cast; ring
      rw [hsub, pow_succ]
      ring
  have hdyadic_zero : ∀ j k : ℤ, ∫ x in dyadic j k, f x = 0 := by
    intro j k
    have hle : ∀ m : ℕ, |∫ x in dyadic j k, f x| ≤
        (1 / Real.sqrt 2) ^ m * (Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖) := by
      intro m
      obtain ⟨q, hq⟩ := hiter m j k
      rw [hq, abs_mul, abs_of_nonneg (by positivity)]
      have hbd := setIntegral_dyadic_bound f (j - m) q
      have hpow : Real.sqrt ((2 : ℝ) ^ (-(j - (m : ℤ)))) =
          (Real.sqrt 2) ^ m * Real.sqrt ((2 : ℝ) ^ (-j)) := by
        have h1 : -(j - (m : ℤ)) = (m : ℤ) + (-j) := by ring
        rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
          Real.sqrt_mul (by positivity), sqrt_two_pow]
      have hmul : (1 / 2 : ℝ) ^ m * (Real.sqrt 2) ^ m = (1 / Real.sqrt 2) ^ m := by
        rw [← mul_pow]
        congr 1
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hpos : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
        linarith
      calc (1 / 2 : ℝ) ^ m * |∫ x in dyadic (j - m) q, f x|
          ≤ (1 / 2 : ℝ) ^ m * (Real.sqrt ((2 : ℝ) ^ (-(j - (m : ℤ)))) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((1 / 2 : ℝ) ^ m * (Real.sqrt 2) ^ m) * (Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖) := by
            rw [hpow]; ring
        _ = (1 / Real.sqrt 2) ^ m * (Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖) := by rw [hmul]
    have htend : Tendsto (fun m : ℕ => (1 / Real.sqrt 2) ^ m * (Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖))
        atTop (nhds (0 * (Real.sqrt ((2 : ℝ) ^ (-j)) * ‖f‖))) := by
      refine Tendsto.mul_const _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_)
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [zero_mul] at htend
    have hnonpos : |∫ x in dyadic j k, f x| ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hle)
    exact abs_eq_zero.mp (le_antisymm hnonpos (abs_nonneg _))
  have hdyadic_span_nat : ∀ (n : ℕ) (k₁ : ℤ) (d : ℕ),
      ∫ x in Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))), f x = 0 := by
    intro n k₁ d
    induction d with
    | zero => simp
    | succ d ih =>
      have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := two_zpow_pos _
      have ha : (k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
          ((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        exact_mod_cast (by omega : k₁ ≤ k₁ + d)
      have hb : ((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
          ((k₁ + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        exact_mod_cast (by omega : k₁ + d ≤ k₁ + (d + 1))
      have hunion : Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
          (((k₁ + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
          Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
            (((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) ∪
          dyadic (n : ℤ) (k₁ + d) := by
        unfold dyadic
        have heq : (((k₁ + (d : ℤ) : ℤ) : ℝ) + 1) = ((k₁ + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [heq]
        exact (Set.Ico_union_Ico_eq_Ico ha hb).symm
      have hdisj : Disjoint (Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
          (((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) (dyadic (n : ℤ) (k₁ + d)) :=
        ico_disjoint_of_le le_rfl
      have h1 : IntegrableOn f (Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
          (((k₁ + (d : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) volume :=
        integrableOn_of_memLp_two measure_Ico_lt_top
      have h2 : IntegrableOn f (dyadic (n : ℤ) (k₁ + d)) volume :=
        integrableOn_of_memLp_two (lt_top_iff_ne_top.mpr (dyadic_volume_ne_top _ _))
      rw [hunion, setIntegral_union hdisj (dyadic_measurableSet _ _) h1 h2,
        ih, hdyadic_zero, add_zero]
  have hdyadic_span : ∀ (n : ℕ) (k₁ k₂ : ℤ),
      ∫ x in Set.Ico ((k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) ((k₂ : ℝ) * (2 : ℝ) ^ (-(n : ℤ))), f x = 0 := by
    intro n k₁ k₂
    by_cases hle : k₁ ≤ k₂
    · have hk₂ : k₂ = k₁ + ((k₂ - k₁).toNat : ℤ) := by omega
      rw [hk₂]
      exact hdyadic_span_nat n k₁ (k₂ - k₁).toNat
    · have hgt : (k₂ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ (k₁ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ (two_zpow_pos _).le
        exact_mod_cast (by omega : k₂ ≤ k₁)
      rw [Set.Ico_eq_empty_of_le hgt, setIntegral_empty]
  have hIco_zero : ∀ a b : ℝ, a < b → ∫ x in Set.Ico a b, f x = 0 := by
    intro a b hab
    let s : ℕ → Set ℝ := fun n =>
      Set.Ico ((⌈a * (2 : ℝ) ^ n⌉ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
              ((⌊b * (2 : ℝ) ^ n⌋ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
    have hs_meas : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_Ico
    have hs_sub : ∀ n, s n ⊆ Set.Ico a b := by
      intro n x hx
      have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : a ≤ (⌈a * (2 : ℝ) ^ n⌉ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
        exact Int.le_ceil _
      have h2 : (⌊b * (2 : ℝ) ^ n⌋ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ b := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hp]
        exact Int.floor_le _
      exact ⟨h1.trans hx.1, lt_of_lt_of_le hx.2 h2⟩
    have hs_int : ∀ n, ∫ x, (s n).indicator (fun x => f x) x = 0 := fun n => by
      rw [integral_indicator (hs_meas n)]
      exact hdyadic_span n _ _
    have hdom_int : Integrable (fun x => ‖(Set.Ico a b).indicator (fun x => f x) x‖) volume :=
      ((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_of_memLp_two measure_Ico_lt_top)).norm
    have hbound : ∀ n, ∀ᵐ x ∂volume,
        ‖(s n).indicator (fun x => f x) x‖ ≤ ‖(Set.Ico a b).indicator (fun x => f x) x‖ := by
      intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ s n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hs_sub n hx)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    have hae_lim : ∀ᵐ x ∂volume,
        Tendsto (fun n => (s n).indicator (fun x => f x) x) atTop
          (nhds ((Set.Ico a b).indicator (fun x => f x) x)) := by
      have hne_a : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
        rw [ae_iff]
        simp
      filter_upwards [hne_a] with x hxa
      by_cases hxab : x ∈ Set.Ico a b
      · have hax : a < x := lt_of_le_of_ne hxab.1 hxa.symm
        have hxb : x < b := hxab.2
        have hmem_ev : ∀ᶠ n : ℕ in atTop, x ∈ s n := by
          obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (x - a))
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (b - x))
          refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
          have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h2n_ge : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          have h1 : 1 / (x - a) < (2 : ℝ) ^ n :=
            lt_of_lt_of_le (hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))) h2n_ge.le
          have h2 : 1 / (b - x) < (2 : ℝ) ^ n :=
            lt_of_lt_of_le (hN₂.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))) h2n_ge.le
          have hlo : (⌈a * (2 : ℝ) ^ n⌉ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ x := by
            rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hp]
            have hceil : (⌈a * (2 : ℝ) ^ n⌉ : ℝ) < a * (2 : ℝ) ^ n + 1 := Int.ceil_lt_add_one _
            have hxa_mul : 1 < (2 : ℝ) ^ n * (x - a) := (div_lt_iff₀ (by linarith)).mp h1
            linarith
          have hhi : x < (⌊b * (2 : ℝ) ^ n⌋ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ hp]
            have hfl : b * (2 : ℝ) ^ n - 1 < (⌊b * (2 : ℝ) ^ n⌋ : ℝ) := Int.sub_one_lt_floor _
            have hbx_mul : 1 < (2 : ℝ) ^ n * (b - x) := (div_lt_iff₀ (by linarith)).mp h2
            linarith
          exact ⟨hlo, hhi⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem_ev] with n hn
        rw [Set.indicator_of_mem hxab, Set.indicator_of_mem hn]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        have hnot : x ∉ s n := fun hn => hxab (hs_sub n hn)
        dsimp only
        rw [Set.indicator_of_notMem hxab, Set.indicator_of_notMem hnot]
    have htend := tendsto_integral_of_dominated_convergence
      (fun x => ‖(Set.Ico a b).indicator (fun x => f x) x‖)
      (fun n => (Lp.aestronglyMeasurable f).indicator (hs_meas n))
      hdom_int hbound hae_lim
    simp_rw [hs_int] at htend
    rw [integral_indicator measurableSet_Ico] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hpos_meas : AEMeasurable (fun x => ENNReal.ofReal (max (f x) 0)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((Lp.aestronglyMeasurable f).aemeasurable).max aemeasurable_const)
  have hneg_meas : AEMeasurable (fun x => ENNReal.ofReal (max (-f x) 0)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((Lp.aestronglyMeasurable f).aemeasurable.neg).max aemeasurable_const)
  let μ₁ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (max (f x) 0))
  let μ₂ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (max (-f x) 0))
  have hμ_fin : ∀ a b : ℝ, a < b → μ₁ (Set.Ico a b) ≠ ⊤ := by
    intro a b _
    rw [withDensity_apply _ measurableSet_Ico]
    have hint : IntegrableOn (fun x => max (f x) 0) (Set.Ico a b) volume :=
      (integrableOn_of_memLp_two measure_Ico_lt_top).pos_part
    have hle : ∫⁻ x in Set.Ico a b, ENNReal.ofReal (max (f x) 0) ∂volume ≤
        ∫⁻ x in Set.Ico a b, ‖max (f x) 0‖ₑ ∂volume :=
      lintegral_mono fun x => by rw [Real.enorm_eq_ofReal (le_max_right _ _)]
    exact (hle.trans_lt hint.2).ne
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_Ico' μ₁ μ₂ hμ_fin fun a b hab => ?_
    rw [withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico]
    have hint : IntegrableOn f (Set.Ico a b) volume :=
      integrableOn_of_memLp_two measure_Ico_lt_top
    have hint_pos : IntegrableOn (fun x => max (f x) 0) (Set.Ico a b) volume := hint.pos_part
    have hint_neg : IntegrableOn (fun x => max (-f x) 0) (Set.Ico a b) volume := hint.neg_part
    have hsplit : ∀ x, f x = max (f x) 0 - max (-f x) 0 := fun x => by
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hsub : ∫ x in Set.Ico a b, max (f x) 0 = ∫ x in Set.Ico a b, max (-f x) 0 := by
      have h0 := hIco_zero a b hab
      have hcongr : ∫ x in Set.Ico a b, f x =
          ∫ x in Set.Ico a b, (max (f x) 0 - max (-f x) 0) :=
        setIntegral_congr_fun measurableSet_Ico fun x _ => hsplit x
      rw [hcongr, integral_sub hint_pos hint_neg] at h0
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (Eventually.of_forall fun _ => le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hint_neg (Eventually.of_forall fun _ => le_max_right _ _),
      hsub]
  have hae_ofReal : (fun x => ENNReal.ofReal (max (f x) 0)) =ᵐ[volume]
      (fun x => ENNReal.ofReal (max (-f x) 0)) :=
    (withDensity_eq_iff_of_sigmaFinite hpos_meas hneg_meas).mp hμ_eq
  have hae_zero : (f : ℝ → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hae_ofReal] with x hx
    dsimp only [Pi.zero_apply]
    have hmax : max (f x) 0 = max (-f x) 0 :=
      (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)] at hmax
      exact hmax
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)] at hmax
      linarith
  exact Lp.ext (hae_zero.trans (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).symm)

private noncomputable def haarBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  HilbertBasis.mkOfOrthogonalEqBot
    (haarLp_orthonormal.comp e e.injective)
    (by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
      exact haarLp_orthogonal_eq_bot)

private lemma haarBasis_ae_eq (n : ℕ) :
    (haarBasis n : ℝ → ℝ) =ᵐ[volume]
      haarFun ((Denumerable.eqv (ℤ × ℤ)).symm n).1 ((Denumerable.eqv (ℤ × ℤ)).symm n).2 := by
  have hcoe : haarBasis n = haarLp ((Denumerable.eqv (ℤ × ℤ)).symm n).1
      ((Denumerable.eqv (ℤ × ℤ)).symm n).2 := by
    unfold haarBasis
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    rfl
  rw [hcoe]
  exact (haarFun_memLp _ _ 2).coeFn_toLp

private lemma main_proof :
    ¬ ∀ (p : ENNReal) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ (b : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
        (hmem : ∀ n, MeasureTheory.MemLp (b n) p MeasureTheory.volume),
        ∀ (f : MeasureTheory.Lp ℝ p MeasureTheory.volume),
          ∃! (c : ℕ → ℝ),
            Filter.Tendsto
              (fun N => ∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n))
              Filter.atTop (nhds f) := by
  intro hall
  have hmem : ∀ n : ℕ, MemLp (haarBasis n) 1 volume := fun n =>
    (haarFun_memLp _ _ 1).ae_eq (haarBasis_ae_eq n).symm
  let f₀ : Lp ℝ 1 (volume : Measure ℝ) :=
    (memLp_indicator_const 1 measurableSet_Ico (1 : ℝ) (Or.inr measure_Ico_lt_top.ne)).toLp
      ((Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
  obtain ⟨c, hc, _⟩ := hall 1 (by norm_num) haarBasis hmem f₀
  have hzero_n : ∀ n : ℕ, ∫ x, ((hmem n).toLp (haarBasis n)) x = 0 := by
    intro n
    rw [integral_congr_ae ((hmem n).coeFn_toLp.trans (haarBasis_ae_eq n))]
    exact haarFun_integral_zero _ _
  have hzero_sum : ∀ N : ℕ,
      ∫ x, (∑ n ∈ Finset.range N, c n • (hmem n).toLp (haarBasis n) : Lp ℝ 1 volume) x = 0 := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      rw [integral_congr_ae (Lp.coeFn_zero ℝ 1 volume)]
      simp only [Pi.zero_apply, integral_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      set S : Lp ℝ 1 volume := ∑ n ∈ Finset.range N, c n • (hmem n).toLp (haarBasis n)
      set T : Lp ℝ 1 volume := c N • (hmem N).toLp (haarBasis N)
      rw [integral_congr_ae (Lp.coeFn_add S T)]
      simp only [Pi.add_apply]
      rw [integral_add (L1.integrable_coeFn S) (L1.integrable_coeFn T), ih, zero_add]
      rw [integral_congr_ae (Lp.coeFn_smul (c N) ((hmem N).toLp (haarBasis N)))]
      simp only [Pi.smul_apply]
      rw [integral_smul, smul_eq_mul, hzero_n N, mul_zero]
  have hf₀_int : ∫ x, f₀ x = 1 := by
    rw [integral_congr_ae
      ((memLp_indicator_const 1 measurableSet_Ico (1 : ℝ) (Or.inr measure_Ico_lt_top.ne)).coeFn_toLp),
      integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ico]
    norm_num
  have hdist : ∀ N : ℕ,
      (1 : ℝ) ≤ ‖(∑ n ∈ Finset.range N, c n • (hmem n).toLp (haarBasis n)) - f₀‖ := by
    intro N
    set S : Lp ℝ 1 volume := ∑ n ∈ Finset.range N, c n • (hmem n).toLp (haarBasis n)
    have hdiff : ∫ x, (S - f₀ : Lp ℝ 1 volume) x = -1 := by
      rw [integral_congr_ae (Lp.coeFn_sub S f₀)]
      simp only [Pi.sub_apply]
      rw [integral_sub (L1.integrable_coeFn S) (L1.integrable_coeFn f₀), hzero_sum N, hf₀_int]
      norm_num
    have hle : |∫ x, (S - f₀ : Lp ℝ 1 volume) x| ≤ ∫ x, ‖(S - f₀ : Lp ℝ 1 volume) x‖ :=
      abs_integral_le_integral_abs
    rw [hdiff, abs_neg, abs_one] at hle
    rw [L1.norm_eq_integral_norm]
    exact hle
  have htend_zero : Tendsto
      (fun N => ‖(∑ n ∈ Finset.range N, c n • (hmem n).toLp (haarBasis n)) - f₀‖)
      atTop (nhds 0) := by
    simpa [sub_self, norm_zero] using (hc.sub_const f₀).norm
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto htend_zero (Eventually.of_forall hdist)
  linarith

end OMA.S_mo_289869_Proof

theorem OMA.solution : type_of% @OMA.S_mo_289869.main :=
  OMA.S_mo_289869_Proof.main_proof
