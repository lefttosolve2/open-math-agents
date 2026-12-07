import OMAStatements.S_mo_285374
import Mathlib

/-!
# Disproof of MathOverflow 285374

We construct a closed subset `A = ladderSet` of `X = ℝ²` (an infinite sequence of horizontal
U-channels of height `~ 1/k` and length `k + 2` accumulating on `[0, ∞) × {0}`) for which:
1. `H²(Γ_A(ℝ², Ω^{•,-∞}_{ℝ²}))` is nontrivial: a locally finite closed distributional `2`-form
   supported in `A` with exponential charges `exp k` along the `k`-th channel has no
   distributional `1`-form primitive supported in `A`, because any finite-order Schwartz bound
   near `(0, 0)` grows only polynomially in `k`;
2. `(R² Γ_A)(ℝ_{ℝ²}) = 0`: both `H²(ℝ², ℝ_{ℝ²})` and `H¹(ℝ² \ A, ℝ_{ℝ²})` vanish, established
   directly on an injective (hence flasque) resolution of `ℝ_{ℝ²}` via rectangle grid gluing,
   monotone exhaustions, and Mayer-Vietoris on `ℝ² \ A`.
-/

namespace Mo285374Proof

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace MeasureTheory OMA.S_mo_285374

/-! ### Section 1: The closed U-channel ladder `ladderSet ⊆ ℝ²` -/

abbrev R2 : Type := Euc 2

noncomputable def pt (x y : ℝ) : R2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

noncomputable def projCLM (j : Fin 2) : R2 →L[ℝ] ℝ := EuclideanSpace.proj j

lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

lemma contDiff_pt : ContDiff ℝ ∞ (fun p : ℝ × ℝ => pt p.1 p.2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

lemma contDiff_pt_left (y : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => pt x y) :=
  contDiff_pt.comp (contDiff_id.prodMk contDiff_const)

lemma contDiff_pt_right (x : ℝ) : ContDiff ℝ ∞ (fun y : ℝ => pt x y) :=
  contDiff_pt.comp (contDiff_const.prodMk contDiff_id)

lemma norm_proj_le_norm (j : Fin 2) (p : R2) : ‖p j‖ ≤ ‖p‖ :=
  PiLp.norm_apply_le p j

lemma norm_pt_ge_abs_fst (x y : ℝ) : |x| ≤ ‖pt x y‖ := by
  simpa [pt, Real.norm_eq_abs] using norm_proj_le_norm 0 (pt x y)

lemma norm_pt_le (x y : ℝ) : ‖pt x y‖ ≤ |x| + |y| := by
  have heq : pt x y = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [pt]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

/-- Top, bottom, and midline heights of the `k`-th U-channel strip (`k : ℕ`). -/
noncomputable def bHt (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
noncomputable def aHt (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
noncomputable def mHt (k : ℕ) : ℝ := (aHt k + bHt k) / 2
noncomputable def gapHt (k : ℕ) : ℝ := bHt k - mHt k

lemma aHt_pos (k : ℕ) : 0 < aHt k := by unfold aHt; positivity
lemma aHt_lt_bHt (k : ℕ) : aHt k < bHt k := by
  unfold aHt bHt
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

lemma aHt_lt_mHt (k : ℕ) : aHt k < mHt k := by unfold mHt; linarith [aHt_lt_bHt k]
lemma mHt_lt_bHt (k : ℕ) : mHt k < bHt k := by unfold mHt; linarith [aHt_lt_bHt k]
lemma bHt_le_one (k : ℕ) : bHt k ≤ 1 := by
  unfold bHt
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma gapHt_pos (k : ℕ) : 0 < gapHt k := sub_pos.2 (mHt_lt_bHt k)
lemma mHt_sub_aHt (k : ℕ) : mHt k - aHt k = gapHt k := by unfold gapHt mHt; ring

lemma gapHt_inv (k : ℕ) : (gapHt k)⁻¹ = 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hg : gapHt k = 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    unfold gapHt mHt aHt bHt
    field_simp
    ring
  rw [hg, one_div, inv_inv]

lemma bHt_le_aHt_of_lt {j k : ℕ} (hjk : j < k) : bHt k ≤ aHt j := by
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  unfold bHt aHt
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma strip_disjoint {j k : ℕ} (hjk : j ≠ k) {y : ℝ}
    (hj1 : aHt j < y) (hj2 : y < bHt j) (hk1 : aHt k < y) (hk2 : y < bHt k) : False := by
  rcases lt_or_gt_of_ne hjk with h | h
  · linarith [bHt_le_aHt_of_lt h]
  · linarith [bHt_le_aHt_of_lt h]

/-- Walls of the `k`-th U-channel: top ray `[0, ∞) × {b_k}`, middle divider `[0, k+2] × {m_k}`,
and left cap `{0} × [m_k, b_k]` of the upper sub-channel. -/
def cellWall (k : ℕ) : Set R2 :=
  { p | 0 ≤ p 0 ∧ p 1 = bHt k } ∪
  { p | 0 ≤ p 0 ∧ p 0 ≤ (k : ℝ) + 2 ∧ p 1 = mHt k } ∪
  { p | p 0 = 0 ∧ mHt k ≤ p 1 ∧ p 1 ≤ bHt k }

/-- Closed U-channel ladder `A ⊆ ℝ²`. -/
def ladderSet : Set R2 :=
  { p | 0 ≤ p 0 ∧ p 1 = 0 } ∪ ⋃ k : ℕ, cellWall k

lemma isClosed_cellWall (k : ℕ) : IsClosed (cellWall k) := by
  have c0 : Continuous (fun p : R2 => p 0) := (projCLM 0).continuous
  have c1 : Continuous (fun p : R2 => p 1) := (projCLM 1).continuous
  refine ((IsClosed.union ?_ ?_).union ?_)
  · exact (isClosed_le continuous_const c0).inter (isClosed_eq c1 continuous_const)
  · exact (isClosed_le continuous_const c0).inter
      ((isClosed_le c0 continuous_const).inter (isClosed_eq c1 continuous_const))
  · exact (isClosed_eq c0 continuous_const).inter
      ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))

lemma cellWall_fst_nonneg {k : ℕ} {p : R2} (hp : p ∈ cellWall k) : 0 ≤ p 0 := by
  rcases hp with (h | h) | h <;> linarith [h.1]

lemma cellWall_snd_bounds {k : ℕ} {p : R2} (hp : p ∈ cellWall k) :
    mHt k ≤ p 1 ∧ p 1 ≤ bHt k := by
  have hm := le_of_lt (mHt_lt_bHt k)
  rcases hp with (h | h) | h
  · exact ⟨h.2 ▸ hm, h.2.le⟩
  · exact ⟨h.2.2.ge, h.2.2 ▸ hm⟩
  · exact ⟨h.2.1, h.2.2⟩

lemma ladderSet_fst_nonneg {p : R2} (hp : p ∈ ladderSet) : 0 ≤ p 0 := by
  rcases hp with h | h
  · exact h.1
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    exact cellWall_fst_nonneg hk

lemma ladderSet_snd_bounds {p : R2} (hp : p ∈ ladderSet) : 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  rcases hp with h | h
  · exact ⟨h.2.ge, by linarith [h.2]⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    obtain ⟨h1, h2⟩ := cellWall_snd_bounds hk
    exact ⟨by linarith [aHt_pos k, aHt_lt_mHt k], h2.trans (bHt_le_one k)⟩

lemma isClosed_ladderSet : IsClosed ladderSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have c0 : Continuous (fun q : R2 => q 0) := (projCLM 0).continuous
  have c1 : Continuous (fun q : R2 => q 1) := (projCLM 1).continuous
  by_cases hx : p 0 < 0
  · refine Filter.mem_of_superset ((isOpen_lt c0 continuous_const).mem_nhds hx) fun q hq hqA => ?_
    linarith [show q 0 < 0 from hq, ladderSet_fst_nonneg hqA]
  by_cases hy : p 1 ≤ 0
  · have hylt : p 1 < 0 := lt_of_le_of_ne hy fun h0 => hp (Or.inl ⟨not_lt.1 hx, h0⟩)
    refine Filter.mem_of_superset ((isOpen_lt c1 continuous_const).mem_nhds hylt) fun q hq hqA => ?_
    linarith [show q 1 < 0 from hq, (ladderSet_snd_bounds hqA).1]
  have hypos : 0 < p 1 := not_le.1 hy
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / p 1)
  have hbN : bHt N < p 1 := by
    unfold bHt
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * p 1 := (div_lt_iff₀ hypos).1 hN
    linarith
  let F : Set R2 := ⋃ k ∈ Finset.range N, cellWall k
  have hFclosed : IsClosed F :=
    (Finset.range N).finite_toSet.isClosed_biUnion fun k _ => isClosed_cellWall k
  have hpF : p ∉ F := fun h => by
    obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h
    exact hp (Or.inr (Set.mem_iUnion.2 ⟨k, hk⟩))
  let W : Set R2 := { q | bHt N < q 1 } ∩ Fᶜ
  have hWopen : IsOpen W := (isOpen_lt continuous_const c1).inter hFclosed.isOpen_compl
  refine Filter.mem_of_superset (hWopen.mem_nhds ⟨hbN, hpF⟩) fun q ⟨hq1, hqF⟩ hqA => ?_
  have hq1' : bHt N < q 1 := hq1
  have hbNpos : 0 < bHt N := (aHt_pos N).trans (aHt_lt_bHt N)
  rcases hqA with h0 | hk
  · linarith [h0.2]
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hk
    by_cases hkN : k < N
    · exact hqF (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hkN, hk⟩)
    · have hNk : (N : ℝ) ≤ k := by exact_mod_cast not_lt.1 hkN
      have hle : bHt k ≤ bHt N := by
        unfold bHt
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [(cellWall_snd_bounds hk).2]

lemma not_mem_ladder_of_strip {k : ℕ} {p : R2} (h1 : aHt k < p 1) (h2 : p 1 < bHt k)
    (hnot : p ∉ cellWall k) : p ∉ ladderSet := by
  rintro (h0 | hk)
  · linarith [aHt_pos k, h0.2]
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hk
    by_cases hjk : j = k
    · exact hnot (hjk ▸ hj)
    · obtain ⟨hm, hb⟩ := cellWall_snd_bounds hj
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · linarith [bHt_le_aHt_of_lt hlt, aHt_lt_mHt j]
      · linarith [bHt_le_aHt_of_lt hgt]

lemma disjoint_slideA (k : ℕ) {p : R2} (hx : 0 < p 0) (hy1 : mHt k < p 1) (hy2 : p 1 < bHt k) :
    p ∉ ladderSet :=
  not_mem_ladder_of_strip ((aHt_lt_mHt k).trans hy1) hy2 fun h => by
    rcases h with (h | h) | h <;> linarith [h.1, h.2]

lemma disjoint_slideB (k : ℕ) {p : R2} (hx : (k : ℝ) + 2 < p 0)
    (hy1 : aHt k < p 1) (hy2 : p 1 < bHt k) : p ∉ ladderSet :=
  not_mem_ladder_of_strip hy1 hy2 fun h => by
    rcases h with (h | h) | h
    · linarith [h.2]
    · linarith [h.2.1]
    · linarith [h.1, Nat.cast_nonneg (α := ℝ) k]

lemma disjoint_slideC (k : ℕ) {p : R2} (hy1 : aHt k < p 1) (hy2 : p 1 < mHt k) :
    p ∉ ladderSet :=
  not_mem_ladder_of_strip hy1 (hy2.trans (mHt_lt_bHt k)) fun h => by
    obtain ⟨hm, _⟩ := cellWall_snd_bounds h; linarith

lemma disjoint_slideD {p : R2} (hx : p 0 < 0) : p ∉ ladderSet :=
  fun h => by linarith [ladderSet_fst_nonneg h]

lemma mem_ladder_mid (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ (k : ℝ) + 2) :
    pt x (mHt k) ∈ ladderSet :=
  Or.inr (Set.mem_iUnion.2 ⟨k, Or.inl (Or.inr ⟨h0, h1, rfl⟩)⟩)

lemma mem_ladder_top (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) : pt x (bHt k) ∈ ladderSet :=
  Or.inr (Set.mem_iUnion.2 ⟨k, Or.inl (Or.inl ⟨h0, rfl⟩)⟩)

/-! ### Section 2: `H²(Γ_A(ℝ², Ω^{•,-∞}_{ℝ²}))` is nontrivial -/

lemma exists_unit_bump :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo 0 1 ∧
      (∀ s, 0 ≤ χ s) ∧ (∫ s in (0 : ℝ)..1, χ s = 1) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds (1 / 2 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  obtain ⟨f, hsupp, _, hsmooth, hrange, hfhalf⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (0 : ℝ) 1) (x := (1 / 2 : ℝ)) (n := (⊤ : ℕ∞)) hmem
  have hnonneg : ∀ s, 0 ≤ f s := fun s => (hrange ⟨s, rfl⟩).1
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, f s := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn f (Set.Icc 0 1) := hsmooth.continuous.continuousOn
    have hint : IntegrableOn f (Set.Icc 0 1) := hcont.integrableOn_compact isCompact_Icc
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) hint).2 ?_
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1
      (isOpen_lt continuous_const hsmooth.continuous) (1 / 2) (by
        change (0 : ℝ) < f (1 / 2); rw [hfhalf]; norm_num)
    let a : ℝ := max 0 (1 / 2 - δ / 2)
    let b : ℝ := min 1 (1 / 2 + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith
    have hsub : Set.Ioo a b ⊆ Function.support f ∩ Set.Icc 0 1 := fun x hx => by
      have hdist : dist x (1 / 2) < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : 1 / 2 - δ / 2 < x := (le_max_right _ _).trans_lt hx.1
        have h2 : x < 1 / 2 + δ / 2 := hx.2.trans_le (min_le_right _ _)
        constructor <;> linarith
      have hfx : (0 : ℝ) < f x := hδ hdist
      exact ⟨ne_of_gt hfx, (le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
    have hvol : (0 : ENNReal) < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  let I : ℝ := ∫ s in (0 : ℝ)..1, f s
  refine ⟨fun s => I⁻¹ * f s, contDiff_const.mul hsmooth, ?_,
    fun s => mul_nonneg (inv_nonneg.2 hint_pos.le) (hnonneg s), ?_⟩
  · exact (closure_minimal (fun s (hs : I⁻¹ * f s ≠ 0) =>
      subset_tsupport f (right_ne_zero_of_mul hs)) (isClosed_tsupport f)).trans hsupp
  · rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ (ne_of_gt hint_pos)]

noncomputable def chi : ℝ → ℝ := exists_unit_bump.choose

lemma chi_smooth : ContDiff ℝ ∞ chi := exists_unit_bump.choose_spec.1
lemma chi_tsupport : tsupport chi ⊆ Set.Ioo 0 1 := exists_unit_bump.choose_spec.2.1
lemma chi_nonneg (s : ℝ) : 0 ≤ chi s := exists_unit_bump.choose_spec.2.2.1 s
lemma chi_integral : ∫ s in (0 : ℝ)..1, chi s = 1 := exists_unit_bump.choose_spec.2.2.2

lemma chi_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : chi s = 0 :=
  Function.notMem_support.1 fun h => by linarith [(chi_tsupport (subset_tsupport chi h)).1]

lemma chi_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : chi s = 0 :=
  Function.notMem_support.1 fun h => by linarith [(chi_tsupport (subset_tsupport chi h)).2]

lemma chi_compact : IsCompact (tsupport chi) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport chi)
    (chi_tsupport.trans Set.Ioo_subset_Icc_self)

lemma chi_integral_of_bounds {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
    ∫ s in a..b, chi s = 1 := by
  have hc : ∀ p q : ℝ, IntervalIntegrable chi volume p q :=
    fun p q => chi_smooth.continuous.intervalIntegrable p q
  have h1 : ∫ s in a..(0 : ℝ), chi s = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => chi_eq_zero_of_le_zero hs.2
  have h2 : ∫ s in (1 : ℝ)..b, chi s = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => chi_eq_zero_of_one_le hs.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc a 0) (hc 0 b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc 0 1) (hc 1 b),
    h1, chi_integral, h2, zero_add, add_zero]

/-- Smooth 1D test function predicate and primitive operator `prim1D`. -/
noncomputable def theta (s : ℝ) : ℝ := chi (s + 1)

lemma theta_smooth : ContDiff ℝ ∞ theta := chi_smooth.comp (contDiff_id.add contDiff_const)

lemma tsupport_affine (a b : ℝ) (ha : 0 < a) :
    tsupport (fun s : ℝ => chi ((s - b) / a)) ⊆ Set.Ioo b (b + a) := by
  let g : ℝ → ℝ := fun s => (s - b) / a
  have hg : Continuous g := (continuous_id.sub continuous_const).div_const a
  have hsub : tsupport (chi ∘ g) ⊆ g ⁻¹' tsupport chi :=
    closure_minimal (fun s hs => subset_tsupport chi hs) ((isClosed_tsupport chi).preimage hg)
  intro s hs
  have hgs := chi_tsupport (hsub hs)
  have h1 : 0 < s - b := (div_pos_iff_of_pos_right ha).1 hgs.1
  have h2 : s - b < a := (div_lt_one ha).1 hgs.2
  exact ⟨by linarith, by linarith⟩

lemma affine_bump_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => a⁻¹ * chi ((s - b) / a)) :=
  contDiff_const.mul (chi_smooth.comp ((contDiff_id.sub contDiff_const).div_const a))

lemma affine_bump_tsupport {a : ℝ} (b : ℝ) (ha : 0 < a) :
    tsupport (fun s : ℝ => a⁻¹ * chi ((s - b) / a)) ⊆ Set.Ioo b (b + a) :=
  (closure_minimal (fun s (hs : a⁻¹ * chi ((s - b) / a) ≠ 0) =>
    subset_tsupport (fun t => chi ((t - b) / a)) (right_ne_zero_of_mul hs))
    (isClosed_tsupport _)).trans (tsupport_affine a b ha)

lemma affine_bump_integral {a b p q : ℝ} (ha : 0 < a) (hp : p ≤ b) (hq : b + a ≤ q) :
    ∫ s in p..q, a⁻¹ * chi ((s - b) / a) = 1 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u => chi (u / a)) b,
    intervalIntegral.integral_comp_div (fun u => chi u) (ne_of_gt ha),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), one_mul]
  refine chi_integral_of_bounds ?_ ?_
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  · exact (one_le_div ha).2 (by linarith)

lemma theta_tsupport' : tsupport theta ⊆ Set.Ioo (-1) 0 := by
  have h := tsupport_affine 1 (-1) zero_lt_one
  have heq : (fun s : ℝ => chi ((s - -1) / 1)) = theta := funext fun s => by
    unfold theta; congr 1; ring
  have hr : (-1 : ℝ) + 1 = 0 := by ring
  rwa [heq, hr] at h

lemma theta_integral {p q : ℝ} (hp : p ≤ -1) (hq : 0 ≤ q) : ∫ s in p..q, theta s = 1 := by
  have h := affine_bump_integral (a := 1) (b := -1) (p := p) (q := q) zero_lt_one hp (by linarith)
  simpa [theta, sub_neg_eq_add] using h

lemma int_eq_zero_of_forall {f : ℝ → ℝ} {a b : ℝ} (h : ∀ s ∈ Set.uIoc a b, f s = 0) :
    ∫ s in a..b, f s = 0 :=
  (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)).trans
    intervalIntegral.integral_zero

/-- Smooth compactly supported difference primitive `diffPrim f₁ f₂ x = ∫ s in a..x, (f₁ s - f₂ s)`
for `f₁, f₂ ∈ C_c^∞((a, b))` with equal integrals over `a..b`. -/
noncomputable def diffPrim (a : ℝ) (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in a..x, (f₁ s - f₂ s)

lemma diffPrim_hasDerivAt (a : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (x : ℝ) :
    HasDerivAt (diffPrim a f₁ f₂) (f₁ x - f₂ x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((h₁.sub h₂).continuous.intervalIntegrable a x)
    ((h₁.sub h₂).continuous.stronglyMeasurableAtFilter volume (nhds x))
    (h₁.sub h₂).continuous.continuousAt

lemma diffPrim_smooth (a : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (diffPrim a f₁ f₂) := by
  refine contDiff_infty.2 fun k => ?_
  cases k with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2
      fun x => (diffPrim_hasDerivAt a h₁ h₂ x).continuousAt)
  | succ k =>
    exact (contDiff_succ_iff_deriv (n := (k : ℕ∞))).2
      ⟨fun x => (diffPrim_hasDerivAt a h₁ h₂ x).differentiableAt, by simp, by
        have hd : deriv (diffPrim a f₁ f₂) = fun x => f₁ x - f₂ x :=
          funext fun x => (diffPrim_hasDerivAt a h₁ h₂ x).deriv
        rw [hd]
        exact (h₁.sub h₂).of_le (by exact_mod_cast le_top)⟩

lemma diffPrim_tsupport {a b : ℝ} {f₁ f₂ : ℝ → ℝ} (_ : a < b)
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (hs₁ : tsupport f₁ ⊆ Set.Ioo a b) (hs₂ : tsupport f₂ ⊆ Set.Ioo a b)
    (hint : ∫ s in a..b, f₁ s = ∫ s in a..b, f₂ s) :
    tsupport (diffPrim a f₁ f₂) ⊆ Set.Ioo a b := by
  have hK : IsCompact (tsupport f₁ ∪ tsupport f₂) :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport f₁)
      (hs₁.trans Set.Ioo_subset_Icc_self)).union
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport f₂)
        (hs₂.trans Set.Ioo_subset_Icc_self))
  have hsub : tsupport f₁ ∪ tsupport f₂ ⊆ Set.Ioo a b := Set.union_subset hs₁ hs₂
  by_cases hne : (tsupport f₁ ∪ tsupport f₂).Nonempty
  · obtain ⟨x₁, hx₁mem, hx₁min⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨x₂, hx₂mem, hx₂max⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
    have ha1 : a < x₁ := (hsub hx₁mem).1
    have h2b : x₂ < b := (hsub hx₂mem).2
    have hzero_left : ∀ s < x₁, f₁ s - f₂ s = 0 := fun s hs => by
      have hf1 : f₁ s = 0 := Function.notMem_support.1 fun h =>
        not_le.2 hs (hx₁min (Or.inl (subset_tsupport f₁ h)))
      have hf2 : f₂ s = 0 := Function.notMem_support.1 fun h =>
        not_le.2 hs (hx₁min (Or.inr (subset_tsupport f₂ h)))
      rw [hf1, hf2, sub_self]
    have hzero_right : ∀ s > x₂, f₁ s - f₂ s = 0 := fun s hs => by
      have hf1 : f₁ s = 0 := Function.notMem_support.1 fun h =>
        not_le.2 hs (hx₂max (Or.inl (subset_tsupport f₁ h)))
      have hf2 : f₂ s = 0 := Function.notMem_support.1 fun h =>
        not_le.2 hs (hx₂max (Or.inr (subset_tsupport f₂ h)))
      rw [hf1, hf2, sub_self]
    refine (closure_minimal (fun x hx => ?_) isClosed_Icc).trans
      (Set.Icc_subset_Ioo ha1 h2b)
    refine ⟨not_lt.1 fun hlt => hx ?_, not_lt.1 fun hgt => hx ?_⟩
    · unfold diffPrim
      exact int_eq_zero_of_forall fun s hs =>
        hzero_left s (lt_of_le_of_lt (Set.uIoc_subset_uIcc hs).2 (max_lt ha1 hlt))
    · unfold diffPrim
      have hci : ∀ p q, IntervalIntegrable (fun s => f₁ s - f₂ s) volume p q :=
        fun p q => (h₁.sub h₂).continuous.intervalIntegrable p q
      have hab0 : ∫ s in a..b, (f₁ s - f₂ s) = 0 := by
        rw [intervalIntegral.integral_sub (h₁.continuous.intervalIntegrable a b)
          (h₂.continuous.intervalIntegrable a b), hint, sub_self]
      have hbx0 : ∫ s in b..x, (f₁ s - f₂ s) = 0 :=
        int_eq_zero_of_forall fun s hs =>
          hzero_right s (lt_of_lt_of_le (lt_min h2b hgt) (Set.uIoc_subset_uIcc hs).1)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hci a b) (hci b x),
        hab0, hbx0, add_zero]
  · rw [Set.not_nonempty_iff_eq_empty, Set.union_empty_iff] at hne
    have h0 : diffPrim a f₁ f₂ = 0 := funext fun x => by
      have hf1 : f₁ = 0 := tsupport_eq_empty_iff.1 hne.1
      have hf2 : f₂ = 0 := tsupport_eq_empty_iff.1 hne.2
      simp [diffPrim, hf1, hf2]
    rw [h0, tsupport_eq_empty_iff.2 rfl]
    exact Set.empty_subset _

/-- Tensor product test function `(f ⊗ g)(p) = f (p 0) * g (p 1)`. -/
noncomputable def tensorTest {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : IsCompact (tsupport f)) (hgc : IsCompact (tsupport g)) :
    testFunSubmodule 2 Set.univ := by
  refine ⟨fun p => f (p 0) * g (p 1),
    (hf.comp (projCLM 0).contDiff).mul (hg.comp (projCLM 1).contDiff),
    Set.subset_univ _, ?_⟩
  have hsub : tsupport (fun p : R2 => f (p 0) * g (p 1)) ⊆
      (fun q : ℝ × ℝ => pt q.1 q.2) '' (tsupport f ×ˢ tsupport g) := by
    have hK : IsCompact ((fun q : ℝ × ℝ => pt q.1 q.2) '' (tsupport f ×ˢ tsupport g)) :=
      (hfc.prod hgc).image contDiff_pt.continuous
    refine closure_minimal (fun p (hp : f (p 0) * g (p 1) ≠ 0) => ?_) hK.isClosed
    exact ⟨(p 0, p 1), ⟨subset_tsupport f (left_ne_zero_of_mul hp),
      subset_tsupport g (right_ne_zero_of_mul hp)⟩, by ext i; fin_cases i <;> rfl⟩
  exact ((hfc.prod hgc).image contDiff_pt.continuous).of_isClosed_subset (isClosed_tsupport _) hsub

lemma tensorTest_tsupport {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : IsCompact (tsupport f)) (hgc : IsCompact (tsupport g))
    {p : R2} (hp : p ∈ tsupport (tensorTest hf hg hfc hgc).1) :
    p 0 ∈ tsupport f ∧ p 1 ∈ tsupport g := by
  have hclosed : IsClosed { q : R2 | q 0 ∈ tsupport f ∧ q 1 ∈ tsupport g } :=
    ((isClosed_tsupport f).preimage (projCLM 0).continuous).inter
      ((isClosed_tsupport g).preimage (projCLM 1).continuous)
  refine closure_minimal ?_ hclosed hp
  intro q hq
  change f (q 0) * g (q 1) ≠ 0 at hq
  exact ⟨subset_tsupport f (left_ne_zero_of_mul hq),
    subset_tsupport g (right_ne_zero_of_mul hq)⟩

lemma partial0_tensor {f f' g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (hg : ContDiff ℝ ∞ g) (hfc : IsCompact (tsupport f)) (hf'c : IsCompact (tsupport f'))
    (hgc : IsCompact (tsupport g)) (hd : ∀ x, HasDerivAt f (f' x) x) :
    partialTestFun 0 (tensorTest hf hg hfc hgc) = tensorTest hf' hg hf'c hgc := by
  apply Subtype.ext; funext p
  change fderiv ℝ (fun q : R2 => f (q 0) * g (q 1)) p (EuclideanSpace.single 0 1) =
    f' (p 0) * g (p 1)
  have h1 : HasFDerivAt (fun q : R2 => f (q 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (f' (p 0))).comp (projCLM 0)) p :=
    (hd (p 0)).hasFDerivAt.comp p (projCLM 0).hasFDerivAt
  have h2 : HasFDerivAt (fun q : R2 => g (q 1))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (p 1))).comp (projCLM 1)) p :=
    (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      p (projCLM 1).hasFDerivAt
  have hm := (h1.mul h2).fderiv
  change fderiv ℝ (fun q : R2 => f (q 0) * g (q 1)) p = _ at hm
  rw [hm]
  simp [projCLM]; ring

lemma partial1_tensor {f g g' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hfc : IsCompact (tsupport f)) (hgc : IsCompact (tsupport g))
    (hg'c : IsCompact (tsupport g')) (hd : ∀ y, HasDerivAt g (g' y) y) :
    partialTestFun 1 (tensorTest hf hg hfc hgc) = tensorTest hf hg' hfc hg'c := by
  apply Subtype.ext; funext p
  change fderiv ℝ (fun q : R2 => f (q 0) * g (q 1)) p (EuclideanSpace.single 1 1) =
    f (p 0) * g' (p 1)
  have h1 : HasFDerivAt (fun q : R2 => f (q 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f (p 0))).comp (projCLM 0)) p :=
    (hf.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      p (projCLM 0).hasFDerivAt
  have h2 : HasFDerivAt (fun q : R2 => g (q 1))
      ((ContinuousLinearMap.toSpanSingleton ℝ (g' (p 1))).comp (projCLM 1)) p :=
    (hd (p 1)).hasFDerivAt.comp p (projCLM 1).hasFDerivAt
  have hm := (h1.mul h2).fderiv
  change fderiv ℝ (fun q : R2 => f (q 0) * g (q 1)) p = _ at hm
  rw [hm]
  simp [projCLM]

lemma compact_of_Ioo {a b : ℝ} {f : ℝ → ℝ} (h : tsupport f ⊆ Set.Ioo a b) :
    IsCompact (tsupport f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (h.trans Set.Ioo_subset_Icc_self)

/-- The closed distributional 2-form `α` supported in `ladderSet` and its global `L¹_loc`
1-form primitive `η₁ dx`. -/
noncomputable def alphaTerm (k : ℕ) (φ : R2 → ℝ) : ℝ :=
  Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
    chi (x - ((k : ℝ) + 1)) * (φ (pt x (mHt k)) - φ (pt x (bHt k)))

noncomputable def eta1Term (k : ℕ) (φ : R2 → ℝ) : ℝ :=
  -Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
    chi (x - ((k : ℝ) + 1)) * (∫ y in (mHt k)..(bHt k), φ (pt x y))

lemma phi_zero_of_ball {φ : R2 → ℝ} {R : ℝ} (hφ : tsupport φ ⊆ Metric.closedBall 0 R)
    {x y : ℝ} (hx : R < x) : φ (pt x y) = 0 :=
  Function.notMem_support.1 fun hs => by
    have hmem : ‖pt x y‖ ≤ R := by simpa using hφ (subset_tsupport φ hs)
    have habs := norm_pt_ge_abs_fst x y
    linarith [le_abs_self x]

lemma alphaTerm_eq_zero_of_ball {φ : R2 → ℝ} {R : ℝ} (hφ : tsupport φ ⊆ Metric.closedBall 0 R)
    {k : ℕ} (hk : R < (k : ℝ) + 1) : alphaTerm k φ = 0 := by
  unfold alphaTerm
  suffices h : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
      chi (x - ((k : ℝ) + 1)) * (φ (pt x (mHt k)) - φ (pt x (bHt k)))) = 0 by
    rw [h, mul_zero]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  rw [phi_zero_of_ball hφ (hk.trans_le hx.1.le), phi_zero_of_ball hφ (hk.trans_le hx.1.le),
    sub_self, mul_zero]

lemma eta1Term_eq_zero_of_ball {φ : R2 → ℝ} {R : ℝ} (hφ : tsupport φ ⊆ Metric.closedBall 0 R)
    {k : ℕ} (hk : R < (k : ℝ) + 1) : eta1Term k φ = 0 := by
  unfold eta1Term
  suffices h : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
      chi (x - ((k : ℝ) + 1)) * (∫ y in (mHt k)..(bHt k), φ (pt x y))) = 0 by
    rw [h, mul_zero]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hy0 : (∫ y in (mHt k)..(bHt k), φ (pt x y)) = 0 :=
    int_eq_zero_of_forall fun y _ =>
      phi_zero_of_ball hφ (hk.trans_le hx.1.le)
  rw [hy0, mul_zero]

lemma tsum_alpha_eq_sum {φ : R2 → ℝ} {N : ℕ}
    (hφ : tsupport φ ⊆ Metric.closedBall 0 (N : ℝ)) :
    (∑' k : ℕ, alphaTerm k φ) = ∑ k ∈ Finset.range N, alphaTerm k φ :=
  tsum_eq_sum fun k hk => alphaTerm_eq_zero_of_ball hφ (by
    have : N ≤ k := not_lt.1 (Finset.mem_range.not.1 hk)
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith)

lemma tsum_eta1_eq_sum {φ : R2 → ℝ} {N : ℕ}
    (hφ : tsupport φ ⊆ Metric.closedBall 0 (N : ℝ)) :
    (∑' k : ℕ, eta1Term k φ) = ∑ k ∈ Finset.range N, eta1Term k φ :=
  tsum_eq_sum fun k hk => eta1Term_eq_zero_of_ball hφ (by
    have : N ≤ k := not_lt.1 (Finset.mem_range.not.1 hk)
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith)

lemma exists_nat_ball_of_compact {K : Set R2} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ Metric.closedBall 0 (N : ℝ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  exact ⟨N, hR.trans (Metric.closedBall_subset_closedBall hN)⟩

noncomputable def alphaLinear : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ where
  toFun φ := ∑' k : ℕ, alphaTerm k φ.1
  map_add' φ ψ := by
    obtain ⟨N, hN⟩ := exists_nat_ball_of_compact (φ.2.2.2.union ψ.2.2.2)
    have hφ : tsupport φ.1 ⊆ Metric.closedBall 0 N := Set.subset_union_left.trans hN
    have hψ : tsupport ψ.1 ⊆ Metric.closedBall 0 N := Set.subset_union_right.trans hN
    have hφψ : tsupport (φ + ψ).1 ⊆ Metric.closedBall 0 N := (tsupport_add φ.1 ψ.1).trans hN
    rw [tsum_alpha_eq_sum hφψ, tsum_alpha_eq_sum hφ, tsum_alpha_eq_sum hψ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold alphaTerm
    have hf : Continuous (fun x => chi (x - (k + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))) :=
      (chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        ((φ.2.1.continuous.comp (contDiff_pt_left _).continuous).sub
          (φ.2.1.continuous.comp (contDiff_pt_left _).continuous))
    have hg : Continuous (fun x => chi (x - (k + 1)) * (ψ.1 (pt x (mHt k)) - ψ.1 (pt x (bHt k)))) :=
      (chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        ((ψ.2.1.continuous.comp (contDiff_pt_left _).continuous).sub
          (ψ.2.1.continuous.comp (contDiff_pt_left _).continuous))
    have heq : (fun x => chi (x - (k + 1)) *
        ((φ.1 (pt x (mHt k)) + ψ.1 (pt x (mHt k))) -
          (φ.1 (pt x (bHt k)) + ψ.1 (pt x (bHt k))))) =
      fun x => chi (x - (k + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k))) +
        chi (x - (k + 1)) * (ψ.1 (pt x (mHt k)) - ψ.1 (pt x (bHt k))) :=
      funext fun _ => by ring
    change Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        chi (x - (k + 1)) * ((φ.1 (pt x (mHt k)) + ψ.1 (pt x (mHt k))) -
          (φ.1 (pt x (bHt k)) + ψ.1 (pt x (bHt k)))) = _
    rw [heq, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      mul_add]
  map_smul' c φ := by
    obtain ⟨N, hN⟩ := exists_nat_ball_of_compact φ.2.2.2
    have hcφ : tsupport (c • φ).1 ⊆ Metric.closedBall 0 N :=
      (tsupport_smul_subset_right (fun _ : R2 => c) φ.1).trans hN
    rw [tsum_alpha_eq_sum hcφ, tsum_alpha_eq_sum hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold alphaTerm
    have heq : (fun x => chi (x - (k + 1)) * (c * φ.1 (pt x (mHt k)) - c * φ.1 (pt x (bHt k)))) =
        fun x => c * (chi (x - (k + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))) :=
      funext fun _ => by ring
    change Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        chi (x - (k + 1)) * (c * φ.1 (pt x (mHt k)) - c * φ.1 (pt x (bHt k))) = _
    rw [heq, intervalIntegral.integral_const_mul]; ring

noncomputable def eta1Linear : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ where
  toFun φ := ∑' k : ℕ, eta1Term k φ.1
  map_add' φ ψ := by
    obtain ⟨N, hN⟩ := exists_nat_ball_of_compact (φ.2.2.2.union ψ.2.2.2)
    have hφ : tsupport φ.1 ⊆ Metric.closedBall 0 N := Set.subset_union_left.trans hN
    have hψ : tsupport ψ.1 ⊆ Metric.closedBall 0 N := Set.subset_union_right.trans hN
    have hφψ : tsupport (φ + ψ).1 ⊆ Metric.closedBall 0 N := (tsupport_add φ.1 ψ.1).trans hN
    rw [tsum_eta1_eq_sum hφψ, tsum_eta1_eq_sum hφ, tsum_eta1_eq_sum hψ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold eta1Term
    have hint_y : ∀ x, (∫ y in (mHt k)..(bHt k), (φ.1 (pt x y) + ψ.1 (pt x y))) =
        (∫ y in (mHt k)..(bHt k), φ.1 (pt x y)) + (∫ y in (mHt k)..(bHt k), ψ.1 (pt x y)) :=
      fun x => intervalIntegral.integral_add
        ((φ.2.1.continuous.comp (contDiff_pt_right x).continuous).intervalIntegrable _ _)
        ((ψ.2.1.continuous.comp (contDiff_pt_right x).continuous).intervalIntegrable _ _)
    have hcf : Continuous (fun x => chi (x - (k + 1)) * ∫ y in (mHt k)..(bHt k), φ.1 (pt x y)) :=
      (chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => φ.1 (pt x y))
          (φ.2.1.continuous.comp contDiff_pt.continuous) (mHt k) (bHt k))
    have hcg : Continuous (fun x => chi (x - (k + 1)) * ∫ y in (mHt k)..(bHt k), ψ.1 (pt x y)) :=
      (chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => ψ.1 (pt x y))
          (ψ.2.1.continuous.comp contDiff_pt.continuous) (mHt k) (bHt k))
    change -Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        chi (x - (k + 1)) * (∫ y in (mHt k)..(bHt k), (φ.1 (pt x y) + ψ.1 (pt x y))) = _
    simp_rw [hint_y, mul_add]
    rw [intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
      mul_add]
  map_smul' c φ := by
    obtain ⟨N, hN⟩ := exists_nat_ball_of_compact φ.2.2.2
    have hcφ : tsupport (c • φ).1 ⊆ Metric.closedBall 0 N :=
      (tsupport_smul_subset_right (fun _ : R2 => c) φ.1).trans hN
    rw [tsum_eta1_eq_sum hcφ, tsum_eta1_eq_sum hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold eta1Term
    change -Real.exp k * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        chi (x - (k + 1)) * (∫ y in (mHt k)..(bHt k), c * φ.1 (pt x y)) = _
    simp_rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (chi _) c, mul_assoc]
    rw [intervalIntegral.integral_const_mul]; ring

lemma abs_apply_le_of_iter0 {φ : R2 → ℝ} {K : Set R2} {B : ℝ} (hB : 0 ≤ B)
    (hφ : tsupport φ ⊆ K) (hb : ∀ x ∈ K, ‖iteratedFDeriv ℝ 0 φ x‖ ≤ B) (p : R2) :
    |φ p| ≤ B := by
  by_cases hp : p ∈ K
  · have h := hb p hp
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  · have h0 : φ p = 0 := Function.notMem_support.1 fun hs => hp (hφ (subset_tsupport φ hs))
    rw [h0, abs_zero]; exact hB

lemma alpha_schwartz : IsSchwartzContinuous alphaLinear := by
  intro K hK _
  obtain ⟨N, hN⟩ := exists_nat_ball_of_compact hK
  refine ⟨0, ∑ k ∈ Finset.range N, 2 * Real.exp k,
    Finset.sum_nonneg fun k _ => by positivity, fun φ B hB hφ hb => ?_⟩
  have hb0 : ∀ p, |φ.1 p| ≤ B := abs_apply_le_of_iter0 hB hφ (hb 0 le_rfl)
  change |∑' k : ℕ, alphaTerm k φ.1| ≤ _
  rw [tsum_alpha_eq_sum (hφ.trans hN), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  unfold alphaTerm
  rw [abs_mul, abs_of_pos (Real.exp_pos k)]
  have h1 : |∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
      chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))| ≤ 2 * B := by
    have hci : IntervalIntegrable (fun x => chi (x - ((k : ℝ) + 1)) * (2 * B)) volume
        ((k : ℝ) + 1) ((k : ℝ) + 2) :=
      ((chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        continuous_const).intervalIntegrable _ _
    have hfi : IntervalIntegrable (fun x =>
        |chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))|) volume
        ((k : ℝ) + 1) ((k : ℝ) + 2) :=
      (((chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        ((φ.2.1.continuous.comp (contDiff_pt_left _).continuous).sub
          (φ.2.1.continuous.comp (contDiff_pt_left _).continuous))).abs).intervalIntegrable _ _
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k))))
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    have hmono : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        |chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))|) ≤
        ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), chi (x - ((k : ℝ) + 1)) * (2 * B) :=
      intervalIntegral.integral_mono_on (by linarith) hfi hci fun x _ => by
        rw [abs_mul, abs_of_nonneg (chi_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg _)
        linarith [abs_sub (φ.1 (pt x (mHt k))) (φ.1 (pt x (bHt k))),
          hb0 (pt x (mHt k)), hb0 (pt x (bHt k))]
    have heval : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), chi (x - ((k : ℝ) + 1)) * (2 * B)) =
        2 * B := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right chi ((k : ℝ) + 1)]
      have hsub1 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
      have hsub2 : (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 := by ring
      rw [hsub1, hsub2, chi_integral, one_mul]
    exact hle.trans (hmono.trans_eq heval)
  nlinarith [Real.exp_pos k]

lemma eta1_schwartz : IsSchwartzContinuous eta1Linear := by
  intro K hK _
  obtain ⟨N, hN⟩ := exists_nat_ball_of_compact hK
  refine ⟨0, ∑ k ∈ Finset.range N, Real.exp k,
    Finset.sum_nonneg fun k _ => by positivity, fun φ B hB hφ hb => ?_⟩
  have hb0 : ∀ p, |φ.1 p| ≤ B := abs_apply_le_of_iter0 hB hφ (hb 0 le_rfl)
  change |∑' k : ℕ, eta1Term k φ.1| ≤ _
  rw [tsum_eta1_eq_sum (hφ.trans hN), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  unfold eta1Term
  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos k)]
  have hyb : ∀ x, |∫ y in (mHt k)..(bHt k), φ.1 (pt x y)| ≤ B := fun x => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := mHt k) (b := bHt k)
      (C := B) (f := fun y => φ.1 (pt x y)) fun y _ => by simpa using hb0 (pt x y)
    rw [Real.norm_eq_abs, show bHt k - mHt k = gapHt k from rfl, abs_of_pos (gapHt_pos k)] at h1
    have hgap1 : gapHt k ≤ 1 := by
      unfold gapHt; linarith [aHt_pos k, aHt_lt_mHt k, bHt_le_one k]
    exact h1.trans (mul_le_of_le_one_right hB hgap1)
  have h1 : |∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
      chi (x - ((k : ℝ) + 1)) * (∫ y in (mHt k)..(bHt k), φ.1 (pt x y))| ≤ B := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => chi (x - ((k : ℝ) + 1)) * (∫ y in (mHt k)..(bHt k), φ.1 (pt x y)))
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    have hcf : Continuous (fun x =>
        |chi (x - (k + 1)) * ∫ y in (mHt k)..(bHt k), φ.1 (pt x y)|) :=
      (((chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => φ.1 (pt x y))
          (φ.2.1.continuous.comp contDiff_pt.continuous) (mHt k) (bHt k))).abs)
    have hcg : Continuous (fun x => chi (x - ((k : ℝ) + 1)) * B) :=
      (chi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
      (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun x _ => by
        rw [abs_mul, abs_of_nonneg (chi_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hyb x) (chi_nonneg _)
    have heval : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), chi (x - ((k : ℝ) + 1)) * B) = B := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right chi ((k : ℝ) + 1)]
      have hsub1 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
      have hsub2 : (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 := by ring
      rw [hsub1, hsub2, chi_integral, one_mul]
    exact hle.trans (hmono.trans_eq heval)
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos k).le

lemma eta1_partial1 (φ : testFunSubmodule 2 Set.univ) :
    eta1Linear (partialTestFun 1 φ) = alphaLinear φ := by
  obtain ⟨N, hN⟩ := exists_nat_ball_of_compact φ.2.2.2
  have hp : tsupport (partialTestFun 1 φ).1 ⊆ Metric.closedBall 0 N :=
    (closure_minimal (fun x (hx : (partialTestFun 1 φ).1 x ≠ 0) =>
      Classical.byContradiction fun hnot =>
        hx (have hev : φ.1 =ᶠ[nhds x] (0 : R2 → ℝ) :=
              Filter.eventually_of_mem ((isClosed_tsupport φ.1).isOpen_compl.mem_nhds hnot)
                fun _ hy => Function.notMem_support.1 fun hys => hy (subset_tsupport φ.1 hys)
            congrArg (fun L : R2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 1))
              (hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))))
      (isClosed_tsupport φ.1)).trans hN
  change (∑' k : ℕ, eta1Term k (partialTestFun 1 φ).1) = ∑' k : ℕ, alphaTerm k φ.1
  rw [tsum_eta1_eq_sum hp, tsum_alpha_eq_sum hN]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold eta1Term alphaTerm
  have hftc : ∀ x, (∫ y in (mHt k)..(bHt k), (partialTestFun 1 φ).1 (pt x y)) =
      φ.1 (pt x (bHt k)) - φ.1 (pt x (mHt k)) := fun x => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => φ.1 (pt x y)) (fun y _ => ?_)
      (((partialTestFun 1 φ).2.1.continuous.comp
        (contDiff_pt_right x).continuous).intervalIntegrable _ _)
    have hpt : HasDerivAt (fun y : ℝ => pt x y) (EuclideanSpace.single 1 1) y := by
      have heq : (fun y : ℝ => pt x y) = fun y : ℝ =>
          pt x 0 + y • EuclideanSpace.single 1 1 := funext fun y => by
        ext i; fin_cases i <;> simp [pt]
      rw [heq]
      simpa using ((hasDerivAt_id y).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (pt x 0)
    exact (φ.2.1.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hpt
  have hneg : (fun x => chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (bHt k)) - φ.1 (pt x (mHt k)))) =
      fun x => -(chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))) :=
    funext fun _ => by ring
  simp_rw [hftc, hneg, intervalIntegral.integral_neg]
  ring

/-- Skew-symmetric 2-form `α dx₀ ∧ dx₁` on `ℝ²`. -/
noncomputable def alphaForm (v : Fin 2 → Fin 2) : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ :=
  if v 0 = 0 ∧ v 1 = 1 then alphaLinear
  else if v 0 = 1 ∧ v 1 = 0 then -alphaLinear
  else 0

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma alphaForm_isLocal : IsLocalDistForm 2 2 Set.univ alphaForm := by
  refine ⟨fun v => ?_, fun v σ => ?_⟩
  · unfold alphaForm
    split_ifs
    · exact alpha_schwartz
    · intro K hK hKu
      obtain ⟨M, C, hC, hb⟩ := alpha_schwartz K hK hKu
      exact ⟨M, C, hC, fun φ B hB hφ h => by
        change |-alphaLinear φ| ≤ C * B; rw [abs_neg]; exact hb φ B hB hφ h⟩
    · exact fun _ _ _ => ⟨0, 0, le_rfl, fun _ _ _ _ _ => by simp⟩
  · have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      rcases fin2_cases (σ 0) with h0 | h0
      · left; apply Equiv.ext; intro i; fin_cases i
        · exact h0
        · rcases fin2_cases (σ 1) with h1 | h1
          · exact absurd (σ.injective (h1.trans h0.symm)) (by norm_num)
          · exact h1
      · right; apply Equiv.ext; intro i; fin_cases i
        · exact h0
        · rcases fin2_cases (σ 1) with h1 | h1
          · exact h1
          · exact absurd (σ.injective (h1.trans h0.symm)) (by norm_num)
    rcases hσ with rfl | rfl
    · simp
    · have hsgn : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ) = -1 := by
        rw [Equiv.Perm.sign_swap (by norm_num : (0 : Fin 2) ≠ 1)]; norm_num
      rw [hsgn]
      ext φ
      rcases fin2_cases (v 0) with h0 | h0 <;>
        rcases fin2_cases (v 1) with h1 | h1 <;>
        simp [alphaForm, Function.comp, h0, h1]

lemma atlas_R2_eq (e : atlas R2 R2) : e.1 = OpenPartialHomeomorph.refl R2 := by
  have he : e.1 ∈ ({OpenPartialHomeomorph.refl R2} : Set (OpenPartialHomeomorph R2 R2)) := e.2
  exact Set.mem_singleton_iff.1 he

noncomputable def alphaCocycle : distCocycleSubmodule 2 R2 ladderSet 2 := by
  let ξ : AtlasDistForm 2 R2 2 := fun e v =>
    (alphaForm v).comp
      ({ toFun := fun φ => ⟨φ.1, φ.2.1, Set.subset_univ _, φ.2.2.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => Subtype.ext rfl } :
        testFunSubmodule 2 e.1.target →ₗ[ℝ] testFunSubmodule 2 Set.univ)
  have hloc : ∀ e : atlas R2 R2, IsLocalDistForm 2 2 e.1.target (ξ e) := fun e => by
    have he := atlas_R2_eq e
    rcases e with ⟨ev, hev⟩
    dsimp [ξ] at he ⊢
    subst he
    exact alphaForm_isLocal
  have hcompat : IsChartCompatible 2 R2 2 ξ := by
    intro e₁ e₂ v φ _ ψ hψ
    rcases e₁ with ⟨ev₁, hev₁⟩
    rcases e₂ with ⟨ev₂, hev₂⟩
    have h1 : ev₁ = OpenPartialHomeomorph.refl R2 := Set.mem_singleton_iff.1 hev₁
    have h2 : ev₂ = OpenPartialHomeomorph.refl R2 := Set.mem_singleton_iff.1 hev₂
    subst h1; subst h2
    have hψeq : ∀ w : Fin 2 → Fin 2, ψ w = if w = v then φ else 0 := fun w => by
      apply Subtype.ext; funext y
      have hy := hψ w y
      have hdet : LinearMap.det (fderiv ℝ ((id : R2 → R2) ∘ id) y).toLinearMap = 1 := by
        change LinearMap.det (fderiv ℝ (id : R2 → R2) y).toLinearMap = 1
        rw [fderiv_id]; exact LinearMap.det_id
      change (ψ w).1 y = (if w = v then φ else 0).1 y
      rw [hy]
      have hfid : fderiv ℝ (fun z : R2 => z) y = ContinuousLinearMap.id ℝ R2 := fderiv_fun_id
      have hcomp_id : ((OpenPartialHomeomorph.refl R2 : R2 → R2) ∘
          ((OpenPartialHomeomorph.refl R2).symm : R2 → R2)) = fun z : R2 => z := rfl
      dsimp only
      have hymem : y ∈ (OpenPartialHomeomorph.refl R2).target ∩
          (OpenPartialHomeomorph.refl R2).symm ⁻¹' (OpenPartialHomeomorph.refl R2).source :=
        ⟨Set.mem_univ y, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hymem, hcomp_id, hfid]
      have hdet1 : |(ContinuousLinearMap.id ℝ R2).toLinearMap.det| = 1 := by simp
      rw [hdet1, one_mul]
      simp only [ContinuousLinearMap.id_apply, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, id_eq, hfid]
      by_cases hwv : w = v
      · subst hwv
        rw [if_pos rfl]
        have hprod : (∏ r : Fin 2,
            @inner ℝ R2 _ (EuclideanSpace.single (w r) 1) (EuclideanSpace.single (w r) 1)) = 1 :=
          Finset.prod_eq_one fun r _ => by simp
        rw [hprod, one_mul]
      · rw [if_neg hwv]
        obtain ⟨r₀, hr₀⟩ : ∃ r : Fin 2, w r ≠ v r := not_forall.1 fun h => hwv (funext h)
        have hprod : (∏ r : Fin 2,
            @inner ℝ R2 _ (EuclideanSpace.single (v r) 1) (EuclideanSpace.single (w r) 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by
            simp [EuclideanSpace.inner_single_right, hr₀.symm])
        rw [hprod, zero_mul]; rfl
    simp_rw [hψeq]
    rw [Finset.sum_eq_single v
      (fun w _ hw => by rw [if_neg hw, map_zero])
      (fun hv => absurd (Finset.mem_univ v) hv), if_pos rfl]
  have hsupp : IsDistFormSupportedIn 2 R2 ladderSet 2 ξ := by
    intro e v φ hφ
    rcases e with ⟨ev, hev⟩
    have h1 : ev = OpenPartialHomeomorph.refl R2 := Set.mem_singleton_iff.1 hev
    subst h1
    have hvan : ∀ p ∈ ladderSet, φ.1 p = 0 := fun p hp =>
      Function.notMem_support.1 fun hs => (hφ (subset_tsupport φ.1 hs)).2 hp
    have ha0 : alphaLinear φ = 0 := by
      change (∑' k : ℕ, alphaTerm k φ.1) = 0
      suffices hterm : ∀ k : ℕ, alphaTerm k φ.1 = 0 by simp [hterm]
      intro k
      unfold alphaTerm
      suffices h : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
          chi (x - ((k : ℝ) + 1)) * (φ.1 (pt x (mHt k)) - φ.1 (pt x (bHt k)))) = 0 by
        rw [h, mul_zero]
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      rw [hvan _ (mem_ladder_mid k hx0 hx.2), hvan _ (mem_ladder_top k hx0), sub_self, mul_zero]
    change alphaForm v φ = 0
    unfold alphaForm
    split_ifs
    · exact ha0
    · exact neg_eq_zero.2 ha0
    · rfl
  refine ⟨ξ, ⟨hloc, hcompat, hsupp⟩, fun e => ?_⟩
  rcases e with ⟨ev, hev⟩
  have h1 : ev = OpenPartialHomeomorph.refl R2 := Set.mem_singleton_iff.1 hev
  subst h1
  funext v; apply LinearMap.ext; intro φ
  change (∑ r : Fin 3, (-1 : ℝ) ^ r.1 * -(alphaForm (v ∘ r.succAbove) (partialTestFun (v r) φ))) = 0
  rw [Fin.sum_univ_three]
  rcases fin2_cases (v 0) with h0 | h0 <;>
    rcases fin2_cases (v 1) with h1 | h1 <;>
    rcases fin2_cases (v 2) with h2 | h2 <;>
    simp [alphaForm, Function.comp, Fin.succAbove, h0, h1, h2]

/-- Norm bound on iterated derivatives of `tensorTest chi (diffPrim (-2) τ_k theta)` on `ℝ²`. -/
lemma norm_iteratedFDeriv_proj_comp (j : Fin 2) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (m : ℕ) (p : R2) :
    ‖iteratedFDeriv ℝ m (fun q : R2 => g (q j)) p‖ ≤ ‖iteratedDeriv m g (p j)‖ := by
  have heq : (fun q : R2 => g (q j)) = g ∘ (projCLM j) := rfl
  rw [heq, (projCLM j).iteratedFDeriv_comp_right hg p (by exact_mod_cast le_top)]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun u => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ m g (projCLM j p)).le_opNorm _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (norm_nonneg _)
  exact norm_proj_le_norm j (u i)

lemma iteratedDeriv_affine_bump_bound (M : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ m ≤ M, ∀ s : ℝ, |iteratedDeriv m chi s| ≤ A) ∧
      (∀ m ≤ M, ∀ s : ℝ, |iteratedDeriv m theta s| ≤ A) ∧
      ∀ (k : ℕ) (m : ℕ), m ≤ M → ∀ s : ℝ,
        |iteratedDeriv m (fun t => (gapHt k)⁻¹ * chi ((t - mHt k) / gapHt k)) s| ≤
          A * (gapHt k)⁻¹ ^ (m + 1) := by
  have hbdd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |iteratedDeriv m chi s| ≤ B := fun m => by
    have hc : Continuous (fun s => |iteratedDeriv m chi s|) :=
      (chi_smooth.continuous_iteratedDeriv m (by exact_mod_cast le_top)).abs
    obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (Set.nonempty_Icc.2 zero_le_one) hc.continuousOn
    refine ⟨|iteratedDeriv m chi s₀|, abs_nonneg _, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact hs₀ hs
    · have hnot : s ∉ tsupport chi := fun h => hs (Set.Ioo_subset_Icc_self (chi_tsupport h))
      have hev : chi =ᶠ[nhds s] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport chi).isOpen_compl.mem_nhds hnot)
          fun _ hy => Function.notMem_support.1 fun hys => hy (subset_tsupport chi hys)
      have h0 : iteratedDeriv m chi s = 0 := by
        rw [hev.iteratedDeriv_eq]
        change iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) s = 0
        rw [iteratedDeriv_const]; split_ifs <;> rfl
      rw [h0, abs_zero]; exact abs_nonneg _
  let Bfn : ℕ → ℝ := fun m => (hbdd m).choose
  let A : ℝ := 1 + ∑ m ∈ Finset.range (M + 1), Bfn m
  have hB_le : ∀ m ≤ M, Bfn m ≤ A := fun m hm => by
    have h1 : Bfn m ≤ ∑ j ∈ Finset.range (M + 1), Bfn j :=
      Finset.single_le_sum (fun j _ => (hbdd j).choose_spec.1) (Finset.mem_range.2 (by omega))
    linarith
  have hchi : ∀ m ≤ M, ∀ s : ℝ, |iteratedDeriv m chi s| ≤ A := fun m hm s =>
    ((hbdd m).choose_spec.2 s).trans (hB_le m hm)
  refine ⟨A, by
    have : 0 ≤ ∑ m ∈ Finset.range (M + 1), Bfn m :=
      Finset.sum_nonneg fun j _ => (hbdd j).choose_spec.1
    linarith, hchi, fun m hm s => ?_, fun k m hm s => ?_⟩
  · have heq : iteratedDeriv m theta s = iteratedDeriv m chi (s + 1) :=
      congrFun (iteratedDeriv_comp_add_const m chi 1) s
    rw [heq]; exact hchi m hm (s + 1)
  · have hgpos : 0 < gapHt k := gapHt_pos k
    have hrew : (fun t => (gapHt k)⁻¹ * chi ((t - mHt k) / gapHt k)) =
        fun t => (gapHt k)⁻¹ • chi ((gapHt k)⁻¹ * (t + (-mHt k))) := by
      funext t; dsimp [smul_eq_mul]; rw [div_eq_mul_inv, sub_eq_add_neg, mul_comm (t + -mHt k)]
    have hd1 : iteratedDeriv m (fun t => chi ((gapHt k)⁻¹ * (t + (-mHt k)))) s =
        iteratedDeriv m (fun u => chi ((gapHt k)⁻¹ * u)) (s + (-mHt k)) :=
      congrFun (iteratedDeriv_comp_add_const m (fun u => chi ((gapHt k)⁻¹ * u)) (-mHt k)) s
    have hd2 : iteratedDeriv m (fun u => chi ((gapHt k)⁻¹ * u)) (s + (-mHt k)) =
        (gapHt k)⁻¹ ^ m * iteratedDeriv m chi ((gapHt k)⁻¹ * (s + (-mHt k))) := by
      simpa [smul_eq_mul] using
        congrFun (iteratedDeriv_comp_const_mul (n := m)
          (chi_smooth.of_le (by exact_mod_cast le_top)) (gapHt k)⁻¹) (s + (-mHt k))
    let fn : ℝ → ℝ := fun t => chi ((gapHt k)⁻¹ * (t + (-mHt k)))
    have hsm : iteratedDeriv m ((gapHt k)⁻¹ • fn) s = (gapHt k)⁻¹ • iteratedDeriv m fn s :=
      iteratedDeriv_const_smul_field (x := s) (gapHt k)⁻¹ fn
    change iteratedDeriv m (fun t => (gapHt k)⁻¹ • chi ((gapHt k)⁻¹ * (t + (-mHt k)))) s =
      (gapHt k)⁻¹ • iteratedDeriv m (fun t => chi ((gapHt k)⁻¹ * (t + (-mHt k)))) s at hsm
    rw [hrew, hsm, hd1, hd2, smul_eq_mul,
      abs_mul, abs_mul, abs_of_pos (inv_pos.2 hgpos), abs_pow, abs_of_pos (inv_pos.2 hgpos)]
    have h1 := hchi m hm ((gapHt k)⁻¹ * (s + (-mHt k)))
    have hmul : (gapHt k)⁻¹ * ((gapHt k)⁻¹ ^ m *
          |iteratedDeriv m chi ((gapHt k)⁻¹ * (s + (-mHt k)))|) =
        |iteratedDeriv m chi ((gapHt k)⁻¹ * (s + (-mHt k)))| * (gapHt k)⁻¹ ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma schwartz_exp_contradiction
    (T0 T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ)
    (hT1_cont : IsSchwartzContinuous T1)
    (htheta_c : IsCompact (tsupport theta))
    (tau : ℕ → ℝ → ℝ)
    (htau_def : ∀ k y, tau k y = (gapHt k)⁻¹ * chi ((y - mHt k) / gapHt k))
    (htau_ts : ∀ k, tsupport (tau k) ⊆ Set.Ioo (mHt k) (bHt k))
    (hek_all : ∀ (k : ℕ) (htau_sm : ContDiff ℝ ∞ (tau k))
      (hc1 : IsCompact (tsupport (diffPrim (-2) chi theta)))
      (hc2 : IsCompact (tsupport (diffPrim (-2) (tau k) theta))),
      -T0 (tensorTest (diffPrim_smooth (-2) chi_smooth theta_smooth) theta_smooth hc1 htheta_c) -
        T1 (tensorTest chi_smooth (diffPrim_smooth (-2) htau_sm theta_smooth) chi_compact hc2) =
        Real.exp k) : False := by
  let K0 : Set R2 := Metric.closedBall 0 3
  obtain ⟨M, C, hC, hT1K⟩ := hT1_cont K0 (isCompact_closedBall 0 3) (Set.subset_univ _)
  obtain ⟨A, hA1, hAchi, hAtheta, hAtau⟩ := iteratedDeriv_affine_bump_bound M
  have hts_fix : tsupport (diffPrim (-2) chi theta) ⊆ Set.Ioo (-2) 1 :=
    diffPrim_tsupport (by linarith) chi_smooth theta_smooth
      (chi_tsupport.trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) zero_le_one))
      ((chi_integral_of_bounds (by linarith) le_rfl).trans
        (theta_integral (by linarith) zero_le_one).symm)
  let φ0 := tensorTest (diffPrim_smooth (-2) chi_smooth theta_smooth) theta_smooth
    (compact_of_Ioo hts_fix) htheta_c
  let C0 : ℝ := |T0 φ0|
  let D : ℝ := (2 : ℝ) ^ M * A * (2 * A)
  have hbound : ∀ k : ℕ,
      Real.exp k ≤ C0 + C * (D * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ M) := by
    intro k
    have htau_eq : tau k = fun y => (gapHt k)⁻¹ * chi ((y - mHt k) / gapHt k) :=
      funext (htau_def k)
    have htau_sm : ContDiff ℝ ∞ (tau k) := by
      rw [htau_eq]; exact affine_bump_smooth (gapHt k) (mHt k)
    let gk : ℝ → ℝ := diffPrim (-2) (tau k) theta
    have hgk_sm : ContDiff ℝ ∞ gk := diffPrim_smooth (-2) htau_sm theta_smooth
    have hgk_ts : tsupport gk ⊆ Set.Ioo (-2) 1 :=
      diffPrim_tsupport (by linarith) htau_sm theta_smooth
        ((htau_ts k).trans (Set.Ioo_subset_Ioo
          (by linarith [aHt_pos k, aHt_lt_mHt k]) (bHt_le_one k)))
        (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) zero_le_one))
        ((show (∫ s in (-2 : ℝ)..(1 : ℝ), tau k s) = 1 by
            rw [htau_eq]
            exact affine_bump_integral (gapHt_pos k)
              (by linarith [aHt_pos k, aHt_lt_mHt k])
              (by unfold gapHt; linarith [bHt_le_one k])).trans
          (theta_integral (by linarith) zero_le_one).symm)
    let ψk := tensorTest chi_smooth hgk_sm chi_compact (compact_of_Ioo hgk_ts)
    have hψK : tsupport ψk.1 ⊆ K0 := fun p hp => by
      obtain ⟨hx, hy⟩ := tensorTest_tsupport _ _ _ _ hp
      have hx' := chi_tsupport hx
      have hy' := hgk_ts hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hp_eq : p = pt (p 0) (p 1) := by ext i; fin_cases i <;> rfl
      rw [hp_eq]
      refine (norm_pt_le (p 0) (p 1)).trans ?_
      have hxa : |p 0| ≤ 1 := abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      have hya : |p 1| ≤ 2 := abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      linarith
    have hgpinv_ge : 1 ≤ (gapHt k)⁻¹ := by
      rw [gapHt_inv k]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hgk_deriv : ∀ j ≤ M, ∀ y : ℝ, |iteratedDeriv j gk y| ≤ 2 * A * (gapHt k)⁻¹ ^ M := by
      intro j hj y
      cases j with
      | zero =>
        rw [iteratedDeriv_zero]
        have h1 : |gk y| ≤ 2 := by
          by_cases hy : y ≤ -2
          · have h0 : gk y = 0 := Function.notMem_support.1 fun h =>
              by linarith [(hgk_ts (subset_tsupport gk h)).1, hy]
            rw [h0, abs_zero]; norm_num
          by_cases hy2 : 1 ≤ y
          · have h0 : gk y = 0 := Function.notMem_support.1 fun h =>
              by linarith [(hgk_ts (subset_tsupport gk h)).2, hy2]
            rw [h0, abs_zero]; norm_num
          push Not at hy hy2
          change |∫ s in (-2 : ℝ)..y, (tau k s - theta s)| ≤ 2
          rw [intervalIntegral.integral_sub
            (htau_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)
            (theta_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)]
          have hnn1 : ∀ s, 0 ≤ tau k s := fun s => by
            rw [htau_def]; exact mul_nonneg (inv_nonneg.2 (gapHt_pos k).le) (chi_nonneg _)
          have hnn2 : ∀ s, 0 ≤ theta s := fun s => chi_nonneg _
          have hi1 : 0 ≤ ∫ s in (-2 : ℝ)..y, tau k s :=
            intervalIntegral.integral_nonneg (by linarith) fun s _ => hnn1 s
          have hi1' : (∫ s in (-2 : ℝ)..y, tau k s) ≤ 1 := by
            have htot : (∫ s in (-2 : ℝ)..(1 : ℝ), tau k s) = 1 := by
              rw [htau_eq]; exact affine_bump_integral (gapHt_pos k)
                (by linarith [aHt_pos k, aHt_lt_mHt k]) (by unfold gapHt; linarith [bHt_le_one k])
            rw [← htot, ← intervalIntegral.integral_add_adjacent_intervals
              (htau_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)
              (htau_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) y 1)]
            linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
              hy2.le fun s _ => hnn1 s]
          have hi2 : 0 ≤ ∫ s in (-2 : ℝ)..y, theta s :=
            intervalIntegral.integral_nonneg (by linarith) fun s _ => hnn2 s
          have hi2' : (∫ s in (-2 : ℝ)..y, theta s) ≤ 1 := by
            have htot : (∫ s in (-2 : ℝ)..(1 : ℝ), theta s) = 1 :=
              theta_integral (by linarith) zero_le_one
            rw [← htot, ← intervalIntegral.integral_add_adjacent_intervals
              (theta_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)
              (theta_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) y 1)]
            linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
              hy2.le fun s _ => hnn2 s]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have h2 : (2 : ℝ) ≤ 2 * A * (gapHt k)⁻¹ ^ M := by
          have hp1 : (1 : ℝ) ≤ (gapHt k)⁻¹ ^ M := one_le_pow₀ hgpinv_ge
          nlinarith
        exact h1.trans h2
      | succ l =>
        rw [iteratedDeriv_succ']
        have hd : deriv gk = fun z => tau k z - theta z :=
          funext fun z => (diffPrim_hasDerivAt (-2) htau_sm theta_smooth z).deriv
        have hsub_d : iteratedDeriv l (fun z => tau k z - theta z) y =
            iteratedDeriv l (tau k) y - iteratedDeriv l theta y :=
          iteratedDeriv_sub (n := l)
            (htau_sm.contDiffAt.of_le (by exact_mod_cast le_top))
            (theta_smooth.contDiffAt.of_le (by exact_mod_cast le_top))
        rw [hd, hsub_d, htau_eq]
        have h1 := hAtau k l (by omega) y
        have h2 := hAtheta l (by omega) y
        have hpow_le : (gapHt k)⁻¹ ^ (l + 1) ≤ (gapHt k)⁻¹ ^ M :=
          pow_le_pow_right₀ hgpinv_ge hj
        have hpow_1 : (1 : ℝ) ≤ (gapHt k)⁻¹ ^ M := one_le_pow₀ hgpinv_ge
        have h3 := abs_sub (iteratedDeriv l (fun t => (gapHt k)⁻¹ * chi ((t - mHt k) / gapHt k)) y)
          (iteratedDeriv l theta y)
        nlinarith
    let Bk : ℝ := D * (gapHt k)⁻¹ ^ M
    have hBk_nn : 0 ≤ Bk := by dsimp [Bk, D]; positivity
    have hψ_bound : ∀ m ≤ M, ∀ p ∈ K0, ‖iteratedFDeriv ℝ m ψk.1 p‖ ≤ Bk := by
      intro m hm p _
      let F1 : R2 → ℝ := fun q => chi (q 0)
      let F2 : R2 → ℝ := fun q => gk (q 1)
      have hF1 : ContDiff ℝ ∞ F1 := chi_smooth.comp (projCLM 0).contDiff
      have hF2 : ContDiff ℝ ∞ F2 := hgk_sm.comp (projCLM 1).contDiff
      have hleib := norm_iteratedFDeriv_mul_le (n := m) (N := ∞) hF1 hF2 p
        (by exact_mod_cast le_top)
      change ‖iteratedFDeriv ℝ m (fun q => F1 q * F2 q) p‖ ≤ Bk
      refine hleib.trans ?_
      have hsum_le : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i F1 p‖ * ‖iteratedFDeriv ℝ (m - i) F2 p‖) ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            (A * (2 * A * (gapHt k)⁻¹ ^ M)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hb1 : ‖iteratedFDeriv ℝ i F1 p‖ ≤ A :=
          (norm_iteratedFDeriv_proj_comp 0 chi_smooth i p).trans
            (by rw [Real.norm_eq_abs]; exact hAchi i (him.trans hm) (p 0))
        have hb2 : ‖iteratedFDeriv ℝ (m - i) F2 p‖ ≤ 2 * A * (gapHt k)⁻¹ ^ M :=
          (norm_iteratedFDeriv_proj_comp 1 hgk_sm (m - i) p).trans
            (by rw [Real.norm_eq_abs]; exact hgk_deriv (m - i) ((Nat.sub_le m i).trans hm) (p 1))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hb1 hb2 (norm_nonneg _) (by linarith)) (Nat.cast_nonneg _)
      refine hsum_le.trans ?_
      rw [← Finset.sum_mul]
      have hbinom : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hbinom]
      have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hm
      dsimp only [Bk, D]
      calc (2 : ℝ) ^ m * (A * (2 * A * (gapHt k)⁻¹ ^ M))
          ≤ (2 : ℝ) ^ M * (A * (2 * A * (gapHt k)⁻¹ ^ M)) :=
            mul_le_mul_of_nonneg_right h2m (by positivity)
        _ = (2 : ℝ) ^ M * A * (2 * A) * (gapHt k)⁻¹ ^ M := by ring
    have hT1_le : |T1 ψk| ≤ C * Bk := hT1K ψk Bk hBk_nn hψK hψ_bound
    rw [← gapHt_inv k]
    have h1 : Real.exp k ≤ C0 + |T1 ψk| := by
      have heq : -T0 φ0 - T1 ψk = Real.exp k := hek_all k htau_sm (compact_of_Ioo hts_fix) (compact_of_Ioo hgk_ts)
      linarith [neg_abs_le (T0 φ0), neg_abs_le (T1 ψk)]
    exact h1.trans (add_le_add_right hT1_le C0)
  let E : ℝ := 1 + C0 + C * D * 12 ^ M
  have hEpos : 0 < E := by dsimp [E, C0, D]; positivity
  have hbound_simple : ∀ k : ℕ, 1 ≤ k → Real.exp k ≤ E * (k : ℝ) ^ (2 * M) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbase : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 12 * (k : ℝ) ^ 2 := by nlinarith
    have hpow : (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ M ≤ 12 ^ M * (k : ℝ) ^ (2 * M) :=
      (pow_le_pow_left₀ (by positivity) hbase M).trans_eq (by rw [mul_pow, ← pow_mul])
    have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ (2 * M) := one_le_pow₀ hk1
    have hCD : 0 ≤ C * D := by dsimp [D]; positivity
    calc Real.exp k
        ≤ C0 + C * (D * (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ M) := hbound k
      _ ≤ C0 + C * D * (12 ^ M * (k : ℝ) ^ (2 * M)) := by
          have := mul_le_mul_of_nonneg_left hpow hCD; linarith
      _ ≤ (1 + C0) * (k : ℝ) ^ (2 * M) + C * D * 12 ^ M * (k : ℝ) ^ (2 * M) := by
          have : C0 ≤ (1 + C0) * (k : ℝ) ^ (2 * M) := by nlinarith [show 0 ≤ C0 from abs_nonneg _]
          linarith
      _ = E * (k : ℝ) ^ (2 * M) := by dsimp [E]; ring
  obtain ⟨K0n, hK0n⟩ := exists_nat_gt (E * ((2 * M + 1).factorial : ℝ))
  let K : ℕ := max K0n 1
  have hK1 : 1 ≤ K := le_max_right K0n 1
  have hKgt : E * ((2 * M + 1).factorial : ℝ) < (K : ℝ) :=
    hK0n.trans_le (by exact_mod_cast le_max_left K0n 1)
  have hexp_ge : (K : ℝ) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ) ≤ Real.exp K :=
    Real.pow_div_factorial_le_exp (K : ℝ) (by positivity) (2 * M + 1)
  have hfac_pos : (0 : ℝ) < ((2 * M + 1).factorial : ℝ) := by positivity
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (2 * M) := by positivity
  have hineq : (K : ℝ) ^ (2 * M + 1) ≤ E * ((2 * M + 1).factorial : ℝ) * (K : ℝ) ^ (2 * M) := by
    have := (div_le_iff₀ hfac_pos).1 (hexp_ge.trans (hbound_simple K hK1)); linarith
  rw [pow_succ, mul_comm ((K : ℝ) ^ (2 * M)) (K : ℝ)] at hineq
  linarith [le_of_mul_le_mul_right hineq hKpow_pos]

lemma diffPrim_theta_props {f : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ Set.Ioo (-2) R) (hfi : ∫ s in (-2 : ℝ)..R, f s = 1) :
    ContDiff ℝ ∞ (diffPrim (-2) f theta) ∧
    IsCompact (tsupport (diffPrim (-2) f theta)) ∧
    tsupport (diffPrim (-2) f theta) ⊆ Set.Ioo (-2) R := by
  have hts : tsupport (diffPrim (-2) f theta) ⊆ Set.Ioo (-2) R :=
    diffPrim_tsupport (by linarith) hf theta_smooth hfs
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      (hfi.trans (theta_integral (by linarith) (by linarith)).symm)
  exact ⟨diffPrim_smooth (-2) hf theta_smooth, compact_of_Ioo hts, hts⟩

noncomputable def curlEval (T0 T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ)
    (f g : ℝ → ℝ) (R : ℝ) (hR : 1 ≤ R) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ Set.Ioo (-2) R) (hgs : tsupport g ⊆ Set.Ioo (-2) R)
    (hfi : ∫ s in (-2 : ℝ)..R, f s = 1) (hgi : ∫ s in (-2 : ℝ)..R, g s = 1) : ℝ :=
  -T0 (tensorTest (diffPrim_theta_props hR hf hfs hfi).1 theta_smooth
      (diffPrim_theta_props hR hf hfs hfi).2.1 (compact_of_Ioo theta_tsupport')) -
  T1 (tensorTest hf (diffPrim_theta_props hR hg hgs hgi).1
      (compact_of_Ioo hfs) (diffPrim_theta_props hR hg hgs hgi).2.1)

lemma curlEval_slide_x (T0 T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ)
    (hcurl : ∀ φ : testFunSubmodule 2 Set.univ,
      T0 (partialTestFun 1 φ) = T1 (partialTestFun 0 φ))
    {f₁ f₂ g : ℝ → ℝ} {R a b : ℝ} (hR : 1 ≤ R) (hab : a < b) (ha : -2 ≤ a) (hb : b ≤ R)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hg : ContDiff ℝ ∞ g)
    (hfs₁ : tsupport f₁ ⊆ Set.Ioo a b) (hfs₂ : tsupport f₂ ⊆ Set.Ioo a b)
    (hgs : tsupport g ⊆ Set.Ioo (-2) R)
    (hfi₁ : ∫ s in (-2 : ℝ)..R, f₁ s = 1) (hfi₂ : ∫ s in (-2 : ℝ)..R, f₂ s = 1)
    (hgi : ∫ s in (-2 : ℝ)..R, g s = 1)
    (hfi_ab : ∫ s in a..b, f₁ s = ∫ s in a..b, f₂ s) :
    curlEval T0 T1 f₁ g R hR hf₁ hg (hfs₁.trans (Set.Ioo_subset_Ioo ha hb)) hgs hfi₁ hgi -
    curlEval T0 T1 f₂ g R hR hf₂ hg (hfs₂.trans (Set.Ioo_subset_Ioo ha hb)) hgs hfi₂ hgi =
      -T0 (tensorTest (diffPrim_smooth a hf₁ hf₂) hg
        (compact_of_Ioo (diffPrim_tsupport hab hf₁ hf₂ hfs₁ hfs₂ hfi_ab))
        (compact_of_Ioo hgs)) := by
  have htheta_c : IsCompact (tsupport theta) := compact_of_Ioo theta_tsupport'
  let hsub1 : tsupport f₁ ⊆ Set.Ioo (-2) R := hfs₁.trans (Set.Ioo_subset_Ioo ha hb)
  let hsub2 : tsupport f₂ ⊆ Set.Ioo (-2) R := hfs₂.trans (Set.Ioo_subset_Ioo ha hb)
  let hF_sm : ContDiff ℝ ∞ (diffPrim a f₁ f₂) := diffPrim_smooth a hf₁ hf₂
  let hF_ts : tsupport (diffPrim a f₁ f₂) ⊆ Set.Ioo a b :=
    diffPrim_tsupport hab hf₁ hf₂ hfs₁ hfs₂ hfi_ab
  let hF_c : IsCompact (tsupport (diffPrim a f₁ f₂)) := compact_of_Ioo hF_ts
  let hG := diffPrim_theta_props hR hg hgs hgi
  have hFeq : ∀ x, diffPrim (-2) f₁ theta x - diffPrim (-2) f₂ theta x =
      diffPrim a f₁ f₂ x := fun x => by
    change (∫ s in (-2 : ℝ)..x, (f₁ s - theta s)) - (∫ s in (-2 : ℝ)..x, (f₂ s - theta s)) =
      ∫ s in a..x, (f₁ s - f₂ s)
    have h1 := intervalIntegral.integral_sub
      ((hf₁.sub theta_smooth).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) x)
      ((hf₂.sub theta_smooth).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) x)
    rw [← h1, show (fun s => (f₁ s - theta s) - (f₂ s - theta s)) = fun s => f₁ s - f₂ s from
      funext fun _ => by ring]
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hf₁.sub hf₂).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) a)
      ((hf₁.sub hf₂).continuous.intervalIntegrable (μ := MeasureTheory.volume) a x)
    have h0 : (∫ s in (-2 : ℝ)..a, (f₁ s - f₂ s)) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have z1 : f₁ s = 0 := Function.notMem_support.1 fun h =>
        by linarith [(hfs₁ (subset_tsupport f₁ h)).1, hs.2]
      have z2 : f₂ s = 0 := Function.notMem_support.1 fun h =>
        by linarith [(hfs₂ (subset_tsupport f₂ h)).1, hs.2]
      simp [z1, z2]
    linarith
  have ht0 : T0 (tensorTest (diffPrim_theta_props hR hf₁ hsub1 hfi₁).1 theta_smooth
        (diffPrim_theta_props hR hf₁ hsub1 hfi₁).2.1 htheta_c) -
      T0 (tensorTest (diffPrim_theta_props hR hf₂ hsub2 hfi₂).1 theta_smooth
        (diffPrim_theta_props hR hf₂ hsub2 hfi₂).2.1 htheta_c) =
      T0 (tensorTest hF_sm theta_smooth hF_c htheta_c) := by
    rw [← map_sub]; congr 1; apply Subtype.ext; funext p
    change diffPrim (-2) f₁ theta (p 0) * theta (p 1) -
      diffPrim (-2) f₂ theta (p 0) * theta (p 1) = diffPrim a f₁ f₂ (p 0) * theta (p 1)
    rw [← hFeq (p 0)]; ring
  have ht1 : T1 (tensorTest hf₁ hG.1 (compact_of_Ioo hsub1) hG.2.1) -
      T1 (tensorTest hf₂ hG.1 (compact_of_Ioo hsub2) hG.2.1) =
      T1 (partialTestFun 0 (tensorTest hF_sm hG.1 hF_c hG.2.1)) := by
    rw [← map_sub, partial0_tensor hF_sm (hf₁.sub hf₂) hG.1 hF_c
      (compact_of_Ioo ((tsupport_sub f₁ f₂).trans (Set.union_subset hsub1 hsub2))) hG.2.1
      (diffPrim_hasDerivAt a hf₁ hf₂)]
    congr 1; apply Subtype.ext; funext p
    change f₁ (p 0) * _ - f₂ (p 0) * _ = (f₁ (p 0) - f₂ (p 0)) * _; ring
  have ht2 : T0 (partialTestFun 1 (tensorTest hF_sm hG.1 hF_c hG.2.1)) =
      T0 (tensorTest hF_sm hg hF_c (compact_of_Ioo hgs)) -
      T0 (tensorTest hF_sm theta_smooth hF_c htheta_c) := by
    rw [partial1_tensor hF_sm hG.1 (hg.sub theta_smooth) hF_c hG.2.1
      (compact_of_Ioo ((tsupport_sub g theta).trans (Set.union_subset hgs
        (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))))))
      (diffPrim_hasDerivAt (-2) hg theta_smooth), ← map_sub]
    congr 1; apply Subtype.ext; funext p
    change _ * (g (p 1) - theta (p 1)) = _ * g (p 1) - _ * theta (p 1); ring
  unfold curlEval
  linarith [hcurl (tensorTest hF_sm hG.1 hF_c hG.2.1)]

lemma curlEval_slide_y (T0 T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ)
    {f g₁ g₂ : ℝ → ℝ} {R a b : ℝ} (hR : 1 ≤ R) (hab : a < b) (ha : -2 ≤ a) (hb : b ≤ R)
    (hf : ContDiff ℝ ∞ f) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hfs : tsupport f ⊆ Set.Ioo (-2) R)
    (hgs₁ : tsupport g₁ ⊆ Set.Ioo a b) (hgs₂ : tsupport g₂ ⊆ Set.Ioo a b)
    (hfi : ∫ s in (-2 : ℝ)..R, f s = 1)
    (hgi₁ : ∫ s in (-2 : ℝ)..R, g₁ s = 1) (hgi₂ : ∫ s in (-2 : ℝ)..R, g₂ s = 1)
    (hgi_ab : ∫ s in a..b, g₁ s = ∫ s in a..b, g₂ s) :
    curlEval T0 T1 f g₁ R hR hf hg₁ hfs (hgs₁.trans (Set.Ioo_subset_Ioo ha hb)) hfi hgi₁ -
    curlEval T0 T1 f g₂ R hR hf hg₂ hfs (hgs₂.trans (Set.Ioo_subset_Ioo ha hb)) hfi hgi₂ =
      -T1 (tensorTest hf (diffPrim_smooth a hg₁ hg₂)
        (compact_of_Ioo hfs)
        (compact_of_Ioo (diffPrim_tsupport hab hg₁ hg₂ hgs₁ hgs₂ hgi_ab))) := by
  let hsub1 : tsupport g₁ ⊆ Set.Ioo (-2) R := hgs₁.trans (Set.Ioo_subset_Ioo ha hb)
  let hsub2 : tsupport g₂ ⊆ Set.Ioo (-2) R := hgs₂.trans (Set.Ioo_subset_Ioo ha hb)
  have hGeq : ∀ y, diffPrim (-2) g₁ theta y - diffPrim (-2) g₂ theta y =
      diffPrim a g₁ g₂ y := fun y => by
    change (∫ s in (-2 : ℝ)..y, (g₁ s - theta s)) - (∫ s in (-2 : ℝ)..y, (g₂ s - theta s)) =
      ∫ s in a..y, (g₁ s - g₂ s)
    have h1 := intervalIntegral.integral_sub
      ((hg₁.sub theta_smooth).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)
      ((hg₂.sub theta_smooth).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) y)
    rw [← h1, show (fun s => (g₁ s - theta s) - (g₂ s - theta s)) = fun s => g₁ s - g₂ s from
      funext fun _ => by ring]
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hg₁.sub hg₂).continuous.intervalIntegrable (μ := MeasureTheory.volume) (-2) a)
      ((hg₁.sub hg₂).continuous.intervalIntegrable (μ := MeasureTheory.volume) a y)
    have h0 : (∫ s in (-2 : ℝ)..a, (g₁ s - g₂ s)) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have z1 : g₁ s = 0 := Function.notMem_support.1 fun h =>
        by linarith [(hgs₁ (subset_tsupport g₁ h)).1, hs.2]
      have z2 : g₂ s = 0 := Function.notMem_support.1 fun h =>
        by linarith [(hgs₂ (subset_tsupport g₂ h)).1, hs.2]
      simp [z1, z2]
    linarith
  have ht : T1 (tensorTest hf (diffPrim_theta_props hR hg₁ hsub1 hgi₁).1 (compact_of_Ioo hfs)
        (diffPrim_theta_props hR hg₁ hsub1 hgi₁).2.1) -
      T1 (tensorTest hf (diffPrim_theta_props hR hg₂ hsub2 hgi₂).1 (compact_of_Ioo hfs)
        (diffPrim_theta_props hR hg₂ hsub2 hgi₂).2.1) =
      T1 (tensorTest hf (diffPrim_smooth a hg₁ hg₂) (compact_of_Ioo hfs)
        (compact_of_Ioo (diffPrim_tsupport hab hg₁ hg₂ hgs₁ hgs₂ hgi_ab))) := by
    rw [← map_sub]; congr 1; apply Subtype.ext; funext p
    change f (p 0) * diffPrim (-2) g₁ theta (p 1) - f (p 0) * diffPrim (-2) g₂ theta (p 1) =
      f (p 0) * diffPrim a g₁ g₂ (p 1)
    rw [← hGeq (p 1)]; ring
  unfold curlEval; linarith

lemma curlEval_theta_theta (T0 T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ)
    {R : ℝ} (hR : 1 ≤ R)
    (h1 : tsupport theta ⊆ Set.Ioo (-2) R) (h2 : ∫ s in (-2 : ℝ)..R, theta s = 1) :
    curlEval T0 T1 theta theta R hR theta_smooth theta_smooth h1 h1 h2 h2 = 0 := by
  unfold curlEval
  have hz : diffPrim (-2) theta theta = 0 := funext fun _ => by simp [diffPrim]
  have ht0 : tensorTest (diffPrim_theta_props hR theta_smooth h1 h2).1 theta_smooth
      (diffPrim_theta_props hR theta_smooth h1 h2).2.1 (compact_of_Ioo theta_tsupport') = 0 := by
    apply Subtype.ext; funext p; change diffPrim (-2) theta theta (p 0) * _ = 0; simp [hz]
  have ht1 : tensorTest theta_smooth (diffPrim_theta_props hR theta_smooth h1 h2).1
      (compact_of_Ioo h1) (diffPrim_theta_props hR theta_smooth h1 h2).2.1 = 0 := by
    apply Subtype.ext; funext p; change _ * diffPrim (-2) theta theta (p 1) = 0; simp [hz]
  rw [ht0, ht1, map_zero, map_zero, neg_zero, sub_zero]

lemma eta1_slideA_eq (k : ℕ) (φA : testFunSubmodule 2 Set.univ)
    (f g : ℝ → ℝ) (hφ : ∀ x y, φA.1 (pt x y) = f x * g y)
    (hf1 : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2), f x = 1)
    (hgs : tsupport g ⊆ Set.Ioo (mHt k) (bHt k))
    (hgi : ∫ s in (mHt k)..(bHt k), g s = 1) :
    eta1Linear φA = -Real.exp k := by
  change (∑' j : ℕ, eta1Term j φA.1) = -Real.exp k
  rw [tsum_eq_single k]
  · unfold eta1Term
    have hint1 : (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2),
        chi (x - ((k : ℝ) + 1)) * ∫ y in (mHt k)..(bHt k), φA.1 (pt x y)) = 1 := by
      refine (intervalIntegral.integral_congr
        (g := fun x => chi (x - ((k : ℝ) + 1))) fun x hx => ?_).trans ?_
      · rw [Set.uIcc_of_le (by linarith)] at hx
        simp_rw [hφ x, hf1 x hx, one_mul]
        rw [hgi, mul_one]
      · rw [intervalIntegral.integral_comp_sub_right chi ((k : ℝ) + 1)]
        have hc1 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
        have hc2 : (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 := by ring
        rw [hc1, hc2]; exact chi_integral_of_bounds le_rfl le_rfl
    rw [hint1, mul_one]
  · intro j hjk; unfold eta1Term
    suffices h : (∫ x in ((j : ℝ) + 1)..((j : ℝ) + 2),
        chi (x - ((j : ℝ) + 1)) * ∫ y in (mHt j)..(bHt j), φA.1 (pt x y)) = 0 by
      rw [h, mul_zero]
    refine int_eq_zero_of_forall fun x _ => ?_
    have hy0 : (∫ y in (mHt j)..(bHt j), φA.1 (pt x y)) = 0 := by
      rw [intervalIntegral.integral_of_le (mHt_lt_bHt j).le]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hg0 : g y = 0 := Function.notMem_support.1 fun hs => by
        have hyt := hgs (subset_tsupport g hs)
        exact strip_disjoint hjk ((aHt_lt_mHt j).trans hy.1)
          (lt_of_le_of_ne hy.2 fun h => by
            subst h
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · linarith [bHt_le_aHt_of_lt hlt, aHt_lt_mHt j, mHt_lt_bHt j, hyt.2]
            · linarith [bHt_le_aHt_of_lt hgt, aHt_lt_mHt k, hyt.1])
          ((aHt_lt_mHt k).trans hyt.1) hyt.2
      rw [hφ x y, hg0, mul_zero]
    rw [hy0, mul_zero]

lemma eta1_slideC_eq (k : ℕ) (φC : testFunSubmodule 2 Set.univ)
    (f g : ℝ → ℝ) (hφ : ∀ x y, φC.1 (pt x y) = f x * g y)
    (hgs : tsupport g ⊆ Set.Ioo (aHt k) (mHt k)) :
    eta1Linear φC = 0 := by
  change (∑' j : ℕ, eta1Term j φC.1) = 0
  suffices htm : ∀ j : ℕ, eta1Term j φC.1 = 0 by simp [htm]
  intro j; unfold eta1Term
  suffices h : (∫ x in ((j : ℝ) + 1)..((j : ℝ) + 2),
      chi (x - ((j : ℝ) + 1)) * ∫ y in (mHt j)..(bHt j), φC.1 (pt x y)) = 0 by
    rw [h, mul_zero]
  refine int_eq_zero_of_forall fun x _ => ?_
  have hy0 : (∫ y in (mHt j)..(bHt j), φC.1 (pt x y)) = 0 := by
    rw [intervalIntegral.integral_of_le (mHt_lt_bHt j).le]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hg0 : g y = 0 := Function.notMem_support.1 fun hs => by
      have hys := hgs (subset_tsupport g hs)
      by_cases hjk : j = k
      · subst hjk; linarith [hy.1, hys.2]
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · linarith [bHt_le_aHt_of_lt hlt, aHt_lt_mHt j, hys.2, mHt_lt_bHt k, hy.1]
        · linarith [bHt_le_aHt_of_lt hgt, hy.2, hys.1]
    rw [hφ x y, hg0, mul_zero]
  rw [hy0, mul_zero]

lemma alphaCocycle_not_coboundary :
    alphaCocycle ∉ distCoboundarySubmodule 2 R2 ladderSet 2 := by
  rintro ⟨η, hη⟩
  let e0 : atlas R2 R2 := ⟨OpenPartialHomeomorph.refl R2, Set.mem_singleton _⟩
  let β0 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ := η.1 e0 (fun _ => 0)
  let β1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ := η.1 e0 (fun _ => 1)
  have hβ0_cont : IsSchwartzContinuous β0 := (η.2.1 e0).1 (fun _ => 0)
  have hβ1_cont : IsSchwartzContinuous β1 := (η.2.1 e0).1 (fun _ => 1)
  have hβ_supp : ∀ φ : testFunSubmodule 2 Set.univ,
      (∀ p ∈ tsupport φ.1, p ∉ ladderSet) → β0 φ = 0 ∧ β1 φ = 0 := fun φ hφ =>
    ⟨η.2.2.2 e0 (fun _ => 0) φ fun p hp => ⟨Set.mem_univ p, hφ p hp⟩,
     η.2.2.2 e0 (fun _ => 1) φ fun p hp => ⟨Set.mem_univ p, hφ p hp⟩⟩
  have hd_eq : ∀ φ : testFunSubmodule 2 Set.univ,
      alphaLinear φ = -β1 (partialTestFun 0 φ) + β0 (partialTestFun 1 φ) := fun φ => by
    have hv := LinearMap.congr_fun (congrFun (hη e0) ![0, 1]) φ
    have hfn1 : (![0, 1] ∘ (0 : Fin 2).succAbove) = (fun _ : Fin 1 => (1 : Fin 2)) :=
      funext fun i => by fin_cases i; rfl
    have hfn0 : (![0, 1] ∘ (1 : Fin 2).succAbove) = (fun _ : Fin 1 => (0 : Fin 2)) :=
      funext fun i => by fin_cases i; rfl
    have hlhs : localExtDeriv (η.1 e0) ![0, 1] φ =
        -β1 (partialTestFun 0 φ) + β0 (partialTestFun 1 φ) := by
      change (∑ r : Fin 2, (-1 : ℝ) ^ r.1 *
        -(η.1 e0 (![0, 1] ∘ r.succAbove) (partialTestFun (![0, 1] r) φ))) = _
      rw [Fin.sum_univ_two]
      change (-1 : ℝ) ^ 0 *
          -(η.1 e0 (![0, 1] ∘ (0 : Fin 2).succAbove) (partialTestFun 0 φ)) +
        (-1 : ℝ) ^ 1 *
          -(η.1 e0 (![0, 1] ∘ (1 : Fin 2).succAbove) (partialTestFun 1 φ)) = _
      rw [hfn1, hfn0]
      change (-1 : ℝ) ^ 0 * -β1 (partialTestFun 0 φ) +
        (-1 : ℝ) ^ 1 * -β0 (partialTestFun 1 φ) = _
      ring
    have hrhs : alphaCocycle.1 e0 ![0, 1] φ = alphaLinear φ := by
      change alphaForm ![0, 1] φ = alphaLinear φ
      simp [alphaForm]
    rw [← hrhs, ← hv, hlhs]
  let T0 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ := eta1Linear - β0
  let T1 : testFunSubmodule 2 Set.univ →ₗ[ℝ] ℝ := -β1
  have hcurl : ∀ φ : testFunSubmodule 2 Set.univ,
      T0 (partialTestFun 1 φ) = T1 (partialTestFun 0 φ) := fun φ => by
    change eta1Linear (partialTestFun 1 φ) - β0 (partialTestFun 1 φ) = -β1 (partialTestFun 0 φ)
    rw [eta1_partial1 φ, hd_eq φ]; ring
  have hT1_cont : IsSchwartzContinuous T1 := fun K hK hKu => by
    obtain ⟨M, C, hC, hb⟩ := hβ1_cont K hK hKu
    exact ⟨M, C, hC, fun φ B hB hφ h => by
      change |-β1 φ| ≤ C * B; rw [abs_neg]; exact hb φ B hB hφ h⟩
  have htheta_c : IsCompact (tsupport theta) := compact_of_Ioo theta_tsupport'
  let evalU := curlEval T0 T1
  have hslide_x := @curlEval_slide_x T0 T1 hcurl
  have hslide_y := @curlEval_slide_y T0 T1
  let tau : ℕ → ℝ → ℝ := fun k y => (gapHt k)⁻¹ * chi ((y - mHt k) / gapHt k)
  let sig : ℕ → ℝ → ℝ := fun k y => (gapHt k)⁻¹ * chi ((y - aHt k) / gapHt k)
  let chiR : ℕ → ℝ → ℝ := fun k x => (1 : ℝ)⁻¹ * chi ((x - ((k : ℝ) + 2)) / 1)
  have htau_ts : ∀ k, tsupport (tau k) ⊆ Set.Ioo (mHt k) (bHt k) := fun k => by
    have h := affine_bump_tsupport (mHt k) (gapHt_pos k)
    rwa [show mHt k + gapHt k = bHt k by unfold gapHt; ring] at h
  have hsig_ts : ∀ k, tsupport (sig k) ⊆ Set.Ioo (aHt k) (mHt k) := fun k => by
    have h := affine_bump_tsupport (aHt k) (gapHt_pos k)
    rwa [show aHt k + gapHt k = mHt k by rw [← mHt_sub_aHt k]; ring] at h
  have hchiR_ts : ∀ k, tsupport (chiR k) ⊆ Set.Ioo ((k : ℝ) + 2) ((k : ℝ) + 3) := fun k => by
    have h := affine_bump_tsupport ((k : ℝ) + 2) zero_lt_one
    rwa [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring] at h
  have heval_exp : ∀ k : ℕ,
      let R : ℝ := (k : ℝ) + 3
      have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hbm : bHt k ≤ R := (bHt_le_one k).trans hR
      have hma : 0 < aHt k := aHt_pos k
      have hm0 : 0 < mHt k := hma.trans (aHt_lt_mHt k)
      evalU chi (tau k) R hR chi_smooth (affine_bump_smooth (gapHt k) (mHt k))
        (chi_tsupport.trans (Set.Ioo_subset_Ioo (by linarith) hR))
        ((htau_ts k).trans (Set.Ioo_subset_Ioo (by linarith) hbm))
        (chi_integral_of_bounds (by linarith) hR)
        (affine_bump_integral (gapHt_pos k) (by linarith) (by unfold gapHt; linarith)) =
      Real.exp k := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    let R : ℝ := (k : ℝ) + 3
    have hR : 1 ≤ R := by dsimp [R]; linarith
    have hb1 : bHt k ≤ 1 := bHt_le_one k
    have ha0 : 0 < aHt k := aHt_pos k
    have ham : aHt k < mHt k := aHt_lt_mHt k
    have hmb : mHt k < bHt k := mHt_lt_bHt k
    have htau_sm := affine_bump_smooth (gapHt k) (mHt k)
    have hsig_sm := affine_bump_smooth (gapHt k) (aHt k)
    have hchiR_sm := affine_bump_smooth 1 ((k : ℝ) + 2)
    have htau_i : ∀ p q, p ≤ mHt k → bHt k ≤ q → ∫ s in p..q, tau k s = 1 :=
      fun p q hp hq => affine_bump_integral (gapHt_pos k) hp (by unfold gapHt; linarith)
    have hsig_i : ∀ p q, p ≤ aHt k → mHt k ≤ q → ∫ s in p..q, sig k s = 1 :=
      fun p q hp hq => affine_bump_integral (gapHt_pos k) hp
        (by rw [← mHt_sub_aHt k]; linarith)
    have hchiR_i : ∀ p q, p ≤ (k : ℝ) + 2 → (k : ℝ) + 3 ≤ q → ∫ s in p..q, chiR k s = 1 :=
      fun p q hp hq => affine_bump_integral zero_lt_one hp (by linarith)
    -- Slide A: (chi, tau k) -> (chiR k, tau k) yields `exp k`.
    have hsA := hslide_x hR (by dsimp [R]; linarith : (0 : ℝ) < R) (by linarith) le_rfl
      chi_smooth hchiR_sm htau_sm
      (chi_tsupport.trans (Set.Ioo_subset_Ioo le_rfl hR))
      ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
      ((htau_ts k).trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      (chi_integral_of_bounds (by linarith) hR)
      (hchiR_i (-2) R (by linarith) le_rfl)
      (htau_i (-2) R (by linarith) (by linarith))
      ((chi_integral_of_bounds le_rfl hR).trans
        (hchiR_i 0 R (by linarith) le_rfl).symm)
    have hA_val : -T0 (tensorTest (diffPrim_smooth 0 chi_smooth hchiR_sm) htau_sm
        (compact_of_Ioo (diffPrim_tsupport (by linarith : (0 : ℝ) < R) chi_smooth hchiR_sm
          (chi_tsupport.trans (Set.Ioo_subset_Ioo le_rfl hR))
          ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
          ((chi_integral_of_bounds le_rfl hR).trans (hchiR_i 0 R (by linarith) le_rfl).symm)))
        (compact_of_Ioo (show tsupport (tau k) ⊆ Set.Ioo (-2) R from (htau_ts k).trans (Set.Ioo_subset_Ioo (by linarith [ha0, ham]) (by linarith [hb1, hR]))))) =
        Real.exp k := by
      set φA := tensorTest (diffPrim_smooth 0 chi_smooth hchiR_sm) htau_sm _ _
      have hFts : tsupport (diffPrim 0 chi (chiR k)) ⊆ Set.Ioo 0 R :=
        diffPrim_tsupport (by linarith) chi_smooth hchiR_sm
          (chi_tsupport.trans (Set.Ioo_subset_Ioo le_rfl hR))
          ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
          ((chi_integral_of_bounds le_rfl hR).trans (hchiR_i 0 R (by linarith) le_rfl).symm)
      have hβ0A : β0 φA = 0 := (hβ_supp φA fun p hp => by
        obtain ⟨hpx, hpy⟩ := tensorTest_tsupport _ _ _ _ hp
        exact disjoint_slideA k (hFts hpx).1 (htau_ts k hpy).1 (htau_ts k hpy).2).1
      have hetaA : eta1Linear φA = -Real.exp k :=
        eta1_slideA_eq k φA (diffPrim 0 chi (chiR k)) (tau k) (fun _ _ => rfl)
          (fun x hx => by
            change ∫ s in (0 : ℝ)..x, (chi s - chiR k s) = 1
            rw [intervalIntegral.integral_sub
                (chi_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
                (hchiR_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 x),
              chi_integral_of_bounds le_rfl (by linarith [hx.1]),
              intervalIntegral.integral_of_le (by linarith [hx.1]),
              MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
                Function.notMem_support.1 fun h =>
                  by linarith [(hchiR_ts k (subset_tsupport (chiR k) h)).1, hs.2, hx.2],
              sub_zero])
          (htau_ts k) (htau_i (mHt k) (bHt k) le_rfl le_rfl)
      change -(eta1Linear φA - β0 φA) = Real.exp k
      rw [hetaA, hβ0A]; ring
    have hsA' := hsA.trans hA_val; clear hsA; rename' hsA' => hsA
    -- Slide B: (chiR k, tau k) -> (chiR k, sig k) yields `0`.
    have hsB := hslide_y hR (aHt_lt_bHt k) (by linarith) (by linarith)
      hchiR_sm htau_sm hsig_sm
      ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
      ((htau_ts k).trans (Set.Ioo_subset_Ioo ham.le le_rfl))
      ((hsig_ts k).trans (Set.Ioo_subset_Ioo le_rfl hmb.le))
      (hchiR_i (-2) R (by linarith) le_rfl)
      (htau_i (-2) R (by linarith) (by linarith))
      (hsig_i (-2) R (by linarith) (by linarith))
      ((htau_i (aHt k) (bHt k) ham.le le_rfl).trans (hsig_i (aHt k) (bHt k) le_rfl hmb.le).symm)
    have hB0 : -T1 (tensorTest hchiR_sm (diffPrim_smooth (aHt k) htau_sm hsig_sm)
        (compact_of_Ioo (show tsupport (chiR k) ⊆ Set.Ioo (-2) R from (hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl)))
        (compact_of_Ioo (diffPrim_tsupport (aHt_lt_bHt k) htau_sm hsig_sm
          ((htau_ts k).trans (Set.Ioo_subset_Ioo ham.le le_rfl))
          ((hsig_ts k).trans (Set.Ioo_subset_Ioo le_rfl hmb.le))
          ((htau_i (aHt k) (bHt k) ham.le le_rfl).trans
            (hsig_i (aHt k) (bHt k) le_rfl hmb.le).symm)))) = 0 := by
      set φB := tensorTest hchiR_sm (diffPrim_smooth (aHt k) htau_sm hsig_sm) _ _
      have hGts := diffPrim_tsupport (aHt_lt_bHt k) htau_sm hsig_sm
        ((htau_ts k).trans (Set.Ioo_subset_Ioo ham.le le_rfl))
        ((hsig_ts k).trans (Set.Ioo_subset_Ioo le_rfl hmb.le))
        ((htau_i (aHt k) (bHt k) ham.le le_rfl).trans (hsig_i (aHt k) (bHt k) le_rfl hmb.le).symm)
      change -(-β1 φB) = 0
      rw [neg_neg, (hβ_supp φB fun p hp => by
        obtain ⟨hpx, hpy⟩ := tensorTest_tsupport _ _ _ _ hp
        exact disjoint_slideB k (hchiR_ts k hpx).1 (hGts hpy).1 (hGts hpy).2).2]
    have hsB' := hsB.trans hB0; clear hsB; rename' hsB' => hsB
    -- Slide C: (chiR k, sig k) -> (theta, sig k) yields `0`.
    have hsC := hslide_x hR (by dsimp [R]; linarith : (-1 : ℝ) < R) (by linarith) le_rfl
      hchiR_sm theta_smooth hsig_sm
      ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo le_rfl (by linarith)))
      ((hsig_ts k).trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      (hchiR_i (-2) R (by linarith) le_rfl)
      (theta_integral (by linarith) (by linarith))
      (hsig_i (-2) R (by linarith) (by linarith))
      ((hchiR_i (-1) R (by linarith) le_rfl).trans (theta_integral le_rfl (by linarith)).symm)
    have hC0 : -T0 (tensorTest (diffPrim_smooth (-1) hchiR_sm theta_smooth) hsig_sm
        (compact_of_Ioo (diffPrim_tsupport (by linarith : (-1 : ℝ) < R) hchiR_sm theta_smooth
          ((hchiR_ts k).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl))
          (theta_tsupport'.trans (Set.Ioo_subset_Ioo le_rfl (by linarith)))
          ((hchiR_i (-1) R (by linarith) le_rfl).trans (theta_integral le_rfl (by linarith)).symm)))
        (compact_of_Ioo (show tsupport (sig k) ⊆ Set.Ioo (-2) R from (hsig_ts k).trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))))) =
        0 := by
      set φC := tensorTest (diffPrim_smooth (-1) hchiR_sm theta_smooth) hsig_sm _ _
      have hβ0C : β0 φC = 0 := (hβ_supp φC fun p hp => by
        obtain ⟨_, hpy⟩ := tensorTest_tsupport _ _ _ _ hp
        exact disjoint_slideC k (hsig_ts k hpy).1 (hsig_ts k hpy).2).1
      have hetaC : eta1Linear φC = 0 :=
        eta1_slideC_eq k φC (diffPrim (-1) (chiR k) theta) (sig k) (fun _ _ => rfl) (hsig_ts k)
      change -(eta1Linear φC - β0 φC) = 0
      rw [hetaC, hβ0C]; ring
    have hsC' := hsC.trans hC0; clear hsC; rename' hsC' => hsC
    -- Slide D: (theta, sig k) -> (theta, theta) yields `0`, and `evalU theta theta = 0`.
    have hsD := hslide_y hR (by linarith : (-1 : ℝ) < 1) (by linarith) hR
      theta_smooth hsig_sm theta_smooth
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      ((hsig_ts k).trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo le_rfl (by linarith)))
      (theta_integral (by linarith) (by linarith))
      (hsig_i (-2) R (by linarith) (by linarith))
      (theta_integral (by linarith) (by linarith))
      ((hsig_i (-1) 1 (by linarith) (by linarith)).trans (theta_integral le_rfl zero_le_one).symm)
    have hD0 : -T1 (tensorTest theta_smooth (diffPrim_smooth (-1) hsig_sm theta_smooth)
        (compact_of_Ioo (show tsupport theta ⊆ Set.Ioo (-2) R from theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))))
        (compact_of_Ioo (diffPrim_tsupport (by linarith : (-1 : ℝ) < 1) hsig_sm theta_smooth
          ((hsig_ts k).trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
          (theta_tsupport'.trans (Set.Ioo_subset_Ioo le_rfl (by linarith)))
          ((hsig_i (-1) 1 (by linarith) (by linarith)).trans
            (theta_integral le_rfl zero_le_one).symm)))) = 0 := by
      set φD := tensorTest theta_smooth (diffPrim_smooth (-1) hsig_sm theta_smooth) _ _
      change -(-β1 φD) = 0
      rw [neg_neg, (hβ_supp φD fun p hp =>
        disjoint_slideD (theta_tsupport' (tensorTest_tsupport _ _ _ _ hp).1).2).2]
    have hsD' := hsD.trans hD0; clear hsD; rename' hsD' => hsD
    have h00 := curlEval_theta_theta T0 T1 hR
      (theta_tsupport'.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)))
      (theta_integral (by linarith) (by linarith))
    have htelesc : ∀ a b c d e r : ℝ,
        a - b = r → b - c = 0 → c - d = 0 → d - e = 0 → e = 0 → a = r := by
      intros; linarith
    exact htelesc _ _ _ _ _ _ hsA hsB hsC hsD h00
  -- Compare `Real.exp k = evalU chi (tau k)` with the finite-order Schwartz bound on `closedBall 0 3`!
  exact schwartz_exp_contradiction T0 T1 hT1_cont htheta_c tau (fun _ _ => rfl) htau_ts fun k _ _ _ => heval_exp k

theorem nontrivial_distDeRhamH2 :
    Nontrivial (DistDeRhamCohomologySupported 2 R2 ladderSet 2) :=
  ⟨⟨Submodule.Quotient.mk alphaCocycle, 0, fun h =>
    alphaCocycle_not_coboundary ((Submodule.Quotient.mk_eq_zero _).1 h)⟩⟩

/-! ### Section 3: Vanishing of `(R² Γ_A)(ℝ_{ℝ²})` for `A = ladderSet` -/

section DerivedVanishing

open Opposite Limits
open scoped Classical

abbrev X2 : TopCat.{0} := TopCat.of R2
abbrev J2 : GrothendieckTopology (Opens X2) := Opens.grothendieckTopology X2
abbrev Sh2 : Type 1 := TopCat.Sheaf (ModuleCat.{0} ℝ) X2

/-- Extension-by-zero indicator presheaf on an open set `W ⊆ ℝ²`. -/
noncomputable def indPsh (W : Opens X2) : TopCat.Presheaf (ModuleCat.{0} ℝ) X2 where
  obj T := ModuleCat.of ℝ (PLift (T.unop ≤ W) → ℝ)
  map {T₁ T₂} f := ModuleCat.ofHom
    { toFun := fun g _ => if h : T₁.unop ≤ W then g ⟨h⟩ else 0
      map_add' := fun g₁ g₂ => funext fun _ => by dsimp; split_ifs <;> simp
      map_smul' := fun c g => funext fun _ => by dsimp; split_ifs <;> simp }
  map_id T := ModuleCat.hom_ext (LinearMap.ext fun g => funext fun ⟨h⟩ => dif_pos h)
  map_comp {T₁ T₂ T₃} f₁ f₂ := ModuleCat.hom_ext (LinearMap.ext fun g => funext fun _ => by
    change (if h₁ : T₁.unop ≤ W then g ⟨h₁⟩ else 0) =
      if h₂ : T₂.unop ≤ W then (if h₁ : T₁.unop ≤ W then g ⟨h₁⟩ else 0) else 0
    by_cases h₁ : T₁.unop ≤ W
    · have h₂ : T₂.unop ≤ W := (leOfHom f₁.unop).trans h₁
      simp [dif_pos h₁, dif_pos h₂]
    · split_ifs <;> rfl)

/-- Canonical monomorphism `indPsh V ⟶ indPsh U` for `V ≤ U`. -/
noncomputable def indMono {V U : Opens X2} (hVU : V ≤ U) : indPsh V ⟶ indPsh U where
  app T := ModuleCat.ofHom
    { toFun := fun g _ => if h : T.unop ≤ V then g ⟨h⟩ else 0
      map_add' := fun g₁ g₂ => funext fun _ => by dsimp; split_ifs <;> simp
      map_smul' := fun c g => funext fun _ => by dsimp; split_ifs <;> simp }
  naturality {T₁ T₂} f := ModuleCat.hom_ext (LinearMap.ext fun g => funext fun _ => by
    change (if h₂ : T₂.unop ≤ V then (if h₁ : T₁.unop ≤ V then g ⟨h₁⟩ else 0) else 0) =
      if h₁ : T₁.unop ≤ U then (if h₁' : T₁.unop ≤ V then g ⟨h₁'⟩ else 0) else 0
    by_cases h₁ : T₁.unop ≤ V
    · have h₂ := (leOfHom f.unop).trans h₁; have hU := h₁.trans hVU
      simp [dif_pos h₁, dif_pos h₂, dif_pos hU]
    · split_ifs <;> rfl)

lemma mono_indMono {V U : Opens X2} (hVU : V ≤ U) : Mono (indMono hVU) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (indMono hVU) fun T => ?_
  rw [ModuleCat.mono_iff_injective]
  intro g₁ g₂ hg
  exact funext fun ⟨hTV⟩ => by
    have h1 := congrFun hg ⟨hTV.trans hVU⟩
    change (if h : T.unop ≤ V then g₁ ⟨h⟩ else 0) =
      (if h : T.unop ≤ V then g₂ ⟨h⟩ else 0) at h1
    simpa [dif_pos hTV] using h1

/-- Extension-by-zero Yoneda morphism `indPsh V ⟶ F` associated to `s : F(V)`. -/
noncomputable def indYoneda (F : (Opens X2)ᵒᵖ ⥤ ModuleCat.{0} ℝ) (V : Opens X2)
    (s : F.obj (op V)) : indPsh V ⟶ F where
  app T := ModuleCat.ofHom
    { toFun := fun g =>
        if h : T.unop ≤ V then g ⟨h⟩ • (F.map (homOfLE h).op).hom s else 0
      map_add' := fun g₁ g₂ => by
        dsimp; split_ifs with h
        · exact add_smul _ _ _
        · simp
      map_smul' := fun c g => by
        dsimp; split_ifs with h
        · exact mul_smul c _ _
        · simp }
  naturality {T₁ T₂} f := ModuleCat.hom_ext (LinearMap.ext fun g => by
    change (if h₂ : T₂.unop ≤ V then
        (if h₁ : T₁.unop ≤ V then g ⟨h₁⟩ else 0) • (F.map (homOfLE h₂).op).hom s else 0) =
      (F.map f).hom
        (if h₁ : T₁.unop ≤ V then g ⟨h₁⟩ • (F.map (homOfLE h₁).op).hom s else 0)
    by_cases h₁ : T₁.unop ≤ V
    · have h₂ : T₂.unop ≤ V := (leOfHom f.unop).trans h₁
      rw [dif_pos h₂, dif_pos h₁, dif_pos h₁, map_smul]
      have hf : (homOfLE h₁).op ≫ f = (homOfLE h₂).op :=
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      rw [← hf, F.map_comp]; rfl
    · simp only [dif_neg h₁, LinearMap.map_zero]
      split_ifs with h₂
      · exact zero_smul _ _
      · rfl)

lemma modHom_congr {M N : ModuleCat.{0} ℝ} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

lemma injective_flasque (I : Sh2) (hInj : Injective I) {V U : Opens X2} (hVU : V ≤ U)
    (s : I.obj.obj (op V)) :
    ∃ u : I.obj.obj (op U), (I.obj.map (homOfLE hVU).op).hom u = s := by
  let η : indPsh V ⟶ I.obj := indYoneda I.obj V s
  let S := presheafToSheaf J2 (ModuleCat.{0} ℝ)
  let adj := sheafificationAdjunction J2 (ModuleCat.{0} ℝ)
  have hmono : Mono (indMono hVU) := mono_indMono hVU
  have hmonoS : Mono (S.map (indMono hVU)) := Functor.map_mono S (indMono hVU)
  let η' : S.obj (indPsh V) ⟶ I := (adj.homEquiv (indPsh V) I).symm η
  let ξ' : S.obj (indPsh U) ⟶ I :=
    @Injective.factorThru _ _ I _ _ hInj η' (S.map (indMono hVU)) hmonoS
  have hcomp_ft : S.map (indMono hVU) ≫ ξ' = η' :=
    @Injective.comp_factorThru _ _ I _ _ hInj η' (S.map (indMono hVU)) hmonoS
  let ξ : indPsh U ⟶ I.obj := adj.homEquiv (indPsh U) I ξ'
  have hfac : indMono hVU ≫ ξ = η := by
    have h1 := adj.homEquiv_naturality_left (indMono hVU) ξ'
    change adj.homEquiv (indPsh V) I (S.map (indMono hVU) ≫ ξ') = indMono hVU ≫ ξ at h1
    rw [hcomp_ft] at h1
    exact h1.symm.trans (Equiv.apply_symm_apply _ η)
  let oneU : PLift (U ≤ U) → ℝ := fun _ => (1 : ℝ)
  let oneV : PLift (V ≤ V) → ℝ := fun _ => (1 : ℝ)
  refine ⟨(ξ.app (op U)).hom oneU, ?_⟩
  have hnat : (ξ.app (op V)).hom (((indPsh U).map (homOfLE hVU).op).hom oneU) =
      (I.obj.map (homOfLE hVU).op).hom ((ξ.app (op U)).hom oneU) :=
    modHom_congr (ξ.naturality (homOfLE hVU).op) oneU
  have hmap1 : ((indPsh U).map (homOfLE hVU).op).hom oneU =
      ((indMono hVU).app (op V)).hom oneV := funext fun _ => by
    change (if h : U ≤ U then (1 : ℝ) else 0) = (if h : V ≤ V then (1 : ℝ) else 0)
    simp
  have hcomp : (ξ.app (op V)).hom (((indMono hVU).app (op V)).hom oneV) =
      (η.app (op V)).hom oneV :=
    modHom_congr (congrArg (fun α => α.app (op V)) hfac) oneV
  have hηV : (η.app (op V)).hom oneV = s := by
    change (if h : V ≤ V then (1 : ℝ) • (I.obj.map (homOfLE h).op).hom s else 0) = s
    rw [dif_pos le_rfl, one_smul]
    have hid : (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) := rfl
    rw [hid, I.obj.map_id]; rfl
  exact hnat.symm.trans ((congrArg (ξ.app (op V)).hom hmap1).trans (hcomp.trans hηV))

/-- Every epimorphism in `Sh2` is locally surjective on sections. -/
lemma epi_locally_surjective {A B : Sh2} (φ : A ⟶ B) [Epi φ] (U : Opens X2)
    (s : B.obj.obj (op U)) (p : R2) (hp : p ∈ U) :
    ∃ (W : Opens X2) (hWU : W ≤ U), p ∈ W ∧
      ∃ a : A.obj.obj (op W),
        (φ.hom.app (op W)).hom a = (B.obj.map (homOfLE hWU).op).hom s := by
  let pA : TopCat.Presheaf (ModuleCat.{0} ℝ) X2 := A.obj
  let pB : TopCat.Presheaf (ModuleCat.{0} ℝ) X2 := B.obj
  let stMap : ∀ q : X2, pA.stalk q ⟶ pB.stalk q :=
    fun q => (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) q).map φ.hom
  let Qp : ∀ q : X2, Type :=
    fun q => (pB.stalk q) ⧸ LinearMap.range (stMap q).hom
  let Q : Sh2 :=
    { obj :=
        { obj := fun V => ModuleCat.of ℝ (∀ q : (V.unop : Set R2), Qp q.1)
          map := fun f => ModuleCat.ofHom
            { toFun := fun g q => g ⟨q.1, leOfHom f.unop q.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      property := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
        fun {ι} V sf hcompat => by
          let idx : ∀ q : ((iSup V : Opens X2) : Set R2), ι :=
            fun q => (Opens.mem_iSup.1 q.2).choose
          let hidx : ∀ q : ((iSup V : Opens X2) : Set R2), q.1 ∈ V (idx q) :=
            fun q => (Opens.mem_iSup.1 q.2).choose_spec
          refine ⟨fun q => sf (idx q) ⟨q.1, hidx q⟩, fun i => funext fun q => ?_,
            fun g hg => funext fun q => ?_⟩
          · exact congrFun (hcompat (idx ⟨q.1, Opens.mem_iSup.2 ⟨i, q.2⟩⟩) i)
              ⟨q.1, ⟨hidx ⟨q.1, Opens.mem_iSup.2 ⟨i, q.2⟩⟩, q.2⟩⟩
          · exact congrFun (hg (idx q)) ⟨q.1, hidx q⟩ }
  let π : B ⟶ Q :=
    { hom :=
        { app := fun V => ModuleCat.ofHom
            { toFun := fun t q =>
                Submodule.Quotient.mk ((pB.germ V.unop q.1 q.2).hom t)
              map_add' := fun t₁ t₂ => funext fun q => by
                rw [map_add, Submodule.Quotient.mk_add]; rfl
              map_smul' := fun c t => funext fun q => by
                change Submodule.Quotient.mk ((pB.germ V.unop q.1 q.2).hom (c • t)) = _
                rw [map_smul, Submodule.Quotient.mk_smul]; rfl }
          naturality := fun {V₁ V₂} f => ModuleCat.hom_ext (LinearMap.ext fun t =>
            funext fun q => by
              exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (stMap q.1).hom))
                (modHom_congr (pB.germ_res f.unop q.1 q.2) t)) } }
  have hcomp : φ ≫ π = 0 :=
    Sheaf.hom_ext (NatTrans.ext (funext fun V =>
      ModuleCat.hom_ext (LinearMap.ext fun a => funext fun q => by
    change Submodule.Quotient.mk
        ((φ.hom.app V ≫ pB.germ V.unop q.1 q.2).hom a) = 0
    have hst : φ.hom.app V ≫ pB.germ V.unop q.1 q.2 =
        pA.germ V.unop q.1 q.2 ≫ stMap q.1 :=
      (TopCat.Presheaf.stalkFunctor_map_germ V.unop q.1 q.2 φ.hom).symm
    rw [hst, Submodule.Quotient.mk_eq_zero]
    exact ⟨(pA.germ V.unop q.1 q.2).hom a, rfl⟩)))
  have hπ0 : π = 0 := (cancel_epi φ).1 (hcomp.trans Limits.comp_zero.symm)
  have hq0 : Submodule.Quotient.mk
      (p := LinearMap.range (stMap p).hom) ((pB.germ U p hp).hom s) = 0 :=
    congrFun (ConcreteCategory.congr_hom
      (congrArg (fun α : B ⟶ Q => α.hom.app (op U)) hπ0) s) ⟨p, hp⟩
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq0
  obtain ⟨V, hpV, a₀, ha₀⟩ := pA.exists_germ_eq t
  have hgerm : (pB.germ V p hpV).hom ((φ.hom.app (op V)).hom a₀) =
      (pB.germ U p hp).hom s := by
    have hst : (stMap p).hom ((pA.germ V p hpV).hom a₀) =
        (pB.germ V p hpV).hom ((φ.hom.app (op V)).hom a₀) :=
      modHom_congr (TopCat.Presheaf.stalkFunctor_map_germ V p hpV φ.hom) a₀
    rw [← hst, ha₀, ht]
  obtain ⟨W, hpW, iV, iU, heq⟩ := pB.germ_eq p hpV hp _ s hgerm
  change (B.obj.map iV.op).hom ((φ.hom.app (op V)).hom a₀) =
    (B.obj.map iU.op).hom s at heq
  refine ⟨W, leOfHom iU, hpW, (A.obj.map iV.op).hom a₀, ?_⟩
  have hnat : (φ.hom.app (op W)).hom ((A.obj.map iV.op).hom a₀) =
      (B.obj.map iV.op).hom ((φ.hom.app (op V)).hom a₀) :=
    modHom_congr (φ.hom.naturality iV.op) a₀
  have hiU : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
  rw [← hiU]
  exact hnat.trans heq

/-- Any section killed by `S.g` lifts to a section of `S.cycles`. -/
lemma section_to_cycles (S : ShortComplex Sh2) (U : Opens X2)
    (s : S.X₂.obj.obj (op U)) (hs : (S.g.hom.app (op U)).hom s = 0) :
    ∃ c : S.cycles.obj.obj (op U), (S.iCycles.hom.app (op U)).hom c = s := by
  let adj := sheafificationAdjunction J2 (ModuleCat.{0} ℝ)
  let h : indPsh U ⟶ S.X₂.obj := indYoneda S.X₂.obj U s
  have hzero : h ≫ S.g.hom = 0 :=
    NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun g => by
    change (S.g.hom.app T).hom
      (if hTU : T.unop ≤ U then g ⟨hTU⟩ • (S.X₂.obj.map (homOfLE hTU).op).hom s else 0) = 0
    split_ifs with hTU
    · rw [map_smul]
      have hnat : (S.g.hom.app T).hom ((S.X₂.obj.map (homOfLE hTU).op).hom s) =
          (S.X₃.obj.map (homOfLE hTU).op).hom ((S.g.hom.app (op U)).hom s) :=
        modHom_congr (S.g.hom.naturality (homOfLE hTU).op) s
      rw [hnat, hs, map_zero, smul_zero]
    · exact map_zero _))
  let Z : TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of R2) :=
    (presheafToSheaf J2 (ModuleCat.{0} ℝ)).obj (indPsh U)
  let h' : Z ⟶ S.X₂ := (adj.homEquiv (indPsh U) S.X₂).symm h
  have h'zero : h' ≫ S.g = 0 := by
    apply (adj.homEquiv (indPsh U) S.X₃).injective
    have h1 := adj.homEquiv_naturality_right h' S.g
    change adj.homEquiv (indPsh U) S.X₃ (h' ≫ S.g) =
      adj.homEquiv (indPsh U) S.X₂ h' ≫ S.g.hom at h1
    have hL : adj.homEquiv (indPsh U) S.X₃ (h' ≫ S.g) = 0 :=
      h1.trans ((congrArg (· ≫ S.g.hom) (Equiv.apply_symm_apply _ h)).trans hzero)
    have h2 := adj.homEquiv_naturality_right h' (0 : S.X₂ ⟶ S.X₃)
    have hc1 : h' ≫ (0 : S.X₂ ⟶ S.X₃) = (0 : Z ⟶ S.X₃) := Limits.comp_zero
    have hc2 : adj.homEquiv (indPsh U) S.X₂ h' ≫
        (sheafToPresheaf J2 (ModuleCat.{0} ℝ)).map (0 : S.X₂ ⟶ S.X₃) = 0 := by
      change adj.homEquiv (indPsh U) S.X₂ h' ≫ (0 : S.X₂.obj ⟶ S.X₃.obj) = 0
      exact Limits.comp_zero
    exact hL.trans (hc2.symm.trans (h2.symm.trans (congrArg (adj.homEquiv (indPsh U) S.X₃) hc1)))
  let l' : Z ⟶ S.cycles := S.liftCycles h' h'zero
  let l : indPsh U ⟶ S.cycles.obj := adj.homEquiv (indPsh U) S.cycles l'
  have hl : l ≫ S.iCycles.hom = h := by
    have h1 := adj.homEquiv_naturality_right l' S.iCycles
    have hli : l' ≫ S.iCycles = h' := S.liftCycles_i h' h'zero
    exact h1.symm.trans ((congrArg (adj.homEquiv (indPsh U) S.X₂) hli).trans
      (Equiv.apply_symm_apply _ h))
  let oneU : PLift (U ≤ U) → ℝ := fun _ => (1 : ℝ)
  refine ⟨(l.app (op U)).hom oneU, ?_⟩
  have hc : (S.iCycles.hom.app (op U)).hom ((l.app (op U)).hom oneU) =
      (h.app (op U)).hom oneU :=
    modHom_congr (congrArg (fun α => α.app (op U)) hl) oneU
  have hh : (h.app (op U)).hom oneU = s := by
    change (if hU : U ≤ U then (1 : ℝ) • (S.X₂.obj.map (homOfLE hU).op).hom s else 0) = s
    rw [dif_pos le_rfl, one_smul]
    have hid : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := rfl
    rw [hid, S.X₂.obj.map_id]; rfl
  exact hc.trans hh

/-- Local exactness of an exact short complex of sheaves in `Sh2`. -/
lemma shortExact_local_lift {S : ShortComplex Sh2} (hS : S.Exact) (U : Opens X2)
    (s : S.X₂.obj.obj (op U)) (hs : (S.g.hom.app (op U)).hom s = 0)
    (p : R2) (hp : p ∈ U) :
    ∃ (W : Opens X2) (hWU : W ≤ U), p ∈ W ∧
      ∃ a : S.X₁.obj.obj (op W),
        (S.f.hom.app (op W)).hom a = (S.X₂.obj.map (homOfLE hWU).op).hom s := by
  obtain ⟨c, hc⟩ := section_to_cycles S U s hs
  have : Epi S.toCycles := hS.epi_toCycles
  obtain ⟨W, hWU, hpW, a, ha⟩ := epi_locally_surjective S.toCycles U c p hp
  refine ⟨W, hWU, hpW, a, ?_⟩
  have h1 : (S.f.hom.app (op W)).hom a =
      (S.iCycles.hom.app (op W)).hom ((S.toCycles.hom.app (op W)).hom a) := by
    rw [← S.toCycles_i]; rfl
  rw [h1, ha]
  have hnat : (S.iCycles.hom.app (op W)).hom ((S.cycles.obj.map (homOfLE hWU).op).hom c) =
      (S.X₂.obj.map (homOfLE hWU).op).hom ((S.iCycles.hom.app (op U)).hom c) :=
    modHom_congr (S.iCycles.hom.naturality (homOfLE hWU).op) c
  exact hnat.trans (congrArg (S.X₂.obj.map (homOfLE hWU).op).hom hc)

/-- For `P : InjectiveResolution (constantRealSheaf R2)`, any element of `ker d^0` on a
preconnected open `V ≤ U` extends to an element of `ker d^0` on `U`. -/
lemma ker_d0_restrict_surj (P : InjectiveResolution (constantRealSheaf R2))
    {V U : Opens X2} (hVU : V ≤ U) (hV : IsPreconnected (V : Set R2))
    (s : (P.cocomplex.X 0).obj.obj (op V))
    (hs : ((P.cocomplex.d 0 1).hom.app (op V)).hom s = 0) :
    ∃ u : (P.cocomplex.X 0).obj.obj (op U),
      ((P.cocomplex.d 0 1).hom.app (op U)).hom u = 0 ∧
      ((P.cocomplex.X 0).obj.map (homOfLE hVU).op).hom u = s := by
  have hS0 := P.exact₀
  let S0 : ShortComplex Sh2 :=
    ShortComplex.mk (P.ι.f 0) (P.cocomplex.d 0 1) (by
      have h := P.ι.comm 0 1
      have h0 : ((CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of R2))).obj
          (constantRealSheaf R2)).d 0 1 = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [h0, Limits.zero_comp] at h
      exact h)
  obtain ⟨c, hc⟩ := section_to_cycles S0 V s hs
  have : Epi S0.toCycles := hS0.epi_toCycles
  have hfac : S0.toCycles ≫ S0.iCycles = P.ι.f 0 := S0.toCycles_i
  have : Mono S0.toCycles := mono_of_mono_fac hfac
  have : IsIso S0.toCycles := isIso_of_mono_of_epi S0.toCycles
  let e0 : constantRealSheaf R2 ≅ S0.X₁ :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (constantRealSheaf R2)).symm
  let ι0 : constantRealSheaf R2 ⟶ P.cocomplex.X 0 := e0.hom ≫ P.ι.f 0
  have hι0_d : ι0 ≫ P.cocomplex.d 0 1 = 0 := by
    change (e0.hom ≫ P.ι.f 0) ≫ P.cocomplex.d 0 1 = 0
    rw [Category.assoc, S0.zero, Limits.comp_zero]
  let f : locConstSubmodule V :=
    (e0.inv.hom.app (op V)).hom (((inv S0.toCycles).hom.app (op V)).hom c)
  have hf : (ι0.hom.app (op V)).hom f = s := by
    have h1 : (e0.hom ≫ S0.toCycles ≫ S0.iCycles) = ι0 := by rw [hfac]
    rw [← h1]
    change (S0.iCycles.hom.app (op V)).hom ((S0.toCycles.hom.app (op V)).hom
      ((e0.hom.hom.app (op V)).hom
        ((e0.inv.hom.app (op V)).hom (((inv S0.toCycles).hom.app (op V)).hom c)))) = s
    have he : (e0.hom.hom.app (op V)).hom
        ((e0.inv.hom.app (op V)).hom (((inv S0.toCycles).hom.app (op V)).hom c)) =
        ((inv S0.toCycles).hom.app (op V)).hom c :=
      modHom_congr (congrArg (fun α => α.hom.app (op V)) e0.inv_hom_id) _
    have ht : (S0.toCycles.hom.app (op V)).hom (((inv S0.toCycles).hom.app (op V)).hom c) = c :=
      modHom_congr (congrArg (fun α => α.hom.app (op V)) (IsIso.inv_hom_id S0.toCycles)) c
    rw [he, ht, hc]
  by_cases hne : (V : Set R2).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have : PreconnectedSpace V := Subtype.preconnectedSpace hV
    let val : ℝ := f.1 ⟨p₀, hp₀⟩
    let g : locConstSubmodule U := ⟨fun _ => val, IsLocallyConstant.const val⟩
    have hfg : ((constantRealSheaf R2).obj.map (homOfLE hVU).op).hom g = f := by
      apply Subtype.ext; funext q
      exact (f.2.apply_eq_of_preconnectedSpace q ⟨p₀, hp₀⟩).symm
    refine ⟨(ι0.hom.app (op U)).hom g, ?_, ?_⟩
    · exact modHom_congr (congrArg
        (fun α : constantRealSheaf R2 ⟶ P.cocomplex.X 1 => α.hom.app (op U)) hι0_d) g
    · have hnat : (ι0.hom.app (op V)).hom
          (((constantRealSheaf R2).obj.map (homOfLE hVU).op).hom g) =
          ((P.cocomplex.X 0).obj.map (homOfLE hVU).op).hom ((ι0.hom.app (op U)).hom g) :=
        modHom_congr (ι0.hom.naturality (homOfLE hVU).op) g
      exact hnat.symm.trans ((congrArg (ι0.hom.app (op V)).hom hfg).trans hf)
  · have hf0 : f = 0 := Subtype.ext (funext fun q => False.elim (hne ⟨q.1, q.2⟩))
    refine ⟨0, map_zero _, ?_⟩
    have h0v : (ι0.hom.app (op V)).hom f = 0 := by rw [hf0]; exact map_zero _
    rw [map_zero, ← hf, h0v]

/-- General sheaf gluing and uniqueness onto an open `W = ⨆ i, V i`. -/
lemma sheaf_glue (F : Sh2) {ι : Type} (W : Opens X2) (V : ι → Opens X2)
    (hV : ∀ i, V i ≤ W) (hcov : ∀ p ∈ W, ∃ i, p ∈ V i)
    (sf : ∀ i, F.obj.obj (op (V i)))
    (hcompat : ∀ i j,
      (F.obj.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op).hom (sf i) =
      (F.obj.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op).hom (sf j)) :
    ∃ s : F.obj.obj (op W),
      ∀ i, (F.obj.map (homOfLE (hV i)).op).hom s = sf i := by
  have hsup : iSup V = W := le_antisymm (iSup_le hV) fun p hp =>
    Opens.mem_iSup.2 (hcov p hp)
  obtain ⟨s₀, hs₀, _⟩ := F.existsUnique_gluing V sf hcompat
  refine ⟨(F.obj.map (homOfLE hsup.ge).op).hom s₀, fun i => ?_⟩
  have hcomp : (homOfLE hsup.ge).op ≫ (homOfLE (hV i)).op =
      (Opens.leSupr V i).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have h1 : (F.obj.map (homOfLE (hV i)).op).hom ((F.obj.map (homOfLE hsup.ge).op).hom s₀) =
      (F.obj.map ((homOfLE hsup.ge).op ≫ (homOfLE (hV i)).op)).hom s₀ := by
    rw [F.obj.map_comp]; rfl
  rw [h1, hcomp]
  exact hs₀ i

lemma sheaf_ext (F : Sh2) {ι : Type} (W : Opens X2) (V : ι → Opens X2)
    (hV : ∀ i, V i ≤ W) (hcov : ∀ p ∈ W, ∃ i, p ∈ V i)
    (s₁ s₂ : F.obj.obj (op W))
    (heq : ∀ i, (F.obj.map (homOfLE (hV i)).op).hom s₁ =
      (F.obj.map (homOfLE (hV i)).op).hom s₂) : s₁ = s₂ := by
  have hsup : iSup V = W := le_antisymm (iSup_le hV) fun p hp =>
    Opens.mem_iSup.2 (hcov p hp)
  let sf : ∀ i, F.obj.obj (op (V i)) := fun i => (F.obj.map (homOfLE (hV i)).op).hom s₁
  have hcompat : TopCat.Presheaf.IsCompatible F.obj V sf := fun i j => by
    change (F.obj.map (homOfLE (hV i)).op ≫ F.obj.map ((V i).infLELeft (V j)).op).hom s₁ =
      (F.obj.map (homOfLE (hV j)).op ≫ F.obj.map ((V i).infLERight (V j)).op).hom s₁
    rw [← F.obj.map_comp, ← F.obj.map_comp]
    exact modHom_congr (congrArg F.obj.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) s₁
  obtain ⟨_, _, huniq⟩ := F.existsUnique_gluing V sf hcompat
  have hg1 : TopCat.Presheaf.IsGluing F.obj V sf ((F.obj.map (homOfLE hsup.le).op).hom s₁) :=
    fun i => by
      change (F.obj.map (homOfLE hsup.le).op ≫ F.obj.map (Opens.leSupr V i).op).hom s₁ =
        (F.obj.map (homOfLE (hV i)).op).hom s₁
      rw [← F.obj.map_comp]
      exact modHom_congr (congrArg F.obj.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) s₁
  have hg2 : TopCat.Presheaf.IsGluing F.obj V sf ((F.obj.map (homOfLE hsup.le).op).hom s₂) :=
    fun i => by
      change (F.obj.map (homOfLE hsup.le).op ≫ F.obj.map (Opens.leSupr V i).op).hom s₂ =
        (F.obj.map (homOfLE (hV i)).op).hom s₁
      rw [← F.obj.map_comp, heq i]
      exact modHom_congr (congrArg F.obj.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) s₂
  have h12 : (F.obj.map (homOfLE hsup.le).op ≫ F.obj.map (homOfLE hsup.ge).op).hom s₁ =
      (F.obj.map (homOfLE hsup.le).op ≫ F.obj.map (homOfLE hsup.ge).op).hom s₂ :=
    congrArg (F.obj.map (homOfLE hsup.ge).op).hom ((huniq _ hg1).trans (huniq _ hg2).symm)
  have hid : (homOfLE hsup.le).op ≫ (homOfLE hsup.ge).op = 𝟙 (op W) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [← F.obj.map_comp, hid, F.obj.map_id] at h12
  exact h12

lemma sheaf_bot_eq (F : Sh2) {W : Opens X2} (hW : ∀ p, p ∉ W)
    (s₁ s₂ : F.obj.obj (op W)) : s₁ = s₂ :=
  sheaf_ext F W Empty.elim (fun e => e.elim) (fun p hp => False.elim (hW p hp)) s₁ s₂
    (fun e => e.elim)

lemma sheaf_res_res (F : TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of R2))
    {W₁ W₂ W₃ : Opens (TopCat.of R2)} (h₁₂ : W₁ ≤ W₂) (h₂₃ : W₂ ≤ W₃)
    (s : F.obj.obj (op W₃)) :
    (F.obj.map (homOfLE h₁₂).op).hom ((F.obj.map (homOfLE h₂₃).op).hom s) =
      (F.obj.map (homOfLE (h₁₂.trans h₂₃)).op).hom s := by
  have hc : (homOfLE h₂₃).op ≫ (homOfLE h₁₂).op = (homOfLE (h₁₂.trans h₂₃)).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [← hc, F.obj.map_comp]; rfl

lemma sheaf_hom_res {F G : TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of R2)}
    (φ : F ⟶ G) {V U : Opens (TopCat.of R2)} (hVU : V ≤ U)
    (s : F.obj.obj (op U)) :
    (φ.hom.app (op V)).hom ((F.obj.map (homOfLE hVU).op).hom s) =
      (G.obj.map (homOfLE hVU).op).hom ((φ.hom.app (op U)).hom s) :=
  modHom_congr (φ.hom.naturality (homOfLE hVU).op) s

/-- Degree-1 and degree-2 section exactness of an injective resolution `P` on an open `U`. -/
def Lift1 (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    (x : (P.cocomplex.X 1).obj.obj (op U)) (W : Opens X2) : Prop :=
  ∃ hWU : W ≤ U, ∃ y : (P.cocomplex.X 0).obj.obj (op W),
    ((P.cocomplex.d 0 1).hom.app (op W)).hom y =
      ((P.cocomplex.X 1).obj.map (homOfLE hWU).op).hom x

def Lift2 (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    (x : (P.cocomplex.X 2).obj.obj (op U)) (W : Opens X2) : Prop :=
  ∃ hWU : W ≤ U, ∃ y : (P.cocomplex.X 1).obj.obj (op W),
    ((P.cocomplex.d 1 2).hom.app (op W)).hom y =
      ((P.cocomplex.X 2).obj.map (homOfLE hWU).op).hom x

def Exact1 (P : InjectiveResolution (constantRealSheaf R2)) (U : Opens X2) : Prop :=
  ∀ x : (P.cocomplex.X 1).obj.obj (op U),
    ((P.cocomplex.d 1 2).hom.app (op U)).hom x = 0 →
    ∃ y : (P.cocomplex.X 0).obj.obj (op U),
      ((P.cocomplex.d 0 1).hom.app (op U)).hom y = x

def Exact2 (P : InjectiveResolution (constantRealSheaf R2)) (U : Opens X2) : Prop :=
  ∀ x : (P.cocomplex.X 2).obj.obj (op U),
    ((P.cocomplex.d 2 3).hom.app (op U)).hom x = 0 →
    ∃ y : (P.cocomplex.X 1).obj.obj (op U),
      ((P.cocomplex.d 1 2).hom.app (op U)).hom y = x

lemma d01_d12_apply (P : InjectiveResolution (constantRealSheaf R2)) (W : Opens X2)
    (y : (P.cocomplex.X 0).obj.obj (op W)) :
    ((P.cocomplex.d 1 2).hom.app (op W)).hom (((P.cocomplex.d 0 1).hom.app (op W)).hom y) = 0 :=
  modHom_congr (congrArg (fun α => α.hom.app (op W)) (P.cocomplex.d_comp_d 0 1 2)) y

lemma lift1_sup (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    {x : (P.cocomplex.X 1).obj.obj (op U)} {W₁ W₂ : Opens X2}
    (h₁ : Lift1 P x W₁) (h₂ : Lift1 P x W₂)
    (hconn : IsPreconnected ((W₁ ⊓ W₂ : Opens X2) : Set R2)) :
    Lift1 P x (W₁ ⊔ W₂) := by
  obtain ⟨hW₁, y₁, hy₁⟩ := h₁
  obtain ⟨hW₂, y₂, hy₂⟩ := h₂
  have hsub : W₁ ⊔ W₂ ≤ U := sup_le hW₁ hW₂
  let diff := ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁ -
    ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂
  have hdiff0 : ((P.cocomplex.d 0 1).hom.app (op (W₁ ⊓ W₂))).hom diff = 0 := by
    have hL := (sheaf_hom_res (P.cocomplex.d 0 1) (inf_le_left : W₁ ⊓ W₂ ≤ W₁) y₁).trans
      ((congrArg _ hy₁).trans (sheaf_res_res (P.cocomplex.X 1) _ hW₁ x))
    have hR := (sheaf_hom_res (P.cocomplex.d 0 1) (inf_le_right : W₁ ⊓ W₂ ≤ W₂) y₂).trans
      ((congrArg _ hy₂).trans (sheaf_res_res (P.cocomplex.X 1) _ hW₂ x))
    exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) hL hR).trans (sub_self _))
  obtain ⟨u, hu0, hures⟩ := ker_d0_restrict_surj P (inf_le_right : W₁ ⊓ W₂ ≤ W₂) hconn diff hdiff0
  let y₂' := y₂ + u
  have hy₂' : ((P.cocomplex.d 0 1).hom.app (op W₂)).hom y₂' =
      ((P.cocomplex.X 1).obj.map (homOfLE hW₂).op).hom x := by
    exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hy₂ hu0).trans (add_zero _))
  have hagree : ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁ =
      ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂' := by
    exact ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) rfl hures)).trans (add_sub_cancel _ _) |> Eq.symm
  let V : Bool → Opens X2 := fun b => bif b then W₁ else W₂
  have hV : ∀ b, V b ≤ W₁ ⊔ W₂ := fun b => by cases b <;> [exact le_sup_right; exact le_sup_left]
  have hcov : ∀ p ∈ W₁ ⊔ W₂, ∃ b, p ∈ V b := fun p hp => by
    rcases hp with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let sf : ∀ b, (P.cocomplex.X 0).obj.obj (op (V b)) := fun b =>
    match b with | true => y₁ | false => y₂'
  obtain ⟨y, hy⟩ := sheaf_glue (P.cocomplex.X 0) (W₁ ⊔ W₂) V hV hcov sf fun b₁ b₂ => by
    cases b₁ <;> cases b₂
    · rfl
    · have hswap : ((P.cocomplex.X 0).obj.map
          (homOfLE (le_inf inf_le_right inf_le_left : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂)).op).hom
          (((P.cocomplex.X 0).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁) =
        ((P.cocomplex.X 0).obj.map
          (homOfLE (le_inf inf_le_right inf_le_left : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂)).op).hom
          (((P.cocomplex.X 0).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂') :=
        congrArg _ hagree
      rw [sheaf_res_res _, sheaf_res_res _] at hswap
      exact hswap.symm
    · exact hagree
    · rfl
  refine ⟨hsub, y, sheaf_ext (P.cocomplex.X 1) (W₁ ⊔ W₂) V hV hcov _ _ fun b => ?_⟩
  cases b
  · exact (sheaf_hom_res _ (hV false) y).symm.trans
      ((congrArg _ (hy false)).trans (hy₂'.trans (sheaf_res_res _ (hV false) hsub x).symm))
  · exact (sheaf_hom_res _ (hV true) y).symm.trans
      ((congrArg _ (hy true)).trans (hy₁.trans (sheaf_res_res _ (hV true) hsub x).symm))

lemma exact1_sup (P : InjectiveResolution (constantRealSheaf R2)) {W₁ W₂ : Opens X2}
    (h₁ : Exact1 P W₁) (h₂ : Exact1 P W₂)
    (hconn : IsPreconnected ((W₁ ⊓ W₂ : Opens X2) : Set R2)) :
    Exact1 P (W₁ ⊔ W₂) := fun x hx => by
  have hl1 : Lift1 P x W₁ := ⟨le_sup_left, h₁ _ (by rw [sheaf_hom_res, hx, map_zero])⟩
  have hl2 : Lift1 P x W₂ := ⟨le_sup_right, h₂ _ (by rw [sheaf_hom_res, hx, map_zero])⟩
  obtain ⟨_, y, hy⟩ := lift1_sup P hl1 hl2 hconn
  refine ⟨y, hy.trans ?_⟩
  have hid : (homOfLE (le_rfl : W₁ ⊔ W₂ ≤ W₁ ⊔ W₂)).op = 𝟙 _ := rfl
  rw [hid, (P.cocomplex.X 1).obj.map_id]; rfl

lemma lift2_sup (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    {x : (P.cocomplex.X 2).obj.obj (op U)} {W₁ W₂ : Opens X2}
    (h₁ : Lift2 P x W₁) (h₂ : Lift2 P x W₂)
    (hex : Exact1 P (W₁ ⊓ W₂)) :
    Lift2 P x (W₁ ⊔ W₂) := by
  obtain ⟨hW₁, y₁, hy₁⟩ := h₁
  obtain ⟨hW₂, y₂, hy₂⟩ := h₂
  have hsub : W₁ ⊔ W₂ ≤ U := sup_le hW₁ hW₂
  let diff := ((P.cocomplex.X 1).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁ -
    ((P.cocomplex.X 1).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂
  have hdiff0 : ((P.cocomplex.d 1 2).hom.app (op (W₁ ⊓ W₂))).hom diff = 0 := by
    have hL := (sheaf_hom_res (P.cocomplex.d 1 2) (inf_le_left : W₁ ⊓ W₂ ≤ W₁) y₁).trans
      ((congrArg _ hy₁).trans (sheaf_res_res (P.cocomplex.X 2) _ hW₁ x))
    have hR := (sheaf_hom_res (P.cocomplex.d 1 2) (inf_le_right : W₁ ⊓ W₂ ≤ W₂) y₂).trans
      ((congrArg _ hy₂).trans (sheaf_res_res (P.cocomplex.X 2) _ hW₂ x))
    exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) hL hR).trans (sub_self _))
  obtain ⟨w, hw⟩ := hex diff hdiff0
  obtain ⟨w', hw'⟩ := injective_flasque (P.cocomplex.X 0) (P.injective 0) (inf_le_right : W₁ ⊓ W₂ ≤ W₂) w
  let y₂' := y₂ + ((P.cocomplex.d 0 1).hom.app (op W₂)).hom w'
  have hy₂' : ((P.cocomplex.d 1 2).hom.app (op W₂)).hom y₂' =
      ((P.cocomplex.X 2).obj.map (homOfLE hW₂).op).hom x := by
    exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hy₂ (d01_d12_apply P W₂ w')).trans (add_zero _))
  have hagree : ((P.cocomplex.X 1).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁ =
      ((P.cocomplex.X 1).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂' := by
    exact (((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) rfl ((sheaf_hom_res (P.cocomplex.d 0 1) _ w').symm.trans ((congrArg _ hw').trans hw)))).trans (add_sub_cancel _ _)).symm
  let V : Bool → Opens X2 := fun b => bif b then W₁ else W₂
  have hV : ∀ b, V b ≤ W₁ ⊔ W₂ := fun b => by cases b <;> [exact le_sup_right; exact le_sup_left]
  have hcov : ∀ p ∈ W₁ ⊔ W₂, ∃ b, p ∈ V b := fun p hp => by
    rcases hp with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let sf : ∀ b, (P.cocomplex.X 1).obj.obj (op (V b)) := fun b =>
    match b with | true => y₁ | false => y₂'
  obtain ⟨y, hy⟩ := sheaf_glue (P.cocomplex.X 1) (W₁ ⊔ W₂) V hV hcov sf fun b₁ b₂ => by
    cases b₁ <;> cases b₂
    · rfl
    · have hswap : ((P.cocomplex.X 1).obj.map
          (homOfLE (le_inf inf_le_right inf_le_left : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂)).op).hom
          (((P.cocomplex.X 1).obj.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom y₁) =
        ((P.cocomplex.X 1).obj.map
          (homOfLE (le_inf inf_le_right inf_le_left : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂)).op).hom
          (((P.cocomplex.X 1).obj.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom y₂') :=
        congrArg _ hagree
      rw [sheaf_res_res _, sheaf_res_res _] at hswap
      exact hswap.symm
    · exact hagree
    · rfl
  refine ⟨hsub, y, sheaf_ext (P.cocomplex.X 2) (W₁ ⊔ W₂) V hV hcov _ _ fun b => ?_⟩
  cases b
  · exact (sheaf_hom_res _ (hV false) y).symm.trans
      ((congrArg _ (hy false)).trans (hy₂'.trans (sheaf_res_res _ (hV false) hsub x).symm))
  · exact (sheaf_hom_res _ (hV true) y).symm.trans
      ((congrArg _ (hy true)).trans (hy₁.trans (sheaf_res_res _ (hV true) hsub x).symm))

lemma sheaf_glue_mono (F G : TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of R2)) (d : F ⟶ G)
    (U : Opens (TopCat.of R2)) (V : ℕ → Opens (TopCat.of R2))
    (hmono : ∀ m, V m ≤ V (m + 1)) (hV : ∀ m, V m ≤ U) (hcov : ∀ p ∈ U, ∃ m, p ∈ V m)
    (x : G.obj.obj (op U)) (sf : ∀ m, F.obj.obj (op (V m)))
    (hsf : ∀ m, (d.hom.app (op (V m))).hom (sf m) = (G.obj.map (homOfLE (hV m)).op).hom x)
    (hstep : ∀ m, (F.obj.map (homOfLE (hmono m)).op).hom (sf (m + 1)) = sf m) :
    ∃ y : F.obj.obj (op U), (d.hom.app (op U)).hom y = x := by
  have hle : ∀ {a b : ℕ}, a ≤ b → V a ≤ V b := fun hab =>
    (monotone_nat_of_le_succ hmono) hab
  have hle_eq : ∀ {a b : ℕ} (hab : a ≤ b),
      (F.obj.map (homOfLE (hle hab)).op).hom (sf b) = sf a := by
    intro a b hab
    induction hab with
    | refl => exact modHom_congr (F.obj.map_id (op (V a))) (sf a)
    | @step c hac ih =>
      exact (sheaf_res_res F (hle hac) (hmono c) (sf (c + 1))).symm.trans
        ((congrArg _ (hstep c)).trans ih)
  obtain ⟨y, hy⟩ := sheaf_glue F U V hV hcov sf fun i j => by
    rcases le_total i j with hij | hji
    · exact (congrArg _ (hle_eq hij).symm).trans
        (sheaf_res_res F (inf_le_left : V i ⊓ V j ≤ V i) (hle hij) (sf j))
    · exact ((congrArg _ (hle_eq hji).symm).trans
        (sheaf_res_res F (inf_le_right : V i ⊓ V j ≤ V j) (hle hji) (sf i))).symm
  refine ⟨y, sheaf_ext G U V hV hcov _ _ fun m => ?_⟩
  exact (sheaf_hom_res d (hV m) y).symm.trans ((congrArg _ (hy m)).trans (hsf m))

lemma lift1_mono (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    (x : (P.cocomplex.X 1).obj.obj (op U)) (V : ℕ → Opens X2)
    (hmono : ∀ m, V m ≤ V (m + 1)) (hV : ∀ m, V m ≤ U) (hcov : ∀ p ∈ U, ∃ m, p ∈ V m)
    (hconn : ∀ m, IsPreconnected (V m : Set R2))
    (hlift : ∀ m, Lift1 P x (V m)) :
    ∃ y : (P.cocomplex.X 0).obj.obj (op U), ((P.cocomplex.d 0 1).hom.app (op U)).hom y = x := by
  have hstep : ∀ (m : ℕ) (ym : (P.cocomplex.X 0).obj.obj (op (V m))),
      ((P.cocomplex.d 0 1).hom.app (op (V m))).hom ym =
        ((P.cocomplex.X 1).obj.map (homOfLE (hV m)).op).hom x →
      ∃ yn : (P.cocomplex.X 0).obj.obj (op (V (m + 1))),
        ((P.cocomplex.d 0 1).hom.app (op (V (m + 1)))).hom yn =
          ((P.cocomplex.X 1).obj.map (homOfLE (hV (m + 1))).op).hom x ∧
        ((P.cocomplex.X 0).obj.map (homOfLE (hmono m)).op).hom yn = ym := by
    intro m ym hym
    obtain ⟨_, z, hz⟩ := hlift (m + 1)
    let diff := ym - ((P.cocomplex.X 0).obj.map (homOfLE (hmono m)).op).hom z
    have hdiff0 : ((P.cocomplex.d 0 1).hom.app (op (V m))).hom diff = 0 := by
      have hR := (sheaf_hom_res (P.cocomplex.d 0 1) (hmono m) z).trans
        ((congrArg _ hz).trans (sheaf_res_res (P.cocomplex.X 1) (hmono m) _ x))
      exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) hym hR).trans (sub_self _))
    obtain ⟨u, hu0, hures⟩ := ker_d0_restrict_surj P (hmono m) (hconn m) diff hdiff0
    refine ⟨z + u, ?_, ?_⟩
    · exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hz hu0).trans (add_zero _))
    · exact ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) rfl hures)).trans (add_sub_cancel _ _)
  let seq : ∀ m : ℕ, { ym : (P.cocomplex.X 0).obj.obj (op (V m)) //
      ((P.cocomplex.d 0 1).hom.app (op (V m))).hom ym =
        ((P.cocomplex.X 1).obj.map (homOfLE (hV m)).op).hom x } :=
    Nat.rec
      (⟨(hlift 0).choose_spec.choose, (hlift 0).choose_spec.choose_spec⟩)
      (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩)
  have hseq_step : ∀ m,
      ((P.cocomplex.X 0).obj.map (homOfLE (hmono m)).op).hom (seq (m + 1)).1 = (seq m).1 :=
    fun m => (hstep m (seq m).1 (seq m).2).choose_spec.2
  exact sheaf_glue_mono (P.cocomplex.X 0) (P.cocomplex.X 1) (P.cocomplex.d 0 1) U V
    hmono hV hcov x (fun m => (seq m).1) (fun m => (seq m).2) hseq_step

lemma lift2_mono (P : InjectiveResolution (constantRealSheaf R2)) {U : Opens X2}
    (x : (P.cocomplex.X 2).obj.obj (op U)) (V : ℕ → Opens X2)
    (hmono : ∀ m, V m ≤ V (m + 1)) (hV : ∀ m, V m ≤ U) (hcov : ∀ p ∈ U, ∃ m, p ∈ V m)
    (hex : ∀ m, Exact1 P (V m))
    (hlift : ∀ m, Lift2 P x (V m)) :
    ∃ y : (P.cocomplex.X 1).obj.obj (op U), ((P.cocomplex.d 1 2).hom.app (op U)).hom y = x := by
  have hstep : ∀ (m : ℕ) (ym : (P.cocomplex.X 1).obj.obj (op (V m))),
      ((P.cocomplex.d 1 2).hom.app (op (V m))).hom ym =
        ((P.cocomplex.X 2).obj.map (homOfLE (hV m)).op).hom x →
      ∃ yn : (P.cocomplex.X 1).obj.obj (op (V (m + 1))),
        ((P.cocomplex.d 1 2).hom.app (op (V (m + 1)))).hom yn =
          ((P.cocomplex.X 2).obj.map (homOfLE (hV (m + 1))).op).hom x ∧
        ((P.cocomplex.X 1).obj.map (homOfLE (hmono m)).op).hom yn = ym := by
    intro m ym hym
    obtain ⟨_, z, hz⟩ := hlift (m + 1)
    let diff := ym - ((P.cocomplex.X 1).obj.map (homOfLE (hmono m)).op).hom z
    have hdiff0 : ((P.cocomplex.d 1 2).hom.app (op (V m))).hom diff = 0 := by
      have hR := (sheaf_hom_res (P.cocomplex.d 1 2) (hmono m) z).trans
        ((congrArg _ hz).trans (sheaf_res_res (P.cocomplex.X 2) (hmono m) _ x))
      exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) hym hR).trans (sub_self _))
    obtain ⟨w, hw⟩ := hex m diff hdiff0
    obtain ⟨w', hw'⟩ := injective_flasque (P.cocomplex.X 0) (P.injective 0) (hmono m) w
    refine ⟨z + ((P.cocomplex.d 0 1).hom.app (op (V (m + 1)))).hom w', ?_, ?_⟩
    · exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hz (d01_d12_apply P _ w')).trans (add_zero _))
    · exact ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) rfl ((sheaf_hom_res (P.cocomplex.d 0 1) (hmono m) w').symm.trans ((congrArg _ hw').trans hw)))).trans (add_sub_cancel _ _)
  let seq : ∀ m : ℕ, { ym : (P.cocomplex.X 1).obj.obj (op (V m)) //
      ((P.cocomplex.d 1 2).hom.app (op (V m))).hom ym =
        ((P.cocomplex.X 2).obj.map (homOfLE (hV m)).op).hom x } :=
    Nat.rec
      (⟨(hlift 0).choose_spec.choose, (hlift 0).choose_spec.choose_spec⟩)
      (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩)
  have hseq_step : ∀ m,
      ((P.cocomplex.X 1).obj.map (homOfLE (hmono m)).op).hom (seq (m + 1)).1 = (seq m).1 :=
    fun m => (hstep m (seq m).1 (seq m).2).choose_spec.2
  exact sheaf_glue_mono (P.cocomplex.X 1) (P.cocomplex.X 2) (P.cocomplex.d 1 2) U V
    hmono hV hcov x (fun m => (seq m).1) (fun m => (seq m).2) hseq_step

lemma exact1_sup_disjoint (P : InjectiveResolution (constantRealSheaf R2))
    (W U₀ : Opens X2) (V : ℕ → Opens X2)
    (hU₀ : U₀ ≤ W) (hV : ∀ k, V k ≤ W)
    (hcov : ∀ p ∈ W, p ∈ U₀ ∨ ∃ k, p ∈ V k)
    (hdisj : ∀ j k, j ≠ k → ∀ p, ¬ (p ∈ V j ∧ p ∈ V k))
    (hex₀ : Exact1 P U₀) (hexV : ∀ k, Exact1 P (V k))
    (hconn : ∀ k, IsPreconnected ((U₀ ⊓ V k : Opens X2) : Set R2)) :
    Exact1 P W := by
  intro x hx
  have hx0 : ((P.cocomplex.d 1 2).hom.app (op U₀)).hom
      (((P.cocomplex.X 1).obj.map (homOfLE hU₀).op).hom x) = 0 :=
    (sheaf_hom_res (P.cocomplex.d 1 2) hU₀ x).trans
      ((congrArg (((P.cocomplex.X 2).obj.map (homOfLE hU₀).op).hom) hx).trans
        (LinearMap.map_zero _))
  obtain ⟨y₀, hy₀⟩ := hex₀ _ hx0
  have hk : ∀ k, ∃ yk : (P.cocomplex.X 0).obj.obj (op (V k)),
      ((P.cocomplex.d 0 1).hom.app (op (V k))).hom yk =
        ((P.cocomplex.X 1).obj.map (homOfLE (hV k)).op).hom x ∧
      ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_left : U₀ ⊓ V k ≤ U₀)).op).hom y₀ =
        ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_right : U₀ ⊓ V k ≤ V k)).op).hom yk := by
    intro k
    have hxk : ((P.cocomplex.d 1 2).hom.app (op (V k))).hom
        (((P.cocomplex.X 1).obj.map (homOfLE (hV k)).op).hom x) = 0 :=
      (sheaf_hom_res (P.cocomplex.d 1 2) (hV k) x).trans
        ((congrArg (((P.cocomplex.X 2).obj.map (homOfLE (hV k)).op).hom) hx).trans
          (LinearMap.map_zero _))
    obtain ⟨z, hz⟩ := hexV k _ hxk
    let diff := ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_left : U₀ ⊓ V k ≤ U₀)).op).hom y₀ -
      ((P.cocomplex.X 0).obj.map (homOfLE (inf_le_right : U₀ ⊓ V k ≤ V k)).op).hom z
    have hdiff0 : ((P.cocomplex.d 0 1).hom.app (op (U₀ ⊓ V k))).hom diff = 0 := by
      have hL := (sheaf_hom_res (P.cocomplex.d 0 1) (inf_le_left : U₀ ⊓ V k ≤ U₀) y₀).trans
        ((congrArg _ hy₀).trans (sheaf_res_res (P.cocomplex.X 1) _ hU₀ x))
      have hR := (sheaf_hom_res (P.cocomplex.d 0 1) (inf_le_right : U₀ ⊓ V k ≤ V k) z).trans
        ((congrArg _ hz).trans (sheaf_res_res (P.cocomplex.X 1) _ (hV k) x))
      exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) hL hR).trans (sub_self _))
    obtain ⟨u, hu0, hures⟩ :=
      ker_d0_restrict_surj P (inf_le_right : U₀ ⊓ V k ≤ V k) (hconn k) diff hdiff0
    refine ⟨z + u, ?_, ?_⟩
    · exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hz hu0).trans (add_zero _))
    · exact (((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) rfl hures)).trans (add_sub_cancel _ _)).symm
  let fam : Option ℕ → Opens X2 := fun o => Option.casesOn o U₀ V
  have hfam : ∀ o, fam o ≤ W := fun o => by cases o with | none => exact hU₀ | some k => exact hV k
  have hfcov : ∀ p ∈ W, ∃ o, p ∈ fam o := fun p hp => by
    rcases hcov p hp with h | ⟨k, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some k, h⟩
  let sf : ∀ o, (P.cocomplex.X 0).obj.obj (op (fam o)) := fun o =>
    match o with | none => y₀ | some k => (hk k).choose
  obtain ⟨y, hy⟩ := sheaf_glue (P.cocomplex.X 0) W fam hfam hfcov sf fun o₁ o₂ => by
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some k => exact (hk k).choose_spec.2
    | some j =>
      cases o₂ with
      | none =>
        have hsw : V j ⊓ U₀ ≤ U₀ ⊓ V j := le_inf inf_le_right inf_le_left
        have hswap := congrArg (((P.cocomplex.X 0).obj.map (homOfLE hsw).op).hom)
          (hk j).choose_spec.2
        exact (sheaf_res_res (P.cocomplex.X 0) hsw (inf_le_right : U₀ ⊓ V j ≤ V j)
            (hk j).choose).symm.trans
          (hswap.symm.trans (sheaf_res_res (P.cocomplex.X 0) hsw
            (inf_le_left : U₀ ⊓ V j ≤ U₀) y₀))
      | some k =>
        exact if hjk : j = k then by subst hjk; rfl
        else sheaf_bot_eq (P.cocomplex.X 0) (hdisj j k hjk) _ _
  refine ⟨y, sheaf_ext (P.cocomplex.X 1) W fam hfam hfcov _ _ fun o => ?_⟩
  cases o with
  | none =>
    exact (sheaf_hom_res (P.cocomplex.d 0 1) (hfam none) y).symm.trans
      ((congrArg _ (hy none)).trans hy₀)
  | some k =>
    exact (sheaf_hom_res (P.cocomplex.d 0 1) (hfam (some k)) y).symm.trans
      ((congrArg _ (hy (some k))).trans (hk k).choose_spec.1)

/-- Open axis-aligned rectangles `I × J ⊆ ℝ²` and grid gluing over compact boxes. -/
def rectOpen (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J) : Opens X2 :=
  ⟨{ p : R2 | p 0 ∈ I ∧ p 1 ∈ J },
    (hI.preimage (projCLM 0).continuous).inter (hJ.preimage (projCLM 1).continuous)⟩

lemma rectOpen_convex {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hcI : Convex ℝ I) (hcJ : Convex ℝ J) :
    Convex ℝ ((rectOpen I J hI hJ : Opens X2) : Set R2) := by
  intro p hp q hq a b ha hb hab
  exact ⟨hcI hp.1 hq.1 ha hb hab, hcJ hp.2 hq.2 ha hb hab⟩

lemma rectOpen_isPreconnected {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hcI : Convex ℝ I) (hcJ : Convex ℝ J) :
    IsPreconnected ((rectOpen I J hI hJ : Opens X2) : Set R2) :=
  (rectOpen_convex hI hJ hcI hcJ).isPreconnected

def boxOpen (a₁ b₁ a₂ b₂ : ℝ) : Opens X2 :=
  rectOpen (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) isOpen_Ioo isOpen_Ioo

lemma boxOpen_sup_x {a₁ b₁ a₂ b₂ c d : ℝ} (ha : a₁ ≤ a₂) (hm : a₂ < b₁) (hb : b₁ ≤ b₂) :
    boxOpen a₁ b₁ c d ⊔ boxOpen a₂ b₂ c d = boxOpen a₁ b₂ c d := by
  ext p; constructor
  · rintro (⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩)
    · exact ⟨⟨h1, h2.trans_le hb⟩, hy⟩
    · exact ⟨⟨ha.trans_lt h1, h2⟩, hy⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩
    by_cases hp : p 0 < b₁
    · exact Or.inl ⟨⟨h1, hp⟩, hy⟩
    · exact Or.inr ⟨⟨hm.trans_le (not_lt.1 hp), h2⟩, hy⟩

lemma boxOpen_inf_x {a₁ b₁ a₂ b₂ c d : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    boxOpen a₁ b₁ c d ⊓ boxOpen a₂ b₂ c d = boxOpen a₂ b₁ c d := by
  ext p; constructor
  · rintro ⟨⟨⟨_, h1⟩, hy⟩, ⟨⟨h2, _⟩, _⟩⟩; exact ⟨⟨h2, h1⟩, hy⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩; exact ⟨⟨⟨ha.trans_lt h1, h2⟩, hy⟩, ⟨⟨h1, h2.trans_le hb⟩, hy⟩⟩

lemma boxOpen_sup_y {a b c₁ d₁ c₂ d₂ : ℝ} (hc : c₁ ≤ c₂) (hm : c₂ < d₁) (hd : d₁ ≤ d₂) :
    boxOpen a b c₁ d₁ ⊔ boxOpen a b c₂ d₂ = boxOpen a b c₁ d₂ := by
  ext p; constructor
  · rintro (⟨hx, ⟨h1, h2⟩⟩ | ⟨hx, ⟨h1, h2⟩⟩)
    · exact ⟨hx, ⟨h1, h2.trans_le hd⟩⟩
    · exact ⟨hx, ⟨hc.trans_lt h1, h2⟩⟩
  · rintro ⟨hx, ⟨h1, h2⟩⟩
    by_cases hp : p 1 < d₁
    · exact Or.inl ⟨hx, ⟨h1, hp⟩⟩
    · exact Or.inr ⟨hx, ⟨hm.trans_le (not_lt.1 hp), h2⟩⟩

lemma boxOpen_inf_y {a b c₁ d₁ c₂ d₂ : ℝ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    boxOpen a b c₁ d₁ ⊓ boxOpen a b c₂ d₂ = boxOpen a b c₂ d₁ := by
  ext p; constructor
  · rintro ⟨⟨hx, ⟨_, h1⟩⟩, ⟨_, ⟨h2, _⟩⟩⟩; exact ⟨hx, ⟨h2, h1⟩⟩
  · rintro ⟨hx, ⟨h1, h2⟩⟩; exact ⟨⟨hx, ⟨hc.trans_lt h1, h2⟩⟩, ⟨hx, ⟨h1, h2.trans_le hd⟩⟩⟩

/-- Abstract Lebesgue-number grid gluing on a compact rectangle `[a₁, b₁] × [a₂, b₂] ⊆ U`. -/
lemma box_grid_glue (U : Opens X2) (Good : Opens X2 → Prop)
    (hdown : ∀ {W₁ W₂}, W₁ ≤ W₂ → Good W₂ → Good W₁)
    (hloc : ∀ p ∈ U, ∃ W ≤ U, p ∈ W ∧ Good W)
    (hsup : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ},
      Good (boxOpen a₁ b₁ c₁ d₁) → Good (boxOpen a₂ b₂ c₂ d₂) →
      (∃ a b c d, a < b ∧ c < d ∧
        boxOpen a₁ b₁ c₁ d₁ ⊓ boxOpen a₂ b₂ c₂ d₂ = boxOpen a b c d) →
      Good (boxOpen a₁ b₁ c₁ d₁ ⊔ boxOpen a₂ b₂ c₂ d₂))
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ < b₁) (hb : a₂ < b₂)
    (hK : ∀ p : R2, p 0 ∈ Set.Icc a₁ b₁ → p 1 ∈ Set.Icc a₂ b₂ → p ∈ U) :
    Good (boxOpen a₁ b₁ a₂ b₂) := by
  let K : Set R2 := { p : R2 | p 0 ∈ Set.Icc a₁ b₁ ∧ p 1 ∈ Set.Icc a₂ b₂ }
  have hKcomp : IsCompact K := by
    let R : ℝ := max |a₁| |b₁| + max |a₂| |b₂|
    refine (isCompact_closedBall (0 : R2) R).of_isClosed_subset
      ((isClosed_Icc.preimage (projCLM 0).continuous).inter
        (isClosed_Icc.preimage (projCLM 1).continuous)) fun p hp => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpeq : p = pt (p 0) (p 1) := by ext i; fin_cases i <;> rfl
    rw [hpeq]
    have hx : |p 0| ≤ max |a₁| |b₁| := abs_le.2
      ⟨by linarith [hp.1.1, neg_abs_le a₁, le_max_left |a₁| |b₁|],
       by linarith [hp.1.2, le_abs_self b₁, le_max_right |a₁| |b₁|]⟩
    have hy : |p 1| ≤ max |a₂| |b₂| := abs_le.2
      ⟨by linarith [hp.2.1, neg_abs_le a₂, le_max_left |a₂| |b₂|],
       by linarith [hp.2.2, le_abs_self b₂, le_max_right |a₂| |b₂|]⟩
    exact (norm_pt_le (p 0) (p 1)).trans (add_le_add hx hy)
  have hrad : ∀ p : K, ∃ r : ℝ, 0 < r ∧ ∃ W : Opens X2,
      Metric.ball p.1 (2 * r) ⊆ (W : Set R2) ∧ Good W := by
    intro ⟨p, hp⟩
    obtain ⟨W, _, hpW, hGW⟩ := hloc p (hK p hp.1 hp.2)
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 W.is_open' p hpW
    exact ⟨R / 2, half_pos hR, W, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hball, hGW⟩
  choose rad hrad_pos Wp hWp_sub hWp_good using hrad
  obtain ⟨s, hs_cov⟩ := hKcomp.elim_finite_subcover
    (fun q : K => Metric.ball q.1 (rad q)) (fun _ => Metric.isOpen_ball)
    (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hrad_pos ⟨p, hp⟩)⟩)
  have hs_ne : s.Nonempty := by
    have hp₀ : pt a₁ a₂ ∈ K := ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, hb.le⟩⟩
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (hs_cov hp₀)
    obtain ⟨hq_mem, _⟩ := Set.mem_iUnion.1 hq
    exact ⟨q, hq_mem⟩
  let δ : ℝ := s.inf' hs_ne rad
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun q _ => hrad_pos q
  have hsmall : ∀ p ∈ K, ∀ W : Opens X2, (W : Set R2) ⊆ Metric.ball p δ → Good W := by
    intro p hp W hW
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (hs_cov hp)
    obtain ⟨hqs, hpq⟩ := Set.mem_iUnion.1 hq
    have hδq : δ ≤ rad q := Finset.inf'_le rad hqs
    have hsub : W ≤ Wp q := fun z hz => hWp_sub q (by
      rw [Metric.mem_ball]
      have hzp : dist z p < δ := hW hz
      have hpq' : dist p q.1 < rad q := hpq
      linarith [dist_triangle z p q.1])
    exact hdown hsub (hWp_good q)
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max ((b₁ - a₁) / ε) ((b₂ - a₂) / ε))
  let N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdx : (b₁ - a₁) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (b₁ - a₁) / ε < (N : ℝ) :=
      (le_max_left _ _).trans_lt (hN0.trans (by exact_mod_cast Nat.lt_succ_self N0))
    exact (div_lt_iff₀ hε_pos).1 h1 |> fun h => by linarith
  have hdy : (b₂ - a₂) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (b₂ - a₂) / ε < (N : ℝ) :=
      (le_max_right _ _).trans_lt (hN0.trans (by exact_mod_cast Nat.lt_succ_self N0))
    exact (div_lt_iff₀ hε_pos).1 h1 |> fun h => by linarith
  let xP : ℕ → ℝ := fun i => a₁ + (i : ℝ) * ((b₁ - a₁) / (N : ℝ))
  let yP : ℕ → ℝ := fun j => a₂ + (j : ℝ) * ((b₂ - a₂) / (N : ℝ))
  have hxP_mono : ∀ {i₁ i₂ : ℕ}, i₁ ≤ i₂ → xP i₁ ≤ xP i₂ := fun h =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)) a₁
  have hyP_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → yP j₁ ≤ yP j₂ := fun h =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)) a₂
  have hxP_succ : ∀ i, xP (i + 1) - xP i = (b₁ - a₁) / (N : ℝ) := fun i => by
    dsimp [xP]; push_cast; ring
  have hyP_succ : ∀ j, yP (j + 1) - yP j = (b₂ - a₂) / (N : ℝ) := fun j => by
    dsimp [yP]; push_cast; ring
  have hxP_N : xP N = b₁ := by dsimp [xP]; field_simp; ring
  have hyP_N : yP N = b₂ := by dsimp [yP]; field_simp; ring
  have hcell : ∀ i < N, ∀ j < N,
      Good (boxOpen (xP i - ε) (xP (i + 1) + ε) (yP j - ε) (yP (j + 1) + ε)) := by
    intro i hi j hj
    have hpK : pt (xP i) (yP j) ∈ K :=
      ⟨⟨show a₁ ≤ xP i by have := hxP_mono (Nat.zero_le i); simp only [xP, Nat.cast_zero, zero_mul, add_zero] at this; exact this,
        show xP i ≤ b₁ by rw [← hxP_N]; exact hxP_mono hi.le⟩,
       ⟨show a₂ ≤ yP j by have := hyP_mono (Nat.zero_le j); simp only [yP, Nat.cast_zero, zero_mul, add_zero] at this; exact this,
        show yP j ≤ b₂ by rw [← hyP_N]; exact hyP_mono hj.le⟩⟩
    refine hsmall (pt (xP i) (yP j)) hpK _ fun z hz => ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hzeq : z - pt (xP i) (yP j) = pt (z 0 - xP i) (z 1 - yP j) := by
      ext r; fin_cases r <;> rfl
    rw [hzeq]
    have hzx : |z 0 - xP i| < 2 * ε := abs_lt.2
      ⟨by linarith [hz.1.1], by linarith [hz.1.2, hxP_succ i, hdx]⟩
    have hzy : |z 1 - yP j| < 2 * ε := abs_lt.2
      ⟨by linarith [hz.2.1], by linarith [hz.2.2, hyP_succ j, hdy]⟩
    have hnp := norm_pt_le (z 0 - xP i) (z 1 - yP j); dsimp only [ε] at hzx hzy; linarith
  have hrow : ∀ j < N, ∀ i < N,
      Good (boxOpen (xP 0 - ε) (xP (i + 1) + ε) (yP j - ε) (yP (j + 1) + ε)) := by
    intro j hj i
    induction i with
    | zero => intro hi; exact hcell 0 hi j hj
    | succ k ih =>
      intro hi
      have hk : k < N := Nat.lt_of_succ_lt hi
      have h1 := ih hk
      have h2 := hcell (k + 1) hi j hj
      have ha' : xP 0 - ε ≤ xP (k + 1) - ε := sub_le_sub_right (hxP_mono (Nat.zero_le _)) ε
      have hm' : xP (k + 1) - ε < xP (k + 1) + ε := by linarith
      have hb' : xP (k + 1) + ε ≤ xP (k + 2) + ε := add_le_add_left (hxP_mono (Nat.le_succ _)) ε
      have hc' : yP j - ε < yP (j + 1) + ε := by linarith [hyP_mono (Nat.le_succ j)]
      rw [← boxOpen_sup_x ha' hm' hb']
      exact hsup h1 h2 ⟨_, _, _, _, hm', hc', boxOpen_inf_x ha' hb'⟩
  have hstrip : ∀ j < N, Good (boxOpen (a₁ - ε) (b₁ + ε) (yP j - ε) (yP (j + 1) + ε)) := by
    intro j hj
    have h := hrow j hj N0 (Nat.lt_succ_self N0)
    have hx0 : xP 0 = a₁ := by simp [xP]
    simpa [hx0, show N0 + 1 = N from rfl, hxP_N] using h
  have hcol : ∀ j < N, Good (boxOpen (a₁ - ε) (b₁ + ε) (yP 0 - ε) (yP (j + 1) + ε)) := by
    intro j
    induction j with
    | zero => intro hj; exact hstrip 0 hj
    | succ l ih =>
      intro hj
      have hl : l < N := Nat.lt_of_succ_lt hj
      have h1 := ih hl
      have h2 := hstrip (l + 1) hj
      have hc' : yP 0 - ε ≤ yP (l + 1) - ε := sub_le_sub_right (hyP_mono (Nat.zero_le _)) ε
      have hm' : yP (l + 1) - ε < yP (l + 1) + ε := by linarith
      have hd' : yP (l + 1) + ε ≤ yP (l + 2) + ε := add_le_add_left (hyP_mono (Nat.le_succ _)) ε
      rw [← boxOpen_sup_y hc' hm' hd']
      exact hsup h1 h2 ⟨_, _, _, _, by linarith, hm', boxOpen_inf_y hc' hd'⟩
  have hfull : Good (boxOpen (a₁ - ε) (b₁ + ε) (a₂ - ε) (b₂ + ε)) := by
    have h := hcol N0 (Nat.lt_succ_self N0)
    have hy0 : yP 0 = a₂ := by simp [yP]
    simpa [hy0, show N0 + 1 = N from rfl, hyP_N] using h
  have hbox_sub : boxOpen a₁ b₁ a₂ b₂ ≤ boxOpen (a₁ - ε) (b₁ + ε) (a₂ - ε) (b₂ + ε) :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  exact hdown hbox_sub hfull

/-- Exhaustion of any open nonempty convex set `I ⊆ ℝ` by compact intervals `[a m, b m] ⊆ I`. -/
lemma open_convex_exhaust {I : Set ℝ} (hI : IsOpen I) (hcI : Convex ℝ I) (hne : I.Nonempty) :
    ∃ a b : ℕ → ℝ, (∀ m, a m < b m) ∧ (∀ m, a (m + 1) ≤ a m) ∧ (∀ m, b m ≤ b (m + 1)) ∧
      (∀ m, Set.Icc (a m) (b m) ⊆ I) ∧ (∀ t ∈ I, ∃ m, t ∈ Set.Ioo (a m) (b m)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let a : ℕ → ℝ := fun m =>
    if BddBelow I then max (sInf I + (x₀ - sInf I) / ((m : ℝ) + 2)) (x₀ - ((m : ℝ) + 1))
    else x₀ - ((m : ℝ) + 1)
  let b : ℕ → ℝ := fun m =>
    if BddAbove I then min (sSup I - (sSup I - x₀) / ((m : ℝ) + 2)) (x₀ + ((m : ℝ) + 1))
    else x₀ + ((m : ℝ) + 1)
  have hinf_lt : BddBelow I → ∀ t ∈ I, sInf I < t := fun hbdd t ht => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hI t ht
    have hmem : t - r / 2 ∈ I := hsub (by
      rw [Metric.mem_ball, Real.dist_eq]; ring_nf; rw [abs_of_neg (by linarith)]; linarith)
    linarith [csInf_le hbdd hmem]
  have hlt_sup : BddAbove I → ∀ t ∈ I, t < sSup I := fun hbdd t ht => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hI t ht
    have hmem : t + r / 2 ∈ I := hsub (by
      rw [Metric.mem_ball, Real.dist_eq]; ring_nf; rw [abs_of_pos (by linarith)]; linarith)
    linarith [le_csSup hbdd hmem]
  have ha_lt : ∀ m, a m < x₀ := fun m => by
    dsimp [a]; split_ifs with h
    · refine max_lt ?_ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hd : 0 < x₀ - sInf I := sub_pos.2 (hinf_lt h x₀ hx₀)
      have hdiv : (x₀ - sInf I) / ((m : ℝ) + 2) < x₀ - sInf I :=
        div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_gt : ∀ m, x₀ < b m := fun m => by
    dsimp [b]; split_ifs with h
    · refine lt_min ?_ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hd : 0 < sSup I - x₀ := sub_pos.2 (hlt_sup h x₀ hx₀)
      have hdiv : (sSup I - x₀) / ((m : ℝ) + 2) < sSup I - x₀ :=
        div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_mono : ∀ m, a (m + 1) ≤ a m := fun m => by
    dsimp [a]; split_ifs with h
    · refine max_le_max ?_ (by push_cast; linarith)
      have hd : 0 ≤ x₀ - sInf I := (sub_pos.2 (hinf_lt h x₀ hx₀)).le
      exact add_le_add_right (div_le_div_of_nonneg_left hd (by positivity)
        (by push_cast; linarith)) _
    · push_cast; linarith
  have hb_mono : ∀ m, b m ≤ b (m + 1) := fun m => by
    dsimp [b]; split_ifs with h
    · refine min_le_min ?_ (by push_cast; linarith)
      have hd : 0 ≤ sSup I - x₀ := (sub_pos.2 (hlt_sup h x₀ hx₀)).le
      exact sub_le_sub_left (div_le_div_of_nonneg_left hd (by positivity)
        (by push_cast; linarith)) _
    · push_cast; linarith
  have ha_mem : ∀ m, a m ∈ I := fun m => by
    have hexu : ∃ u ∈ I, u < a m := by
      dsimp [a]; split_ifs with h
      · have hgt : sInf I < max (sInf I + (x₀ - sInf I) / ((m : ℝ) + 2)) (x₀ - ((m : ℝ) + 1)) :=
          lt_of_lt_of_le (by
            have : 0 < (x₀ - sInf I) / ((m : ℝ) + 2) :=
              div_pos (sub_pos.2 (hinf_lt h x₀ hx₀)) (by positivity)
            linarith) (le_max_left _ _)
        exact exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hgt
      · rw [not_bddBelow_iff] at h
        exact h _
    obtain ⟨u, hu, hua⟩ := hexu
    exact hcI.ordConnected.out hu hx₀ ⟨hua.le, (ha_lt m).le⟩
  have hb_mem : ∀ m, b m ∈ I := fun m => by
    have hexv : ∃ v ∈ I, b m < v := by
      dsimp [b]; split_ifs with h
      · have hlt : min (sSup I - (sSup I - x₀) / ((m : ℝ) + 2)) (x₀ + ((m : ℝ) + 1)) < sSup I :=
          lt_of_le_of_lt (min_le_left _ _) (by
            have : 0 < (sSup I - x₀) / ((m : ℝ) + 2) :=
              div_pos (sub_pos.2 (hlt_sup h x₀ hx₀)) (by positivity)
            linarith)
        exact exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hlt
      · rw [not_bddAbove_iff] at h
        exact h _
    obtain ⟨v, hv, hbv⟩ := hexv
    exact hcI.ordConnected.out hx₀ hv ⟨(hb_gt m).le, hbv.le⟩
  refine ⟨a, b, fun m => (ha_lt m).trans (hb_gt m), ha_mono, hb_mono,
    fun m => hcI.ordConnected.out (ha_mem m) (hb_mem m), fun t ht => ?_⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, a m₁ < t := by
    by_cases h : BddBelow I
    · have hts : 0 < t - sInf I := sub_pos.2 (hinf_lt h t ht)
      obtain ⟨m₁, hm⟩ := exists_nat_gt (max ((x₀ - sInf I) / (t - sInf I)) (x₀ - t))
      refine ⟨m₁, ?_⟩
      simp only [a, if_pos h]
      refine max_lt ?_ (by linarith [(le_max_right _ _).trans_lt hm])
      have h1 : (x₀ - sInf I) / (t - sInf I) < (m₁ : ℝ) + 2 :=
        ((le_max_left _ _).trans_lt hm).trans (by linarith)
      have h2 : x₀ - sInf I < (t - sInf I) * ((m₁ : ℝ) + 2) := by linarith [(div_lt_iff₀ hts).1 h1]
      have h3 : (x₀ - sInf I) / ((m₁ : ℝ) + 2) < t - sInf I :=
        (div_lt_iff₀ (by positivity)).2 h2
      linarith
    · obtain ⟨m₁, hm⟩ := exists_nat_gt (x₀ - t)
      exact ⟨m₁, by simp only [a, if_neg h]; linarith⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, t < b m₂ := by
    by_cases h : BddAbove I
    · have hts : 0 < sSup I - t := sub_pos.2 (hlt_sup h t ht)
      obtain ⟨m₂, hm⟩ := exists_nat_gt (max ((sSup I - x₀) / (sSup I - t)) (t - x₀))
      refine ⟨m₂, ?_⟩
      simp only [b, if_pos h]
      refine lt_min ?_ (by linarith [(le_max_right _ _).trans_lt hm])
      have h1 : (sSup I - x₀) / (sSup I - t) < (m₂ : ℝ) + 2 :=
        ((le_max_left _ _).trans_lt hm).trans (by linarith)
      have h2 : sSup I - x₀ < (sSup I - t) * ((m₂ : ℝ) + 2) := by linarith [(div_lt_iff₀ hts).1 h1]
      have h3 : (sSup I - x₀) / ((m₂ : ℝ) + 2) < sSup I - t :=
        (div_lt_iff₀ (by positivity)).2 h2
      linarith
    · obtain ⟨m₂, hm⟩ := exists_nat_gt (t - x₀)
      exact ⟨m₂, by simp only [b, if_neg h]; linarith⟩
  refine ⟨max m₁ m₂, ?_, ?_⟩
  · exact lt_of_le_of_lt (monotone_nat_of_le_succ (fun k => neg_le_neg (ha_mono k))
      (le_max_left m₁ m₂) |> neg_le_neg_iff.1) hm₁
  · exact lt_of_lt_of_le hm₂ (monotone_nat_of_le_succ hb_mono (le_max_right m₁ m₂))

/-- `H¹(I × J, ℝ_{ℝ²}) = 0` on every open nonempty rectangle `I × J ⊆ ℝ²`. -/
lemma exact1_rectOpen (P : InjectiveResolution (constantRealSheaf R2))
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hcI : Convex ℝ I) (hcJ : Convex ℝ J) (hnI : I.Nonempty) (hnJ : J.Nonempty) :
    Exact1 P (rectOpen I J hI hJ) := fun x hx => by
  let U := rectOpen I J hI hJ
  obtain ⟨a₁, b₁, hab₁, ha₁, hb₁, hsub₁, hcov₁⟩ := open_convex_exhaust hI hcI hnI
  obtain ⟨a₂, b₂, hab₂, ha₂, hb₂, hsub₂, hcov₂⟩ := open_convex_exhaust hJ hcJ hnJ
  let V : ℕ → Opens X2 := fun m => boxOpen (a₁ m) (b₁ m) (a₂ m) (b₂ m)
  have hmono : ∀ m, V m ≤ V (m + 1) := fun m p hp =>
    ⟨⟨(ha₁ m).trans_lt hp.1.1, hp.1.2.trans_le (hb₁ m)⟩,
     ⟨(ha₂ m).trans_lt hp.2.1, hp.2.2.trans_le (hb₂ m)⟩⟩
  have hV : ∀ m, V m ≤ U := fun m p hp =>
    ⟨hsub₁ m ⟨hp.1.1.le, hp.1.2.le⟩, hsub₂ m ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hcov : ∀ p ∈ U, ∃ m, p ∈ V m := fun p hp => by
    obtain ⟨m₁, hm₁⟩ := hcov₁ (p 0) hp.1
    obtain ⟨m₂, hm₂⟩ := hcov₂ (p 1) hp.2
    refine ⟨max m₁ m₂, ?_, ?_⟩
    · have h1 := monotone_nat_of_le_succ (fun k => neg_le_neg (ha₁ k)) (le_max_left m₁ m₂)
      have h2 := monotone_nat_of_le_succ hb₁ (le_max_left m₁ m₂)
      exact ⟨(neg_le_neg_iff.1 h1).trans_lt hm₁.1, hm₁.2.trans_le h2⟩
    · have h1 := monotone_nat_of_le_succ (fun k => neg_le_neg (ha₂ k)) (le_max_right m₁ m₂)
      have h2 := monotone_nat_of_le_succ hb₂ (le_max_right m₁ m₂)
      exact ⟨(neg_le_neg_iff.1 h1).trans_lt hm₂.1, hm₂.2.trans_le h2⟩
  refine lift1_mono P x V hmono hV hcov
    (fun m => rectOpen_isPreconnected isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _))
    fun m => ?_
  refine box_grid_glue U (Lift1 P x)
    (fun {W₁ W₂} hle ⟨hW₂, y, hy⟩ => ⟨hle.trans hW₂,
      ((P.cocomplex.X 0).obj.map (homOfLE hle).op).hom y, by
        rw [sheaf_hom_res, hy, sheaf_res_res]⟩)
    (fun p hp => by
      obtain ⟨W, hWU, hpW, y, hy⟩ := shortExact_local_lift (P.exact_succ 0) U x hx p hp
      exact ⟨W, hWU, hpW, hWU, y, hy⟩)
    (fun h₁ h₂ ⟨a, b, c, d, _, _, heq⟩ => lift1_sup P h₁ h₂ (by
      rw [heq]
      exact rectOpen_isPreconnected isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _)))
    (hab₁ m) (hab₂ m) fun p hp₁ hp₂ => ⟨hsub₁ m hp₁, hsub₂ m hp₂⟩

/-- `H²(ℝ², ℝ_{ℝ²}) = 0`. -/
lemma exact2_top (P : InjectiveResolution (constantRealSheaf R2)) :
    Exact2 P ⊤ := fun x hx => by
  let V : ℕ → Opens X2 := fun m =>
    boxOpen (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hmono : ∀ m, V m ≤ V (m + 1) := fun m p hp =>
    ⟨⟨by push_cast; linarith [hp.1.1], by push_cast; linarith [hp.1.2]⟩,
     ⟨by push_cast; linarith [hp.2.1], by push_cast; linarith [hp.2.2]⟩⟩
  have hcov : ∀ p ∈ (⊤ : Opens X2), ∃ m, p ∈ V m := fun p _ => by
    obtain ⟨m, hm⟩ := exists_nat_gt (max |p 0| |p 1|)
    have hx' := abs_lt.1 ((le_max_left _ _).trans_lt hm)
    have hy' := abs_lt.1 ((le_max_right _ _).trans_lt hm)
    exact ⟨m, ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩⟩
  have hex : ∀ m, Exact1 P (V m) := fun m =>
    exact1_rectOpen P isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _)
      ⟨0, by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
      ⟨0, by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  refine lift2_mono P x V hmono (fun _ => le_top) hcov hex fun m => ?_
  have hlt : -((m : ℝ) + 1) < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine box_grid_glue ⊤ (Lift2 P x)
    (fun {W₁ W₂} hle ⟨hW₂, y, hy⟩ => ⟨hle.trans hW₂,
      ((P.cocomplex.X 1).obj.map (homOfLE hle).op).hom y, by
        rw [sheaf_hom_res, hy, sheaf_res_res]⟩)
    (fun p hp => by
      obtain ⟨W, hWU, hpW, y, hy⟩ := shortExact_local_lift (P.exact_succ 1) ⊤ x hx p hp
      exact ⟨W, hWU, hpW, hWU, y, hy⟩)
    (fun h₁ h₂ ⟨a, b, c, d, hab, hcd, heq⟩ => lift2_sup P h₁ h₂ (by
      rw [heq]
      exact exact1_rectOpen P isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _)
        ⟨(a + b) / 2, by linarith, by linarith⟩
        ⟨(c + d) / 2, by linarith, by linarith⟩))
    hlt hlt fun _ _ _ => trivial

/-- `H¹(ℝ² \ ladderSet, ℝ_{ℝ²}) = 0` by Mayer–Vietoris on the U-channel complement. -/
lemma exact1_ladderCompl (P : InjectiveResolution (constantRealSheaf R2)) :
    Exact1 P ⟨ladderSetᶜ, isClosed_ladderSet.isOpen_compl⟩ := by
  let Uleft := rectOpen (Set.Iio 0) Set.univ isOpen_Iio isOpen_univ
  let Utop := rectOpen Set.univ (Set.Ioi 1) isOpen_univ isOpen_Ioi
  let Ubot := rectOpen Set.univ (Set.Iio 0) isOpen_univ isOpen_Iio
  let U₀ : Opens X2 := Uleft ⊔ (Utop ⊔ Ubot)
  have hex₀ : Exact1 P U₀ := by
    have h1 : Exact1 P (Uleft ⊔ Utop) := by
      refine exact1_sup P
        (exact1_rectOpen P isOpen_Iio isOpen_univ (convex_Iio 0) convex_univ ⟨-1, by norm_num⟩
          ⟨0, trivial⟩)
        (exact1_rectOpen P isOpen_univ isOpen_Ioi convex_univ (convex_Ioi 1) ⟨0, trivial⟩
          ⟨2, by norm_num⟩) ?_
      have heq : Uleft ⊓ Utop = rectOpen (Set.Iio 0) (Set.Ioi 1) isOpen_Iio isOpen_Ioi := by
        ext p; exact ⟨fun ⟨⟨hx, _⟩, ⟨_, hy⟩⟩ => ⟨hx, hy⟩,
          fun ⟨hx, hy⟩ => ⟨⟨hx, trivial⟩, ⟨trivial, hy⟩⟩⟩
      rw [heq]; exact rectOpen_isPreconnected isOpen_Iio isOpen_Ioi (convex_Iio 0) (convex_Ioi 1)
    have h2 : Exact1 P ((Uleft ⊔ Utop) ⊔ Ubot) := by
      refine exact1_sup P h1
        (exact1_rectOpen P isOpen_univ isOpen_Iio convex_univ (convex_Iio 0) ⟨0, trivial⟩
          ⟨-1, by norm_num⟩) ?_
      have heq : (Uleft ⊔ Utop) ⊓ Ubot =
          rectOpen (Set.Iio 0) (Set.Iio 0) isOpen_Iio isOpen_Iio := by
        ext p; constructor
        · rintro ⟨⟨hx, _⟩ | ⟨_, hy⟩, ⟨_, hb⟩⟩
          · exact ⟨hx, hb⟩
          · change (1 : ℝ) < p 1 at hy; change p 1 < 0 at hb; linarith
        · exact fun ⟨hx, hb⟩ => ⟨Or.inl ⟨hx, trivial⟩, ⟨trivial, hb⟩⟩
      rw [heq]; exact rectOpen_isPreconnected isOpen_Iio isOpen_Iio (convex_Iio 0) (convex_Iio 0)
    simpa [U₀, sup_assoc] using h2
  let Rhi : ℕ → Opens X2 := fun k =>
    rectOpen (Set.Ioi 0) (Set.Ioo (mHt k) (bHt k)) isOpen_Ioi isOpen_Ioo
  let Rlo : ℕ → Opens X2 := fun k =>
    rectOpen (Set.Ioi (-1)) (Set.Ioo (aHt k) (mHt k)) isOpen_Ioi isOpen_Ioo
  let Rrt : ℕ → Opens X2 := fun k =>
    rectOpen (Set.Ioi ((k : ℝ) + 2)) (Set.Ioo (aHt k) (bHt k)) isOpen_Ioi isOpen_Ioo
  let V : ℕ → Opens X2 := fun k => Rhi k ⊔ (Rlo k ⊔ Rrt k)
  have hexV : ∀ k, Exact1 P (V k) := fun k => by
    have ham := aHt_lt_mHt k
    have hmb := mHt_lt_bHt k
    have hlr : Exact1 P (Rlo k ⊔ Rrt k) := by
      refine exact1_sup P
        (exact1_rectOpen P isOpen_Ioi isOpen_Ioo (convex_Ioi _) (convex_Ioo _ _)
          ⟨0, by norm_num⟩ ⟨(aHt k + mHt k) / 2, by linarith, by linarith⟩)
        (exact1_rectOpen P isOpen_Ioi isOpen_Ioo (convex_Ioi _) (convex_Ioo _ _)
          ⟨(k : ℝ) + 3, show (k : ℝ) + 2 < (k : ℝ) + 3 by linarith⟩ ⟨mHt k, ham, hmb⟩) ?_
      have heq : Rlo k ⊓ Rrt k =
          rectOpen (Set.Ioi ((k : ℝ) + 2)) (Set.Ioo (aHt k) (mHt k)) isOpen_Ioi isOpen_Ioo := by
        ext p; constructor
        · rintro ⟨⟨_, hy1, hy2⟩, ⟨hx, _, _⟩⟩; exact ⟨hx, hy1, hy2⟩
        · rintro ⟨hx, hy1, hy2⟩
          have hx' : (-1 : ℝ) < p 0 := by
            change (k : ℝ) + 2 < p 0 at hx; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact ⟨⟨hx', hy1, hy2⟩, ⟨hx, hy1, hy2.trans hmb⟩⟩
      rw [heq]
      exact rectOpen_isPreconnected isOpen_Ioi isOpen_Ioo (convex_Ioi _) (convex_Ioo _ _)
    refine exact1_sup P
      (exact1_rectOpen P isOpen_Ioi isOpen_Ioo (convex_Ioi _) (convex_Ioo _ _)
        ⟨1, by norm_num⟩ ⟨(mHt k + bHt k) / 2, by linarith, by linarith⟩)
      hlr ?_
    have heq : Rhi k ⊓ (Rlo k ⊔ Rrt k) =
        rectOpen (Set.Ioi ((k : ℝ) + 2)) (Set.Ioo (mHt k) (bHt k)) isOpen_Ioi isOpen_Ioo := by
      ext p; constructor
      · rintro ⟨⟨_, hy1, hy2⟩, ⟨_, _, hyl⟩ | ⟨hx, _, _⟩⟩
        · change mHt k < p 1 at hy1; change p 1 < mHt k at hyl; linarith
        · exact ⟨hx, hy1, hy2⟩
      · rintro ⟨hx, hy1, hy2⟩
        have hx' : (0 : ℝ) < p 0 := by
          change (k : ℝ) + 2 < p 0 at hx; linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨⟨hx', hy1, hy2⟩, Or.inr ⟨hx, ham.trans hy1, hy2⟩⟩
    rw [heq]
    exact rectOpen_isPreconnected isOpen_Ioi isOpen_Ioo (convex_Ioi _) (convex_Ioo _ _)
  have hV_strip : ∀ k p, p ∈ V k → aHt k < p 1 ∧ p 1 < bHt k := by
    intro k p hp
    rcases hp with ⟨_, h1, h2⟩ | (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
    · exact ⟨(aHt_lt_mHt k).trans h1, h2⟩
    · exact ⟨h1, h2.trans (mHt_lt_bHt k)⟩
    · exact ⟨h1, h2⟩
  let W : Opens X2 := ⟨ladderSetᶜ, isClosed_ladderSet.isOpen_compl⟩
  have hU₀ : U₀ ≤ W := by
    intro p hp hA
    have hA_bounds : 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
      rcases hA with ⟨hx, hy⟩ | hU
      · exact ⟨hx, hy.ge, by linarith⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hU
        have hb := cellWall_snd_bounds hk
        exact ⟨cellWall_fst_nonneg hk,
          ((aHt_pos k).trans (aHt_lt_mHt k)).le.trans hb.1,
          hb.2.trans (bHt_le_one k)⟩
    rcases hp with ⟨hx, _⟩ | (⟨_, hy⟩ | ⟨_, hy⟩)
    · change p 0 < 0 at hx; linarith
    · change (1 : ℝ) < p 1 at hy; linarith
    · change p 1 < 0 at hy; linarith
  have hV : ∀ k, V k ≤ W := by
    intro k p hp hA
    have hst := hV_strip k p hp
    rcases hA with ⟨_, hy⟩ | hU
    · linarith [aHt_pos k, hst.1]
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
      by_cases hjk : j = k
      · subst hjk
        rcases hj with (⟨_, hy⟩ | ⟨_, hx2, hy⟩) | ⟨hx0, hym, _⟩
        · linarith [hst.2]
        · rcases hp with ⟨_, h1, _⟩ | (⟨_, _, h2⟩ | ⟨hx, _, _⟩)
          · change mHt j < p 1 at h1; linarith
          · change p 1 < mHt j at h2; linarith
          · change (j : ℝ) + 2 < p 0 at hx; linarith
        · rcases hp with ⟨hx, _, _⟩ | (⟨_, _, h2⟩ | ⟨hx, _, _⟩)
          · change (0 : ℝ) < p 0 at hx; linarith
          · change p 1 < mHt j at h2; linarith
          · change (j : ℝ) + 2 < p 0 at hx; linarith [Nat.cast_nonneg (α := ℝ) j]
      · have hjb := cellWall_snd_bounds hj
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · linarith [bHt_le_aHt_of_lt hlt, (aHt_lt_mHt j).trans_le hjb.1, hst.2]
        · linarith [bHt_le_aHt_of_lt hgt, hjb.2, hst.1]
  have hcov : ∀ p ∈ W, p ∈ U₀ ∨ ∃ k, p ∈ V k := by
    intro p hp
    by_cases hx : p 0 < 0
    · exact Or.inl (Or.inl ⟨hx, trivial⟩)
    by_cases hy0 : p 1 < 0
    · exact Or.inl (Or.inr (Or.inr ⟨trivial, hy0⟩))
    by_cases hy1 : 1 < p 1
    · exact Or.inl (Or.inr (Or.inl ⟨trivial, hy1⟩))
    push Not at hx hy0 hy1
    have hypos : 0 < p 1 := lt_of_le_of_ne hy0 fun h => hp (Or.inl ⟨hx, h.symm⟩)
    have hne_b : ∀ k : ℕ, p 1 ≠ bHt k := fun k h =>
      hp (Or.inr (Set.mem_iUnion.2 ⟨k, Or.inl (Or.inl ⟨hx, h⟩)⟩))
    have hylt1 : p 1 < 1 := lt_of_le_of_ne hy1 (by simpa [bHt] using hne_b 0)
    have hinv_gt1 : 1 < 1 / p 1 := (one_lt_div hypos).2 hylt1
    let n : ℕ := Nat.floor (1 / p 1)
    have hn_ge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2
      (Nat.floor_pos.2 hinv_gt1.le).ne'
    let k : ℕ := n - 1
    have hnk : n = k + 1 := (Nat.sub_add_cancel hn_ge1).symm
    have hfl_le : (k : ℝ) + 1 ≤ 1 / p 1 := by
      have hf0 : (n : ℝ) ≤ 1 / p 1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / p 1)
      rw [hnk] at hf0; push_cast at hf0; linarith
    have hfl_lt : 1 / p 1 < (k : ℝ) + 2 := by
      have := Nat.lt_floor_add_one (1 / p 1)
      have hcast : ((n : ℝ) + 1) = (k : ℝ) + 2 := by rw [hnk]; push_cast; ring
      rwa [← hcast]
    have hpb : p 1 < bHt k := by
      have hle : p 1 ≤ bHt k := by
        unfold bHt
        rw [le_div_iff₀ (by positivity)]
        exact (le_div_iff₀ hypos).1 hfl_le |> fun h => by linarith
      exact lt_of_le_of_ne hle (hne_b k)
    have hpa : aHt k < p 1 := by
      unfold aHt
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hypos).1 hfl_lt
      linarith
    right; refine ⟨k, ?_⟩
    rcases lt_trichotomy (p 1) (mHt k) with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨show (-1 : ℝ) < p 0 by linarith, hpa, hlt⟩)
    · have hxgt : (k : ℝ) + 2 < p 0 := lt_of_not_ge fun hle =>
        hp (Or.inr (Set.mem_iUnion.2 ⟨k, Or.inl (Or.inr ⟨hx, hle, heq⟩)⟩))
      exact Or.inr (Or.inr ⟨hxgt, hpa, hpb⟩)
    · have hxpos : 0 < p 0 := lt_of_le_of_ne hx fun h =>
        hp (Or.inr (Set.mem_iUnion.2 ⟨k, Or.inr ⟨h.symm, hgt.le, hpb.le⟩⟩))
      exact Or.inl ⟨show (0 : ℝ) < p 0 from hxpos, hgt, hpb⟩
  have hdisj : ∀ j k, j ≠ k → ∀ p, ¬ (p ∈ V j ∧ p ∈ V k) := fun j k hjk p ⟨hj, hk⟩ =>
    strip_disjoint hjk (hV_strip j p hj).1 (hV_strip j p hj).2
      (hV_strip k p hk).1 (hV_strip k p hk).2
  have hconn : ∀ k, IsPreconnected ((U₀ ⊓ V k : Opens X2) : Set R2) := fun k => by
    have heq : U₀ ⊓ V k =
        rectOpen (Set.Ioo (-1) 0) (Set.Ioo (aHt k) (mHt k)) isOpen_Ioo isOpen_Ioo := by
      ext p; constructor
      · rintro ⟨hu, hv⟩
        have hst := hV_strip k p hv
        have hxlt : p 0 < 0 := by
          rcases hu with ⟨hx, _⟩ | (⟨_, hy⟩ | ⟨_, hy⟩)
          · exact hx
          · change (1 : ℝ) < p 1 at hy; linarith [hst.2, bHt_le_one k]
          · change p 1 < 0 at hy; linarith [hst.1, aHt_pos k]
        rcases hv with ⟨hx, _, _⟩ | (⟨hx, hy1, hy2⟩ | ⟨hx, _, _⟩)
        · change (0 : ℝ) < p 0 at hx; linarith
        · exact ⟨⟨hx, hxlt⟩, ⟨hy1, hy2⟩⟩
        · change (k : ℝ) + 2 < p 0 at hx; linarith [Nat.cast_nonneg (α := ℝ) k]
      · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        exact ⟨Or.inl ⟨hx2, trivial⟩, Or.inr (Or.inl ⟨hx1, hy1, hy2⟩)⟩
    rw [heq]
    exact rectOpen_isPreconnected isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _)
  exact exact1_sup_disjoint P W U₀ V hU₀ hV hcov hdisj hex₀ hexV hconn

/-- `(R² Γ_{ladderSet})(ℝ_{ℝ²})` is zero, hence a `Subsingleton`. -/
theorem subsingleton_rightDerived2 :
    Subsingleton (((sectionsSupportedFunctor R2 ladderSet isClosed_ladderSet).rightDerived 2).obj
      (constantRealSheaf R2)) := by
  let F := sectionsSupportedFunctor R2 ladderSet isClosed_ladderSet
  let P : InjectiveResolution (constantRealSheaf R2) := InjectiveResolution.of _
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let W : Opens X2 := ⟨ladderSetᶜ, isClosed_ladderSet.isOpen_compl⟩
  let r : op (⊤ : Opens X2) ⟶ op W := (homOfLE le_top).op
  have hex_sc : (K.sc' 1 2 3).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx_d : ((P.cocomplex.d 2 3).hom.app (op ⊤)).hom x.1 = 0 :=
      congrArg Subtype.val hx
    obtain ⟨z, hz⟩ := exact2_top P x.1 hx_d
    have hzr : ((P.cocomplex.d 1 2).hom.app (op W)).hom
        (((P.cocomplex.X 1).obj.map r).hom z) = 0 := by
      have h1 := sheaf_hom_res (P.cocomplex.d 1 2) (le_top : W ≤ ⊤) z
      rw [hz] at h1
      exact h1.trans x.2
    obtain ⟨w, hw⟩ := exact1_ladderCompl P _ hzr
    obtain ⟨w', hw'⟩ := injective_flasque (P.cocomplex.X 0) (P.injective 0) (le_top : W ≤ ⊤) w
    let y : (P.cocomplex.X 1).obj.obj (op ⊤) :=
      z - ((P.cocomplex.d 0 1).hom.app (op ⊤)).hom w'
    have hy_ker : ((P.cocomplex.X 1).obj.map r).hom y = 0 := by
      have h1 : ((P.cocomplex.X 1).obj.map r).hom (((P.cocomplex.d 0 1).hom.app (op ⊤)).hom w') =
          ((P.cocomplex.X 1).obj.map r).hom z :=
        (sheaf_hom_res (P.cocomplex.d 0 1) (le_top : W ≤ ⊤) w').symm.trans
          ((congrArg _ hw').trans hw)
      exact (LinearMap.map_sub _ _ _).trans ((congrArg₂ (· - ·) rfl h1).trans (sub_self _))
    refine ⟨(⟨y, hy_ker⟩ : K.X 1), Subtype.ext ?_⟩
    exact (LinearMap.map_sub _ _ _).trans
      ((congrArg₂ (· - ·) hz (d01_d12_apply P ⊤ w')).trans (sub_zero _))
  have hex2 : K.ExactAt 2 :=
    (K.exactAt_iff' 1 2 3 (by simp) (by simp)).2
      hex_sc
  have hzeroK : IsZero (K.homology 2) :=
    (K.exactAt_iff_isZero_homology 2).1 hex2
  have hzeroR : IsZero ((F.rightDerived 2).obj (constantRealSheaf R2)) :=
    IsZero.of_iso hzeroK (P.isoRightDerivedObj F 2)
  refine ⟨fun a b => ?_⟩
  let la : ModuleCat.of ℝ ℝ ⟶ (F.rightDerived 2).obj (constantRealSheaf R2) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ a)
  let lb : ModuleCat.of ℝ ℝ ⟶ (F.rightDerived 2).obj (constantRealSheaf R2) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ b)
  have hlab : la = lb := hzeroR.eq_of_tgt la lb
  have h1 : la.hom (1 : ℝ) = lb.hom (1 : ℝ) := modHom_congr hlab (1 : ℝ)
  change (1 : ℝ) • a = (1 : ℝ) • b at h1
  exact (one_smul ℝ a).symm.trans (h1.trans (one_smul ℝ b))

end DerivedVanishing

end Mo285374Proof

/-- Disproof of MathOverflow 285374: on `X = ℝ²` with `A = ladderSet` and `i = 2`,
`H²(Γ_A(ℝ², Ω^{•,-∞}_{ℝ²}))` is nontrivial whereas `(R² Γ_A)(ℝ_{ℝ²}) = 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285374.main) := by
  intro h
  obtain ⟨e⟩ := h 2 Mo285374Proof.R2 Mo285374Proof.ladderSet Mo285374Proof.isClosed_ladderSet 2
  obtain ⟨a, b, hab⟩ := Mo285374Proof.nontrivial_distDeRhamH2
  have : Subsingleton (((OMA.S_mo_285374.sectionsSupportedFunctor Mo285374Proof.R2
      Mo285374Proof.ladderSet Mo285374Proof.isClosed_ladderSet).rightDerived 2).obj
      (OMA.S_mo_285374.constantRealSheaf Mo285374Proof.R2)) :=
    Mo285374Proof.subsingleton_rightDerived2
  exact hab (e.injective (Subsingleton.elim (e a) (e b)))
