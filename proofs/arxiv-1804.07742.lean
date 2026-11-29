import OMAStatements.S_arxiv_1804_07742
import Mathlib

namespace OMA.Proof_arxiv_1804_07742

open MeasureTheory BigOperators

private noncomputable def cb : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def pl : ContDiffBump (0 : ℝ) where
  rIn := 1 / 3
  rOut := 2 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def rawBump (x : ℝ) : ℝ :=
  cb x * Real.exp (-(x ^ 2))

private lemma rawBump_smooth : ContDiff ℝ (⊤ : ℕ∞) rawBump := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => cb x) := cb.contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-(x ^ 2))) :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).neg)
  exact h1.mul h2

private lemma rawBump_nonneg (x : ℝ) : 0 ≤ rawBump x :=
  mul_nonneg cb.nonneg (Real.exp_pos _).le

private lemma rawBump_zero : rawBump 0 = 1 := by
  unfold rawBump
  have hcb : cb 0 = 1 := cb.one_of_mem_closedBall (by simp [cb])
  simp [hcb]

private lemma rawBump_le_one (x : ℝ) : rawBump x ≤ 1 := by
  unfold rawBump
  have h0 : 0 ≤ cb x := cb.nonneg
  have h1 : cb x ≤ 1 := cb.le_one
  have h2 : Real.exp (-(x ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [Real.exp_pos (-(x ^ 2))]

private lemma rawBump_lt_one {x : ℝ} (hx : x ≠ 0) : rawBump x < 1 := by
  unfold rawBump
  have h0 : 0 ≤ cb x := cb.nonneg
  have h1 : cb x ≤ 1 := cb.le_one
  have h2 : Real.exp (-(x ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    linarith
  nlinarith [Real.exp_pos (-(x ^ 2))]

private lemma rawBump_zero_of_le_abs {x : ℝ} (hx : (1 : ℝ) / 4 ≤ |x|) : rawBump x = 0 := by
  unfold rawBump
  have hcb : cb x = 0 := cb.zero_of_le_dist (by simpa [cb, Real.dist_eq] using hx)
  simp [hcb]

private lemma rawBump_hasCompactSupport : HasCompactSupport rawBump :=
  cb.hasCompactSupport.mul_right

private lemma rawBump_integrable : Integrable rawBump :=
  rawBump_smooth.continuous.integrable_of_hasCompactSupport rawBump_hasCompactSupport

private noncomputable def Zb : ℝ := ∫ x, rawBump x

private lemma Zb_pos : 0 < Zb :=
  rawBump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    rawBump_hasCompactSupport rawBump_nonneg (by rw [rawBump_zero]; norm_num)

private noncomputable def bStd (x : ℝ) : ℝ := rawBump x / Zb

private noncomputable def center (i : ℕ) : ℝ := 2 * (i : ℝ) + 5 / 2

private lemma center_ge (i : ℕ) : (5 : ℝ) / 2 ≤ center i := by
  unfold center
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

private lemma abs_center_sub_center {i j : ℕ} (hij : i ≠ j) :
    (2 : ℝ) ≤ |center i - center j| := by
  unfold center
  have hdiff : center i - center j = 2 * ((i : ℝ) - (j : ℝ)) := by unfold center; ring
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

private noncomputable def bFunc (i : ℕ) (y : ℝ) : ℝ := bStd (y - center i)

private noncomputable def Mpeak : ℝ := 1 / Zb

private lemma Mpeak_pos : 0 < Mpeak := div_pos zero_lt_one Zb_pos

private lemma bFunc_smooth (i : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bFunc i) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => y - center i) := contDiff_id.sub contDiff_const
  exact (rawBump_smooth.comp hsub).div_const Zb

private lemma bFunc_nonneg (i : ℕ) (y : ℝ) : 0 ≤ bFunc i y :=
  div_nonneg (rawBump_nonneg _) Zb_pos.le

private lemma bFunc_at_center (i : ℕ) : bFunc i (center i) = Mpeak := by
  simp [bFunc, bStd, Mpeak, rawBump_zero]

private lemma bFunc_le (i : ℕ) (y : ℝ) : bFunc i y ≤ Mpeak := by
  unfold bFunc bStd Mpeak
  exact div_le_div_of_nonneg_right (rawBump_le_one _) Zb_pos.le

private lemma bFunc_lt {i : ℕ} {y : ℝ} (hy : y ≠ center i) : bFunc i y < Mpeak := by
  unfold bFunc bStd Mpeak
  exact div_lt_div_of_pos_right (rawBump_lt_one (sub_ne_zero.mpr hy)) Zb_pos

private lemma bFunc_zero_of_le_abs {i : ℕ} {y : ℝ} (hy : (1 : ℝ) / 4 ≤ |y - center i|) :
    bFunc i y = 0 := by
  simp [bFunc, bStd, rawBump_zero_of_le_abs hy]

private lemma bFunc_integrable (i : ℕ) : Integrable (bFunc i) := by
  have h1 : Integrable (fun y : ℝ => rawBump (y - center i)) :=
    rawBump_integrable.comp_sub_right (center i)
  exact h1.div_const Zb

private lemma bFunc_integral (i : ℕ) : ∫ y, bFunc i y = 1 := by
  unfold bFunc bStd
  rw [integral_div, integral_sub_right_eq_self rawBump (center i)]
  exact div_self Zb_pos.ne'

private noncomputable def bDensity (i : ℕ) : OMA.S_arxiv_1804_07742.Density where
  pdf := bFunc i
  mode := center i
  smooth := bFunc_smooth i
  nonnegative := bFunc_nonneg i
  bounded := ⟨Mpeak, bFunc_le i⟩
  mass := bFunc_integral i
  unique_peak := fun y hy => by rw [bFunc_at_center]; exact bFunc_lt hy

private noncomputable def weight (k : ℕ) (i : Fin (k + 2)) : ℝ :=
  1 - ((i : ℝ) + 1) / (10 * ((k : ℝ) + 3))

private lemma weight_gt (k : ℕ) (i : Fin (k + 2)) : (9 : ℝ) / 10 < weight k i := by
  unfold weight
  have hk : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hi : (i : ℝ) + 1 < (k : ℝ) + 3 := by
    have : (i : ℕ) < k + 2 := i.isLt
    have hcast : (i : ℝ) < (k : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hfrac : ((i : ℝ) + 1) / (10 * ((k : ℝ) + 3)) < 1 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma weight_lt_one (k : ℕ) (i : Fin (k + 2)) : weight k i < 1 := by
  unfold weight
  have hpos : (0 : ℝ) < ((i : ℝ) + 1) / (10 * ((k : ℝ) + 3)) := by positivity
  linarith

private lemma weight_injective (k : ℕ) : Function.Injective (weight k) := by
  intro i j hij
  unfold weight at hij
  have hk : (10 * ((k : ℝ) + 3)) ≠ 0 := by positivity
  have h1 : ((i : ℝ) + 1) / (10 * ((k : ℝ) + 3)) = ((j : ℝ) + 1) / (10 * ((k : ℝ) + 3)) := by
    linarith
  have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := (div_left_inj' hk).mp h1
  have h3 : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast h3)

private noncomputable def P0Raw (k : ℕ) (y : ℝ) : ℝ :=
  (11 / 10 : ℝ) * rawBump y + ∑ i : Fin (k + 2), weight k i * pl (y - center i)

private lemma P0Raw_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (P0Raw k) := by
  unfold P0Raw
  apply ContDiff.add
  · exact contDiff_const.mul rawBump_smooth
  · apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (pl.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma P0Raw_nonneg (k : ℕ) (y : ℝ) : 0 ≤ P0Raw k y := by
  unfold P0Raw
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (rawBump_nonneg y)
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by linarith [weight_gt k i]) pl.nonneg

private lemma pl_zero_of_le_abs {x : ℝ} (hx : (2 : ℝ) / 3 ≤ |x|) : pl x = 0 :=
  pl.zero_of_le_dist (by simpa [pl, Real.dist_eq] using hx)

private lemma pl_one_of_abs_le {x : ℝ} (hx : |x| ≤ (1 : ℝ) / 3) : pl x = 1 :=
  pl.one_of_mem_closedBall (by simpa [pl, Real.dist_eq] using hx)

private lemma P0Raw_zero (k : ℕ) : P0Raw k 0 = 11 / 10 := by
  unfold P0Raw
  have hsum : ∑ i : Fin (k + 2), weight k i * pl (0 - center i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hge : (2 : ℝ) / 3 ≤ |0 - center i| := by
      have hc := center_ge (i : ℕ)
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    rw [pl_zero_of_le_abs hge, mul_zero]
  rw [rawBump_zero, hsum]
  ring

private lemma P0Raw_lt_zero (k : ℕ) {y : ℝ} (hy : y ≠ 0) : P0Raw k y < 11 / 10 := by
  by_cases hy0 : |y| < 1 / 4
  · have hsum : ∑ i : Fin (k + 2), weight k i * pl (y - center i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hge : (2 : ℝ) / 3 ≤ |y - center i| := by
        have hc := center_ge (i : ℕ)
        have habs := abs_lt.mp hy0
        rw [abs_of_neg (by linarith)]
        linarith
      rw [pl_zero_of_le_abs hge, mul_zero]
    unfold P0Raw
    rw [hsum, add_zero]
    have hlt := rawBump_lt_one hy
    linarith
  · push Not at hy0
    have hrb : rawBump y = 0 := rawBump_zero_of_le_abs hy0
    unfold P0Raw
    rw [hrb, mul_zero, zero_add]
    by_cases hex : ∃ i : Fin (k + 2), |y - center i| < 2 / 3
    · rcases hex with ⟨i, hi⟩
      have hsum : ∑ j : Fin (k + 2), weight k j * pl (y - center j) =
          weight k i * pl (y - center i) := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          have hsep : (2 : ℝ) ≤ |center j - center i| :=
            abs_center_sub_center (fun h => hji (Fin.ext h))
          have htri : |center j - center i| ≤ |y - center i| + |y - center j| := by
            have hsub : center j - center i = (y - center i) - (y - center j) := by ring
            rw [hsub]
            exact abs_sub _ _
          have hge : (2 : ℝ) / 3 ≤ |y - center j| := by linarith
          rw [pl_zero_of_le_abs hge, mul_zero]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      rw [hsum]
      have hw : weight k i < 1 := weight_lt_one k i
      have hpl : pl (y - center i) ≤ 1 := pl.le_one
      have hw0 : 0 ≤ weight k i := by linarith [weight_gt k i]
      nlinarith
    · push Not at hex
      have hsum : ∑ j : Fin (k + 2), weight k j * pl (y - center j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [pl_zero_of_le_abs (hex j), mul_zero]
      rw [hsum]
      norm_num

private lemma P0Raw_le (k : ℕ) (y : ℝ) : P0Raw k y ≤ 11 / 10 := by
  by_cases hy : y = 0
  · rw [hy, P0Raw_zero]
  · exact (P0Raw_lt_zero k hy).le

private lemma P0Raw_on_plateau (k : ℕ) (i : Fin (k + 2)) {y : ℝ}
    (hy : |y - center i| ≤ 1 / 3) : P0Raw k y = weight k i := by
  unfold P0Raw
  have hc := center_ge (i : ℕ)
  have habs := abs_le.mp hy
  have hy0 : (1 : ℝ) / 4 ≤ |y| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hrb : rawBump y = 0 := rawBump_zero_of_le_abs hy0
  rw [hrb, mul_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [pl_one_of_abs_le hy, mul_one]
  · intro j _ hji
    have hsep : (2 : ℝ) ≤ |center j - center i| :=
      abs_center_sub_center (fun h => hji (Fin.ext h))
    have htri : |center j - center i| ≤ |y - center i| + |y - center j| := by
      have hsub : center j - center i = (y - center i) - (y - center j) := by ring
      rw [hsub]
      exact abs_sub _ _
    have hge : (2 : ℝ) / 3 ≤ |y - center j| := by linarith
    simp [pl_zero_of_le_abs hge]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

private lemma P0Raw_hasCompactSupport (k : ℕ) : HasCompactSupport (P0Raw k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2 * (k : ℝ) + 10)) ?_
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy
  by_contra hnot
  apply hy
  have hout : y < -1 ∨ 2 * (k : ℝ) + 10 < y := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    exact hnot
  have hy0 : (1 : ℝ) / 4 ≤ |y| := by
    rcases hout with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [abs_of_nonneg (by linarith)]; linarith
  have hpl0 : ∀ i : Fin (k + 2), pl (y - center i) = 0 := by
    intro i
    apply pl_zero_of_le_abs
    have hi_le : (i : ℝ) ≤ (k : ℝ) + 1 := by
      have : (i : ℕ) ≤ k + 1 := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast this
    have hc : center (i : ℕ) = 2 * (i : ℝ) + 5 / 2 := rfl
    rcases hout with hlt | hgt
    · rw [abs_of_neg (by linarith [center_ge (i : ℕ)])]; linarith [center_ge (i : ℕ)]
    · rw [abs_of_nonneg (by linarith)]; linarith
  unfold P0Raw
  rw [rawBump_zero_of_le_abs hy0, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  rw [hpl0 i, mul_zero]

private lemma P0Raw_integrable (k : ℕ) : Integrable (P0Raw k) :=
  (P0Raw_smooth k).continuous.integrable_of_hasCompactSupport (P0Raw_hasCompactSupport k)

private noncomputable def Z0 (k : ℕ) : ℝ := ∫ y, P0Raw k y

private lemma Z0_pos (k : ℕ) : 0 < Z0 k :=
  (P0Raw_smooth k).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (P0Raw_hasCompactSupport k) (P0Raw_nonneg k) (by rw [P0Raw_zero]; norm_num)

private noncomputable def P0 (k : ℕ) : OMA.S_arxiv_1804_07742.Density where
  pdf := fun y => P0Raw k y / Z0 k
  mode := 0
  smooth := (P0Raw_smooth k).div_const (Z0 k)
  nonnegative := fun y => div_nonneg (P0Raw_nonneg k y) (Z0_pos k).le
  bounded := ⟨(11 / 10 : ℝ) / Z0 k, fun y => div_le_div_of_nonneg_right (P0Raw_le k y) (Z0_pos k).le⟩
  mass := by
    rw [integral_div]
    exact div_self (Z0_pos k).ne'
  unique_peak := fun y hy => by
    rw [P0Raw_zero]
    exact div_lt_div_of_pos_right (P0Raw_lt_zero k hy) (Z0_pos k)

private lemma exists_normalized_kernel_vec (k : ℕ) (a : Fin (k + 2) → Fin k → ℝ) :
    ∃ (d : Fin (k + 2) → ℝ) (i0 : Fin (k + 2)),
      d i0 = 1 ∧
      (∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧
      (∑ i, d i = 0) ∧
      (∀ j, ∑ i, d i * a i j = 0) := by
  let L : (Fin (k + 2) → ℝ) →ₗ[ℝ] (ℝ × (Fin k → ℝ)) :=
    { toFun := fun c => (∑ i, c i, fun j => ∑ i, c i * a i j)
      map_add' := fun c1 c2 => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin (k + 2) → ℝ) = k + 2 := Module.finrank_fin_fun ℝ
  have hcod : Module.finrank ℝ (ℝ × (Fin k → ℝ)) = 1 + k := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ 1 + k := by
    rw [← hcod]
    exact Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot with ⟨c, hc_mem, hc_ne⟩
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
  have hc_sum : ∑ i, c i = 0 := congrArg Prod.fst hLc
  have hc_orth : ∀ j, ∑ i, c i * a i j = 0 := fun j => congrFun (congrArg Prod.snd hLc) j
  rcases Finset.exists_max_image Finset.univ (fun i : Fin (k + 2) => |c i|) Finset.univ_nonempty
    with ⟨i0, _, hi0_max⟩
  have hci0_ne : c i0 ≠ 0 := by
    intro h0
    apply hc_ne
    funext i
    have hle : |c i| ≤ 0 := by simpa [h0] using hi0_max i (Finset.mem_univ i)
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  let d : Fin (k + 2) → ℝ := fun i => c i / c i0
  refine ⟨d, i0, div_self hci0_ne, ?_, ?_, ?_⟩
  · intro i
    have habs : |d i| ≤ 1 := by
      dsimp only [d]
      rw [abs_div, div_le_one (abs_pos.mpr hci0_ne)]
      exact hi0_max i (Finset.mem_univ i)
    exact abs_le.mp habs
  · dsimp only [d]
    rw [← Finset.sum_div, hc_sum, zero_div]
  · intro j
    dsimp only [d]
    have hrew : ∑ i, c i / c i0 * a i j = (∑ i, c i * a i j) / c i0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrew, hc_orth j, zero_div]

private lemma exists_distinct_affine_point (k : ℕ) (B d : Fin (k + 2) → ℝ)
    (hB : Function.Injective B) (M : ℝ) {lo hi : ℝ} (hlo : lo < hi) :
    ∃ t ∈ Set.Ioo lo hi, ∀ i j : Fin (k + 2), i ≠ j →
      B i + t * d i * M ≠ B j + t * d j * M := by
  let badPair : Fin (k + 2) × Fin (k + 2) → Set ℝ := fun p =>
    if p.1 = p.2 then ∅ else {t : ℝ | B p.1 + t * d p.1 * M = B p.2 + t * d p.2 * M}
  have hbadPair_fin : ∀ p, (badPair p).Finite := by
    intro p
    dsimp only [badPair]
    split_ifs with hp
    · exact Set.finite_empty
    · refine Set.Subsingleton.finite ?_
      intro t1 ht1 t2 ht2
      simp only [Set.mem_ofPred_eq] at ht1 ht2
      have hBne : B p.1 ≠ B p.2 := fun h => hp (hB h)
      have hdiff : (t1 - t2) * ((d p.1 - d p.2) * M) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with ht | hslope
      · linarith
      · exfalso
        have h1 : t1 * d p.1 * M - t1 * d p.2 * M = t1 * ((d p.1 - d p.2) * M) := by ring
        rw [hslope, mul_zero] at h1
        exact hBne (by linarith)
  let bad : Set ℝ := ⋃ p : Fin (k + 2) × Fin (k + 2), badPair p
  have hbad_fin : bad.Finite := Set.finite_iUnion hbadPair_fin
  have hdiff_inf : (Set.Ioo lo hi \ bad).Infinite := (Set.Ioo_infinite hlo).sdiff hbad_fin
  rcases hdiff_inf.nonempty with ⟨t, ht_Ioo, ht_not_bad⟩
  refine ⟨t, ht_Ioo, ?_⟩
  intro i j hij heq
  apply ht_not_bad
  refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
  dsimp only [badPair]
  rw [if_neg hij]
  exact heq

private theorem main_proof : type_of% @OMA.S_arxiv_1804_07742.main := by
  intro k
  rintro ⟨report, link, V, hLink, hInt, hRep⟩
  let P := P0 k
  let r0 := report P
  have hP0_orth : ∀ j, (∫ y, P.pdf y * V r0 y j) = 0 := (hRep P r0).mp rfl
  let a : Fin (k + 2) → Fin k → ℝ := fun i j => ∫ y, bFunc (i : ℕ) y * V r0 y j
  rcases exists_normalized_kernel_vec k a with ⟨d, i0, hdi0, hd_bound, hd_sum, hd_orth⟩
  let A : ℝ := (11 / 10 : ℝ) / Z0 k
  let B : Fin (k + 2) → ℝ := fun i => weight k i / Z0 k
  have hB_inj : Function.Injective B := by
    intro i j hij
    have hZ : Z0 k ≠ 0 := (Z0_pos k).ne'
    exact weight_injective k ((div_left_inj' hZ).mp hij)
  let lo : ℝ := (A - B i0) / Mpeak
  let hi : ℝ := ((9 / 10 : ℝ) / Z0 k) / Mpeak
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi, A, B]
    apply div_lt_div_of_pos_right _ Mpeak_pos
    have hwi0 : (9 : ℝ) / 10 < weight k i0 := weight_gt k i0
    have hZ : 0 < Z0 k := Z0_pos k
    have hsub : ((11 / 10 : ℝ) - weight k i0) / Z0 k < (9 / 10 : ℝ) / Z0 k :=
      div_lt_div_of_pos_right (by linarith) hZ
    linarith [sub_div (11 / 10 : ℝ) (weight k i0) (Z0 k)]
  have hlo_pos : 0 < lo := by
    dsimp only [lo, A, B]
    apply div_pos _ Mpeak_pos
    have hwi0 : weight k i0 < 1 := weight_lt_one k i0
    have hZ : 0 < Z0 k := Z0_pos k
    have hnum : 0 < (11 / 10 : ℝ) - weight k i0 := by linarith
    have hdiv : 0 < ((11 / 10 : ℝ) - weight k i0) / Z0 k := div_pos hnum hZ
    linarith [sub_div (11 / 10 : ℝ) (weight k i0) (Z0 k)]
  rcases exists_distinct_affine_point k B d hB_inj Mpeak hlo_lt_hi with ⟨t, ht_Ioo, ht_dist⟩
  have ht_pos : 0 < t := lt_trans hlo_pos ht_Ioo.1
  have ht_lo : A < B i0 + t * Mpeak := by
    have h1 : (A - B i0) / Mpeak < t := ht_Ioo.1
    have h2 : A - B i0 < t * Mpeak := (div_lt_iff₀ Mpeak_pos).mp h1
    linarith
  have ht_hi : ∀ i : Fin (k + 2), t * Mpeak < B i := by
    intro i
    have h1 : t < ((9 / 10 : ℝ) / Z0 k) / Mpeak := ht_Ioo.2
    have h2 : t * Mpeak < (9 / 10 : ℝ) / Z0 k := (lt_div_iff₀ Mpeak_pos).mp h1
    have h3 : (9 / 10 : ℝ) / Z0 k < B i :=
      div_lt_div_of_pos_right (weight_gt k i) (Z0_pos k)
    linarith
  let Lval : Fin (k + 2) → ℝ := fun i => B i + t * d i * Mpeak
  rcases Finset.exists_max_image Finset.univ Lval Finset.univ_nonempty with ⟨iStar, _, hiStar_max⟩
  have hLstar_gt_A : A < Lval iStar := by
    have h1 : Lval i0 ≤ Lval iStar := hiStar_max i0 (Finset.mem_univ i0)
    have h2 : Lval i0 = B i0 + t * Mpeak := by simp [Lval, hdi0]
    linarith
  have hd_star_pos : 0 < d iStar := by
    by_contra hle
    push Not at hle
    have hBi_lt_A : B iStar < A := by
      dsimp only [A, B]
      exact div_lt_div_of_pos_right (by linarith [weight_lt_one k iStar]) (Z0_pos k)
    have hterm : t * d iStar * Mpeak ≤ 0 := by
      have : t * d iStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
      exact mul_nonpos_of_nonpos_of_nonneg this Mpeak_pos.le
    dsimp only [Lval] at hLstar_gt_A
    linarith
  let ptPdf : ℝ → ℝ := fun y => P.pdf y + t * ∑ i : Fin (k + 2), d i * bFunc (i : ℕ) y
  have hptPdf_at_center : ∀ i : Fin (k + 2), ptPdf (center (i : ℕ)) = Lval i := by
    intro i
    dsimp only [ptPdf, Lval, P, P0, B]
    have hP0_val : P0Raw k (center (i : ℕ)) = weight k i :=
      P0Raw_on_plateau k i (by simp)
    have hsum : ∑ j : Fin (k + 2), d j * bFunc (j : ℕ) (center (i : ℕ)) = d i * Mpeak := by
      rw [Finset.sum_eq_single i]
      · rw [bFunc_at_center]
      · intro j _ hji
        have hsep : (2 : ℝ) ≤ |center (i : ℕ) - center (j : ℕ)| :=
          abs_center_sub_center (fun h => hji (Fin.ext h.symm))
        have hbz : bFunc (j : ℕ) (center (i : ℕ)) = 0 :=
          bFunc_zero_of_le_abs (by linarith)
        simp [hbz]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hP0_val, hsum]
    ring
  have hptPdf_on_ball : ∀ (i : Fin (k + 2)) {y : ℝ}, |y - center (i : ℕ)| < 1 / 4 →
      ptPdf y = B i + t * d i * bFunc (i : ℕ) y := by
    intro i y hy
    dsimp only [ptPdf, P, P0, B]
    have hP0_val : P0Raw k y = weight k i := P0Raw_on_plateau k i (by linarith)
    have hsum : ∑ j : Fin (k + 2), d j * bFunc (j : ℕ) y = d i * bFunc (i : ℕ) y := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        have hsep : (2 : ℝ) ≤ |center (j : ℕ) - center (i : ℕ)| :=
          abs_center_sub_center (fun h => hji (Fin.ext h))
        have htri : |center (j : ℕ) - center (i : ℕ)| ≤
            |y - center (i : ℕ)| + |y - center (j : ℕ)| := by
          have hsub : center (j : ℕ) - center (i : ℕ) =
              (y - center (i : ℕ)) - (y - center (j : ℕ)) := by ring
          rw [hsub]
          exact abs_sub _ _
        have hbz : bFunc (j : ℕ) y = 0 := bFunc_zero_of_le_abs (by linarith)
        simp [hbz]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hP0_val, hsum]
    ring
  have hptPdf_outside : ∀ {y : ℝ}, (∀ i : Fin (k + 2), (1 : ℝ) / 4 ≤ |y - center (i : ℕ)|) →
      ptPdf y = P.pdf y := by
    intro y hy
    dsimp only [ptPdf]
    have hsum : ∑ i : Fin (k + 2), d i * bFunc (i : ℕ) y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [bFunc_zero_of_le_abs (hy i)]
    rw [hsum, mul_zero, add_zero]
  have hptPdf_nonneg : ∀ y, 0 ≤ ptPdf y := by
    intro y
    by_cases hex : ∃ i : Fin (k + 2), |y - center (i : ℕ)| < 1 / 4
    · rcases hex with ⟨i, hi⟩
      rw [hptPdf_on_ball i hi]
      have h1 : -1 ≤ d i := (hd_bound i).1
      have h2 : 0 ≤ bFunc (i : ℕ) y := bFunc_nonneg _ y
      have h3 : bFunc (i : ℕ) y ≤ Mpeak := bFunc_le _ y
      have h4 : -(t * Mpeak) ≤ t * d i * bFunc (i : ℕ) y := by
        have htd : -t ≤ t * d i := by nlinarith
        have htb : -t * bFunc (i : ℕ) y ≤ t * d i * bFunc (i : ℕ) y :=
          mul_le_mul_of_nonneg_right htd h2
        nlinarith
      linarith [ht_hi i]
    · push Not at hex
      rw [hptPdf_outside hex]
      exact P.nonnegative y
  have hptPdf_smooth : ContDiff ℝ (⊤ : ℕ∞) ptPdf := by
    dsimp only [ptPdf]
    apply P.smooth.add
    apply contDiff_const.mul
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (bFunc_smooth (i : ℕ))
  have hptPdf_bounded : ∃ C, ∀ y, ptPdf y ≤ C := by
    refine ⟨A + t * ∑ i : Fin (k + 2), |d i| * Mpeak, fun y => ?_⟩
    dsimp only [ptPdf]
    have hP_le : P.pdf y ≤ A := div_le_div_of_nonneg_right (P0Raw_le k y) (Z0_pos k).le
    have hsum_le : ∑ i : Fin (k + 2), d i * bFunc (i : ℕ) y ≤
        ∑ i : Fin (k + 2), |d i| * Mpeak := by
      apply Finset.sum_le_sum
      intro i _
      have h1 : d i ≤ |d i| := le_abs_self _
      have h2 : bFunc (i : ℕ) y ≤ Mpeak := bFunc_le _ y
      have h3 : 0 ≤ bFunc (i : ℕ) y := bFunc_nonneg _ y
      nlinarith [abs_nonneg (d i)]
    nlinarith
  have hptPdf_mass : ∫ y, ptPdf y = 1 := by
    dsimp only [ptPdf]
    have hP_int : Integrable P.pdf := (P0Raw_integrable k).div_const (Z0 k)
    have hEach : ∀ i ∈ (Finset.univ : Finset (Fin (k + 2))),
        Integrable (fun y => d i * bFunc (i : ℕ) y) :=
      fun i _ => (bFunc_integrable (i : ℕ)).const_mul (d i)
    have hsum_int : Integrable (fun y => t * ∑ i : Fin (k + 2), d i * bFunc (i : ℕ) y) :=
      (integrable_finsetSum (Finset.univ : Finset (Fin (k + 2))) hEach).const_mul t
    rw [integral_add hP_int hsum_int, P.mass, integral_const_mul]
    rw [integral_finsetSum (Finset.univ : Finset (Fin (k + 2))) hEach]
    have hterms : ∑ i : Fin (k + 2), ∫ y, d i * bFunc (i : ℕ) y = 0 := by
      calc ∑ i : Fin (k + 2), ∫ y, d i * bFunc (i : ℕ) y
          = ∑ i : Fin (k + 2), d i * ∫ y, bFunc (i : ℕ) y := by
              refine Finset.sum_congr rfl fun i _ => integral_const_mul (d i) _
        _ = ∑ i : Fin (k + 2), d i := by
              refine Finset.sum_congr rfl fun i _ => by rw [bFunc_integral, mul_one]
        _ = 0 := hd_sum
    rw [hterms, mul_zero, add_zero]
  have hptPdf_peak : ∀ y, y ≠ center (iStar : ℕ) → ptPdf y < ptPdf (center (iStar : ℕ)) := by
    intro y hy
    rw [hptPdf_at_center iStar]
    by_cases hex : ∃ i : Fin (k + 2), |y - center (i : ℕ)| < 1 / 4
    · rcases hex with ⟨i, hi⟩
      rw [hptPdf_on_ball i hi]
      by_cases hii : i = iStar
      · subst hii
        have hlt : bFunc (i : ℕ) y < Mpeak := bFunc_lt hy
        have htd : 0 < t * d i := mul_pos ht_pos hd_star_pos
        dsimp only [Lval]
        nlinarith
      · have hLi_lt : Lval i < Lval iStar :=
          lt_of_le_of_ne (hiStar_max i (Finset.mem_univ i)) (ht_dist i iStar hii)
        by_cases hdi_pos : 0 < d i
        · have hle : bFunc (i : ℕ) y ≤ Mpeak := bFunc_le _ y
          have htd : 0 < t * d i := mul_pos ht_pos hdi_pos
          dsimp only [Lval] at hLi_lt
          nlinarith
        · push Not at hdi_pos
          have hBi_lt_A : B i < A :=
            div_lt_div_of_pos_right (by linarith [weight_lt_one k i]) (Z0_pos k)
          have hterm : t * d i * bFunc (i : ℕ) y ≤ 0 := by
            have : t * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdi_pos
            exact mul_nonpos_of_nonpos_of_nonneg this (bFunc_nonneg _ y)
          linarith
    · push Not at hex
      rw [hptPdf_outside hex]
      have hP_le : P.pdf y ≤ A := div_le_div_of_nonneg_right (P0Raw_le k y) (Z0_pos k).le
      linarith
  let Pt : OMA.S_arxiv_1804_07742.Density :=
    { pdf := ptPdf
      mode := center (iStar : ℕ)
      smooth := hptPdf_smooth
      nonnegative := hptPdf_nonneg
      bounded := hptPdf_bounded
      mass := hptPdf_mass
      unique_peak := hptPdf_peak }
  have hPt_orth : ∀ j, (∫ y, Pt.pdf y * V r0 y j) = 0 := by
    intro j
    have hrew : (fun y => Pt.pdf y * V r0 y j) =
        fun y => P.pdf y * V r0 y j +
          t * ∑ i : Fin (k + 2), d i * (bFunc (i : ℕ) y * V r0 y j) := by
      funext y
      dsimp only [Pt, ptPdf]
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrew]
    have hIntP : Integrable (fun y => P.pdf y * V r0 y j) := hInt P r0 j
    have hIntB : ∀ i ∈ (Finset.univ : Finset (Fin (k + 2))),
        Integrable (fun y => d i * (bFunc (i : ℕ) y * V r0 y j)) :=
      fun i _ => (hInt (bDensity (i : ℕ)) r0 j).const_mul (d i)
    have hIntSum : Integrable (fun y => t * ∑ i : Fin (k + 2), d i * (bFunc (i : ℕ) y * V r0 y j)) :=
      (integrable_finsetSum (Finset.univ : Finset (Fin (k + 2))) hIntB).const_mul t
    rw [integral_add hIntP hIntSum, hP0_orth j, zero_add, integral_const_mul]
    rw [integral_finsetSum (Finset.univ : Finset (Fin (k + 2))) hIntB]
    have hsum0 : ∑ i : Fin (k + 2), ∫ y, d i * (bFunc (i : ℕ) y * V r0 y j) = 0 := by
      calc ∑ i : Fin (k + 2), ∫ y, d i * (bFunc (i : ℕ) y * V r0 y j)
          = ∑ i : Fin (k + 2), d i * a i j := by
              refine Finset.sum_congr rfl fun i _ => integral_const_mul (d i) _
        _ = 0 := hd_orth j
    rw [hsum0, mul_zero]
  have hPt_rep : report Pt = r0 := (hRep Pt r0).mpr hPt_orth
  have hmodes : Pt.mode = P.mode := by
    calc Pt.mode = link (report Pt) := (hLink Pt).symm
      _ = link r0 := by rw [hPt_rep]
      _ = P.mode := hLink P
  have hge : (5 : ℝ) / 2 ≤ center (iStar : ℕ) := center_ge (iStar : ℕ)
  dsimp only [Pt, P, P0] at hmodes
  linarith

end OMA.Proof_arxiv_1804_07742

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07742.main :=
  OMA.Proof_arxiv_1804_07742.main_proof
