import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Averaging
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Curvature
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Moments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ}

private theorem singletonMoment_le (hm : 2 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) (i : Fin m) :
    atomMoment p (singletonInput i (f i - 1)) ≤ atomMoment p f := by
  classical
  let M := (m : ℝ) - 1
  have hM : 0 < M := restSize_pos hm
  let s : Finset (Fin m) := Finset.univ.erase i
  have hcard : (s.card : ℝ) = M := by
    simp [s, M, Nat.cast_sub (show 1 ≤ m by omega)]
  have hsum : (∑ j : Fin m, f j) = (m : ℝ) := by
    have he := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
    simpa only [one_mul] using he
  have hsplit : f i + ∑ j ∈ s, f j = (m : ℝ) := by
    rw [show f i + (∑ j ∈ s, f j) = ∑ j, f j from
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hsum]
  have hj := (convexOn_rpow hp).map_sum_le (t := s) (w := fun _ => 1 / M) (p := f)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp)
    (fun j _ => hf j)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have haver : 1 / M * (∑ j ∈ s, f j) = 1 + (-1 / M) * (f i - 1) := by
    rw [show (∑ j ∈ s, f j) = (m : ℝ) - f i by linarith]
    dsimp [M]
    field_simp [(restSize_pos hm).ne']
    ring
  rw [haver] at hj
  have hrest : M * (1 + (-1 / M) * (f i - 1)) ^ p ≤ ∑ j ∈ s, (f j) ^ p := by
    calc
      _ ≤ M * (1 / M * ∑ j ∈ s, (f j) ^ p) := mul_le_mul_of_nonneg_left hj hM.le
      _ = _ := by field_simp
  unfold atomMoment atomMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  have hpoint (j : Fin m) : (singletonInput i (f i - 1) j) ^ p =
      if j = i then (f i) ^ p else (1 + (-1 / M) * (f i - 1)) ^ p := by
    by_cases h : j = i
    · subst j
      simp [singletonInput]
    · simp [singletonInput, h, M]
  simp_rw [hpoint]
  rw [fin_sum_singleton hm]
  rw [← (Finset.add_sum_erase Finset.univ (fun j => (f j) ^ p) (Finset.mem_univ i))]
  exact add_le_add_right hrest _

private theorem centered_sum {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1) :
    ∑ i, (f i - 1) = 0 := by
  unfold atomMean at hmean
  have hs := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  simp [Finset.sum_sub_distrib, hs]

private theorem centered_upper {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1)
    (hf : ∀ i, 0 ≤ f i) (i : Fin m) : f i - 1 ≤ (m : ℝ) - 1 := by
  unfold atomMean at hmean
  have hs := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  have hi : f i ≤ ∑ j : Fin m, f j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  linarith

private theorem input_moment_eq {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1)
    (p : ℝ) : atomMoment p f = 1 + (∑ i, inputGap p (f i - 1)) / (m : ℝ) := by
  have hs := centered_sum hm hmean
  unfold atomMoment atomMean inputGap
  simp_rw [show ∀ x : ℝ, 1 + (x - 1) = x by intro x; ring]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [(alphabetSize_pos hm).ne']
  ring

private theorem output_moment_eq (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : Fin m → ℝ} (hmean : atomMean f = 1) (q : ℝ) :
    atomMoment q (qscApply hm h0 h1 f) =
      1 + (∑ i, outputGap q (eigenvalue m α) (f i - 1)) / (m : ℝ) := by
  have hs := centered_sum hm hmean
  have ha (i : Fin m) : qscApply hm h0 h1 f i = 1 + eigenvalue m α * (f i - 1) := by
    rw [qscApply_affine, hmean]
  unfold atomMoment atomMean outputGap
  simp_rw [ha]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [(alphabetSize_pos hm).ne']
  ring

/-- Convexity on either side, combined with the single-outlier tests, controls the whole sum. -/
theorem centered_contraction_of_singleton [Nonempty (Fin m)] (hm' : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : ∀ (i : Fin m) (t : ℝ), -1 ≤ t → t ≤ (m : ℝ) - 1 →
      uniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 (singletonInput i t)) ≤ uniformNorm p (singletonInput i t))
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) :
    uniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ uniformNorm p f := by
  let hm : 2 ≤ m := by omega
  let M := (m : ℝ) - 1
  have hm0 : 0 < (m : ℝ) := alphabetSize_pos hm
  have hM0 : 0 < M := restSize_pos hm
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let lam := eigenvalue m α
  obtain ⟨hlo, hhi⟩ := eigenvalue_bounds hm α h0 h1
  have hcurv := spectral_of_singleton hm h0 h1 hp hpq htest
  let r := q / p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hr : 1 ≤ r := (le_div_iff₀ hp0).mpr (by simpa using hpq)
  let z i := f i - 1
  have hz : ∑ i, z i = 0 := centered_sum hm hmean
  have hzl (i : Fin m) : -1 ≤ z i := by dsimp [z]; linarith [hf i]
  have hzu (i : Fin m) : z i ≤ M := centered_upper hm hmean hf i
  let H := ∑ i, inputGap p (z i)
  let K := ∑ i, outputGap q lam (z i)
  have hins : atomMoment p f = 1 + H / (m : ℝ) := input_moment_eq hm hmean p
  have houts : atomMoment q (qscApply hm h0 h1 f) = 1 + K / (m : ℝ) :=
    output_moment_eq hm h0 h1 hmean q
  rw [uniformNorm_eq, uniformNorm_eq, root_le_iff (atomMoment_nonneg p f hf)
    (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 f hf)) hp0 hq0, hins, houts]
  change 1 + K / (m : ℝ) ≤ (1 + H / (m : ℝ)) ^ r
  by_cases hfconst : ∀ i, z i = 0
  · have hH : H = 0 := by simp [H, hfconst, inputGap]
    have hK : K = 0 := by simp [K, hfconst, outputGap]
    simp [hH, hK]
  obtain ⟨i, hi⟩ := not_forall.mp hfconst
  have hhn (i : Fin m) : 0 ≤ inputGap p (z i) := by
    unfold inputGap
    linarith [one_add_mul_self_le_rpow_one_add (hzl i) hp.le]
  have hhpos : 0 < H := by
    have hstrict := one_add_mul_self_lt_rpow_one_add (hzl i) hi hp
    have hle : inputGap p (z i) ≤ H :=
      Finset.single_le_sum (fun j _ => hhn j) (Finset.mem_univ i)
    unfold inputGap at hle
    linarith
  let A := H / (m : ℝ)
  have hA : 0 < A := div_pos hhpos hm0
  let L := ((1 + A) ^ r - 1) / A
  have hL : r ≤ L := by
    apply (le_div_iff₀ hA).mpr
    linarith [one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ A) hr]
  have hsecant {B : ℝ} (hB0 : 0 ≤ B) (hBA : B ≤ A) : (1 + B) ^ r ≤ 1 + L * B := by
    let t := B / A
    have ht0 : 0 ≤ t := div_nonneg hB0 hA.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hA).mpr (by simpa using hBA)
    have htA : t * A = B := div_mul_cancel₀ _ hA.ne'
    have hj := (convexOn_rpow hr).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show 1 + A ∈ Set.Ici 0 by dsimp [Set.Ici]; positivity)
      (sub_nonneg.mpr ht1) ht0 (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hj
    rw [show (1 - t) + t * (1 + A) = 1 + B by nlinarith only [htA]] at hj
    calc
      _ ≤ (1 - t) + t * (1 + A) ^ r := hj
      _ = _ := by
        dsimp [t, L]
        ring
  let V t := outputGap q lam t - L * inputGap p t
  have hV0 : V 0 = 0 := by simp [V, outputGap, inputGap]
  have hbench (i : Fin m) : V (z i) + M * V (-z i / M) ≤ 0 := by
    let g := singletonInput i (z i)
    have hg := singletonInput_nonneg hm i (hzl i) (hzu i)
    have hgm := singletonInput_mean hm i (z i)
    have hcon := htest i (z i) (hzl i) (hzu i)
    rw [uniformNorm_eq, uniformNorm_eq, root_le_iff (atomMoment_nonneg p g hg)
      (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 g hg)) hp0 hq0] at hcon
    let B := (∑ j, inputGap p (g j - 1)) / (m : ℝ)
    let D := (∑ j, outputGap q lam (g j - 1)) / (m : ℝ)
    have hiB : atomMoment p g = 1 + B := input_moment_eq hm hgm p
    have hoD : atomMoment q (qscApply hm h0 h1 g) = 1 + D :=
      output_moment_eq hm h0 h1 hgm q
    rw [hiB, hoD] at hcon
    have hB0 : 0 ≤ B := by
      apply div_nonneg _ hm0.le
      apply Finset.sum_nonneg
      intro j _
      have hgj : -1 ≤ g j - 1 := by linarith [hg j]
      unfold inputGap
      linarith [one_add_mul_self_le_rpow_one_add hgj hp.le]
    have hBA : B ≤ A := by
      have hle := singletonMoment_le hm hp.le f hf hmean i
      change atomMoment p g ≤ atomMoment p f at hle
      rw [hiB, hins] at hle
      dsimp only [A]
      linarith
    have hDB : D ≤ L * B := by linarith [hcon.trans (hsecant hB0 hBA)]
    have hpoint (j : Fin m) : g j - 1 = if j = i then z i else -z i / M := by
      by_cases h : j = i
      · simp [g, singletonInput, h]
      · simp only [g, singletonInput, h, ite_false]
        dsimp [M]
        ring
    have hsum (v : ℝ → ℝ) : (∑ j, v (g j - 1)) = v (z i) + M * v (-z i / M) := by
      simp_rw [hpoint, apply_ite v]
      exact fin_sum_singleton hm i _ _
    unfold D B at hDB
    rw [hsum, hsum] at hDB
    have hmul := mul_le_mul_of_nonneg_right hDB hm0.le
    rw [div_mul_cancel₀ _ hm0.ne', mul_assoc, div_mul_cancel₀ _ hm0.ne'] at hmul
    dsimp only [V]
    linarith
  have htot : ∑ i, V (z i) ≤ 0 := by
    rcases one_sided_convex hp hpq hM1 hlo hhi hcurv hL hdir with hc | hc
    · apply one_sided_sum_nonpos hm z hz V hV0 hM0.le _ (fun i _ => hzu i) (fun i _ => hbench i)
      convert hc using 1
      funext t
      dsimp only [V]
      ring
    · let zr i := -z i
      let Vr t := V (-t)
      have hzr : ∑ i, zr i = 0 := by simp [zr, hz]
      have hr0 : Vr 0 = 0 := by simpa [Vr] using hV0
      have hrc : ConvexOn ℝ (Set.Icc 0 1) (fun t => -Vr t) := by
        convert hc using 1
        funext t
        dsimp only [Vr, V]
        ring
      have hrd (i : Fin m) (_ : 0 ≤ zr i) : zr i ≤ 1 := by dsimp [zr]; linarith [hzl i]
      have hrb (i : Fin m) (_ : zr i < 0) : Vr (zr i) + M * Vr (-zr i / M) ≤ 0 := by
        simpa only [Vr, zr, neg_neg, neg_div] using hbench i
      have h := one_sided_sum_nonpos hm zr hzr Vr hr0 zero_le_one hrc hrd hrb
      simpa only [Vr, zr, neg_neg] using h
  have hKH : K ≤ L * H := by
    simp only [V, Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
    dsimp only [K, H]
    linarith
  calc
    _ ≤ 1 + (L * H) / (m : ℝ) := by
      linarith [div_le_div_of_nonneg_right hKH hm0.le]
    _ = _ := by
      rw [mul_div_assoc]
      change 1 + (((1 + A) ^ r - 1) / A) * A = (1 + A) ^ r
      rw [div_mul_cancel₀ _ hA.ne']
      ring

theorem centered_contraction [Nonempty (Fin m)] (hm' : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f →
      uniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ uniformNorm p f)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) :
    uniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ uniformNorm p f := by
  apply centered_contraction_of_singleton hm' h0 h1 hp hpq hdir _ f hf hmean
  intro i t hl hu
  exact htest _ (singletonInput_nonneg (by omega) i hl hu) (singletonInput_twoValued i t)

end InfoTheory.HypercontractivityRibbonDiscreteSupport
