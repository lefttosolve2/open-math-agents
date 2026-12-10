import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Gauge Phase Elimination & Dyadic Whitney Strip Decoupling (`W₁ × W₂`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`).
-/

open Complex Finset
open scoped BigOperators

private noncomputable def idx (D : ℝ) (s : ℕ) (x : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ s * x / D)

private def P (D : ℝ) (s : ℕ) (x y : ℝ) : Prop :=
  idx D s x + 2 ^ s + 1 ≤ idx D s y ∧ idx D s y ≤ idx D s x + 2 ^ (s + 1) - 1

private noncomputable instance decidableP (D : ℝ) (s : ℕ) (x y : ℝ) : Decidable (P D s x y) := by
  unfold P; infer_instance

private lemma idx_bounds {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (s : ℕ) :
    (idx D s x : ℝ) ≤ (2 : ℝ) ^ s * x / D ∧
      (2 : ℝ) ^ s * x / D < (idx D s x : ℝ) + 1 := by
  unfold idx
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private lemma idx_div_two {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (s : ℕ) :
    idx D (s + 1) x / 2 = idx D s x := by
  rcases idx_bounds hD hx s with ⟨hLo, hHi⟩
  have hEq : (2 : ℝ) ^ (s + 1) * x / D = 2 * ((2 : ℝ) ^ s * x / D) := by
    rw [pow_succ]; ring
  have h1R : ((2 * idx D s x : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s + 1) * x / D := by
    push_cast; linarith
  have h2R : (2 : ℝ) ^ (s + 1) * x / D < ((2 * idx D s x + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have hGe : 2 * idx D s x ≤ idx D (s + 1) x := by
    unfold idx; exact Nat.le_floor h1R
  have hLt : idx D (s + 1) x < 2 * idx D s x + 2 := by
    unfold idx; exact (Nat.floor_lt (by positivity)).mpr h2R
  omega

private lemma P_zero_false (D x y : ℝ) : ¬ P D 0 x y := by
  unfold P; norm_num

private lemma P_mono {D x y : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℕ) :
    P D s x y → P D (s + 1) x y := by
  unfold P
  have hdx := idx_div_two hD hx s
  have hdy := idx_div_two hD hy s
  have hPow1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have hPow2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_succ, pow_succ]; ring
  have hPos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
  omega

private lemma P_implies_strip {D x y : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℕ)
    (hP : P D s x y) : D < y - x ∧ y - x ≤ 2 * D := by
  rcases hP with ⟨hLoNat, hHiNat⟩
  rcases idx_bounds hD hx s with ⟨hxLo, hxHi⟩
  rcases idx_bounds hD hy s with ⟨hyLo, hyHi⟩
  have h2sPos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos zero_lt_two s
  have h1Pow : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by norm_num)
  have hLoR : (idx D s x : ℝ) + (2 : ℝ) ^ s + 1 ≤ (idx D s y : ℝ) := by
    exact_mod_cast hLoNat
  have hHiR : (idx D s y : ℝ) ≤ (idx D s x : ℝ) + (2 : ℝ) ^ (s + 1) - 1 := by
    have hAdd : idx D s y + 1 ≤ idx D s x + 2 ^ (s + 1) := by omega
    have hAddR : (idx D s y : ℝ) + 1 ≤ (idx D s x : ℝ) + (2 : ℝ) ^ (s + 1) := by
      exact_mod_cast hAdd
    linarith
  have hDiffGt : (2 : ℝ) ^ s < (2 : ℝ) ^ s * (y - x) / D := by
    have hSub : (2 : ℝ) ^ s * y / D - (2 : ℝ) ^ s * x / D = (2 : ℝ) ^ s * (y - x) / D := by ring
    linarith
  have hDiffLt : (2 : ℝ) ^ s * (y - x) / D < 2 * (2 : ℝ) ^ s := by
    have hSub : (2 : ℝ) ^ s * y / D - (2 : ℝ) ^ s * x / D = (2 : ℝ) ^ s * (y - x) / D := by ring
    have hPowR : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by rw [pow_succ]; ring
    linarith
  have hGtD : D < y - x := by
    have hMul := (lt_div_iff₀ hD).mp hDiffGt
    exact lt_of_mul_lt_mul_left hMul h2sPos.le
  have hLt2D : y - x < 2 * D := by
    have hMul := (div_lt_iff₀ hD).mp hDiffLt
    have hMul' : (2 : ℝ) ^ s * (y - x) < (2 : ℝ) ^ s * (2 * D) := by linarith
    exact lt_of_mul_lt_mul_left hMul' h2sPos.le
  exact ⟨hGtD, hLt2D.le⟩

private lemma P_diff_iff {D x y : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℕ) :
    (P D (s + 1) x y ∧ ¬ P D s x y) ↔
      ((idx D (s + 1) x % 2 = 0 ∧ idx D (s + 1) y = idx D (s + 1) x + (2 ^ (s + 1) + 1)) ∨
        (idx D (s + 1) x % 2 = 1 ∧ idx D (s + 1) y = idx D (s + 1) x + (2 ^ (s + 2) - 1))) := by
  unfold P
  have hdx := idx_div_two hD hx s
  have hdy := idx_div_two hD hy s
  have hPow1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have hPow2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_succ, pow_succ]; ring
  have hPos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
  omega

private lemma gauge_phase_identity {N : ℕ} (hNPos : 0 < N) (t₁ t₂ : ℝ) (u₁ u₂ z : ℂ) :
    let e : ℝ → ℂ := fun t => (N : ℂ) ^ ((t : ℂ) * Complex.I)
    ‖u₁ * e t₁‖ = ‖u₁‖ ∧
    ‖u₂ * e t₂‖ = ‖u₂‖ ∧
    (star u₁ * u₂ * (((N : ℝ) : ℂ) * (N : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) * z)).re =
      (N : ℝ) * (star (u₁ * e t₁) * (u₂ * e t₂) * z).re := by
  intro e
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNPos.ne'
  have heEq : ∀ t : ℝ, e t = Complex.exp (((t * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro t
    dsimp only [e]
    rw [Complex.cpow_def_of_ne_zero hNC]
    have hLog : Complex.log (N : ℂ) = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
      simp [Complex.ofReal_log hNR.le]
    rw [hLog]
    congr 1; push_cast; ring
  have hNorm1 : ‖u₁ * e t₁‖ = ‖u₁‖ := by
    rw [norm_mul, heEq t₁, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hNorm2 : ‖u₂ * e t₂‖ = ‖u₂‖ := by
    rw [norm_mul, heEq t₂, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hNorm1, hNorm2, ?_⟩
  have hStarE : star (e t₁) = Complex.exp (((-t₁ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [heEq t₁, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hPhaseProd : star (e t₁) * e t₂ = (N : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
    change star (e t₁) * e t₂ = e (t₂ - t₁)
    rw [hStarE, heEq t₂, heEq (t₂ - t₁), ← Complex.exp_add]
    congr 1; push_cast; ring
  have hAlg : star u₁ * u₂ * (((N : ℝ) : ℂ) * (N : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) * z) =
      ((N : ℝ) : ℂ) * (star (u₁ * e t₁) * (u₂ * e t₂) * z) := by
    rw [star_mul, ← hPhaseProd]
    ring
  rw [hAlg, Complex.re_ofReal_mul]

private lemma disjoint_shift_blocks_le
    (N : ℕ) (D Λ_bip : ℝ) (W' : Finset ℝ) (A : ℝ → ℂ) (v₁ v₂ : ℝ → ℂ)
    (s' p off : ℕ)
    (hΛNN : 0 ≤ Λ_bip)
    (hPairValid : ∀ t₁ ∈ W', ∀ t₂ ∈ W',
      idx D s' t₁ % 2 = p → idx D s' t₂ = idx D s' t₁ + off →
      D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D)
    (hBip : ∀ (W₁ W₂ : Finset ℝ) (w₁ w₂ : ℝ → ℂ),
      W₁ ⊆ W' → W₂ ⊆ W' →
      (∀ t₁ ∈ W₁, ∀ t₂ ∈ W₂, D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) →
      (∑ t₁ ∈ W₁, ‖w₁ t₁‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t₂ ∈ W₂, ‖w₂ t₂‖ ^ (2 : ℕ) ≤ 1) →
      (N : ℝ) * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₂, (star (w₁ t₁) * w₂ t₂ * A (t₂ - t₁)).re) ≤ Λ_bip)
    (hv1 : ∑ t ∈ W', ‖v₁ t‖ ^ (2 : ℕ) ≤ 1)
    (hv2 : ∑ t ∈ W', ‖v₂ t‖ ^ (2 : ℕ) ≤ 1) :
    (N : ℝ) * (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      if idx D s' t₁ % 2 = p ∧ idx D s' t₂ = idx D s' t₁ + off then
        (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
      else 0) ≤ Λ_bip := by
  let Q : Finset ℕ := (W'.image (idx D s')).filter (fun q => q % 2 = p)
  let W₁ : ℕ → Finset ℝ := fun q => W'.filter (fun t₁ => idx D s' t₁ = q)
  let W₂ : ℕ → Finset ℝ := fun q => W'.filter (fun t₂ => idx D s' t₂ = q + off)
  -- Partition the filtered double sum over q ∈ Q
  have hDecomp :
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if idx D s' t₁ % 2 = p ∧ idx D s' t₂ = idx D s' t₁ + off then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
        else 0) =
      ∑ q ∈ Q, ∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re := by
    have hInner : ∀ q ∈ Q,
        (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re) =
        ∑ t₁ ∈ W', ∑ t₂ ∈ W',
          if idx D s' t₁ = q ∧ idx D s' t₂ = q + off then
            (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
          else 0 := by
      intro q _
      dsimp only [W₁, W₂]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t₁ _ => ?_)
      by_cases hq1 : idx D s' t₁ = q
      · rw [if_pos hq1, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun t₂ _ => ?_)
        simp [hq1]
      · rw [if_neg hq1]
        symm; refine Finset.sum_eq_zero (fun t₂ _ => if_neg (fun h => hq1 h.1))
    rw [Finset.sum_congr rfl hInner, Finset.sum_comm (s := Q) (t := W')]
    refine Finset.sum_congr rfl (fun t₁ ht₁ => ?_)
    rw [Finset.sum_comm (s := Q) (t := W')]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    by_cases hCond : idx D s' t₁ % 2 = p ∧ idx D s' t₂ = idx D s' t₁ + off
    · rw [if_pos hCond]
      symm
      rw [Finset.sum_eq_single (idx D s' t₁)
        (fun q _ hqNe => if_neg (fun h => hqNe h.1.symm))
        (fun hNotMem => False.elim (hNotMem
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht₁, hCond.1⟩))),
        if_pos ⟨rfl, hCond.2⟩]
    · rw [if_neg hCond]
      symm
      refine Finset.sum_eq_zero (fun q hq => if_neg (fun h => hCond ?_))
      have hqp : q % 2 = p := (Finset.mem_filter.mp hq).2
      exact ⟨h.1.symm ▸ hqp, h.1.symm ▸ h.2⟩
  rw [hDecomp, Finset.mul_sum]
  let α : ℕ → ℝ := fun q => Real.sqrt (∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ))
  let β : ℕ → ℝ := fun q => Real.sqrt (∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ))
  have hPerBlock : ∀ q ∈ Q,
      (N : ℝ) * (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re) ≤
        Λ_bip * (α q * β q) := by
    intro q hq
    have hqp : q % 2 = p := (Finset.mem_filter.mp hq).2
    by_cases hα0 : ∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ) = 0
    · have hv1Zero : ∀ t₁ ∈ W₁ q, v₁ t₁ = 0 := by
        intro t₁ ht₁
        have hEq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hα0 t₁ ht₁
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEq0)
      have hSum0 : (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re) = 0 :=
        Finset.sum_eq_zero (fun t₁ ht₁ => by simp [hv1Zero t₁ ht₁])
      rw [hSum0, mul_zero]; positivity
    · by_cases hβ0 : ∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ) = 0
      · have hv2Zero : ∀ t₂ ∈ W₂ q, v₂ t₂ = 0 := by
          intro t₂ ht₂
          have hEq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hβ0 t₂ ht₂
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEq0)
        have hSum0 : (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re) = 0 :=
          Finset.sum_eq_zero (fun t₁ _ => Finset.sum_eq_zero (fun t₂ ht₂ => by simp [hv2Zero t₂ ht₂]))
        rw [hSum0, mul_zero]; positivity
      · have hαSqPos : 0 < ∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ) :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hα0)
        have hβSqPos : 0 < ∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ) :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hβ0)
        have hαPos : 0 < α q := Real.sqrt_pos.mpr hαSqPos
        have hβPos : 0 < β q := Real.sqrt_pos.mpr hβSqPos
        let w₁ : ℝ → ℂ := fun t₁ => (((α q)⁻¹ : ℝ) : ℂ) * v₁ t₁
        let w₂ : ℝ → ℂ := fun t₂ => (((β q)⁻¹ : ℝ) : ℂ) * v₂ t₂
        have hw1Norm : ∑ t₁ ∈ W₁ q, ‖w₁ t₁‖ ^ (2 : ℕ) ≤ 1 := by
          have hEq : ∑ t₁ ∈ W₁ q, ‖w₁ t₁‖ ^ (2 : ℕ) =
              ((α q)⁻¹) ^ (2 : ℕ) * ∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t₁ _ => ?_)
            dsimp only [w₁]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαPos.le), mul_pow]
          rw [hEq, inv_pow, Real.sq_sqrt hαSqPos.le, inv_mul_cancel₀ hαSqPos.ne']
        have hw2Norm : ∑ t₂ ∈ W₂ q, ‖w₂ t₂‖ ^ (2 : ℕ) ≤ 1 := by
          have hEq : ∑ t₂ ∈ W₂ q, ‖w₂ t₂‖ ^ (2 : ℕ) =
              ((β q)⁻¹) ^ (2 : ℕ) * ∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t₂ _ => ?_)
            dsimp only [w₂]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβPos.le), mul_pow]
          rw [hEq, inv_pow, Real.sq_sqrt hβSqPos.le, inv_mul_cancel₀ hβSqPos.ne']
        have hPairBlock : ∀ t₁ ∈ W₁ q, ∀ t₂ ∈ W₂ q, D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D := by
          intro t₁ ht₁ t₂ ht₂
          rcases Finset.mem_filter.mp ht₁ with ⟨ht₁W, hIdx1⟩
          rcases Finset.mem_filter.mp ht₂ with ⟨ht₂W, hIdx2⟩
          exact hPairValid t₁ ht₁W t₂ ht₂W (hIdx1.symm ▸ hqp) (hIdx1.symm ▸ hIdx2)
        have hApp := hBip (W₁ q) (W₂ q) w₁ w₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hPairBlock hw1Norm hw2Norm
        have hScale :
            (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (w₁ t₁) * w₂ t₂ * A (t₂ - t₁)).re) =
            ((α q)⁻¹ * (β q)⁻¹) *
              (∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₂ _ => ?_)
          dsimp only [w₁, w₂]
          have hC : star ((((α q)⁻¹ : ℝ) : ℂ) * v₁ t₁) * ((((β q)⁻¹ : ℝ) : ℂ) * v₂ t₂) * A (t₂ - t₁) =
              ((((α q)⁻¹ * (β q)⁻¹ : ℝ) : ℂ)) * (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)) := by
            have hStarReal : star (((α q)⁻¹ : ℝ) : ℂ) = (((α q)⁻¹ : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [star_mul, hStarReal]; push_cast; ring
          rw [hC, Complex.re_ofReal_mul]
        rw [hScale] at hApp
        have hMul := mul_le_mul_of_nonneg_left hApp (mul_pos hαPos hβPos).le
        have hLHS : (α q * β q) * ((N : ℝ) * (((α q)⁻¹ * (β q)⁻¹) *
            ∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re)) =
            (N : ℝ) * ∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re := by
          field_simp [hαPos.ne', hβPos.ne']
        have hRHS : (α q * β q) * Λ_bip = Λ_bip * (α q * β q) := mul_comm _ _
        rwa [hLHS, hRHS] at hMul
  -- Bound ∑ α² ≤ 1 and ∑ β² ≤ 1 across disjoint fibers
  have hSumαSq : ∑ q ∈ Q, α q ^ (2 : ℕ) ≤ 1 := by
    have hEq : ∑ q ∈ Q, α q ^ (2 : ℕ) =
        ∑ q ∈ Q, ∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ) :=
      Finset.sum_congr rfl (fun q _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    rw [hEq]
    have hFibLe : (∑ q ∈ Q, ∑ t₁ ∈ W₁ q, ‖v₁ t₁‖ ^ (2 : ℕ)) ≤ ∑ t₁ ∈ W', ‖v₁ t₁‖ ^ (2 : ℕ) := by
      simp_rw [W₁, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun t₁ _ => ?_)
      by_cases hMem : idx D s' t₁ ∈ Q
      · rw [Finset.sum_eq_single (idx D s' t₁)
          (fun q _ hNe => if_neg (Ne.symm hNe))
          (fun hNot => False.elim (hNot hMem)), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun q hq => if_neg (fun (hEq' : idx D s' t₁ = q) => hMem (hEq'.symm ▸ hq)))]
        exact sq_nonneg _
    exact hFibLe.trans hv1
  have hSumβSq : ∑ q ∈ Q, β q ^ (2 : ℕ) ≤ 1 := by
    have hEq : ∑ q ∈ Q, β q ^ (2 : ℕ) =
        ∑ q ∈ Q, ∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ) :=
      Finset.sum_congr rfl (fun q _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    rw [hEq]
    have hFibLe : (∑ q ∈ Q, ∑ t₂ ∈ W₂ q, ‖v₂ t₂‖ ^ (2 : ℕ)) ≤ ∑ t₂ ∈ W', ‖v₂ t₂‖ ^ (2 : ℕ) := by
      simp_rw [W₂, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun t₂ _ => ?_)
      by_cases hGe : off ≤ idx D s' t₂
      · by_cases hMem : (idx D s' t₂ - off) ∈ Q
        · rw [Finset.sum_eq_single (idx D s' t₂ - off)
            (fun q _ hNe => if_neg (fun hEq' => hNe (by omega)))
            (fun hNot => False.elim (hNot hMem)), if_pos (by omega)]
        · rw [Finset.sum_eq_zero (fun q hq => if_neg (fun hEq' => hMem (by
            have hqEq : idx D s' t₂ - off = q := by omega
            exact hqEq ▸ hq)))]
          exact sq_nonneg _
      · rw [Finset.sum_eq_zero (fun q _ => if_neg (by omega))]
        exact sq_nonneg _
    exact hFibLe.trans hv2
  have hCSProd : ∑ q ∈ Q, α q * β q ≤ 1 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Q α β
    have hProdSq : (∑ q ∈ Q, α q ^ (2 : ℕ)) * (∑ q ∈ Q, β q ^ (2 : ℕ)) ≤ 1 :=
      mul_le_one₀ hSumαSq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hSumβSq
    have hSq1 : (∑ q ∈ Q, α q * β q) ^ (2 : ℕ) ≤ 1 := hCS.trans hProdSq
    have hNN : 0 ≤ ∑ q ∈ Q, α q * β q :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith
  calc ∑ q ∈ Q, (N : ℝ) * ∑ t₁ ∈ W₁ q, ∑ t₂ ∈ W₂ q, (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
      ≤ ∑ q ∈ Q, Λ_bip * (α q * β q) := Finset.sum_le_sum hPerBlock
    _ = Λ_bip * ∑ q ∈ Q, α q * β q := (Finset.mul_sum _ _ _).symm
    _ ≤ Λ_bip * 1 := mul_le_mul_of_nonneg_left hCSProd hΛNN
    _ = Λ_bip := mul_one _

private lemma injective_matching_le
    (N : ℕ) (D : ℝ) (W' : Finset ℝ) (A : ℝ → ℂ) (v₁ v₂ : ℝ → ℂ)
    (S off : ℕ)
    (hDPos : 0 < D)
    (hInj : Set.InjOn (idx D S) (W' : Set ℝ))
    (hAPoint : ∀ Δ : ℝ, D < Δ → Δ ≤ 2 * D → ‖((N : ℝ) : ℂ) * A Δ‖ ≤ 400 * Real.sqrt D)
    (hv1 : ∑ t ∈ W', ‖v₁ t‖ ^ (2 : ℕ) ≤ 1)
    (hv2 : ∑ t ∈ W', ‖v₂ t‖ ^ (2 : ℕ) ≤ 1) :
    (N : ℝ) * (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      if (D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) ∧ idx D S t₂ = idx D S t₁ + off then
        (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
      else 0) ≤ 400 * Real.sqrt D := by
  have hNPos : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [Finset.mul_sum]
  have hPoint : ∀ t₁ ∈ W',
      (N : ℝ) * (∑ t₂ ∈ W',
        if (D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) ∧ idx D S t₂ = idx D S t₁ + off then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
        else 0) ≤
      (200 * Real.sqrt D) * (‖v₁ t₁‖ ^ (2 : ℕ) +
        ∑ t₂ ∈ W', if idx D S t₂ = idx D S t₁ + off then ‖v₂ t₂‖ ^ (2 : ℕ) else 0) := by
    intro t₁ _
    rw [Finset.mul_sum]
    by_cases hEx : ∃ t₂ ∈ W', idx D S t₂ = idx D S t₁ + off
    · rcases hEx with ⟨t₂₀, ht₂₀W, ht₂₀Eq⟩
      have hUniq : ∀ t₂ ∈ W', t₂ ≠ t₂₀ → idx D S t₂ ≠ idx D S t₁ + off := by
        intro t₂ ht₂ hNe hEq
        exact hNe (hInj ht₂ ht₂₀W (hEq.trans ht₂₀Eq.symm))
      rw [Finset.sum_eq_single t₂₀
        (fun t₂ ht₂ hNe => by rw [if_neg (fun h => hUniq t₂ ht₂ hNe h.2), mul_zero])
        (fun hNot => False.elim (hNot ht₂₀W))]
      rw [Finset.sum_eq_single t₂₀
        (fun t₂ ht₂ hNe => if_neg (hUniq t₂ ht₂ hNe))
        (fun hNot => False.elim (hNot ht₂₀W)),
        if_pos ht₂₀Eq]
      split_ifs with hCond
      · have hNormNA := hAPoint (t₂₀ - t₁) hCond.1.1 hCond.1.2
        have hRe : (N : ℝ) * (star (v₁ t₁) * v₂ t₂₀ * A (t₂₀ - t₁)).re ≤
            (400 * Real.sqrt D) * (‖v₁ t₁‖ * ‖v₂ t₂₀‖) := by
          have hEqC : (N : ℝ) * (star (v₁ t₁) * v₂ t₂₀ * A (t₂₀ - t₁)).re =
              (star (v₁ t₁) * v₂ t₂₀ * (((N : ℝ) : ℂ) * A (t₂₀ - t₁))).re := by
            rw [← Complex.re_ofReal_mul]; congr 1; ring
          rw [hEqC]
          calc (star (v₁ t₁) * v₂ t₂₀ * (((N : ℝ) : ℂ) * A (t₂₀ - t₁))).re
              ≤ ‖star (v₁ t₁) * v₂ t₂₀ * (((N : ℝ) : ℂ) * A (t₂₀ - t₁))‖ := Complex.re_le_norm _
            _ = ‖v₁ t₁‖ * ‖v₂ t₂₀‖ * ‖((N : ℝ) : ℂ) * A (t₂₀ - t₁)‖ := by
                rw [norm_mul, norm_mul, norm_star]
            _ ≤ ‖v₁ t₁‖ * ‖v₂ t₂₀‖ * (400 * Real.sqrt D) :=
                mul_le_mul_of_nonneg_left hNormNA (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (400 * Real.sqrt D) * (‖v₁ t₁‖ * ‖v₂ t₂₀‖) := by ring
        have hAMGM : 2 * (‖v₁ t₁‖ * ‖v₂ t₂₀‖) ≤ ‖v₁ t₁‖ ^ (2 : ℕ) + ‖v₂ t₂₀‖ ^ (2 : ℕ) := by
          nlinarith [sq_nonneg (‖v₁ t₁‖ - ‖v₂ t₂₀‖)]
        have hSD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
        nlinarith
      · rw [mul_zero]; positivity
    · push Not at hEx
      rw [Finset.sum_eq_zero (fun t₂ ht₂ => by
        rw [if_neg (fun h => hEx t₂ ht₂ h.2), mul_zero])]
      positivity
  have hColSum : (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      if idx D S t₂ = idx D S t₁ + off then ‖v₂ t₂‖ ^ (2 : ℕ) else 0) ≤ 1 := by
    rw [Finset.sum_comm]
    have hLe : (∑ t₂ ∈ W', ∑ t₁ ∈ W',
        if idx D S t₂ = idx D S t₁ + off then ‖v₂ t₂‖ ^ (2 : ℕ) else 0) ≤
        ∑ t₂ ∈ W', ‖v₂ t₂‖ ^ (2 : ℕ) := by
      refine Finset.sum_le_sum (fun t₂ _ => ?_)
      by_cases hEx : ∃ t₁ ∈ W', idx D S t₂ = idx D S t₁ + off
      · rcases hEx with ⟨t₁₀, ht₁₀W, ht₁₀Eq⟩
        rw [Finset.sum_eq_single t₁₀
          (fun t₁ ht₁ hNe => if_neg (fun hEq => hNe (hInj ht₁ ht₁₀W (by omega))))
          (fun hNot => False.elim (hNot ht₁₀W)),
          if_pos ht₁₀Eq]
      · push Not at hEx
        rw [Finset.sum_eq_zero (fun t₁ ht₁ => if_neg (hEx t₁ ht₁))]
        exact sq_nonneg _
    exact hLe.trans hv2
  calc ∑ t₁ ∈ W', (N : ℝ) * ∑ t₂ ∈ W', _
      ≤ ∑ t₁ ∈ W', (200 * Real.sqrt D) * (‖v₁ t₁‖ ^ (2 : ℕ) +
          ∑ t₂ ∈ W', if idx D S t₂ = idx D S t₁ + off then ‖v₂ t₂‖ ^ (2 : ℕ) else 0) :=
        Finset.sum_le_sum hPoint
    _ = (200 * Real.sqrt D) * ((∑ t₁ ∈ W', ‖v₁ t₁‖ ^ (2 : ℕ)) +
          ∑ t₁ ∈ W', ∑ t₂ ∈ W', if idx D S t₂ = idx D S t₁ + off then ‖v₂ t₂‖ ^ (2 : ℕ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (200 * Real.sqrt D) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hv1 hColSum) (by positivity)
    _ = 400 * Real.sqrt D := by ring

private lemma level_count_le_rpow {D T δ : ℝ} (hD1 : 1 ≤ D) (hDT : D ≤ T) (hδ : 0 < δ) :
    2 * ((Nat.log 2 (Nat.ceil (4 * D)) + 1 : ℕ) : ℝ) ≤ (16 / δ + 16) * T ^ δ := by
  have hT1 : 1 ≤ T := le_trans hD1 hDT
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTpow1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  let k : ℕ := Nat.log 2 (Nat.ceil (4 * D))
  have hCeilNe : Nat.ceil (4 * D) ≠ 0 := by
    have hPos : 0 < 4 * D := by linarith
    exact (Nat.ceil_pos.mpr hPos).ne'
  have hPowLeNat : 2 ^ k ≤ Nat.ceil (4 * D) := Nat.pow_log_le_self 2 hCeilNe
  have hPowLeR : (2 : ℝ) ^ k ≤ (Nat.ceil (4 * D) : ℝ) := by exact_mod_cast hPowLeNat
  have hCeilLe : (Nat.ceil (4 * D) : ℝ) ≤ 8 * T := by
    have h1 : (Nat.ceil (4 * D) : ℝ) < 4 * D + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hPowLe8T : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 : ℕ) * T := by
    calc (2 : ℝ) ^ k ≤ 8 * T := le_trans hPowLeR hCeilLe
      _ = (2 : ℝ) ^ (3 : ℕ) * T := by norm_num
  have hLogLe : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ) * T) :=
    Real.log_le_log (pow_pos zero_lt_two k) hPowLe8T
  rw [Real.log_pow, Real.log_mul (by norm_num) hTPos.ne', Real.log_pow] at hLogLe
  have hLogT : Real.log T ≤ T ^ δ / δ := Real.log_le_rpow_div hTPos.le hδ
  have hLog2Gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hkLe : (k : ℝ) ≤ 3 + (2 / δ) * T ^ δ := by
    have h1 : (k : ℝ) * Real.log 2 ≤ ((3 : ℕ) : ℝ) * Real.log 2 + T ^ δ / δ :=
      le_trans hLogLe (add_le_add le_rfl hLogT)
    have h2 : ((k : ℝ) - 3) * Real.log 2 ≤ T ^ δ / δ := by push_cast at h1; linarith
    by_cases hk3 : (k : ℝ) ≤ 3
    · have hNN : 0 ≤ (2 / δ) * T ^ δ := by positivity
      linarith
    · have hkSubPos : 0 < (k : ℝ) - 3 := by linarith
      have hHalf : ((k : ℝ) - 3) * (1 / 2 : ℝ) ≤ ((k : ℝ) - 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hLog2Gt.le hkSubPos.le
      have h3 : ((k : ℝ) - 3) * (1 / 2 : ℝ) ≤ T ^ δ / δ := le_trans hHalf h2
      have h4 : (2 / δ) * T ^ δ = 2 * (T ^ δ / δ) := by ring
      linarith
  have hCastS : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hCastS]
  have h8 : (8 : ℝ) ≤ 16 * T ^ δ := by linarith
  have hCoeff : (4 / δ) * T ^ δ ≤ (16 / δ) * T ^ δ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) (by positivity)
  have hDouble : 2 * ((2 / δ) * T ^ δ) = (4 / δ) * T ^ δ := by ring
  have hSplitR : (16 / δ + 16) * T ^ δ = (16 / δ) * T ^ δ + 16 * T ^ δ := by ring
  linarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N D T δ Λ_bip W' A hN2 hLD hDT hδ hΛNN hSep hIn4D hAPoint hBip u₁ u₂ hu1 hu2
  have hNPosNat : 0 < N := by omega
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPosNat
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hD1 : 1 ≤ D := by nlinarith
  have hDPos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  -- 1. Gauge-rotate u₁, u₂ to v₁, v₂
  let e : ℝ → ℂ := fun t => (N : ℂ) ^ ((t : ℂ) * Complex.I)
  let v₁ : ℝ → ℂ := fun t => u₁ t * e t
  let v₂ : ℝ → ℂ := fun t => u₂ t * e t
  have hv1 : ∑ t ∈ W', ‖v₁ t‖ ^ (2 : ℕ) ≤ 1 := by
    have hEq : ∑ t ∈ W', ‖v₁ t‖ ^ (2 : ℕ) = ∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) :=
      Finset.sum_congr rfl (fun t _ => by
        rw [(gauge_phase_identity hNPosNat t t (u₁ t) (u₂ t) 0).1])
    exact hEq ▸ hu1
  have hv2 : ∑ t ∈ W', ‖v₂ t‖ ^ (2 : ℕ) ≤ 1 := by
    have hEq : ∑ t ∈ W', ‖v₂ t‖ ^ (2 : ℕ) = ∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) :=
      Finset.sum_congr rfl (fun t _ => by
        rw [(gauge_phase_identity hNPosNat t t (u₁ t) (u₂ t) 0).2.1])
    exact hEq ▸ hu2
  have hGaugeSum :
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
            ((N : ℝ) : ℂ) * (N : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) * A (t₂ - t₁)
          else 0)).re) =
      (N : ℝ) * (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    by_cases hCond : D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D
    · rw [if_pos hCond, if_pos hCond]
      exact (gauge_phase_identity hNPosNat t₁ t₂ (u₁ t₁) (u₂ t₂) (A (t₂ - t₁))).2.2
    · rw [if_neg hCond, if_neg hCond]; simp
  rw [hGaugeSum]
  -- 2. Telescoping Whitney levels up to S = log₂ ⌈4D⌉ + 1
  let S : ℕ := Nat.log 2 (Nat.ceil (4 * D)) + 1
  have hPSBound : ∀ m : ℕ,
      (N : ℝ) * (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if P D m t₁ t₂ then (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) ≤
      (2 * (m : ℝ)) * Λ_bip := by
    intro m
    induction m with
    | zero =>
        have hZero : (∑ t₁ ∈ W', ∑ t₂ ∈ W',
            if P D 0 t₁ t₂ then (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) = 0 :=
          Finset.sum_eq_zero (fun t₁ _ =>
            Finset.sum_eq_zero (fun t₂ _ => if_neg (P_zero_false D t₁ t₂)))
        rw [hZero, mul_zero]; simp
    | succ s ih =>
        have hStepSplit :
            (∑ t₁ ∈ W', ∑ t₂ ∈ W',
              if P D (s + 1) t₁ t₂ then (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) =
            (∑ t₁ ∈ W', ∑ t₂ ∈ W',
              if P D s t₁ t₂ then (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) +
            (∑ t₁ ∈ W', ∑ t₂ ∈ W',
              if idx D (s + 1) t₁ % 2 = 0 ∧ idx D (s + 1) t₂ = idx D (s + 1) t₁ + (2 ^ (s + 1) + 1) then
                (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) +
            (∑ t₁ ∈ W', ∑ t₂ ∈ W',
              if idx D (s + 1) t₁ % 2 = 1 ∧ idx D (s + 1) t₂ = idx D (s + 1) t₁ + (2 ^ (s + 2) - 1) then
                (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t₁ ht₁ => ?_)
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t₂ ht₂ => ?_)
          have hx0 := (hIn4D t₁ ht₁).1
          have hy0 := (hIn4D t₂ ht₂).1
          have hMono := P_mono hDPos hx0 hy0 s
          have hDiff := P_diff_iff hDPos hx0 hy0 s
          by_cases hPs : P D s t₁ t₂
          · have hPs1 : P D (s + 1) t₁ t₂ := hMono hPs
            have hNotDiff : ¬ (P D (s + 1) t₁ t₂ ∧ ¬ P D s t₁ t₂) := fun h => h.2 hPs
            have hNotOr := mt hDiff.mpr hNotDiff
            rw [if_pos hPs1, if_pos hPs,
              if_neg (fun h => hNotOr (Or.inl ⟨h.1, by omega⟩)),
              if_neg (fun h => hNotOr (Or.inr h))]
            ring
          · rw [if_neg hPs, zero_add]
            by_cases hPs1 : P D (s + 1) t₁ t₂
            · rw [if_pos hPs1]
              rcases hDiff.mp ⟨hPs1, hPs⟩ with hB0 | hB1
              · rw [if_pos ⟨hB0.1, by omega⟩, if_neg (fun h => by omega), add_zero]
              · rw [if_neg (fun h => by omega), if_pos hB1, zero_add]
            · have hNotOr := mt hDiff.mpr (fun h => hPs1 h.1)
              rw [if_neg hPs1,
                if_neg (fun h => hNotOr (Or.inl ⟨h.1, by omega⟩)),
                if_neg (fun h => hNotOr (Or.inr h)), add_zero]
        have hB0Le := disjoint_shift_blocks_le N D Λ_bip W' A v₁ v₂ (s + 1) 0 (2 ^ (s + 1) + 1) hΛNN
          (fun t₁ ht₁ t₂ ht₂ hp hEq => P_implies_strip hDPos (hIn4D t₁ ht₁).1 (hIn4D t₂ ht₂).1 (s + 1)
            (((P_diff_iff hDPos (hIn4D t₁ ht₁).1 (hIn4D t₂ ht₂).1 s).mpr
              (Or.inl ⟨hp, by omega⟩)).1))
          hBip hv1 hv2
        have hB1Le := disjoint_shift_blocks_le N D Λ_bip W' A v₁ v₂ (s + 1) 1 (2 ^ (s + 2) - 1) hΛNN
          (fun t₁ ht₁ t₂ ht₂ hp hEq => P_implies_strip hDPos (hIn4D t₁ ht₁).1 (hIn4D t₂ ht₂).1 (s + 1)
            (((P_diff_iff hDPos (hIn4D t₁ ht₁).1 (hIn4D t₂ ht₂).1 s).mpr
              (Or.inr ⟨hp, hEq⟩)).1))
          hBip hv1 hv2
        rw [hStepSplit, mul_add, mul_add]
        have hCast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
        rw [hCast]
        linarith
  -- 3. Residual boundary at scale S
  have h2SGt4D : 4 * D < (2 : ℝ) ^ S := by
    have h1 : 4 * D ≤ (Nat.ceil (4 * D) : ℝ) := Nat.le_ceil (4 * D)
    have h2Nat : Nat.ceil (4 * D) < 2 ^ S :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil (4 * D))
    have h2R : (Nat.ceil (4 * D) : ℝ) < (2 : ℝ) ^ S := by exact_mod_cast h2Nat
    exact lt_of_le_of_lt h1 h2R
  have hInjS : Set.InjOn (idx D S) (W' : Set ℝ) := by
    intro x hx y hy hIdxEq
    by_contra hNe
    have hDist := hSep x hx y hy hNe
    rw [Real.dist_eq] at hDist
    rcases idx_bounds hDPos (hIn4D x hx).1 S with ⟨hxLo, hxHi⟩
    rcases idx_bounds hDPos (hIn4D y hy).1 S with ⟨hyLo, hyHi⟩
    have hIdxEqR : (idx D S x : ℝ) = (idx D S y : ℝ) := by exact_mod_cast hIdxEq
    have hAbsScaled : |(2 : ℝ) ^ S * x / D - (2 : ℝ) ^ S * y / D| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hRewrite : (2 : ℝ) ^ S * x / D - (2 : ℝ) ^ S * y / D =
        ((2 : ℝ) ^ S / D) * (x - y) := by ring
    rw [hRewrite, abs_mul, abs_of_pos (div_pos (pow_pos zero_lt_two S) hDPos)] at hAbsScaled
    have hGt4 : (4 : ℝ) < (2 : ℝ) ^ S / D := by
      rw [lt_div_iff₀ hDPos]; linarith
    nlinarith [abs_nonneg (x - y)]
  have hResClass : ∀ t₁ ∈ W', ∀ t₂ ∈ W',
      ((D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) ∧ ¬ P D S t₁ t₂) →
      (idx D S t₂ = idx D S t₁ + 2 ^ S ∨ idx D S t₂ = idx D S t₁ + 2 ^ (S + 1)) := by
    intro t₁ ht₁ t₂ ht₂ ⟨⟨hGtD, hLe2D⟩, hNotP⟩
    rcases idx_bounds hDPos (hIn4D t₁ ht₁).1 S with ⟨hxLo, hxHi⟩
    rcases idx_bounds hDPos (hIn4D t₂ ht₂).1 S with ⟨hyLo, hyHi⟩
    have h2SPos : (0 : ℝ) < (2 : ℝ) ^ S := pow_pos zero_lt_two S
    have hScaledGt : (2 : ℝ) ^ S < (2 : ℝ) ^ S * (t₂ - t₁) / D := by
      rw [lt_div_iff₀ hDPos]; nlinarith
    have hScaledLe : (2 : ℝ) ^ S * (t₂ - t₁) / D ≤ 2 * (2 : ℝ) ^ S := by
      rw [div_le_iff₀ hDPos]; nlinarith
    have hSubEq : (2 : ℝ) ^ S * (t₂ - t₁) / D =
        (2 : ℝ) ^ S * t₂ / D - (2 : ℝ) ^ S * t₁ / D := by ring
    have hqLoR : (idx D S t₁ : ℝ) + (2 : ℝ) ^ S < (idx D S t₂ : ℝ) + 1 := by linarith
    have hqHiR : (idx D S t₂ : ℝ) < (idx D S t₁ : ℝ) + 1 + (2 : ℝ) ^ (S + 1) := by
      have hPow : (2 : ℝ) ^ (S + 1) = 2 * (2 : ℝ) ^ S := by rw [pow_succ]; ring
      linarith
    have hqLoNat : idx D S t₁ + 2 ^ S < idx D S t₂ + 1 := by exact_mod_cast hqLoR
    have hqHiNat : idx D S t₂ < idx D S t₁ + 1 + 2 ^ (S + 1) := by exact_mod_cast hqHiR
    have hPowPos : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
    have hPowEq : 2 ^ (S + 1) = 2 * 2 ^ S := by rw [pow_succ]; ring
    unfold P at hNotP
    omega
  have hSplitFinal :
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re
        else 0) =
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if P D S t₁ t₂ then (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) +
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if (D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) ∧ idx D S t₂ = idx D S t₁ + 2 ^ S then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) +
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        if (D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) ∧ idx D S t₂ = idx D S t₁ + 2 ^ (S + 1) then
          (star (v₁ t₁) * v₂ t₂ * A (t₂ - t₁)).re else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t₁ ht₁ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t₂ ht₂ => ?_)
    have hPowPos : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
    have hPowEq : 2 ^ (S + 1) = 2 * 2 ^ S := by rw [pow_succ]; ring
    by_cases hPS : P D S t₁ t₂
    · have hStrip := P_implies_strip hDPos (hIn4D t₁ ht₁).1 (hIn4D t₂ ht₂).1 S hPS
      have hPSU := hPS; unfold P at hPSU
      rw [if_pos hStrip, if_pos hPS,
        if_neg (fun h => by omega), if_neg (fun h => by omega)]
      ring
    · rw [if_neg hPS, zero_add]
      by_cases hStrip : D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D
      · rw [if_pos hStrip]
        rcases hResClass t₁ ht₁ t₂ ht₂ ⟨hStrip, hPS⟩ with hM1 | hM2
        · rw [if_pos ⟨hStrip, hM1⟩, if_neg (fun h => by omega), add_zero]
        · rw [if_neg (fun h => by omega), if_pos ⟨hStrip, hM2⟩, zero_add]
      · rw [if_neg hStrip, if_neg (fun h => hStrip h.1), if_neg (fun h => hStrip h.1), add_zero]
  rw [hSplitFinal, mul_add, mul_add]
  have hMainLevels := hPSBound S
  have hM1 := injective_matching_le N D W' A v₁ v₂ S (2 ^ S) hDPos hInjS hAPoint hv1 hv2
  have hM2 := injective_matching_le N D W' A v₁ v₂ S (2 ^ (S + 1)) hDPos hInjS hAPoint hv1 hv2
  have hLogCount := level_count_le_rpow hD1 hDT hδ
  have hLevelProd : (2 * (S : ℝ)) * Λ_bip ≤ (16 / δ + 16) * T ^ δ * Λ_bip :=
    mul_le_mul_of_nonneg_right hLogCount hΛNN
  linarith
