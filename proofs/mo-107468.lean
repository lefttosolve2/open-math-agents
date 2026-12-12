import OMAStatements.S_mo_107468

namespace OMA.P_mo_107468

open scoped BigOperators
open OMA.S_mo_107468

/-! ### Section 1: Linear-algebraic identities for `J₀`, `g₀`, and `ω₀` on `ℂⁿ` -/

private lemma stdJ_stdJ {n : ℕ} (v : Fin n → ℂ) : stdJ (stdJ v) = -v := by
  funext j
  simp [stdJ, ← mul_assoc]

private lemma stdMetric_eq_stdSymp_stdJ {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v w = stdSymp v (stdJ w) := by
  unfold stdMetric stdSymp stdJ
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma stdMetric_symm {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v w = stdMetric w v := by
  unfold stdMetric
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma stdMetric_add_left {n : ℕ} (u v w : Fin n → ℂ) :
    stdMetric (u + v) w = stdMetric u w + stdMetric v w := by
  unfold stdMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

private lemma stdMetric_add_right {n : ℕ} (u v w : Fin n → ℂ) :
    stdMetric u (v + w) = stdMetric u v + stdMetric u w := by
  rw [stdMetric_symm, stdMetric_add_left, stdMetric_symm v u, stdMetric_symm w u]

private lemma stdMetric_smul_left {n : ℕ} (c : ℝ) (v w : Fin n → ℂ) :
    stdMetric (c • v) w = c * stdMetric v w := by
  unfold stdMetric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma stdMetric_smul_right {n : ℕ} (c : ℝ) (v w : Fin n → ℂ) :
    stdMetric v (c • w) = c * stdMetric v w := by
  rw [stdMetric_symm, stdMetric_smul_left, stdMetric_symm]

private lemma stdMetric_zero_left {n : ℕ} (w : Fin n → ℂ) : stdMetric (0 : Fin n → ℂ) w = 0 := by
  simp [stdMetric]

private lemma stdSymp_self {n : ℕ} (v : Fin n → ℂ) : stdSymp v v = 0 := by
  unfold stdSymp
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

private lemma stdMetric_stdJ_right {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v (stdJ w) = -stdSymp v w := by
  unfold stdMetric stdSymp stdJ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma stdMetric_stdJ_left {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric (stdJ v) w = stdSymp v w := by
  unfold stdMetric stdSymp stdJ
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma stdNormSq_stdJ {n : ℕ} (v : Fin n → ℂ) :
    stdNormSq (stdJ v) = stdNormSq v := by
  unfold stdNormSq stdMetric stdJ
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma stdNormSq_neg {n : ℕ} (v : Fin n → ℂ) :
    stdNormSq (-v) = stdNormSq v := by
  unfold stdNormSq stdMetric
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im]
  ring

private lemma stdNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ stdNormSq v := by
  unfold stdNormSq stdMetric
  refine Finset.sum_nonneg fun j _ => ?_
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma stdNormSq_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    stdNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold stdNormSq stdMetric at h
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (v j).re * (v j).re + (v j).im * (v j).im = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp h
    funext j
    have hj := hterm j (Finset.mem_univ j)
    have hre : (v j).re = 0 := by nlinarith
    have him : (v j).im = 0 := by nlinarith
    exact Complex.ext hre him
  · rintro rfl
    simp [stdNormSq, stdMetric]

private lemma stdNormSq_add {n : ℕ} (v w : Fin n → ℂ) :
    stdNormSq (v + w) = stdNormSq v + 2 * stdMetric v w + stdNormSq w := by
  unfold stdNormSq
  rw [stdMetric_add_left, stdMetric_add_right, stdMetric_add_right, stdMetric_symm w v]
  ring

private lemma stdNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    stdNormSq (c • v) = c ^ 2 * stdNormSq v := by
  unfold stdNormSq
  rw [stdMetric_smul_left, stdMetric_smul_right]
  ring

private lemma energyDensity_eq_calibration {n : ℕ} (v₁ v₂ : Fin n → ℂ) :
    energyDensity v₁ v₂ = stdSymp v₁ v₂ + stdNormSq (v₁ + stdJ v₂) / 2 := by
  unfold energyDensity
  rw [stdNormSq_add, stdNormSq_stdJ, stdMetric_stdJ_right]
  ring

private lemma wirtinger_sq {n : ℕ} (v₁ v₂ : Fin n → ℂ) :
    (stdMetric v₁ v₂) ^ 2 + (stdSymp v₁ v₂) ^ 2 ≤ stdNormSq v₁ * stdNormSq v₂ := by
  by_cases h1 : stdNormSq v₁ = 0
  · have hv₁ : v₁ = 0 := (stdNormSq_eq_zero_iff v₁).mp h1
    subst hv₁
    simp [stdMetric, stdSymp, stdNormSq]
  · have hpos : 0 < stdNormSq v₁ := lt_of_le_of_ne (stdNormSq_nonneg v₁) (Ne.symm h1)
    let a : ℝ := -(stdMetric v₁ v₂) / stdNormSq v₁
    let b : ℝ := -(stdSymp v₁ v₂) / stdNormSq v₁
    have hnn : 0 ≤ stdNormSq (a • v₁ + b • stdJ v₁ + v₂) := stdNormSq_nonneg _
    have h_exp : stdNormSq (a • v₁ + b • stdJ v₁ + v₂) =
        (a ^ 2 + b ^ 2) * stdNormSq v₁ + 2 * a * stdMetric v₁ v₂ +
          2 * b * stdSymp v₁ v₂ + stdNormSq v₂ := by
      rw [stdNormSq_add, stdNormSq_add, stdNormSq_smul, stdNormSq_smul, stdNormSq_stdJ,
        stdMetric_smul_left, stdMetric_smul_right, stdMetric_stdJ_right, stdSymp_self,
        stdMetric_add_left, stdMetric_smul_left, stdMetric_smul_left, stdMetric_stdJ_left]
      ring
    rw [h_exp] at hnn
    have hmul : 0 ≤ stdNormSq v₁ * ((a ^ 2 + b ^ 2) * stdNormSq v₁ +
        2 * a * stdMetric v₁ v₂ + 2 * b * stdSymp v₁ v₂ + stdNormSq v₂) :=
      mul_nonneg hpos.le hnn
    have hsimp : stdNormSq v₁ * ((a ^ 2 + b ^ 2) * stdNormSq v₁ +
        2 * a * stdMetric v₁ v₂ + 2 * b * stdSymp v₁ v₂ + stdNormSq v₂) =
        stdNormSq v₁ * stdNormSq v₂ - ((stdMetric v₁ v₂) ^ 2 + (stdSymp v₁ v₂) ^ 2) := by
      dsimp [a, b]
      field_simp [h1]
      ring
    linarith

private lemma part1 (n : ℕ) (v₁ v₂ : Fin n → ℂ) :
    stdMetric v₁ v₂ = stdSymp v₁ (stdJ v₂) ∧
    stdJ (stdJ v₁) = -v₁ ∧
    energyDensity v₁ v₂ = stdSymp v₁ v₂ + stdNormSq (v₁ + stdJ v₂) / 2 ∧
    stdSymp v₁ v₂ ≤ areaDensity v₁ v₂ ∧
    areaDensity v₁ v₂ ≤ energyDensity v₁ v₂ ∧
    ((stdSymp v₁ v₂ = areaDensity v₁ v₂ ∧ areaDensity v₁ v₂ = energyDensity v₁ v₂) ↔
      v₁ + stdJ v₂ = 0) := by
  have h1 := stdMetric_eq_stdSymp_stdJ v₁ v₂
  have h2 := stdJ_stdJ v₁
  have h3 := energyDensity_eq_calibration v₁ v₂
  have hw := wirtinger_sq v₁ v₂
  have h4 : stdSymp v₁ v₂ ≤ areaDensity v₁ v₂ := by
    unfold areaDensity
    by_cases hs : stdSymp v₁ v₂ ≤ 0
    · exact le_trans hs (Real.sqrt_nonneg _)
    · have hs' : 0 < stdSymp v₁ v₂ := lt_of_not_ge hs
      rw [← Real.sqrt_sq hs'.le]
      exact Real.sqrt_le_sqrt (by linarith)
  have h5 : areaDensity v₁ v₂ ≤ energyDensity v₁ v₂ := by
    unfold areaDensity energyDensity
    have he_nn : 0 ≤ (stdNormSq v₁ + stdNormSq v₂) / 2 := by
      have := stdNormSq_nonneg v₁
      have := stdNormSq_nonneg v₂
      linarith
    rw [← Real.sqrt_sq he_nn]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (stdNormSq v₁ - stdNormSq v₂), sq_nonneg (stdMetric v₁ v₂)]
  have h6 : (stdSymp v₁ v₂ = areaDensity v₁ v₂ ∧ areaDensity v₁ v₂ = energyDensity v₁ v₂) ↔
      v₁ + stdJ v₂ = 0 := by
    constructor
    · rintro ⟨ha, hb⟩
      have h0 : stdNormSq (v₁ + stdJ v₂) = 0 := by linarith
      exact (stdNormSq_eq_zero_iff _).mp h0
    · intro hcr
      have h0 : stdNormSq (v₁ + stdJ v₂) = 0 := (stdNormSq_eq_zero_iff _).mpr hcr
      have heq : energyDensity v₁ v₂ = stdSymp v₁ v₂ := by linarith
      exact ⟨by linarith, by linarith⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Section 2: Global area minimization via symplectic calibration -/

private lemma part2 (n : ℕ) (ι : Type*) (s : Finset ι) (w : ι → ℝ) (pts : ι → ℝ × ℝ)
    (u v : ℝ × ℝ → Fin n → ℂ)
    (hu : IsJHolomorphic u Set.univ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsymp : ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS v (pts i)) (partialT v (pts i))) :
    (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i))) ∧
    (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) ≤
      ∑ i ∈ s, w i * areaDensity (partialS v (pts i)) (partialT v (pts i))) := by
  have hcal : ∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcr := hu (pts i) (Set.mem_univ (pts i))
    have heq := ((part1 n (partialS u (pts i)) (partialT u (pts i))).2.2.2.2.2.mpr hcr).1.symm
    rw [heq]
  have hle : ∑ i ∈ s, w i * stdSymp (partialS v (pts i)) (partialT v (pts i)) ≤
      ∑ i ∈ s, w i * areaDensity (partialS v (pts i)) (partialT v (pts i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left
      (part1 n (partialS v (pts i)) (partialT v (pts i))).2.2.2.1 (hw i hi)
  exact ⟨hcal, by linarith⟩

/-! ### Section 3: Harmonicity everywhere and conformal immersion at regular points -/

private noncomputable def stdJCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin n → ℂ)).restrictScalars ℝ

private lemma stdJCLM_apply {n : ℕ} (v : Fin n → ℂ) : stdJCLM n v = stdJ v := by
  funext j
  simp [stdJCLM, stdJ]

private lemma hasFDerivAt_partialS {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    HasFDerivAt (partialS u)
      ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (1, 0)).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (1, 0)).hasFDerivAt).comp p hfd.hasFDerivAt

private lemma hasFDerivAt_partialT {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    HasFDerivAt (partialT u)
      ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (0, 1)).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (0, 1)).hasFDerivAt).comp p hfd.hasFDerivAt

private lemma partialS_partialT_eq {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    partialS (partialT u) p = partialT (partialS u) p := by
  have hST : partialS (partialT u) p = fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) := by
    unfold partialS
    rw [(hasFDerivAt_partialT hu).fderiv]
    rfl
  have hTS : partialT (partialS u) p = fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0) := by
    unfold partialT
    rw [(hasFDerivAt_partialS hu).fderiv]
    rfl
  rw [hST, hTS]
  exact (hu.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma laplacian_eq_zero_of_isJHolomorphic {n : ℕ} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → Fin n → ℂ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hhol : IsJHolomorphic u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    laplacian u p = 0 := by
  have hup : ContDiffAt ℝ 2 u p := hu.contDiffAt (hΩ.mem_nhds hp)
  have hS : DifferentiableAt ℝ (partialS u) p := (hasFDerivAt_partialS hup).differentiableAt
  have hT : DifferentiableAt ℝ (partialT u) p := (hasFDerivAt_partialT hup).differentiableAt
  have hJT : HasFDerivAt (fun q => stdJ (partialT u q))
      ((stdJCLM n).comp (fderiv ℝ (partialT u) p)) p := by
    have heq : (fun q => stdJ (partialT u q)) = (stdJCLM n) ∘ partialT u :=
      funext fun q => (stdJCLM_apply _).symm
    rw [heq]
    exact (stdJCLM n).hasFDerivAt.comp p hT.hasFDerivAt
  have hsum : HasFDerivAt (fun q => partialS u q + stdJ (partialT u q))
      (fderiv ℝ (partialS u) p + (stdJCLM n).comp (fderiv ℝ (partialT u) p)) p :=
    hS.hasFDerivAt.add hJT
  have hzero : HasFDerivAt (fun q => partialS u q + stdJ (partialT u q)) (0 : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ)) p := by
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : Fin n → ℂ) p).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact hhol q hq
  have huniq := hsum.unique hzero
  have h10 : partialS (partialS u) p + stdJ (partialS (partialT u) p) = 0 := by
    have := congrArg (fun L => L (1, 0)) huniq
    simpa [partialS, stdJCLM_apply] using this
  have h01 : partialT (partialS u) p + stdJ (partialT (partialT u) p) = 0 := by
    have := congrArg (fun L => L (0, 1)) huniq
    simpa [partialT, stdJCLM_apply] using this
  have hsymm := partialS_partialT_eq hup
  have hJ01 : stdJ (partialT (partialS u) p) + stdJ (stdJ (partialT (partialT u) p)) = 0 := by
    have h01' : stdJ (partialT (partialS u) p + stdJ (partialT (partialT u) p)) = stdJ 0 :=
      congrArg stdJ h01
    have hadd : stdJ (partialT (partialS u) p + stdJ (partialT (partialT u) p)) =
        stdJ (partialT (partialS u) p) + stdJ (stdJ (partialT (partialT u) p)) := by
      funext j; simp [stdJ, mul_add]
    have h0 : stdJ (0 : Fin n → ℂ) = 0 := by funext j; simp [stdJ]
    rw [hadd, h0] at h01'
    exact h01'
  rw [stdJ_stdJ, ← hsymm] at hJ01
  have hsub : partialS (partialS u) p + partialT (partialT u) p =
      (partialS (partialS u) p + stdJ (partialS (partialT u) p)) -
      (stdJ (partialS (partialT u) p) + -partialT (partialT u) p) := by
    abel
  unfold laplacian
  rw [hsub, h10, hJ01, sub_self]

private lemma part3 (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hhol : IsJHolomorphic u Ω)
    (p : ℝ × ℝ) (hp : p ∈ Ω) :
    laplacian u p = 0 ∧
    stdNormSq (partialS u p) = stdNormSq (partialT u p) ∧
    stdMetric (partialS u p) (partialT u p) = 0 ∧
    (fderiv ℝ u p ≠ 0 →
      Function.Injective (fderiv ℝ u p) ∧ 0 < stdNormSq (partialS u p)) := by
  have hlap := laplacian_eq_zero_of_isJHolomorphic hΩ hu hhol hp
  have hcr : partialS u p = -stdJ (partialT u p) := eq_neg_of_add_eq_zero_left (hhol p hp)
  have hnorm : stdNormSq (partialS u p) = stdNormSq (partialT u p) := by
    rw [hcr, stdNormSq_neg, stdNormSq_stdJ]
  have hortho : stdMetric (partialS u p) (partialT u p) = 0 := by
    rw [hcr]
    have hneg : stdMetric (-stdJ (partialT u p)) (partialT u p) =
        -stdMetric (stdJ (partialT u p)) (partialT u p) := by
      have := stdMetric_smul_left (-1 : ℝ) (stdJ (partialT u p)) (partialT u p)
      simpa using this
    rw [hneg, stdMetric_stdJ_left, stdSymp_self, neg_zero]
  refine ⟨hlap, hnorm, hortho, fun hne => ?_⟩
  have hpos : 0 < stdNormSq (partialS u p) := by
    by_contra hle
    have h0 : stdNormSq (partialS u p) = 0 := le_antisymm (not_lt.mp hle) (stdNormSq_nonneg _)
    have hS0 : partialS u p = 0 := (stdNormSq_eq_zero_iff _).mp h0
    have hT0 : partialT u p = 0 := (stdNormSq_eq_zero_iff _).mp (hnorm.symm.trans h0)
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    change v.1 • partialS u p + v.2 • partialT u p = 0
    rw [hS0, hT0, smul_zero, smul_zero, add_zero]
  refine ⟨?_, hpos⟩
  intro v w hvw
  have hdiff : fderiv ℝ u p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  let d := v - w
  have hd : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hcomb : d.1 • partialS u p + d.2 • partialT u p = 0 := by
    have := hdiff
    change fderiv ℝ u p d = 0 at this
    rw [hd, map_add, map_smul, map_smul] at this
    exact this
  have hsq : (d.1 ^ 2 + d.2 ^ 2) * stdNormSq (partialS u p) = 0 := by
    have h0 : stdNormSq (d.1 • partialS u p + d.2 • partialT u p) = 0 := by
      rw [hcomb, (stdNormSq_eq_zero_iff 0).mpr rfl]
    rw [stdNormSq_add, stdNormSq_smul, stdNormSq_smul, stdMetric_smul_left, stdMetric_smul_right,
      hortho, ← hnorm] at h0
    linarith
  have hd2 : d.1 ^ 2 + d.2 ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_right hpos.ne'
  have hd1 : d.1 = 0 := by nlinarith
  have hd2' : d.2 = 0 := by nlinarith
  have hd0 : v - w = 0 := Prod.ext hd1 hd2'
  exact sub_eq_zero.mp hd0

/-! ### Section 4: Radial monotonicity divergence inequality across critical points -/

private lemma hasFDerivAt_stdMetric {n : ℕ} {f g : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    {df dg : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ)}
    (hf : HasFDerivAt f df p) (hg : HasFDerivAt g dg p) :
    HasFDerivAt (fun q => stdMetric (f q) (g q))
      (∑ j : Fin n,
        (((f p j).re • (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp dg)) +
          (g p j).re • (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp df))) +
         ((f p j).im • (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp dg)) +
          (g p j).im • (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp df))))) p := by
  unfold stdMetric
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hfj : HasFDerivAt (fun q => f q j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp df) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.comp p hf
  have hgj : HasFDerivAt (fun q => g q j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp dg) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.comp p hg
  have hre := (Complex.reCLM.hasFDerivAt.comp p hfj).mul (Complex.reCLM.hasFDerivAt.comp p hgj)
  have him := (Complex.imCLM.hasFDerivAt.comp p hfj).mul (Complex.imCLM.hasFDerivAt.comp p hgj)
  exact hre.add him

private lemma fderiv_stdMetric_apply {n : ℕ} {f g : ℝ × ℝ → Fin n → ℂ} {p v : ℝ × ℝ}
    {df dg : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ)}
    (hf : HasFDerivAt f df p) (hg : HasFDerivAt g dg p) :
    fderiv ℝ (fun q => stdMetric (f q) (g q)) p v =
      stdMetric (df v) (g p) + stdMetric (f p) (dg v) := by
  rw [(hasFDerivAt_stdMetric hf hg).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  unfold stdMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((f p j).re * (dg v j).re + (g p j).re * (df v j).re) +
      ((f p j).im * (dg v j).im + (g p j).im * (df v j).im) = _
  ring

private lemma part4 (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ) (χ : ℝ → ℝ)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hhol : IsJHolomorphic u Ω)
    (hχ : ContDiff ℝ 1 χ) (hχ' : ∀ τ : ℝ, deriv χ τ ≤ 0)
    (p : ℝ × ℝ) (hp : p ∈ Ω) :
    let Fs : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)
    let Ft : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)
    (scalarPartialS Fs p + scalarPartialT Ft p =
      2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
      2 * deriv χ (stdNormSq (u p)) *
        ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2)) ∧
    (2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
        areaDensity (partialS u p) (partialT u p) ≤
      scalarPartialS Fs p + scalarPartialT Ft p) := by
  intro Fs Ft
  have hup : ContDiffAt ℝ 2 u p := hu.contDiffAt (hΩ.mem_nhds hp)
  have hdu : HasFDerivAt u (fderiv ℝ u p) p :=
    (hup.differentiableAt (by norm_num)).hasFDerivAt
  have hdS : HasFDerivAt (partialS u) (fderiv ℝ (partialS u) p) p :=
    (hasFDerivAt_partialS hup).differentiableAt.hasFDerivAt
  have hdT : HasFDerivAt (partialT u) (fderiv ℝ (partialT u) p) p :=
    (hasFDerivAt_partialT hup).differentiableAt.hasFDerivAt
  have hd_norm : DifferentiableAt ℝ (fun q => stdNormSq (u q)) p :=
    (hasFDerivAt_stdMetric hdu hdu).differentiableAt
  have hχ_at : HasDerivAt χ (deriv χ (stdNormSq (u p))) (stdNormSq (u p)) :=
    (hχ.differentiable one_ne_zero (stdNormSq (u p))).hasDerivAt
  have hd_chi : HasFDerivAt (fun q => χ (stdNormSq (u q)))
      (deriv χ (stdNormSq (u p)) • fderiv ℝ (fun q => stdNormSq (u q)) p) p :=
    hχ_at.comp_hasFDerivAt p hd_norm.hasFDerivAt
  have hd_mS : DifferentiableAt ℝ (fun q => stdMetric (partialS u q) (u q)) p :=
    (hasFDerivAt_stdMetric hdS hdu).differentiableAt
  have hd_mT : DifferentiableAt ℝ (fun q => stdMetric (partialT u q) (u q)) p :=
    (hasFDerivAt_stdMetric hdT hdu).differentiableAt
  have hFs : scalarPartialS Fs p =
      deriv χ (stdNormSq (u p)) * (2 * stdMetric (partialS u p) (u p)) *
        stdMetric (partialS u p) (u p) +
      χ (stdNormSq (u p)) *
        (stdMetric (partialS (partialS u) p) (u p) + stdNormSq (partialS u p)) := by
    unfold scalarPartialS Fs
    rw [(hd_chi.fun_mul hd_mS.hasFDerivAt).fderiv]
    change χ (stdNormSq (u p)) * fderiv ℝ (fun q => stdMetric (partialS u q) (u q)) p (1, 0) +
      stdMetric (partialS u p) (u p) *
        (deriv χ (stdNormSq (u p)) * fderiv ℝ (fun q => stdNormSq (u q)) p (1, 0)) = _
    have h1 : fderiv ℝ (fun q => stdNormSq (u q)) p (1, 0) =
        2 * stdMetric (partialS u p) (u p) := by
      unfold stdNormSq
      rw [fderiv_stdMetric_apply hdu hdu, stdMetric_symm (u p)]
      change stdMetric (partialS u p) (u p) + stdMetric (partialS u p) (u p) = _
      ring
    have h2 : fderiv ℝ (fun q => stdMetric (partialS u q) (u q)) p (1, 0) =
        stdMetric (partialS (partialS u) p) (u p) + stdNormSq (partialS u p) := by
      rw [fderiv_stdMetric_apply hdS hdu]
      rfl
    rw [h1, h2]
    ring
  have hFt : scalarPartialT Ft p =
      deriv χ (stdNormSq (u p)) * (2 * stdMetric (partialT u p) (u p)) *
        stdMetric (partialT u p) (u p) +
      χ (stdNormSq (u p)) *
        (stdMetric (partialT (partialT u) p) (u p) + stdNormSq (partialT u p)) := by
    unfold scalarPartialT Ft
    rw [(hd_chi.fun_mul hd_mT.hasFDerivAt).fderiv]
    change χ (stdNormSq (u p)) * fderiv ℝ (fun q => stdMetric (partialT u q) (u q)) p (0, 1) +
      stdMetric (partialT u p) (u p) *
        (deriv χ (stdNormSq (u p)) * fderiv ℝ (fun q => stdNormSq (u q)) p (0, 1)) = _
    have h1 : fderiv ℝ (fun q => stdNormSq (u q)) p (0, 1) =
        2 * stdMetric (partialT u p) (u p) := by
      unfold stdNormSq
      rw [fderiv_stdMetric_apply hdu hdu, stdMetric_symm (u p)]
      change stdMetric (partialT u p) (u p) + stdMetric (partialT u p) (u p) = _
      ring
    have h2 : fderiv ℝ (fun q => stdMetric (partialT u q) (u q)) p (0, 1) =
        stdMetric (partialT (partialT u) p) (u p) + stdNormSq (partialT u p) := by
      rw [fderiv_stdMetric_apply hdT hdu]
      rfl
    rw [h1, h2]
    ring
  have hp3 := part3 n Ω u hΩ hu hhol p hp
  have hlap : laplacian u p = 0 := hp3.1
  have hcr : partialS u p + stdJ (partialT u p) = 0 := hhol p hp
  have hdA : areaDensity (partialS u p) (partialT u p) =
      energyDensity (partialS u p) (partialT u p) :=
    ((part1 n (partialS u p) (partialT u p)).2.2.2.2.2.mpr hcr).2
  have hdiv_eq : scalarPartialS Fs p + scalarPartialT Ft p =
      2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
      2 * deriv χ (stdNormSq (u p)) *
        ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) := by
    rw [hFs, hFt, hdA]
    unfold energyDensity
    have hlap_m : stdMetric (partialS (partialS u) p) (u p) +
        stdMetric (partialT (partialT u) p) (u p) = 0 := by
      rw [← stdMetric_add_left]
      change stdMetric (laplacian u p) (u p) = 0
      rw [hlap, stdMetric_zero_left]
    linear_combination χ (stdNormSq (u p)) * hlap_m
  refine ⟨hdiv_eq, ?_⟩
  have hrad : (stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2 ≤
      stdNormSq (u p) * areaDensity (partialS u p) (partialT u p) := by
    have hcr' : partialS u p = -stdJ (partialT u p) := eq_neg_of_add_eq_zero_left hcr
    have hms : stdMetric (partialS u p) (u p) = -stdSymp (partialT u p) (u p) := by
      rw [hcr']
      have := stdMetric_smul_left (-1 : ℝ) (stdJ (partialT u p)) (u p)
      simpa [stdMetric_stdJ_left] using this
    rw [hms, neg_sq]
    have hw := wirtinger_sq (partialT u p) (u p)
    have harea : areaDensity (partialS u p) (partialT u p) = stdNormSq (partialT u p) := by
      rw [hdA]
      unfold energyDensity
      linarith [hp3.2.1]
    rw [harea]
    linarith
  have hneg : 2 * deriv χ (stdNormSq (u p)) ≤ 0 := by linarith [hχ' (stdNormSq (u p))]
  rw [hdiv_eq]
  nlinarith

/-! ### Section 5: Explicit branched holomorphic curve `z ↦ (z², z³)` -/

private lemma hasFDerivAt_prodToComplex (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ))
      Complex.equivRealProdCLM.symm.toContinuousLinearMap p := by
  have heq : (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) =
      fun q => Complex.equivRealProdCLM.symm.toContinuousLinearMap q := by
    funext q
    exact Complex.ext rfl rfl
  rw [heq]
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt

private lemma hasFDerivAt_cuspCurve (p : ℝ × ℝ) :
    HasFDerivAt cuspCurve
      (ContinuousLinearMap.pi fun j : Fin 2 =>
        if j = 0 then
          ((2 : ℂ) * (⟨p.1, p.2⟩ : ℂ)) • Complex.equivRealProdCLM.symm.toContinuousLinearMap
        else
          ((3 : ℂ) * (⟨p.1, p.2⟩ : ℂ) ^ 2) • Complex.equivRealProdCLM.symm.toContinuousLinearMap) p := by
  rw [hasFDerivAt_pi]
  intro j
  have hz := hasFDerivAt_prodToComplex p
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, cuspCurve]
    refine (hz.pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [nsmul_eq_mul, mul_assoc]
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, cuspCurve]
    refine (hz.pow 3).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [nsmul_eq_mul, mul_assoc]

private lemma part5 :
    ContDiff ℝ 2 cuspCurve ∧
    IsJHolomorphic cuspCurve Set.univ ∧
    cuspCurve (0, 0) = 0 ∧
    fderiv ℝ cuspCurve (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ,
      areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
        4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
      stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3) ∧
    (∃ A : ℝ → ℝ,
      A 0 = 0 ∧
      (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
      (∀ R : ℝ, 0 < R →
        A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
        2 * (R ^ 4 + R ^ 6) ≤ A R ∧
        R ^ 4 + R ^ 6 < A R)) := by
  have hcont : ContDiff ℝ 2 cuspCurve := by
    rw [contDiff_pi]
    intro j
    have hz : ContDiff ℝ 2 (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) := by
      have heq : (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) =
          fun q => Complex.equivRealProdCLM.symm.toContinuousLinearMap q := by
        funext q; exact Complex.ext rfl rfl
      rw [heq]
      exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, cuspCurve]
      exact hz.pow 2
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, cuspCurve]
      exact hz.pow 3
  have hS_val : ∀ p : ℝ × ℝ, partialS cuspCurve p =
      fun j : Fin 2 => if j = 0 then (2 : ℂ) * ⟨p.1, p.2⟩ else (3 : ℂ) * (⟨p.1, p.2⟩ : ℂ) ^ 2 := by
    intro p
    unfold partialS
    rw [(hasFDerivAt_cuspCurve p).fderiv]
    funext j
    have h10 : Complex.equivRealProdCLM.symm.toContinuousLinearMap (1, 0) = (1 : ℂ) :=
      Complex.ext rfl rfl
    fin_cases j <;> simp [h10]
  have hT_val : ∀ p : ℝ × ℝ, partialT cuspCurve p =
      fun j : Fin 2 =>
        if j = 0 then (2 : ℂ) * ⟨p.1, p.2⟩ * Complex.I
        else (3 : ℂ) * (⟨p.1, p.2⟩ : ℂ) ^ 2 * Complex.I := by
    intro p
    unfold partialT
    rw [(hasFDerivAt_cuspCurve p).fderiv]
    funext j
    have h01 : Complex.equivRealProdCLM.symm.toContinuousLinearMap (0, 1) = Complex.I :=
      Complex.ext rfl rfl
    fin_cases j <;> simp [h01, mul_assoc]
  have hhol : IsJHolomorphic cuspCurve Set.univ := by
    intro p _
    rw [hS_val p, hT_val p]
    funext j
    fin_cases j
    · simp only [Pi.add_apply, stdJ, Fin.zero_eta, ↓reduceIte, Pi.zero_apply]
      linear_combination (2 * (⟨p.1, p.2⟩ : ℂ)) * Complex.I_mul_I
    · simp only [Pi.add_apply, stdJ, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply]
      linear_combination (3 * (⟨p.1, p.2⟩ : ℂ) ^ 2) * Complex.I_mul_I
  have h0 : cuspCurve (0, 0) = 0 := by
    funext j
    have hz0 : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := Complex.ext rfl rfl
    fin_cases j <;> simp [cuspCurve, hz0]
  have hcrit : fderiv ℝ cuspCurve (0, 0) = 0 := by
    rw [(hasFDerivAt_cuspCurve (0, 0)).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    funext j
    have hz0 : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := Complex.ext rfl rfl
    fin_cases j <;> simp [hz0]
  have hdens : ∀ p : ℝ × ℝ,
      areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
        4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
      stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
    intro p
    have hdA : areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
        stdNormSq (partialS cuspCurve p) := by
      have hcr := hhol p (Set.mem_univ p)
      have heq := ((part1 2 (partialS cuspCurve p) (partialT cuspCurve p)).2.2.2.2.2.mpr hcr).2
      have hnorm : stdNormSq (partialS cuspCurve p) = stdNormSq (partialT cuspCurve p) := by
        have hcr' : partialS cuspCurve p = -stdJ (partialT cuspCurve p) :=
          eq_neg_of_add_eq_zero_left hcr
        rw [hcr', stdNormSq_neg, stdNormSq_stdJ]
      rw [heq]
      unfold energyDensity
      linarith
    constructor
    · rw [hdA, hS_val p]
      unfold stdNormSq stdMetric
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sq,
        Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    · unfold stdNormSq stdMetric cuspCurve
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, pow_succ,
        pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      ring
  have hint : ∃ A : ℝ → ℝ,
      A 0 = 0 ∧
      (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
      (∀ R : ℝ, 0 < R →
        A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
        2 * (R ^ 4 + R ^ 6) ≤ A R ∧
        R ^ 4 + R ^ 6 < A R) := by
    refine ⟨fun x => 2 * x ^ 4 + 3 * x ^ 6, by norm_num, fun r => ?_, fun R hR => ?_⟩
    · have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 4 + 3 * x ^ 6)
          (2 * (4 * r ^ (4 - 1)) + 3 * (6 * r ^ (6 - 1))) r :=
        ((hasDerivAt_pow 4 r).const_mul 2).add ((hasDerivAt_pow 6 r).const_mul 3)
      convert h1 using 1
      ring
    · have hR4 : 0 < R ^ 4 := pow_pos hR 4
      have hR6 : 0 < R ^ 6 := pow_pos hR 6
      exact ⟨rfl, by linarith, by linarith⟩
  exact ⟨hcont, hhol, h0, hcrit, hdens, hint⟩

end OMA.P_mo_107468

theorem OMA.solution : type_of% @OMA.S_mo_107468.main :=
  ⟨OMA.P_mo_107468.part1,
   OMA.P_mo_107468.part2,
   OMA.P_mo_107468.part3,
   OMA.P_mo_107468.part4,
   OMA.P_mo_107468.part5⟩
