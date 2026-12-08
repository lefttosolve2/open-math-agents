import OMAStatements.S_mo_489722
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disproof of MathOverflow 489722

We construct the smooth compact connected `6`-manifold `M = S^4 × S^2`, the closed compact
nonempty subset `D = S^3 × S^2 = {(p, q) | p_4 = 0}` whose complement `M \ D` is homotopy
equivalent to the finite `2`-dimensional CW complex `S^2 ⊔ S^2`, the trivial principal
`SU(2)`-bundle `P`, smooth connections `nabla1 = d` (flat everywhere) and
`nabla2 = d + chi(p_4) g⁻¹ dg` (flat outside `{|p_4| < 1/2}`), and the degree-`1` gauge
transformation `g(p, q) = quatToSU2((p_0, p_1, p_2, p_3) / sqrt(1 - p_4^2))` on
`{|p_4| < 1/2}` conjugating `nabla1` to `nabla2` on `{|p_4| < 1/4}`.

Any global smooth gauge transformation `gbar` conjugating `nabla1` to `nabla2` on an open
neighborhood `W ⊆ U` of `D` satisfies `gbar = c * g` on a collar around `D` for a constant
`c ∈ SU(2)`. Pulling back via stereographic projection `ℝ^4 → S^4` gives a `C^2` map
`a : ℝ^4 → S^3` equal to `y ↦ y / ‖y‖` for `‖y‖ ≥ 1`. Comparing with the `C^2` map
`b(y) = y / sqrt(‖y‖^2 + phi(‖y‖^2))` via the `4`-dimensional Piola identity and iterated
`1`-dimensional fundamental theorem of calculus on `[-2, 2]^4` gives
`0 = ∫ det(Da) = ∫ det(Db) > 0`, contradiction.
-/

open scoped Manifold ContDiff
open OMA.S_mo_489722

section

/-! ### Section 1: Elementary `Fin`, `MatC 2`, `SU(2)`, and `su(2)` helpers -/

private abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev S4 : Type := Metric.sphere (0 : E5) 1
private abbrev S2 : Type := Metric.sphere (0 : E3) 1
private abbrev M6 : Type := S4 × S2
private abbrev Vec4 : Type := Fin 4 → ℝ

private lemma matMul2_apply (A B : MatC 2) (i j : Fin 2) :
    matMul A B i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [matMul, Fin.sum_univ_two]

private lemma matMul2_assoc (A B C : MatC 2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; simp only [matMul2_apply]; ring

private lemma matMul2_one (A : MatC 2) : matMul A (matOne 2) = A := by
  funext i j
  match j with
  | ⟨0, _⟩ => simp [matMul2_apply, matOne]
  | ⟨1, _⟩ => simp [matMul2_apply, matOne]

private lemma one_matMul2 (A : MatC 2) : matMul (matOne 2) A = A := by
  funext i j
  match i with
  | ⟨0, _⟩ => simp [matMul2_apply, matOne]
  | ⟨1, _⟩ => simp [matMul2_apply, matOne]

private lemma matMul2_zero (A : MatC 2) : matMul A 0 = 0 := by
  funext i j; simp [matMul2_apply]

private lemma zero_matMul2 (A : MatC 2) : matMul 0 A = 0 := by
  funext i j; simp [matMul2_apply]

private lemma matMul2_add (A B C : MatC 2) :
    matMul A (B + C) = matMul A B + matMul A C := by
  funext i j; simp only [matMul2_apply, Pi.add_apply]; ring

private lemma add_matMul2 (A B C : MatC 2) :
    matMul (A + B) C = matMul A C + matMul B C := by
  funext i j; simp only [matMul2_apply, Pi.add_apply]; ring

private lemma matMul2_smul (r : ℝ) (A B : MatC 2) :
    matMul A (r • B) = r • matMul A B := by
  funext i j; simp only [matMul2_apply, Pi.smul_apply, Complex.real_smul]; ring

private lemma smul_matMul2 (r : ℝ) (A B : MatC 2) :
    matMul (r • A) B = r • matMul A B := by
  funext i j; simp only [matMul2_apply, Pi.smul_apply, Complex.real_smul]; ring

private lemma matConjT2_one : matConjT (matOne 2) = matOne 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [matConjT, matOne]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [matConjT, matOne]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [matConjT, matOne]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [matConjT, matOne]

private lemma matConjT2_add (A B : MatC 2) :
    matConjT (A + B) = matConjT A + matConjT B := by
  funext i j; simp [matConjT]

private lemma matConjT2_smul (r : ℝ) (A : MatC 2) :
    matConjT (r • A) = r • matConjT A := by
  funext i j; simp [matConjT, Complex.real_smul]

private lemma matConjT2_matMul (A B : MatC 2) :
    matConjT (matMul A B) = matMul (matConjT B) (matConjT A) := by
  funext i j; simp [matConjT, matMul2_apply, star_add, star_mul, mul_comm]

private lemma isSU2_one : IsSU 2 (matOne 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matConjT2_one, matMul2_one]
  · rw [matConjT2_one, matMul2_one]
  · simp [Matrix.det_fin_two, matOne]

private lemma isSU2_conjT {A : MatC 2} (hA : IsSU 2 A) : IsSU 2 (matConjT A) := by
  rcases hA with ⟨h1, h2, h3⟩
  have hcc : matConjT (matConjT A) = A := by funext i j; simp [matConjT]
  refine ⟨by rw [hcc]; exact h2, by rw [hcc]; exact h1, ?_⟩
  have hdet : (Matrix.of (matConjT A)).det = star (Matrix.of A).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, matConjT, star_sub, star_mul]
    ring
  rw [hdet, h3, star_one]

private lemma isSU2_mul {A B : MatC 2} (hA : IsSU 2 A) (hB : IsSU 2 B) :
    IsSU 2 (matMul A B) := by
  rcases hA with ⟨hA1, hA2, hAd⟩
  rcases hB with ⟨hB1, hB2, hBd⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [matConjT2_matMul, matMul2_assoc, ← matMul2_assoc (matConjT A), hA1, one_matMul2, hB1]
  · rw [matConjT2_matMul, matMul2_assoc, ← matMul2_assoc B, hB2, one_matMul2, hA2]
  · have hmul : Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
      ext i j; simp [matMul, Matrix.mul_apply]
    rw [hmul, Matrix.det_mul, hAd, hBd, mul_one]

private lemma isLieSU2_zero : IsLieSU 2 0 := by
  refine ⟨by funext i j; simp [matConjT], by simp [Matrix.trace, Matrix.diag]⟩

private lemma isLieSU2_smul (r : ℝ) {X : MatC 2} (hX : IsLieSU 2 X) :
    IsLieSU 2 (r • X) := by
  rcases hX with ⟨h1, h2⟩
  refine ⟨by rw [matConjT2_smul, ← smul_add, h1, smul_zero], ?_⟩
  have ht : (Matrix.of (r • X)).trace = (r : ℂ) * (Matrix.of X).trace := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.real_smul]; ring
  rw [ht, h2, mul_zero]

private def sqNorm4 (u : Vec4) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2

private lemma sqNorm4_nonneg (u : Vec4) : 0 ≤ sqNorm4 u := by
  unfold sqNorm4; positivity

private def quatToSU2 (u : Vec4) : MatC 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨u 0, u 1⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨u 2, u 3⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨-u 2, u 3⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨u 0, -u 1⟩

private def su2ToQuat (A : MatC 2) : Vec4
  | ⟨0, _⟩ => (A 0 0).re
  | ⟨1, _⟩ => (A 0 0).im
  | ⟨2, _⟩ => (A 0 1).re
  | ⟨3, _⟩ => (A 0 1).im

private lemma su2ToQuat_quatToSU2 (u : Vec4) : su2ToQuat (quatToSU2 u) = u := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private lemma quatToSU2_isSU (u : Vec4) (hu : sqNorm4 u = 1) : IsSU 2 (quatToSU2 u) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := hu
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      apply Complex.ext <;> simp [matMul2_apply, matConjT, matOne, quatToSU2] <;> linarith
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      apply Complex.ext <;> simp [matMul2_apply, matConjT, matOne, quatToSU2] <;> linarith
  · apply Complex.ext <;> simp [Matrix.det_fin_two, quatToSU2] <;> linarith

private lemma su2ToQuat_sqNorm4 (A : MatC 2) (hA : IsSU 2 A) : sqNorm4 (su2ToQuat A) = 1 := by
  have h00 := congr_fun (congr_fun hA.2.1 0) 0
  have hre := congr_arg Complex.re h00
  simp only [matMul2_apply, matConjT, matOne, if_true, Complex.one_re,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
  unfold sqNorm4 su2ToQuat; linarith

private lemma quatToSU2_tangent_isLieSU (u w : Vec4)
    (horth : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 = 0) :
    IsLieSU 2 (matMul (matConjT (quatToSU2 u)) (quatToSU2 w)) := by
  refine ⟨?_, ?_⟩
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      apply Complex.ext <;> simp [matMul2_apply, matConjT, quatToSU2] <;> linarith
  · apply Complex.ext <;>
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matMul2_apply, matConjT, quatToSU2] <;>
      linarith

private def quatToSU2LM : Vec4 →ₗ[ℝ] MatC 2 where
  toFun := quatToSU2
  map_add' u v := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      apply Complex.ext <;> simp [quatToSU2] <;> ring
  map_smul' r u := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      apply Complex.ext <;> simp [quatToSU2, Complex.real_smul]

private def su2ToQuatLM : MatC 2 →ₗ[ℝ] Vec4 where
  toFun := su2ToQuat
  map_add' A B := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [su2ToQuat]
  map_smul' r A := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [su2ToQuat, Complex.real_smul]

private noncomputable def quatToSU2CLM : Vec4 →L[ℝ] MatC 2 :=
  quatToSU2LM.toContinuousLinearMap

private noncomputable def su2ToQuatCLM : MatC 2 →L[ℝ] Vec4 :=
  su2ToQuatLM.toContinuousLinearMap

private def matConjTLM : MatC 2 →ₗ[ℝ] MatC 2 where
  toFun := matConjT
  map_add' := matConjT2_add
  map_smul' := matConjT2_smul

private noncomputable def matConjTCLM : MatC 2 →L[ℝ] MatC 2 :=
  matConjTLM.toContinuousLinearMap

private noncomputable def matMulCLM : MatC 2 →L[ℝ] MatC 2 →L[ℝ] MatC 2 :=
  (LinearMap.mk₂ ℝ matMul add_matMul2 smul_matMul2 matMul2_add matMul2_smul).mkContinuous₂
    16 (fun A B => by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      change ‖matMul A B i j‖ ≤ 16 * ‖A‖ * ‖B‖
      rw [matMul2_apply]
      have hA0 : ‖A i 0‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) 0).trans (norm_le_pi_norm A i)
      have hA1 : ‖A i 1‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) 1).trans (norm_le_pi_norm A i)
      have hB0 : ‖B 0 j‖ ≤ ‖B‖ := (norm_le_pi_norm (B 0) j).trans (norm_le_pi_norm B 0)
      have hB1 : ‖B 1 j‖ ≤ ‖B‖ := (norm_le_pi_norm (B 1) j).trans (norm_le_pi_norm B 1)
      have h0 : ‖A i 0 * B 0 j‖ ≤ ‖A‖ * ‖B‖ := by
        rw [norm_mul]; exact mul_le_mul hA0 hB0 (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖A i 1 * B 1 j‖ ≤ ‖A‖ * ‖B‖ := by
        rw [norm_mul]; exact mul_le_mul hA1 hB1 (norm_nonneg _) (norm_nonneg _)
      calc ‖A i 0 * B 0 j + A i 1 * B 1 j‖
          ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add h0 h1
        _ ≤ 16 * ‖A‖ * ‖B‖ := by nlinarith [norm_nonneg A, norm_nonneg B])

private lemma hasFDerivAt_matMul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → MatC 2} {f' g' : E →L[ℝ] MatC 2} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => matMul (f y) (g y))
      ((matMulCLM.flip (g x)).comp f' + (matMulCLM (f x)).comp g') x := by
  have hb := (matMulCLM.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  have heq : (matMulCLM.isBoundedBilinearMap.deriv (f x, g x)).comp (f'.prod g') =
      (matMulCLM.flip (g x)).comp f' + (matMulCLM (f x)).comp g' := by
    ext v i j
    change matMul (f x) (g' v) i j + matMul (f' v) (g x) i j =
      matMul (f' v) (g x) i j + matMul (f x) (g' v) i j
    ring
  rw [heq] at hb
  exact hb

private lemma contDiffAt_matMul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → MatC 2} {x : E} {m : ℕ∞ω}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y => matMul (f y) (g y)) x :=
  (matMulCLM.isBoundedBilinearMap.contDiff.contDiffAt).comp x (hf.prodMk hg)

/-! ### Section 2: Ambient smooth bump `chi`, gauge map `gAmb`, and `1`-form `A2Amb` -/

private noncomputable def bumpObj : ContDiffBump (0 : ℝ) where
  rIn := 1 / 3
  rOut := 5 / 12
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def chi (t : ℝ) : ℝ := bumpObj t

private lemma contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) chi :=
  bumpObj.contDiff

private lemma chi_eq_one {t : ℝ} (ht : |t| ≤ 1 / 3) : chi t = 1 :=
  bumpObj.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

private lemma chi_eq_zero {t : ℝ} (ht : 5 / 12 ≤ |t|) : chi t = 0 :=
  bumpObj.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; exact ht)

private def r4Sq (p : E5) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

private lemma e5_norm_sq (p : E5) : ‖p‖ ^ 2 = r4Sq p + p 4 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs, r4Sq]

private lemma s4_r4Sq (p : S4) : r4Sq p.1 + p.1 4 ^ 2 = 1 := by
  have hp : ‖p.1‖ = 1 := by
    have h2 := p.2; rw [Metric.mem_sphere, dist_zero_right] at h2; exact h2
  have h := e5_norm_sq p.1
  rw [hp, one_pow] at h
  exact h.symm

private lemma continuous_e5_coord (i : Fin 5) : Continuous (fun p : E5 => p i) :=
  (EuclideanSpace.proj i).continuous

private lemma contDiff_e5_coord (i : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E5 => p i) :=
  (EuclideanSpace.proj i : E5 →L[ℝ] ℝ).contDiff

private lemma contDiff_r4Sq : ContDiff ℝ (⊤ : ℕ∞) r4Sq :=
  ((((contDiff_e5_coord 0).pow 2).add ((contDiff_e5_coord 1).pow 2)).add
    ((contDiff_e5_coord 2).pow 2)).add ((contDiff_e5_coord 3).pow 2)

private noncomputable def uVec (p : E5) : Vec4 :=
  fun i => p i.castSucc / Real.sqrt (r4Sq p)

private lemma uVec_sqNorm4 {p : E5} (hp : 0 < r4Sq p) : sqNorm4 (uVec p) = 1 := by
  unfold sqNorm4 uVec
  simp only [Fin.castSucc_zero, Fin.castSucc_one, div_pow, Real.sq_sqrt hp.le]
  have hne : r4Sq p ≠ 0 := hp.ne'
  have h2 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
  have h3 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
  rw [h2, h3]
  unfold r4Sq at hne ⊢
  field_simp [hne]

private lemma contDiffAt_uVec {p : E5} (hp : 0 < r4Sq p) : ContDiffAt ℝ (⊤ : ℕ∞) uVec p := by
  refine contDiffAt_pi.2 (fun i => ?_)
  exact (contDiff_e5_coord i.castSucc).contDiffAt.div
    (contDiff_r4Sq.contDiffAt.sqrt hp.ne') (Real.sqrt_pos.2 hp).ne'

private noncomputable def gAmb (x : E5 × E3) : MatC 2 :=
  quatToSU2 (uVec x.1)

private lemma gAmb_isSU {x : E5 × E3} (hx : 0 < r4Sq x.1) : IsSU 2 (gAmb x) :=
  quatToSU2_isSU _ (uVec_sqNorm4 hx)

private lemma contDiffAt_gAmb {x : E5 × E3} (hx : 0 < r4Sq x.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) gAmb x :=
  quatToSU2CLM.contDiff.contDiffAt.comp x ((contDiffAt_uVec hx).comp x contDiffAt_fst)

private lemma gAmb_fderiv_isLieSU {x : E5 × E3} (hx : 0 < r4Sq x.1) (v : E5 × E3) :
    IsLieSU 2 (matMul (matConjT (gAmb x)) (fderiv ℝ gAmb x v)) := by
  have hu : DifferentiableAt ℝ uVec x.1 :=
    (contDiffAt_uVec hx).differentiableAt (by simp)
  have hgu : fderiv ℝ gAmb x v = quatToSU2 (fderiv ℝ uVec x.1 v.1) := by
    have h1 : HasFDerivAt (fun z : E5 × E3 => uVec z.1)
        ((fderiv ℝ uVec x.1).comp (ContinuousLinearMap.fst ℝ E5 E3)) x :=
      hu.hasFDerivAt.comp x hasFDerivAt_fst
    have h2 : HasFDerivAt gAmb
        (quatToSU2CLM.comp ((fderiv ℝ uVec x.1).comp (ContinuousLinearMap.fst ℝ E5 E3))) x :=
      quatToSU2CLM.hasFDerivAt.comp x h1
    rw [h2.fderiv]; rfl
  rw [hgu]
  apply quatToSU2_tangent_isLieSU
  have hopen : IsOpen {q : E5 | 0 < r4Sq q} :=
    isOpen_lt continuous_const contDiff_r4Sq.continuous
  have hconst : (fun q : E5 => sqNorm4 (uVec q)) =ᶠ[nhds x.1] fun _ => 1 := by
    filter_upwards [hopen.mem_nhds hx] with q hq
    exact uVec_sqNorm4 hq
  have hsq_deriv : ∀ i : Fin 4,
      HasFDerivAt (fun q : E5 => uVec q i ^ 2)
        ((2 * uVec x.1 i) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
            (fderiv ℝ uVec x.1))) x.1 := by
    intro i
    have hi : HasFDerivAt (fun q : E5 => uVec q i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
          (fderiv ℝ uVec x.1)) x.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp
        x.1 hu.hasFDerivAt
    have hp2 := hi.pow 2
    have hsc : (2 : ℕ) • uVec x.1 i ^ (2 - 1) = 2 * uVec x.1 i := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rwa [hsc] at hp2
  have hsum : HasFDerivAt (fun q : E5 => sqNorm4 (uVec q))
      ((2 * uVec x.1 0) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
            (fderiv ℝ uVec x.1)) +
       (2 * uVec x.1 1) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
            (fderiv ℝ uVec x.1)) +
       (2 * uVec x.1 2) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).comp
            (fderiv ℝ uVec x.1)) +
       (2 * uVec x.1 3) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
            (fderiv ℝ uVec x.1))) x.1 :=
    (((hsq_deriv 0).add (hsq_deriv 1)).add (hsq_deriv 2)).add (hsq_deriv 3)
  have hzero : fderiv ℝ (fun q : E5 => sqNorm4 (uVec q)) x.1 = 0 := by
    rw [hconst.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have hev := congr_arg (fun L : E5 →L[ℝ] ℝ => L v.1) (hsum.fderiv.symm.trans hzero)
  change (2 * uVec x.1 0) * (fderiv ℝ uVec x.1 v.1 0) +
    (2 * uVec x.1 1) * (fderiv ℝ uVec x.1 v.1 1) +
    (2 * uVec x.1 2) * (fderiv ℝ uVec x.1 v.1 2) +
    (2 * uVec x.1 3) * (fderiv ℝ uVec x.1 v.1 3) = 0 at hev
  linarith

private noncomputable def A2AmbRaw (x : E5 × E3) : (E5 × E3) →L[ℝ] MatC 2 :=
  (chi (x.1 4)) • ((matMulCLM (matConjT (gAmb x))).comp (fderiv ℝ gAmb x))

private noncomputable def A2Amb (x : E5 × E3) : (E5 × E3) →L[ℝ] MatC 2 :=
  if 1 / 2 < r4Sq x.1 then A2AmbRaw x else 0

private def omegaAmb : Set (E5 × E3) :=
  {x | 3 / 4 < r4Sq x.1 + x.1 4 ^ 2}

private lemma contDiffAt_A2AmbRaw {x : E5 × E3} (hx : 0 < r4Sq x.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) A2AmbRaw x := by
  unfold A2AmbRaw
  have hchi : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E5 × E3 => chi (z.1 4)) x :=
    contDiff_chi.contDiffAt.comp x
      ((contDiff_e5_coord 4).contDiffAt.comp x contDiffAt_fst)
  have hgc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E5 × E3 => matConjT (gAmb z)) x :=
    matConjTCLM.contDiff.contDiffAt.comp x (contDiffAt_gAmb hx)
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E5 × E3 => matMulCLM (matConjT (gAmb z))) x :=
    matMulCLM.contDiff.contDiffAt.comp x hgc
  have hopen : IsOpen {z : E5 × E3 | 0 < r4Sq z.1} :=
    isOpen_lt continuous_const (contDiff_r4Sq.continuous.comp continuous_fst)
  have hdg : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ gAmb) x := by
    have hon : ContDiffOn ℝ (⊤ : ℕ∞) gAmb {z : E5 × E3 | 0 < r4Sq z.1} :=
      fun z hz => (contDiffAt_gAmb hz).contDiffWithinAt
    exact (hon.fderiv_of_isOpen hopen (m := (⊤ : ℕ∞)) (by simp)).contDiffAt (hopen.mem_nhds hx)
  exact hchi.smul (hL.clm_comp hdg)

private lemma A2Amb_eq_zero_of_abs {x : E5 × E3} (hx : 5 / 12 ≤ |x.1 4|) :
    A2Amb x = 0 := by
  unfold A2Amb
  split_ifs
  · unfold A2AmbRaw
    rw [chi_eq_zero hx]
    apply ContinuousLinearMap.ext; intro v; funext i j; simp
  · rfl

private lemma contDiffOn_A2Amb : ContDiffOn ℝ (⊤ : ℕ∞) A2Amb omegaAmb := by
  intro x hx
  by_cases hr : 1 / 2 < r4Sq x.1
  · have hopen : IsOpen {z : E5 × E3 | 1 / 2 < r4Sq z.1} :=
      isOpen_lt continuous_const (contDiff_r4Sq.continuous.comp continuous_fst)
    have heq : A2Amb =ᶠ[nhds x] A2AmbRaw := by
      filter_upwards [hopen.mem_nhds hr] with z hz; exact if_pos hz
    exact ((contDiffAt_A2AmbRaw (by linarith)).congr_of_eventuallyEq heq).contDiffWithinAt
  · have hr' : r4Sq x.1 ≤ 1 / 2 := not_lt.1 hr
    have hx' : 3 / 4 < r4Sq x.1 + x.1 4 ^ 2 := hx
    have hsq : (1 / 4 : ℝ) < x.1 4 ^ 2 := by linarith
    have habs : 5 / 12 < |x.1 4| := by
      have h12 : (1 / 2 : ℝ) < |x.1 4| := by nlinarith [sq_abs (x.1 4), abs_nonneg (x.1 4)]
      linarith
    have hopen : IsOpen {z : E5 × E3 | 5 / 12 < |z.1 4|} :=
      isOpen_lt continuous_const
        (continuous_abs.comp ((continuous_e5_coord 4).comp continuous_fst))
    have heq : A2Amb =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds habs] with z hz
      exact A2Amb_eq_zero_of_abs hz.le
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma A2Amb_isLieSU (x : E5 × E3) (v : E5 × E3) : IsLieSU 2 (A2Amb x v) := by
  unfold A2Amb
  split_ifs with hr
  · exact isLieSU2_smul _ (gAmb_fderiv_isLieSU (by linarith) v)
  · exact isLieSU2_zero

/-! ### Section 3: Witness manifold `M6`, bundle `P0`, connections `nabla1`/`nabla2`, gauge `g0` -/

private noncomputable abbrev I6 := (𝓡 4).prod (𝓡 2)

private lemma finrank_E4_prod_E2 : Module.finrank ℝ (E4 × E2) = 6 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

private def inclM6 (x : M6) : E5 × E3 := (x.1.1, x.2.1)

private lemma contMDiff_inclM6 : ContMDiff I6 (𝓘(ℝ, E5 × E3)) (⊤ : ℕ∞) inclM6 :=
  let _ : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((contMDiff_coe_sphere (E := E5) (n := 4)).comp contMDiff_fst).prodMk_space
    ((contMDiff_coe_sphere (E := E3) (n := 2)).comp contMDiff_snd)

private lemma inclM6_mem_omegaAmb (x : M6) : inclM6 x ∈ omegaAmb := by
  change 3 / 4 < r4Sq x.1.1 + x.1.1 4 ^ 2
  rw [s4_r4Sq x.1]; norm_num

private def D0 : Set M6 := {x | x.1.1 4 = 0}
private def U0 : Set M6 := {x | |x.1.1 4| < 1 / 4}
private def Ug0 : Set M6 := {x | |x.1.1 4| < 1 / 2}
private def O0 : Set M6 := {x | |x.1.1 4| < 1 / 2}

private lemma continuous_coord4 : Continuous (fun x : M6 => x.1.1 4) :=
  (continuous_e5_coord 4).comp (continuous_subtype_val.comp continuous_fst)

private lemma isClosed_D0 : IsClosed D0 :=
  isClosed_eq continuous_coord4 continuous_const

private lemma isCompact_D0 : IsCompact D0 :=
  isClosed_D0.isCompact

private def e0_5 : E5 := WithLp.toLp 2 (fun i : Fin 5 => if i = 0 then (1 : ℝ) else 0)
private def e0_3 : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)

private lemma e0_5_mem : e0_5 ∈ Metric.sphere (0 : E5) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  have h : ‖e0_5‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e0_5]
  nlinarith [norm_nonneg e0_5]

private lemma e0_3_mem : e0_3 ∈ Metric.sphere (0 : E3) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  have h : ‖e0_3‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e0_3]
  nlinarith [norm_nonneg e0_3]

private def p0_S4 : S4 := ⟨e0_5, e0_5_mem⟩
private def q0_S2 : S2 := ⟨e0_3, e0_3_mem⟩

private lemma D0_nonempty : D0.Nonempty :=
  ⟨(p0_S4, q0_S2), by change (if (4 : Fin 5) = 0 then (1 : ℝ) else 0) = 0; simp⟩

private lemma isOpen_U0 : IsOpen U0 :=
  isOpen_lt (continuous_abs.comp continuous_coord4) continuous_const

private lemma D0_sub_U0 : D0 ⊆ U0 := fun x hx => by
  have hx' : x.1.1 4 = 0 := hx
  change |x.1.1 4| < 1 / 4
  rw [hx', abs_zero]; norm_num

private lemma isOpen_Ug0 : IsOpen Ug0 :=
  isOpen_lt (continuous_abs.comp continuous_coord4) continuous_const

private lemma closure_U0_sub_Ug0 : closure U0 ⊆ Ug0 := by
  have hcl : IsClosed {x : M6 | |x.1.1 4| ≤ 1 / 4} :=
    isClosed_le (continuous_abs.comp continuous_coord4) continuous_const
  have hsub : U0 ⊆ {x : M6 | |x.1.1 4| ≤ 1 / 4} := fun x (hx : |x.1.1 4| < 1 / 4) => hx.le
  intro x hx
  have hle : |x.1.1 4| ≤ 1 / 4 := closure_minimal hsub hcl hx
  change |x.1.1 4| < 1 / 2; linarith

private lemma D0_sub_O0 : D0 ⊆ O0 := fun x hx => by
  have hx' : x.1.1 4 = 0 := hx
  change |x.1.1 4| < 1 / 2
  rw [hx', abs_zero]; norm_num

private lemma r4Sq_gt_half_of_Ug0 {x : M6} (hx : x ∈ Ug0) : 1 / 2 < r4Sq x.1.1 := by
  have habs : |x.1.1 4| < 1 / 2 := hx
  have hsq : x.1.1 4 ^ 2 < 1 / 4 := by nlinarith [sq_abs (x.1.1 4), abs_nonneg (x.1.1 4)]
  linarith [s4_r4Sq x.1]

private lemma isOpen_extend_target_I6 (e : OpenPartialHomeomorph M6 (ModelProd E4 E2)) :
    IsOpen (e.extend I6).target := by
  have heq : (e.extend I6).target = I6.symm ⁻¹' e.target := by
    ext y
    constructor
    · intro hy; exact hy.2
    · intro hy
      refine ⟨?_, hy⟩
      rw [I6.target_eq, ModelWithCorners.Boundaryless.range_eq_univ (I := I6)]
      trivial
  rw [heq]
  exact e.open_target.preimage I6.continuous_symm

private lemma extend_target_eq_image_I6 (e : OpenPartialHomeomorph M6 (ModelProd E4 E2)) :
    (e.extend I6).target = I6 '' e.target := by
  ext y
  constructor
  · intro hy
    have hr : y ∈ Set.range I6 := I6.target_eq ▸ hy.1
    exact ⟨I6.symm y, hy.2, I6.right_inv hr⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨I6.target_eq.symm ▸ Set.mem_range_self z, ?_⟩
    change I6.symm (I6 z) ∈ e.target; rwa [I6.left_inv]

private lemma contMDiffOn_extend_symm_I6 {e : OpenPartialHomeomorph M6 (ModelProd E4 E2)}
    (he : e ∈ atlas (ModelProd E4 E2) M6) :
    ContMDiffOn (𝓘(ℝ, E4 × E2)) I6 (⊤ : ℕ∞)
      (fun z => e.symm (I6.symm z)) (e.extend I6).target := by
  rw [extend_target_eq_image_I6]
  exact contMDiffOn_extend_symm (I := I6) (IsManifold.subset_maximalAtlas he)

private noncomputable def P0 : PrincipalSUBundle I6 M6 2 where
  ι := Unit
  openSet _ := Set.univ
  isOpen_openSet _ := isOpen_univ
  cover _ := ⟨(), trivial⟩
  trans _ _ _ := matOne 2
  trans_mem _ _ _ _ _ := isSU2_one
  trans_smooth _ _ := contMDiffOn_const
  trans_diag _ _ _ := rfl
  trans_cocycle _ _ _ _ _ _ _ := matMul2_one (matOne 2)

private noncomputable def nabla1 : SUConnection P0 where
  form _ _ := 0
  form_mem _ _ _ _ := isLieSU2_zero
  form_smooth _ e _ := by
    have heq : localForm I6 (fun (_ : M6) => (0 : TangentSpace I6 _ →L[ℝ] MatC 2)) e =
        fun _ => 0 := by
      funext y; apply ContinuousLinearMap.ext; intro v; rfl
    rw [heq]; exact contDiffOn_const
  form_trans _ _ x v _ _ := by
    have hmd : (mfderiv I6 (𝓘(ℝ, MatC 2)) (fun _ : M6 => matOne 2) x v : MatC 2) = 0 := by
      rw [mfderiv_const]; rfl
    change (0 : MatC 2) = matMul (matMul (matConjT (matOne 2)) 0) (matOne 2) +
      matMul (matConjT (matOne 2)) (mfderiv I6 (𝓘(ℝ, MatC 2)) (fun _ : M6 => matOne 2) x v)
    rw [hmd]
    change (0 : MatC 2) = matMul (matMul (matConjT (matOne 2)) 0) (matOne 2) +
      matMul (matConjT (matOne 2)) 0
    rw [matMul2_zero, zero_matMul2, add_zero]

private lemma isFlatOn_nabla1 : IsFlatOn nabla1 O0ᶜ := by
  intro _ e _ y _ _ _ v w
  have heq : localForm I6 (nabla1.form ()) e = fun _ => 0 := by
    funext z; apply ContinuousLinearMap.ext; intro u; rfl
  change fderiv ℝ (localForm I6 (nabla1.form ()) e) y v w -
    fderiv ℝ (localForm I6 (nabla1.form ()) e) y w v +
    (matMul (localForm I6 (nabla1.form ()) e y v) (localForm I6 (nabla1.form ()) e y w) -
     matMul (localForm I6 (nabla1.form ()) e y w) (localForm I6 (nabla1.form ()) e y v)) = 0
  rw [heq]
  simp [fderiv_const_apply, matMul2_zero]

private noncomputable def nabla2Form (x : M6) : TangentSpace I6 x →L[ℝ] MatC 2 :=
  (A2Amb (inclM6 x)).comp (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 x)

private lemma localForm_nabla2_eq (e : OpenPartialHomeomorph M6 (ModelProd E4 E2))
    (he : e ∈ atlas (ModelProd E4 E2) M6)
    {y : E4 × E2} (hy : y ∈ (e.extend I6).target) :
    localForm I6 nabla2Form e y =
      (A2Amb (inclM6 (e.symm (I6.symm y)))).comp
        (fderiv ℝ (fun z => inclM6 (e.symm (I6.symm z))) y) := by
  unfold localForm nabla2Form
  have h1 : MDifferentiableAt I6 (𝓘(ℝ, E5 × E3)) inclM6 (e.symm (I6.symm y)) :=
    (contMDiff_inclM6 (e.symm (I6.symm y))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, E4 × E2)) I6 (fun z => e.symm (I6.symm z)) y :=
    ((contMDiffOn_extend_symm_I6 he).mdifferentiableOn (by simp)).mdifferentiableAt
      ((isOpen_extend_target_I6 e).mem_nhds hy)
  apply ContinuousLinearMap.ext
  intro v
  change A2Amb (inclM6 (e.symm (I6.symm y)))
      (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 (e.symm (I6.symm y))
        (mfderiv (𝓘(ℝ, E4 × E2)) I6 (fun z => e.symm (I6.symm z)) y v)) =
    A2Amb (inclM6 (e.symm (I6.symm y)))
      (fderiv ℝ (fun z => inclM6 (e.symm (I6.symm z))) y v)
  congr 1
  have hcomp := mfderiv_comp y h1 h2
  have hval := congr_arg (fun L => L v) hcomp.symm
  rw [mfderiv_eq_fderiv] at hval
  exact hval

private noncomputable def nabla2 : SUConnection P0 where
  form _ := nabla2Form
  form_mem _ x _ _ := A2Amb_isLieSU (inclM6 x) _
  form_smooth _ e he := by
    have hopen : IsOpen (e.extend I6).target := isOpen_extend_target_I6 e
    have hset : (e.extend I6).target ∩ (e.extend I6).symm ⁻¹' Set.univ =
        (e.extend I6).target := by simp
    change ContDiffOn ℝ (⊤ : ℕ∞) (localForm I6 nabla2Form e)
      ((e.extend I6).target ∩ (e.extend I6).symm ⁻¹' Set.univ)
    rw [hset]
    have hphi_md : ContMDiffOn (𝓘(ℝ, E4 × E2)) (𝓘(ℝ, E5 × E3)) (⊤ : ℕ∞)
        (fun z => inclM6 (e.symm (I6.symm z))) (e.extend I6).target :=
      contMDiff_inclM6.comp_contMDiffOn (contMDiffOn_extend_symm_I6 he)
    have hphi : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => inclM6 (e.symm (I6.symm z))) (e.extend I6).target :=
      contMDiffOn_iff_contDiffOn.1 hphi_md
    have hA : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => A2Amb (inclM6 (e.symm (I6.symm z)))) (e.extend I6).target :=
      contDiffOn_A2Amb.comp hphi (fun z _ => inclM6_mem_omegaAmb _)
    have hdphi : ContDiffOn ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun z => inclM6 (e.symm (I6.symm z)))) (e.extend I6).target :=
      hphi.fderiv_of_isOpen hopen (by simp)
    exact (hA.clm_comp hdphi).congr (fun y hy => localForm_nabla2_eq e he hy)
  form_trans _ _ x v _ _ := by
    have hmd : (mfderiv I6 (𝓘(ℝ, MatC 2)) (fun _ : M6 => matOne 2) x v : MatC 2) = 0 := by
      rw [mfderiv_const]; rfl
    change nabla2Form x v =
      matMul (matMul (matConjT (matOne 2)) (nabla2Form x v)) (matOne 2) +
        matMul (matConjT (matOne 2)) (mfderiv I6 (𝓘(ℝ, MatC 2)) (fun _ : M6 => matOne 2) x v)
    rw [hmd]
    change nabla2Form x v =
      matMul (matMul (matConjT (matOne 2)) (nabla2Form x v)) (matOne 2) +
        matMul (matConjT (matOne 2)) 0
    rw [matConjT2_one, one_matMul2, matMul2_one, matMul2_zero, add_zero]

private lemma isFlatOn_nabla2 : IsFlatOn nabla2 O0ᶜ := by
  intro _ e he y hy _ hyO v w
  have hopen_t : IsOpen (e.extend I6).target := isOpen_extend_target_I6 e
  have hyO' : ¬ (|(e.symm (I6.symm y)).1.1 4| < 1 / 2) := hyO
  have habs : 5 / 12 < |(e.symm (I6.symm y)).1.1 4| := by linarith [not_lt.1 hyO']
  have hcont : ContinuousOn (fun z : E4 × E2 => |(e.symm (I6.symm z)).1.1 4|)
      (e.extend I6).target :=
    (continuous_abs.comp continuous_coord4).comp_continuousOn
      (contMDiffOn_extend_symm_I6 he).continuousOn
  have hnhds : {z : E4 × E2 | z ∈ (e.extend I6).target ∧
      5 / 12 < |(e.symm (I6.symm z)).1.1 4|} ∈ nhds y :=
    Filter.inter_mem (hopen_t.mem_nhds hy)
      ((hcont.continuousAt (hopen_t.mem_nhds hy)).preimage_mem_nhds (Ioi_mem_nhds habs))
  have hev : localForm I6 (nabla2.form ()) e =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [hnhds] with z hz
    rw [show nabla2.form () = nabla2Form from rfl, localForm_nabla2_eq e he hz.1,
      A2Amb_eq_zero_of_abs hz.2.le, ContinuousLinearMap.zero_comp]
  have hval : localForm I6 (nabla2.form ()) e y = 0 := hev.eq_of_nhds
  have hfd : fderiv ℝ (localForm I6 (nabla2.form ()) e) y = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  change fderiv ℝ (localForm I6 (nabla2.form ()) e) y v w -
    fderiv ℝ (localForm I6 (nabla2.form ()) e) y w v +
    (matMul (localForm I6 (nabla2.form ()) e y v) (localForm I6 (nabla2.form ()) e y w) -
     matMul (localForm I6 (nabla2.form ()) e y w) (localForm I6 (nabla2.form ()) e y v)) = 0
  rw [hval, hfd]; simp [matMul2_zero]

private noncomputable def g0Map (x : M6) : MatC 2 := gAmb (inclM6 x)

private noncomputable def g0 : GaugeTrans P0 Ug0 where
  map _ := g0Map
  map_mem _ x _ hx := gAmb_isSU (show 0 < r4Sq x.1.1 by linarith [r4Sq_gt_half_of_Ug0 hx])
  map_smooth _ := by
    change ContMDiffOn I6 (𝓘(ℝ, MatC 2)) (⊤ : ℕ∞) g0Map (Set.univ ∩ Ug0)
    rw [Set.univ_inter]
    have hon : ContMDiffOn (𝓘(ℝ, E5 × E3)) (𝓘(ℝ, MatC 2)) (⊤ : ℕ∞)
        gAmb {z : E5 × E3 | 0 < r4Sq z.1} :=
      contMDiffOn_iff_contDiffOn.2 (fun z hz => (contDiffAt_gAmb hz).contDiffWithinAt)
    exact hon.comp contMDiff_inclM6.contMDiffOn
      (fun x hx => show 0 < r4Sq x.1.1 by linarith [r4Sq_gt_half_of_Ug0 hx])
  map_trans _ _ x _ _ _ := by
    change g0Map x = matMul (matMul (matConjT (matOne 2)) (g0Map x)) (matOne 2)
    rw [matConjT2_one, one_matMul2, matMul2_one]

private lemma g0_conjugates : ConjugatesOn g0 nabla1 nabla2 U0 := by
  intro _ x v _ hx
  have hxU : |x.1.1 4| < 1 / 4 := hx
  have hxUg : x ∈ Ug0 := show |x.1.1 4| < 1 / 2 by linarith
  have hr : 1 / 2 < r4Sq x.1.1 := r4Sq_gt_half_of_Ug0 hxUg
  have hr0 : 0 < r4Sq (inclM6 x).1 := by change 0 < r4Sq x.1.1; linarith
  have hchi : chi (x.1.1 4) = 1 := chi_eq_one (by linarith)
  have h1 : MDifferentiableAt (𝓘(ℝ, E5 × E3)) (𝓘(ℝ, MatC 2)) gAmb (inclM6 x) :=
    ((contDiffAt_gAmb hr0).differentiableAt (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt I6 (𝓘(ℝ, E5 × E3)) inclM6 x :=
    (contMDiff_inclM6 x).mdifferentiableAt (by simp)
  have hcomp : mfderiv I6 (𝓘(ℝ, MatC 2)) g0Map x v =
      fderiv ℝ gAmb (inclM6 x) (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 x v) := by
    have hc := mfderiv_comp x h1 h2
    have hv := congr_arg (fun L => L v) hc
    rw [mfderiv_eq_fderiv] at hv
    exact hv
  change matMul (matMul (matConjT (g0Map x)) 0) (g0Map x) +
      matMul (matConjT (g0Map x)) (mfderiv I6 (𝓘(ℝ, MatC 2)) g0Map x v) =
    A2Amb (inclM6 x) (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 x v)
  rw [matMul2_zero, zero_matMul2, zero_add, hcomp]
  unfold A2Amb
  have hr' : 1 / 2 < r4Sq (inclM6 x).1 := hr
  rw [if_pos hr']
  unfold A2AmbRaw
  change matMul (matConjT (gAmb (inclM6 x)))
      (fderiv ℝ gAmb (inclM6 x) (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 x v)) =
    chi (x.1.1 4) • matMul (matConjT (gAmb (inclM6 x)))
      (fderiv ℝ gAmb (inclM6 x) (mfderiv I6 (𝓘(ℝ, E5 × E3)) inclM6 x v))
  rw [hchi, one_smul]

/-! ### Section 4: `M6 \ D0` has the homotopy type of a finite `2`-dimensional CW complex -/

private def cw0 : Fin2CW where
  k0 := 2
  k1 := 0
  att1 := Fin.elim0
  k2 := 2
  att2 j _ := Quot.mk _ (Sum.inl j)
  att2_cont _ := continuous_const

private abbrev CW0Space : Type := Quot (skel2Rel cw0.k2 cw0.att2)

private def s2South : S2 :=
  ⟨WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then (-1 : ℝ) else 0), by
    simp only [Metric.mem_sphere, dist_zero_right]
    have h : ‖WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then (-1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then (-1 : ℝ) else 0))]⟩

private noncomputable def diskToS2Vec (z : E2) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => 2 * z 0 * Real.sqrt (1 - (z 0 ^ 2 + z 1 ^ 2))
    | ⟨1, _⟩ => 2 * z 1 * Real.sqrt (1 - (z 0 ^ 2 + z 1 ^ 2))
    | ⟨2, _⟩ => 1 - 2 * (z 0 ^ 2 + z 1 ^ 2)

private lemma e2_norm_sq (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma diskToS2_mem (z : Metric.closedBall (0 : E2) 1) :
    diskToS2Vec z.1 ∈ Metric.sphere (0 : E3) 1 := by
  have hz : z.1 0 ^ 2 + z.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖z.1‖ ≤ 1 := by
      have := z.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
    rw [← e2_norm_sq]; nlinarith [norm_nonneg z.1]
  simp only [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖diskToS2Vec z.1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hs : Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) ^ 2 = 1 - (z.1 0 ^ 2 + z.1 1 ^ 2) :=
      Real.sq_sqrt (by linarith)
    change (2 * z.1 0 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2))) ^ 2 +
      (2 * z.1 1 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2))) ^ 2 +
      (1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2)) ^ 2 = 1
    nlinarith [hs]
  nlinarith [norm_nonneg (diskToS2Vec z.1)]

private noncomputable def diskToS2 (z : Metric.closedBall (0 : E2) 1) : S2 :=
  ⟨diskToS2Vec z.1, diskToS2_mem z⟩

private lemma diskToS2_of_sphere (z : Metric.closedBall (0 : E2) 1)
    (hz : z.1 ∈ Metric.sphere (0 : E2) 1) : diskToS2 z = s2South := by
  have h1 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have hn : ‖z.1‖ = 1 := by simp only [Metric.mem_sphere, dist_zero_right] at hz; exact hz
    rw [← e2_norm_sq, hn, one_pow]
  ext i
  match i with
  | ⟨0, _⟩ => change 2 * z.1 0 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) = 0; rw [h1]; simp
  | ⟨1, _⟩ => change 2 * z.1 1 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) = 0; rw [h1]; simp
  | ⟨2, _⟩ => change 1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2) = -1; rw [h1]; ring

private def skel1ToFin2 : Skel1 cw0.k0 cw0.k1 cw0.att1 → Fin 2 :=
  Quot.lift (Sum.elim (fun j : Fin 2 => j) (fun p : Fin 0 × Set.Icc (0 : ℝ) 1 => Fin.elim0 p.1))
    (fun a b h => by
      cases a with
      | inl _ => cases b <;> simp [skel1Rel] at h
      | inr p => exact Fin.elim0 p.1)

private noncomputable def cw0ToRaw :
    (Skel1 cw0.k0 cw0.k1 cw0.att1 ⊕ (Fin 2 × Metric.closedBall (0 : E2) 1)) → Fin 2 × S2 :=
  Sum.elim (fun p => (skel1ToFin2 p, s2South)) (fun q => (q.1, diskToS2 q.2))

private noncomputable def cw0ToProd : CW0Space → Fin 2 × S2 :=
  Quot.lift cw0ToRaw (fun a b h => by
    cases a with
    | inl _ => cases b <;> simp [skel2Rel] at h
    | inr p =>
      cases b with
      | inl q =>
        rcases h with ⟨hz, rfl⟩
        change (p.1, diskToS2 p.2) = (p.1, s2South)
        rw [diskToS2_of_sphere p.2 hz]
      | inr _ => simp [skel2Rel] at h)

private lemma continuous_cw0ToProd : Continuous cw0ToProd := by
  refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
  · refine Continuous.prodMk ?_ continuous_const
    refine continuous_quot_lift _ ?_
    change Continuous (Sum.elim (fun j : Fin 2 => j)
      (fun p : Fin 0 × Set.Icc (0 : ℝ) 1 => Fin.elim0 p.1))
    exact Continuous.sumElim continuous_id
      ((continuous_of_discreteTopology (f := fun k : Fin 0 => Fin.elim0 k)).comp continuous_fst)
  · refine Continuous.prodMk continuous_fst ?_
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun z : E2 => Real.sqrt (1 - (z 0 ^ 2 + z 1 ^ 2))) :=
      Real.continuous_sqrt.comp (continuous_const.sub
        (((EuclideanSpace.proj 0).continuous.pow 2).add
          ((EuclideanSpace.proj 1).continuous.pow 2)))
    have hv : Continuous diskToS2Vec := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      match i with
      | ⟨0, _⟩ => exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).mul hc
      | ⟨1, _⟩ => exact (continuous_const.mul (EuclideanSpace.proj 1).continuous).mul hc
      | ⟨2, _⟩ =>
        exact continuous_const.sub (continuous_const.mul
          (((EuclideanSpace.proj 0).continuous.pow 2).add
            ((EuclideanSpace.proj 1).continuous.pow 2)))
    exact hv.comp (continuous_subtype_val.comp continuous_snd)

private noncomputable def s2ToDiskVec (q : S2) : E2 :=
  WithLp.toLp 2 fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => q.1 0 / Real.sqrt (2 * (1 + q.1 2))
    | ⟨1, _⟩ => q.1 1 / Real.sqrt (2 * (1 + q.1 2))

private lemma s2_norm_sq (q : S2) : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
  have hn : ‖q.1‖ = 1 := by
    have := q.2; simp only [Metric.mem_sphere, dist_zero_right] at this; exact this
  have h := EuclideanSpace.norm_sq_eq q.1
  rw [hn, one_pow] at h
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
  linarith

private lemma s2ToDisk_sq {q : S2} (hq : -1 < q.1 2) :
    s2ToDiskVec q 0 ^ 2 + s2ToDiskVec q 1 ^ 2 = (1 - q.1 2) / 2 := by
  have hpos : 0 < 2 * (1 + q.1 2) := by linarith
  have hns := s2_norm_sq q
  have h01 : q.1 0 ^ 2 + q.1 1 ^ 2 = (1 - q.1 2) * (1 + q.1 2) := by linarith
  change (q.1 0 / Real.sqrt (2 * (1 + q.1 2))) ^ 2 +
    (q.1 1 / Real.sqrt (2 * (1 + q.1 2))) ^ 2 = (1 - q.1 2) / 2
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div, h01]
  have hne : 1 + q.1 2 ≠ 0 := by linarith
  field_simp [hne]

private lemma s2ToDisk_mem {q : S2} (hq : -1 < q.1 2) :
    s2ToDiskVec q ∈ Metric.closedBall (0 : E2) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hle : ‖s2ToDiskVec q‖ ^ 2 ≤ 1 := by rw [e2_norm_sq, s2ToDisk_sq hq]; linarith
  nlinarith [norm_nonneg (s2ToDiskVec q)]

private noncomputable def prodToCW0 (x : Fin 2 × S2) : CW0Space :=
  if hq : -1 < x.2.1 2 then
    Quot.mk _ (Sum.inr (x.1, ⟨s2ToDiskVec x.2, s2ToDisk_mem hq⟩))
  else
    Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inl x.1)))

private lemma cw0ToProd_prodToCW0 (x : Fin 2 × S2) : cw0ToProd (prodToCW0 x) = x := by
  unfold prodToCW0
  split_ifs with hq
  · change (x.1, diskToS2 ⟨s2ToDiskVec x.2, s2ToDisk_mem hq⟩) = x
    ext1
    · rfl
    · have hsum := s2ToDisk_sq hq
      have h1m : 1 - (s2ToDiskVec x.2 0 ^ 2 + s2ToDiskVec x.2 1 ^ 2) = (1 + x.2.1 2) / 2 := by
        linarith
      have hrt : 2 * (1 / Real.sqrt (2 * (1 + x.2.1 2))) *
          Real.sqrt ((1 + x.2.1 2) / 2) = 1 := by
        have hp1 : 0 < 1 + x.2.1 2 := by linarith
        have ha : Real.sqrt (2 * (1 + x.2.1 2)) = 2 * Real.sqrt ((1 + x.2.1 2) / 2) := by
          have : 2 * (1 + x.2.1 2) = 2 ^ 2 * ((1 + x.2.1 2) / 2) := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        rw [ha]
        have hne : Real.sqrt ((1 + x.2.1 2) / 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
        field_simp [hne]
      ext i
      match i with
      | ⟨0, _⟩ =>
        change 2 * (s2ToDiskVec x.2 0) *
          Real.sqrt (1 - (s2ToDiskVec x.2 0 ^ 2 + s2ToDiskVec x.2 1 ^ 2)) = x.2.1 0
        rw [h1m]
        change 2 * (x.2.1 0 / Real.sqrt (2 * (1 + x.2.1 2))) *
          Real.sqrt ((1 + x.2.1 2) / 2) = x.2.1 0
        calc 2 * (x.2.1 0 / Real.sqrt (2 * (1 + x.2.1 2))) * Real.sqrt ((1 + x.2.1 2) / 2)
            = x.2.1 0 * (2 * (1 / Real.sqrt (2 * (1 + x.2.1 2))) *
                Real.sqrt ((1 + x.2.1 2) / 2)) := by ring
          _ = x.2.1 0 := by rw [hrt, mul_one]
      | ⟨1, _⟩ =>
        change 2 * (s2ToDiskVec x.2 1) *
          Real.sqrt (1 - (s2ToDiskVec x.2 0 ^ 2 + s2ToDiskVec x.2 1 ^ 2)) = x.2.1 1
        rw [h1m]
        change 2 * (x.2.1 1 / Real.sqrt (2 * (1 + x.2.1 2))) *
          Real.sqrt ((1 + x.2.1 2) / 2) = x.2.1 1
        calc 2 * (x.2.1 1 / Real.sqrt (2 * (1 + x.2.1 2))) * Real.sqrt ((1 + x.2.1 2) / 2)
            = x.2.1 1 * (2 * (1 / Real.sqrt (2 * (1 + x.2.1 2))) *
                Real.sqrt ((1 + x.2.1 2) / 2)) := by ring
          _ = x.2.1 1 := by rw [hrt, mul_one]
      | ⟨2, _⟩ =>
        change 1 - 2 * (s2ToDiskVec x.2 0 ^ 2 + s2ToDiskVec x.2 1 ^ 2) = x.2.1 2
        rw [hsum]; ring
  · change (x.1, s2South) = x
    have hns := s2_norm_sq x.2
    have h2 : x.2.1 2 = -1 := by nlinarith [not_lt.1 hq]
    have h0 : x.2.1 0 = 0 := by nlinarith
    have h1 : x.2.1 1 = 0 := by nlinarith
    ext1
    · rfl
    · ext i
      match i with
      | ⟨0, _⟩ => simp [s2South, h0]
      | ⟨1, _⟩ => simp [s2South, h1]
      | ⟨2, _⟩ => simp [s2South, h2]

private lemma prodToCW0_cw0ToProd (w : CW0Space) : prodToCW0 (cw0ToProd w) = w := by
  induction w using Quot.ind with
  | _ s =>
    cases s with
    | inl p =>
      induction p using Quot.ind with
      | _ t =>
        cases t with
        | inl j =>
          change prodToCW0 (j, s2South) = _
          unfold prodToCW0
          rw [dif_neg (by change ¬ (-1 < (-1 : ℝ)); linarith)]
        | inr k => exact Fin.elim0 k.1
    | inr p =>
      rcases p with ⟨j, z⟩
      change prodToCW0 (j, diskToS2 z) = _
      have hz_le : z.1 0 ^ 2 + z.1 1 ^ 2 ≤ 1 := by
        have h1 : ‖z.1‖ ≤ 1 := by
          have := z.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
        rw [← e2_norm_sq]; nlinarith [norm_nonneg z.1]
      by_cases hlt : z.1 0 ^ 2 + z.1 1 ^ 2 < 1
      · have hq : -1 < (diskToS2 z).1 2 := by
          change -1 < 1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2); linarith
        unfold prodToCW0
        rw [dif_pos hq]
        apply congrArg (Quot.mk _)
        apply congrArg Sum.inr
        refine Prod.ext rfl (Subtype.ext ?_)
        ext i
        have hpos : 0 < 1 - (z.1 0 ^ 2 + z.1 1 ^ 2) := by linarith
        have hrt : Real.sqrt (2 * (1 + (1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2)))) =
            2 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) := by
          have : 2 * (1 + (1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2))) =
              2 ^ 2 * (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have hne : Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        match i with
        | ⟨0, _⟩ =>
          change 2 * z.1 0 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) /
            Real.sqrt (2 * (1 + (1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2)))) = z.1 0
          rw [hrt]; field_simp [hne]
        | ⟨1, _⟩ =>
          change 2 * z.1 1 * Real.sqrt (1 - (z.1 0 ^ 2 + z.1 1 ^ 2)) /
            Real.sqrt (2 * (1 + (1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2)))) = z.1 1
          rw [hrt]; field_simp [hne]
      · have heq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by linarith
        have hq : ¬ (-1 < (diskToS2 z).1 2) := by
          change ¬ (-1 < 1 - 2 * (z.1 0 ^ 2 + z.1 1 ^ 2)); linarith
        unfold prodToCW0
        rw [dif_neg hq]
        have hs : z.1 ∈ Metric.sphere (0 : E2) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right]
          have : ‖z.1‖ ^ 2 = 1 := by rw [e2_norm_sq, heq]
          nlinarith [norm_nonneg z.1]
        exact (Quot.sound (⟨hs, rfl⟩ : skel2Rel cw0.k2 cw0.att2 (Sum.inr (j, z))
          (Sum.inl (Quot.mk _ (Sum.inl j))))).symm

private noncomputable def cw0Homeo : CW0Space ≃ₜ Fin 2 × S2 :=
  let _ : CompactSpace (Skel1 cw0.k0 cw0.k1 cw0.att1) := Quot.compactSpace
  let _ : CompactSpace CW0Space := Quot.compactSpace
  continuous_cw0ToProd.homeoOfEquivCompactToT2 (f :=
    { toFun := cw0ToProd
      invFun := prodToCW0
      left_inv := prodToCW0_cw0ToProd
      right_inv := cw0ToProd_prodToCW0 })

private def s4Pole (j : Fin 2) : S4 :=
  ⟨WithLp.toLp 2 (fun i : Fin 5 => if i = 4 then (if j = 0 then (1 : ℝ) else -1) else 0), by
    simp only [Metric.mem_sphere, dist_zero_right]
    have h : ‖WithLp.toLp 2
        (fun i : Fin 5 => if i = 4 then (if j = 0 then (1 : ℝ) else -1) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      match j with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    nlinarith [norm_nonneg (WithLp.toLp 2
      (fun i : Fin 5 => if i = 4 then (if j = 0 then (1 : ℝ) else -1) else 0))]⟩

private noncomputable def complToProdFun (x : ↥(D0ᶜ)) : Fin 2 × S2 :=
  (if 0 < x.1.1.1 4 then 0 else 1, x.1.2)

private lemma continuous_complToProd : Continuous complToProdFun := by
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
  rw [continuous_discrete_rng]
  intro j
  have hc : Continuous (fun x : ↥(D0ᶜ) => x.1.1.1 4) :=
    continuous_coord4.comp continuous_subtype_val
  match j with
  | 0 =>
    have hpre : (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (0 : Fin 2) else 1) ⁻¹' {0} =
        {x | 0 < x.1.1.1 4} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with h
      · exact Iff.intro (fun _ => h) (fun _ => rfl)
      · exact Iff.intro (fun hf => by cases hf) (fun ht => (h ht).elim)
    rw [hpre]; exact isOpen_lt continuous_const hc
  | 1 =>
    have hpre : (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (0 : Fin 2) else 1) ⁻¹' {1} =
        {x | x.1.1.1 4 < 0} := by
      ext x
      have hne : x.1.1.1 4 ≠ 0 := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with h
      · exact Iff.intro (fun hf => by cases hf) (fun ht => (not_lt.2 h.le ht).elim)
      · exact Iff.intro (fun _ => lt_of_le_of_ne (not_lt.1 h) hne) (fun _ => rfl)
    rw [hpre]; exact isOpen_lt hc continuous_const

private def prodToComplFun (y : Fin 2 × S2) : ↥(D0ᶜ) :=
  ⟨(s4Pole y.1, y.2), by
    match y.1 with
    | ⟨0, _⟩ => simp [D0, s4Pole]
    | ⟨1, _⟩ => simp [D0, s4Pole]⟩

private lemma continuous_prodToCompl : Continuous prodToComplFun :=
  Continuous.subtype_mk
    (Continuous.prodMk
      ((continuous_of_discreteTopology (f := s4Pole)).comp continuous_fst) continuous_snd) _

private def hRaw (t : ℝ) (p : E5) (sgn : ℝ) : E5 :=
  WithLp.toLp 2 fun i : Fin 5 =>
    if i = 4 then (1 - t) * p 4 + t * sgn else (1 - t) * p i

private lemma hRaw_pos_of_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {p : E5} (hp : 0 < p 4) :
    0 < hRaw t p 1 4 := by
  change 0 < (1 - t) * p 4 + t * 1
  by_cases h : t = 0
  · subst h; linarith
  · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h); nlinarith

private lemma hRaw_neg_of_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {p : E5} (hp : p 4 < 0) :
    hRaw t p (-1) 4 < 0 := by
  change (1 - t) * p 4 + t * (-1) < 0
  by_cases h : t = 0
  · subst h; linarith
  · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h); nlinarith

private lemma hRaw_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {p : E5} (hp : p 4 ≠ 0) :
    hRaw t p (if 0 < p 4 then 1 else -1) ≠ 0 := by
  intro heq
  have h4 := congr_arg (fun q : E5 => q 4) heq
  simp only [PiLp.zero_apply] at h4
  split_ifs at h4 with h
  · linarith [hRaw_pos_of_pos ht0 ht1 h]
  · linarith [hRaw_neg_of_neg ht0 ht1 (lt_of_le_of_ne (not_lt.1 h) hp)]

private lemma hasFin2CWType_D0_compl : HasFin2CWType (↥(D0ᶜ)) := by
  refine ⟨cw0, ⟨?_⟩⟩
  let f : C(↥(D0ᶜ), Fin 2 × S2) := ⟨complToProdFun, continuous_complToProd⟩
  let g : C(Fin 2 × S2, ↥(D0ᶜ)) := ⟨prodToComplFun, continuous_prodToCompl⟩
  have hfg : ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id _) := by
    have heq : f.comp g = ContinuousMap.id _ := by
      ext y
      · rcases y with ⟨j, q⟩
        match j with
        | 0 => simp [f, g, complToProdFun, prodToComplFun, s4Pole]
        | 1 => simp [f, g, complToProdFun, prodToComplFun, s4Pole]; norm_num
      · rfl
    rw [heq]
  let hH_fun : unitInterval × ↥(D0ᶜ) → ↥(D0ᶜ) := fun ⟨t, x⟩ =>
    let sgn : ℝ := if 0 < x.1.1.1 4 then 1 else -1
    let v : E5 := hRaw t.1 x.1.1.1 sgn
    let p' : S4 := ⟨‖v‖⁻¹ • v, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hRaw_ne_zero t.2.1 t.2.2 x.2))⟩
    ⟨(p', x.1.2), by
      change ¬ (‖v‖⁻¹ * v 4 = 0)
      refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hRaw_ne_zero t.2.1 t.2.2 x.2))) ?_
      change hRaw t.1 x.1.1.1 sgn 4 ≠ 0
      dsimp only [sgn]
      split_ifs with h
      · exact (hRaw_pos_of_pos t.2.1 t.2.2 h).ne'
      · exact (hRaw_neg_of_neg t.2.1 t.2.2 (lt_of_le_of_ne (not_lt.1 h) x.2)).ne⟩
  have hH_cont : Continuous hH_fun := by
    have hsgn : Continuous (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (1 : ℝ) else -1) := by
      have hbase : Continuous (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (0 : Fin 2) else 1) :=
        continuous_fst.comp continuous_complToProd
      have : (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (1 : ℝ) else -1) =
          (fun j : Fin 2 => if j = 0 then (1 : ℝ) else -1) ∘
            (fun x : ↥(D0ᶜ) => if 0 < x.1.1.1 4 then (0 : Fin 2) else 1) := by
        funext x; simp only [Function.comp_apply]
        by_cases h : 0 < x.1.1.1 4
        · rw [if_pos h, if_pos h, if_pos rfl]
        · rw [if_neg h, if_neg h, if_neg (by intro he; cases he)]
      rw [this]; exact continuous_of_discreteTopology.comp hbase
    have hv_cont : Continuous (fun z : unitInterval × ↥(D0ᶜ) =>
        hRaw z.1.1 z.2.1.1.1 (if 0 < z.2.1.1.1 4 then 1 else -1)) := by
      refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      by_cases hi : i = 4
      · subst hi
        simp only [if_true]
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_coord4.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul (hsgn.comp continuous_snd))
      · simp only [if_neg hi]
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_e5_coord i).comp (continuous_subtype_val.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
    exact (hv_cont.norm.inv₀ fun z => norm_ne_zero_iff.2 (hRaw_ne_zero z.1.2.1 z.1.2.2 z.2.2)).smul
      hv_cont
  have hgf_hom : ContinuousMap.Homotopic (ContinuousMap.id _) (g.comp f) := by
    refine ⟨{
      toFun := hH_fun
      continuous_toFun := hH_cont
      map_zero_left := fun x => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        have hv0 : hRaw 0 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1) = x.1.1.1 := by
          ext k; by_cases hk : k = 4 <;> simp [hRaw, hk]
        have hn : ‖x.1.1.1‖ = 1 := by
          have := x.1.1.2; simp only [Metric.mem_sphere, dist_zero_right] at this; exact this
        change ‖hRaw 0 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1)‖⁻¹ •
          hRaw 0 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1) = x.1.1.1
        rw [hv0, hn, inv_one, one_smul]
      map_one_left := fun x => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        have h1 : hRaw 1 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1) =
            (s4Pole (if 0 < x.1.1.1 4 then 0 else 1)).1 := by
          ext k; by_cases hk : k = 4 <;> split_ifs <;> simp [hRaw, s4Pole, hk]
        have hn : ‖(s4Pole (if 0 < x.1.1.1 4 then 0 else 1)).1‖ = 1 := by
          have := (s4Pole (if 0 < x.1.1.1 4 then 0 else 1)).2
          simp only [Metric.mem_sphere, dist_zero_right] at this; exact this
        change ‖hRaw 1 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1)‖⁻¹ •
          hRaw 1 x.1.1.1 (if 0 < x.1.1.1 4 then 1 else -1) =
          (s4Pole (if 0 < x.1.1.1 4 then 0 else 1)).1
        rw [h1, hn, inv_one, one_smul] }⟩
  exact ContinuousMap.HomotopyEquiv.trans
    { toFun := f, invFun := g, left_inv := hgf_hom.symm, right_inv := hfg }
    cw0Homeo.symm.toHomotopyEquiv

/-! ### Section 5: Elementary 4D Piola–FTC no-retraction theorem -/

private noncomputable def pderiv (j : Fin 4) (f : Vec4 → ℝ) (y : Vec4) : ℝ :=
  deriv (fun t : ℝ => f (Function.update y j t)) (y j)

private def eBasis4 (j : Fin 4) : Vec4 :=
  fun k => if k = j then 1 else 0

private lemma update_eq_add_smul (y : Vec4) (j : Fin 4) (t : ℝ) :
    Function.update y j t = y + (t - y j) • eBasis4 j := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [eBasis4]
  · rw [Function.update_of_ne hk]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eBasis4,
      if_neg hk, mul_zero, add_zero]

private lemma hasDerivAt_update (y : Vec4) (j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update y j s) (eBasis4 j) t := by
  have h : (fun s : ℝ => Function.update y j s) =
      fun s : ℝ => y + (s - y j) • eBasis4 j := funext (update_eq_add_smul y j)
  rw [h]
  have h1 : HasDerivAt (fun s : ℝ => s - y j) 1 t := (hasDerivAt_id t).sub_const _
  exact ((hasDerivAt_const t y).add (h1.smul_const (eBasis4 j))).congr_deriv (by
    funext k; simp)

private lemma pderiv_eq_fderiv {j : Fin 4} {f : Vec4 → ℝ} {y : Vec4}
    (hf : DifferentiableAt ℝ f y) : pderiv j f y = fderiv ℝ f y (eBasis4 j) := by
  unfold pderiv
  have hu : HasDerivAt (fun s : ℝ => Function.update y j s) (eBasis4 j) (y j) :=
    hasDerivAt_update y j (y j)
  have hf' : HasFDerivAt f (fderiv ℝ f y) (Function.update y j (y j)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (y j) hu).deriv

private lemma pderiv_comm {i j : Fin 4} {f : Vec4 → ℝ} {y : Vec4}
    (hf : ContDiff ℝ 2 f) : pderiv i (pderiv j f) y = pderiv j (pderiv i f) y := by
  have heq : ∀ k : Fin 4, pderiv k f = fun z => fderiv ℝ f z (eBasis4 k) := fun k =>
    funext fun z => pderiv_eq_fderiv (hf.differentiable (by norm_num) z)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
  have hki : ∀ k : Fin 4, DifferentiableAt ℝ (pderiv k f) y := fun k => by
    rw [heq k]
    exact (ContinuousLinearMap.apply ℝ ℝ (eBasis4 k)).differentiableAt.comp y hfd
  rw [pderiv_eq_fderiv (hki j), pderiv_eq_fderiv (hki i), heq j, heq i]
  have hcomp : ∀ k : Fin 4,
      fderiv ℝ (fun z => fderiv ℝ f z (eBasis4 k)) y =
        (ContinuousLinearMap.apply ℝ ℝ (eBasis4 k)).comp (fderiv ℝ (fderiv ℝ f) y) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ (eBasis4 k)).hasFDerivAt.comp y hfd.hasFDerivAt).fderiv
  rw [hcomp j, hcomp i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsym := (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  exact hsym.eq (eBasis4 i) (eBasis4 j)

private lemma hasDerivAt_comp_update (j : Fin 4) {f : Vec4 → ℝ}
    (hf : ∀ z, DifferentiableAt ℝ f z) (y : Vec4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (Function.update y j s)) (pderiv j f (Function.update y j t)) t := by
  rw [pderiv_eq_fderiv (hf _)]
  exact (hf _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update y j t)

private lemma continuous_pderiv {j : Fin 4} {f : Vec4 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (pderiv j f) := by
  have heq : pderiv j f = fun z => fderiv ℝ f z (eBasis4 j) :=
    funext fun z => pderiv_eq_fderiv (hf.differentiable (by norm_num) z)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (eBasis4 j)).continuous.comp
    (hf.continuous_fderiv (by norm_num))

private lemma contDiff_pderiv {j : Fin 4} {f : Vec4 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (pderiv j f) := by
  have heq : pderiv j f = fun z => fderiv ℝ f z (eBasis4 j) :=
    funext fun z => pderiv_eq_fderiv (hf.differentiable (by norm_num) z)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (eBasis4 j)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : ℝ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private def cof4 (A : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ =>  det3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)
  | ⟨0, _⟩, ⟨1, _⟩ => -det3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3)
  | ⟨0, _⟩, ⟨2, _⟩ =>  det3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3)
  | ⟨0, _⟩, ⟨3, _⟩ => -det3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)
  | ⟨1, _⟩, ⟨0, _⟩ => -det3 (A 0 1) (A 0 2) (A 0 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)
  | ⟨1, _⟩, ⟨1, _⟩ =>  det3 (A 0 0) (A 0 2) (A 0 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3)
  | ⟨1, _⟩, ⟨2, _⟩ => -det3 (A 0 0) (A 0 1) (A 0 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3)
  | ⟨1, _⟩, ⟨3, _⟩ =>  det3 (A 0 0) (A 0 1) (A 0 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)
  | ⟨2, _⟩, ⟨0, _⟩ =>  det3 (A 0 1) (A 0 2) (A 0 3) (A 1 1) (A 1 2) (A 1 3) (A 3 1) (A 3 2) (A 3 3)
  | ⟨2, _⟩, ⟨1, _⟩ => -det3 (A 0 0) (A 0 2) (A 0 3) (A 1 0) (A 1 2) (A 1 3) (A 3 0) (A 3 2) (A 3 3)
  | ⟨2, _⟩, ⟨2, _⟩ =>  det3 (A 0 0) (A 0 1) (A 0 3) (A 1 0) (A 1 1) (A 1 3) (A 3 0) (A 3 1) (A 3 3)
  | ⟨2, _⟩, ⟨3, _⟩ => -det3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 3 0) (A 3 1) (A 3 2)
  | ⟨3, _⟩, ⟨0, _⟩ => -det3 (A 0 1) (A 0 2) (A 0 3) (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3)
  | ⟨3, _⟩, ⟨1, _⟩ =>  det3 (A 0 0) (A 0 2) (A 0 3) (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3)
  | ⟨3, _⟩, ⟨2, _⟩ => -det3 (A 0 0) (A 0 1) (A 0 3) (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3)
  | ⟨3, _⟩, ⟨3, _⟩ =>  det3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)

private def det4 (A : Fin 4 → Fin 4 → ℝ) : ℝ :=
  A 0 0 * cof4 A 0 0 + A 0 1 * cof4 A 0 1 + A 0 2 * cof4 A 0 2 + A 0 3 * cof4 A 0 3

private lemma det4_eq_zero_of_row_dep (A : Fin 4 → Fin 4 → ℝ) (v : Vec4)
    (hv : sqNorm4 v = 1)
    (h0 : v 0 * A 0 0 + v 1 * A 1 0 + v 2 * A 2 0 + v 3 * A 3 0 = 0)
    (h1 : v 0 * A 0 1 + v 1 * A 1 1 + v 2 * A 2 1 + v 3 * A 3 1 = 0)
    (h2 : v 0 * A 0 2 + v 1 * A 1 2 + v 2 * A 2 2 + v 3 * A 3 2 = 0)
    (h3 : v 0 * A 0 3 + v 1 * A 1 3 + v 2 * A 2 3 + v 3 * A 3 3 = 0) :
    det4 A = 0 := by
  have hi : ∀ i : Fin 4, v i * det4 A = 0 := fun i => by
    have he : v i * det4 A =
        (v 0 * A 0 0 + v 1 * A 1 0 + v 2 * A 2 0 + v 3 * A 3 0) * cof4 A i 0 +
        (v 0 * A 0 1 + v 1 * A 1 1 + v 2 * A 2 1 + v 3 * A 3 1) * cof4 A i 1 +
        (v 0 * A 0 2 + v 1 * A 1 2 + v 2 * A 2 2 + v 3 * A 3 2) * cof4 A i 2 +
        (v 0 * A 0 3 + v 1 * A 1 3 + v 2 * A 2 3 + v 3 * A 3 3) * cof4 A i 3 := by
      match i with
      | 0 | 1 | 2 | 3 => unfold det4 cof4 det3; ring
    rw [he, h0, h1, h2, h3]; ring
  have hsum : sqNorm4 v * det4 A = 0 := by
    calc sqNorm4 v * det4 A
        = v 0 * (v 0 * det4 A) + v 1 * (v 1 * det4 A) +
          v 2 * (v 2 * det4 A) + v 3 * (v 3 * det4 A) := by unfold sqNorm4; ring
      _ = 0 := by rw [hi 0, hi 1, hi 2, hi 3]; ring
  rw [hv, one_mul] at hsum; exact hsum

private lemma det4_rank_one_update (c d : ℝ) (y : Vec4) :
    det4 (fun i j => c * ((if i = j then (1 : ℝ) else 0) - d * y i * y j)) =
      c ^ 4 * (1 - d * sqNorm4 y) := by
  unfold det4 cof4 det3 sqNorm4
  simp only [Fin.reduceEq, if_true, if_false]; ring

private lemma hasDerivAt_det3 {a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ → ℝ}
    {d00 d01 d02 d10 d11 d12 d20 d21 d22 t : ℝ}
    (h00 : HasDerivAt a00 d00 t) (h01 : HasDerivAt a01 d01 t) (h02 : HasDerivAt a02 d02 t)
    (h10 : HasDerivAt a10 d10 t) (h11 : HasDerivAt a11 d11 t) (h12 : HasDerivAt a12 d12 t)
    (h20 : HasDerivAt a20 d20 t) (h21 : HasDerivAt a21 d21 t) (h22 : HasDerivAt a22 d22 t) :
    HasDerivAt (fun s => det3 (a00 s) (a01 s) (a02 s) (a10 s) (a11 s) (a12 s)
        (a20 s) (a21 s) (a22 s))
      (det3 d00 d01 d02 (a10 t) (a11 t) (a12 t) (a20 t) (a21 t) (a22 t) +
       det3 (a00 t) (a01 t) (a02 t) d10 d11 d12 (a20 t) (a21 t) (a22 t) +
       det3 (a00 t) (a01 t) (a02 t) (a10 t) (a11 t) (a12 t) d20 d21 d22) t := by
  have hd := (((h00.mul ((h11.mul h22).sub (h12.mul h21))).sub
      (h01.mul ((h10.mul h22).sub (h12.mul h20)))).add
      (h02.mul ((h10.mul h21).sub (h11.mul h20))))
  exact hd.congr_deriv (by unfold det3; simp only [Pi.mul_apply, Pi.sub_apply]; ring)

private lemma det3_div_identity
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ)
    (a01 a02 a03 a12 a13 a23 b01 b02 b03 b12 b13 b23 c01 c02 c03 c12 c13 c23 : ℝ) :
    (det3 a01 a02 a03 b1 b2 b3 c1 c2 c3 + det3 a1 a2 a3 b01 b02 b03 c1 c2 c3 +
      det3 a1 a2 a3 b1 b2 b3 c01 c02 c03) -
    (det3 a01 a12 a13 b0 b2 b3 c0 c2 c3 + det3 a0 a2 a3 b01 b12 b13 c0 c2 c3 +
      det3 a0 a2 a3 b0 b2 b3 c01 c12 c13) +
    (det3 a02 a12 a23 b0 b1 b3 c0 c1 c3 + det3 a0 a1 a3 b02 b12 b23 c0 c1 c3 +
      det3 a0 a1 a3 b0 b1 b3 c02 c12 c23) -
    (det3 a03 a13 a23 b0 b1 b2 c0 c1 c2 + det3 a0 a1 a2 b03 b13 b23 c0 c1 c2 +
      det3 a0 a1 a2 b0 b1 b2 c03 c13 c23) = 0 := by
  unfold det3; ring

private noncomputable def jac4 (f : Vec4 → Vec4) (y : Vec4) : Fin 4 → Fin 4 → ℝ :=
  fun i j => pderiv j (fun z => f z i) y

private lemma piola_row {f : Vec4 → Vec4} (hf : ContDiff ℝ 2 f) (i : Fin 4) (y : Vec4) :
    pderiv 0 (fun z => cof4 (jac4 f z) i 0) y +
    pderiv 1 (fun z => cof4 (jac4 f z) i 1) y +
    pderiv 2 (fun z => cof4 (jac4 f z) i 2) y +
    pderiv 3 (fun z => cof4 (jac4 f z) i 3) y = 0 := by
  have hfc : ∀ r : Fin 4, ContDiff ℝ 2 (fun z => f z r) := fun r => contDiff_pi.1 hf r
  have hfd : ∀ r c : Fin 4, ∀ z : Vec4, DifferentiableAt ℝ (fun w => jac4 f w r c) z :=
    fun r c z => (contDiff_pderiv (hfc r)).differentiable (by norm_num) z
  have hd : ∀ r c k : Fin 4,
      HasDerivAt (fun s => jac4 f (Function.update y k s) r c)
        (pderiv k (fun w => jac4 f w r c) y) (y k) := fun r c k => by
    have h := hasDerivAt_comp_update k (hfd r c) y (y k)
    exact h.congr_deriv (by rw [Function.update_eq_self])
  have hsym : ∀ r c k : Fin 4,
      pderiv k (fun w => jac4 f w r c) y = pderiv c (fun w => jac4 f w r k) y :=
    fun r c k => pderiv_comm (hfc r)
  have hpiola3 : ∀ r0 r1 r2 : Fin 4,
      pderiv 0 (fun z => det3 (jac4 f z r0 1) (jac4 f z r0 2) (jac4 f z r0 3)
        (jac4 f z r1 1) (jac4 f z r1 2) (jac4 f z r1 3)
        (jac4 f z r2 1) (jac4 f z r2 2) (jac4 f z r2 3)) y -
      pderiv 1 (fun z => det3 (jac4 f z r0 0) (jac4 f z r0 2) (jac4 f z r0 3)
        (jac4 f z r1 0) (jac4 f z r1 2) (jac4 f z r1 3)
        (jac4 f z r2 0) (jac4 f z r2 2) (jac4 f z r2 3)) y +
      pderiv 2 (fun z => det3 (jac4 f z r0 0) (jac4 f z r0 1) (jac4 f z r0 3)
        (jac4 f z r1 0) (jac4 f z r1 1) (jac4 f z r1 3)
        (jac4 f z r2 0) (jac4 f z r2 1) (jac4 f z r2 3)) y -
      pderiv 3 (fun z => det3 (jac4 f z r0 0) (jac4 f z r0 1) (jac4 f z r0 2)
        (jac4 f z r1 0) (jac4 f z r1 1) (jac4 f z r1 2)
        (jac4 f z r2 0) (jac4 f z r2 1) (jac4 f z r2 2)) y = 0 := by
    intro r0 r1 r2
    have e0 := (hasDerivAt_det3 (hd r0 1 0) (hd r0 2 0) (hd r0 3 0)
      (hd r1 1 0) (hd r1 2 0) (hd r1 3 0) (hd r2 1 0) (hd r2 2 0) (hd r2 3 0)).deriv
    have e1 := (hasDerivAt_det3 (hd r0 0 1) (hd r0 2 1) (hd r0 3 1)
      (hd r1 0 1) (hd r1 2 1) (hd r1 3 1) (hd r2 0 1) (hd r2 2 1) (hd r2 3 1)).deriv
    have e2 := (hasDerivAt_det3 (hd r0 0 2) (hd r0 1 2) (hd r0 3 2)
      (hd r1 0 2) (hd r1 1 2) (hd r1 3 2) (hd r2 0 2) (hd r2 1 2) (hd r2 3 2)).deriv
    have e3 := (hasDerivAt_det3 (hd r0 0 3) (hd r0 1 3) (hd r0 2 3)
      (hd r1 0 3) (hd r1 1 3) (hd r1 2 3) (hd r2 0 3) (hd r2 1 3) (hd r2 2 3)).deriv
    simp only [Function.update_eq_self] at e0 e1 e2 e3
    change deriv _ (y 0) - deriv _ (y 1) + deriv _ (y 2) - deriv _ (y 3) = 0
    rw [e0, e1, e2, e3,
      hsym r0 0 1, hsym r1 0 1, hsym r2 0 1,
      hsym r0 0 2, hsym r1 0 2, hsym r2 0 2,
      hsym r0 1 2, hsym r1 1 2, hsym r2 1 2,
      hsym r0 0 3, hsym r1 0 3, hsym r2 0 3,
      hsym r0 1 3, hsym r1 1 3, hsym r2 1 3,
      hsym r0 2 3, hsym r1 2 3, hsym r2 2 3]
    exact det3_div_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have pneg : ∀ k : Fin 4, ∀ g : Vec4 → ℝ, pderiv k (fun z => -g z) y = -pderiv k g y :=
    fun k g => deriv.neg
  match i with
  | ⟨0, _⟩ => simp only [cof4, pneg]; linarith [hpiola3 1 2 3]
  | ⟨1, _⟩ => simp only [cof4, pneg]; linarith [hpiola3 0 2 3]
  | ⟨2, _⟩ => simp only [cof4, pneg]; linarith [hpiola3 0 1 3]
  | ⟨3, _⟩ => simp only [cof4, pneg]; linarith [hpiola3 0 1 2]

private lemma contDiff_cof4 {f : Vec4 → Vec4} (hf : ContDiff ℝ 2 f) (i j : Fin 4) :
    ContDiff ℝ 1 (fun z => cof4 (jac4 f z) i j) := by
  have h : ∀ r c : Fin 4, ContDiff ℝ 1 (fun z => jac4 f z r c) := fun r c =>
    contDiff_pderiv (contDiff_pi.1 hf r)
  have hd3 : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : Vec4 → ℝ,
      ContDiff ℝ 1 a00 → ContDiff ℝ 1 a01 → ContDiff ℝ 1 a02 →
      ContDiff ℝ 1 a10 → ContDiff ℝ 1 a11 → ContDiff ℝ 1 a12 →
      ContDiff ℝ 1 a20 → ContDiff ℝ 1 a21 → ContDiff ℝ 1 a22 →
      ContDiff ℝ 1 (fun z => det3 (a00 z) (a01 z) (a02 z) (a10 z) (a11 z) (a12 z)
        (a20 z) (a21 z) (a22 z)) := fun _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    (((h0.mul ((h4.mul h8).sub (h5.mul h7))).sub
      (h1.mul ((h3.mul h8).sub (h5.mul h6)))).add
      (h2.mul ((h3.mul h7).sub (h4.mul h6))))
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    exact hd3 _ _ _ _ _ _ _ _ _
      (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _)
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
    exact (hd3 _ _ _ _ _ _ _ _ _
      (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _)).neg

private lemma det4_deriv_alg (A U : Fin 4 → Fin 4 → ℝ) :
    (U 0 0 * cof4 A 0 0 + A 0 0 *
        (det3 (U 1 1) (U 1 2) (U 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3) +
         det3 (A 1 1) (A 1 2) (A 1 3) (U 2 1) (U 2 2) (U 2 3) (A 3 1) (A 3 2) (A 3 3) +
         det3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (U 3 1) (U 3 2) (U 3 3))) +
    (U 0 1 * cof4 A 0 1 + A 0 1 *
        (-(det3 (U 1 0) (U 1 2) (U 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3) +
           det3 (A 1 0) (A 1 2) (A 1 3) (U 2 0) (U 2 2) (U 2 3) (A 3 0) (A 3 2) (A 3 3) +
           det3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (U 3 0) (U 3 2) (U 3 3)))) +
    (U 0 2 * cof4 A 0 2 + A 0 2 *
        (det3 (U 1 0) (U 1 1) (U 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3) +
         det3 (A 1 0) (A 1 1) (A 1 3) (U 2 0) (U 2 1) (U 2 3) (A 3 0) (A 3 1) (A 3 3) +
         det3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (U 3 0) (U 3 1) (U 3 3))) +
    (U 0 3 * cof4 A 0 3 + A 0 3 *
        (-(det3 (U 1 0) (U 1 1) (U 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2) +
           det3 (A 1 0) (A 1 1) (A 1 2) (U 2 0) (U 2 1) (U 2 2) (A 3 0) (A 3 1) (A 3 2) +
           det3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (U 3 0) (U 3 1) (U 3 2)))) =
    (cof4 A 0 0 * U 0 0 + cof4 A 0 1 * U 0 1 + cof4 A 0 2 * U 0 2 + cof4 A 0 3 * U 0 3) +
    (cof4 A 1 0 * U 1 0 + cof4 A 1 1 * U 1 1 + cof4 A 1 2 * U 1 2 + cof4 A 1 3 * U 1 3) +
    (cof4 A 2 0 * U 2 0 + cof4 A 2 1 * U 2 1 + cof4 A 2 2 * U 2 2 + cof4 A 2 3 * U 2 3) +
    (cof4 A 3 0 * U 3 0 + cof4 A 3 1 * U 3 1 + cof4 A 3 2 * U 3 2 + cof4 A 3 3 * U 3 3) := by
  unfold cof4 det3; ring

private lemma hasDerivAt_det4_affine (B U : Fin 4 → Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => det4 (fun i j => B i j + s * U i j))
      (∑ i : Fin 4, ∑ j : Fin 4, cof4 (fun r c => B r c + t * U r c) i j * U i j) t := by
  have he : ∀ i j : Fin 4, HasDerivAt (fun s : ℝ => B i j + s * U i j) (U i j) t := fun i j =>
    ((hasDerivAt_const t (B i j)).add ((hasDerivAt_id t).mul_const (U i j))).congr_deriv (by ring)
  have hd0 := hasDerivAt_det3 (he 1 1) (he 1 2) (he 1 3)
    (he 2 1) (he 2 2) (he 2 3) (he 3 1) (he 3 2) (he 3 3)
  have hd1 := (hasDerivAt_det3 (he 1 0) (he 1 2) (he 1 3)
    (he 2 0) (he 2 2) (he 2 3) (he 3 0) (he 3 2) (he 3 3)).neg
  have hd2 := hasDerivAt_det3 (he 1 0) (he 1 1) (he 1 3)
    (he 2 0) (he 2 1) (he 2 3) (he 3 0) (he 3 1) (he 3 3)
  have hd3 := (hasDerivAt_det3 (he 1 0) (he 1 1) (he 1 2)
    (he 2 0) (he 2 1) (he 2 2) (he 3 0) (he 3 1) (he 3 2)).neg
  refine (((((he 0 0).mul hd0).add ((he 0 1).mul hd1)).add ((he 0 2).mul hd2)).add
    ((he 0 3).mul hd3)).congr_deriv ?_
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four]
  exact det4_deriv_alg (fun r c => B r c + t * U r c) U

private lemma intervalIntegral_swap_cont {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
       (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    refine (hf.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d)))).mono_set ?_
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact MeasureTheory.integral_integral_swap hint

private def mkV4 (x0 x1 x2 x3 : ℝ) : Vec4
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3

private lemma continuous_mkV4 {α : Type} [TopologicalSpace α] {f0 f1 f2 f3 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun a => mkV4 (f0 a) (f1 a) (f2 a) (f3 a)) :=
  continuous_pi fun i => match i with
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private noncomputable def box4Int (F : Vec4 → ℝ) : ℝ :=
  ∫ x0 in (-2 : ℝ)..2, ∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
    F (mkV4 x0 x1 x2 x3)

private lemma cont_param_int {α : Type} [TopologicalSpace α]
    {a b : ℝ} {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

private lemma box4Int_add {F G : Vec4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    box4Int (fun y => F y + G y) = box4Int F + box4Int G := by
  have c3 : ∀ (H : Vec4 → ℝ), Continuous H →
      Continuous (fun p : ℝ × ℝ × ℝ => ∫ x3 in (-2 : ℝ)..2, H (mkV4 p.1 p.2.1 p.2.2 x3)) :=
    fun H hH => cont_param_int (hH.comp (continuous_mkV4
      (continuous_fst.comp continuous_fst)
      (continuous_fst.comp (continuous_snd.comp continuous_fst))
      (continuous_snd.comp (continuous_snd.comp continuous_fst)) continuous_snd))
  have c2 : ∀ (H : Vec4 → ℝ), Continuous H →
      Continuous (fun p : ℝ × ℝ => ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        H (mkV4 p.1 p.2 x2 x3)) :=
    fun H hH => cont_param_int ((c3 H hH).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have c1 : ∀ (H : Vec4 → ℝ), Continuous H →
      Continuous (fun x0 : ℝ => ∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        H (mkV4 x0 x1 x2 x3)) :=
    fun H hH => cont_param_int (c2 H hH)
  unfold box4Int
  have s3 : ∀ x0 x1 x2 : ℝ,
      (∫ x3 in (-2 : ℝ)..2, (F (mkV4 x0 x1 x2 x3) + G (mkV4 x0 x1 x2 x3))) =
        (∫ x3 in (-2 : ℝ)..2, F (mkV4 x0 x1 x2 x3)) +
        (∫ x3 in (-2 : ℝ)..2, G (mkV4 x0 x1 x2 x3)) := fun x0 x1 x2 =>
    intervalIntegral.integral_add
      ((hF.comp (continuous_mkV4 continuous_const continuous_const continuous_const
        continuous_id)).intervalIntegrable _ _)
      ((hG.comp (continuous_mkV4 continuous_const continuous_const continuous_const
        continuous_id)).intervalIntegrable _ _)
  simp_rw [s3]
  have s2 : ∀ x0 x1 : ℝ,
      (∫ x2 in (-2 : ℝ)..2, ((∫ x3 in (-2 : ℝ)..2, F (mkV4 x0 x1 x2 x3)) +
        (∫ x3 in (-2 : ℝ)..2, G (mkV4 x0 x1 x2 x3)))) =
      (∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, F (mkV4 x0 x1 x2 x3)) +
      (∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, G (mkV4 x0 x1 x2 x3)) := fun x0 x1 =>
    intervalIntegral.integral_add
      (((c3 F hF).comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      (((c3 G hG).comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  simp_rw [s2]
  have s1 : ∀ x0 : ℝ,
      (∫ x1 in (-2 : ℝ)..2, ((∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, F (mkV4 x0 x1 x2 x3)) +
        (∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, G (mkV4 x0 x1 x2 x3)))) =
      (∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, F (mkV4 x0 x1 x2 x3)) +
      (∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, G (mkV4 x0 x1 x2 x3)) :=
    fun x0 => intervalIntegral.integral_add
      (((c2 F hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((c2 G hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [s1]
  exact intervalIntegral.integral_add
    ((c1 F hF).intervalIntegrable _ _) ((c1 G hG).intervalIntegrable _ _)

private lemma box4Int_pderiv_eq_zero (j : Fin 4) {g : Vec4 → ℝ} (hg : ContDiff ℝ 1 g)
    (hbdry : ∀ y : Vec4, |y j| = 2 → g y = 0) : box4Int (pderiv j g) = 0 := by
  have hc : Continuous (pderiv j g) := continuous_pderiv hg
  have hd : ∀ y : Vec4, DifferentiableAt ℝ g y := fun y => hg.differentiable (by norm_num) y
  have h1d : ∀ y : Vec4, (∫ s in (-2 : ℝ)..2, pderiv j g (Function.update y j s)) = 0 := by
    intro y
    have hderiv : ∀ s : ℝ, deriv (fun r => g (Function.update y j r)) s =
        pderiv j g (Function.update y j s) :=
      fun s => (hasDerivAt_comp_update j hd y s).deriv
    have hint : IntervalIntegrable (deriv (fun r => g (Function.update y j r)))
        MeasureTheory.volume (-2) 2 := by
      have hcf : Continuous (fun s => pderiv j g (Function.update y j s)) :=
        hc.comp (continuous_iff_continuousAt.2 fun s => (hasDerivAt_update y j s).continuousAt)
      rw [show deriv (fun r => g (Function.update y j r)) =
          fun s => pderiv j g (Function.update y j s) from funext hderiv]
      exact hcf.intervalIntegrable (-2) 2
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := (-2 : ℝ)) (b := 2)
      (f := fun s => g (Function.update y j s))
      (fun s _ => (hasDerivAt_comp_update j hd y s).differentiableAt) hint
    simp_rw [hderiv] at hftc
    rw [hftc, hbdry _ (by simp), hbdry _ (by simp), sub_self]
  have hab : (-2 : ℝ) ≤ 2 := by norm_num
  unfold box4Int
  match j with
  | 0 =>
    have c1 : Continuous (Function.uncurry fun x0 x1 : ℝ =>
        ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, pderiv 0 g (mkV4 x0 x1 x2 x3)) :=
      cont_param_int (cont_param_int (hc.comp (continuous_mkV4
        (continuous_fst.comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst) continuous_snd)))
    rw [intervalIntegral_swap_cont hab hab c1]
    have sw2 : ∀ x1 : ℝ, (∫ x0 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        pderiv 0 g (mkV4 x0 x1 x2 x3)) =
        ∫ x2 in (-2 : ℝ)..2, ∫ x0 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
          pderiv 0 g (mkV4 x0 x1 x2 x3) := fun x1 =>
      intervalIntegral_swap_cont hab hab (cont_param_int (hc.comp (continuous_mkV4
        (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd)))
    simp_rw [sw2]
    have sw3 : ∀ x1 x2 : ℝ, (∫ x0 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        pderiv 0 g (mkV4 x0 x1 x2 x3)) =
        ∫ x3 in (-2 : ℝ)..2, ∫ x0 in (-2 : ℝ)..2, pderiv 0 g (mkV4 x0 x1 x2 x3) := fun x1 x2 =>
      intervalIntegral_swap_cont hab hab (hc.comp (continuous_mkV4
        continuous_fst continuous_const continuous_const continuous_snd))
    simp_rw [sw3]
    have hz : ∀ x1 x2 x3 : ℝ, (∫ x0 in (-2 : ℝ)..2, pderiv 0 g (mkV4 x0 x1 x2 x3)) = 0 := by
      intro x1 x2 x3
      have heq : (fun s => pderiv 0 g (mkV4 s x1 x2 x3)) =
          fun s => pderiv 0 g (Function.update (mkV4 0 x1 x2 x3) 0 s) := by
        funext s; congr 1; funext i
        match i with | 0 | 1 | 2 | 3 => rfl
      rw [heq]; exact h1d (mkV4 0 x1 x2 x3)
    simp [hz]
  | 1 =>
    have sw2 : ∀ x0 : ℝ, (∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        pderiv 1 g (mkV4 x0 x1 x2 x3)) =
        ∫ x2 in (-2 : ℝ)..2, ∫ x1 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
          pderiv 1 g (mkV4 x0 x1 x2 x3) := fun x0 =>
      intervalIntegral_swap_cont hab hab (cont_param_int (hc.comp (continuous_mkV4
        continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd)))
    simp_rw [sw2]
    have sw3 : ∀ x0 x2 : ℝ, (∫ x1 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        pderiv 1 g (mkV4 x0 x1 x2 x3)) =
        ∫ x3 in (-2 : ℝ)..2, ∫ x1 in (-2 : ℝ)..2, pderiv 1 g (mkV4 x0 x1 x2 x3) := fun x0 x2 =>
      intervalIntegral_swap_cont hab hab (hc.comp (continuous_mkV4
        continuous_const continuous_fst continuous_const continuous_snd))
    simp_rw [sw3]
    have hz : ∀ x0 x2 x3 : ℝ, (∫ x1 in (-2 : ℝ)..2, pderiv 1 g (mkV4 x0 x1 x2 x3)) = 0 := by
      intro x0 x2 x3
      have heq : (fun s => pderiv 1 g (mkV4 x0 s x2 x3)) =
          fun s => pderiv 1 g (Function.update (mkV4 x0 0 x2 x3) 1 s) := by
        funext s; congr 1; funext i
        match i with | 0 | 1 | 2 | 3 => rfl
      rw [heq]; exact h1d (mkV4 x0 0 x2 x3)
    simp [hz]
  | 2 =>
    have sw3 : ∀ x0 x1 : ℝ, (∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        pderiv 2 g (mkV4 x0 x1 x2 x3)) =
        ∫ x3 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, pderiv 2 g (mkV4 x0 x1 x2 x3) := fun x0 x1 =>
      intervalIntegral_swap_cont hab hab (hc.comp (continuous_mkV4
        continuous_const continuous_const continuous_fst continuous_snd))
    simp_rw [sw3]
    have hz : ∀ x0 x1 x3 : ℝ, (∫ x2 in (-2 : ℝ)..2, pderiv 2 g (mkV4 x0 x1 x2 x3)) = 0 := by
      intro x0 x1 x3
      have heq : (fun s => pderiv 2 g (mkV4 x0 x1 s x3)) =
          fun s => pderiv 2 g (Function.update (mkV4 x0 x1 0 x3) 2 s) := by
        funext s; congr 1; funext i
        match i with | 0 | 1 | 2 | 3 => rfl
      rw [heq]; exact h1d (mkV4 x0 x1 0 x3)
    simp [hz]
  | 3 =>
    have hz : ∀ x0 x1 x2 : ℝ, (∫ x3 in (-2 : ℝ)..2, pderiv 3 g (mkV4 x0 x1 x2 x3)) = 0 := by
      intro x0 x1 x2
      have heq : (fun s => pderiv 3 g (mkV4 x0 x1 x2 s)) =
          fun s => pderiv 3 g (Function.update (mkV4 x0 x1 x2 0) 3 s) := by
        funext s; congr 1; funext i
        match i with | 0 | 1 | 2 | 3 => rfl
      rw [heq]; exact h1d (mkV4 x0 x1 x2 0)
    simp [hz]

private lemma continuous_det4_jac4 {f : Vec4 → Vec4} (hf : ContDiff ℝ 2 f) :
    Continuous (fun y => det4 (jac4 f y)) := by
  have hj : ∀ r c, Continuous (fun y => jac4 f y r c) := fun r c =>
    continuous_pderiv ((contDiff_pi.1 hf r).of_le (by norm_num))
  have hcof : ∀ j, Continuous (fun y => cof4 (jac4 f y) 0 j) := fun j =>
    (contDiff_cof4 hf 0 j).continuous
  unfold det4
  exact ((((hj 0 0).mul (hcof 0)).add ((hj 0 1).mul (hcof 1))).add
    ((hj 0 2).mul (hcof 2))).add ((hj 0 3).mul (hcof 3))

private lemma box4Int_swap_unit {D : ℝ → Vec4 → ℝ} (hD : Continuous (Function.uncurry D)) :
    box4Int (fun y => ∫ t in (0 : ℝ)..1, D t y) = ∫ t in (0 : ℝ)..1, box4Int (D t) := by
  have hab : (-2 : ℝ) ≤ 2 := by norm_num
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have sw4 : ∀ x0 x1 x2 : ℝ,
      (∫ x3 in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..1, D t (mkV4 x0 x1 x2 x3)) =
      ∫ t in (0 : ℝ)..1, ∫ x3 in (-2 : ℝ)..2, D t (mkV4 x0 x1 x2 x3) := fun x0 x1 x2 =>
    intervalIntegral_swap_cont hab h01 (hD.comp (continuous_snd.prodMk
      (continuous_mkV4 continuous_const continuous_const continuous_const continuous_fst)))
  have hD3 : Continuous (Function.uncurry fun t : ℝ => fun p : ℝ × ℝ × ℝ =>
      ∫ x3 in (-2 : ℝ)..2, D t (mkV4 p.1 p.2.1 p.2.2 x3)) :=
    cont_param_int (hD.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_mkV4 (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
        continuous_snd)))
  have sw3 : ∀ x0 x1 : ℝ,
      (∫ x2 in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..1, ∫ x3 in (-2 : ℝ)..2, D t (mkV4 x0 x1 x2 x3)) =
      ∫ t in (0 : ℝ)..1, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, D t (mkV4 x0 x1 x2 x3) :=
    fun x0 x1 => intervalIntegral_swap_cont hab h01 (hD3.comp (continuous_snd.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst))))
  have hD2 : Continuous (Function.uncurry fun t : ℝ => fun p : ℝ × ℝ =>
      ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, D t (mkV4 p.1 p.2 x2 x3)) :=
    cont_param_int (hD3.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))))
  have sw2 : ∀ x0 : ℝ,
      (∫ x1 in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..1, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        D t (mkV4 x0 x1 x2 x3)) =
      ∫ t in (0 : ℝ)..1, ∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2,
        D t (mkV4 x0 x1 x2 x3) := fun x0 =>
    intervalIntegral_swap_cont hab h01 (hD2.comp (continuous_snd.prodMk
      (continuous_const.prodMk continuous_fst)))
  have hD1 : Continuous (Function.uncurry fun t x0 : ℝ =>
      ∫ x1 in (-2 : ℝ)..2, ∫ x2 in (-2 : ℝ)..2, ∫ x3 in (-2 : ℝ)..2, D t (mkV4 x0 x1 x2 x3)) :=
    cont_param_int (hD2.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  unfold box4Int
  simp_rw [sw4, sw3, sw2]
  exact intervalIntegral_swap_cont hab h01 (hD1.comp (continuous_snd.prodMk continuous_fst))

private lemma box4Int_det4_eq {a b : Vec4 → Vec4}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (heq : ∀ y : Vec4, 1 ≤ sqNorm4 y → a y = b y) :
    box4Int (fun y => det4 (jac4 a y)) = box4Int (fun y => det4 (jac4 b y)) := by
  let u : Vec4 → Vec4 := fun y => a y - b y
  have hu : ContDiff ℝ 2 u := ha.sub hb
  let f : ℝ → Vec4 → Vec4 := fun t y => b y + t • u y
  have hf : ∀ t : ℝ, ContDiff ℝ 2 (f t) := fun t =>
    hb.add (ContDiff.smul (f := fun _ : Vec4 => t) contDiff_const hu)
  have hjac_f : ∀ t : ℝ, ∀ y : Vec4, ∀ i j : Fin 4,
      jac4 (f t) y i j = jac4 b y i j + t * jac4 u y i j := by
    intro t y i j
    have h1 := hasDerivAt_comp_update j
      (fun z => (contDiff_pi.1 hb i).differentiable (by norm_num) z) y (y j)
    have h2 := hasDerivAt_comp_update j
      (fun z => (contDiff_pi.1 hu i).differentiable (by norm_num) z) y (y j)
    have h12 := (h1.add (h2.const_mul t)).congr_deriv (by rw [Function.update_eq_self])
    exact h12.deriv
  let D : ℝ → Vec4 → ℝ := fun t y =>
    ∑ i : Fin 4, ∑ j : Fin 4, cof4 (jac4 (f t) y) i j * jac4 u y i j
  have hD_cont_joint : Continuous (Function.uncurry D) := by
    have hjb : ∀ r c, Continuous (fun p : ℝ × Vec4 => jac4 b p.2 r c) := fun r c =>
      (continuous_pderiv ((contDiff_pi.1 hb r).of_le (by norm_num))).comp continuous_snd
    have hju : ∀ r c, Continuous (fun p : ℝ × Vec4 => jac4 u p.2 r c) := fun r c =>
      (continuous_pderiv ((contDiff_pi.1 hu r).of_le (by norm_num))).comp continuous_snd
    have hjf : ∀ r c, Continuous (fun p : ℝ × Vec4 => jac4 (f p.1) p.2 r c) := fun r c => by
      have : (fun p : ℝ × Vec4 => jac4 (f p.1) p.2 r c) =
          fun p => jac4 b p.2 r c + p.1 * jac4 u p.2 r c := funext fun p => hjac_f p.1 p.2 r c
      rw [this]; exact (hjb r c).add (continuous_fst.mul (hju r c))
    have hc3 : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ × Vec4 → ℝ,
        Continuous a00 → Continuous a01 → Continuous a02 →
        Continuous a10 → Continuous a11 → Continuous a12 →
        Continuous a20 → Continuous a21 → Continuous a22 →
        Continuous (fun p => det3 (a00 p) (a01 p) (a02 p) (a10 p) (a11 p) (a12 p)
          (a20 p) (a21 p) (a22 p)) := fun _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      (((h0.mul ((h4.mul h8).sub (h5.mul h7))).sub
        (h1.mul ((h3.mul h8).sub (h5.mul h6)))).add
        (h2.mul ((h3.mul h7).sub (h4.mul h6))))
    have hcof : ∀ i j, Continuous (fun p : ℝ × Vec4 => cof4 (jac4 (f p.1) p.2) i j) := by
      intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
        exact hc3 _ _ _ _ _ _ _ _ _
          (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _)
          (hjf _ _) (hjf _ _) (hjf _ _)
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
      | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
        exact (hc3 _ _ _ _ _ _ _ _ _
          (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _) (hjf _ _)
          (hjf _ _) (hjf _ _) (hjf _ _)).neg
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hcof i j).mul (hju i j)
  have hftc_y : ∀ y : Vec4, det4 (jac4 a y) - det4 (jac4 b y) = ∫ t in (0 : ℝ)..1, D t y := by
    intro y
    have hhd : ∀ t : ℝ, HasDerivAt (fun s => det4 (jac4 (f s) y)) (D t y) t := by
      intro t
      have heq1 : (fun s => det4 (jac4 (f s) y)) =
          fun s => det4 (fun i j => jac4 b y i j + s * jac4 u y i j) := by
        ext s; congr 1; funext i j; exact hjac_f s y i j
      rw [heq1]
      refine (hasDerivAt_det4_affine (jac4 b y) (jac4 u y) t).congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 2; funext r c; exact (hjac_f t y r c).symm
    have h1 := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
      (f := fun s => det4 (jac4 (f s) y))
      (fun t _ => (hhd t).differentiableAt)
      (by
        rw [show deriv (fun s => det4 (jac4 (f s) y)) = fun t => D t y from
          funext fun t => (hhd t).deriv]
        exact (hD_cont_joint.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    have hf1 : f 1 = a := by funext z; simp [f, u]
    have hf0 : f 0 = b := by funext z; simp [f, u]
    simp_rw [fun t => (hhd t).deriv] at h1
    rw [h1, hf1, hf0]
  have hD_int_zero : ∀ t : ℝ, box4Int (D t) = 0 := by
    intro t
    have hrew : ∀ y : Vec4, D t y =
        ∑ i : Fin 4, ∑ j : Fin 4,
          pderiv j (fun z => cof4 (jac4 (f t) z) i j * u z i) y := by
      intro y
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∀ j : Fin 4,
          pderiv j (fun z => cof4 (jac4 (f t) z) i j * u z i) y =
            pderiv j (fun z => cof4 (jac4 (f t) z) i j) y * u y i +
            cof4 (jac4 (f t) y) i j * jac4 u y i j := by
        intro j
        have hc1 : ∀ z, DifferentiableAt ℝ (fun w => cof4 (jac4 (f t) w) i j) z := fun z =>
          (contDiff_cof4 (hf t) i j).differentiable (by norm_num) z
        have hc2 : ∀ z, DifferentiableAt ℝ (fun w => u w i) z := fun z =>
          (contDiff_pi.1 hu i).differentiable (by norm_num) z
        have hd := ((hasDerivAt_comp_update j hc1 y (y j)).mul
          (hasDerivAt_comp_update j hc2 y (y j))).congr_deriv (by rw [Function.update_eq_self])
        exact hd.deriv
      simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum0 : (∑ j : Fin 4, pderiv j (fun z => cof4 (jac4 (f t) z) i j) y) = 0 := by
        simp only [Fin.sum_univ_four]; exact piola_row (hf t) i y
      rw [hsum0, zero_mul, zero_add]
    rw [show D t = fun y => ∑ i : Fin 4, ∑ j : Fin 4,
        pderiv j (fun z => cof4 (jac4 (f t) z) i j * u z i) y from funext hrew]
    have hterm_cd : ∀ i j : Fin 4,
        ContDiff ℝ 1 (fun z => cof4 (jac4 (f t) z) i j * u z i) := fun i j =>
      (contDiff_cof4 (hf t) i j).mul ((contDiff_pi.1 hu i).of_le (by norm_num))
    have hterm_zero : ∀ i j : Fin 4,
        box4Int (pderiv j (fun z => cof4 (jac4 (f t) z) i j * u z i)) = 0 := by
      intro i j
      apply box4Int_pderiv_eq_zero j (hterm_cd i j)
      intro y hy
      have hsq : 1 ≤ sqNorm4 y := by
        have hsqj : y j ^ 2 = 4 := by
          have := sq_abs (y j); rw [hy] at this; linarith
        unfold sqNorm4
        have hle : y j ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
          match j with
          | 0 | 1 | 2 | 3 =>
            nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
        linarith
      have huy : u y = 0 := by change a y - b y = 0; rw [heq y hsq, sub_self]
      simp [huy]
    have hsum_box : ∀ (g : Fin 4 → Vec4 → ℝ), (∀ k, Continuous (g k)) →
        box4Int (fun y => ∑ k : Fin 4, g k y) = ∑ k : Fin 4, box4Int (g k) := by
      intro g hg
      simp only [Fin.sum_univ_four]
      have h012 : Continuous (fun y => g 0 y + g 1 y + g 2 y) :=
        ((hg 0).add (hg 1)).add (hg 2)
      have h01 : Continuous (fun y => g 0 y + g 1 y) := (hg 0).add (hg 1)
      rw [box4Int_add h012 (hg 3), box4Int_add h01 (hg 2), box4Int_add (hg 0) (hg 1)]
    rw [hsum_box _ (fun i => continuous_finsetSum _ fun j _ => continuous_pderiv (hterm_cd i j))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hsum_box _ (fun j => continuous_pderiv (hterm_cd i j))]
    exact Finset.sum_eq_zero fun j _ => hterm_zero i j
  have hdiff_zero : box4Int (fun y => det4 (jac4 a y) - det4 (jac4 b y)) = 0 := by
    rw [show (fun y => det4 (jac4 a y) - det4 (jac4 b y)) =
        fun y => ∫ t in (0 : ℝ)..1, D t y from funext hftc_y]
    rw [box4Int_swap_unit hD_cont_joint]
    simp [hD_int_zero]
  have hca := continuous_det4_jac4 ha
  have hcb := continuous_det4_jac4 hb
  have hadd := box4Int_add (F := fun y => det4 (jac4 a y) - det4 (jac4 b y))
    (G := fun y => det4 (jac4 b y)) (hca.sub hcb) hcb
  have hsimp : (fun y => det4 (jac4 a y) - det4 (jac4 b y) + det4 (jac4 b y)) =
      fun y => det4 (jac4 a y) := by funext y; ring
  rw [hsimp, hdiff_zero, zero_add] at hadd
  exact hadd

private noncomputable def phi (s : ℝ) : ℝ := if s < 1 then (1 - s) ^ 4 else 0
private noncomputable def phi' (s : ℝ) : ℝ := if s < 1 then -4 * (1 - s) ^ 3 else 0
private noncomputable def phi'' (s : ℝ) : ℝ := if s < 1 then 12 * (1 - s) ^ 2 else 0

private lemma hasDerivAt_trunc_pow {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    HasDerivAt (fun x : ℝ => if x < 1 then (1 - x) ^ (k + 1) else 0)
      (if s < 1 then -((k + 1 : ℝ) * (1 - s) ^ k) else 0) s := by
  by_cases hs : s < 1
  · rw [if_pos hs]
    have hev : (fun x : ℝ => if x < 1 then (1 - x) ^ (k + 1) else 0) =ᶠ[nhds s]
        fun x => (1 - x) ^ (k + 1) := by
      filter_upwards [Iio_mem_nhds hs] with x hx; exact if_pos hx
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((h1.pow (k + 1)).congr_of_eventuallyEq hev).congr_deriv (by push_cast; ring)
  · by_cases hgt : 1 < s
    · rw [if_neg hs]
      have hev : (fun x : ℝ => if x < 1 then (1 - x) ^ (k + 1) else 0) =ᶠ[nhds s]
          fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; exact if_neg (not_lt.2 hx.le)
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq1 : s = 1 := le_antisymm (not_lt.1 hgt) (not_lt.1 hs)
      subst heq1
      rw [if_neg (lt_irrefl 1), hasDerivAt_iff_tendsto_slope_zero]
      have htend : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h0 := continuous_abs.continuousAt (x := (0 : ℝ))
        rw [ContinuousAt, abs_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ htend
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
      have htabs : |t| < 1 := by
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht
      rw [if_neg (lt_irrefl (1 : ℝ)), sub_zero, smul_eq_mul, norm_mul, norm_inv,
        Real.norm_eq_abs, Real.norm_eq_abs]
      split_ifs with h
      · have h1t : 1 - (1 + t) = -t := by ring
        rw [h1t, abs_pow, abs_neg, pow_succ']
        have htk : |t| ^ k ≤ |t| := by
          calc |t| ^ k ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) htabs.le hk
            _ = |t| := pow_one _
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht0), one_mul]; exact htk
      · simp [abs_nonneg]

private lemma hasDerivAt_phi (s : ℝ) : HasDerivAt phi (phi' s) s :=
  (hasDerivAt_trunc_pow (k := 3) (by norm_num) s).congr_deriv (by
    unfold phi'; split_ifs <;> norm_num)

private lemma hasDerivAt_phi' (s : ℝ) : HasDerivAt phi' (phi'' s) s := by
  have h := (hasDerivAt_trunc_pow (k := 2) (by norm_num) s).const_mul (-4)
  have hf : (fun x => -4 * (if x < 1 then (1 - x) ^ 3 else (0 : ℝ))) = phi' := by
    funext x; unfold phi'; split_ifs <;> ring
  rw [hf] at h
  exact h.congr_deriv (by unfold phi''; split_ifs <;> (push_cast; ring))

private lemma continuous_phi'' : Continuous phi'' := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s < 1
  · have hev : phi'' =ᶠ[nhds s] fun x => 12 * (1 - x) ^ 2 := by
      filter_upwards [Iio_mem_nhds hs] with x hx; exact if_pos hx
    exact (continuous_const.mul
      ((continuous_const.sub continuous_id).pow 2)).continuousAt.congr hev.symm
  · by_cases hgt : 1 < s
    · have hev : phi'' =ᶠ[nhds s] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; exact if_neg (not_lt.2 hx.le)
      exact continuousAt_const.congr hev.symm
    · have heq1 : s = 1 := le_antisymm (not_lt.1 hgt) (not_lt.1 hs)
      subst heq1
      rw [ContinuousAt, show phi'' 1 = 0 by simp [phi'']]
      have hcf : Continuous (fun x : ℝ => 12 * (1 - x) ^ 2) :=
        continuous_const.mul ((continuous_const.sub continuous_id).pow 2)
      have htend : Filter.Tendsto (fun x : ℝ => 12 * (1 - x) ^ 2) (nhds 1) (nhds 0) := by
        have h0 := hcf.continuousAt (x := (1 : ℝ))
        rw [ContinuousAt, show (12 : ℝ) * (1 - 1) ^ 2 = 0 by norm_num] at h0
        exact h0
      refine squeeze_zero_norm (fun x => ?_) htend
      unfold phi''; split_ifs with h
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · simp; positivity

private lemma contDiff_phi : ContDiff ℝ 2 phi := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_phi s).differentiableAt, by simp, ?_⟩
  rw [show deriv phi = phi' from funext fun s => (hasDerivAt_phi s).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_phi' s).differentiableAt, ?_⟩
  rw [show deriv phi' = phi'' from funext fun s => (hasDerivAt_phi' s).deriv]
  exact continuous_phi''

private lemma denom_pos {s : ℝ} (hs : 0 ≤ s) : 0 < s + phi s := by
  unfold phi
  split_ifs with h
  · have : 0 < (1 - s) ^ 4 := by positivity
    linarith
  · linarith

private noncomputable def bMap (y : Vec4) : Vec4 :=
  fun i => y i / Real.sqrt (sqNorm4 y + phi (sqNorm4 y))

private lemma contDiff_v4_coord (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => y i) :=
  (contDiff_pi.1 contDiff_id i)

private lemma contDiff_sqNorm4 : ContDiff ℝ (⊤ : ℕ∞) sqNorm4 :=
  ((((contDiff_v4_coord 0).pow 2).add ((contDiff_v4_coord 1).pow 2)).add
    ((contDiff_v4_coord 2).pow 2)).add ((contDiff_v4_coord 3).pow 2)

private lemma two_le_infty : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

private lemma contDiff_bMap : ContDiff ℝ 2 bMap := by
  refine contDiff_pi.2 fun i => ?_
  have hd : ContDiff ℝ 2 (fun y : Vec4 => sqNorm4 y + phi (sqNorm4 y)) :=
    (contDiff_sqNorm4.of_le two_le_infty).add
      (contDiff_phi.comp (contDiff_sqNorm4.of_le two_le_infty))
  exact ((contDiff_v4_coord i).of_le two_le_infty).div
    (hd.sqrt fun y => (denom_pos (sqNorm4_nonneg y)).ne')
    (fun y => (Real.sqrt_pos.2 (denom_pos (sqNorm4_nonneg y))).ne')

private lemma det4_jac4_bMap (y : Vec4) :
    det4 (jac4 bMap y) =
      (phi (sqNorm4 y) - sqNorm4 y * phi' (sqNorm4 y)) /
        (sqNorm4 y + phi (sqNorm4 y)) ^ 3 := by
  set s := sqNorm4 y with hs_def
  set w := s + phi s with hw_def
  have hw : 0 < w := denom_pos (sqNorm4_nonneg y)
  have hrt : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hjac : jac4 bMap y = fun i j =>
      (Real.sqrt w)⁻¹ * ((if i = j then (1 : ℝ) else 0) - ((1 + phi' s) / w) * y i * y j) := by
    funext i j
    unfold jac4 pderiv bMap
    have hsq_d : HasDerivAt (fun t => sqNorm4 (Function.update y j t)) (2 * y j) (y j) := by
      have he : (fun t => sqNorm4 (Function.update y j t)) = fun t => s - y j ^ 2 + t ^ 2 := by
        funext t; rw [hs_def]; unfold sqNorm4
        match j with
        | 0 =>
          change t ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 =
            y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 0 ^ 2 + t ^ 2
          ring
        | 1 =>
          change y 0 ^ 2 + t ^ 2 + y 2 ^ 2 + y 3 ^ 2 =
            y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 1 ^ 2 + t ^ 2
          ring
        | 2 =>
          change y 0 ^ 2 + y 1 ^ 2 + t ^ 2 + y 3 ^ 2 =
            y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 2 ^ 2 + t ^ 2
          ring
        | 3 =>
          change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + t ^ 2 =
            y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 3 ^ 2 + t ^ 2
          ring
      rw [he]
      exact ((hasDerivAt_const (y j) (s - y j ^ 2)).add
        ((hasDerivAt_id (y j)).pow 2)).congr_deriv (by simp)
    have hphi_d : HasDerivAt (fun t => phi (sqNorm4 (Function.update y j t)))
        (phi' s * (2 * y j)) (y j) := by
      have hc := (hasDerivAt_phi (sqNorm4 (Function.update y j (y j)))).comp (y j) hsq_d
      exact hc.congr_deriv (by rw [Function.update_eq_self])
    have hw_d : HasDerivAt (fun t => sqNorm4 (Function.update y j t) +
        phi (sqNorm4 (Function.update y j t))) ((1 + phi' s) * (2 * y j)) (y j) :=
      (hsq_d.add hphi_d).congr_deriv (by ring)
    have hrt_d : HasDerivAt (fun t => Real.sqrt (sqNorm4 (Function.update y j t) +
        phi (sqNorm4 (Function.update y j t))))
        ((1 + phi' s) * y j / Real.sqrt w) (y j) := by
      have h0 : HasDerivAt Real.sqrt
          (1 / (2 * Real.sqrt (sqNorm4 (Function.update y j (y j)) +
            phi (sqNorm4 (Function.update y j (y j))))))
          (sqNorm4 (Function.update y j (y j)) +
            phi (sqNorm4 (Function.update y j (y j)))) := by
        rw [Function.update_eq_self]
        exact (Real.hasDerivAt_sqrt hw.ne').congr_deriv (by ring)
      have hc := h0.comp (y j) hw_d
      exact hc.congr_deriv (by
        rw [Function.update_eq_self, ← hs_def, ← hw_def]
        have : Real.sqrt w ≠ 0 := hrt.ne'
        field_simp [this])
    have hy_d : HasDerivAt (fun t => Function.update y j t i)
        (if i = j then (1 : ℝ) else 0) (y j) := by
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, if_true]; exact hasDerivAt_id (y i)
      · simp only [Function.update_of_ne hij, hij, if_false]; exact hasDerivAt_const _ _
    have hdiv : HasDerivAt (fun t => Function.update y j t i /
        Real.sqrt (sqNorm4 (Function.update y j t) + phi (sqNorm4 (Function.update y j t))))
        (((if i = j then (1 : ℝ) else 0) * Real.sqrt w -
          y i * ((1 + phi' s) * y j / Real.sqrt w)) / Real.sqrt w ^ 2) (y j) := by
      have hd0 := hy_d.div hrt_d (by rw [Function.update_eq_self]; exact hrt.ne')
      exact hd0.congr_deriv (by rw [Function.update_eq_self])
    change deriv (fun t => Function.update y j t i /
      Real.sqrt (sqNorm4 (Function.update y j t) + phi (sqNorm4 (Function.update y j t))))
      (y j) = _
    rw [hdiv.deriv]
    have hsq_rt : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
    have hne : Real.sqrt w ≠ 0 := hrt.ne'
    have hwn : w ≠ 0 := hw.ne'
    calc (((if i = j then (1 : ℝ) else 0) * Real.sqrt w -
            y i * ((1 + phi' s) * y j / Real.sqrt w)) / Real.sqrt w ^ 2)
        = ((if i = j then (1 : ℝ) else 0) * Real.sqrt w ^ 2 -
            y i * ((1 + phi' s) * y j)) / (Real.sqrt w * Real.sqrt w ^ 2) := by
          field_simp [hne]
      _ = ((if i = j then (1 : ℝ) else 0) * w - y i * ((1 + phi' s) * y j)) /
            (Real.sqrt w * w) := by rw [hsq_rt]
      _ = (Real.sqrt w)⁻¹ * ((if i = j then (1 : ℝ) else 0) -
            (1 + phi' s) / w * y i * y j) := by field_simp [hne, hwn]
  rw [hjac, det4_rank_one_update]
  have h4 : (Real.sqrt w)⁻¹ ^ 4 = w⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hw.le]
  rw [h4]
  have hwn : w ≠ 0 := hw.ne'
  field_simp [hwn]
  rw [hw_def]; ring

private lemma det4_jac4_bMap_nonneg (y : Vec4) : 0 ≤ det4 (jac4 bMap y) := by
  rw [det4_jac4_bMap]
  have hw : 0 < sqNorm4 y + phi (sqNorm4 y) := denom_pos (sqNorm4_nonneg y)
  refine div_nonneg ?_ (by positivity)
  unfold phi phi'
  split_ifs with h
  · have hs : 0 ≤ sqNorm4 y := sqNorm4_nonneg y
    have hfac : (1 - sqNorm4 y) ^ 4 - sqNorm4 y * (-4 * (1 - sqNorm4 y) ^ 3) =
        (1 - sqNorm4 y) ^ 3 * (1 + 3 * sqNorm4 y) := by ring
    rw [hfac]; positivity
  · norm_num

private lemma det4_jac4_bMap_zero : det4 (jac4 bMap 0) = 1 := by
  rw [det4_jac4_bMap, show sqNorm4 0 = 0 by simp [sqNorm4]]; simp [phi, phi']

private lemma box4Int_pos_of_cont {F : Vec4 → ℝ} (hF : Continuous F)
    (hnn : ∀ y : Vec4, 0 ≤ F y) (h0 : 0 < F 0) : 0 < box4Int F := by
  have hlt : (-2 : ℝ) < 2 := by norm_num
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
  let G3 : (ℝ × ℝ) × ℝ → ℝ := fun p => ∫ x3 in (-2 : ℝ)..2, F (mkV4 p.1.1 p.1.2 p.2 x3)
  let G2 : ℝ × ℝ → ℝ := fun p => ∫ x2 in (-2 : ℝ)..2, G3 (p, x2)
  let G1 : ℝ → ℝ := fun x0 => ∫ x1 in (-2 : ℝ)..2, G2 (x0, x1)
  have hc3 : Continuous G3 :=
    cont_param_int (f := fun (p : (ℝ × ℝ) × ℝ) x3 => F (mkV4 p.1.1 p.1.2 p.2 x3))
      (hF.comp (continuous_mkV4
        (continuous_fst.comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst) continuous_snd))
  have hc2 : Continuous G2 := cont_param_int (f := fun p x2 => G3 (p, x2)) hc3
  have hc1 : Continuous G1 := cont_param_int (f := fun x0 x1 => G2 (x0, x1)) hc2
  have hn3 : ∀ p, 0 ≤ G3 p := fun _ =>
    intervalIntegral.integral_nonneg hlt.le (fun _ _ => hnn _)
  have hn2 : ∀ p, 0 ≤ G2 p := fun p =>
    intervalIntegral.integral_nonneg hlt.le (fun x2 _ => hn3 (p, x2))
  have hn1 : ∀ x0, 0 ≤ G1 x0 := fun x0 =>
    intervalIntegral.integral_nonneg hlt.le (fun x1 _ => hn2 (x0, x1))
  have hp3 : 0 < G3 ((0, 0), 0) :=
    intervalIntegral.integral_pos hlt
      (hF.comp (continuous_mkV4 continuous_const continuous_const continuous_const
        continuous_id)).continuousOn
      (fun _ _ => hnn _)
      ⟨0, hmem0, by
        have : mkV4 0 0 0 0 = 0 := by
          funext i; match i with | 0 | 1 | 2 | 3 => rfl
        rwa [this]⟩
  have hp2 : 0 < G2 (0, 0) :=
    intervalIntegral.integral_pos hlt
      (hc3.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x2 _ => hn3 ((0, 0), x2)) ⟨0, hmem0, hp3⟩
  have hp1 : 0 < G1 0 :=
    intervalIntegral.integral_pos hlt
      (hc2.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x1 _ => hn2 (0, x1)) ⟨0, hmem0, hp2⟩
  exact intervalIntegral.integral_pos hlt hc1.continuousOn (fun x0 _ => hn1 x0) ⟨0, hmem0, hp1⟩

private lemma box4Int_det4_bMap_pos : 0 < box4Int (fun y => det4 (jac4 bMap y)) :=
  box4Int_pos_of_cont (continuous_det4_jac4 contDiff_bMap) det4_jac4_bMap_nonneg
    (by rw [det4_jac4_bMap_zero]; norm_num)

private lemma no_smooth_sphere_extension {a : Vec4 → Vec4}
    (ha_cd : ContDiff ℝ 2 a) (ha_unit : ∀ y : Vec4, sqNorm4 (a y) = 1)
    (ha_out : ∀ y : Vec4, 1 ≤ sqNorm4 y → a y = fun i => y i / Real.sqrt (sqNorm4 y)) :
    False := by
  have heq : ∀ y : Vec4, 1 ≤ sqNorm4 y → a y = bMap y := by
    intro y hy; rw [ha_out y hy]
    funext i; unfold bMap phi; rw [if_neg (not_lt.2 hy), add_zero]
  have hzero : ∀ y : Vec4, det4 (jac4 a y) = 0 := by
    intro y
    have horth : ∀ j : Fin 4,
        a y 0 * jac4 a y 0 j + a y 1 * jac4 a y 1 j +
        a y 2 * jac4 a y 2 j + a y 3 * jac4 a y 3 j = 0 := by
      intro j
      have hd : ∀ i : Fin 4, HasDerivAt (fun s => a (Function.update y j s) i ^ 2)
          (2 * a y i * jac4 a y i j) (y j) := fun i => by
        have hi := hasDerivAt_comp_update j
          (fun z => (contDiff_pi.1 ha_cd i).differentiable (by norm_num) z) y (y j)
        exact ((hi.pow 2).congr_deriv (by rw [Function.update_eq_self]; unfold jac4; ring))
      have hsum : HasDerivAt (fun s => sqNorm4 (a (Function.update y j s)))
          (2 * a y 0 * jac4 a y 0 j + 2 * a y 1 * jac4 a y 1 j +
           2 * a y 2 * jac4 a y 2 j + 2 * a y 3 * jac4 a y 3 j) (y j) :=
        (((hd 0).add (hd 1)).add (hd 2)).add (hd 3)
      have hconst : (fun s => sqNorm4 (a (Function.update y j s))) = fun _ => (1 : ℝ) :=
        funext fun s => ha_unit _
      rw [hconst] at hsum
      linarith [hsum.deriv.symm.trans (deriv_const (y j) (1 : ℝ))]
    exact det4_eq_zero_of_row_dep (jac4 a y) (a y) (ha_unit y)
      (horth 0) (horth 1) (horth 2) (horth 3)
  have hbox0 : box4Int (fun y => det4 (jac4 a y)) = 0 := by unfold box4Int; simp [hzero]
  linarith [box4Int_det4_eq ha_cd contDiff_bMap heq, box4Int_det4_bMap_pos]

/-! ### Section 6: Stereographic pullback, collar constancy, and `OMA.disproof` -/

private noncomputable def stereoVec (y : Vec4) : E5 :=
  WithLp.toLp 2 fun i : Fin 5 =>
    match i with
    | ⟨0, _⟩ => 2 * y 0 / (1 + sqNorm4 y)
    | ⟨1, _⟩ => 2 * y 1 / (1 + sqNorm4 y)
    | ⟨2, _⟩ => 2 * y 2 / (1 + sqNorm4 y)
    | ⟨3, _⟩ => 2 * y 3 / (1 + sqNorm4 y)
    | ⟨4, _⟩ => (1 - sqNorm4 y) / (1 + sqNorm4 y)

private lemma stereoVec_mem (y : Vec4) : stereoVec y ∈ Metric.sphere (0 : E5) 1 := by
  have hp : 0 < 1 + sqNorm4 y := by linarith [sqNorm4_nonneg y]
  simp only [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖stereoVec y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
    have hne : 1 + sqNorm4 y ≠ 0 := hp.ne'
    change (2 * y 0 / (1 + sqNorm4 y)) ^ 2 + (2 * y 1 / (1 + sqNorm4 y)) ^ 2 +
      (2 * y 2 / (1 + sqNorm4 y)) ^ 2 + (2 * y 3 / (1 + sqNorm4 y)) ^ 2 +
      ((1 - sqNorm4 y) / (1 + sqNorm4 y)) ^ 2 = 1
    unfold sqNorm4 at hne ⊢; field_simp [hne]; ring
  nlinarith [norm_nonneg (stereoVec y)]

private noncomputable def stereo (y : Vec4) : S4 :=
  ⟨stereoVec y, stereoVec_mem y⟩

private lemma contDiff_stereoVec : ContDiff ℝ (⊤ : ℕ∞) stereoVec := by
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => 1 + sqNorm4 y) :=
    contDiff_const.add contDiff_sqNorm4
  have hne : ∀ y : Vec4, 1 + sqNorm4 y ≠ 0 := fun y => by linarith [sqNorm4_nonneg y]
  match i with
  | 0 => exact (contDiff_const.mul (contDiff_v4_coord 0)).div hden hne
  | 1 => exact (contDiff_const.mul (contDiff_v4_coord 1)).div hden hne
  | 2 => exact (contDiff_const.mul (contDiff_v4_coord 2)).div hden hne
  | 3 => exact (contDiff_const.mul (contDiff_v4_coord 3)).div hden hne
  | 4 => exact (contDiff_const.sub contDiff_sqNorm4).div hden hne

private lemma contMDiff_stereo : ContMDiff (𝓘(ℝ, Vec4)) (𝓡 4) (⊤ : ℕ∞) stereo :=
  let _ : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  contDiff_stereoVec.contMDiff.codRestrict_sphere _

private lemma uVec_stereoVec {y : Vec4} (hy : 0 < sqNorm4 y) :
    uVec (stereoVec y) = fun i => y i / Real.sqrt (sqNorm4 y) := by
  have hp : 0 < 1 + sqNorm4 y := by linarith
  have hr4 : r4Sq (stereoVec y) = 4 * sqNorm4 y / (1 + sqNorm4 y) ^ 2 := by
    change (2 * y 0 / (1 + sqNorm4 y)) ^ 2 + (2 * y 1 / (1 + sqNorm4 y)) ^ 2 +
      (2 * y 2 / (1 + sqNorm4 y)) ^ 2 + (2 * y 3 / (1 + sqNorm4 y)) ^ 2 =
      4 * sqNorm4 y / (1 + sqNorm4 y) ^ 2
    unfold sqNorm4; field_simp [hp.ne']; ring
  have hrt : Real.sqrt (r4Sq (stereoVec y)) = 2 * Real.sqrt (sqNorm4 y) / (1 + sqNorm4 y) := by
    rw [hr4, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le,
      show (4 : ℝ) * sqNorm4 y = 2 ^ 2 * sqNorm4 y by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  funext i; unfold uVec; rw [hrt]
  have h1 : 1 + sqNorm4 y ≠ 0 := hp.ne'
  have h2 : Real.sqrt (sqNorm4 y) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  match i with
  | 0 =>
    change (2 * y 0 / (1 + sqNorm4 y)) / (2 * Real.sqrt (sqNorm4 y) / (1 + sqNorm4 y)) =
      y 0 / Real.sqrt (sqNorm4 y)
    field_simp [h1, h2]
  | 1 =>
    change (2 * y 1 / (1 + sqNorm4 y)) / (2 * Real.sqrt (sqNorm4 y) / (1 + sqNorm4 y)) =
      y 1 / Real.sqrt (sqNorm4 y)
    field_simp [h1, h2]
  | 2 =>
    change (2 * y 2 / (1 + sqNorm4 y)) / (2 * Real.sqrt (sqNorm4 y) / (1 + sqNorm4 y)) =
      y 2 / Real.sqrt (sqNorm4 y)
    field_simp [h1, h2]
  | 3 =>
    change (2 * y 3 / (1 + sqNorm4 y)) / (2 * Real.sqrt (sqNorm4 y) / (1 + sqNorm4 y)) =
      y 3 / Real.sqrt (sqNorm4 y)
    field_simp [h1, h2]

private lemma const_along_curve {Ann : Set Vec4} {q : Vec4 → MatC 2}
    (hq_diff : ∀ y ∈ Ann, DifferentiableAt ℝ q y)
    (hq_zero : ∀ y ∈ Ann, fderiv ℝ q y = 0)
    {γ : ℝ → Vec4} (hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ann)
    (hγ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t) :
    q (γ 1) = q (γ 0) := by
  funext i j
  let g : ℝ → ℂ := fun s => q (γ s) i j
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
    let L : MatC 2 →L[ℝ] ℂ :=
      ({ toFun := fun A : MatC 2 => A i j
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : MatC 2 →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hL : HasFDerivAt (𝕜 := ℝ) L L (q (γ t)) := L.hasFDerivAt
    have hq_ij : HasFDerivAt (𝕜 := ℝ) (fun z => q z i j) 0 (γ t) := by
      have h0 : HasFDerivAt (𝕜 := ℝ) (fun z => q z i j) (L.comp (fderiv ℝ q (γ t))) (γ t) :=
        hL.comp (γ t) (hq_diff (γ t) (hγ_in t ht')).hasFDerivAt
      rw [hq_zero (γ t) (hγ_in t ht'), ContinuousLinearMap.comp_zero] at h0
      exact h0
    exact (hq_ij.comp_hasDerivAt t (hγ_diff t ht').hasDerivAt).congr_deriv rfl
  have hint : IntervalIntegrable (deriv g) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioc
    exact (hd t (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self ht)).deriv.symm
  have hftc := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1) (f := g)
    (fun t ht => (hd t ht).differentiableAt) hint
  have hzero : ∫ t in (0 : ℝ)..1, deriv g t = 0 := by
    rw [intervalIntegral.integral_congr (fun t ht => (hd t ht).deriv),
      intervalIntegral.integral_zero]
  rw [hzero] at hftc
  exact sub_eq_zero.1 hftc.symm

private lemma radial_sq_mem {ε r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : 1 - ε < r ^ 2) (h2 : r ^ 2 < 1 + ε) : |((1 - t) * r + t) ^ 2 - 1| < ε := by
  rw [abs_lt]
  set u := (1 - t) * r + t
  by_cases hle : r ≤ 1
  · have ha : r ≤ u := by nlinarith
    have hb : u ≤ 1 := by nlinarith
    constructor <;> nlinarith
  · have hgt : 1 < r := not_le.1 hle
    have ha : 1 ≤ u := by nlinarith
    have hb : u ≤ r := by nlinarith
    constructor <;> nlinarith

private lemma const_along_chord {ε : ℝ} (hε0 : 0 < ε) {q : Vec4 → MatC 2}
    (hq_diff : ∀ y, |sqNorm4 y - 1| < ε → DifferentiableAt ℝ q y)
    (hq_zero : ∀ y, |sqNorm4 y - 1| < ε → fderiv ℝ q y = 0)
    {u v : Vec4} (hu : sqNorm4 u = 1) (hv : sqNorm4 v = 1)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < sqNorm4 ((1 - t) • u + t • v)) : q v = q u := by
  let w : ℝ → Vec4 := fun t => (1 - t) • u + t • v
  let γ : ℝ → Vec4 := fun t => (Real.sqrt (sqNorm4 (w t)))⁻¹ • w t
  have hγ1 : γ 1 = v := by simp [γ, w, hv]
  have hγ0 : γ 0 = u := by simp [γ, w, hu]
  rw [← hγ1, ← hγ0]
  refine const_along_curve (Ann := {z | |sqNorm4 z - 1| < ε}) hq_diff hq_zero
    (fun t ht => ?_) (fun t ht => ?_)
  · have hp := hpos t ht
    have hsq : sqNorm4 (γ t) = 1 := by
      have hsr : Real.sqrt (sqNorm4 (w t)) ^ 2 = sqNorm4 (w t) := Real.sq_sqrt hp.le
      calc sqNorm4 (γ t)
          = ((Real.sqrt (sqNorm4 (w t)))⁻¹) ^ 2 * sqNorm4 (w t) := by
            change ((Real.sqrt (sqNorm4 (w t)))⁻¹ * w t 0) ^ 2 +
              ((Real.sqrt (sqNorm4 (w t)))⁻¹ * w t 1) ^ 2 +
              ((Real.sqrt (sqNorm4 (w t)))⁻¹ * w t 2) ^ 2 +
              ((Real.sqrt (sqNorm4 (w t)))⁻¹ * w t 3) ^ 2 = _
            unfold sqNorm4; ring
        _ = (sqNorm4 (w t))⁻¹ * sqNorm4 (w t) := by rw [inv_pow, hsr]
        _ = 1 := inv_mul_cancel₀ hp.ne'
    change |sqNorm4 (γ t) - 1| < ε; rw [hsq, sub_self, abs_zero]; exact hε0
  · have hw_d : DifferentiableAt ℝ w t :=
      (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).smul_const u).add
        (differentiableAt_id.smul_const v)
    have hs_d : DifferentiableAt ℝ (fun s => sqNorm4 (w s)) t :=
      (contDiff_sqNorm4.differentiable (by simp) (w t)).comp t hw_d
    exact ((hs_d.sqrt (hpos t ht).ne').inv (Real.sqrt_pos.2 (hpos t ht)).ne').smul hw_d

private lemma const_on_unit_sphere {ε : ℝ} (hε0 : 0 < ε) {q : Vec4 → MatC 2}
    (hq_diff : ∀ y, |sqNorm4 y - 1| < ε → DifferentiableAt ℝ q y)
    (hq_zero : ∀ y, |sqNorm4 y - 1| < ε → fderiv ℝ q y = 0)
    {u v : Vec4} (hu : sqNorm4 u = 1) (hv : sqNorm4 v = 1) : q v = q u := by
  by_cases hneg : v = -u
  · subst hneg
    let m : Vec4 := mkV4 (-u 1) (u 0) (-u 3) (u 2)
    have hm : sqNorm4 m = 1 := by unfold sqNorm4 m mkV4; unfold sqNorm4 at hu; linarith
    have horth : u 0 * m 0 + u 1 * m 1 + u 2 * m 2 + u 3 * m 3 = 0 := by
      simp [m, mkV4]; ring
    have hp1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < sqNorm4 ((1 - t) • u + t • m) := by
      intro t _
      have he : sqNorm4 ((1 - t) • u + t • m) = (1 - t) ^ 2 + t ^ 2 := by
        unfold sqNorm4 at hu hm ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc ((1 - t) * u 0 + t * m 0) ^ 2 + ((1 - t) * u 1 + t * m 1) ^ 2 +
            ((1 - t) * u 2 + t * m 2) ^ 2 + ((1 - t) * u 3 + t * m 3) ^ 2
            = (1 - t) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) +
              t ^ 2 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) +
              2 * (1 - t) * t * (u 0 * m 0 + u 1 * m 1 + u 2 * m 2 + u 3 * m 3) := by ring
          _ = (1 - t) ^ 2 + t ^ 2 := by rw [hu, hm, horth]; ring
      rw [he]; nlinarith [sq_nonneg (t - 1 / 2)]
    have hp2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < sqNorm4 ((1 - t) • m + t • (-u)) := by
      intro t _
      have he : sqNorm4 ((1 - t) • m + t • (-u)) = (1 - t) ^ 2 + t ^ 2 := by
        unfold sqNorm4 at hu hm ⊢
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        calc ((1 - t) * m 0 + t * -u 0) ^ 2 + ((1 - t) * m 1 + t * -u 1) ^ 2 +
            ((1 - t) * m 2 + t * -u 2) ^ 2 + ((1 - t) * m 3 + t * -u 3) ^ 2
            = (1 - t) ^ 2 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) +
              t ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) -
              2 * (1 - t) * t * (u 0 * m 0 + u 1 * m 1 + u 2 * m 2 + u 3 * m 3) := by ring
          _ = (1 - t) ^ 2 + t ^ 2 := by rw [hu, hm, horth]; ring
      rw [he]; nlinarith [sq_nonneg (t - 1 / 2)]
    have hnu : sqNorm4 (-u) = 1 := by unfold sqNorm4; simp; exact hu
    exact (const_along_chord hε0 hq_diff hq_zero hm hnu hp2).trans
      (const_along_chord hε0 hq_diff hq_zero hu hm hp1)
  · refine const_along_chord hε0 hq_diff hq_zero hu hv (fun t ht => ?_)
    have hdot : -1 < u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
      have hdiff : 0 < sqNorm4 (v + u) := by
        by_contra hle
        have h0 : sqNorm4 (v + u) = 0 := le_antisymm (not_lt.1 hle) (sqNorm4_nonneg _)
        apply hneg; funext i
        have hc0 : (v 0 + u 0) ^ 2 + (v 1 + u 1) ^ 2 + (v 2 + u 2) ^ 2 +
            (v 3 + u 3) ^ 2 = 0 := h0
        match i with
        | 0 => change v 0 = -u 0; nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1),
            sq_nonneg (v 2 + u 2), sq_nonneg (v 3 + u 3)]
        | 1 => change v 1 = -u 1; nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1),
            sq_nonneg (v 2 + u 2), sq_nonneg (v 3 + u 3)]
        | 2 => change v 2 = -u 2; nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1),
            sq_nonneg (v 2 + u 2), sq_nonneg (v 3 + u 3)]
        | 3 => change v 3 = -u 3; nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1),
            sq_nonneg (v 2 + u 2), sq_nonneg (v 3 + u 3)]
      unfold sqNorm4 at hu hv hdiff; simp only [Pi.add_apply] at hdiff; linarith
    have he : sqNorm4 ((1 - t) • u + t • v) = (1 - t) ^ 2 + t ^ 2 +
        2 * (1 - t) * t * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
      unfold sqNorm4 at hu hv ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ((1 - t) * u 0 + t * v 0) ^ 2 + ((1 - t) * u 1 + t * v 1) ^ 2 +
          ((1 - t) * u 2 + t * v 2) ^ 2 + ((1 - t) * u 3 + t * v 3) ^ 2
          = (1 - t) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) +
            t ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
            2 * (1 - t) * t * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by ring
        _ = _ := by rw [hu, hv]; ring
    rw [he]
    by_cases ht0 : t = 0
    · subst ht0; norm_num
    · by_cases ht1 : t = 1
      · subst ht1; norm_num
      · have : 0 < (1 - t) * t := mul_pos (sub_pos.2 (lt_of_le_of_ne ht.2 ht1))
          (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        nlinarith [sq_nonneg (1 - 2 * t)]

private lemma const_on_annulus {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {q : Vec4 → MatC 2}
    (hq_diff : ∀ y, |sqNorm4 y - 1| < ε → DifferentiableAt ℝ q y)
    (hq_zero : ∀ y, |sqNorm4 y - 1| < ε → fderiv ℝ q y = 0)
    {y : Vec4} (hy : |sqNorm4 y - 1| < ε) : q y = q (eBasis4 0) := by
  have hpos : 0 < sqNorm4 y := by rw [abs_lt] at hy; linarith
  set r : ℝ := Real.sqrt (sqNorm4 y)
  have hrt : 0 < r := Real.sqrt_pos.2 hpos
  have hrsq : r ^ 2 = sqNorm4 y := Real.sq_sqrt hpos.le
  let uy : Vec4 := r⁻¹ • y
  have huy : sqNorm4 uy = 1 := by
    calc sqNorm4 uy
        = (r⁻¹) ^ 2 * sqNorm4 y := by
          change (r⁻¹ * y 0) ^ 2 + (r⁻¹ * y 1) ^ 2 + (r⁻¹ * y 2) ^ 2 + (r⁻¹ * y 3) ^ 2 = _
          unfold sqNorm4; ring
      _ = (sqNorm4 y)⁻¹ * sqNorm4 y := by rw [inv_pow, hrsq]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hrad : q uy = q y := by
    let γ : ℝ → Vec4 := fun t => ((1 - t) + t * r⁻¹) • y
    have hγ1 : γ 1 = uy := by simp [γ, uy]
    have hγ0 : γ 0 = y := by simp [γ]
    rw [← hγ1, ← hγ0]
    refine const_along_curve (Ann := {z | |sqNorm4 z - 1| < ε}) hq_diff hq_zero
      (fun t ht => ?_) (fun t _ => ?_)
    · have hc : sqNorm4 (γ t) = ((1 - t) * r + t) ^ 2 := by
        have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = r ^ 2 := hrsq.symm
        have hfac : ((1 - t) + t * r⁻¹) * r = (1 - t) * r + t := by
          have := hrt.ne'; field_simp [this]
        calc sqNorm4 (γ t)
            = ((1 - t) + t * r⁻¹) ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
              change (((1 - t) + t * r⁻¹) * y 0) ^ 2 + (((1 - t) + t * r⁻¹) * y 1) ^ 2 +
                (((1 - t) + t * r⁻¹) * y 2) ^ 2 + (((1 - t) + t * r⁻¹) * y 3) ^ 2 = _
              ring
          _ = ((1 - t) + t * r⁻¹) ^ 2 * r ^ 2 := by rw [hsum]
          _ = (((1 - t) + t * r⁻¹) * r) ^ 2 := by ring
          _ = ((1 - t) * r + t) ^ 2 := by rw [hfac]
      change |sqNorm4 (γ t) - 1| < ε
      rw [hc]
      have hy' := abs_lt.1 hy
      exact radial_sq_mem hrt ht.1 ht.2 (by linarith [hrsq, hy'.1]) (by linarith [hrsq, hy'.2])
    · have hc : DifferentiableAt ℝ (fun t : ℝ => (1 - t) + t * r⁻¹) t :=
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).add
          (differentiableAt_id.mul_const r⁻¹)
      exact hc.smul_const y
  have hy0 : sqNorm4 (eBasis4 0) = 1 := by
    simp only [eBasis4, sqNorm4, Fin.reduceEq, if_true, if_false]; norm_num
  exact hrad.symm.trans (const_on_unit_sphere hε0 hq_diff hq_zero hy0 huy)

private lemma exists_collar {W : Set M6} (hW_open : IsOpen W) (hDW : D0 ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ p : S4, |p.1 4| < δ → (p, q0_S2) ∈ W := by
  let K : Set S4 := {p : S4 | (p, q0_S2) ∉ W}
  have hK_closed : IsClosed K :=
    (hW_open.preimage (continuous_id.prodMk continuous_const)).isClosed_compl
  by_cases hKe : K.Nonempty
  · have hf : Continuous (fun p : S4 => |p.1 4|) :=
      continuous_abs.comp ((continuous_e5_coord 4).comp continuous_subtype_val)
    obtain ⟨pm, hpmK, hpm_min⟩ := hK_closed.isCompact.exists_isMinOn hKe hf.continuousOn
    have hm_pos : 0 < |pm.1 4| := abs_pos.2 fun h0 => hpmK (hDW h0)
    refine ⟨min (1 / 8) |pm.1 4|, lt_min (by norm_num) hm_pos,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun p hp => ?_⟩
    by_contra hpW
    have hle : |pm.1 4| ≤ |p.1 4| := hpm_min hpW
    linarith [min_le_right (1 / 8 : ℝ) |pm.1 4|]
  · refine ⟨1 / 8, by norm_num, by norm_num, fun p _ => ?_⟩
    by_contra hpW
    exact hKe ⟨p, hpW⟩

private lemma connectedSpace_M6 : ConnectedSpace M6 := by
  have hr4 : 1 < Module.rank ℝ E5 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hr2 : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hc4 : IsConnected (Metric.sphere (0 : E5) 1) := isConnected_sphere hr4 (0 : E5) zero_le_one
  have hc2 : IsConnected (Metric.sphere (0 : E3) 1) := isConnected_sphere hr2 (0 : E3) zero_le_one
  let _ : ConnectedSpace S4 := isConnected_iff_connectedSpace.1 hc4
  let _ : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 hc2
  exact inferInstance

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489722.main) := by
  intro hmain
  let _ : ConnectedSpace M6 := connectedSpace_M6
  obtain ⟨gbar, W, hW_open, hDW, hWU, hconj⟩ := hmain I6 2 (by norm_num) finrank_E4_prod_E2
    P0 D0 U0 Ug0 O0
    isClosed_D0 isCompact_D0 D0_nonempty
    isOpen_U0 D0_sub_U0
    isOpen_Ug0 closure_U0_sub_Ug0
    isOpen_Ug0 D0_sub_O0
    hasFin2CWType_D0_compl
    nabla1 nabla2 isFlatOn_nabla1 isFlatOn_nabla2
    g0 g0_conjugates
  obtain ⟨δ, hδ_pos, _, hcollar⟩ := exists_collar hW_open hDW
  set ε : ℝ := min (1 / 2) δ with hε_def
  have hε_pos : 0 < ε := lt_min (by norm_num) hδ_pos
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  let Ann : Set Vec4 := {y : Vec4 | |sqNorm4 y - 1| < ε}
  have hAnn_open : IsOpen Ann :=
    isOpen_lt (continuous_abs.comp (contDiff_sqNorm4.continuous.sub continuous_const))
      continuous_const
  have hAnn_collar : ∀ y ∈ Ann, (stereo y, q0_S2) ∈ W := by
    intro y hy
    apply hcollar
    change |(1 - sqNorm4 y) / (1 + sqNorm4 y)| < δ
    rw [abs_div, abs_of_pos (a := 1 + sqNorm4 y) (by linarith [sqNorm4_nonneg y])]
    have hy' : |sqNorm4 y - 1| < ε := hy
    have hgt1 : 1 < 1 + sqNorm4 y := by rw [abs_lt] at hy'; linarith [hε_le]
    have hnum : |1 - sqNorm4 y| < ε := by rwa [abs_sub_comm]
    calc |1 - sqNorm4 y| / (1 + sqNorm4 y)
        ≤ |1 - sqNorm4 y| := div_le_self (abs_nonneg _) hgt1.le
      _ < ε := hnum
      _ ≤ δ := min_le_right _ _
  let slice : Vec4 → M6 := fun y => (stereo y, q0_S2)
  have hslice_md : ContMDiff (𝓘(ℝ, Vec4)) I6 (⊤ : ℕ∞) slice :=
    contMDiff_stereo.prodMk contMDiff_const
  let h : Vec4 → MatC 2 := fun y => gbar.map () (slice y)
  let h0 : Vec4 → MatC 2 := fun y => g0.map () (slice y)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hgb : ContMDiff I6 (𝓘(ℝ, MatC 2)) (⊤ : ℕ∞) (gbar.map ()) := by
      have hm := gbar.map_smooth ()
      rw [show P0.openSet () ∩ Set.univ = Set.univ from by simp [P0]] at hm
      exact contMDiffOn_univ.1 hm
    exact contMDiff_iff_contDiff.1 (hgb.comp hslice_md)
  have hh0_eq : ∀ y ∈ Ann, h0 y = quatToSU2 (fun i => y i / Real.sqrt (sqNorm4 y)) := by
    intro y hy
    have hy' : |sqNorm4 y - 1| < ε := hy
    have hpos : 0 < sqNorm4 y := by rw [abs_lt] at hy'; linarith
    exact congrArg quatToSU2 (uVec_stereoVec hpos)
  have hh0_cd : ContDiffOn ℝ (⊤ : ℕ∞) h0 Ann := by
    have h1 : ContMDiffOn I6 (𝓘(ℝ, MatC 2)) (⊤ : ℕ∞) (g0.map ()) Ug0 := by
      have hm := g0.map_smooth ()
      rwa [show P0.openSet () ∩ Ug0 = Ug0 from by simp [P0]] at hm
    refine contMDiffOn_iff_contDiffOn.1 (h1.comp hslice_md.contMDiffOn fun y hy => ?_)
    exact closure_U0_sub_Ug0 (subset_closure (hWU (hAnn_collar y hy)))
  let q : Vec4 → MatC 2 := fun y => matMul (h y) (matConjT (h0 y))
  have hq_diff : ∀ y, |sqNorm4 y - 1| < ε → DifferentiableAt ℝ q y := fun y hy =>
    (contDiffAt_matMul hh_cd.contDiffAt
      (matConjTCLM.contDiff.contDiffAt.comp y
        (hh0_cd.contDiffAt (hAnn_open.mem_nhds hy)))).differentiableAt (by simp)
  have hq_fderiv : ∀ y, |sqNorm4 y - 1| < ε → fderiv ℝ q y = 0 := by
    intro y hy
    have hmemW : slice y ∈ W := hAnn_collar y hy
    have hmemU : slice y ∈ U0 := hWU hmemW
    have hmemUg : slice y ∈ Ug0 := closure_U0_sub_Ug0 (subset_closure hmemU)
    have hsu_h : IsSU 2 (h y) := gbar.map_mem () (slice y) trivial trivial
    have hsu_h0 : IsSU 2 (h0 y) := g0.map_mem () (slice y) trivial hmemUg
    have hmd_gbar : MDifferentiableAt I6 (𝓘(ℝ, MatC 2)) (gbar.map ()) (slice y) := by
      have hm := (gbar.map_smooth ()).mdifferentiableOn (by simp)
      rw [show P0.openSet () ∩ Set.univ = Set.univ from by simp [P0]] at hm
      exact hm.mdifferentiableAt Filter.univ_mem
    have hmd_g0 : MDifferentiableAt I6 (𝓘(ℝ, MatC 2)) (g0.map ()) (slice y) := by
      have hm := (g0.map_smooth ()).mdifferentiableOn (by simp)
      rw [show P0.openSet () ∩ Ug0 = Ug0 from by simp [P0]] at hm
      exact hm.mdifferentiableAt (isOpen_Ug0.mem_nhds hmemUg)
    have hmd_sl : MDifferentiableAt (𝓘(ℝ, Vec4)) I6 slice y :=
      (hslice_md y).mdifferentiableAt (by simp)
    have hdh : ∀ v : Vec4, fderiv ℝ h y v =
        mfderiv I6 (𝓘(ℝ, MatC 2)) (gbar.map ()) (slice y)
          (mfderiv (𝓘(ℝ, Vec4)) I6 slice y v) := by
      intro v
      have hc := congr_arg (fun L => L v) (mfderiv_comp y hmd_gbar hmd_sl)
      rw [mfderiv_eq_fderiv] at hc
      exact hc
    have hdh0 : ∀ v : Vec4, fderiv ℝ h0 y v =
        mfderiv I6 (𝓘(ℝ, MatC 2)) (g0.map ()) (slice y)
          (mfderiv (𝓘(ℝ, Vec4)) I6 slice y v) := by
      intro v
      have hc := congr_arg (fun L => L v) (mfderiv_comp y hmd_g0 hmd_sl)
      rw [mfderiv_eq_fderiv] at hc
      exact hc
    have hdh_eq : ∀ v : Vec4,
        matMul (matConjT (h y)) (fderiv ℝ h y v) =
          matMul (matConjT (h0 y)) (fderiv ℝ h0 y v) := by
      intro v
      rw [hdh v, hdh0 v]
      have e1 := hconj () (slice y) (mfderiv (𝓘(ℝ, Vec4)) I6 slice y v) trivial hmemW
      have e2 := g0_conjugates () (slice y) (mfderiv (𝓘(ℝ, Vec4)) I6 slice y v) trivial hmemU
      change matMul (matMul (matConjT (h y)) 0) (h y) +
          matMul (matConjT (h y)) _ = _ at e1
      change matMul (matMul (matConjT (h0 y)) 0) (h0 y) +
          matMul (matConjT (h0 y)) _ = _ at e2
      rw [matMul2_zero, zero_matMul2, zero_add] at e1 e2
      exact e1.trans e2.symm
    have hfd_h : HasFDerivAt h (fderiv ℝ h y) y :=
      (hh_cd.differentiable (by simp) y).hasFDerivAt
    have hfd_h0 : HasFDerivAt h0 (fderiv ℝ h0 y) y :=
      ((hh0_cd.contDiffAt (hAnn_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hfd_h0c : HasFDerivAt (fun z => matConjT (h0 z))
        (matConjTCLM.comp (fderiv ℝ h0 y)) y :=
      matConjTCLM.hasFDerivAt.comp y hfd_h0
    have hfd_q := hasFDerivAt_matMul hfd_h hfd_h0c
    have hfd_id := hasFDerivAt_matMul hfd_h0 hfd_h0c
    have hid_ev : (fun z => matMul (h0 z) (matConjT (h0 z))) =ᶠ[nhds y] fun _ => matOne 2 := by
      filter_upwards [hAnn_open.mem_nhds hy] with z hz
      exact (g0.map_mem () (slice z) trivial
        (closure_U0_sub_Ug0 (subset_closure (hWU (hAnn_collar z hz))))).2.1
    have hid_zero : fderiv ℝ (fun z => matMul (h0 z) (matConjT (h0 z))) y = 0 := by
      rw [hid_ev.fderiv_eq]; exact fderiv_const_apply _
    rw [hfd_q.fderiv]
    ext v : 1
    have hdh_mul : fderiv ℝ h y v =
        matMul (h y) (matMul (matConjT (h0 y)) (fderiv ℝ h0 y v)) := by
      have hm := congr_arg (matMul (h y)) (hdh_eq v)
      rw [← matMul2_assoc, hsu_h.2.1, one_matMul2] at hm
      exact hm
    have hrel := congr_arg (fun L => L v) (hfd_id.fderiv.symm.trans hid_zero)
    change matMul (fderiv ℝ h0 y v) (matConjT (h0 y)) +
        matMul (h0 y) (matConjT (fderiv ℝ h0 y v)) = 0 at hrel
    have hdh0c : matConjT (fderiv ℝ h0 y v) =
        -matMul (matConjT (h0 y)) (matMul (fderiv ℝ h0 y v) (matConjT (h0 y))) := by
      have hm := congr_arg (matMul (matConjT (h0 y))) hrel
      rw [matMul2_add, matMul2_zero, ← matMul2_assoc (matConjT (h0 y)) (h0 y),
        hsu_h0.1, one_matMul2] at hm
      exact eq_neg_of_add_eq_zero_right hm
    change matMul (fderiv ℝ h y v) (matConjT (h0 y)) +
        matMul (h y) (matConjT (fderiv ℝ h0 y v)) = 0
    rw [hdh_mul, hdh0c, matMul2_assoc]
    have hneg : ∀ A B : MatC 2, matMul A (-B) = -matMul A B := fun A B => by
      funext i j; simp only [matMul2_apply, Pi.neg_apply]; ring
    rw [hneg, matMul2_assoc, add_neg_cancel]
  have hy0 : eBasis4 0 ∈ Ann := by
    change |sqNorm4 (eBasis4 0) - 1| < ε
    simp only [eBasis4, sqNorm4, Fin.reduceEq, if_true, if_false]; norm_num; exact hε_pos
  set c : MatC 2 := q (eBasis4 0) with hc_def
  have hc_su : IsSU 2 c := by
    have h1 := gbar.map_mem () (slice (eBasis4 0)) trivial trivial
    have h2 := g0.map_mem () (slice (eBasis4 0)) trivial
      (closure_U0_sub_Ug0 (subset_closure (hWU (hAnn_collar _ hy0))))
    exact isSU2_mul h1 (isSU2_conjT h2)
  have hh_eq : ∀ y ∈ Ann, matMul (matConjT c) (h y) =
      quatToSU2 (fun i => y i / Real.sqrt (sqNorm4 y)) := by
    intro y hy
    have hsu_h0 := g0.map_mem () (slice y) trivial
      (closure_U0_sub_Ug0 (subset_closure (hWU (hAnn_collar y hy))))
    have hqc : q y = c := const_on_annulus hε_pos hε_le hq_diff hq_fderiv hy
    have h1 := congr_arg (fun A => matMul A (h0 y)) hqc
    dsimp only [q] at h1
    rw [matMul2_assoc, hsu_h0.1, matMul2_one] at h1
    have h2 := congr_arg (matMul (matConjT c)) h1
    rw [← matMul2_assoc, hc_su.1, one_matMul2] at h2
    exact h2.trans (hh0_eq y hy)
  let a : Vec4 → Vec4 := fun y =>
    if sqNorm4 y < 1 + ε / 2 then su2ToQuat (matMul (matConjT c) (h y))
    else fun i => y i / Real.sqrt (sqNorm4 y)
  have ha_cd : ContDiff ℝ 2 a := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : sqNorm4 y < 1 + ε / 2
    · have hopen : IsOpen {z : Vec4 | sqNorm4 z < 1 + ε / 2} :=
        isOpen_lt contDiff_sqNorm4.continuous continuous_const
      have hev : a =ᶠ[nhds y] fun z => su2ToQuat (matMul (matConjT c) (h z)) := by
        filter_upwards [hopen.mem_nhds hy] with z hz; exact if_pos hz
      have hcd : ContDiffAt ℝ 2 (fun z => su2ToQuat (matMul (matConjT c) (h z))) y :=
        (su2ToQuatCLM.contDiff.contDiffAt.comp y
          ((matMulCLM (matConjT c)).contDiff.contDiffAt.comp y hh_cd.contDiffAt)).of_le
            two_le_infty
      exact hcd.congr_of_eventuallyEq hev
    · have hy' : 1 + ε / 2 ≤ sqNorm4 y := not_lt.1 hy
      have hgt : 1 - ε < sqNorm4 y := by linarith
      have hopen : IsOpen {z : Vec4 | 1 - ε < sqNorm4 z} :=
        isOpen_lt continuous_const contDiff_sqNorm4.continuous
      have hev : a =ᶠ[nhds y] fun z i => z i / Real.sqrt (sqNorm4 z) := by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        dsimp only [a]
        split_ifs with hlt
        · have hzA : z ∈ Ann := by
            change |sqNorm4 z - 1| < ε; rw [abs_lt]
            have hz' : 1 - ε < sqNorm4 z := hz
            constructor <;> linarith
          rw [hh_eq z hzA, su2ToQuat_quatToSU2]
        · rfl
      have hpos : 0 < sqNorm4 y := by linarith
      have hcd : ContDiffAt ℝ 2 (fun z i => z i / Real.sqrt (sqNorm4 z)) y :=
        contDiffAt_pi.2 fun i =>
          ((contDiff_v4_coord i).contDiffAt.of_le two_le_infty).div
            ((contDiff_sqNorm4.contDiffAt.of_le two_le_infty).sqrt hpos.ne')
            (Real.sqrt_pos.2 hpos).ne'
      exact hcd.congr_of_eventuallyEq hev
  have ha_unit : ∀ y : Vec4, sqNorm4 (a y) = 1 := by
    intro y
    dsimp only [a]
    split_ifs with hlt
    · exact su2ToQuat_sqNorm4 _ (isSU2_mul (isSU2_conjT hc_su)
        (gbar.map_mem () (slice y) trivial trivial))
    · have hge : 1 + ε / 2 ≤ sqNorm4 y := not_lt.1 hlt
      have hp : 0 < sqNorm4 y := by linarith
      unfold sqNorm4
      simp only [div_pow]
      rw [← add_div, ← add_div, ← add_div]
      change sqNorm4 y / Real.sqrt (sqNorm4 y) ^ 2 = 1
      rw [Real.sq_sqrt hp.le, div_self hp.ne']
  have ha_out : ∀ y : Vec4, 1 ≤ sqNorm4 y → a y = fun i => y i / Real.sqrt (sqNorm4 y) := by
    intro y hy
    dsimp only [a]
    split_ifs with hlt
    · have hyA : y ∈ Ann := by
        change |sqNorm4 y - 1| < ε; rw [abs_lt]; constructor <;> linarith
      rw [hh_eq y hyA, su2ToQuat_quatToSU2]
    · rfl
  exact no_smooth_sphere_extension ha_cd ha_unit ha_out
