import OMAStatements.S_mo_472595
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.UrysohnsLemma

/-!
# Solution to mo-472595: Stability of Holder constants of frozen Ito stochastic integrals

We answer the question affirmatively by establishing that for every `t in [0, T]`, the frozen
Ito process `X_t = X_0 + int_0^t sigma(s, X_0) dB_s` admits the explicit probability density
function
  `l_t(x) = int_{R^d} g_{t * A_t(z)}(x - z) l_0(z) dz`   (`t > 0`),   `l_0(x)`   (`t = 0`),
where `A_t(z) = (1 / t) int_0^t sigma_s(z) sigma_s(z)^T ds` and `g_A` is the centered Gaussian
kernel with covariance `A`, via `L^2` Ito isometry, shifted-Steklov `F_0`-measurable simple
approximations, conditional characteristic-function factorization, and Fourier uniqueness, and
then proving after the rescaling `z = x - sqrt(t) w` that `A_t` inherits scale-invariant uniform
ellipticity in `[1/C, C]` and uniform `beta`-Holder continuity, yielding a finite `t`-uniform
`alpha`-Holder bound over all `t in [0, T]` and `0 < |x - y| <= 1`.
-/

universe u

namespace MO472595Kernel

open MeasureTheory Filter
open scoped BigOperators Matrix

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def frobNormA {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin m, (M i j) ^ 2)

def diffMatrixA {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * M.transpose

def matApplyA {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (v : Euc m) : Euc d :=
  WithLp.toLp 2 (M.mulVec v.ofLp)

/-! ### Basic Frobenius norm and matrix-vector inequalities -/

lemma frobNormA_nonneg {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobNormA M :=
  Real.sqrt_nonneg _

lemma frobNormA_sq {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    frobNormA M ^ 2 = ∑ i : Fin d, ∑ j : Fin m, (M i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma entry_abs_le_frobNormA {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    |M i j| ≤ frobNormA M := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h1 : (M i j) ^ 2 ≤ ∑ l : Fin m, (M i l) ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (M i l)) (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum
    (fun r _ => Finset.sum_nonneg (fun l _ => sq_nonneg (M r l))) (Finset.mem_univ i))

lemma frobNormA_zero {d m : ℕ} : frobNormA (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  simp [frobNormA]

lemma frobNormA_neg {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : frobNormA (-M) = frobNormA M := by
  simp [frobNormA]

lemma frobNormA_transpose {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    frobNormA M.transpose = frobNormA M := by
  unfold frobNormA; rw [Finset.sum_comm]; rfl

lemma frobNormA_smul {d m : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin m) ℝ) :
    frobNormA (c • M) = |c| * frobNormA M := by
  unfold frobNormA
  have h : (∑ i : Fin d, ∑ j : Fin m, (c * M i j) ^ 2) =
      c ^ 2 * ∑ i : Fin d, ∑ j : Fin m, (M i j) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  change Real.sqrt (∑ i : Fin d, ∑ j : Fin m, (c * M i j) ^ 2) = _
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNormA_add_le {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobNormA (A + B) ≤ frobNormA A + frobNormA B := by
  have hcs : (∑ i : Fin d, ∑ j : Fin m, A i j * B i j) ≤ frobNormA A * frobNormA B := by
    have h1 : ∀ i : Fin d, (∑ j : Fin m, A i j * B i j) ≤
        Real.sqrt (∑ j, (A i j) ^ 2) * Real.sqrt (∑ j, (B i j) ^ 2) := fun i =>
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => A i j) (fun j => B i j))
    refine (Finset.sum_le_sum (fun i _ => h1 i)).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => Real.sqrt (∑ j, (A i j) ^ 2))
      (fun i => Real.sqrt (∑ j, (B i j) ^ 2))).trans ?_
    have hA2 : (∑ i : Fin d, Real.sqrt (∑ j, (A i j) ^ 2) ^ 2) = frobNormA A ^ 2 := by
      rw [frobNormA_sq]; exact Finset.sum_congr rfl (fun i _ =>
        Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))))
    have hB2 : (∑ i : Fin d, Real.sqrt (∑ j, (B i j) ^ 2) ^ 2) = frobNormA B ^ 2 := by
      rw [frobNormA_sq]; exact Finset.sum_congr rfl (fun i _ =>
        Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (B i j))))
    rw [hA2, hB2, Real.sqrt_sq (frobNormA_nonneg A), Real.sqrt_sq (frobNormA_nonneg B)]
  refine le_of_sq_le_sq ?_ (add_nonneg (frobNormA_nonneg A) (frobNormA_nonneg B))
  rw [frobNormA_sq]
  have hexp : (∑ i : Fin d, ∑ j : Fin m, (A i j + B i j) ^ 2) =
      frobNormA A ^ 2 + frobNormA B ^ 2 + 2 * ∑ i : Fin d, ∑ j : Fin m, A i j * B i j := by
    rw [frobNormA_sq, frobNormA_sq]
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  change (∑ i : Fin d, ∑ j : Fin m, (A i j + B i j) ^ 2) ≤ _
  rw [hexp]; nlinarith

lemma frobNormA_mul_le {d m k : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    frobNormA (A * B) ≤ frobNormA A * frobNormA B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobNormA_nonneg A) (frobNormA_nonneg B))
  rw [frobNormA_sq, mul_pow, frobNormA_sq, frobNormA_sq]
  have h1 : ∀ (i : Fin d) (l : Fin k),
      ((A * B) i l) ^ 2 ≤ (∑ j : Fin m, (A i j) ^ 2) * (∑ j : Fin m, (B j l) ^ 2) :=
    fun i l => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B j l)
  calc ∑ i : Fin d, ∑ l : Fin k, ((A * B) i l) ^ 2
      ≤ ∑ i : Fin d, ∑ l : Fin k, (∑ j : Fin m, (A i j) ^ 2) * (∑ j : Fin m, (B j l) ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => h1 i l))
    _ = (∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2) * (∑ j : Fin m, ∑ l : Fin k, (B j l) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; exact Finset.sum_comm

lemma euc_norm_sq {n : ℕ} (v : Euc n) : ‖v‖ ^ 2 = ∑ i : Fin n, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact Finset.sum_congr rfl (fun i _ => Real.norm_eq_abs (v.ofLp i) ▸ sq_abs (v.ofLp i))

lemma euc_inner_eq {n : ℕ} (u v : Euc n) :
    inner ℝ u v = ∑ i : Fin n, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm (v.ofLp i) (u.ofLp i))

lemma matApplyA_add {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (u v : Euc m) :
    matApplyA M (u + v) = matApplyA M u + matApplyA M v := by
  ext i; simp [matApplyA, Matrix.mulVec_add]

lemma matApplyA_smul {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (c : ℝ) (v : Euc m) :
    matApplyA M (c • v) = c • matApplyA M v := by
  ext i; simp [matApplyA, Matrix.mulVec_smul]

lemma matApplyA_comp {d m k : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (v : Euc k) : matApplyA (A * B) v = matApplyA A (matApplyA B v) := by
  ext i; simp [matApplyA, Matrix.mulVec_mulVec]

lemma matApplyA_one {d : ℕ} (v : Euc d) : matApplyA (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i; simp [matApplyA]

lemma matApplyA_norm_le {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (v : Euc m) :
    ‖matApplyA M v‖ ≤ frobNormA M * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobNormA_nonneg M) (norm_nonneg v))
  rw [euc_norm_sq, mul_pow, frobNormA_sq, euc_norm_sq]
  refine (Finset.sum_le_sum (fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => v.ofLp j))).trans
    (Finset.sum_mul Finset.univ (fun i => ∑ j, (M i j) ^ 2) _).symm.le

lemma inner_matApplyA_transpose {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (u : Euc m) (v : Euc d) :
    inner ℝ (matApplyA M u) v = inner ℝ u (matApplyA M.transpose v) := by
  simp only [euc_inner_eq, matApplyA, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma inner_diffMatrixA_eq_norm_sq {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (y : Euc d) :
    inner ℝ (matApplyA (diffMatrixA M) y) y = ‖matApplyA M.transpose y‖ ^ 2 := by
  unfold diffMatrixA
  rw [matApplyA_comp, inner_matApplyA_transpose, real_inner_self_eq_norm_sq]

lemma frobNormA_le_of_diffMatrixA {d m : ℕ} {M : Matrix (Fin d) (Fin m) ℝ} {C : ℝ} (_ : 0 ≤ C)
    (h : ∀ y : Euc d, inner ℝ (matApplyA (diffMatrixA M) y) y ≤ C * ‖y‖ ^ 2) :
    frobNormA M ≤ Real.sqrt ((d : ℝ) * C) := by
  apply Real.sqrt_le_sqrt
  have hrow : ∀ i : Fin d, (∑ j : Fin m, (M i j) ^ 2) ≤ C := fun i => by
    let ei : Euc d := EuclideanSpace.single i 1
    have h1 := h ei
    rw [inner_diffMatrixA_eq_norm_sq, euc_norm_sq, PiLp.norm_single 2 (fun _ : Fin d => ℝ), norm_one,
      one_pow, mul_one] at h1
    refine le_trans ?_ h1
    refine Finset.sum_le_sum (fun j _ => le_of_eq ?_)
    simp [matApplyA, ei]
  calc ∑ i : Fin d, ∑ j : Fin m, (M i j) ^ 2
      ≤ ∑ _i : Fin d, C := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (d : ℝ) * C := by simp

lemma frobNormA_diffMatrixA_sub {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobNormA (diffMatrixA A - diffMatrixA B) ≤
      (frobNormA A + frobNormA B) * frobNormA (A - B) := by
  have hsplit : diffMatrixA A - diffMatrixA B =
      (A - B) * A.transpose + B * (A - B).transpose := by
    simp [diffMatrixA, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
  rw [hsplit]
  calc frobNormA ((A - B) * A.transpose + B * (A - B).transpose)
      ≤ frobNormA ((A - B) * A.transpose) + frobNormA (B * (A - B).transpose) :=
        frobNormA_add_le _ _
    _ ≤ frobNormA (A - B) * frobNormA A.transpose + frobNormA B * frobNormA (A - B).transpose :=
        add_le_add (frobNormA_mul_le _ _) (frobNormA_mul_le _ _)
    _ = (frobNormA A + frobNormA B) * frobNormA (A - B) := by
        rw [frobNormA_transpose, frobNormA_transpose]; ring

lemma frobNormA_integral_le {d m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → Matrix (Fin d) (Fin m) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmeas : ∀ i j, Integrable (fun a => f a i j) μ)
    (hbdd : ∀ a, frobNormA (f a) ≤ M) (hfin : μ Set.univ < ⊤) :
    frobNormA (fun i j => ∫ a, f a i j ∂μ) ≤ M * μ.real Set.univ := by
  have : IsFiniteMeasure μ := ⟨hfin⟩
  by_cases hμ0 : μ.real Set.univ = 0
  · have h0 : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((MeasureTheory.measureReal_eq_zero_iff (μ := μ) (s := Set.univ)).mp hμ0)
    subst h0; simp [frobNormA]
  have hμpos : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
  let Im : Matrix (Fin d) (Fin m) ℝ := fun i j => ∫ a, f a i j ∂μ
  change frobNormA Im ≤ M * μ.real Set.univ
  refine le_of_sq_le_sq ?_ (mul_nonneg hM hμpos.le)
  rw [frobNormA_sq]; dsimp only [Im]
  have hcs : ∀ (i : Fin d) (j : Fin m),
      (∫ a, f a i j ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ a, (f a i j) ^ 2 ∂μ := fun i j => by
    let c := (∫ a, f a i j ∂μ) / μ.real Set.univ
    have hint2 : Integrable (fun a => (f a i j) ^ 2) μ :=
      (Integrable.const_mul (integrable_const (M ^ 2)) 1).mono'
        ((hmeas i j).aestronglyMeasurable.pow 2)
        (Eventually.of_forall (fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
          exact sq_le_sq.mpr (((entry_abs_le_frobNormA (f a) i j).trans (hbdd a)).trans (le_abs_self M))))
    have hnn : 0 ≤ ∫ a, (f a i j - c) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have hexp : ∫ a, (f a i j - c) ^ 2 ∂μ =
        (∫ a, (f a i j) ^ 2 ∂μ) - 2 * c * (∫ a, f a i j ∂μ) + c ^ 2 * μ.real Set.univ := by
      let g : α → ℝ := fun a => f a i j
      have hg1 : Integrable g μ := hmeas i j
      have hg2 : Integrable (fun a => (g a) ^ 2) μ := hint2
      change ∫ a, (g a - c) ^ 2 ∂μ =
        (∫ a, (g a) ^ 2 ∂μ) - 2 * c * (∫ a, g a ∂μ) + c ^ 2 * μ.real Set.univ
      have h1 : ∀ a, (g a - c) ^ 2 = ((g a) ^ 2 - 2 * c * g a) + c ^ 2 := fun a => by ring
      simp_rw [h1]
      rw [integral_add (f := fun a => g a ^ 2 - 2 * c * g a) (g := fun _ => c ^ 2) (hg2.sub (hg1.const_mul (2 * c))) (integrable_const (c ^ 2)),
        integral_sub (f := fun a => g a ^ 2) (g := fun a => 2 * c * g a) hg2 (hg1.const_mul (2 * c)), integral_const_mul, integral_const,
        smul_eq_mul, mul_comm (μ.real Set.univ)]
    have hmul : 0 ≤ μ.real Set.univ * ((∫ a, (f a i j) ^ 2 ∂μ) -
        2 * c * (∫ a, f a i j ∂μ) + c ^ 2 * μ.real Set.univ) :=
      mul_nonneg hμpos.le (hexp ▸ hnn)
    have hsimp : μ.real Set.univ * (2 * c * (∫ a, f a i j ∂μ)) =
        2 * (∫ a, f a i j ∂μ) ^ 2 := by
      dsimp only [c]; field_simp
    have hsimp2 : μ.real Set.univ * (c ^ 2 * μ.real Set.univ) = (∫ a, f a i j ∂μ) ^ 2 := by
      dsimp only [c]; field_simp
    nlinarith
  have hint2 : ∀ (i : Fin d) (j : Fin m), Integrable (fun a => (f a i j) ^ 2) μ := fun i j =>
    (integrable_const (M ^ 2)).mono' ((hmeas i j).aestronglyMeasurable.pow 2)
      (Eventually.of_forall (fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (((entry_abs_le_frobNormA (f a) i j).trans (hbdd a)).trans
          (le_abs_self M))))
  calc ∑ i : Fin d, ∑ j : Fin m, (∫ a, f a i j ∂μ) ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin m, μ.real Set.univ * ∫ a, (f a i j) ^ 2 ∂μ :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcs i j))
    _ = μ.real Set.univ * ∫ a, (∑ i : Fin d, ∑ j : Fin m, (f a i j) ^ 2) ∂μ := by
        simp_rw [← Finset.mul_sum]
        congr 1
        refine (Finset.sum_congr rfl (fun i _ =>
          (integral_finsetSum Finset.univ (f := fun j a => f a i j ^ 2)
            (fun j _ => hint2 i j)).symm)).trans ?_
        exact (integral_finsetSum Finset.univ (f := fun i a => ∑ j, f a i j ^ 2)
          (fun i _ => integrable_finsetSum Finset.univ (f := fun j a => f a i j ^ 2)
            (fun j _ => hint2 i j))).symm
    _ ≤ μ.real Set.univ * ∫ _a, M ^ 2 ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae
          (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint2 i j)))
          (integrable_const _) (Eventually.of_forall (fun a => ?_))) hμpos.le
        dsimp only; rw [← frobNormA_sq (f a)]
        exact pow_le_pow_left₀ (frobNormA_nonneg _) (hbdd a) 2
    _ = (M * μ.real Set.univ) ^ 2 := by
        rw [integral_const, smul_eq_mul]; ring

/-! ### Uniformly elliptic symmetric matrices & spectral properties -/

def EllipSym (d : ℕ) (C : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A.IsSymm ∧ ∀ y : Euc d,
    (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApplyA A y) y ∧
    inner ℝ (matApplyA A y) y ≤ C * ‖y‖ ^ 2

lemma ellipSym_isHermitian {d : ℕ} {C : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) : A.IsHermitian := hA.1

lemma ellipSym_eigenvalue_bounds {d : ℕ} {C : ℝ} (_ : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (i : Fin d) :
    1 / C ≤ (ellipSym_isHermitian hA).eigenvalues i ∧
    (ellipSym_isHermitian hA).eigenvalues i ≤ C := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  have hbi : matApplyA A (b i) = (hH.eigenvalues i) • (b i) := by
    have h0 := hH.mulVec_eigenvectorBasis i
    ext j; exact congrFun h0 j
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have hin : inner ℝ (matApplyA A (b i)) (b i) = hH.eigenvalues i := by
    rw [hbi, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  have hb2 := hA.2 (b i)
  rw [hin, hnorm, one_pow, mul_one, mul_one] at hb2
  exact hb2

lemma ellipSym_eigenvalue_pos {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (i : Fin d) :
    0 < (ellipSym_isHermitian hA).eigenvalues i :=
  lt_of_lt_of_le (one_div_pos.mpr hC) (ellipSym_eigenvalue_bounds hC hA i).1

lemma ellipSym_det_bounds {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) :
    (1 / C) ^ d ≤ A.det ∧ A.det ≤ C ^ d := by
  let hH := ellipSym_isHermitian hA
  have hdet : A.det = ∏ i : Fin d, hH.eigenvalues i := hH.det_eq_prod_eigenvalues
  rw [hdet]
  constructor
  · calc (1 / C) ^ d = ∏ _i : Fin d, (1 / C) := by simp
      _ ≤ ∏ i : Fin d, hH.eigenvalues i :=
          Finset.prod_le_prod (fun _ _ => by positivity)
            (fun i _ => (ellipSym_eigenvalue_bounds hC hA i).1)
  · calc ∏ i : Fin d, hH.eigenvalues i
        ≤ ∏ _i : Fin d, C :=
          Finset.prod_le_prod (fun i _ => (ellipSym_eigenvalue_pos hC hA i).le)
            (fun i _ => (ellipSym_eigenvalue_bounds hC hA i).2)
      _ = C ^ d := by simp

lemma ellipSym_det_pos {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) : 0 < A.det :=
  lt_of_lt_of_le (pow_pos (one_div_pos.mpr hC) d) (ellipSym_det_bounds hC hA).1

lemma ellipSym_mul_inv {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) : A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hu : IsUnit A.det := Ne.isUnit (ellipSym_det_pos hC hA).ne'
  exact ⟨Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

lemma ellipSym_inv_eigenvector {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (i : Fin d) :
    matApplyA A⁻¹ ((ellipSym_isHermitian hA).eigenvectorBasis i) =
      ((ellipSym_isHermitian hA).eigenvalues i)⁻¹ •
        ((ellipSym_isHermitian hA).eigenvectorBasis i) := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  have hbi : matApplyA A (b i) = (hH.eigenvalues i) • (b i) := by
    ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
  have hpos : hH.eigenvalues i ≠ 0 := (ellipSym_eigenvalue_pos hC hA i).ne'
  have h1 : matApplyA A⁻¹ (matApplyA A (b i)) = b i := by
    rw [← matApplyA_comp, (ellipSym_mul_inv hC hA).2, matApplyA_one]
  rw [hbi, matApplyA_smul] at h1
  calc matApplyA A⁻¹ (b i) = (hH.eigenvalues i)⁻¹ • (hH.eigenvalues i • matApplyA A⁻¹ (b i)) := by
        rw [inv_smul_smul₀ hpos]
    _ = (hH.eigenvalues i)⁻¹ • b i := by rw [h1]

lemma ellipSym_inv_quad_eq {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (u : Euc d) :
    inner ℝ (matApplyA A⁻¹ u) u =
      ∑ i : Fin d, ((ellipSym_isHermitian hA).eigenvalues i)⁻¹ *
        (((ellipSym_isHermitian hA).eigenvectorBasis.repr u).ofLp i) ^ 2 := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  have hu : u = ∑ i : Fin d, (b.repr u).ofLp i • b i := (b.sum_repr u).symm
  have hAu : matApplyA A⁻¹ u =
      ∑ i : Fin d, ((hH.eigenvalues i)⁻¹ * (b.repr u).ofLp i) • b i := by
    conv_lhs => rw [hu]
    have hmap : ∀ s : Finset (Fin d),
        matApplyA A⁻¹ (∑ i ∈ s, (b.repr u).ofLp i • b i) =
        ∑ i ∈ s, ((hH.eigenvalues i)⁻¹ * (b.repr u).ofLp i) • b i := fun s =>
      Finset.induction_on s (by ext j; simp [matApplyA]) (fun i s hi ih => by
        rw [Finset.sum_insert hi, Finset.sum_insert hi, matApplyA_add, ih,
          matApplyA_smul, ellipSym_inv_eigenvector hC hA i, smul_smul, mul_comm])
    exact hmap Finset.univ
  conv_lhs => rw [hAu, hu]
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one, ← hu, mul_assoc, ← sq]
  · intro j _ hne
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hne.symm,
      mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma ellipSym_quad_eq {d : ℕ} {C : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (u : Euc d) :
    inner ℝ (matApplyA A u) u =
      ∑ i : Fin d, (ellipSym_isHermitian hA).eigenvalues i *
        (((ellipSym_isHermitian hA).eigenvectorBasis.repr u).ofLp i) ^ 2 := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  have hu : u = ∑ i : Fin d, (b.repr u).ofLp i • b i := (b.sum_repr u).symm
  have hAu : matApplyA A u = ∑ i : Fin d, (hH.eigenvalues i * (b.repr u).ofLp i) • b i := by
    conv_lhs => rw [hu]
    have hmap : ∀ s : Finset (Fin d),
        matApplyA A (∑ i ∈ s, (b.repr u).ofLp i • b i) =
        ∑ i ∈ s, (hH.eigenvalues i * (b.repr u).ofLp i) • b i := fun s =>
      Finset.induction_on s (by ext j; simp [matApplyA]) (fun i s hi ih => by
        have hbi : matApplyA A (b i) = (hH.eigenvalues i) • (b i) := by
          ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
        rw [Finset.sum_insert hi, Finset.sum_insert hi, matApplyA_add, ih,
          matApplyA_smul, hbi, smul_smul, mul_comm])
    exact hmap Finset.univ
  conv_lhs => rw [hAu, hu]
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one, ← hu, mul_assoc, ← sq]
  · intro j _ hne
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hne.symm,
      mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma ellipSym_inv_lower {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (u : Euc d) :
    (1 / C) * ‖u‖ ^ 2 ≤ inner ℝ (matApplyA A⁻¹ u) u := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  rw [ellipSym_inv_quad_eq hC hA u, ← b.repr.norm_map u, euc_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [one_div]
  exact inv_anti₀ (ellipSym_eigenvalue_pos hC hA i) (ellipSym_eigenvalue_bounds hC hA i).2

lemma ellipSym_inv_norm_le {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (u : Euc d) :
    ‖matApplyA A⁻¹ u‖ ≤ C * ‖u‖ := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  refine le_of_sq_le_sq ?_ (mul_nonneg hC.le (norm_nonneg u))
  have hu : u = ∑ i : Fin d, (b.repr u).ofLp i • b i := (b.sum_repr u).symm
  have hAu : matApplyA A⁻¹ u =
      ∑ i : Fin d, ((hH.eigenvalues i)⁻¹ * (b.repr u).ofLp i) • b i := by
    conv_lhs => rw [hu]
    refine Finset.induction_on (s := Finset.univ) (by ext j; simp [matApplyA]) (fun i s hi ih => by
      rw [Finset.sum_insert hi, Finset.sum_insert hi, matApplyA_add, ih,
        matApplyA_smul, ellipSym_inv_eigenvector hC hA i, smul_smul, mul_comm])
  have hnsq : ‖matApplyA A⁻¹ u‖ ^ 2 =
      ∑ i : Fin d, ((hH.eigenvalues i)⁻¹ * (b.repr u).ofLp i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hAu, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one, sq]
    · intro j _ hne
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hne.symm,
        mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hnsq, mul_pow, ← b.repr.norm_map u, euc_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hinv_le : (hH.eigenvalues i)⁻¹ ≤ C := by
    have h1 := (ellipSym_eigenvalue_bounds hC hA i).1
    rw [one_div] at h1
    exact inv_le_of_inv_le₀ hC h1
  exact pow_le_pow_left₀ (inv_nonneg.mpr (ellipSym_eigenvalue_pos hC hA i).le) hinv_le 2

lemma ellipSym_inv_isSymm {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) : A⁻¹.IsSymm := by
  have hlr := ellipSym_mul_inv hC hA
  have ht : A * (A⁻¹).transpose = 1 := by
    have := congrArg Matrix.transpose hlr.2
    rwa [Matrix.transpose_mul, hA.1.eq, Matrix.transpose_one] at this
  calc (A⁻¹).transpose = (A⁻¹ * A) * (A⁻¹).transpose := by rw [hlr.2, Matrix.one_mul]
    _ = A⁻¹ * (A * (A⁻¹).transpose) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ := by rw [ht, Matrix.mul_one]

lemma ellipSym_entry_le {d : ℕ} {C : ℝ} (hC : 0 < C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EllipSym d C A) (i j : Fin d) : |A i j| ≤ C := by
  let ei : Euc d := EuclideanSpace.single i 1
  let ej : Euc d := EuclideanSpace.single j 1
  have hAu : ‖matApplyA A ej‖ ≤ C := by
    let hH := ellipSym_isHermitian hA
    let b := hH.eigenvectorBasis
    have hej : ej = ∑ l : Fin d, (b.repr ej).ofLp l • b l := (b.sum_repr ej).symm
    have hAej : matApplyA A ej = ∑ l : Fin d, (hH.eigenvalues l * (b.repr ej).ofLp l) • b l := by
      conv_lhs => rw [hej]
      refine Finset.induction_on (s := Finset.univ) (by ext r; simp [matApplyA])
        (fun l s hl ih => by
          have hbl : matApplyA A (b l) = (hH.eigenvalues l) • (b l) := by
            ext r; exact congrFun (hH.mulVec_eigenvectorBasis l) r
          rw [Finset.sum_insert hl, Finset.sum_insert hl, matApplyA_add, ih,
            matApplyA_smul, hbl, smul_smul, mul_comm])
    refine le_of_sq_le_sq ?_ hC.le
    have hnsq : ‖matApplyA A ej‖ ^ 2 =
        ∑ l : Fin d, (hH.eigenvalues l * (b.repr ej).ofLp l) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hAej, sum_inner]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 l, one_pow, mul_one, sq]
      · intro r _ hne
        rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hne.symm,
          mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ l)).elim
    have hnej : ∑ l : Fin d, ((b.repr ej).ofLp l) ^ 2 = 1 := by
      rw [← euc_norm_sq, b.repr.norm_map, PiLp.norm_single 2 (fun _ : Fin d => ℝ), norm_one, one_pow]
    rw [hnsq]
    calc ∑ l : Fin d, (hH.eigenvalues l * (b.repr ej).ofLp l) ^ 2
        ≤ ∑ l : Fin d, C ^ 2 * ((b.repr ej).ofLp l) ^ 2 := Finset.sum_le_sum (fun l _ => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (ellipSym_eigenvalue_pos hC hA l).le
              (ellipSym_eigenvalue_bounds hC hA l).2 2) (sq_nonneg _))
      _ = C ^ 2 := by rw [← Finset.mul_sum, hnej, mul_one]
  have hij : inner ℝ (matApplyA A ej) ei = A i j := by
    simp [euc_inner_eq, matApplyA, ei, ej]
  calc |A i j| = |inner ℝ (matApplyA A ej) ei| := by rw [hij]
    _ ≤ ‖matApplyA A ej‖ * ‖ei‖ := abs_real_inner_le_norm _ _
    _ ≤ C * 1 := by
        rw [PiLp.norm_single 2 (fun _ : Fin d => ℝ), norm_one]; exact mul_le_mul_of_nonneg_right hAu zero_le_one
    _ = C := mul_one C

/-! ### Multivariate Gaussian kernel, integral, Fourier transform, rescaling & Lipschitz bound -/

noncomputable def gaussKernel {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Euc d) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * inner ℝ (matApplyA A⁻¹ u) u)

lemma gaussKernel_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 ≤ A.det) (u : Euc d) :
    0 ≤ gaussKernel A u :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hdet _))
    (Real.exp_pos _).le

lemma gaussKernel_rescale {d : ℕ} {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) (w : Euc d) :
    t ^ ((d : ℝ) / 2) * gaussKernel (t • A) (Real.sqrt t • w) = gaussKernel A w := by
  have hu : IsUnit A.det := Ne.isUnit (ellipSym_det_pos hC hA).ne'
  have hinv : (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
    have hmul : (t • A) * (t⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        Matrix.mul_nonsing_inv A hu]
    have hdet_t : IsUnit (t • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (Ne.isUnit (pow_ne_zero d ht.ne')).mul hu
    calc (t • A)⁻¹ = (t • A)⁻¹ * ((t • A) * (t⁻¹ • A⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((t • A)⁻¹ * (t • A)) * (t⁻¹ • A⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = t⁻¹ • A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet_t, Matrix.one_mul]
  have hquad : inner ℝ (matApplyA (t • A)⁻¹ (Real.sqrt t • w)) (Real.sqrt t • w) =
      inner ℝ (matApplyA A⁻¹ w) w := by
    rw [hinv, matApplyA_smul, real_inner_smul_left, real_inner_smul_right]
    have hsm : matApplyA (t⁻¹ • A⁻¹) w = t⁻¹ • matApplyA A⁻¹ w := by
      ext i; simp [matApplyA, Matrix.smul_mulVec]
    rw [hsm, real_inner_smul_left, ← mul_assoc, Real.mul_self_sqrt ht.le,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hdet_pow : t ^ ((d : ℝ) / 2) * (t • A).det ^ (-(1 : ℝ) / 2) =
      A.det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.mul_rpow (pow_nonneg ht.le d) (ellipSym_det_pos hC hA).le,
      ← Real.rpow_natCast t d, ← Real.rpow_mul ht.le, ← mul_assoc, ← Real.rpow_add ht]
    have hexp : (d : ℝ) / 2 + (d : ℝ) * (-(1 : ℝ) / 2) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  unfold gaussKernel
  rw [hquad]
  calc t ^ ((d : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (t • A).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2) * inner ℝ (matApplyA A⁻¹ w) w))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ ((d : ℝ) / 2) * (t • A).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(1 / 2) * inner ℝ (matApplyA A⁻¹ w) w) := by ring
    _ = _ := by rw [hdet_pow]

lemma gaussKernel_charFun_unit {d : ℕ} {C : ℝ} (hC : 0 < C)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) (ξ : Euc d) :
    ∫ u : Euc d, Complex.exp (↑(inner ℝ u ξ) * Complex.I) * ↑(gaussKernel A u) =
      Complex.exp (-(1 / 2 : ℂ) * ↑(inner ℝ (matApplyA A ξ) ξ)) := by
  let hH := ellipSym_isHermitian hA
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let η : Euc d := b.repr ξ
  -- Rotate u by b.repr : Euc d ≃ₗᵢ[ℝ] Euc d
  have hrot : (∫ u : Euc d, Complex.exp (↑(inner ℝ u ξ) * Complex.I) * ↑(gaussKernel A u)) =
      ∫ v : Euc d, ∏ i : Fin d,
        (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (v.ofLp i : ℂ) ^ 2 +
            ((η.ofLp i : ℝ) * Complex.I) * (v.ofLp i : ℂ) + 0) := by
    rw [← b.repr.symm.measurePreserving.integral_comp (b.repr.symm.toHomeomorph.measurableEmbedding)]
    refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
    have hrepr : b.repr (b.repr.symm v) = v := b.repr.apply_symm_apply v
    have hin : inner ℝ (b.repr.symm v) ξ = ∑ i : Fin d, v.ofLp i * η.ofLp i := by
      rw [← b.repr.inner_map_map, hrepr, euc_inner_eq]
    have hq : inner ℝ (matApplyA A⁻¹ (b.repr.symm v)) (b.repr.symm v) =
        ∑ i : Fin d, (lam i)⁻¹ * (v.ofLp i) ^ 2 := by
      rw [ellipSym_inv_quad_eq hC hA, hrepr]
    have hpref : ((2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) : ℝ) =
        ∏ i : Fin d, (2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) := by
      have hdet : A.det = ∏ i : Fin d, lam i := hH.det_eq_prod_eigenvalues
      rw [hdet, ← Real.finsetProd_rpow _ _ (fun i _ => (ellipSym_eigenvalue_pos hC hA i).le)]
      have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
          ∏ _i : Fin d, (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h2pi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ =>
        (Real.mul_rpow (by positivity) (ellipSym_eigenvalue_pos hC hA i).le).symm)
    dsimp only
    unfold gaussKernel
    rw [hin, hq, hpref, Finset.prod_mul_distrib, ← Complex.exp_sum,
      Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    rw [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  rw [hrot]
  have hcomp_d : (∫ v : Euc d, ∏ i : Fin d,
      (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (v.ofLp i : ℂ) ^ 2 +
          ((η.ofLp i : ℝ) * Complex.I) * (v.ofLp i : ℂ) + 0)) =
      (∫ v : Fin d → ℝ, ∏ i : Fin d,
      (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (v i : ℂ) ^ 2 +
          ((η.ofLp i : ℝ) * Complex.I) * (v i : ℂ) + 0)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (g := fun v : Fin d → ℝ => ∏ i : Fin d,
        (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (v i : ℂ) ^ 2 +
            ((η.ofLp i : ℝ) * Complex.I) * (v i : ℂ) + 0))
  rw [hcomp_d]
  refine (integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) =>
    (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        ((η.ofLp i : ℝ) * Complex.I) * (x : ℂ) + 0))).trans ?_
  have h1d : ∀ i : Fin d,
      (∫ x : ℝ, (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((-(1 / (2 * lam i) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
          ((η.ofLp i : ℝ) * Complex.I) * (x : ℂ) + 0)) =
      Complex.exp (-(1 / 2 : ℂ) * ((lam i * (η.ofLp i) ^ 2 : ℝ) : ℂ)) := fun i => by
    have hli : 0 < lam i := ellipSym_eigenvalue_pos hC hA i
    rw [integral_const_mul]
    have hbre : ((-(1 / (2 * lam i) : ℝ) : ℂ)).re < 0 := by
      simp; positivity
    rw [integral_cexp_quadratic hbre, ← mul_assoc]
    have hnorm1 : (((2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        (↑Real.pi / -((-(1 / (2 * lam i) : ℝ) : ℂ))) ^ (1 / 2 : ℂ) = 1 := by
      have hdiv : (↑Real.pi : ℂ) / -((-(1 / (2 * lam i) : ℝ) : ℂ)) =
          ((2 * Real.pi * lam i : ℝ) : ℂ) := by
        push_cast; have : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hli.ne'; field_simp
      have hpos : 0 < 2 * Real.pi * lam i := by positivity
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, hhalf, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul]
      rw [← Real.rpow_add hpos, show (-(1 : ℝ) / 2) + (1 / 2 : ℝ) = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one]
    rw [hnorm1, one_mul]
    congr 1
    have hlic : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hli.ne'
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [h1d, ← Complex.exp_sum]
  congr 1
  rw [ellipSym_quad_eq hA ξ, Complex.ofReal_sum, Finset.mul_sum]

lemma ellipSym_smul {d : ℕ} {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) :
    EllipSym d (max (t * C) (C / t)) (t • A) := by
  refine ⟨hA.1.smul t, fun y => ?_⟩
  have hsm : matApplyA (t • A) y = t • matApplyA A y := by ext i; simp [matApplyA, Matrix.smul_mulVec]
  rw [hsm, real_inner_smul_left]
  set M := max (t * C) (C / t)
  have hMpos : 0 < M := lt_of_lt_of_le (mul_pos ht hC) (le_max_left _ _)
  constructor
  · have h1 : 1 / M ≤ t * (1 / C) := by
      have hCt : C / t ≤ M := le_max_right _ _
      rw [one_div_le hMpos (by positivity)]
      calc 1 / (t * (1 / C)) = C / t := by field_simp
        _ ≤ M := hCt
    calc (1 / M) * ‖y‖ ^ 2 ≤ (t * (1 / C)) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = t * ((1 / C) * ‖y‖ ^ 2) := by ring
      _ ≤ t * inner ℝ (matApplyA A y) y := mul_le_mul_of_nonneg_left (hA.2 y).1 ht.le
  · calc t * inner ℝ (matApplyA A y) y ≤ t * (C * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hA.2 y).2 ht.le
      _ = (t * C) * ‖y‖ ^ 2 := by ring
      _ ≤ M * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

lemma gaussKernel_charFun {d : ℕ} {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) (ξ : Euc d) :
    ∫ u : Euc d, Complex.exp (↑(inner ℝ u ξ) * Complex.I) * ↑(gaussKernel (t • A) u) =
      Complex.exp (-(t / 2 : ℂ) * ↑(inner ℝ (matApplyA A ξ) ξ)) := by
  have hM : 0 < max (t * C) (C / t) := lt_of_lt_of_le (mul_pos ht hC) (le_max_left _ _)
  rw [gaussKernel_charFun_unit hM (ellipSym_smul hC ht hA) ξ]
  have hsm : matApplyA (t • A) ξ = t • matApplyA A ξ := by ext i; simp [matApplyA, Matrix.smul_mulVec]
  rw [hsm, real_inner_smul_left]; push_cast; ring_nf

lemma gaussKernel_integral_one {d : ℕ} {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) :
    ∫ u : Euc d, gaussKernel (t • A) u = 1 := by
  have h := congrArg Complex.re (gaussKernel_charFun hC ht hA 0)
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    mul_zero, Complex.one_re] at h
  have hre : (∫ u : Euc d, ((gaussKernel (t • A) u : ℝ) : ℂ)) =
      ((∫ u : Euc d, gaussKernel (t • A) u : ℝ) : ℂ) := integral_ofReal
  rw [hre, Complex.ofReal_re] at h; exact h

/-- Integrability of the Gaussian-polynomial envelope `(1 + ‖w‖^2) * exp(-‖w‖^2 / (2 C))` on `ℝ^d`. -/
noncomputable def gaussEnv {d : ℕ} (C : ℝ) (w : Euc d) : ℝ :=
  (1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * C))

lemma gaussEnv_integrable (d : ℕ) {C : ℝ} (hC : 0 < C) :
    Integrable (gaussEnv (d := d) C) volume := by
  -- Use `1 + r ≤ exp(r)` applied to `r = ‖w‖^2 / (4 C)`, giving
  -- `(1 + ‖w‖^2) ≤ max 1 (4 C) * exp(‖w‖^2 / (4 C))`, so `gaussEnv C w ≤ M * exp(-‖w‖^2 / (4 C))`!
  set M := max (1 : ℝ) (4 * C)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdom : ∀ w : Euc d, gaussEnv C w ≤ M * Real.exp (-‖w‖ ^ 2 / (4 * C)) := fun w => by
    unfold gaussEnv
    have h1 : 1 + ‖w‖ ^ 2 ≤ M * (1 + ‖w‖ ^ 2 / (4 * C)) := by
      have hm1 : 1 ≤ M := le_max_left _ _
      have hm2 : 4 * C ≤ M := le_max_right _ _
      have h2 : ‖w‖ ^ 2 ≤ M * (‖w‖ ^ 2 / (4 * C)) := by
        calc ‖w‖ ^ 2 = (4 * C) * (‖w‖ ^ 2 / (4 * C)) := by field_simp
          _ ≤ M * (‖w‖ ^ 2 / (4 * C)) := mul_le_mul_of_nonneg_right hm2 (by positivity)
      linarith
    have h2 : 1 + ‖w‖ ^ 2 / (4 * C) ≤ Real.exp (‖w‖ ^ 2 / (4 * C)) := by
      linarith [Real.add_one_le_exp (‖w‖ ^ 2 / (4 * C))]
    calc (1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * C))
        ≤ M * Real.exp (‖w‖ ^ 2 / (4 * C)) * Real.exp (-‖w‖ ^ 2 / (2 * C)) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hM.le))
            (Real.exp_pos _).le
      _ = M * Real.exp (-‖w‖ ^ 2 / (4 * C)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : Integrable (fun w : Euc d => Real.exp (-‖w‖ ^ 2 / (4 * C))) volume := by
    have hfn : (fun w : Euc d => Real.exp (-‖w‖ ^ 2 / (4 * C))) =
        (fun w : Euc d => ∏ i : Fin d, Real.exp (-(1 / (4 * C)) * (w.ofLp i) ^ 2)) := by
      ext w; rw [← Real.exp_sum, euc_norm_sq]; congr 1
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hfn]
    refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (g := fun v : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(1 / (4 * C)) * (v i) ^ 2))
      (MeasurableEquiv.measurableEmbedding _)).mpr ?_
    exact Integrable.fintype_prod (f := fun (_ : Fin d) (x : ℝ) =>
      Real.exp (-(1 / (4 * C)) * x ^ 2)) (fun _ => integrable_exp_neg_mul_sq (by positivity))
  refine (hint.const_mul M).mono' ?_ (Eventually.of_forall (fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold gaussEnv; positivity)]
    exact hdom w))
  exact ((continuous_const.add (continuous_norm.pow 2)).mul
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))).aestronglyMeasurable

lemma prod_sub_prod_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B)
    (D : ℝ) (hD : 0 ≤ D) (hfg : ∀ i ∈ s, |f i - g i| ≤ D) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ (s.card : ℝ) * B ^ (s.card - 1) * D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have hsplit : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
    have hpf : |∏ i ∈ s, f i| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |f i| ≤ ∏ _i ∈ s, B :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        _ = B ^ s.card := by simp
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    calc |f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)|
        ≤ |(f a - g a) * (∏ i ∈ s, f i)| + |g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ D * B ^ s.card + B * ((s.card : ℝ) * B ^ (s.card - 1) * D) :=
          add_le_add (mul_le_mul (hfg a (Finset.mem_insert_self a s)) hpf
              (abs_nonneg _) hD)
              (mul_le_mul (hg a (Finset.mem_insert_self a s)) hih (abs_nonneg _) hB)
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * B ^ s.card * D := by
          rcases s.card with _ | k
          · simp
          · push_cast; rw [pow_succ']; ring_nf; exact le_rfl

lemma det_lipschitz_ellipSym {d : ℕ} {C : ℝ} (hC : 0 < C)
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : EllipSym d C A₁) (h₂ : EllipSym d C A₂) :
    |A₁.det - A₂.det| ≤
      (Nat.factorial d : ℝ) * (d : ℝ) * C ^ (d - 1) * frobNormA (A₁ - A₂) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin d),
        |(Equiv.Perm.sign σ : ℤ) • (∏ i, A₁ (σ i) i) -
          (Equiv.Perm.sign σ : ℤ) • (∏ i, A₂ (σ i) i)|
      ≤ ∑ _σ : Equiv.Perm (Fin d), (d : ℝ) * C ^ (d - 1) * frobNormA (A₁ - A₂) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        simp only [zsmul_eq_mul, ← mul_sub, abs_mul]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        simpa using prod_sub_prod_abs_le Finset.univ (fun i => A₁ (σ i) i) (fun i => A₂ (σ i) i)
          C hC.le (fun i _ => ellipSym_entry_le hC h₁ (σ i) i)
          (fun i _ => ellipSym_entry_le hC h₂ (σ i) i)
          (frobNormA (A₁ - A₂)) (frobNormA_nonneg _)
          (fun i _ => entry_abs_le_frobNormA (A₁ - A₂) (σ i) i)
    _ = (Nat.factorial d : ℝ) * (d : ℝ) * C ^ (d - 1) * frobNormA (A₁ - A₂) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

lemma rpow_neg_half_lipschitz {a r₁ r₂ : ℝ} (ha : 0 < a) (h₁ : a ≤ r₁) (h₂ : a ≤ r₂) :
    |r₁ ^ (-(1 : ℝ) / 2) - r₂ ^ (-(1 : ℝ) / 2)| ≤ a ^ (-(3 : ℝ) / 2) * |r₁ - r₂| := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le ha h₁
  have hr₂ : 0 < r₂ := lt_of_lt_of_le ha h₂
  have heq : r₁ ^ (-(1 : ℝ) / 2) - r₂ ^ (-(1 : ℝ) / 2) =
      (r₂ - r₁) / (Real.sqrt r₁ * Real.sqrt r₂ * (Real.sqrt r₁ + Real.sqrt r₂)) := by
    have hsr : ∀ r : ℝ, 0 < r → r ^ (-(1 : ℝ) / 2) = (Real.sqrt r)⁻¹ := fun r hr => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]; congr 1; ring
    rw [hsr r₁ hr₁, hsr r₂ hr₂]
    have hs1 : 0 < Real.sqrt r₁ := Real.sqrt_pos.mpr hr₁
    have hs2 : 0 < Real.sqrt r₂ := Real.sqrt_pos.mpr hr₂
    field_simp
    nlinarith [Real.sq_sqrt hr₁.le, Real.sq_sqrt hr₂.le]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hden : a ^ ((3 : ℝ) / 2) ≤
      Real.sqrt r₁ * Real.sqrt r₂ * (Real.sqrt r₁ + Real.sqrt r₂) := by
    have hs1 : Real.sqrt a ≤ Real.sqrt r₁ := Real.sqrt_le_sqrt h₁
    have hs2 : Real.sqrt a ≤ Real.sqrt r₂ := Real.sqrt_le_sqrt h₂
    have ha3 : a ^ ((3 : ℝ) / 2) = Real.sqrt a * Real.sqrt a * Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha, ← Real.rpow_add ha]; congr 1; ring
    rw [ha3]
    exact mul_le_mul (mul_le_mul hs1 hs2 hsa.le (hsa.le.trans hs1))
      (by linarith) hsa.le (by positivity)
  rw [heq, abs_div, abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
  calc |r₁ - r₂| / (Real.sqrt r₁ * Real.sqrt r₂ * (Real.sqrt r₁ + Real.sqrt r₂))
      ≤ |r₁ - r₂| / a ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ = a ^ (-(3 : ℝ) / 2) * |r₁ - r₂| := by
        rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg ha.le]; congr 1; ring

lemma exp_neg_lipschitz {B q₁ q₂ : ℝ} (h₁ : B ≤ q₁) (h₂ : B ≤ q₂) :
    |Real.exp (-q₁) - Real.exp (-q₂)| ≤ Real.exp (-B) * |q₁ - q₂| := by
  have haux : ∀ u v : ℝ, B ≤ u → u ≤ v →
      |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-B) * |u - v| := fun u v hu huv => by
    have hnn : 0 ≤ Real.exp (-u) - Real.exp (-v) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))
    rw [abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by
      linarith [Real.add_one_le_exp (-(v - u))]
    calc Real.exp (-u) - Real.exp (-v)
        = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-B) * (v - u) :=
          mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hu)) h1
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos _).le
  rcases le_total q₁ q₂ with h | h
  · exact haux q₁ q₂ h₁ h
  · rw [abs_sub_comm, abs_sub_comm q₁ q₂]; exact haux q₂ q₁ h₂ h

/-- Uniform pointwise Lipschitz bound in `A ∈ EllipSym d C` for `gaussKernel A w`, dominated by
the integrable envelope `gaussEnv C w = (1 + ‖w‖^2) exp(-‖w‖^2 / (2 C))`. -/
lemma gaussKernel_lipschitz (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ),
      EllipSym d C A₁ → EllipSym d C A₂ → ∀ w : Euc d,
        |gaussKernel A₁ w - gaussKernel A₂ w| ≤ Kg * frobNormA (A₁ - A₂) * gaussEnv C w := by
  let a : ℝ := (1 / C) ^ d
  have ha : 0 < a := pow_pos (one_div_pos.mpr hC) d
  let Ldet : ℝ := a ^ (-(3 : ℝ) / 2) * ((Nat.factorial d : ℝ) * (d : ℝ) * C ^ (d - 1))
  let Kg : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Ldet + a ^ (-(1 : ℝ) / 2) * (C ^ 2 / 2))
  refine ⟨Kg, by positivity, fun A₁ A₂ h₁ h₂ w => ?_⟩
  set q₁ := (1 / 2) * inner ℝ (matApplyA A₁⁻¹ w) w
  set q₂ := (1 / 2) * inner ℝ (matApplyA A₂⁻¹ w) w
  set B := ‖w‖ ^ 2 / (2 * C)
  have hq₁ : B ≤ q₁ := by
    have := ellipSym_inv_lower hC h₁ w
    dsimp only [q₁, B]; linarith [show (1 / 2) * ((1 / C) * ‖w‖ ^ 2) = ‖w‖ ^ 2 / (2 * C) by ring]
  have hq₂ : B ≤ q₂ := by
    have := ellipSym_inv_lower hC h₂ w
    dsimp only [q₂, B]; linarith [show (1 / 2) * ((1 / C) * ‖w‖ ^ 2) = ‖w‖ ^ 2 / (2 * C) by ring]
  have hdet_lip : |A₁.det ^ (-(1 : ℝ) / 2) - A₂.det ^ (-(1 : ℝ) / 2)| ≤
      Ldet * frobNormA (A₁ - A₂) := by
    refine (rpow_neg_half_lipschitz ha (ellipSym_det_bounds hC h₁).1
      (ellipSym_det_bounds hC h₂).1).trans ?_
    dsimp only [Ldet]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (det_lipschitz_ellipSym hC h₁ h₂) (by positivity)
  have hdet2_le : A₂.det ^ (-(1 : ℝ) / 2) ≤ a ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos ha (ellipSym_det_bounds hC h₂).1 (by norm_num)
  have hq_lip : |q₁ - q₂| ≤ (C ^ 2 / 2) * frobNormA (A₁ - A₂) * ‖w‖ ^ 2 := by
    have hinv_sub : A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, (ellipSym_mul_inv hC h₁).2, Matrix.one_mul,
        Matrix.mul_assoc, (ellipSym_mul_inv hC h₂).1, Matrix.mul_one]
    have hdiff : q₁ - q₂ =
        (1 / 2) * inner ℝ (matApplyA (A₂ - A₁) (matApplyA A₂⁻¹ w)) (matApplyA A₁⁻¹ w) := by
      dsimp only [q₁, q₂]; rw [← mul_sub, ← inner_sub_left]
      have hsub : matApplyA A₁⁻¹ w - matApplyA A₂⁻¹ w = matApplyA (A₁⁻¹ - A₂⁻¹) w := by
        ext i; simp [matApplyA, Matrix.sub_mulVec]
      rw [hsub, hinv_sub, Matrix.mul_assoc, matApplyA_comp, inner_matApplyA_transpose,
        (ellipSym_inv_isSymm hC h₁).eq, matApplyA_comp]
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (abs_real_inner_le_norm (matApplyA (A₂ - A₁) (matApplyA A₂⁻¹ w))
      (matApplyA A₁⁻¹ w)).trans (mul_le_mul_of_nonneg_right
        (matApplyA_norm_le (A₂ - A₁) (matApplyA A₂⁻¹ w)) (norm_nonneg _))
    have hfn : frobNormA (A₂ - A₁) = frobNormA (A₁ - A₂) := by
      rw [← neg_sub A₁ A₂, frobNormA_neg]
    rw [hfn] at h1
    have h2 : frobNormA (A₁ - A₂) * ‖matApplyA A₂⁻¹ w‖ * ‖matApplyA A₁⁻¹ w‖ ≤
        frobNormA (A₁ - A₂) * (C * ‖w‖) * (C * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ellipSym_inv_norm_le hC h₂ w) (frobNormA_nonneg _))
        (ellipSym_inv_norm_le hC h₁ w) (norm_nonneg _)
        (mul_nonneg (frobNormA_nonneg _) (mul_nonneg hC.le (norm_nonneg _)))
    linarith [h1.trans h2,
      show (1 / 2) * (frobNormA (A₁ - A₂) * (C * ‖w‖) * (C * ‖w‖)) =
        (C ^ 2 / 2) * frobNormA (A₁ - A₂) * ‖w‖ ^ 2 by ring]
  have hexp_lip : |Real.exp (-q₁) - Real.exp (-q₂)| ≤
      (C ^ 2 / 2) * frobNormA (A₁ - A₂) * ‖w‖ ^ 2 * Real.exp (-B) := by
    refine (exp_neg_lipschitz hq₁ hq₂).trans ?_
    rw [mul_comm (Real.exp (-B))]
    exact mul_le_mul_of_nonneg_right hq_lip (Real.exp_pos _).le
  have hsplit : gaussKernel A₁ w - gaussKernel A₂ w =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((A₁.det ^ (-(1 : ℝ) / 2) - A₂.det ^ (-(1 : ℝ) / 2)) * Real.exp (-q₁) +
          A₂.det ^ (-(1 : ℝ) / 2) * (Real.exp (-q₁) - Real.exp (-q₂))) := by
    unfold gaussKernel
    have hn1 : -(1 / 2) * inner ℝ (matApplyA A₁⁻¹ w) w = -q₁ := by dsimp [q₁]; ring
    have hn2 : -(1 / 2) * inner ℝ (matApplyA A₂⁻¹ w) w = -q₂ := by dsimp [q₂]; ring
    rw [hn1, hn2]; ring
  rw [hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have htri : |(A₁.det ^ (-(1 : ℝ) / 2) - A₂.det ^ (-(1 : ℝ) / 2)) * Real.exp (-q₁) +
        A₂.det ^ (-(1 : ℝ) / 2) * (Real.exp (-q₁) - Real.exp (-q₂))| ≤
      (Ldet + a ^ (-(1 : ℝ) / 2) * (C ^ 2 / 2)) * frobNormA (A₁ - A₂) * gaussEnv C w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (ellipSym_det_pos hC h₂).le _)]
    have ht1 : |A₁.det ^ (-(1 : ℝ) / 2) - A₂.det ^ (-(1 : ℝ) / 2)| * Real.exp (-q₁) ≤
        Ldet * frobNormA (A₁ - A₂) * (1 * Real.exp (-B)) :=
      mul_le_mul hdet_lip (by rw [one_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hq₁))
        (Real.exp_pos _).le (mul_nonneg (by positivity) (frobNormA_nonneg _))
    have ht2 : A₂.det ^ (-(1 : ℝ) / 2) * |Real.exp (-q₁) - Real.exp (-q₂)| ≤
        a ^ (-(1 : ℝ) / 2) * ((C ^ 2 / 2) * frobNormA (A₁ - A₂) * ‖w‖ ^ 2 * Real.exp (-B)) :=
      mul_le_mul hdet2_le hexp_lip (abs_nonneg _) (by positivity)
    have hge : gaussEnv C w = (1 + ‖w‖ ^ 2) * Real.exp (-B) := by
      unfold gaussEnv; dsimp only [B]; rw [neg_div]
    rw [hge]
    have hfn_nn : 0 ≤ frobNormA (A₁ - A₂) := frobNormA_nonneg _
    have hnn1 : 0 ≤ Ldet * frobNormA (A₁ - A₂) * (‖w‖ ^ 2 * Real.exp (-B)) := by positivity
    have hnn2 : 0 ≤ a ^ (-(1 : ℝ) / 2) * (C ^ 2 / 2) * frobNormA (A₁ - A₂) * Real.exp (-B) := by
      positivity
    linarith
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * _
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((Ldet + a ^ (-(1 : ℝ) / 2) * (C ^ 2 / 2)) * frobNormA (A₁ - A₂) * gaussEnv C w) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = Kg * frobNormA (A₁ - A₂) * gaussEnv C w := by dsimp only [Kg]; ring

/-! ### Averaged frozen covariance, frozen density, charFun & uniform Holder theorem -/

noncomputable def avgDiff {d m : ℕ} (σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ)
    (t : ℝ) (z : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => t⁻¹ * ∫ s in Set.Ico 0 t, diffMatrixA (σ s z) i j

lemma avgDiff_properties {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) {d m : ℕ}
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i j, Measurable (fun s : Set.Icc 0 T => σ s.1 z i j))
    (hellip : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ∧
      inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d, frobNormA (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    (∀ z : Euc d, EllipSym d C (avgDiff σ t z)) ∧
    (∀ x y : Euc d, frobNormA (avgDiff σ t x - avgDiff σ t y) ≤
      2 * Real.sqrt ((d : ℝ) * C) * C * ‖x - y‖ ^ β) ∧
    (∀ i j, Continuous (fun z : Euc d => avgDiff σ t z i j)) := by
  let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
  have hBσ : ∀ s ∈ Set.Ico 0 t, ∀ z : Euc d, frobNormA (σ s z) ≤ Bσ := fun s hs z =>
    frobNormA_le_of_diffMatrixA hC.le (fun y => (hellip s ⟨hs.1, hs.2.le.trans htT⟩ z y).2)
  have hint_a : ∀ (z : Euc d) (i j : Fin d),
      IntegrableOn (fun s => diffMatrixA (σ s z) i j) (Set.Ico 0 t) volume := fun z i j => by
    have hsm : Measurable (fun s : Set.Icc 0 T => diffMatrixA (σ s.1 z) i j) :=
      Finset.measurable_sum Finset.univ (fun l _ => (hσ_meas z i l).mul (hσ_meas z j l))
    have hsub : Set.Ico 0 t ⊆ Set.Icc 0 T := fun s hs => ⟨hs.1, hs.2.le.trans htT⟩
    -- Pull back via subtype clamp
    let clamp : ℝ → Set.Icc 0 T := fun s =>
      ⟨max 0 (min T s), le_max_left _ _, max_le (ht0.le.trans htT) (min_le_left _ _)⟩
    have hc_meas : Measurable clamp :=
      (measurable_const.max (measurable_const.min measurable_id)).subtype_mk
    have hmeas_on : AEStronglyMeasurable (fun s => diffMatrixA (σ s z) i j)
        (volume.restrict (Set.Ico 0 t)) := by
      refine (hsm.comp hc_meas).aestronglyMeasurable.congr
        ((ae_restrict_iff' measurableSet_Ico).mpr ?_)
      exact Eventually.of_forall (fun s hs => by
        have h1 : max 0 (min T s) = s := by
          rw [min_eq_right (hs.2.le.trans htT), max_eq_right hs.1]
        show diffMatrixA (σ (max 0 (min T s)) z) i j = diffMatrixA (σ s z) i j
        rw [h1])
    have hfin : volume (Set.Ico 0 t) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := Bσ ^ 2) hfin.ne).mono' hmeas_on ?_
    rw [ae_restrict_iff' measurableSet_Ico]
    exact Eventually.of_forall (fun s hs => by
      rw [Real.norm_eq_abs]
      calc |diffMatrixA (σ s z) i j| ≤ frobNormA (diffMatrixA (σ s z)) :=
            entry_abs_le_frobNormA (diffMatrixA (σ s z)) i j
        _ ≤ frobNormA (σ s z) * frobNormA (σ s z).transpose := frobNormA_mul_le _ _
        _ = frobNormA (σ s z) ^ 2 := by rw [frobNormA_transpose, sq]
        _ ≤ Bσ ^ 2 := pow_le_pow_left₀ (frobNormA_nonneg _) (hBσ s hs z) 2)
  have hvol : (volume.restrict (Set.Ico 0 t)).real Set.univ = t := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal ht0.le]
  have hell : ∀ z : Euc d, EllipSym d C (avgDiff σ t z) := fun z => by
    refine ⟨Matrix.IsSymm.ext (fun i j => ?_), fun y => ?_⟩
    · simp only [avgDiff, diffMatrixA, Matrix.mul_apply, Matrix.transpose_apply]
      congr 1; refine setIntegral_congr_fun measurableSet_Ico (fun s _ => ?_)
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    · have hquad_eq : inner ℝ (matApplyA (avgDiff σ t z) y) y =
          t⁻¹ * ∫ s in Set.Ico 0 t, inner ℝ (matApplyA (diffMatrixA (σ s z)) y) y := by
        simp only [euc_inner_eq, matApplyA, Matrix.mulVec, dotProduct, Finset.sum_mul, avgDiff]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => by
          simpa only [mul_assoc] using (hint_a z i j).mul_const (y.ofLp j * y.ofLp i))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_finsetSum _ (fun j _ => by
          simpa only [mul_assoc] using (hint_a z i j).mul_const (y.ofLp j * y.ofLp i)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [mul_assoc]; rw [integral_mul_const]
      have hint_q : IntegrableOn (fun s => inner ℝ (matApplyA (diffMatrixA (σ s z)) y) y)
          (Set.Ico 0 t) volume := by
        simp only [euc_inner_eq, matApplyA, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
          by simpa only [mul_assoc] using (hint_a z i j).mul_const (y.ofLp j * y.ofLp i)))
      have hfin : volume (Set.Ico 0 t) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      rw [hquad_eq]
      constructor
      · have hle : (∫ _s in Set.Ico 0 t, (1 / C) * ‖y‖ ^ 2) ≤
            ∫ s in Set.Ico 0 t, inner ℝ (matApplyA (diffMatrixA (σ s z)) y) y :=
          setIntegral_mono_on (integrableOn_const hfin.ne) hint_q measurableSet_Ico
            (fun s hs => (hellip s ⟨hs.1, hs.2.le.trans htT⟩ z y).1)
        rw [setIntegral_const, smul_eq_mul, show volume.real (Set.Ico 0 t) = t by
          rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le]] at hle
        exact (inv_mul_cancel_left₀ ht0.ne' ((1 / C) * ‖y‖ ^ 2)).symm.trans_le
          (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le))
      · have hle : (∫ s in Set.Ico 0 t, inner ℝ (matApplyA (diffMatrixA (σ s z)) y) y) ≤
            ∫ _s in Set.Ico 0 t, C * ‖y‖ ^ 2 :=
          setIntegral_mono_on hint_q (integrableOn_const hfin.ne) measurableSet_Ico
            (fun s hs => (hellip s ⟨hs.1, hs.2.le.trans htT⟩ z y).2)
        rw [setIntegral_const, smul_eq_mul, show volume.real (Set.Ico 0 t) = t by
          rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le]] at hle
        exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)).trans_eq
          (inv_mul_cancel_left₀ ht0.ne' (C * ‖y‖ ^ 2))
  have hlip : ∀ x y : Euc d, frobNormA (avgDiff σ t x - avgDiff σ t y) ≤
      2 * Bσ * C * ‖x - y‖ ^ β := fun x y => by
    let μ := volume.restrict (Set.Ico 0 t)
    have hμfin : μ Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hsub : avgDiff σ t x - avgDiff σ t y =
        t⁻¹ • (fun i j => ∫ s, (diffMatrixA (σ s x) i j - diffMatrixA (σ s y) i j) ∂μ) := by
      ext i j; change t⁻¹ * (∫ s, diffMatrixA (σ s x) i j ∂μ) -
        t⁻¹ * (∫ s, diffMatrixA (σ s y) i j ∂μ) = t⁻¹ * _
      rw [← mul_sub, ← integral_sub (hint_a x i j) (hint_a y i j)]
    -- Restrict f to 0 outside Ico 0 t so pointwise bound holds everywhere
    let g : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s =>
      if s ∈ Set.Ico 0 t then diffMatrixA (σ s x) - diffMatrixA (σ s y) else 0
    have hgeq : (fun i j => ∫ s, (diffMatrixA (σ s x) i j - diffMatrixA (σ s y) i j) ∂μ) =
        (fun i j => ∫ s, g s i j ∂μ) := by
      ext i j; refine setIntegral_congr_fun measurableSet_Ico (fun s hs => ?_)
      simp only [g, if_pos hs, Matrix.sub_apply]
    have hgint : ∀ i j, Integrable (fun s => g s i j) μ := fun i j =>
      ((hint_a x i j).sub (hint_a y i j)).congr (by
        exact ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by simp only [Pi.sub_apply, g, if_pos hs, Matrix.sub_apply]))
    have hgbdd : ∀ s, frobNormA (g s) ≤ 2 * Bσ * C * ‖x - y‖ ^ β := fun s => by
      dsimp only [g]; split_ifs with hs
      · calc frobNormA (diffMatrixA (σ s x) - diffMatrixA (σ s y))
            ≤ (frobNormA (σ s x) + frobNormA (σ s y)) * frobNormA (σ s x - σ s y) :=
              frobNormA_diffMatrixA_sub _ _
          _ ≤ (2 * Bσ) * (C * ‖x - y‖ ^ β) :=
              mul_le_mul (by linarith [hBσ s hs x, hBσ s hs y])
                (hhold s ⟨hs.1, hs.2.le.trans htT⟩ x y) (frobNormA_nonneg _) (by positivity)
          _ = 2 * Bσ * C * ‖x - y‖ ^ β := by ring
      · rw [frobNormA_zero]
        have : 0 ≤ 2 * Bσ * C * ‖x - y‖ ^ β :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) β)
        exact this
    have hMnn : 0 ≤ 2 * Bσ * C * ‖x - y‖ ^ β := (frobNormA_nonneg (g 0)).trans (hgbdd 0)
    have hsm : avgDiff σ t x - avgDiff σ t y = t⁻¹ • (Matrix.of (fun i j => ∫ s, g s i j ∂μ)) := by rw [hsub, hgeq]; rfl
    rw [hsm, frobNormA_smul, abs_of_pos (inv_pos.mpr ht0)]; change t⁻¹ * frobNormA (fun i j => ∫ s, g s i j ∂μ) ≤ _
    calc t⁻¹ * frobNormA (fun i j => ∫ s, g s i j ∂μ)
        ≤ t⁻¹ * ((2 * Bσ * C * ‖x - y‖ ^ β) * μ.real Set.univ) :=
          mul_le_mul_of_nonneg_left (frobNormA_integral_le μ g _ hMnn hgint hgbdd hμfin)
            (inv_nonneg.mpr ht0.le)
      _ = 2 * Bσ * C * ‖x - y‖ ^ β := by rw [hvol]; field_simp
  refine ⟨hell, hlip, fun i j => ?_⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let K := 2 * Bσ * C + 1
  have hK : 0 < K := by positivity
  refine ⟨(ε / K) ^ (1 / β), Real.rpow_pos_of_pos (div_pos hε hK) _, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy; rw [Real.dist_eq]
  calc |avgDiff σ t y i j - avgDiff σ t x i j|
        ≤ frobNormA (avgDiff σ t y - avgDiff σ t x) := entry_abs_le_frobNormA (avgDiff σ t y - avgDiff σ t x) i j
      _ ≤ 2 * Bσ * C * ‖y - x‖ ^ β := hlip y x
      _ ≤ K * ‖y - x‖ ^ β := by
          have : 0 ≤ ‖y - x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
          nlinarith
      _ < K * ((ε / K) ^ (1 / β)) ^ β :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hy hβ0) hK
      _ = ε := by
          rw [← Real.rpow_mul (div_pos hε hK).le, one_div_mul_cancel hβ0.ne',
            Real.rpow_one, mul_div_cancel₀ _ hK.ne']

/-- Change of variables `z = x - √t • w` on `ℝ^d` (`t > 0`). -/
lemma integral_shift_sqrt_smul {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc d) (f : Euc d → ℝ) :
    ∫ z : Euc d, f z = t ^ ((d : ℝ) / 2) * ∫ w : Euc d, f (x - Real.sqrt t • w) := by
  have h1 : (∫ z : Euc d, f z) = ∫ u : Euc d, f (x - u) := by
    rw [← integral_sub_left_eq_self f volume x]
  rw [h1]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h2 := volume.integral_comp_smul (fun u : Euc d => f (x - u)) (Real.sqrt t)
  -- `∫ w, f (x - √t • w) = |(√t)^d|⁻¹ • ∫ u, f (x - u)`
  have hfr : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hpow : |(Real.sqrt t) ^ d| = t ^ ((d : ℝ) / 2) := by
    rw [abs_of_pos (pow_pos hs d), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 1; ring
  simp only [hfr, abs_inv, hpow, smul_eq_mul] at h2
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul]

/-- The explicit frozen density family `ℓ_t(x)`: `ℓ_0(x)` at `t = 0`, and
`∫_{ℝ^d} g_{t · avgDiff σ t z}(x - z) ℓ_0(z) dz` for `t > 0`. -/
noncomputable def frozenDensity {d m : ℕ} (σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ₀ : Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  if t = 0 then ℓ₀ x
  else ∫ z : Euc d, gaussKernel (t • avgDiff σ t z) (x - z) * ℓ₀ z

lemma frozenDensity_eq_rescaled {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) {d m : ℕ}
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i j, Measurable (fun s : Set.Icc 0 T => σ s.1 z i j))
    (hellip : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ∧
      inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d, frobNormA (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {ℓ₀ : Euc d → ℝ} {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (x : Euc d) :
    frozenDensity σ ℓ₀ t x =
      ∫ w : Euc d, gaussKernel (avgDiff σ t (x - Real.sqrt t • w)) w *
        ℓ₀ (x - Real.sqrt t • w) := by
  have hprop := avgDiff_properties hC hβ0 hσ_meas hellip hhold ht0 htT
  unfold frozenDensity
  rw [if_neg ht0.ne', integral_shift_sqrt_smul ht0 x, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun w => ?_))
  dsimp only
  rw [sub_sub_cancel x _, ← mul_assoc,
    gaussKernel_rescale hC ht0 (hprop.1 (x - Real.sqrt t • w)) w]

lemma continuous_avgDiff_inv {d : ℕ} {C : ℝ} (hC : 0 < C)
    {A : Euc d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ z, EllipSym d C (A z)) (hcont : ∀ i j, Continuous (fun z => A z i j)) :
    Continuous (fun z => (A z)⁻¹) := by
  have hcm : Continuous A := continuous_pi (fun i => continuous_pi (fun j => hcont i j))
  have hdet_cont : Continuous (fun z => (A z).det) := hcm.matrix_det
  have hadj_cont : Continuous (fun z => (A z).adjugate) := hcm.matrix_adjugate
  have heq : (fun z => (A z)⁻¹) = (fun z => ((A z).det)⁻¹ • (A z).adjugate) := by
    ext z i j
    simp [Matrix.inv_def]
  rw [heq]
  exact (hdet_cont.inv₀ (fun z => (ellipSym_det_pos hC (hA z)).ne')).smul hadj_cont

lemma continuous_gaussKernel_comp {X : Type*} [TopologicalSpace X] {d : ℕ} {C : ℝ} (hC : 0 < C)
    {A : Euc d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ z, EllipSym d C (A z)) (hcont : ∀ i j, Continuous (fun z => A z i j))
    {f g : X → Euc d} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => gaussKernel (A (f x)) (g x)) := by
  refine Continuous.comp (g := fun p : Euc d × Euc d => gaussKernel (A p.1) p.2) ?_ (hf.prodMk hg)
  have hcm : Continuous A := continuous_pi (fun i => continuous_pi (fun j => hcont i j))
  have hdet : Continuous (fun p : Euc d × Euc d => (A p.1).det ^ (-(1 : ℝ) / 2)) :=
    (hcm.comp continuous_fst).matrix_det.rpow_const
      (fun p => Or.inl (ellipSym_det_pos hC (hA p.1)).ne')
  have hinv : Continuous (fun p : Euc d × Euc d => (A p.1)⁻¹) :=
    (continuous_avgDiff_inv hC hA hcont).comp continuous_fst
  unfold gaussKernel
  refine (continuous_const.mul hdet).mul (Real.continuous_exp.comp (continuous_const.mul ?_))
  refine Continuous.inner ?_ continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp
    (hinv.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

lemma gaussKernel_le_env {d : ℕ} {C : ℝ} (hC : 0 < C)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : EllipSym d C A) (w : Euc d) :
    gaussKernel A w ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / C) ^ d) ^ (-(1 : ℝ) / 2) *
      gaussEnv C w := by
  unfold gaussKernel gaussEnv
  have hd : A.det ^ (-(1 : ℝ) / 2) ≤ ((1 / C) ^ d) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos (one_div_pos.mpr hC) d)
      (ellipSym_det_bounds hC hA).1 (by norm_num)
  have hq : Real.exp (-(1 / 2) * inner ℝ (matApplyA A⁻¹ w) w) ≤
      (1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * C)) := by
    have h1 : Real.exp (-(1 / 2) * inner ℝ (matApplyA A⁻¹ w) w) ≤
        Real.exp (-‖w‖ ^ 2 / (2 * C)) :=
      Real.exp_le_exp.mpr (by
        linarith [ellipSym_inv_lower hC hA w,
          show -(1 / 2) * ((1 / C) * ‖w‖ ^ 2) = -‖w‖ ^ 2 / (2 * C) by ring])
    calc _ ≤ 1 * Real.exp (-‖w‖ ^ 2 / (2 * C)) := by rwa [one_mul]
      _ ≤ (1 + ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖w‖]) (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hq (Real.exp_pos _).le
    (by positivity)

/-- **Uniform Holder bound for `frozenDensity`** across all `t ∈ [0, T]` and `0 < ‖x - y‖ ≤ 1`. -/
theorem frozenDensity_uniform_holder {T C β α : ℝ} (hC : 0 < C)
    (hα0 : 0 < α) (hαβ : α < β) (d m : ℕ)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i j, Measurable (fun s : Set.Icc 0 T => σ s.1 z i j))
    (hellip : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ∧
      inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d, frobNormA (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {ℓ₀ : Euc d → ℝ} {M₀ L₀ : ℝ} (_ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀)
    (hℓ₀_bdd : ∀ x, |ℓ₀ x| ≤ M₀)
    (hℓ₀_hold : ∀ x y, 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 → |ℓ₀ x - ℓ₀ y| / ‖x - y‖ ^ α ≤ L₀)
    (hℓ₀_meas : Measurable ℓ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d,
      0 < ‖x - y‖ → ‖x - y‖ ≤ 1 →
        |frozenDensity σ ℓ₀ t x - frozenDensity σ ℓ₀ t y| / ‖x - y‖ ^ α ≤ K := by
  have hβ0 : 0 < β := hα0.trans hαβ
  obtain ⟨Kg, hKg, hglip⟩ := gaussKernel_lipschitz d hC
  let Cg : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / C) ^ d) ^ (-(1 : ℝ) / 2)
  let Ienv : ℝ := ∫ w : Euc d, gaussEnv (d := d) C w
  have hIenv_nn : 0 ≤ Ienv := integral_nonneg (fun w => by unfold gaussEnv; positivity)
  have hint_env : Integrable (gaussEnv (d := d) C) volume := gaussEnv_integrable d hC
  let Ca : ℝ := 2 * Real.sqrt ((d : ℝ) * C) * C
  let Kpos : ℝ := (Cg * L₀ + Kg * Ca * M₀) * Ienv
  let K : ℝ := max L₀ Kpos
  refine ⟨K, le_max_of_le_left hL₀, fun t ht x y hxy0 hxy1 => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp only [frozenDensity, if_true]
    exact (hℓ₀_hold x y hxy0 hxy1).trans (le_max_left _ _)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hprop := avgDiff_properties hC hβ0 hσ_meas hellip hhold htpos ht.2
  rw [frozenDensity_eq_rescaled hC hβ0 hσ_meas hellip hhold htpos ht.2 x,
    frozenDensity_eq_rescaled hC hβ0 hσ_meas hellip hhold htpos ht.2 y]
  have hCg_nn : 0 ≤ Cg := by
    have h0 := gaussKernel_le_env hC (hprop.1 x) 0
    have hge : gaussEnv C (0 : Euc d) = 1 := by unfold gaussEnv; simp
    rw [hge, mul_one] at h0
    exact (gaussKernel_nonneg (ellipSym_det_pos hC (hprop.1 x)).le 0).trans h0
  have hint_pt : ∀ p : Euc d, Integrable (fun w : Euc d =>
      gaussKernel (avgDiff σ t (p - Real.sqrt t • w)) w * ℓ₀ (p - Real.sqrt t • w)) volume :=
    fun p => by
      have hgk_cont : Continuous (fun w : Euc d =>
          gaussKernel (avgDiff σ t (p - Real.sqrt t • w)) w) :=
        continuous_gaussKernel_comp hC hprop.1 hprop.2.2
          (continuous_const.sub (continuous_id.const_smul (Real.sqrt t))) continuous_id
      have hmeas_l : Measurable (fun w : Euc d => ℓ₀ (p - Real.sqrt t • w)) :=
        hℓ₀_meas.comp (continuous_const.sub (continuous_id.const_smul (Real.sqrt t))).measurable
      refine (hint_env.const_mul (Cg * M₀)).mono'
        (hgk_cont.aestronglyMeasurable.mul hmeas_l.aestronglyMeasurable)
        (Eventually.of_forall (fun w => ?_))
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (gaussKernel_nonneg (ellipSym_det_pos hC (hprop.1 _)).le w)]
      calc gaussKernel (avgDiff σ t (p - Real.sqrt t • w)) w * |ℓ₀ (p - Real.sqrt t • w)|
          ≤ (Cg * gaussEnv C w) * M₀ :=
            mul_le_mul (gaussKernel_le_env hC (hprop.1 _) w) (hℓ₀_bdd _)
              (abs_nonneg _) (mul_nonneg hCg_nn (by unfold gaussEnv; positivity))
        _ = Cg * M₀ * gaussEnv C w := by ring
  have hrpow_pos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hxy0 α
  rw [div_le_iff₀ hrpow_pos, ← integral_sub (hint_pt x) (hint_pt y)]
  rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
  have hpwise : ∀ w : Euc d,
      ‖gaussKernel (avgDiff σ t (x - Real.sqrt t • w)) w * ℓ₀ (x - Real.sqrt t • w) -
        gaussKernel (avgDiff σ t (y - Real.sqrt t • w)) w * ℓ₀ (y - Real.sqrt t • w)‖ ≤
      ((Cg * L₀ + Kg * Ca * M₀) * ‖x - y‖ ^ α) * gaussEnv C w := fun w => by
    set xw := x - Real.sqrt t • w
    set yw := y - Real.sqrt t • w
    have hdiff_xy : xw - yw = x - y := by dsimp [xw, yw]; abel
    have hsplit : gaussKernel (avgDiff σ t xw) w * ℓ₀ xw -
        gaussKernel (avgDiff σ t yw) w * ℓ₀ yw =
        gaussKernel (avgDiff σ t xw) w * (ℓ₀ xw - ℓ₀ yw) +
        (gaussKernel (avgDiff σ t xw) w - gaussKernel (avgDiff σ t yw) w) * ℓ₀ yw := by ring
    rw [Real.norm_eq_abs, hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul,
      abs_of_nonneg (gaussKernel_nonneg (ellipSym_det_pos hC (hprop.1 xw)).le w)]
    have h1 : |ℓ₀ xw - ℓ₀ yw| ≤ L₀ * ‖x - y‖ ^ α := by
      have h0' : 0 < ‖xw - yw‖ := hdiff_xy.symm ▸ hxy0
      have h1' : ‖xw - yw‖ ≤ 1 := hdiff_xy.symm ▸ hxy1
      have hh := hℓ₀_hold xw yw h0' h1'
      rwa [hdiff_xy, div_le_iff₀ hrpow_pos] at hh
    have ht1 : gaussKernel (avgDiff σ t xw) w * |ℓ₀ xw - ℓ₀ yw| ≤
        (Cg * L₀ * ‖x - y‖ ^ α) * gaussEnv C w := by
      calc _ ≤ (Cg * gaussEnv C w) * (L₀ * ‖x - y‖ ^ α) :=
            mul_le_mul (gaussKernel_le_env hC (hprop.1 xw) w) h1 (abs_nonneg _) (mul_nonneg hCg_nn (by unfold gaussEnv; positivity))
        _ = (Cg * L₀ * ‖x - y‖ ^ α) * gaussEnv C w := by ring
    have hrpow_le : ‖x - y‖ ^ β ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hxy0 hxy1 hαβ.le
    have h2 : |gaussKernel (avgDiff σ t xw) w - gaussKernel (avgDiff σ t yw) w| ≤
        Kg * (Ca * ‖x - y‖ ^ α) * gaussEnv C w := by
      refine (hglip _ _ (hprop.1 xw) (hprop.1 yw) w).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKg)
        (by unfold gaussEnv; positivity)
      calc frobNormA (avgDiff σ t xw - avgDiff σ t yw)
          ≤ Ca * ‖xw - yw‖ ^ β := hprop.2.1 xw yw
        _ = Ca * ‖x - y‖ ^ β := by rw [hdiff_xy]
        _ ≤ Ca * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hrpow_le (by dsimp only [Ca]; positivity)
    have ht2 : |gaussKernel (avgDiff σ t xw) w - gaussKernel (avgDiff σ t yw) w| * |ℓ₀ yw| ≤
        (Kg * Ca * M₀ * ‖x - y‖ ^ α) * gaussEnv C w := by
      calc _ ≤ (Kg * (Ca * ‖x - y‖ ^ α) * gaussEnv C w) * M₀ :=
            mul_le_mul h2 (hℓ₀_bdd yw) (abs_nonneg _) (by unfold gaussEnv; positivity)
        _ = (Kg * Ca * M₀ * ‖x - y‖ ^ α) * gaussEnv C w := by ring
    linarith
  refine (integral_mono ((hint_pt x).sub (hint_pt y)).norm
    (hint_env.const_mul _) hpwise).trans ?_
  calc ∫ w : Euc d, ((Cg * L₀ + Kg * Ca * M₀) * ‖x - y‖ ^ α) * gaussEnv C w
    _ = Kpos * ‖x - y‖ ^ α := by rw [integral_const_mul]; dsimp [Kpos, Ienv]; ring
    _ ≤ K * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le

/-- Measurability, nonnegativity, unit integral, and characteristic function of `frozenDensity σ ℓ₀ t`
for every `t ∈ (0, T]`. -/
lemma frozenDensity_pdf_and_charFun {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) {d m : ℕ}
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i j, Measurable (fun s : Set.Icc 0 T => σ s.1 z i j))
    (hellip : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ∧
      inner ℝ (matApplyA (diffMatrixA (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc 0 T, ∀ x y : Euc d, frobNormA (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {ℓ₀ : Euc d → ℝ} (hℓ₀_nn : ∀ z, 0 ≤ ℓ₀ z) (hℓ₀_meas : Measurable ℓ₀)
    (hℓ₀_int : ∫ z : Euc d, ℓ₀ z = 1) (hℓ₀_integrable : Integrable ℓ₀ volume)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    (∀ x, 0 ≤ frozenDensity σ ℓ₀ t x) ∧
    Measurable (frozenDensity σ ℓ₀ t) ∧
    Integrable (frozenDensity σ ℓ₀ t) volume ∧
    (∫ x : Euc d, frozenDensity σ ℓ₀ t x = 1) ∧
    (∀ ξ : Euc d, ∫ x : Euc d, Complex.exp (↑(inner ℝ x ξ) * Complex.I) *
        ↑(frozenDensity σ ℓ₀ t x) =
      ∫ z : Euc d, Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
        Complex.exp (-(t / 2 : ℂ) * ↑(inner ℝ (matApplyA (avgDiff σ t z) ξ) ξ)) * ↑(ℓ₀ z)) := by
  have hprop := avgDiff_properties hC hβ0 hσ_meas hellip hhold ht0 htT
  let Ct : ℝ := max (t * C) (C / t)
  have hCt : 0 < Ct := lt_of_lt_of_le (mul_pos ht0 hC) (le_max_left _ _)
  have hAt : ∀ z, EllipSym d Ct (t • avgDiff σ t z) := fun z => ellipSym_smul hC ht0 (hprop.1 z)
  have hAt_cont : ∀ i j, Continuous (fun z => (t • avgDiff σ t z) i j) := fun i j =>
    continuous_const.mul (hprop.2.2 i j)
  -- Joint function G (x, z) = gaussKernel (t • avgDiff σ t z) (x - z) * ℓ₀ z
  let G : Euc d × Euc d → ℝ := fun p => gaussKernel (t • avgDiff σ t p.2) (p.1 - p.2) * ℓ₀ p.2
  have hG_nn : ∀ p, 0 ≤ G p := fun p =>
    mul_nonneg (gaussKernel_nonneg (ellipSym_det_pos hCt (hAt p.2)).le _) (hℓ₀_nn p.2)
  have hG_meas : Measurable G :=
    (continuous_gaussKernel_comp hCt hAt hAt_cont continuous_snd
      (continuous_fst.sub continuous_snd)).measurable.mul
      (hℓ₀_meas.comp measurable_snd)
  have hG_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    have hslice : ∀ z : Euc d, ∫ x : Euc d, ‖G (x, z)‖ = ℓ₀ z := fun z => by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn (_, z))]
      dsimp only [G]
      rw [integral_mul_const, integral_sub_right_eq_self (gaussKernel (t • avgDiff σ t z)),
        gaussKernel_integral_one hC ht0 (hprop.1 z), one_mul]
    refine ⟨Eventually.of_forall (fun z => ?_), ?_⟩
    · have hcont_x : Continuous (fun x => gaussKernel (t • avgDiff σ t z) (x - z)) :=
        continuous_gaussKernel_comp hCt hAt hAt_cont continuous_const
          (continuous_id.sub continuous_const)
      have hle_x : ∀ x : Euc d, gaussKernel (t • avgDiff σ t z) (x - z) ≤
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / Ct) ^ d) ^ (-(1 : ℝ) / 2) *
            gaussEnv Ct (x - z) := fun x => gaussKernel_le_env hCt (hAt z) (x - z)
      have hint_x : Integrable (fun x => gaussKernel (t • avgDiff σ t z) (x - z)) volume :=
        (((gaussEnv_integrable d hCt).comp_sub_right z).const_mul _).mono'
          hcont_x.aestronglyMeasurable (Eventually.of_forall (fun x => by
            rw [Real.norm_eq_abs,
              abs_of_nonneg (gaussKernel_nonneg (ellipSym_det_pos hCt (hAt z)).le _)]
            exact hle_x x))
      exact hint_x.mul_const (ℓ₀ z)
    · simp_rw [hslice]; exact hℓ₀_integrable
  have hfd_eq : ∀ x, frozenDensity σ ℓ₀ t x = ∫ z, G (x, z) := fun x => by
    unfold frozenDensity; rw [if_neg ht0.ne']
  have hnn : ∀ x, 0 ≤ frozenDensity σ ℓ₀ t x := fun x => by
    rw [hfd_eq]; exact integral_nonneg (fun z => hG_nn (x, z))
  have hmeas : Measurable (frozenDensity σ ℓ₀ t) := by
    have : frozenDensity σ ℓ₀ t = fun x => ∫ z, G (x, z) := funext hfd_eq
    rw [this]; exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hint_fd : Integrable (frozenDensity σ ℓ₀ t) volume := by
    have : frozenDensity σ ℓ₀ t = fun x => ∫ z, G (x, z) := funext hfd_eq
    rw [this]; exact hG_int.integral_prod_left
  have hint1 : ∫ x, frozenDensity σ ℓ₀ t x = 1 := by
    simp_rw [hfd_eq]
    rw [integral_integral_swap hG_int]
    have hslice : ∀ z, ∫ x, G (x, z) = ℓ₀ z := fun z => by
      dsimp only [G]
      rw [integral_mul_const, integral_sub_right_eq_self (gaussKernel (t • avgDiff σ t z)),
        gaussKernel_integral_one hC ht0 (hprop.1 z), one_mul]
    simp_rw [hslice]; exact hℓ₀_int
  refine ⟨hnn, hmeas, hint_fd, hint1, fun ξ => ?_⟩
  -- Fubini on H(x, z) = exp(i ⟨x, ξ⟩) * G(x, z)
  let H : Euc d × Euc d → ℂ := fun p =>
    Complex.exp (↑(inner ℝ p.1 ξ) * Complex.I) * ↑(G p)
  have hH_meas : Measurable H :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)).mul
        continuous_const)).measurable.mul (Complex.continuous_ofReal.measurable.comp hG_meas)
  have hH_int : Integrable H (volume.prod volume) :=
    hG_int.mono' hH_meas.aestronglyMeasurable (Eventually.of_forall (fun p => by
      dsimp only [H]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG_nn p)]))
  have hlhs : (∫ x, Complex.exp (↑(inner ℝ x ξ) * Complex.I) * ↑(frozenDensity σ ℓ₀ t x)) =
      ∫ x, ∫ z, H (x, z) := by
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only [H]; rw [hfd_eq x]
    have hof : (((∫ z, G (x, z)) : ℝ) : ℂ) = ∫ z, ((G (x, z) : ℝ) : ℂ) := integral_ofReal.symm
    rw [hof, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hH_int]
  refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
  have hsplit_x : ∀ x : Euc d, H (x, z) =
      Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
        (Complex.exp (↑(inner ℝ (x - z) ξ) * Complex.I) *
          ↑(gaussKernel (t • avgDiff σ t z) (x - z))) * ↑(ℓ₀ z) := fun x => by
    dsimp only [H, G]
    rw [Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [inner_sub_left]; push_cast; ring
  simp_rw [hsplit_x]
  rw [integral_mul_const, integral_const_mul,
    integral_sub_right_eq_self (fun u : Euc d =>
      Complex.exp (↑(inner ℝ u ξ) * Complex.I) * ↑(gaussKernel (t • avgDiff σ t z) u)),
    gaussKernel_charFun hC ht0 (hprop.1 z) ξ]

end MO472595Kernel

namespace MO472595Approx

open MeasureTheory Filter
open scoped BigOperators Matrix


abbrev EucB (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Part 1: 1D Shifted-Steklov `L^2` approximation -/

/-- Approximate any measurable set `E` of finite Lebesgue measure in `L^1(ℝ)` by a continuous
function `ψ : ℝ → ℝ` with values in `[0, 1]`. -/
lemma indicator_approx_continuous {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      Integrable (fun x => |E.indicator (fun _ => (1 : ℝ)) x - ψ x|) volume ∧
      (∫ x : ℝ, |E.indicator (fun _ => (1 : ℝ)) x - ψ x|) < δ := by
  have hδ2 : (0 : ENNReal) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨K, hKE, hKcomp, hEK⟩ := hE.exists_isCompact_sdiff_lt hfin hδ2.ne'
  obtain ⟨U, hEU, hUopen, _, hUE⟩ := hE.exists_isOpen_sdiff_lt hfin hδ2.ne'
  have hdisj : Disjoint Uᶜ K := (Set.disjoint_compl_right_iff_subset.mpr (hKE.trans hEU)).symm
  obtain ⟨ψ, hψU, hψK, hψ01⟩ := exists_continuous_zero_one_of_isClosed
    hUopen.isClosed_compl hKcomp.isClosed hdisj
  have hdiff_le : ∀ x : ℝ, |E.indicator (fun _ => (1 : ℝ)) x - ψ x| ≤
      (U \ K).indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem (hKE hxK), hψK hxK]; simp
      exact Set.indicator_apply_nonneg (fun _ => zero_le_one)
    · by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem (show x ∈ U \ K from ⟨hxU, hxK⟩)]
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, abs_of_nonneg (sub_nonneg.mpr (hψ01 x).2)]
          linarith [(hψ01 x).1]
        · rw [Set.indicator_of_notMem hxE, zero_sub, abs_neg, abs_of_nonneg (hψ01 x).1]
          exact (hψ01 x).2
      · have hxE : x ∉ E := fun h => hxU (hEU h)
        rw [Set.indicator_of_notMem hxE, hψU hxU]; simp
        exact Set.indicator_apply_nonneg (fun _ => zero_le_one)
  have hUK_sub : U \ K ⊆ (U \ E) ∪ (E \ K) := fun x ⟨hxU, hxK⟩ => by
    by_cases hxE : x ∈ E; exact Or.inr ⟨hxE, hxK⟩; exact Or.inl ⟨hxU, hxE⟩
  have hUK_lt : volume (U \ K) < ENNReal.ofReal δ := by
    calc volume (U \ K) ≤ volume ((U \ E) ∪ (E \ K)) := measure_mono hUK_sub
      _ ≤ volume (U \ E) + volume (E \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hUE hEK
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  have hUK_meas : MeasurableSet (U \ K) := hUopen.measurableSet.diff hKcomp.measurableSet
  have hint_UK : Integrable ((U \ K).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hUK_lt.ne_top).integrable_indicator hUK_meas
  have hd_meas : Measurable (fun x : ℝ => |E.indicator (fun _ => (1 : ℝ)) x - ψ x|) :=
    continuous_abs.measurable.comp ((measurable_const.indicator hE).sub ψ.continuous.measurable)
  have hd_int : Integrable (fun x : ℝ => |E.indicator (fun _ => (1 : ℝ)) x - ψ x|) volume :=
    hint_UK.mono' hd_meas.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hdiff_le x))
  exact ⟨ψ, ψ.continuous, hψ01, hd_int,
    lt_of_le_of_lt (integral_mono hd_int hint_UK hdiff_le) (by
      rw [integral_indicator_const _ hUK_meas, smul_eq_mul, mul_one, Measure.real]
      exact ((ENNReal.toReal_lt_toReal hUK_lt.ne_top ENNReal.ofReal_ne_top).mpr hUK_lt).trans_eq
        (ENNReal.toReal_ofReal hδ.le))⟩

/-- Any bounded measurable function `g : ℝ → ℝ` supported on `[0, t)` (`0 < t`) can be approximated
in `L^1(ℝ)` by a continuous function `φ : ℝ → ℝ` with `|φ x| ≤ B` everywhere. -/
lemma bounded_compact_approx_continuous {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B)
    (hg_supp : ∀ x, x ∉ Set.Ico 0 t → g x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ x, |φ x| ≤ B) ∧
      (∫ x in Set.Ico (-t) t, (g x - φ x) ^ 2) < δ := by
  by_cases hB0 : B = 0
  · refine ⟨fun _ => 0, continuous_const, fun _ => by simp [hB0], ?_⟩
    have h0 : ∀ x, g x = 0 := fun x => abs_nonpos_iff.mp (hB0 ▸ hg_bdd x)
    simpa [h0] using hδ
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  let η : ℝ := δ / (2 * B)
  have hη : 0 < η := div_pos hδ (by positivity)
  -- Uniform finite-step quantization of `g` on `[0, t)` with mesh `< η / (2 t)`!
  obtain ⟨M, hMpos, hMmesh⟩ : ∃ M : ℕ, 0 < M ∧ (2 * B) / (M : ℝ) < η / (2 * t) := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 * B) / (η / (2 * t)))
    have hMp : 0 < M := Nat.pos_of_ne_zero (fun h => by
      subst h; simp at hM; linarith [div_pos (mul_pos (zero_lt_two' ℝ) hBpos)
        (div_pos hη (mul_pos (zero_lt_two' ℝ) ht))])
    refine ⟨M, hMp, ?_⟩
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMp)]
    linarith [(div_lt_iff₀ (div_pos hη (mul_pos (zero_lt_two' ℝ) ht))).mp hM]
  let step : ℝ := (2 * B) / (M : ℝ)
  let lvl : Fin M → ℝ := fun k => -B + (k : ℝ) * step
  let slice : Fin M → Set ℝ := fun k =>
    { x ∈ Set.Ico 0 t | (if (k : ℕ) + 1 = M then g x ≤ B else g x < lvl k + step) ∧
      lvl k ≤ g x }
  have hslice_meas : ∀ k : Fin M, MeasurableSet (slice k) := fun k => by
    refine measurableSet_Ico.inter (MeasurableSet.inter ?_ (measurableSet_le measurable_const hg_meas))
    by_cases hk : (k : ℕ) + 1 = M
    · change MeasurableSet {x | if (k : ℕ) + 1 = M then g x ≤ B else g x < lvl k + step}
      simp only [if_pos hk]; exact measurableSet_le hg_meas measurable_const
    · change MeasurableSet {x | if (k : ℕ) + 1 = M then g x ≤ B else g x < lvl k + step}
      simp only [if_neg hk]; exact measurableSet_lt hg_meas measurable_const
  have hslice_fin : ∀ k : Fin M, volume (slice k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun _ hx => hx.1))
  let sf : ℝ → ℝ := fun x => ∑ k : Fin M, lvl k * (slice k).indicator (fun _ => (1 : ℝ)) x
  have hsf_err : ∀ x ∈ Set.Ico 0 t, |g x - sf x| ≤ step := fun x hx => by
    have hgb := abs_le.mp (hg_bdd x)
    have hstep_pos : 0 < step := div_pos (by positivity) (Nat.cast_pos.mpr hMpos)
    -- Choose unique bin k
    let idx : ℕ := min (M - 1) ⌊(g x + B) / step⌋₊
    have hidx_lt : idx < M := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hMpos zero_lt_one)
    let k₀ : Fin M := ⟨idx, hidx_lt⟩
    have hk₀_mem : x ∈ slice k₀ := by
      refine ⟨hx, ?_, ?_⟩
      · by_cases hlast : (k₀ : ℕ) + 1 = M
        · rw [if_pos hlast]; exact hgb.2
        · rw [if_neg hlast]
          have hlt_sub : idx < M - 1 := by change idx + 1 ≠ M at hlast; omega
          have heq : idx = ⌊(g x + B) / step⌋₊ :=
            min_eq_right (le_of_lt (by
              by_contra h; rw [not_lt] at h
              have : idx = M - 1 := min_eq_left h; omega))
          have h1 : (g x + B) / step < (idx : ℝ) + 1 := by
            rw [heq]; exact Nat.lt_floor_add_one _
          rw [div_lt_iff₀ hstep_pos] at h1
          dsimp only [lvl, k₀]; linarith
      · dsimp only [lvl, k₀]
        rcases le_total (M - 1) ⌊(g x + B) / step⌋₊ with h | h
        · have heq : idx = M - 1 := min_eq_left h
          rw [heq]
          have h1 : ((M - 1 : ℕ) : ℝ) ≤ (g x + B) / step :=
            (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg (by linarith) hstep_pos.le))
          rw [le_div_iff₀ hstep_pos] at h1; linarith
        · have heq : idx = ⌊(g x + B) / step⌋₊ := min_eq_right h
          rw [heq]
          have h1 : (⌊(g x + B) / step⌋₊ : ℝ) ≤ (g x + B) / step :=
            Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
          rw [le_div_iff₀ hstep_pos] at h1; linarith
    have hdisj : ∀ k : Fin M, k ≠ k₀ → x ∉ slice k := fun k hne hxk => by
      have hk1 := hk₀_mem.2; have hk2 := hxk.2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hnotlast : (k : ℕ) + 1 ≠ M := by omega
        rw [if_neg hnotlast] at hk2
        have hle : lvl k + step ≤ lvl k₀ := by
          dsimp only [lvl]
          have : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
          nlinarith
        linarith
      · have hnotlast : (k₀ : ℕ) + 1 ≠ M := by omega
        rw [if_neg hnotlast] at hk1
        have hle : lvl k₀ + step ≤ lvl k := by
          dsimp only [lvl]
          have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith
        linarith
    have hsf_val : sf x = lvl k₀ := by
      dsimp only [sf]
      rw [Finset.sum_eq_single k₀, Set.indicator_of_mem hk₀_mem, mul_one]
      · intro k _ hne; rw [Set.indicator_of_notMem (hdisj k hne), mul_zero]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    rw [hsf_val, abs_of_nonneg (sub_nonneg.mpr hk₀_mem.2.2)]
    by_cases hlast : (k₀ : ℕ) + 1 = M
    · have := hk₀_mem.2.1; rw [if_pos hlast] at this
      have hlvl : lvl k₀ + step = B := by
        dsimp only [lvl, step]
        have hcast : (k₀ : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
        have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMpos).ne'
        calc -B + (k₀ : ℝ) * (2 * B / (M : ℝ)) + 2 * B / (M : ℝ)
            = -B + ((k₀ : ℝ) + 1) * (2 * B / (M : ℝ)) := by ring
          _ = B := by rw [hcast]; field_simp; ring
      linarith
    · have := hk₀_mem.2.1; rw [if_neg hlast] at this; linarith
  have hsf_out : ∀ x, x ∉ Set.Ico 0 t → sf x = 0 := fun x hx =>
    Finset.sum_eq_zero (fun k _ => by
      rw [Set.indicator_of_notMem (fun h => hx h.1), mul_zero])
  -- Approximate each `slice k` indicator by continuous `ψ k` within `η / (2 * M * B)`
  have hchoose : ∀ k : Fin M, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      Integrable (fun x => |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ x|) volume ∧
      (∫ x : ℝ, |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ x|) < η / (2 * (M : ℝ) * B) :=
    fun k => indicator_approx_continuous (hslice_meas k) (hslice_fin k) (by positivity)
  choose ψ hψ_cont hψ01 hψ_int hψ_lt using hchoose
  let φ0 : ℝ → ℝ := fun x => ∑ k : Fin M, lvl k * ψ k x
  let φ : ℝ → ℝ := fun x => max (-B) (min B (φ0 x))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min
      (continuous_finsetSum _ (fun k _ => continuous_const.mul (hψ_cont k))))
  have hφ_bdd : ∀ x, |φ x| ≤ B := fun x =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp : ∀ x, |g x - φ x| ≤ |g x - φ0 x| := fun x => by
    have hg := abs_le.mp (hg_bdd x)
    dsimp only [φ]
    by_cases h1 : B < φ0 x
    · rw [min_eq_left h1.le, max_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right (not_lt.mp h1)]
      by_cases h2 : φ0 x < -B
      · rw [max_eq_left h2.le, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_right (not_lt.mp h2)]
  have hlvl_le : ∀ k : Fin M, |lvl k| ≤ B := fun k => by
    dsimp only [lvl, step]
    have hk : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.2.le
    have h1 : 0 ≤ (k : ℝ) * (2 * B / (M : ℝ)) := by positivity
    have h2 : (k : ℝ) * (2 * B / (M : ℝ)) ≤ 2 * B := by
      have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      rw [← mul_div_assoc, div_le_iff₀ hMp]; nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨φ, hφ_cont, hφ_bdd, ?_⟩
  let μ := volume.restrict (Set.Ico (-t) t)
  have hfin : volume (Set.Ico (-t) t) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have h1 : Integrable (fun x => (g x - φ x) ^ 2) μ :=
    (integrableOn_const (C := (2 * B) ^ 2) hfin.ne).mono'
      ((hg_meas.sub hφ_cont.measurable).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have : |g x - φ x| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [hg_bdd x, hφ_bdd x])
        exact sq_le_sq.mpr (this.trans (le_abs_self _))))
  have h2 : Integrable (fun x => 2 * B * |g x - sf x|) μ :=
    (integrableOn_const (C := 2 * B * step) hfin.ne).mono'
      (measurable_const.mul (continuous_abs.measurable.comp (hg_meas.sub
        (Finset.measurable_sum Finset.univ (fun k _ =>
          measurable_const.mul (measurable_const.indicator (hslice_meas k))))))).aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hx : x ∈ Set.Ico 0 t
        · exact hsf_err x hx
        · rw [hg_supp x hx, hsf_out x hx, sub_self, abs_zero]; positivity))
  have h3 : Integrable (fun x => 2 * B * (∑ k : Fin M,
      B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|)) μ :=
    ((integrable_finsetSum _ (fun k _ => (hψ_int k).const_mul B)).const_mul (2 * B)).restrict
  have hpwise : ∀ x, (g x - φ x) ^ 2 ≤
      2 * B * |g x - sf x| +
      2 * B * (∑ k : Fin M, B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|) := fun x => by
    have hab : |g x - φ x| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hg_bdd x, hφ_bdd x])
    have hsq : (g x - φ x) ^ 2 ≤ 2 * B * |g x - φ0 x| := by
      rw [← sq_abs, sq]
      exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hclamp x) (by positivity))
    have htri : |g x - φ0 x| ≤ |g x - sf x| + |sf x - φ0 x| := by
      have : g x - φ0 x = (g x - sf x) + (sf x - φ0 x) := by ring
      rw [this]; exact abs_add_le _ _
    have hsf_diff : |sf x - φ0 x| ≤
        ∑ k : Fin M, B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x| := by
      dsimp only [sf, φ0]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hlvl_le k) (abs_nonneg _)
    nlinarith
  have hi1 : (∫ x, 2 * B * |g x - sf x| ∂μ) ≤ 2 * B * (t * step) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsupp : (∫ x in Set.Ico (-t) t, |g x - sf x|) = ∫ x in Set.Ico 0 t, |g x - sf x| := by
      refine (setIntegral_mono_set ?_ (Eventually.of_forall (fun _ => abs_nonneg _))
        (Eventually.of_forall (fun x (hx : x ∈ Set.Ico 0 t) =>
          (⟨by linarith [hx.1], hx.2⟩ : x ∈ Set.Ico (-t) t)))).antisymm' ?_
      · exact (h2.const_mul ((2 * B)⁻¹)).congr (Eventually.of_forall (fun x => by
          dsimp; field_simp))
      · have hzero : ∀ x ∈ Set.Ico (-t) t, |g x - sf x| =
            (Set.Ico 0 t).indicator (fun y => |g y - sf y|) x := fun x _ => by
          by_cases hx : x ∈ Set.Ico 0 t
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hg_supp x hx, hsf_out x hx, sub_self, abs_zero]
        refine le_of_eq ?_
        change (∫ x in Set.Ico (-t) t, |g x - sf x|) = ∫ x in Set.Ico 0 t, |g x - sf x|
        rw [setIntegral_congr_fun measurableSet_Ico hzero,
          setIntegral_indicator measurableSet_Ico,
          Set.inter_eq_right.mpr (show Set.Ico 0 t ⊆ Set.Ico (-t) t from fun x hx => ⟨by linarith [hx.1], hx.2⟩)]
    rw [hsupp]
    have hf0 : volume (Set.Ico 0 t) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hint0' : IntegrableOn (fun x => |g x - sf x|) (Set.Ico (-t) t) volume :=
      (h2.const_mul ((2 * B)⁻¹)).congr (Eventually.of_forall (fun x => by
        dsimp; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]))
    have hint0 : IntegrableOn (fun x => |g x - sf x|) (Set.Ico 0 t) volume :=
      hint0'.mono_set (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    refine (setIntegral_mono_on hint0 (integrableOn_const hf0.ne) measurableSet_Ico hsf_err).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal ht.le]
  have hi2 : (∫ x, 2 * B * (∑ k : Fin M,
      B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|) ∂μ) < 2 * B * (η / 2) := by
    rw [integral_const_mul]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hle_all : (∫ x in Set.Ico (-t) t, ∑ k : Fin M,
        B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|) ≤
        ∫ x : ℝ, ∑ k : Fin M, B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x| :=
      setIntegral_le_integral (integrable_finsetSum _ (fun k _ => (hψ_int k).const_mul B))
        (Eventually.of_forall (fun x => Finset.sum_nonneg (fun k _ => by positivity)))
    refine lt_of_le_of_lt hle_all ?_
    rw [integral_finsetSum _ (fun k _ => (hψ_int k).const_mul B)]
    calc ∑ k : Fin M, ∫ x : ℝ, B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|
        < ∑ _k : Fin M, B * (η / (2 * (M : ℝ) * B)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩)
            (fun k _ => by rw [integral_const_mul]; exact mul_lt_mul_of_pos_left (hψ_lt k) hBpos)
      _ = η / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMpos).ne'
          field_simp
  have hts : t * step < η / 2 := by
    have := mul_lt_mul_of_pos_left hMmesh ht
    calc t * step < t * (η / (2 * t)) := this
      _ = η / 2 := by field_simp
  calc ∫ x, (g x - φ x) ^ 2 ∂μ
      ≤ (∫ x, 2 * B * |g x - sf x| ∂μ) +
        (∫ x, 2 * B * (∑ k : Fin M,
          B * |(slice k).indicator (fun _ => (1 : ℝ)) x - ψ k x|) ∂μ) := by
          rw [← integral_add h2 h3]; exact integral_mono h1 (h2.add h3) hpwise
    _ < 2 * B * (η / 2) + 2 * B * (η / 2) :=
          add_lt_add_of_le_of_lt (hi1.trans (mul_le_mul_of_nonneg_left hts.le (by positivity))) hi2
    _ = δ := by dsimp only [η]; have : B ≠ 0 := hBpos.ne'; field_simp; ring

/-- Shifted-Steklov piecewise-constant operator at scale `N + 1` on `[0, t)`. -/
noncomputable def steklov1D (t : ℝ) (N : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  ∑ j : Fin (N + 1),
    if (j : ℝ) * h ≤ s ∧ s < ((j : ℝ) + 1) * h then
      h⁻¹ * ∫ u in Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h), g u
    else 0

lemma steklov1D_bin_unique {t : ℝ} (ht : 0 < t) (N : ℕ) {s : ℝ} (hs : s ∈ Set.Ico 0 t) :
    ∃! j : Fin (N + 1),
      (j : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) ≤ s ∧ s < ((j : ℝ) + 1) * (t / ((N + 1 : ℕ) : ℝ)) := by
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos N))
  let idx : ℕ := ⌊s / h⌋₊
  have hidx : idx < N + 1 := by
    have hlt : s / h < ((N + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hh]; dsimp [h]; rw [mul_div_cancel₀ _ (by positivity)]; exact hs.2
    exact Nat.floor_lt (div_nonneg hs.1 hh.le) |>.mpr hlt
  refine ⟨⟨idx, hidx⟩, ⟨?_, ?_⟩, fun k hk => Fin.ext ?_⟩
  · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hs.1 hh.le))
  · exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (s / h))
  · have h1 : (k : ℝ) ≤ s / h := (le_div_iff₀ hh).mpr hk.1
    have h2 : s / h < (k : ℝ) + 1 := (div_lt_iff₀ hh).mpr hk.2
    exact (Nat.floor_eq_iff (div_nonneg hs.1 hh.le)).mpr ⟨h1, h2⟩ |>.symm

lemma steklov1D_L2_contraction {t : ℝ} (ht : 0 < t) (N : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun u => f u ^ 2) (Set.Ico (-t) t) volume)
    (hfm : IntegrableOn f (Set.Ico (-t) t) volume) :
    (∫ s in Set.Ico 0 t, (steklov1D t N f s) ^ 2) ≤ ∫ u in Set.Ico (-t) t, (f u) ^ 2 := by
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hh_le : h ≤ t := div_le_self ht.le (by exact_mod_cast Nat.succ_pos N)
  let c : Fin (N + 1) → ℝ := fun j =>
    h⁻¹ * ∫ u in Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h), f u
  let J : Fin (N + 1) → Set ℝ := fun j => Set.Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h)
  let Jsh : Fin (N + 1) → Set ℝ := fun j => Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)
  have hsq_eq : ∀ s ∈ Set.Ico 0 t, (steklov1D t N f s) ^ 2 =
      ∑ j : Fin (N + 1), (J j).indicator (fun _ => (c j) ^ 2) s := fun s hs => by
    obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht N hs
    have h1 : steklov1D t N f s = c j₀ := by
      unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
      · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
      · intro h'; exact (h' (Finset.mem_univ j₀)).elim
    have h2 : (∑ j : Fin (N + 1), (J j).indicator (fun _ => (c j) ^ 2) s) = (c j₀) ^ 2 := by
      have hj₀' : s ∈ J j₀ := hj₀
      rw [Finset.sum_eq_single j₀, Set.indicator_of_mem hj₀']
      · intro j _ hne; exact Set.indicator_of_notMem (s := J j) (f := fun _ => (c j) ^ 2) (fun h' => hne (hun j h'))
      · intro h'; exact (h' (Finset.mem_univ j₀)).elim
    rw [h1, h2]
  have hJ_sub : ∀ j : Fin (N + 1), J j ⊆ Set.Ico 0 t := fun j s hs => by
    refine ⟨le_trans (by positivity) hs.1, lt_of_lt_of_le hs.2 ?_⟩
    have : (j : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.2
    calc ((j : ℝ) + 1) * h ≤ ((N + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right this hh.le
      _ = t := mul_div_cancel₀ t (by positivity)
  have hJsh_sub' : ∀ j : Fin (N + 1), Jsh j ⊆ Set.Ico (-t) t := fun j u hu => by
    have hj2 : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.2.le
    refine ⟨by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) j.1], lt_of_lt_of_le hu.2 ?_⟩
    calc (j : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj2 hh.le
      _ = t := mul_div_cancel₀ t (by positivity)
  have hint_ind : ∀ j : Fin (N + 1),
      IntegrableOn ((J j).indicator (fun _ => (c j) ^ 2)) (Set.Ico 0 t) volume := fun j =>
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ico
  rw [setIntegral_congr_fun measurableSet_Ico hsq_eq,
    integral_finsetSum _ (fun j _ => hint_ind j)]
  have hjensen : ∀ j : Fin (N + 1),
      h * (c j) ^ 2 ≤ ∫ u in Jsh j, (f u) ^ 2 := fun j => by
    have hf2j : IntegrableOn (fun u => (f u) ^ 2) (Jsh j) volume := hf.mono_set (hJsh_sub' j)
    have hfj : IntegrableOn f (Jsh j) volume := hfm.mono_set (hJsh_sub' j)
    have hfinj : volume (Jsh j) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hvolj : volume.real (Jsh j) = h := by
      rw [Measure.real, Real.volume_Ico, show (j : ℝ) * h - ((j : ℝ) - 1) * h = h by ring,
        ENNReal.toReal_ofReal hh.le]
    have hnn : 0 ≤ ∫ u in Jsh j, (f u - c j) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have hexp : (∫ u in Jsh j, (f u - c j) ^ 2) =
        (∫ u in Jsh j, (f u) ^ 2) - h * (c j) ^ 2 := by
      have hfn : ∀ u, (f u - c j) ^ 2 = ((f u) ^ 2 - 2 * c j * f u) + (c j) ^ 2 := fun u => by ring
      simp_rw [hfn]
      have h1 : Integrable (fun u => f u ^ 2 - 2 * c j * f u) (volume.restrict (Jsh j)) :=
        hf2j.sub (hfj.const_mul (2 * c j))
      have h2 : Integrable (fun _ => c j ^ 2) (volume.restrict (Jsh j)) :=
        integrableOn_const (C := c j ^ 2) hfinj
      rw [integral_add h1 h2, integral_sub hf2j (hfj.const_mul (2 * c j)),
        integral_const_mul, setIntegral_const, smul_eq_mul, hvolj]
      have hcj : (∫ u in Jsh j, f u) = h * c j := (mul_inv_cancel_left₀ hh.ne' _).symm
      rw [hcj]; ring
    linarith
  have hlhs : ∀ j : Fin (N + 1),
      (∫ s in Set.Ico 0 t, (J j).indicator (fun _ => (c j) ^ 2) s) = h * (c j) ^ 2 := fun j => by
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hJ_sub j),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
      show ((j : ℝ) + 1) * h - (j : ℝ) * h = h by ring, ENNReal.toReal_ofReal hh.le]
  simp_rw [hlhs]
  calc ∑ j : Fin (N + 1), h * (c j) ^ 2
      ≤ ∑ j : Fin (N + 1), ∫ u in Jsh j, (f u) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hjensen j)
    _ = ∫ u in Set.Ico (-t) t, ∑ j : Fin (N + 1), (Jsh j).indicator (fun v => (f v) ^ 2) u := by
        rw [integral_finsetSum _ (fun j _ => (hf.indicator measurableSet_Ico))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hJsh_sub' j)]
    _ ≤ ∫ u in Set.Ico (-t) t, (f u) ^ 2 := by
        refine setIntegral_mono_on
          (integrable_finsetSum _ (fun j _ => hf.indicator measurableSet_Ico))
          hf measurableSet_Ico (fun u _ => ?_)
        by_cases hex : ∃ j : Fin (N + 1), u ∈ Jsh j
        · rcases hex with ⟨j₀, hj₀⟩
          rw [Finset.sum_eq_single j₀, Set.indicator_of_mem hj₀]
          · intro j _ hne
            refine Set.indicator_of_notMem (f := fun v => (f v) ^ 2) (fun hj => ?_)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have : (j : ℝ) ≤ (j₀ : ℝ) - 1 := by
                have : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
                linarith
              nlinarith [hj.2, hj₀.1]
            · have : (j₀ : ℝ) ≤ (j : ℝ) - 1 := by
                have : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
                linarith
              nlinarith [hj₀.2, hj.1]
          · intro h'; exact (h' (Finset.mem_univ j₀)).elim
        · push Not at hex
          rw [Finset.sum_eq_zero (fun j _ =>
            Set.indicator_of_notMem (f := fun v => (f v) ^ 2) (hex j))]
          exact sq_nonneg _

/-- `L^2([0, t))` convergence of `steklov1D t N g` to `g` as `N → ∞`. -/
lemma steklov1D_L2_tendsto {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B)
    (hg_supp : ∀ x, x ∉ Set.Ico 0 t → g x = 0) :
    Tendsto (fun N : ℕ => ∫ s in Set.Ico 0 t, (steklov1D t N g s - g s) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ_cont, hφ_bdd, hφ_err⟩ :=
    bounded_compact_approx_continuous ht hB hg_meas hg_bdd hg_supp (show 0 < ε / 9 by positivity)
  have huc : UniformContinuousOn φ (Set.Icc (-t) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  let η : ℝ := Real.sqrt (ε / (9 * t))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨ρ, hρ, huc_ρ⟩ := huc η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * t / ρ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hnn : 0 ≤ ∫ s in Set.Ico 0 t, (steklov1D t N g s - g s) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos N))
  have h2h : 2 * h < ρ := by
    have hgt : 2 * t / ρ < ((N + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    rw [div_lt_iff₀ hρ] at hgt
    dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  have hfin2 : volume (Set.Ico (-t) t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hfin0 : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hdiff_int : IntegrableOn (fun u => g u - φ u) (Set.Ico (-t) t) volume :=
    (integrableOn_const (C := 2 * B) hfin2).mono'
      (hg_meas.sub hφ_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hg_bdd u, hφ_bdd u])))
  have hdiff2_int : IntegrableOn (fun u => (g u - φ u) ^ 2) (Set.Ico (-t) t) volume :=
    (integrableOn_const (C := (2 * B) ^ 2) hfin2).mono'
      ((hg_meas.sub hφ_cont.measurable).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have : |g u - φ u| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hg_bdd u, hφ_bdd u])
        exact sq_le_sq.mpr (this.trans (le_abs_self _))))
  have hlin : ∀ s, steklov1D t N g s - steklov1D t N φ s = steklov1D t N (fun u => g u - φ u) s :=
    fun s => by
      unfold steklov1D; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hj
      · have hsub : Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h) ⊆ Set.Ico (-t) t := fun u hu => by
          have hh_le : h ≤ t := div_le_self ht.le (by exact_mod_cast Nat.succ_pos N)
          have hj2 : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.2.le
          refine ⟨by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) j.1], lt_of_lt_of_le hu.2 ?_⟩
          calc (j : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj2 hh.le
            _ = t := mul_div_cancel₀ t (by positivity)
        have hgj : IntegrableOn g (Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)) volume :=
          IntegrableOn.mono_set ((integrableOn_const (C := B) hfin2).mono'
            hg_meas.aestronglyMeasurable
            (Eventually.of_forall (fun u => (Real.norm_eq_abs _).trans_le (hg_bdd u)))) hsub
        have hφj : IntegrableOn φ (Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)) volume :=
          ((hφ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
        rw [← mul_sub, integral_sub hgj hφj]
      · simp
  have hφ_pw : ∀ s ∈ Set.Ico 0 t, |steklov1D t N φ s - φ s| ≤ η := fun s hs => by
    obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht N hs
    have hval : steklov1D t N φ s =
        h⁻¹ * ∫ u in Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h), φ u := by
      unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
      · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
      · intro h'; exact (h' (Finset.mem_univ j₀)).elim
    let Jsh := Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h)
    have hvol : volume.real Jsh = h := by
      rw [Measure.real, Real.volume_Ico, show (j₀ : ℝ) * h - ((j₀ : ℝ) - 1) * h = h by ring,
        ENNReal.toReal_ofReal hh.le]
    have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hrewrite : h⁻¹ * (∫ u in Jsh, φ u) - φ s = h⁻¹ * ∫ u in Jsh, (φ u - φ s) := by
      rw [integral_sub (f := φ) (g := fun _ => φ s) ((hφ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self) (integrableOn_const (C := φ s) hfinJ),
        setIntegral_const, smul_eq_mul, hvol, mul_sub, inv_mul_cancel_left₀ hh.ne']
    rw [hval, hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hle : |∫ u in Jsh, (φ u - φ s)| ≤ ∫ u in Jsh, |φ u - φ s| :=
      Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    have hle2 : (∫ u in Jsh, |φ u - φ s|) ≤ ∫ _u in Jsh, η := by
      refine setIntegral_mono_on (((continuous_abs.comp (hφ_cont.sub continuous_const)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
        (integrableOn_const hfinJ) measurableSet_Ico (fun u hu => le_of_lt ?_)
      have hh_le : h ≤ t := div_le_self ht.le (by exact_mod_cast Nat.succ_pos N)
      have hu_mem : u ∈ Set.Icc (-t) t :=
        ⟨by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) j₀.1], by linarith [hu.2, hj₀.1, hs.2]⟩
      have hs_mem : s ∈ Set.Icc (-t) t := ⟨by linarith [hs.1], hs.2.le⟩
      exact huc_ρ u hu_mem s hs_mem (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, hj₀.1, hj₀.2])
    rw [setIntegral_const, smul_eq_mul, hvol] at hle2
    calc h⁻¹ * |∫ u in Jsh, (φ u - φ s)| ≤ h⁻¹ * (h * η) :=
          mul_le_mul_of_nonneg_left (hle.trans hle2) (inv_nonneg.mpr hh.le)
      _ = η := inv_mul_cancel_left₀ hh.ne' η
  have hstek_meas : ∀ f : ℝ → ℝ, Measurable (steklov1D t N f) := fun f =>
    Finset.measurable_sum Finset.univ (fun j _ => measurable_const.ite
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)) measurable_const)
  have hstek_bdd : ∀ (f : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ u, |f u| ≤ M) →
      ∀ s ∈ Set.Ico 0 t, |steklov1D t N f s| ≤ M := fun f M hM hf s hs => by
    obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht N hs
    have hval : steklov1D t N f s =
        h⁻¹ * ∫ u in Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h), f u := by
      unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
      · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
      · intro h'; exact (h' (Finset.mem_univ j₀)).elim
    rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    let Jsh := Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h)
    have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hle : |∫ u in Jsh, f u| ≤ h * M := by
      calc |∫ u in Jsh, f u| ≤ ∫ u in Jsh, ‖f u‖ := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ _u in Jsh, M := by
            by_cases hfi : IntegrableOn (fun u => ‖f u‖) Jsh volume
            · exact setIntegral_mono_on hfi (integrableOn_const hfinJ) measurableSet_Ico
                (fun u _ => (Real.norm_eq_abs _).trans_le (hf u))
            · rw [integral_undef hfi, setIntegral_const, smul_eq_mul]; positivity
        _ = h * M := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
              show (j₀ : ℝ) * h - ((j₀ : ℝ) - 1) * h = h by ring, ENNReal.toReal_ofReal hh.le]
    calc h⁻¹ * |∫ u in Jsh, f u| ≤ h⁻¹ * (h * M) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)
      _ = M := inv_mul_cancel_left₀ hh.ne' M
  have hint_sq : ∀ (f : ℝ → ℝ) (M : ℝ), 0 ≤ M → Measurable f →
      (∀ s ∈ Set.Ico 0 t, |f s| ≤ M) → IntegrableOn (fun s => (f s) ^ 2) (Set.Ico 0 t) volume :=
    fun f M _ hfm hfb =>
      (integrableOn_const (C := M ^ 2) hfin0).mono' (hfm.pow_const 2).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall (fun s hs => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.mpr ((hfb s hs).trans (le_abs_self M)))))
  have hiA := hint_sq _ (2 * B) (by positivity) (hstek_meas (fun u => g u - φ u))
    (hstek_bdd _ (2 * B) (by positivity)
      (fun u => (abs_sub _ _).trans (by linarith [hg_bdd u, hφ_bdd u])))
  have hiB := hint_sq _ η hη.le ((hstek_meas φ).sub hφ_cont.measurable) hφ_pw
  have hiC := hint_sq _ (2 * B) (by positivity) (hφ_cont.measurable.sub hg_meas)
    (fun s _ => (abs_sub _ _).trans (by linarith [hg_bdd s, hφ_bdd s]))
  have hiTot := hint_sq _ (2 * B) (by positivity) ((hstek_meas g).sub hg_meas)
    (fun s hs => (abs_sub _ _).trans (by linarith [hstek_bdd g B hB hg_bdd s hs, hg_bdd s]))
  have h3sq : ∀ s ∈ Set.Ico 0 t, (steklov1D t N g s - g s) ^ 2 ≤
      3 * (steklov1D t N (fun u => g u - φ u) s) ^ 2 +
      3 * (steklov1D t N φ s - φ s) ^ 2 + 3 * (φ s - g s) ^ 2 := fun s _ => by
    have hdec : steklov1D t N g s - g s =
        steklov1D t N (fun u => g u - φ u) s + (steklov1D t N φ s - φ s) + (φ s - g s) := by
      rw [← hlin s]; ring
    rw [hdec]
    nlinarith [sq_nonneg (steklov1D t N (fun u => g u - φ u) s - (steklov1D t N φ s - φ s)),
      sq_nonneg (steklov1D t N (fun u => g u - φ u) s - (φ s - g s)),
      sq_nonneg ((steklov1D t N φ s - φ s) - (φ s - g s))]
  have hA_le : (∫ s in Set.Ico 0 t, (steklov1D t N (fun u => g u - φ u) s) ^ 2) < ε / 9 :=
    lt_of_le_of_lt (steklov1D_L2_contraction ht N hdiff2_int hdiff_int) hφ_err
  have hB_le : (∫ s in Set.Ico 0 t, (steklov1D t N φ s - φ s) ^ 2) ≤ ε / 9 := by
    refine (setIntegral_mono_on hiB (integrableOn_const (C := η ^ 2) hfin0) measurableSet_Ico
      (fun s hs => sq_le_sq.mpr ((hφ_pw s hs).trans (le_abs_self η)))).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal ht.le]
    dsimp only [η]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hC_le : (∫ s in Set.Ico 0 t, (φ s - g s) ^ 2) < ε / 9 := by
    have hsub_eq : (∫ s in Set.Ico 0 t, (φ s - g s) ^ 2) = ∫ s in Set.Ico 0 t, (g s - φ s) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ico (fun s _ => by ring)
    rw [hsub_eq]
    exact lt_of_le_of_lt (setIntegral_mono_set hdiff2_int
      (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall (fun s (hs : s ∈ Set.Ico 0 t) =>
        (⟨by linarith [hs.1], hs.2⟩ : s ∈ Set.Ico (-t) t)))) hφ_err
  calc ∫ s in Set.Ico 0 t, (steklov1D t N g s - g s) ^ 2
      ≤ ∫ s in Set.Ico 0 t, (3 * (steklov1D t N (fun u => g u - φ u) s) ^ 2 +
          3 * (steklov1D t N φ s - φ s) ^ 2 + 3 * (φ s - g s) ^ 2) :=
        setIntegral_mono_on hiTot
          (by exact ((hiA.const_mul 3).add (hiB.const_mul 3)).add (hiC.const_mul 3))
          measurableSet_Ico h3sq
    _ = 3 * (∫ s in Set.Ico 0 t, (steklov1D t N (fun u => g u - φ u) s) ^ 2) +
        3 * (∫ s in Set.Ico 0 t, (steklov1D t N φ s - φ s) ^ 2) +
        3 * (∫ s in Set.Ico 0 t, (φ s - g s) ^ 2) := by
        rw [integral_add (f := fun s => 3 * (steklov1D t N (fun u => g u - φ u) s) ^ 2 + 3 * (steklov1D t N φ s - φ s) ^ 2)
            (g := fun s => 3 * (φ s - g s) ^ 2) ((hiA.const_mul 3).add (hiB.const_mul 3)) (hiC.const_mul 3),
          integral_add (f := fun s => 3 * (steklov1D t N (fun u => g u - φ u) s) ^ 2)
            (g := fun s => 3 * (steklov1D t N φ s - φ s) ^ 2) (hiA.const_mul 3) (hiB.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ < 3 * (ε / 9) + 3 * (ε / 9) + 3 * (ε / 9) := by linarith
    _ = ε := by ring

/-! ### Part 2: Sub-σ-algebra independence factorization & Gaussian increment moments -/

/-- If `Y : Ω → β` is independent of a sub-σ-algebra `m₀ ≤ mΩ`, then for every bounded
`m₀`-measurable `f : Ω → ℝ` and every `@Measure.map Ω β mΩ _ Y P`-integrable `g : β → ℝ`,
`∫ ω, f ω * g (Y ω) ∂P = (∫ ω, f ω ∂P) * (∫ z, g z ∂(@Measure.map Ω β mΩ _ Y P))`. -/
lemma indep_integral_mul_real {Ω : Type u} {β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {Y : Ω → β} (hY : @Measurable Ω β mΩ inferInstance Y)
    (hind : ∀ A, @MeasurableSet Ω m₀ A → ∀ E, MeasurableSet E →
      P (A ∩ Y ⁻¹' E) = P A * P (Y ⁻¹' E))
    {f : Ω → ℝ} (hf_meas : @Measurable Ω ℝ m₀ inferInstance f) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hf_bdd : ∀ ω, |f ω| ≤ Mf)
    {g : β → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g (@Measure.map Ω β mΩ _ Y P)) :
    Integrable (fun ω => f ω * g (Y ω)) P ∧
      (∫ ω, f ω * g (Y ω) ∂P) = (∫ ω, f ω ∂P) * (∫ z, g z ∂(@Measure.map Ω β mΩ _ Y P)) := by
  -- Step 1: nonneg case via lintegral!
  have hlint : ∀ (u : Ω → ENNReal) (v : β → ENNReal),
      @Measurable Ω ENNReal m₀ inferInstance u → Measurable v →
      (∫⁻ ω, u ω * v (Y ω) ∂P) = (∫⁻ ω, u ω ∂P) * (∫⁻ z, v z ∂(@Measure.map Ω β mΩ _ Y P)) := by
    intro u v hu hv
    -- First for simple u and arbitrary measurable v (by fixing indicator A ∈ m₀):
    have hind_v : ∀ (A : Set Ω), @MeasurableSet Ω m₀ A →
        (∫⁻ ω, A.indicator (fun _ => (1 : ENNReal)) ω * v (Y ω) ∂P) =
          P A * (∫⁻ z, v z ∂(@Measure.map Ω β mΩ _ Y P)) := fun A hA => by
      let μY : Measure β := @Measure.map Ω β mΩ _ Y P
      have hYm : @Measurable Ω β mΩ _ Y := hY
      have hAm : @MeasurableSet Ω mΩ A := hm₀ A hA
      have hind_AE : ∀ E : Set β, MeasurableSet E →
          (@lintegral Ω mΩ (P.restrict A) ((Y ⁻¹' E).indicator (fun _ => (1 : ENNReal)))) =
            P A * μY E := fun E hE => by
        rw [@lintegral_indicator Ω mΩ (P.restrict A) _ (hYm hE), lintegral_const, one_mul,
          Measure.restrict_apply_univ, @Measure.restrict_apply Ω mΩ P A _ (hYm hE), Set.inter_comm,
          hind A hA E hE, @Measure.map_apply Ω β mΩ _ P Y hYm E hE]
      -- Approximate v by `SimpleFunc.eapprox v n`
      have hsf_v : ∀ s : SimpleFunc β ENNReal,
          (∫⁻ ω in A, s (Y ω) ∂P) = P A * (∫⁻ z, s z ∂μY) := fun s => by
        refine SimpleFunc.induction (motive := fun s =>
          (∫⁻ ω in A, s (Y ω) ∂P) = P A * (∫⁻ z, s z ∂μY)) ?_ ?_ s
        · intro c E hE
          have hfn1 : ∀ ω, (SimpleFunc.piecewise E hE (SimpleFunc.const β c) 0) (Y ω) =
              c * (Y ⁻¹' E).indicator (fun _ => (1 : ENNReal)) ω := fun ω => by
            by_cases h : Y ω ∈ E <;> simp [h]
          have hfn2 : ∀ z, (SimpleFunc.piecewise E hE (SimpleFunc.const β c) 0) z =
              E.indicator (fun _ => c) z := fun z => by
            by_cases h : z ∈ E
            · rw [SimpleFunc.piecewise_apply, if_pos h, Set.indicator_of_mem h]; rfl
            · rw [SimpleFunc.piecewise_apply, if_neg h, Set.indicator_of_notMem h]; rfl
          simp only [SimpleFunc.const_zero]; rw [lintegral_congr hfn1, lintegral_congr hfn2]
          have hIndE : @Measurable Ω ENNReal mΩ _ ((Y ⁻¹' E).indicator (fun _ => (1 : ENNReal))) := by
            let _ : MeasurableSpace Ω := mΩ; exact measurable_const.indicator (hYm hE)
          rw [lintegral_const_mul (μ := P.restrict A) c hIndE,
            hind_AE E hE, lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
          ac_rfl
        · intro s₁ s₂ _ h₁ h₂
          simp only [SimpleFunc.coe_add, Pi.add_apply]
          rw [lintegral_add_left (μ := P.restrict A) (f := fun ω => s₁ (Y ω)) (s₁.measurable.comp hYm),
            lintegral_add_left s₁.measurable, mul_add, h₁, h₂]
      have hsup : ∀ ω, (⨆ n, SimpleFunc.eapprox v n (Y ω)) = v (Y ω) :=
        fun ω => SimpleFunc.iSup_eapprox_apply hv (Y ω)
      have hlhs : (∫⁻ ω, A.indicator (fun _ => (1 : ENNReal)) ω * v (Y ω) ∂P) =
          ∫⁻ ω in A, v (Y ω) ∂P := by
        rw [← lintegral_indicator (hm₀ A hA)]
        congr 1; ext ω; by_cases h : ω ∈ A <;> simp [h]
      rw [hlhs]
      conv_lhs => enter [2, ω]; rw [← hsup ω]
      exact (lintegral_iSup (μ := P.restrict A)
          (f := fun n ω => (SimpleFunc.eapprox v n) (Y ω))
          (fun n => (SimpleFunc.eapprox v n).measurable.comp hYm)
          (fun _ _ hmn ω => SimpleFunc.monotone_eapprox v hmn (Y ω))).trans (by
        simp_rw [hsf_v, ← ENNReal.mul_iSup]; congr 1
        rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox v n).measurable)
            (fun _ _ hmn => SimpleFunc.monotone_eapprox v hmn)]
        congr 1; ext z; exact SimpleFunc.iSup_eapprox_apply hv z)
    -- Now approximate `u` by `SimpleFunc.eapprox u n` in `m₀`!
    have hsf_u : ∀ s : @SimpleFunc Ω m₀ ENNReal,
        (∫⁻ ω, s.toFun ω * v (Y ω) ∂P) =
          (∫⁻ ω, s.toFun ω ∂P) * (∫⁻ z, v z ∂(@Measure.map Ω β mΩ _ Y P)) := fun s => by
      refine @SimpleFunc.induction Ω ENNReal m₀ _ (fun s =>
        (∫⁻ ω, s.toFun ω * v (Y ω) ∂P) =
          (∫⁻ ω, s.toFun ω ∂P) * (∫⁻ z, v z ∂(@Measure.map Ω β mΩ _ Y P))) ?_ ?_ s
      · intro c A hA
        classical
        let _ : MeasurableSpace Ω := m₀
        have hfn : ∀ ω, (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c) 0).toFun ω =
            c * A.indicator (fun _ => (1 : ENNReal)) ω := fun ω => by
          change (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c) 0) ω = _
          by_cases h : ω ∈ A
          · rw [SimpleFunc.piecewise_apply, if_pos h, Set.indicator_of_mem h, mul_one]; rfl
          · rw [SimpleFunc.piecewise_apply, if_neg h, Set.indicator_of_notMem h, mul_zero]; rfl
        simp only [SimpleFunc.const_zero]
        rw [lintegral_congr (fun ω => by rw [hfn ω, mul_assoc]), lintegral_congr hfn]
        have hA' : @MeasurableSet Ω mΩ A := hm₀ A hA
        have hInd : @Measurable Ω ENNReal mΩ _ (A.indicator (fun _ => (1 : ENNReal))) := by
          let _ : MeasurableSpace Ω := mΩ; exact measurable_const.indicator hA'
        rw [lintegral_const_mul (μ := P) (f := fun ω => A.indicator (fun _ => (1 : ENNReal)) ω * v (Y ω)) c (hInd.mul (hv.comp hY)),
          lintegral_const_mul (μ := P) (f := A.indicator (fun _ => (1 : ENNReal))) c hInd,
          hind_v A hA, lintegral_indicator (μ := P) hA', lintegral_const,
          Measure.restrict_apply_univ, one_mul, mul_assoc]
      · intro s₁ s₂ _ h₁ h₂
        have hs1m : @Measurable Ω ENNReal mΩ _ s₁.toFun :=
          (@SimpleFunc.measurable Ω ENNReal m₀ _ s₁).mono hm₀ le_rfl
        have hadd : ∀ ω, (s₁ + s₂).toFun ω = s₁.toFun ω + s₂.toFun ω := fun _ => rfl
        simp_rw [hadd, add_mul]
        rw [lintegral_add_left (μ := P) (f := fun ω => s₁.toFun ω * v (Y ω)) (hs1m.mul (hv.comp hY)),
          lintegral_add_left (μ := P) (f := s₁.toFun) hs1m, add_mul, h₁, h₂]
    let ea : ℕ → @SimpleFunc Ω m₀ ENNReal :=
      by let _ : MeasurableSpace Ω := m₀; exact fun n => SimpleFunc.eapprox u n
    have hsup_u : ∀ ω, (⨆ n, (ea n).toFun ω) = u ω := fun ω => by
      let _ : MeasurableSpace Ω := m₀; exact SimpleFunc.iSup_eapprox_apply hu ω
    have heam : ∀ n, @Measurable Ω ENNReal mΩ _ (ea n).toFun :=
      fun n => (@SimpleFunc.measurable Ω ENNReal m₀ _ (ea n)).mono hm₀ le_rfl
    have heamono : Monotone (fun n ω => (ea n).toFun ω) := fun _ _ hij ω => by
      let _ : MeasurableSpace Ω := m₀; exact SimpleFunc.monotone_eapprox u hij ω
    conv_lhs => enter [2, ω]; rw [← hsup_u ω, ENNReal.iSup_mul]
    rw [lintegral_iSup (μ := P) (f := fun n ω => (ea n).toFun ω * v (Y ω))
        (fun n => (heam n).mul (hv.comp hY))
        (fun _ _ hmn ω => mul_le_mul_left (heamono hmn ω) _)]
    simp_rw [hsf_u, ← ENNReal.iSup_mul]
    congr 1
    rw [← lintegral_iSup (μ := P) heam heamono]
    congr 1; ext ω; exact hsup_u ω
  -- Step 2: deduce real Bochner factorization by splitting `f = f⁺ - f⁻` and `g = g⁺ - g⁻`!
  have hnn : ∀ (u : Ω → ℝ) (v : β → ℝ),
      (∀ ω, 0 ≤ u ω) → (∀ ω, u ω ≤ Mf) → @Measurable Ω ℝ m₀ inferInstance u →
      (∀ z, 0 ≤ v z) → Measurable v → Integrable v (@Measure.map Ω β mΩ _ Y P) →
      Integrable (fun ω => u ω * v (Y ω)) P ∧
        (∫ ω, u ω * v (Y ω) ∂P) = (∫ ω, u ω ∂P) * (∫ z, v z ∂(@Measure.map Ω β mΩ _ Y P)) := by
    intro u v hu0 hub hum hv0 hvm hvi
    have hum' : @Measurable Ω ℝ mΩ inferInstance u := hum.mono hm₀ le_rfl
    have hgv : Integrable (fun ω => v (Y ω)) P :=
      (integrable_map_measure (μ := P) (f := Y) hvi.aestronglyMeasurable (@Measurable.aemeasurable Ω β mΩ _ Y P hY)).mp hvi
    have hint : Integrable (fun ω => u ω * v (Y ω)) P :=
      (hgv.const_mul Mf).mono' (hum'.mul (hvm.comp hY)).aestronglyMeasurable
        (Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu0 ω) (hv0 (Y ω)))]
          exact mul_le_mul_of_nonneg_right (hub ω) (hv0 (Y ω))))
    refine ⟨hint, ?_⟩
    have hl := hlint (fun ω => ENNReal.ofReal (u ω)) (fun z => ENNReal.ofReal (v z))
      (by let _ : MeasurableSpace Ω := m₀; exact ENNReal.measurable_ofReal.comp hum) (ENNReal.measurable_ofReal.comp hvm)
    have hmul_of : ∀ ω, ENNReal.ofReal (u ω) * ENNReal.ofReal (v (Y ω)) =
        ENNReal.ofReal (u ω * v (Y ω)) :=
      fun ω => (ENNReal.ofReal_mul (hu0 ω)).symm
    simp_rw [hmul_of] at hl
    have hu_int : Integrable u P :=
      (integrable_const Mf).mono' hum'.aestronglyMeasurable
        (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hu0 ω)]; exact hub ω))
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω =>
          mul_nonneg (hu0 ω) (hv0 (Y ω)))) hint.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hu_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hv0) hvi.aestronglyMeasurable,
      hl, ENNReal.toReal_mul]
  let fp : Ω → ℝ := fun ω => max (f ω) 0
  let fm : Ω → ℝ := fun ω => max (-f ω) 0
  let gp : β → ℝ := fun z => max (g z) 0
  let gm : β → ℝ := fun z => max (-g z) 0
  have hfp : @Measurable Ω ℝ m₀ inferInstance fp := by
    let _ : MeasurableSpace Ω := m₀; exact hf_meas.max measurable_const
  have hfm : @Measurable Ω ℝ m₀ inferInstance fm := by
    let _ : MeasurableSpace Ω := m₀; exact hf_meas.neg.max measurable_const
  have hgp : Measurable gp := hg_meas.max measurable_const
  have hgm : Measurable gm := hg_meas.neg.max measurable_const
  have hgpi : Integrable gp (@Measure.map Ω β mΩ _ Y P) := hg_int.pos_part
  have hgmi : Integrable gm (@Measure.map Ω β mΩ _ Y P) := hg_int.neg_part
  have hfpi : Integrable fp P :=
    (integrable_const Mf).mono' (@Measurable.mono Ω ℝ m₀ mΩ _ _ fp hfp hm₀ le_rfl).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hf_bdd ω)) hMf))
  have hfmi : Integrable fm P :=
    (integrable_const Mf).mono' (@Measurable.mono Ω ℝ m₀ mΩ _ _ fm hfm hm₀ le_rfl).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (hf_bdd ω)) hMf))
  obtain ⟨hi1, he1⟩ := hnn fp gp (fun _ => le_max_right _ _)
    (fun ω => max_le ((le_abs_self _).trans (hf_bdd ω)) hMf) hfp
    (fun _ => le_max_right _ _) hgp hgpi
  obtain ⟨hi2, he2⟩ := hnn fp gm (fun _ => le_max_right _ _)
    (fun ω => max_le ((le_abs_self _).trans (hf_bdd ω)) hMf) hfp
    (fun _ => le_max_right _ _) hgm hgmi
  obtain ⟨hi3, he3⟩ := hnn fm gp (fun _ => le_max_right _ _)
    (fun ω => max_le ((neg_le_abs _).trans (hf_bdd ω)) hMf) hfm
    (fun _ => le_max_right _ _) hgp hgpi
  obtain ⟨hi4, he4⟩ := hnn fm gm (fun _ => le_max_right _ _)
    (fun ω => max_le ((neg_le_abs _).trans (hf_bdd ω)) hMf) hfm
    (fun _ => le_max_right _ _) hgm hgmi
  have hfeq : ∀ ω, f ω = fp ω - fm ω := fun ω => (max_zero_sub_max_neg_zero_eq_self (f ω)).symm
  have hgeq : ∀ z, g z = gp z - gm z := fun z => (max_zero_sub_max_neg_zero_eq_self (g z)).symm
  have hprod : (fun ω => f ω * g (Y ω)) =
      (fun ω => (fp ω * gp (Y ω) - fp ω * gm (Y ω)) - (fm ω * gp (Y ω) - fm ω * gm (Y ω))) := by
    ext ω; conv_lhs => rw [hfeq ω, hgeq (Y ω)]
    ring
  refine ⟨hprod ▸ ((hi1.sub hi2).sub (hi3.sub hi4)), ?_⟩
  rw [hprod, integral_sub (f := fun ω => fp ω * gp (Y ω) - fp ω * gm (Y ω))
      (g := fun ω => fm ω * gp (Y ω) - fm ω * gm (Y ω)) (hi1.sub hi2) (hi3.sub hi4),
    integral_sub (f := fun ω => fp ω * gp (Y ω)) (g := fun ω => fp ω * gm (Y ω)) hi1 hi2,
    integral_sub (f := fun ω => fm ω * gp (Y ω)) (g := fun ω => fm ω * gm (Y ω)) hi3 hi4,
    he1, he2, he3, he4]
  have hif : (∫ ω, f ω ∂P) = (∫ ω, fp ω ∂P) - (∫ ω, fm ω ∂P) := by
    conv_lhs => enter [2, ω]; rw [hfeq ω]
    exact integral_sub hfpi hfmi
  have hig : (∫ z, g z ∂(@Measure.map Ω β mΩ _ Y P)) = (∫ z, gp z ∂(@Measure.map Ω β mΩ _ Y P)) - (∫ z, gm z ∂(@Measure.map Ω β mΩ _ Y P)) := by
    conv_lhs => enter [2, z]; rw [hgeq z]
    exact integral_sub hgpi hgmi
  rw [hif, hig]; ring

/-- Conditional characteristic function factorization for `Z` (`m₀`-measurable) and `M` (`m₀`-measurable
bounded matrix) plus an independent standard Gaussian increment `ΔB ~ N(0, v I_m)`. -/
lemma indep_gaussian_charFun_step {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {S : Ω → EucB d} (hS : @Measurable Ω (EucB d) m₀ inferInstance S)
    {Φ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hΦ : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) m₀ MeasurableSpace.pi Φ)
    {ΔB : Ω → EucB m} (hΔB : @Measurable Ω (EucB m) mΩ inferInstance ΔB)
    (hind : ∀ A, @MeasurableSet Ω m₀ A → ∀ E, MeasurableSet E →
      P (A ∩ ΔB ⁻¹' E) = P A * P (ΔB ⁻¹' E))
    {v : ℝ} (hv : 0 < v)
    (hgauss : ∀ η : EucB m, ∫ z : EucB m, Complex.exp (↑(inner ℝ z η) * Complex.I) ∂(@Measure.map Ω (EucB m) mΩ _ ΔB P) =
      Complex.exp (-(v / 2 : ℂ) * ↑(‖η‖ ^ 2)))
    (hstep_const : ∀ (M : Matrix (Fin d) (Fin m) ℝ) (ξ : EucB d),
      ∫ ω, Complex.exp (↑(inner ℝ (WithLp.toLp 2 (M.mulVec (ΔB ω).ofLp)) ξ) * Complex.I) ∂P =
        Complex.exp (-(v / 2 : ℂ) * ↑(‖WithLp.toLp 2 (M.transpose.mulVec ξ.ofLp)‖ ^ 2)))
    {g : Ω → ℝ} (hg : @Measurable Ω ℝ m₀ inferInstance g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hΦ_bdd : ∃ K : ℝ, ∀ ω, ∀ i j, |Φ ω i j| ≤ K)
    (ξ : EucB d) :
    (∫ ω, Complex.exp (↑(inner ℝ (S ω + WithLp.toLp 2 ((Φ ω).mulVec (ΔB ω).ofLp)) ξ) *
        Complex.I) * Complex.exp (-(g ω : ℂ)) ∂P) =
      ∫ ω, Complex.exp (↑(inner ℝ (S ω) ξ) * Complex.I) *
        Complex.exp (-((g ω + (v / 2) *
          ‖WithLp.toLp 2 ((Φ ω).transpose.mulVec ξ.ofLp)‖ ^ 2 : ℝ) : ℂ)) ∂P := by
  have _ := hgauss
  -- Approximate the bounded `m₀`-measurable `Φ` uniformly by `m₀`-simple functions `Φ_N`
  -- taking finitely many matrix values! On each level set `{Φ_N = M}`, factor directly by
  -- `indep_integral_mul_real`, then pass `N → ∞` by dominated convergence (norm ≤ 1)!
  obtain ⟨K0, hK0⟩ := hΦ_bdd
  let K : ℝ := max K0 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΦK : ∀ ω i j, |Φ ω i j| ≤ K := fun ω i j => (hK0 ω i j).trans (le_max_left _ _)
  -- Quantize each entry `Φ ω i j ∈ [-K, K]` into `N + 1` bins of width `2K / (N + 1)`
  let q1 : ℕ → ℝ → Fin (0 + 1) := fun _ _ => 0
  let _ := q1
  let bin : ∀ (N : ℕ), ℝ → Fin (N + 1) := fun N r =>
    ⟨min N ⌊(r + K) / (2 * K / ((N + 1 : ℕ) : ℝ))⌋₊,
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  let val1 : ∀ (N : ℕ), Fin (N + 1) → ℝ := fun N b =>
    -K + (b : ℝ) * (2 * K / ((N + 1 : ℕ) : ℝ))
  have hbin_meas : ∀ N, Measurable (bin N) := fun N => by
    -- `bin N` is measurable since each singleton preimage is measurable
    refine measurable_to_countable' (fun b => ?_)
    let st := 2 * K / ((N + 1 : ℕ) : ℝ)
    have hst : 0 < st := by positivity
    have hfl_id : Measurable (fun x : ℝ => ⌊x⌋₊) := measurable_to_countable' (fun n => by
      by_cases hn : n = 0
      · subst hn
        have : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {0} = Set.Iio (1 : ℝ) := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
          exact ⟨fun h => by by_contra h1; rw [not_lt] at h1; have := Nat.one_le_floor_iff x |>.mpr h1; omega,
            fun h => by rcases lt_or_ge x 0 with hx | hx; exact Nat.floor_of_nonpos hx.le; exact (Nat.floor_lt hx).mpr (by simpa using h) |> Nat.lt_one_iff.mp⟩
        exact this ▸ measurableSet_Iio
      · have : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
          refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
          · have hx : 0 ≤ x := by by_contra h0; rw [not_le] at h0; exact hn (h ▸ Nat.floor_of_nonpos h0.le)
            exact ⟨h ▸ Nat.floor_le hx, h ▸ Nat.lt_floor_add_one x⟩
          · have hx : 0 ≤ x := (Nat.cast_nonneg n).trans h1
            have ha := Nat.le_floor h1
            have hb : ⌊x⌋₊ < n + 1 := (Nat.floor_lt hx).mpr (by exact_mod_cast h2)
            omega
        exact this ▸ measurableSet_Ico)
    have hfl : Measurable (fun r : ℝ => ⌊(r + K) / st⌋₊) :=
      hfl_id.comp ((measurable_id.add_const K).div_const st)
    have hmn : Measurable (fun n : ℕ => (⟨min N n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ :
        Fin (N + 1))) := measurable_from_nat
    exact (hmn.comp hfl) (measurableSet_singleton b)
  have hbin_err : ∀ (N : ℕ) {r : ℝ}, |r| ≤ K →
      |r - val1 N (bin N r)| ≤ 2 * K / ((N + 1 : ℕ) : ℝ) := fun N {r} hr => by
    have hrb := abs_le.mp hr
    let st := 2 * K / ((N + 1 : ℕ) : ℝ)
    have hst : 0 < st := by positivity
    dsimp only [val1, bin]
    rcases le_total N ⌊(r + K) / st⌋₊ with h | h
    · rw [min_eq_left h]
      have h1 : (N : ℝ) ≤ (r + K) / st :=
        (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg (by linarith) hst.le))
      rw [le_div_iff₀ hst] at h1
      have h2 : -K + (N : ℝ) * st + st = K := by
        dsimp [st]
        calc -K + (N : ℝ) * (2 * K / ((N + 1 : ℕ) : ℝ)) + 2 * K / ((N + 1 : ℕ) : ℝ)
            = -K + ((N : ℝ) + 1) * (2 * K / ((N + 1 : ℕ) : ℝ)) := by ring
          _ = K := by push_cast; field_simp; ring
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      have h1 : (⌊(r + K) / st⌋₊ : ℝ) * st ≤ r + K :=
        (le_div_iff₀ hst).mp (Nat.floor_le (div_nonneg (by linarith) hst.le))
      have h2 : r + K < ((⌊(r + K) / st⌋₊ : ℝ) + 1) * st :=
        (div_lt_iff₀ hst).mp (Nat.lt_floor_add_one ((r + K) / st))
      rw [abs_of_nonneg (by linarith)]
      linarith
  let code : ∀ N, Ω → Matrix (Fin d) (Fin m) (Fin (N + 1)) :=
    fun N ω i j => bin N (Φ ω i j)
  let decode : ∀ N, Matrix (Fin d) (Fin m) (Fin (N + 1)) → Matrix (Fin d) (Fin m) ℝ :=
    fun N Q i j => val1 N (Q i j)
  have hcode_set : ∀ N (Q : Matrix (Fin d) (Fin m) (Fin (N + 1))),
      @MeasurableSet Ω m₀ { ω | code N ω = Q } := fun N Q => by
    let _ : MeasurableSpace Ω := m₀
    have heq : { ω | code N ω = Q } =
        ⋂ i : Fin d, ⋂ j : Fin m, (fun ω => bin N (Φ ω i j)) ⁻¹' {Q i j} := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, code]
      exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext (fun i => funext (h i))⟩
    rw [heq]
    refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
    exact ((hbin_meas N).comp (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hΦ))
      (measurableSet_singleton _)
  -- Helper: complex factorization `∫ U * V(ΔB) = (∫ U) * (∫ V(ΔB))` for bounded m₀-meas U and bdd V
  have hind_cplx : ∀ (U : Ω → ℂ) (V : EucB m → ℂ),
      @Measurable Ω ℂ m₀ inferInstance U → (∀ ω, ‖U ω‖ ≤ 1) →
      Measurable V → (∀ z, ‖V z‖ ≤ 1) →
      (∫ ω, U ω * V (ΔB ω) ∂P) = (∫ ω, U ω ∂P) * (∫ ω, V (ΔB ω) ∂P) := by
    intro U V hU hUb hV hVb
    have : IsProbabilityMeasure (@Measure.map Ω (EucB m) mΩ _ ΔB P) := @Measure.isProbabilityMeasure_map Ω (EucB m) mΩ _ P _ ΔB (@Measurable.aemeasurable Ω (EucB m) mΩ _ ΔB P hΔB)
    have hUre : @Measurable Ω ℝ m₀ inferInstance (fun ω => (U ω).re) := by
      let _ : MeasurableSpace Ω := m₀; exact Complex.continuous_re.measurable.comp hU
    have hUim : @Measurable Ω ℝ m₀ inferInstance (fun ω => (U ω).im) := by
      let _ : MeasurableSpace Ω := m₀; exact Complex.continuous_im.measurable.comp hU
    have hVre : Integrable (fun z => (V z).re) (@Measure.map Ω (EucB m) mΩ _ ΔB P) :=
      (integrable_const (1 : ℝ)).mono' (Complex.continuous_re.measurable.comp hV).aestronglyMeasurable
        (Eventually.of_forall (fun z => (Real.norm_eq_abs _).trans_le
          ((Complex.abs_re_le_norm _).trans (hVb z))))
    have hVim : Integrable (fun z => (V z).im) (@Measure.map Ω (EucB m) mΩ _ ΔB P) :=
      (integrable_const (1 : ℝ)).mono' (Complex.continuous_im.measurable.comp hV).aestronglyMeasurable
        (Eventually.of_forall (fun z => (Real.norm_eq_abs _).trans_le
          ((Complex.abs_im_le_norm _).trans (hVb z))))
    obtain ⟨h1i, h1⟩ := indep_integral_mul_real (mΩ := mΩ) P hm₀ hΔB hind hUre (Mf := 1) zero_le_one
      (fun ω => (Complex.abs_re_le_norm _).trans (hUb ω))
      (Complex.continuous_re.measurable.comp hV) hVre
    obtain ⟨h2i, h2⟩ := indep_integral_mul_real (mΩ := mΩ) P hm₀ hΔB hind hUim (Mf := 1) zero_le_one
      (fun ω => (Complex.abs_im_le_norm _).trans (hUb ω))
      (Complex.continuous_im.measurable.comp hV) hVim
    obtain ⟨h3i, h3⟩ := indep_integral_mul_real (mΩ := mΩ) P hm₀ hΔB hind hUre (Mf := 1) zero_le_one
      (fun ω => (Complex.abs_re_le_norm _).trans (hUb ω))
      (Complex.continuous_im.measurable.comp hV) hVim
    obtain ⟨h4i, h4⟩ := indep_integral_mul_real (mΩ := mΩ) P hm₀ hΔB hind hUim (Mf := 1) zero_le_one
      (fun ω => (Complex.abs_im_le_norm _).trans (hUb ω))
      (Complex.continuous_re.measurable.comp hV) hVre
    have hU_int : Integrable U P :=
      (integrable_const (1 : ℝ)).mono' (hU.mono hm₀ le_rfl).aestronglyMeasurable
        (Eventually.of_forall hUb)
    have hVd_int : Integrable (fun ω => V (ΔB ω)) P :=
      (integrable_const (1 : ℝ)).mono' (hV.comp hΔB).aestronglyMeasurable
        (Eventually.of_forall (fun ω => hVb (ΔB ω)))
    have hVre_map : (∫ z, (V z).re ∂(@Measure.map Ω (EucB m) mΩ _ ΔB P)) = (∫ ω, V (ΔB ω) ∂P).re := by
      let _ : MeasurableSpace Ω := mΩ
      rw [integral_map hΔB.aemeasurable hVre.aestronglyMeasurable]; exact integral_re hVd_int
    have hVim_map : (∫ z, (V z).im ∂(@Measure.map Ω (EucB m) mΩ _ ΔB P)) = (∫ ω, V (ΔB ω) ∂P).im := by
      let _ : MeasurableSpace Ω := mΩ
      rw [integral_map hΔB.aemeasurable hVim.aestronglyMeasurable]; exact integral_im hVd_int
    have hprod_int : Integrable (fun ω => U ω * V (ΔB ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((hU.mono hm₀ le_rfl).mul (hV.comp hΔB)).aestronglyMeasurable
        (Eventually.of_forall (fun ω => by
          rw [norm_mul]; exact mul_le_one₀ (hUb ω) (norm_nonneg _) (hVb (ΔB ω))))
    apply Complex.ext
    · let _ : MeasurableSpace Ω := mΩ
      have hr : ((∫ ω, U ω * V (ΔB ω) ∂P).re) = ∫ ω, (U ω * V (ΔB ω)).re ∂P := (integral_re hprod_int).symm
      rw [hr]; simp only [Complex.mul_re]
      dsimp only [Function.comp_def] at h1 h2
      rw [integral_sub (f := fun ω => (U ω).re * (V (ΔB ω)).re) (g := fun ω => (U ω).im * (V (ΔB ω)).im) h1i h2i,
        h1, h2, hVre_map, hVim_map]; have hur : (∫ ω, (U ω).re ∂P) = (∫ ω, U ω ∂P).re := integral_re hU_int; have hui : (∫ ω, (U ω).im ∂P) = (∫ ω, U ω ∂P).im := integral_im hU_int; rw [hur, hui]
    · let _ : MeasurableSpace Ω := mΩ
      have hi : ((∫ ω, U ω * V (ΔB ω) ∂P).im) = ∫ ω, (U ω * V (ΔB ω)).im ∂P := (integral_im hprod_int).symm
      rw [hi]; simp only [Complex.mul_im]
      dsimp only [Function.comp_def] at h3 h4
      rw [integral_add (f := fun ω => (U ω).re * (V (ΔB ω)).im) (g := fun ω => (U ω).im * (V (ΔB ω)).re) h3i h4i,
        h3, h4, hVre_map, hVim_map]; have hur : (∫ ω, (U ω).re ∂P) = (∫ ω, U ω ∂P).re := integral_re hU_int; have hui : (∫ ω, (U ω).im ∂P) = (∫ ω, U ω ∂P).im := integral_im hU_int; rw [hur, hui]
  -- Exact identity for each quantized `Φ_N ω = decode N (code N ω)`:
  let U0 : Ω → ℂ := fun ω =>
    Complex.exp (↑(inner ℝ (S ω) ξ) * Complex.I) * Complex.exp (-(g ω : ℂ))
  have hU0_meas : @Measurable Ω ℂ m₀ inferInstance U0 := by
    let _ : MeasurableSpace Ω := m₀
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_id.inner (continuous_const (y := ξ))).measurable.comp hS)).mul
        measurable_const)).mul
      (Complex.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp (Complex.continuous_ofReal.measurable.comp hg)))
  have hU0_bdd : ∀ ω, ‖U0 ω‖ ≤ 1 := fun ω => by
    dsimp only [U0]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
    linarith [hg_nn ω]
  have hquant : ∀ N : ℕ,
      (∫ ω, U0 ω * Complex.exp (↑(inner ℝ
        (WithLp.toLp 2 ((decode N (code N ω)).mulVec (ΔB ω).ofLp)) ξ) * Complex.I) ∂P) =
      ∫ ω, U0 ω * Complex.exp (-(v / 2 : ℂ) *
        ↑(‖WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)‖ ^ 2)) ∂P := fun N => by
    let AQ := Matrix (Fin d) (Fin m) (Fin (N + 1))
    have hlhs : ∀ ω, U0 ω * Complex.exp (↑(inner ℝ
          (WithLp.toLp 2 ((decode N (code N ω)).mulVec (ΔB ω).ofLp)) ξ) * Complex.I) =
        ∑ Q : AQ, ({ ω' | code N ω' = Q }.indicator U0 ω) *
          Complex.exp (↑(inner ℝ (WithLp.toLp 2 ((decode N Q).mulVec (ΔB ω).ofLp)) ξ) *
            Complex.I) := fun ω => by
      rw [Finset.sum_eq_single (code N ω),
        Set.indicator_of_mem (show ω ∈ { ω' | code N ω' = code N ω } from rfl)]
      · intro Q _ hne
        rw [Set.indicator_of_notMem (show ω ∉ { ω' | code N ω' = Q } from hne.symm), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : ∀ ω, U0 ω * Complex.exp (-(v / 2 : ℂ) *
          ↑(‖WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)‖ ^ 2)) =
        ∑ Q : AQ, ({ ω' | code N ω' = Q }.indicator U0 ω) *
          Complex.exp (-(v / 2 : ℂ) *
            ↑(‖WithLp.toLp 2 ((decode N Q).transpose.mulVec ξ.ofLp)‖ ^ 2)) := fun ω => by
      rw [Finset.sum_eq_single (code N ω),
        Set.indicator_of_mem (show ω ∈ { ω' | code N ω' = code N ω } from rfl)]
      · intro Q _ hne
        rw [Set.indicator_of_notMem (show ω ∉ { ω' | code N ω' = Q } from hne.symm), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hUQ_meas : ∀ Q : AQ,
        @Measurable Ω ℂ m₀ inferInstance ({ ω' | code N ω' = Q }.indicator U0) := fun Q => by
      let _ : MeasurableSpace Ω := m₀; exact hU0_meas.indicator (hcode_set N Q)
    have hUQ_bdd : ∀ (Q : AQ) ω, ‖{ ω' | code N ω' = Q }.indicator U0 ω‖ ≤ 1 := fun Q ω => by
      by_cases h : code N ω = Q
      · rw [Set.indicator_of_mem (show ω ∈ { ω' | code N ω' = Q } from h)]; exact hU0_bdd ω
      · rw [Set.indicator_of_notMem (show ω ∉ { ω' | code N ω' = Q } from h), norm_zero]
        exact zero_le_one
    have hVQ_cont : ∀ Q : AQ, Continuous (fun z : EucB m =>
        Complex.exp (↑(inner ℝ (WithLp.toLp 2 ((decode N Q).mulVec z.ofLp)) ξ) * Complex.I)) :=
      fun Q => Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (Continuous.inner ((PiLp.continuous_toLp 2 _).comp
            (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)))
            continuous_const)).mul continuous_const)
    simp_rw [hlhs, hrhs]
    have hintQ1 : ∀ Q : AQ, Integrable (fun ω => ({ ω' | code N ω' = Q }.indicator U0 ω) *
        Complex.exp (↑(inner ℝ (WithLp.toLp 2 ((decode N Q).mulVec (ΔB ω).ofLp)) ξ) * Complex.I)) P :=
      fun Q => (integrable_const (1 : ℝ)).mono'
        (((@Measurable.mono Ω ℂ m₀ mΩ _ _ _ (hUQ_meas Q) hm₀ le_rfl).mul
          ((hVQ_cont Q).measurable.comp hΔB))).aestronglyMeasurable
        (Eventually.of_forall (fun ω => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hUQ_bdd Q ω))
    have hintQ2 : ∀ Q : AQ, Integrable (fun ω => ({ ω' | code N ω' = Q }.indicator U0 ω) *
        Complex.exp (-(v / 2 : ℂ) *
          ↑(‖WithLp.toLp 2 ((decode N Q).transpose.mulVec ξ.ofLp)‖ ^ 2))) P :=
      fun Q => ((integrable_const (1 : ℝ)).mono'
        (@Measurable.mono Ω ℂ m₀ mΩ _ _ _ (hUQ_meas Q) hm₀ le_rfl).aestronglyMeasurable
        (Eventually.of_forall (hUQ_bdd Q))).mul_const _
    rw [integral_finsetSum _ (fun Q _ => hintQ1 Q), integral_finsetSum _ (fun Q _ => hintQ2 Q)]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [hind_cplx _ _ (hUQ_meas Q) (hUQ_bdd Q) (hVQ_cont Q).measurable
        (fun z => by rw [Complex.norm_exp_ofReal_mul_I]),
      hstep_const (decode N Q) ξ, integral_mul_const]
  -- Pass `N → ∞` on both sides via `tendsto_integral_of_dominated_convergence` (bound 1)!
  have hconv_entry : ∀ ω i j, Tendsto (fun N => decode N (code N ω) i j) atTop (nhds (Φ ω i j)) :=
    fun ω i j => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * K / ε)
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      refine (hbin_err N (hΦK ω i j)).trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * K / ε < ((N + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
      exact ((div_lt_iff₀ hε).mp this).trans_eq (mul_comm _ _)
  have hconv_mat : ∀ ω, Tendsto (fun N => decode N (code N ω)) atTop (nhds (Φ ω)) :=
    fun ω => tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => hconv_entry ω i j))
  have hL_tend : Tendsto (fun N => ∫ ω, U0 ω * Complex.exp (↑(inner ℝ
        (WithLp.toLp 2 ((decode N (code N ω)).mulVec (ΔB ω).ofLp)) ξ) * Complex.I) ∂P)
      atTop (nhds (∫ ω, U0 ω * Complex.exp (↑(inner ℝ
        (WithLp.toLp 2 ((Φ ω).mulVec (ΔB ω).ofLp)) ξ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun N => ?_)
      (integrable_const 1) (fun N => Eventually.of_forall (fun ω => ?_))
      (Eventually.of_forall (fun ω => ?_))
    · have hdij : ∀ i j, @Measurable Ω ℝ mΩ _ (fun ω => decode N (code N ω) i j) := fun i j =>
        (Measurable.of_discrete : Measurable (val1 N)).comp
          ((hbin_meas N).comp
            (@Measurable.mono Ω ℝ m₀ mΩ _ _ (fun ω => Φ ω i j)
              (by let _ : MeasurableSpace Ω := m₀
                  let _ : MeasurableSpace (Matrix (Fin d) (Fin m) ℝ) := MeasurableSpace.pi
                  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hΦ)
              hm₀ le_rfl))
      have hmv : @Measurable Ω (EucB d) mΩ _ (fun ω =>
          WithLp.toLp 2 ((decode N (code N ω)).mulVec (ΔB ω).ofLp)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp
          (by let _ : MeasurableSpace Ω := mΩ
              exact measurable_pi_lambda _ (fun i => Finset.measurable_sum Finset.univ (fun j _ =>
                continuous_mul.measurable.comp ((hdij i j).prodMk
                  (((measurable_pi_apply j).comp (PiLp.continuous_ofLp 2 _).measurable).comp hΔB)))))
      exact ((@Measurable.mono Ω ℂ m₀ mΩ _ _ U0 hU0_meas hm₀ le_rfl).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (Continuous.inner continuous_id continuous_const |>.measurable.comp hmv)).mul
            measurable_const))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hU0_bdd ω
    · have hc : Continuous (fun M : Matrix (Fin d) (Fin m) ℝ => U0 ω * Complex.exp
          (↑(inner ℝ (WithLp.toLp 2 (M.mulVec (ΔB ω).ofLp)) ξ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (Continuous.inner
            ((PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const))
            continuous_const)).mul continuous_const))
      exact (hc.tendsto (Φ ω)).comp (hconv_mat ω)
  have hR_tend : Tendsto (fun N => ∫ ω, U0 ω * Complex.exp (-(v / 2 : ℂ) *
        ↑(‖WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)‖ ^ 2)) ∂P)
      atTop (nhds (∫ ω, U0 ω * Complex.exp (-(v / 2 : ℂ) *
        ↑(‖WithLp.toLp 2 ((Φ ω).transpose.mulVec ξ.ofLp)‖ ^ 2)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun N => ?_)
      (integrable_const 1) (fun N => Eventually.of_forall (fun ω => ?_))
      (Eventually.of_forall (fun ω => ?_))
    · have hdij : ∀ i j, @Measurable Ω ℝ mΩ _ (fun ω => decode N (code N ω) i j) := fun i j =>
        (Measurable.of_discrete : Measurable (val1 N)).comp
          ((hbin_meas N).comp
            (@Measurable.mono Ω ℝ m₀ mΩ _ _ (fun ω => Φ ω i j)
              (by let _ : MeasurableSpace Ω := m₀
                  let _ : MeasurableSpace (Matrix (Fin d) (Fin m) ℝ) := MeasurableSpace.pi
                  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hΦ)
              hm₀ le_rfl))
      have hmv : @Measurable Ω (EucB m) mΩ _ (fun ω =>
          WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp
          (by let _ : MeasurableSpace Ω := mΩ
              exact measurable_pi_lambda _ (fun j => Finset.measurable_sum Finset.univ (fun i _ =>
                continuous_mul.measurable.comp ((hdij i j).prodMk measurable_const))))
      exact ((@Measurable.mono Ω ℂ m₀ mΩ _ _ U0 hU0_meas hm₀ le_rfl).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((continuous_norm.pow 2).measurable.comp hmv))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-(v / 2 : ℂ) *
          ↑(‖WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)‖ ^ 2)).re ≤ 0 := by
        let r0 : ℝ := ‖WithLp.toLp 2 ((decode N (code N ω)).transpose.mulVec ξ.ofLp)‖ ^ 2
        have : -(v / 2 : ℂ) * (r0 : ℂ) = ((-(v / 2) * r0 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact mul_le_one₀ (hU0_bdd ω) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hre)
    · have hc : Continuous (fun M : Matrix (Fin d) (Fin m) ℝ => U0 ω * Complex.exp
          (-(v / 2 : ℂ) * ↑(‖WithLp.toLp 2 (M.transpose.mulVec ξ.ofLp)‖ ^ 2))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_norm.pow 2).comp ((PiLp.continuous_toLp 2 _).comp
              (continuous_id.matrix_transpose.matrix_mulVec continuous_const))))))
      exact (hc.tendsto (Φ ω)).comp (hconv_mat ω)
  have heq_lim : (∫ ω, U0 ω * Complex.exp (↑(inner ℝ
        (WithLp.toLp 2 ((Φ ω).mulVec (ΔB ω).ofLp)) ξ) * Complex.I) ∂P) =
      ∫ ω, U0 ω * Complex.exp (-(v / 2 : ℂ) *
        ↑(‖WithLp.toLp 2 ((Φ ω).transpose.mulVec ξ.ofLp)‖ ^ 2)) ∂P :=
    tendsto_nhds_unique hL_tend (by simpa only [hquant] using hR_tend)
  refine (integral_congr_ae (Eventually.of_forall (fun ω => ?_))).trans
    (heq_lim.trans (integral_congr_ae (Eventually.of_forall (fun ω => ?_))))
  · dsimp only [U0]; rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  · dsimp only [U0]; rw [mul_assoc, ← Complex.exp_add]
    congr 2; rw [Complex.ofReal_add, neg_add]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring

/-- Standard 1D Gaussian first and second moments: `∫ x, x * g_v(x) = 0` and
`∫ x, x^2 * g_v(x) = v` for `v > 0`. -/
lemma std_gaussian_1d_moments {v : ℝ} (hv : 0 < v) :
    (∫ x : ℝ, (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v)) = 1) ∧
    (∫ x : ℝ, x * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v))) = 0) ∧
    (∫ x : ℝ, x ^ 2 * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v))) = v) := by
  let b : ℝ := (2 * v)⁻¹
  have hb : 0 < b := by positivity
  have hexp : ∀ x : ℝ, -x ^ 2 / (2 * v) = -b * x ^ 2 := fun x => by dsimp [b]; ring
  have hnorm : (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / b) = 1 := by
    have hdiv : Real.pi / b = 2 * Real.pi * v := by dsimp [b]; field_simp
    have hp : 0 < 2 * Real.pi * v := by positivity
    rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hexp]
    rw [integral_const_mul, integral_gaussian b, hnorm]
  · have hodd : ∀ x : ℝ,
        (-x) * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-(-x) ^ 2 / (2 * v))) =
        -(x * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v)))) :=
      fun x => by rw [neg_sq]; ring
    have hneg : (∫ x : ℝ, (-x) * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-(-x) ^ 2 / (2 * v)))) =
        ∫ x : ℝ, x * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v))) :=
      integral_neg_eq_self (fun x : ℝ => x * ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v)))) volume
    simp_rw [hodd] at hneg
    rw [integral_neg] at hneg
    linarith
  · simp_rw [hexp, ← mul_assoc, mul_comm (_ ^ 2), mul_assoc]
    have hsq_int : (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) =
        Real.sqrt Real.pi / (2 * (b * Real.sqrt b)) := by
      let F0 : ℝ → ℝ := fun x => -(2 * b)⁻¹ * (x * Real.exp (-b * x ^ 2))
      let f0 : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (2 * b)⁻¹ * Real.exp (-b * x ^ 2)
      have hderiv : ∀ x : ℝ, HasDerivAt F0 (f0 x) x := fun x => by
        have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_mul (-b)
        have h2 : HasDerivAt (fun y : ℝ => y * Real.exp (-b * y ^ 2))
            (1 * Real.exp (-b * x ^ 2) + x * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))) x :=
          (hasDerivAt_id x).mul h1.exp
        refine (h2.const_mul (-(2 * b)⁻¹)).congr_deriv ?_
        dsimp only [f0]; have : b ≠ 0 := hb.ne'; field_simp; ring
      have hi1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) volume :=
        (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).congr
          (Eventually.of_forall (fun x => by dsimp; rw [Real.rpow_two]))
      have hi2 : Integrable (fun x : ℝ => (2 * b)⁻¹ * Real.exp (-b * x ^ 2)) volume :=
        (integrable_exp_neg_mul_sq hb).const_mul _
      have hF_le : ∀ x : ℝ, |x| ≠ 0 → |F0 x| ≤ (2 * b ^ 2)⁻¹ * |x|⁻¹ := fun x hx => by
        have hxp : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx)
        dsimp only [F0]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
        have hex : b * x ^ 2 ≤ Real.exp (b * x ^ 2) :=
          (by linarith : b * x ^ 2 ≤ b * x ^ 2 + 1).trans (Real.add_one_le_exp _)
        have hpos_bx : 0 < b * x ^ 2 := by rw [← sq_abs]; positivity
        have hexp_le : Real.exp (-b * x ^ 2) ≤ (b * x ^ 2)⁻¹ := by
          rw [show -b * x ^ 2 = -(b * x ^ 2) by ring, Real.exp_neg]
          exact inv_anti₀ hpos_bx hex
        calc (2 * b)⁻¹ * (|x| * Real.exp (-b * x ^ 2))
            ≤ (2 * b)⁻¹ * (|x| * (b * x ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hxp.le) (by positivity)
          _ = (2 * b ^ 2)⁻¹ * |x|⁻¹ := by
              rw [← sq_abs]; have : b ≠ 0 := hb.ne'; have : |x| ≠ 0 := hxp.ne'; field_simp
      have htend_top : Tendsto F0 atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        refine ⟨max 1 ((2 * b ^ 2)⁻¹ / ε + 1), fun x hx => ?_⟩
        have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
        have hx2 : (2 * b ^ 2)⁻¹ / ε < x := by linarith [(le_max_right 1 _).trans hx]
        have hxp : 0 < x := by linarith
        rw [Real.dist_eq, sub_zero]
        have hne : |x| ≠ 0 := by rw [abs_of_pos hxp]; exact hxp.ne'
        refine (hF_le x hne).trans_lt ?_
        rw [abs_of_pos hxp, ← div_eq_mul_inv, div_lt_iff₀ hxp]
        have := (div_lt_iff₀ hε).mp hx2; linarith
      have htend_bot : Tendsto F0 atBot (nhds 0) := by
        have hoddF : ∀ x, F0 (-x) = -F0 x := fun x => by dsimp only [F0]; rw [neg_sq]; ring
        have h := (htend_top.neg).comp tendsto_neg_atBot_atTop
        rw [neg_zero] at h
        exact h.congr (fun x => by dsimp; rw [hoddF, neg_neg])
      have hftc : (∫ x : ℝ, f0 x) = 0 - 0 :=
        integral_of_hasDerivAt_of_tendsto hderiv (hi1.sub hi2) htend_bot htend_top
      rw [sub_self] at hftc
      have hsub_i : (∫ x : ℝ, f0 x) =
          (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) - (2 * b)⁻¹ * (∫ x : ℝ, Real.exp (-b * x ^ 2)) := by
        dsimp only [f0]; rw [integral_sub hi1 hi2, integral_const_mul]
      rw [hsub_i, integral_gaussian b] at hftc
      have heq_i : (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) =
          (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := sub_eq_zero.mp hftc
      rw [heq_i, Real.sqrt_div Real.pi_pos.le b]; field_simp
    have hpull : (∫ x : ℝ, (2 * (Real.pi * v)) ^ (-(1 : ℝ) / 2) * (x ^ 2 * Real.exp (-b * x ^ 2))) =
        (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) := by
      rw [integral_const_mul]; congr 2; ring
    rw [hpull, hsq_int]
    have hsr : Real.sqrt Real.pi / Real.sqrt b = Real.sqrt (Real.pi / b) :=
      (Real.sqrt_div Real.pi_pos.le b).symm
    calc (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
          (Real.sqrt Real.pi / (2 * (b * Real.sqrt b)))
        = ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * (Real.sqrt Real.pi / Real.sqrt b)) /
            (2 * b) := by ring
      _ = 1 / (2 * b) := by rw [hsr, hnorm]
      _ = v := by dsimp [b]; field_simp

/-- Multivariate standard Gaussian `N(0, v I_m)` first and second coordinate moments. -/
lemma std_gaussian_md_moments (m : ℕ) {v : ℝ} (hv : 0 < v) :
    let p : EucB m → ℝ := fun z =>
      (2 * Real.pi * v) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * v))
    (∀ a : Fin m, Integrable (fun z : EucB m => z.ofLp a * p z) volume ∧
      ∫ z : EucB m, z.ofLp a * p z = 0) ∧
    (∀ a b : Fin m, Integrable (fun z : EucB m => z.ofLp a * z.ofLp b * p z) volume ∧
      ∫ z : EucB m, z.ofLp a * z.ofLp b * p z = if a = b then v else 0) := by
  intro p
  let p1 : ℝ → ℝ := fun x => (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * v))
  have hm1 := std_gaussian_1d_moments hv
  have hp_prod : ∀ z : EucB m, p z = ∏ j : Fin m, p1 (z.ofLp j) := fun z => by
    dsimp only [p, p1]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    · congr 1
      have hns : ‖z‖ ^ 2 = ∑ j : Fin m, (z.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
        exact Finset.sum_congr rfl (fun j _ => Real.norm_eq_abs (z.ofLp j) ▸ sq_abs _)
      rw [hns, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (neg_div _ _).symm)
  have hp1_int : Integrable p1 volume := by
    have : p1 = fun x => (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((2 * v)⁻¹) * x ^ 2) := by ext x; dsimp [p1]; ring_nf
    rw [this]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hxp1_int : Integrable (fun x : ℝ => x * p1 x) volume := by
    -- `|x| ≤ 1 + x^2`
    have hx2 : Integrable (fun x : ℝ => x ^ 2 * p1 x) volume := by
      have : (fun x : ℝ => x ^ 2 * p1 x) = fun x => (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
          (x ^ 2 * Real.exp (-((2 * v)⁻¹) * x ^ 2)) := by ext x; dsimp [p1]; ring_nf
      rw [this]
      exact ((integrable_rpow_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)
        (by norm_num : (-1 : ℝ) < 2)).const_mul _).congr (Eventually.of_forall (fun x => by
          dsimp; rw [Real.rpow_two]))
    refine (hp1_int.add hx2).mono'
      (continuous_id.mul (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)))).aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        have hp1nn : 0 ≤ p1 x := by dsimp [p1]; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp1nn]
        change |x| * p1 x ≤ p1 x + x ^ 2 * p1 x
        have hp1_nn : 0 ≤ p1 x := by dsimp [p1]; positivity
        have hsq : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
        nlinarith))
  have hx2p1_int : Integrable (fun x : ℝ => x ^ 2 * p1 x) volume := by
    have : (fun x : ℝ => x ^ 2 * p1 x) = fun x => (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
        (x ^ 2 * Real.exp (-((2 * v)⁻¹) * x ^ 2)) := by ext x; dsimp [p1]; ring_nf
    rw [this]
    exact ((integrable_rpow_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)
      (by norm_num : (-1 : ℝ) < 2)).const_mul _).congr (Eventually.of_forall (fun x => by
        dsimp; rw [Real.rpow_two]))
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m))
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · let F : Fin m → ℝ → ℝ := fun j x => if j = a then x * p1 x else p1 x
    have hfeq : ∀ z : EucB m, z.ofLp a * p z = ∏ j : Fin m, F j (z.ofLp j) := fun z => by
      rw [hp_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ (fun j => F j (z.ofLp j)) (Finset.mem_univ a)]
      simp only [F, if_true, ← mul_assoc]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])
    simp_rw [hfeq]
    refine ⟨(hmp.integrable_comp_emb (g := fun z : Fin m → ℝ => ∏ j, F j (z j))
      (MeasurableEquiv.measurableEmbedding _)).mpr
      (Integrable.fintype_prod (f := F) (fun j => by
        dsimp [F]; split_ifs; exact hxp1_int; exact hp1_int)), ?_⟩
    have hmc := hmp.integral_comp' (g := fun z : Fin m → ℝ => ∏ j, F j (z j)); change (∫ z : EucB m, ∏ j, F j (z.ofLp j)) = _ at hmc; exact hmc.trans ((integral_fintype_prod_eq_prod _).trans (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [F, p1, hm1.2.1])))
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      let F : Fin m → ℝ → ℝ := fun j x => if j = a then x ^ 2 * p1 x else p1 x
      have hfeq : ∀ z : EucB m, z.ofLp a * z.ofLp a * p z = ∏ j : Fin m, F j (z.ofLp j) :=
        fun z => by
          rw [← sq, hp_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase Finset.univ (fun j => F j (z.ofLp j)) (Finset.mem_univ a)]
          simp only [F, if_true, ← mul_assoc]
          congr 1
          exact Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])
      simp_rw [hfeq]
      refine ⟨(hmp.integrable_comp_emb (g := fun z : Fin m → ℝ => ∏ j, F j (z j))
        (MeasurableEquiv.measurableEmbedding _)).mpr
        (Integrable.fintype_prod (f := F) (fun j => by
          dsimp [F]; split_ifs; exact hx2p1_int; exact hp1_int)), ?_⟩
      have hmc := hmp.integral_comp' (g := fun z : Fin m → ℝ => ∏ j, F j (z j)); change (∫ z : EucB m, ∏ j, F j (z.ofLp j)) = _ at hmc; have hfp := integral_fintype_prod_eq_prod (f := F) (μ := fun _ => volume)
      rw [hmc]; refine hfp.trans ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have hrest : (∏ j ∈ Finset.univ.erase a, ∫ x : ℝ, F j x) = 1 :=
        Finset.prod_eq_one (fun j hj => by
          simp only [F, if_neg (Finset.ne_of_mem_erase hj)]; exact hm1.1)
      rw [hrest, mul_one]; simp only [F, if_true]; exact hm1.2.2
    · rw [if_neg hab]
      let F : Fin m → ℝ → ℝ := fun j x => if j = a ∨ j = b then x * p1 x else p1 x
      have hfeq : ∀ z : EucB m, z.ofLp a * z.ofLp b * p z = ∏ j : Fin m, F j (z.ofLp j) :=
        fun z => by
          have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
          rw [hp_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) _ hba,
            ← Finset.mul_prod_erase Finset.univ (fun j => F j (z.ofLp j)) (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) (fun j => F j (z.ofLp j)) hba]
          have hrest : (∏ j ∈ (Finset.univ.erase a).erase b, F j (z.ofLp j)) =
              ∏ j ∈ (Finset.univ.erase a).erase b, p1 (z.ofLp j) :=
            Finset.prod_congr rfl (fun j hj => by
              have h1 : j ≠ b := (Finset.mem_erase.mp hj).1
              have h2 : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [F, h1, h2])
          simp only [F, true_or, or_true, if_true, hrest]; ring
      simp_rw [hfeq]
      refine ⟨(hmp.integrable_comp_emb (g := fun z : Fin m → ℝ => ∏ j, F j (z j))
        (MeasurableEquiv.measurableEmbedding _)).mpr
        (Integrable.fintype_prod (f := F) (fun j => by
          dsimp [F]; split_ifs; exact hxp1_int; exact hp1_int)), ?_⟩
      have hmc := hmp.integral_comp' (g := fun z : Fin m → ℝ => ∏ j, F j (z j)); change (∫ z : EucB m, ∏ j, F j (z.ofLp j)) = _ at hmc; exact hmc.trans ((integral_fintype_prod_eq_prod _).trans (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [F, p1, hm1.2.1])))

end MO472595Approx

namespace MO472595Mesh

open MeasureTheory Filter
open scoped BigOperators Matrix


/-- Strictly increasing mesh refinement: given a nonempty finite set `U : Finset ℝ` with minimum `0`
and maximum `t` (`0 < t`), extract `r ≥ 1` and strictly monotone `u : Fin (r + 1) → ℝ` with
`u 0 = 0`, `u (Fin.last r) = t`, `∀ q, u q ∈ U`, and `∀ x ∈ U, ∃ q, u q = x`. -/
lemma finset_strict_mesh {t : ℝ} (ht : 0 < t) (U : Finset ℝ)
    (h0 : (0 : ℝ) ∈ U) (htU : t ∈ U) (hsub : ∀ x ∈ U, 0 ≤ x ∧ x ≤ t) :
    ∃ (r : ℕ) (u : Fin (r + 1) → ℝ),
      0 < r ∧ u 0 = 0 ∧ u (Fin.last r) = t ∧ StrictMono u ∧
      (∀ x ∈ U, ∃ q : Fin (r + 1), u q = x) ∧
      (∀ (q : Fin r) (x : ℝ), x ∈ U → ¬ (u q.castSucc < x ∧ x < u q.succ)) := by
  let L : List ℝ := U.sort (· ≤ ·)
  have hlen : 2 ≤ L.length := by
    rw [Finset.length_sort]
    have hne : (0 : ℝ) ≠ t := ht.ne
    exact Finset.one_lt_card.mpr ⟨0, h0, t, htU, hne⟩
  let r : ℕ := L.length - 1
  have hr : 0 < r := by omega
  have hr1 : r + 1 = L.length := by omega
  let u : Fin (r + 1) → ℝ := fun q => L[q.1]'(by omega)
  have hmemL : ∀ x, x ∈ L ↔ x ∈ U := fun x => Finset.mem_sort (· ≤ ·)
  have hstrict : StrictMono u := by
    have hle : L.Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (U.sort_nodup (· ≤ ·))
    have hpw : L.Pairwise (· < ·) := (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    intro a b hab
    exact List.pairwise_iff_getElem.mp hpw a.1 b.1 (by omega) (by omega) hab
  have hsurj : ∀ x ∈ U, ∃ q : Fin (r + 1), u q = x := fun x hx => by
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem ((hmemL x).mpr hx)
    exact ⟨⟨i, by omega⟩, hix⟩
  have hu_mem : ∀ q : Fin (r + 1), u q ∈ U := fun q => (hmemL _).mp (List.getElem_mem _)
  have hu0 : u 0 = 0 := by
    obtain ⟨q, hq⟩ := hsurj 0 h0
    rcases eq_or_lt_of_le (Nat.zero_le q.1) with h | h
    · exact (congrArg u (Fin.ext h)).trans hq
    · exfalso
      have h0q : (0 : Fin (r + 1)) < q := Fin.lt_def.mpr h
      linarith [hstrict h0q, (hsub (u 0) (hu_mem 0)).1, hq]
  have hut : u (Fin.last r) = t := by
    obtain ⟨q, hq⟩ := hsurj t htU
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ q.2) with h | h
    · exact (congrArg u (Fin.ext h.symm)).trans hq
    · exfalso
      have hlt : q < Fin.last r := Fin.lt_def.mpr h
      linarith [hstrict hlt, (hsub (u (Fin.last r)) (hu_mem (Fin.last r))).2, hq]
  refine ⟨r, u, hr, hu0, hut, hstrict, hsurj, fun q x hx ⟨h1, h2⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj x hx
  have hp1 : q.1 < p.1 := Fin.lt_def.mp (hstrict.lt_iff_lt.mp h1)
  have hp2 : p.1 < q.1 + 1 := Fin.lt_def.mp (hstrict.lt_iff_lt.mp h2)
  omega

/-- Telescoping sum over a refined strictly monotone mesh `u : Fin (r + 1) → ℝ`:
for any `a ≤ b` both in the range of `u` and any function `g : ℝ → E` into an `AddCommGroup`,
`∑ q : Fin r, (if a ≤ u q.castSucc ∧ u q.castSucc < b then g (u q.succ) - g (u q.castSucc) else 0) = g b - g a`. -/
lemma mesh_telescope {E : Type*} [AddCommGroup E] {r : ℕ} {u : Fin (r + 1) → ℝ}
    (hstrict : StrictMono u) {a b : ℝ} (hab : a ≤ b)
    (ha : ∃ qa : Fin (r + 1), u qa = a) (hb : ∃ qb : Fin (r + 1), u qb = b)
    (g : ℝ → E) :
    (∑ q : Fin r,
      if a ≤ u q.castSucc ∧ u q.castSucc < b then g (u q.succ) - g (u q.castSucc) else 0) =
      g b - g a := by
  classical
  rcases ha with ⟨qa, rfl⟩; rcases hb with ⟨qb, rfl⟩
  have hle : qa.1 ≤ qb.1 := Fin.le_def.mp (hstrict.le_iff_le.mp hab)
  have hcond : ∀ q : Fin r, (u qa ≤ u q.castSucc ∧ u q.castSucc < u qb) ↔
      (qa.1 ≤ q.1 ∧ q.1 < qb.1) := fun q => by
    rw [hstrict.le_iff_le, hstrict.lt_iff_lt]; exact Iff.rfl
  simp_rw [hcond]
  -- Induct on `k = qb.1` with `hk : k ≤ r` and `qa.1 ≤ k`
  have hgen : ∀ (k : ℕ) (hk : k ≤ r), qa.1 ≤ k →
      (∑ q : Fin r, if qa.1 ≤ q.1 ∧ q.1 < k then g (u q.succ) - g (u q.castSucc) else 0) =
        g (u ⟨k, Nat.lt_succ_of_le hk⟩) - g (u qa) := by
    intro k hk hqak
    induction k with
    | zero =>
      have hqa0 : qa = 0 := Fin.ext (Nat.eq_zero_of_le_zero hqak)
      subst hqa0; simp
    | succ m ih =>
      rcases eq_or_lt_of_le hqak with heq | hlt
      · have hqam : qa = ⟨m + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
        subst hqam
        rw [Finset.sum_eq_zero (fun q _ => if_neg (by dsimp; omega)), sub_self]
      · have hqam : qa.1 ≤ m := Nat.lt_succ_iff.mp hlt
        have hm_lt : m < r := Nat.lt_of_succ_le hk
        let qm : Fin r := ⟨m, hm_lt⟩
        have hsplit : ∀ q : Fin r,
            (if qa.1 ≤ q.1 ∧ q.1 < m + 1 then g (u q.succ) - g (u q.castSucc) else 0) =
            (if qa.1 ≤ q.1 ∧ q.1 < m then g (u q.succ) - g (u q.castSucc) else 0) +
            (if q = qm then g (u qm.succ) - g (u qm.castSucc) else 0) := fun q => by
          by_cases hqm : q = qm
          · subst hqm
            have h1 : qa.1 ≤ m ∧ m < m + 1 := ⟨hqam, Nat.lt_succ_self m⟩
            have h2 : ¬ (qa.1 ≤ m ∧ m < m) := fun h => Nat.lt_irrefl m h.2
            rw [if_pos h1, if_neg h2, if_pos rfl, zero_add]
          · have hne : q.1 ≠ m := fun h => hqm (Fin.ext h)
            rw [if_neg hqm, add_zero]
            by_cases hltm : qa.1 ≤ q.1 ∧ q.1 < m
            · rw [if_pos ⟨hltm.1, Nat.lt_succ_of_lt hltm.2⟩, if_pos hltm]
            · rw [if_neg (fun h => hltm ⟨h.1, by omega⟩), if_neg hltm]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ih (Nat.le_of_lt hm_lt) hqam, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ qm)]
        have hc1 : qm.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩ := rfl
        have hc2 : qm.succ = ⟨m + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rw [hc1, hc2]; abel
  exact hgen qb.1 (Nat.le_of_lt_succ qb.2) hle

/-- Piecewise-constant integral over a strictly monotone partition `0 = u_0 < ... < u_r = t`. -/
lemma mesh_piecewise_integral {t : ℝ} {r : ℕ} {u : Fin (r + 1) → ℝ}
    (hu0 : u 0 = 0) (hut : u (Fin.last r) = t) (hstrict : StrictMono u)
    {f : ℝ → ℝ} (c : Fin r → ℝ)
    (hconst : ∀ (q : Fin r) (s : ℝ), s ∈ Set.Ico (u q.castSucc) (u q.succ) → f s = c q) :
    (∫ s in Set.Ico 0 t, f s) = ∑ q : Fin r, (u q.succ - u q.castSucc) * c q := by
  have hsub : ∀ q : Fin r, Set.Ico (u q.castSucc) (u q.succ) ⊆ Set.Ico 0 t := fun q s hs =>
    ⟨hu0 ▸ (hstrict.monotone (Fin.zero_le q.castSucc)).trans hs.1,
      lt_of_lt_of_le hs.2 (hut ▸ hstrict.monotone (Fin.le_last q.succ))⟩
  have hpw : ∀ s ∈ Set.Ico 0 t,
      f s = ∑ q : Fin r, (Set.Ico (u q.castSucc) (u q.succ)).indicator (fun _ => c q) s := by
    intro s hs
    -- Find unique `q` with `u q ≤ s < u (q + 1)`
    have hex : ∃ q : Fin r, s ∈ Set.Ico (u q.castSucc) (u q.succ) := by
      -- Take greatest `k ≤ r` with `u k ≤ s`; since `s < t = u r`, `k < r` and `s < u (k+1)`
      have hgen : ∀ (k : ℕ) (hk : k ≤ r), s < u ⟨k, Nat.lt_succ_of_le hk⟩ →
          ∃ q : Fin r, s ∈ Set.Ico (u q.castSucc) (u q.succ) := by
        intro k hk hsk
        induction k with
        | zero => exfalso; rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)) = 0 from rfl, hu0] at hsk; linarith [hs.1]
        | succ m ih =>
          by_cases hms : u ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_succ_le hk))⟩ ≤ s
          · exact ⟨⟨m, Nat.lt_of_succ_le hk⟩, hms, hsk⟩
          · exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (lt_of_not_ge hms)
      exact hgen r le_rfl (hut.symm ▸ hs.2)
    rcases hex with ⟨q₀, hq₀⟩
    rw [Finset.sum_eq_single q₀, Set.indicator_of_mem hq₀, hconst q₀ s hq₀]
    · intro q _ hne
      refine Set.indicator_of_notMem (f := fun _ => c q) (fun hq => ?_)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : u q.succ ≤ u q₀.castSucc := hstrict.monotone (Fin.le_def.mpr hlt)
        linarith [hq.2, hq₀.1]
      · have hle : u q₀.succ ≤ u q.castSucc := hstrict.monotone (Fin.le_def.mpr hgt)
        linarith [hq₀.2, hq.1]
    · intro h; exact (h (Finset.mem_univ q₀)).elim
  have hfin : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ico hpw,
    integral_finsetSum _ (fun q _ =>
      (integrableOn_const (C := c q) hfin).indicator measurableSet_Ico)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hlt : u q.castSucc < u q.succ := hstrict Fin.castSucc_lt_succ
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hsub q),
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]

/-- For a probability measure `P` and nonnegative measurable `Z_k`, `∫⁻ ω, ofReal (Z_k ω ^ 2) ∂P → 0`
implies `∫⁻ ω, ofReal (Z_k ω) ∂P → 0` (by `r ≤ ε + r^2 / ε` for every `ε > 0`). -/
lemma tendsto_lintegral_of_sq {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (_ : ∀ k ω, 0 ≤ Z k ω)
    (hsq : Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal (Z k ω ^ 2) ∂P) atTop (nhds 0)) :
    Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal (Z k ω) ∂P) atTop (nhds 0) := by
  rw [ENNReal.tendsto_atTop_zero] at hsq ⊢
  intro ε hε
  by_cases hεt : ε = ⊤
  · subst hεt
    refine ⟨0, fun k _ => le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let η : ℝ := ε.toReal / 2
  have hη : 0 < η := half_pos hεr
  obtain ⟨N₀, hN₀⟩ := hsq (ENNReal.ofReal (η ^ 2)) (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hη))
  refine ⟨N₀, fun k hk => ?_⟩
  have hpwise : ∀ ω, ENNReal.ofReal (Z k ω) ≤
      ENNReal.ofReal η + ENNReal.ofReal (η⁻¹) * ENNReal.ofReal (Z k ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le), ← ENNReal.ofReal_add hη.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (Z k ω - η) ^ 2 := sq_nonneg _
    have h1 : Z k ω ≤ (η + η⁻¹ * Z k ω ^ 2) := by
      rw [← sub_nonneg]
      have : η + η⁻¹ * Z k ω ^ 2 - Z k ω = η⁻¹ * ((Z k ω - η / 2) ^ 2 + 3 * η ^ 2 / 4) := by
        field_simp; ring
      rw [this]; positivity
    exact h1
  calc ∫⁻ ω, ENNReal.ofReal (Z k ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal η + ENNReal.ofReal (η⁻¹) * ENNReal.ofReal (Z k ω ^ 2)) ∂P :=
        lintegral_mono (hpwise)
    _ = ENNReal.ofReal η + ENNReal.ofReal (η⁻¹) * ∫⁻ ω, ENNReal.ofReal (Z k ω ^ 2) ∂P := by
        -- Upper bound via lintegral_add_left + lintegral_const_mul'' (measurable first term!)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal (η⁻¹) * ENNReal.ofReal (η ^ 2) :=
        add_le_add_right (mul_le_mul_right (hN₀ k hk) _) _
    _ = ε := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le), ← ENNReal.ofReal_add hη.le (by positivity),
          show η + η⁻¹ * η ^ 2 = ε.toReal by dsimp [η]; field_simp; ring,
          ENNReal.ofReal_toReal hεt]

/-- `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for all `a, b : ℝ`. -/
lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set r : ℝ := a - b
  refine le_of_sq_le_sq ?_ (abs_nonneg r)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  have htrig : (Real.cos r - 1) * (Real.cos r - 1) + Real.sin r * Real.sin r =
      4 * (Real.sin (r / 2)) ^ 2 := by
    have hc : Real.cos r = 1 - 2 * (Real.sin (r / 2)) ^ 2 := by
      have := Real.cos_two_mul (r / 2)
      have hs := Real.sin_sq_add_cos_sq (r / 2)
      rw [show 2 * (r / 2) = r by ring] at this; linarith
    have hs : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
      have := Real.sin_two_mul (r / 2); rwa [show 2 * (r / 2) = r by ring] at this
    have h1 := Real.sin_sq_add_cos_sq (r / 2)
    rw [hc, hs]; nlinarith
  have hsin : (Real.sin (r / 2)) ^ 2 ≤ (r / 2) ^ 2 :=
    sq_le_sq.mpr (Real.abs_sin_le_abs (x := r / 2))
  rw [htrig, sq_abs]; linarith

/-- `‖exp(-a) - exp(-b)‖ ≤ |a - b|` for all `a, b ≥ 0` in `ℝ` (viewed in `ℂ`). -/
lemma norm_cexp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Complex.exp (-(a : ℂ)) - Complex.exp (-(b : ℂ))‖ ≤ |a - b| := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have haux : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| :=
    fun u v hu huv => by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
      have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-u) - Real.exp (-v)
          = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 * (v - u) := mul_le_mul h2 h1
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
        _ = v - u := one_mul _
  rcases le_total a b with h | h
  · exact haux a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact haux b a hb h

end MO472595Mesh

/-! ### Part 4: Ito isometry, frozen characteristic function, and main theorem -/

section MO472595Final

open MeasureTheory Filter Topology
open OMA.S_mo_472595
open MO472595Kernel MO472595Approx MO472595Mesh



lemma measurable_matApply {Ω : Type u} {d m : ℕ} (mS : MeasurableSpace Ω)
    {M : Ω → Matrix (Fin d) (Fin m) ℝ} {v : Ω → Euc m}
    (hM : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) mS inferInstance M)
    (hv : @Measurable Ω (Euc m) mS inferInstance v) :
    @Measurable Ω (Euc d) mS inferInstance (fun ω => matApply (M ω) (v ω)) := by
  let _ : MeasurableSpace Ω := mS
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ (fun i => ?_))
  have hsum : ∀ s : Finset (Fin m),
      @Measurable Ω ℝ mS _ (fun ω => ∑ a ∈ s, M ω i a * (v ω).ofLp a) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact measurable_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      have h1 : @Measurable Ω ℝ mS _ (fun ω => M ω i a * (v ω).ofLp a) :=
        continuous_mul.measurable.comp (Measurable.prodMk
          ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp hM))
          ((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hv)))
      exact continuous_add.measurable.comp (h1.prodMk ih)
  exact hsum Finset.univ

lemma frobNorm_sub_le {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have hneg : frobNorm (-B) = frobNorm B := by unfold frobNorm; simp
  calc frobNorm (A - B) = frobNorm (A + (-B)) := by rw [sub_eq_add_neg]
    _ ≤ frobNorm A + frobNorm (-B) := frobNormA_add_le A (-B)
    _ = frobNorm A + frobNorm B := by rw [hneg]

lemma ellipSym_one (m : ℕ) : EllipSym m 1 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨Matrix.isHermitian_one, fun y => ?_⟩
  have h1 : matApplyA (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
    ext i; simp [matApplyA]
  rw [h1, real_inner_self_eq_norm_sq, div_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

lemma stdGaussianDensity_eq_gaussKernel (m : ℕ) {v : ℝ} (hv : 0 < v) (z : Euc m) :
    stdGaussianDensity m v z = gaussKernel (v • (1 : Matrix (Fin m) (Fin m) ℝ)) z := by
  unfold stdGaussianDensity gaussKernel
  have hdet : (v • (1 : Matrix (Fin m) (Fin m) ℝ)).det = v ^ m := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (v • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_mul, one_smul]
  have hquad : -(1 / 2) * inner ℝ (matApplyA (v⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) z) z =
      -‖z‖ ^ 2 / (2 * v) := by
    have hm : matApplyA (v⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) z = v⁻¹ • z := by
      ext i; change ((v⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec z.ofLp) i = v⁻¹ * z.ofLp i
      simp [Matrix.smul_mulVec]
    rw [hm, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hpref : (2 * Real.pi * v) ^ (-(m : ℝ) / 2) =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * (v ^ m) ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast v m, ← Real.rpow_mul hv.le]
    rw [show (m : ℝ) * (-(1 : ℝ) / 2) = -(m : ℝ) / 2 by ring]
  rw [hdet, hinv, hquad, hpref]

lemma isPDF_map_eq {Ω : Type u} {d : ℕ} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Euc d} {ℓ : Euc d → ℝ} (h : IsPDF P Y ℓ) :
    P.map Y = volume.withDensity (fun x => ENNReal.ofReal (ℓ x)) := by
  refine Measure.ext (fun E hE => ?_)
  rw [Measure.map_apply_of_aemeasurable h.1 hE, withDensity_apply _ hE, h.2.2.2 E hE]

lemma isPDF_integrable_and_integral_one {Ω : Type u} {d : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Euc d} {ℓ : Euc d → ℝ}
    (h : IsPDF P Y ℓ) :
    Integrable ℓ volume ∧ ∫ x, ℓ x = 1 := by
  have huniv := h.2.2.2 Set.univ MeasurableSet.univ
  rw [Set.preimage_univ, measure_univ, Measure.restrict_univ] at huniv
  have hlt : (∫⁻ x, ENNReal.ofReal (ℓ x)) < ⊤ := by rw [← huniv]; exact ENNReal.one_lt_top
  have hint : Integrable ℓ volume := by
    refine ⟨h.2.2.1.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_enorm,
      show ∀ x, ‖ℓ x‖ₑ = ENNReal.ofReal (ℓ x) from fun x =>
        Real.enorm_eq_ofReal (h.2.1 x)] using hlt
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h.2.1) hint.aestronglyMeasurable,
    ← huniv, ENNReal.toReal_one]

lemma bm_inc_measurable {Ω : Type u} {m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} {B : ℝ → Ω → Euc m}
    (hF : IsAdmissibleFiltration P F) (hB : IsFiltrationBrownianMotion m P F B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Measurable (fun ω => B t ω - B s ω) :=
  ((hB.2.1 t ht).mono (hF.1 t ht) le_rfl).sub ((hB.2.1 s hs).mono (hF.1 s hs) le_rfl)

lemma bm_inc_map_eq {Ω : Type u} {m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} {B : ℝ → Ω → Euc m}
    (hF : IsAdmissibleFiltration P F) (hB : IsFiltrationBrownianMotion m P F B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    P.map (fun ω => B t ω - B s ω) =
      volume.withDensity (fun z => ENNReal.ofReal (stdGaussianDensity m (t - s) z)) := by
  have hm := bm_inc_measurable hF hB hs (hs.trans hst.le)
  refine Measure.ext (fun E hE => ?_)
  rw [Measure.map_apply hm hE, withDensity_apply _ hE, hB.2.2.2.2 s t hs hst E hE]

lemma stdGaussianDensity_nonneg (m : ℕ) {v : ℝ} (hv : 0 < v) (z : Euc m) :
    0 ≤ stdGaussianDensity m v z := by
  unfold stdGaussianDensity; positivity

lemma stdGaussianDensity_measurable (m : ℕ) (v : ℝ) :
    Measurable (stdGaussianDensity m v) := by
  unfold stdGaussianDensity
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    ((continuous_norm.pow 2).neg.div_const _).measurable)

lemma bm_inc_charFun {Ω : Type u} {m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} {B : ℝ → Ω → Euc m}
    (hF : IsAdmissibleFiltration P F) (hB : IsFiltrationBrownianMotion m P F B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (η : Euc m) :
    (∫ z : Euc m, Complex.exp (↑(inner ℝ z η) * Complex.I)
        ∂(P.map (fun ω => B t ω - B s ω))) =
      Complex.exp (-(((t - s) / 2 : ℝ) : ℂ) * ↑(‖η‖ ^ 2)) := by
  have hv : 0 < t - s := sub_pos.mpr hst
  have hmeas_p := (ENNReal.measurable_ofReal.comp (stdGaussianDensity_measurable m (t - s)))
  rw [bm_inc_map_eq hF hB hs hst,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal (stdGaussianDensity m (t - s) z)) hmeas_p
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hcongr : ∀ z : Euc m,
      (ENNReal.ofReal (stdGaussianDensity m (t - s) z)).toReal •
        Complex.exp (↑(inner ℝ z η) * Complex.I) =
      Complex.exp (↑(inner ℝ z η) * Complex.I) *
        ↑(gaussKernel ((t - s) • (1 : Matrix (Fin m) (Fin m) ℝ)) z) := fun z => by
    rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg m hv z),
      stdGaussianDensity_eq_gaussKernel m hv z, Complex.real_smul, mul_comm]
  simp_rw [hcongr]
  rw [gaussKernel_charFun zero_lt_one hv (ellipSym_one m) η]
  have h1 : matApplyA (1 : Matrix (Fin m) (Fin m) ℝ) η = η := by ext i; simp [matApplyA]
  rw [h1, real_inner_self_eq_norm_sq]; congr 1; push_cast; ring

lemma bm_inc_charFun_mat {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} {B : ℝ → Ω → Euc m}
    (hF : IsAdmissibleFiltration P F) (hB : IsFiltrationBrownianMotion m P F B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (M : Matrix (Fin d) (Fin m) ℝ) (ξ : Euc d) :
    (∫ ω, Complex.exp (↑(inner ℝ (matApply M (B t ω - B s ω)) ξ) * Complex.I) ∂P) =
      Complex.exp (-(((t - s) / 2 : ℝ) : ℂ) * ↑(‖matApply M.transpose ξ‖ ^ 2)) := by
  have hm := bm_inc_measurable hF hB hs (hs.trans hst.le)
  let η : Euc m := matApply M.transpose ξ
  have hadj : ∀ z : Euc m, inner ℝ (matApply M z) ξ = inner ℝ z η :=
    fun z => inner_matApplyA_transpose M z ξ
  simp_rw [hadj]
  have hc : Continuous (fun z : Euc m => Complex.exp (↑(inner ℝ z η) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact bm_inc_charFun hF hB hs hst η

lemma bm_inc_moments {Ω : Type u} {m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} {B : ℝ → Ω → Euc m}
    (hF : IsAdmissibleFiltration P F) (hB : IsFiltrationBrownianMotion m P F B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    let μ := P.map (fun ω => B t ω - B s ω)
    (∀ a : Fin m, Integrable (fun z : Euc m => z.ofLp a) μ ∧
      (∫ z : Euc m, z.ofLp a ∂μ) = 0) ∧
    (∀ a b : Fin m, Integrable (fun z : Euc m => z.ofLp a * z.ofLp b) μ ∧
      (∫ z : Euc m, z.ofLp a * z.ofLp b ∂μ) = if a = b then t - s else 0) := by
  have hv : 0 < t - s := sub_pos.mpr hst
  have hmom := std_gaussian_md_moments m hv
  have hmap := bm_inc_map_eq hF hB hs hst
  have hmeas_p := ENNReal.measurable_ofReal.comp (stdGaussianDensity_measurable m (t - s))
  have hlt_p : ∀ᵐ z : Euc m ∂volume, ENNReal.ofReal (stdGaussianDensity m (t - s) z) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hnn := stdGaussianDensity_nonneg m hv
  have htransfer : ∀ (φ : Euc m → ℝ), Continuous φ →
      Integrable (fun z => φ z * stdGaussianDensity m (t - s) z) volume →
      Integrable φ (P.map (fun ω => B t ω - B s ω)) ∧
        (∫ z, φ z ∂(P.map (fun ω => B t ω - B s ω))) =
          ∫ z, φ z * stdGaussianDensity m (t - s) z := fun φ hφ hφi => by
    rw [hmap]
    have hint : Integrable φ
        (volume.withDensity (fun z => ENNReal.ofReal (stdGaussianDensity m (t - s) z))) := by
      refine (integrable_withDensity_iff_integrable_smul'
        (f := fun z => ENNReal.ofReal (stdGaussianDensity m (t - s) z)) hmeas_p hlt_p).mpr ?_
      exact hφi.congr (Eventually.of_forall (fun z => by
        change φ z * _ = (ENNReal.ofReal _).toReal * φ z
        rw [ENNReal.toReal_ofReal (hnn z), mul_comm]))
    refine ⟨hint, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal (stdGaussianDensity m (t - s) z)) hmeas_p hlt_p]
    refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
    change (ENNReal.ofReal (stdGaussianDensity m (t - s) z)).toReal * φ z = _
    rw [ENNReal.toReal_ofReal (hnn z), mul_comm]
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have hc : Continuous (fun z : Euc m => z.ofLp a) :=
      (continuous_apply a).comp (PiLp.continuous_ofLp 2 _)
    obtain ⟨hi, he⟩ := htransfer _ hc (hmom.1 a).1
    exact ⟨hi, he.trans (hmom.1 a).2⟩
  · have hc : Continuous (fun z : Euc m => z.ofLp a * z.ofLp b) :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))
    obtain ⟨hi, he⟩ := htransfer _ hc (hmom.2 a b).1
    exact ⟨hi, he.trans (hmom.2 a b).2⟩

/-- Single-step conditional orthogonality & L² Ito isometry step. -/
lemma ito_step_l2 {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {B : ℝ → Ω → Euc m} (hB : IsFiltrationBrownianMotion m P F B)
    {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s')
    {S : Ω → Euc d} (hS_meas : @Measurable Ω (Euc d) (F s) inferInstance S)
    (hS_int : Integrable (fun ω => ‖S ω‖ ^ 2) P)
    {Ψ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hΨ_meas : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F s) inferInstance Ψ)
    {K : ℝ} (hK : 0 ≤ K) (hΨ_bdd : ∀ ω, frobNorm (Ψ ω) ≤ K) :
    let ΔB : Ω → Euc m := fun ω => B s' ω - B s ω
    Integrable (fun ω => ‖S ω + matApply (Ψ ω) (ΔB ω)‖ ^ 2) P ∧
      (∫ ω, ‖S ω + matApply (Ψ ω) (ΔB ω)‖ ^ 2 ∂P) =
        (∫ ω, ‖S ω‖ ^ 2 ∂P) + (s' - s) * (∫ ω, frobNorm (Ψ ω) ^ 2 ∂P) := by
  intro ΔB
  have hm₀ : F s ≤ mΩ := hF.1 s hs
  have hΔB_m : @Measurable Ω (Euc m) mΩ inferInstance ΔB :=
    bm_inc_measurable hF hB hs (hs.trans hss'.le)
  have hind := hB.2.2.2.1 s s' hs hss'.le
  have hmom := bm_inc_moments hF hB hs hss'
  have hΨ_ent : ∀ i a, @Measurable Ω ℝ (F s) inferInstance (fun ω => Ψ ω i a) := fun i a => by
    let _ : MeasurableSpace Ω := F s
    exact ((measurable_pi_apply a).comp (measurable_pi_apply i)).comp hΨ_meas
  have hΨ_ebdd : ∀ ω i a, |Ψ ω i a| ≤ K :=
    fun ω i a => (entry_abs_le_frobNormA (Ψ ω) i a).trans (hΨ_bdd ω)
  have hS_ent : ∀ i, @Measurable Ω ℝ (F s) inferInstance (fun ω => (S ω).ofLp i) := fun i => by
    let _ : MeasurableSpace Ω := F s
    exact ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp hS_meas
  have hS_l1 : Integrable (fun ω => ‖S ω‖) P :=
    (hS_int.add (integrable_const (1 : ℝ))).mono'
      (continuous_norm.measurable.comp (hS_meas.mono hm₀ le_rfl)).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        change ‖S ω‖ ≤ ‖S ω‖ ^ 2 + 1; nlinarith [sq_nonneg (‖S ω‖ - 1), norm_nonneg (S ω)]))
  -- Cross term: for each (i, a), `f ω = (S ω).ofLp i * Ψ ω i a` has `∫ f * ΔB_a = 0`
  have hcross1 : ∀ (i : Fin d) (a : Fin m),
      Integrable (fun ω => ((S ω).ofLp i * Ψ ω i a) * (ΔB ω).ofLp a) P ∧
        (∫ ω, ((S ω).ofLp i * Ψ ω i a) * (ΔB ω).ofLp a ∂P) = 0 := fun i a => by
    let f : Ω → ℝ := fun ω => (S ω).ofLp i * Ψ ω i a
    have hfm : @Measurable Ω ℝ (F s) inferInstance f := by
      let _ : MeasurableSpace Ω := F s; exact (hS_ent i).mul (hΨ_ent i a)
    have hfm' : @Measurable Ω ℝ mΩ inferInstance f := hfm.mono hm₀ le_rfl
    have hfi : Integrable f P :=
      (hS_l1.const_mul K).mono' hfm'.aestronglyMeasurable
        (Eventually.of_forall (fun ω => by
          dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, mul_comm K]
          have hsi : |(S ω).ofLp i| ≤ ‖S ω‖ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (S ω)), euc_norm_sq]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (f := fun j => (S ω).ofLp j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
          exact mul_le_mul hsi (hΨ_ebdd ω i a) (abs_nonneg _) (norm_nonneg _)))
    have hga_m : Measurable (fun z : Euc m => z.ofLp a) :=
      (measurable_pi_apply a).comp (PiLp.continuous_ofLp 2 _).measurable
    have hga_abs : Integrable (fun z : Euc m => |z.ofLp a|) (@Measure.map Ω (Euc m) mΩ _ ΔB P) :=
      (hmom.1 a).1.norm.congr (Eventually.of_forall (fun z => Real.norm_eq_abs _))
    -- Truncate `f` at level `R : ℕ`
    let fR : ℕ → Ω → ℝ := fun R ω => max (-(R : ℝ)) (min (R : ℝ) (f ω))
    have hfR_m : ∀ R, @Measurable Ω ℝ (F s) inferInstance (fR R) := fun R => by
      let _ : MeasurableSpace Ω := F s
      exact measurable_const.max (measurable_const.min hfm)
    have hfR_bdd : ∀ R ω, |fR R ω| ≤ (R : ℝ) := fun R ω =>
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
    have hfR_le : ∀ R ω, |fR R ω| ≤ |f ω| := fun R ω => by
      dsimp only [fR]
      by_cases h1 : (R : ℝ) < f ω
      · rw [min_eq_left h1.le, max_eq_right (by linarith),
          abs_of_nonneg (Nat.cast_nonneg R), abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg R) h1)]
        exact h1.le
      · rw [min_eq_right (not_lt.mp h1)]
        by_cases h2 : f ω < -(R : ℝ)
        · rw [max_eq_left h2.le, abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
        · rw [max_eq_right (not_lt.mp h2)]
    have hfR_tend : ∀ ω, Tendsto (fun R : ℕ => fR R ω) atTop (nhds (f ω)) := fun ω => by
      obtain ⟨R₀, hR₀⟩ := exists_nat_gt |f ω|
      refine tendsto_atTop_of_eventually_const (i₀ := R₀) (fun R hR => ?_)
      have hle : |f ω| ≤ (R : ℝ) := hR₀.le.trans (by exact_mod_cast hR)
      rcases abs_le.mp hle with ⟨hl, hu⟩
      dsimp only [fR]; rw [min_eq_right hu, max_eq_right hl]
    -- Domination integrability: `|f ω| * |(ΔB ω).ofLp a|` is P-integrable via MCT on `|fR R|`
    have hdom_int : Integrable (fun ω => |f ω| * |(ΔB ω).ofLp a|) P := by
      refine ⟨((continuous_abs.measurable.comp hfm').mul ((continuous_abs.measurable.comp hga_m).comp hΔB_m)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hen : ∀ ω, ‖|f ω| * |(ΔB ω).ofLp a|‖ₑ =
          ENNReal.ofReal (|f ω| * |(ΔB ω).ofLp a|) :=
        fun ω => Real.enorm_eq_ofReal (by positivity)
      simp_rw [hen]
      have hsup : ∀ ω, (⨆ R : ℕ, ENNReal.ofReal (|fR R ω| * |(ΔB ω).ofLp a|)) =
          ENNReal.ofReal (|f ω| * |(ΔB ω).ofLp a|) := fun ω => by
        refine le_antisymm (iSup_le (fun R => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hfR_le R ω) (abs_nonneg _)))) ?_
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt |f ω|
        have hle := abs_le.mp hR₀.le
        have heq : fR R₀ ω = f ω := by dsimp only [fR]; rw [min_eq_right hle.2, max_eq_right hle.1]
        exact le_iSup_of_le R₀ (by rw [heq])
      have hmono : Monotone (fun (R : ℕ) ω => ENNReal.ofReal (|fR R ω| * |(ΔB ω).ofLp a|)) :=
        fun R₁ R₂ h12 ω => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
          have hr : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr h12
          dsimp only [fR]
          by_cases h1 : (R₂ : ℝ) < f ω
          · rw [min_eq_left (hr.trans h1.le), max_eq_right (by linarith),
              min_eq_left h1.le, max_eq_right (by linarith),
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; exact hr
          · rw [min_eq_right (not_lt.mp h1)]
            by_cases h1' : (R₁ : ℝ) < f ω
            · rw [min_eq_left h1'.le, max_eq_right (by linarith),
                max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R₁, Nat.cast_nonneg (α := ℝ) R₂]),
                abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg _) h1')]
              exact h1'.le
            · rw [min_eq_right (not_lt.mp h1')]
              by_cases h2 : f ω < -(R₂ : ℝ)
              · rw [max_eq_left (h2.le.trans (by linarith)), max_eq_left h2.le,
                  abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) R₁]),
                  abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) R₂])]; linarith
              · rw [max_eq_right (not_lt.mp h2)]
                by_cases h2' : f ω < -(R₁ : ℝ)
                · rw [max_eq_left h2'.le, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) R₁]),
                    abs_of_neg (lt_of_lt_of_le h2' (by linarith [Nat.cast_nonneg (α := ℝ) R₁]))]
                  linarith
                · rw [max_eq_right (not_lt.mp h2')]) (abs_nonneg _))
      simp_rw [← hsup]
      rw [lintegral_iSup (f := fun (R : ℕ) ω => ENNReal.ofReal (|fR R ω| * |(ΔB ω).ofLp a|))
          (fun R => ENNReal.measurable_ofReal.comp
            ((continuous_abs.measurable.comp ((hfR_m R).mono hm₀ le_rfl)).mul
              ((continuous_abs.measurable.comp hga_m).comp hΔB_m))) hmono]
      have hbd : ∀ R : ℕ, (∫⁻ ω, ENNReal.ofReal (|fR R ω| * |(ΔB ω).ofLp a|) ∂P) ≤
          ENNReal.ofReal ((∫ ω, |f ω| ∂P) *
            (∫ z, |z.ofLp a| ∂(@Measure.map Ω (Euc m) mΩ _ ΔB P))) := fun R => by
        obtain ⟨hiR, heR⟩ := indep_integral_mul_real P hm₀ hΔB_m hind
          (f := fun ω => |fR R ω|) (g := fun z : Euc m => |z.ofLp a|)
          (by let _ : MeasurableSpace Ω := F s; exact continuous_abs.measurable.comp (hfR_m R))
          (Nat.cast_nonneg R) (fun ω => by rw [abs_abs]; exact hfR_bdd R ω)
          (continuous_abs.measurable.comp hga_m) hga_abs
        rw [← ofReal_integral_eq_lintegral_ofReal hiR
            (Eventually.of_forall (fun _ => by positivity)), heR]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
          (integral_nonneg (fun _ => abs_nonneg _)))
        have hfRi : Integrable (fun ω => |fR R ω|) P :=
          (hfi.norm.congr (Eventually.of_forall (fun ω => Real.norm_eq_abs _))).mono' (continuous_abs.measurable.comp ((hfR_m R).mono hm₀ le_rfl)).aestronglyMeasurable
            (Eventually.of_forall (fun ω => by
              rw [Real.norm_eq_abs, abs_abs]; exact hfR_le R ω))
        exact integral_mono hfRi (hfi.norm.congr (Eventually.of_forall (fun ω => Real.norm_eq_abs _))) (hfR_le R)
      exact lt_of_le_of_lt (iSup_le hbd) ENNReal.ofReal_lt_top
    have hprod_int : Integrable (fun ω => f ω * (ΔB ω).ofLp a) P :=
      hdom_int.mono' (hfm'.mul (hga_m.comp hΔB_m)).aestronglyMeasurable
        (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_mul]))
    refine ⟨hprod_int, ?_⟩
    have hzeroR : ∀ R : ℕ, (∫ ω, fR R ω * (ΔB ω).ofLp a ∂P) = 0 := fun R => by
      obtain ⟨_, he⟩ := indep_integral_mul_real P hm₀ hΔB_m hind (hfR_m R)
        (Nat.cast_nonneg R) (hfR_bdd R) hga_m (hmom.1 a).1
      rw [he, (hmom.1 a).2, mul_zero]
    have htendI : Tendsto (fun R : ℕ => ∫ ω, fR R ω * (ΔB ω).ofLp a ∂P) atTop
        (nhds (∫ ω, f ω * (ΔB ω).ofLp a ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω => |f ω| * |(ΔB ω).ofLp a|)
        (fun R => (((hfR_m R).mono hm₀ le_rfl).mul (hga_m.comp hΔB_m)).aestronglyMeasurable)
        hdom_int
        (fun R => Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hfR_le R ω) (abs_nonneg _)))
        (Eventually.of_forall (fun ω => (hfR_tend ω).mul tendsto_const_nhds))
    exact tendsto_nhds_unique htendI (by simpa only [hzeroR] using tendsto_const_nhds)
  -- Diagonal term: for each (i, a, b), `∫ Ψ_{ia} Ψ_{ib} ΔB_a ΔB_b`
  have hdiag1 : ∀ (i : Fin d) (a b : Fin m),
      Integrable (fun ω => (Ψ ω i a * Ψ ω i b) * ((ΔB ω).ofLp a * (ΔB ω).ofLp b)) P ∧
        (∫ ω, (Ψ ω i a * Ψ ω i b) * ((ΔB ω).ofLp a * (ΔB ω).ofLp b) ∂P) =
          (∫ ω, Ψ ω i a * Ψ ω i b ∂P) * (if a = b then s' - s else 0) := fun i a b => by
    have hpm : @Measurable Ω ℝ (F s) inferInstance (fun ω => Ψ ω i a * Ψ ω i b) := by
      let _ : MeasurableSpace Ω := F s; exact (hΨ_ent i a).mul (hΨ_ent i b)
    have hpb : ∀ ω, |Ψ ω i a * Ψ ω i b| ≤ K ^ 2 := fun ω => by
      rw [abs_mul, sq]
      exact mul_le_mul (hΨ_ebdd ω i a) (hΨ_ebdd ω i b) (abs_nonneg _) hK
    have hgm : Measurable (fun z : Euc m => z.ofLp a * z.ofLp b) :=
      ((measurable_pi_apply a).comp (PiLp.continuous_ofLp 2 _).measurable).mul
        ((measurable_pi_apply b).comp (PiLp.continuous_ofLp 2 _).measurable)
    obtain ⟨hi, he⟩ := indep_integral_mul_real P hm₀ hΔB_m hind hpm (sq_nonneg K) hpb
      hgm (hmom.2 a b).1
    exact ⟨hi, he.trans (by rw [(hmom.2 a b).2])⟩
  have hcr_eq : ∀ ω, inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω)) =
      ∑ i : Fin d, ∑ a : Fin m, ((S ω).ofLp i * Ψ ω i a) * (ΔB ω).ofLp a := fun ω => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (∑ a : Fin m, Ψ ω i a * (ΔB ω).ofLp a) * (S ω).ofLp i = _
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => by ring)
  have hcr_int : Integrable (fun ω => inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω))) P := by
    simp_rw [hcr_eq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => (hcross1 i a).1))
  have hcr_zero : (∫ ω, inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω)) ∂P) = 0 := by
    simp_rw [hcr_eq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => (hcross1 i a).1))]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [integral_finsetSum _ (fun a _ => (hcross1 i a).1)]
    exact Finset.sum_eq_zero (fun a _ => (hcross1 i a).2)
  have hdg_eq : ∀ ω, ‖matApply (Ψ ω) (ΔB ω)‖ ^ 2 =
      ∑ i : Fin d, ∑ a : Fin m, ∑ b : Fin m,
        (Ψ ω i a * Ψ ω i b) * ((ΔB ω).ofLp a * (ΔB ω).ofLp b) := fun ω => by
    rw [euc_norm_sq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [matApply, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have hdg_int : Integrable (fun ω => ‖matApply (Ψ ω) (ΔB ω)‖ ^ 2) P := by
    simp_rw [hdg_eq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
      integrable_finsetSum _ (fun b _ => (hdiag1 i a b).1)))
  have hΨsq_int : ∀ i a, Integrable (fun ω => (Ψ ω i a) ^ 2) P := fun i a =>
    (integrable_const (K ^ 2)).mono'
      (((hΨ_ent i a).mono hm₀ le_rfl).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_ebdd ω i a) 2))
  have hdg_val : (∫ ω, ‖matApply (Ψ ω) (ΔB ω)‖ ^ 2 ∂P) =
      (s' - s) * (∫ ω, frobNorm (Ψ ω) ^ 2 ∂P) := by
    simp_rw [hdg_eq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
      integrable_finsetSum _ (fun b _ => (hdiag1 i a b).1)))]
    have hrow : ∀ i : Fin d,
        (∫ ω, ∑ a : Fin m, ∑ b : Fin m,
          (Ψ ω i a * Ψ ω i b) * ((ΔB ω).ofLp a * (ΔB ω).ofLp b) ∂P) =
        (s' - s) * ∑ a : Fin m, ∫ ω, (Ψ ω i a) ^ 2 ∂P := fun i => by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hdiag1 i a b).1)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_finsetSum _ (fun b _ => (hdiag1 i a b).1)]
      rw [Finset.sum_eq_single a]
      · rw [(hdiag1 i a a).2, if_pos rfl, mul_comm]; simp_rw [← sq]
      · intro b _ hba; rw [(hdiag1 i a b).2, if_neg (Ne.symm hba), mul_zero]
      · intro h; exact (h (Finset.mem_univ a)).elim
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    have hfrob : ∀ ω, frobNorm (Ψ ω) ^ 2 = ∑ i : Fin d, ∑ a : Fin m, (Ψ ω i a) ^ 2 := fun ω =>
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    simp_rw [hfrob]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => hΨsq_int i a))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun a _ => hΨsq_int i a)).symm)
  have hfn_exp : (fun ω => ‖S ω + matApply (Ψ ω) (ΔB ω)‖ ^ 2) =
      ((fun ω => ‖S ω‖ ^ 2) + (fun ω => 2 * inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω)))) +
        (fun ω => ‖matApply (Ψ ω) (ΔB ω)‖ ^ 2) := by
    ext ω; dsimp; rw [norm_add_sq_real]
  rw [hfn_exp]
  have hi2cr : Integrable (fun ω => 2 * inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω))) P := hcr_int.const_mul 2
  refine ⟨(hS_int.add hi2cr).add hdg_int, ?_⟩
  have hc2 : (∫ ω, 2 * inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω)) ∂P) = 0 := by
    rw [integral_const_mul, hcr_zero, mul_zero]
  have h12e : (∫ ω, ((fun ω => ‖S ω‖ ^ 2) + (fun ω => 2 * inner ℝ (S ω) (matApply (Ψ ω) (ΔB ω)))) ω ∂P) =
      ∫ ω, ‖S ω‖ ^ 2 ∂P := (integral_add hS_int hi2cr).trans (by rw [hc2, add_zero])
  exact (integral_add (hS_int.add hi2cr) hdg_int).trans (by rw [h12e, hdg_val])

/-- L² Ito isometry for the difference of any two bounded simple `𝔽`-adapted processes. -/
lemma simple_ito_isometry_sub {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {B : ℝ → Ω → Euc m} (hB : IsFiltrationBrownianMotion m P F B)
    {t : ℝ} (ht : 0 < t) (S₁ S₂ : SimpleAdaptedProcess d m F t) :
    (∫⁻ ω, ENNReal.ofReal (‖S₁.itoSum B ω - S₂.itoSum B ω‖ ^ 2) ∂P) =
      ∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
        ENNReal.ofReal (frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2)) ∂P := by
  classical
  let U : Finset ℝ := Finset.univ.image S₁.pts ∪ Finset.univ.image S₂.pts
  have h0U : (0 : ℝ) ∈ U := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, S₁.pts_zero⟩)
  have htU : t ∈ U := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last S₁.n, Finset.mem_univ _, S₁.pts_last⟩)
  have hsubU : ∀ x ∈ U, 0 ≤ x ∧ x ≤ t := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      exact ⟨by linarith [S₁.pts_zero, S₁.pts_mono (Fin.zero_le j)],
        by linarith [S₁.pts_last, S₁.pts_mono (Fin.le_last j)]⟩
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      exact ⟨by linarith [S₂.pts_zero, S₂.pts_mono (Fin.zero_le j)],
        by linarith [S₂.pts_last, S₂.pts_mono (Fin.le_last j)]⟩
  obtain ⟨r, u, _, hu0, hut, hstrict, hmem, hno⟩ := finset_strict_mesh ht U h0U htU hsubU
  have hu_nn : ∀ q : Fin (r + 1), 0 ≤ u q :=
    fun q => hu0 ▸ hstrict.monotone (Fin.zero_le q)
  have hrefine : ∀ (S : SimpleAdaptedProcess d m F t),
      (∀ j, S.pts j ∈ U) →
      (∀ ω, S.itoSum B ω = ∑ q : Fin r,
        matApply (S.evalAt (u q.castSucc) ω) (B (u q.succ) ω - B (u q.castSucc) ω)) ∧
      (∀ (q : Fin r) (s : ℝ), s ∈ Set.Ico (u q.castSucc) (u q.succ) →
        ∀ ω, S.evalAt s ω = S.evalAt (u q.castSucc) ω) ∧
      (∀ q : Fin r,
        @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (u q.castSucc)) inferInstance
          (fun ω => S.evalAt (u q.castSucc) ω)) ∧
      (∀ q : Fin r, ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, frobNorm (S.evalAt (u q.castSucc) ω) ≤ K) := by
    intro S hSU
    have hiff : ∀ (q : Fin r) (s : ℝ), s ∈ Set.Ico (u q.castSucc) (u q.succ) →
        ∀ k : Fin S.n, (S.pts k.castSucc ≤ s ∧ s < S.pts k.succ) ↔
          (S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ) := by
      intro q s hs k
      refine ⟨fun ⟨h1, h2⟩ => ⟨?_, lt_of_le_of_lt hs.1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans hs.1, ?_⟩⟩
      · by_contra hc; rw [not_le] at hc
        exact hno q (S.pts k.castSucc) (hSU _) ⟨hc, lt_of_le_of_lt h1 hs.2⟩
      · by_contra hc; rw [not_lt] at hc
        exact hno q (S.pts k.succ) (hSU _) ⟨h2, lt_of_le_of_lt hc hs.2⟩
    refine ⟨fun ω => ?_, fun q s hs ω => ?_, fun q => ?_, fun q => ?_⟩
    · unfold SimpleAdaptedProcess.itoSum SimpleAdaptedProcess.evalAt
      have htel : ∀ k : Fin S.n, B (S.pts k.succ) ω - B (S.pts k.castSucc) ω =
          ∑ q : Fin r, if S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ then
            B (u q.succ) ω - B (u q.castSucc) ω else 0 := fun k =>
        (mesh_telescope hstrict (S.pts_mono Fin.castSucc_lt_succ.le)
          (hmem _ (hSU _)) (hmem _ (hSU _)) (fun x => B x ω)).symm
      have hof_s : ∀ {ι : Type} (s : Finset ι) (w : ι → Euc d) (i : Fin d),
          (∑ x ∈ s, w x).ofLp i = ∑ x ∈ s, (w x).ofLp i := fun s w i => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg (_ + ·) ih
      have hof_sm : ∀ {ι : Type} (s : Finset ι) (w : ι → Euc m) (j : Fin m),
          (∑ x ∈ s, w x).ofLp j = ∑ x ∈ s, (w x).ofLp j := fun s w j => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg (_ + ·) ih
      have hlin_sum : ∀ (A : Fin S.n → Matrix (Fin d) (Fin m) ℝ) (v : Euc m),
          matApply (∑ k, A k) v = ∑ k, matApply (A k) v := fun A v => by
        ext i; change ((∑ k, A k).mulVec v.ofLp) i = (∑ k, matApply (A k) v).ofLp i
        rw [hof_s]; simp only [matApply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
          Finset.sum_mul]; exact Finset.sum_comm
      have hlin_vec : ∀ (M : Matrix (Fin d) (Fin m) ℝ) (w : Fin r → Euc m),
          matApply M (∑ q, w q) = ∑ q, matApply M (w q) := fun M w => by
        ext i; change (M.mulVec (∑ q, w q).ofLp) i = (∑ q, matApply M (w q)).ofLp i
        rw [hof_s]; simp only [matApply, Matrix.mulVec, dotProduct]
        simp_rw [hof_sm, Finset.mul_sum]; exact Finset.sum_comm
      conv_lhs => enter [2, k]; rw [htel k, hlin_vec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [hlin_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> (ext i; simp [matApply])
    · unfold SimpleAdaptedProcess.evalAt
      exact Finset.sum_congr rfl (fun k _ => by
        by_cases hk : S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ
        · rw [if_pos ((hiff q s hs k).mpr hk), if_pos hk]
        · rw [if_neg (fun h => hk ((hiff q s hs k).mp h)), if_neg hk])
    · let _ : MeasurableSpace Ω := F (u q.castSucc)
      refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun a => ?_))
      have hsum_apply : ∀ ω, S.evalAt (u q.castSucc) ω i a =
          ∑ k : Fin S.n, if S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ then
            S.val k ω i a else 0 := fun ω => by
        unfold SimpleAdaptedProcess.evalAt; simp only [Matrix.sum_apply]
        exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl)
      simp_rw [hsum_apply]
      refine Finset.measurable_sum _ (fun k _ => ?_)
      by_cases hk : S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ
      · have hfnk : (fun ω => if S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ
            then S.val k ω i a else 0) = fun ω => S.val k ω i a := funext (fun _ => if_pos hk)
        rw [hfnk]
        have hmk : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (u q.castSucc))
            inferInstance (S.val k) :=
          (S.adapted k).mono
            (hF.2.1 _ _ (by linarith [S.pts_zero, S.pts_mono (Fin.zero_le k.castSucc)]) hk.1) le_rfl
        exact ((measurable_pi_apply a).comp (measurable_pi_apply i)).comp hmk
      · have hfnk : (fun ω => if S.pts k.castSucc ≤ u q.castSucc ∧ u q.castSucc < S.pts k.succ
            then S.val k ω i a else 0) = fun _ => 0 := funext (fun _ => if_neg hk)
        rw [hfnk]; exact measurable_const
    · choose M hM using S.bounded
      let K : ℝ := ∑ k : Fin S.n, max 0 (M k)
      refine ⟨K, Finset.sum_nonneg (fun _ _ => le_max_left _ _), fun ω => ?_⟩
      unfold SimpleAdaptedProcess.evalAt
      have hfin_tri : ∀ (s : Finset (Fin S.n)) (A : Fin S.n → Matrix (Fin d) (Fin m) ℝ),
          frobNorm (∑ k ∈ s, A k) ≤ ∑ k ∈ s, frobNorm (A k) := by
        intro s A; induction s using Finset.induction_on with
        | empty => simp [frobNorm]
        | @insert k s hks ih =>
          rw [Finset.sum_insert hks, Finset.sum_insert hks]
          exact (frobNormA_add_le _ _).trans (add_le_add_right ih _)
      refine (hfin_tri Finset.univ _).trans (Finset.sum_le_sum (fun k _ => ?_))
      split_ifs
      · exact (hM k ω).trans (le_max_right _ _)
      · simp only [frobNorm, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero]; exact le_max_left _ _
  have hr1 := hrefine S₁ (fun j => Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hr2 := hrefine S₂ (fun j => Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  let Ψ : Fin r → Ω → Matrix (Fin d) (Fin m) ℝ :=
    fun q ω => S₁.evalAt (u q.castSucc) ω - S₂.evalAt (u q.castSucc) ω
  have hΨ_m : ∀ q, @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (u q.castSucc))
      inferInstance (Ψ q) := fun q => by
    let _ : MeasurableSpace Ω := F (u q.castSucc)
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun a =>
      (((measurable_pi_apply a).comp (measurable_pi_apply i)).comp (hr1.2.2.1 q)).sub
        (((measurable_pi_apply a).comp (measurable_pi_apply i)).comp (hr2.2.2.1 q))))
  have hΨ_b : ∀ q, ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, frobNorm (Ψ q ω) ≤ K := fun q => by
    obtain ⟨K₁, hK₁, hb1⟩ := hr1.2.2.2 q
    obtain ⟨K₂, hK₂, hb2⟩ := hr2.2.2.2 q
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun ω => ?_⟩
    exact (frobNorm_sub_le _ _).trans (add_le_add (hb1 ω) (hb2 ω))
  have hdiff_sum : ∀ ω, S₁.itoSum B ω - S₂.itoSum B ω =
      ∑ q : Fin r, matApply (Ψ q ω) (B (u q.succ) ω - B (u q.castSucc) ω) := fun ω => by
    rw [hr1.1 ω, hr2.1 ω, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ext i; simp [Ψ, matApply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  -- Induct on partial sum `partSum k ω = ∑_{q : Fin r, q.1 < k} matApply (Ψ q ω) ΔB_q`
  let partSum : ℕ → Ω → Euc d := fun k ω =>
    ∑ q : Fin r, if (q : ℕ) < k then
      matApply (Ψ q ω) (B (u q.succ) ω - B (u q.castSucc) ω) else 0
  have hind_k : ∀ (k : ℕ) (hk : k ≤ r),
      @Measurable Ω (Euc d) (F (u ⟨k, Nat.lt_succ_of_le hk⟩)) inferInstance (partSum k) ∧
      Integrable (fun ω => ‖partSum k ω‖ ^ 2) P ∧
      (∫ ω, ‖partSum k ω‖ ^ 2 ∂P) =
        ∑ q : Fin r, if (q : ℕ) < k then
          (u q.succ - u q.castSucc) * (∫ ω, frobNorm (Ψ q ω) ^ 2 ∂P) else 0 := by
    intro k; induction k with
    | zero =>
      intro hk
      have hz : partSum 0 = fun _ => 0 := by ext ω i; simp [partSum]
      rw [hz]; simp only [not_lt_zero, ↓reduceIte, Finset.sum_const_zero, norm_zero]
      refine ⟨by let _ : MeasurableSpace Ω := F (u ⟨0, Nat.lt_succ_of_le hk⟩); exact measurable_const,
        by simp, by simp⟩
    | succ k ih =>
      intro hk
      have hkr : k < r := hk
      obtain ⟨hpm, hpi, hpe⟩ := ih hkr.le
      let qk : Fin r := ⟨k, hkr⟩
      obtain ⟨Kk, hKk, hbk⟩ := hΨ_b qk
      have hsplit : ∀ ω, partSum (k + 1) ω =
          partSum k ω + matApply (Ψ qk ω) (B (u qk.succ) ω - B (u qk.castSucc) ω) := fun ω => by
        dsimp only [partSum]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ qk),
          ← Finset.sum_erase_add Finset.univ (fun q : Fin r => if (q : ℕ) < k then _ else 0)
            (Finset.mem_univ qk)]
        have hqk1 : (qk : ℕ) < k + 1 := Nat.lt_succ_self k
        have hqk0 : ¬ (qk : ℕ) < k := Nat.lt_irrefl k
        rw [if_pos hqk1, if_neg hqk0, add_zero]
        congr 1
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have hne : (q : ℕ) ≠ k := fun h => (Finset.ne_of_mem_erase hq) (Fin.ext h)
        have hiffk : (q : ℕ) < k + 1 ↔ (q : ℕ) < k := by omega
        by_cases h : (q : ℕ) < k
        · rw [if_pos (hiffk.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiffk.mp h')), if_neg h]
      have hstep := ito_step_l2 P hF hB (hu_nn qk.castSucc) (hstrict Fin.castSucc_lt_succ)
        hpm hpi (hΨ_m qk) hKk hbk
      have hmeas_next : @Measurable Ω (Euc d) (F (u qk.succ)) inferInstance
          (partSum (k + 1)) := by
        let _ : MeasurableSpace Ω := F (u qk.succ)
        have hleF : F (u qk.castSucc) ≤ F (u qk.succ) :=
          hF.2.1 _ _ (hu_nn qk.castSucc) (hstrict Fin.castSucc_lt_succ).le
        have hm1 : @Measurable Ω (Euc d) (F (u qk.succ)) inferInstance (partSum k) :=
          hpm.mono hleF le_rfl
        have hmΨ : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (u qk.succ)) inferInstance
            (Ψ qk) := (hΨ_m qk).mono hleF le_rfl
        have hmΔ : @Measurable Ω (Euc m) (F (u qk.succ)) inferInstance
            (fun ω => B (u qk.succ) ω - B (u qk.castSucc) ω) :=
          (hB.2.1 _ (hu_nn qk.succ)).sub ((hB.2.1 _ (hu_nn qk.castSucc)).mono hleF le_rfl)
        have hmprod : @Measurable Ω (Euc d) (F (u qk.succ)) inferInstance
            (fun ω => matApply (Ψ qk ω) (B (u qk.succ) ω - B (u qk.castSucc) ω)) :=
          measurable_matApply (F (u qk.succ)) hmΨ hmΔ
        have hfn : partSum (k + 1) = fun ω => partSum k ω + matApply (Ψ qk ω) (B (u qk.succ) ω - B (u qk.castSucc) ω) := funext hsplit; exact hfn ▸ (hm1.add hmprod)
      have h1i : Integrable (fun ω => ‖partSum (k + 1) ω‖ ^ 2) P := by
        simpa only [hsplit] using hstep.1
      have h1e : (∫ ω, ‖partSum (k + 1) ω‖ ^ 2 ∂P) =
          (∫ ω, ‖partSum k ω‖ ^ 2 ∂P) +
            (u qk.succ - u qk.castSucc) * (∫ ω, frobNorm (Ψ qk ω) ^ 2 ∂P) := by
        simpa only [hsplit] using hstep.2
      refine ⟨hmeas_next, h1i, ?_⟩
      refine h1e.trans ?_; rw [hpe]
      conv_rhs => rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ qk)]
      conv_lhs => enter [1]; rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ qk)]
      simp only [qk, Nat.lt_irrefl, ↓reduceIte, add_zero, Nat.lt_succ_self]
      congr 1
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hne : (q : ℕ) ≠ k := fun h => (Finset.ne_of_mem_erase hq) (Fin.ext h)
      have hiffk : (q : ℕ) < k + 1 ↔ (q : ℕ) < k := by omega
      by_cases h : (q : ℕ) < k
      · rw [if_pos (hiffk.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiffk.mp h')), if_neg h]
  obtain ⟨_, hri, hre⟩ := hind_k r le_rfl
  have hpart_r : ∀ ω, partSum r ω = S₁.itoSum B ω - S₂.itoSum B ω := fun ω => by
    rw [hdiff_sum ω]; exact Finset.sum_congr rfl (fun q _ => if_pos q.2)
  have hΨsq_i : ∀ q : Fin r, Integrable (fun ω => frobNorm (Ψ q ω) ^ 2) P := fun q => by
    obtain ⟨Kq, _, hbq⟩ := hΨ_b q
    have hmq : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) mΩ inferInstance (Ψ q) :=
      (hΨ_m q).mono (hF.1 _ (hu_nn _)) le_rfl
    have hmf : Measurable (fun ω => frobNorm (Ψ q ω) ^ 2) :=
      (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun a _ =>
          (((measurable_pi_apply a).comp (measurable_pi_apply i)).comp hmq).pow_const 2)))).pow_const 2
    exact (integrable_const (Kq ^ 2)).mono' hmf.aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (frobNormA_nonneg _) (hbq ω) 2))
  have hpw_time : ∀ ω, (∫ s in Set.Ico 0 t, frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2) =
      ∑ q : Fin r, (u q.succ - u q.castSucc) * frobNorm (Ψ q ω) ^ 2 := fun ω =>
    mesh_piecewise_integral hu0 hut hstrict (fun q => frobNorm (Ψ q ω) ^ 2)
      (fun q s hs => by rw [hr1.2.1 q s hs ω, hr2.2.1 q s hs ω])
  have hpw_lint : ∀ ω,
      (∫⁻ s in Set.Ico 0 t, ENNReal.ofReal (frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2)) =
      ENNReal.ofReal (∑ q : Fin r, (u q.succ - u q.castSucc) * frobNorm (Ψ q ω) ^ 2) := fun ω => by
    rw [← hpw_time ω]
    have hbd_s : ∃ B : ℝ, ∀ s ∈ Set.Ico 0 t, frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2 ≤ B := by
      refine ⟨∑ q : Fin r, frobNorm (Ψ q ω) ^ 2, fun s hs => ?_⟩
      -- find q containing s
      have hex : ∃ q : Fin r, s ∈ Set.Ico (u q.castSucc) (u q.succ) := by
        have hgen : ∀ (k : ℕ) (hk : k ≤ r), s < u ⟨k, Nat.lt_succ_of_le hk⟩ →
            ∃ q : Fin r, s ∈ Set.Ico (u q.castSucc) (u q.succ) := by
          intro k; induction k with
          | zero => intro _ h; exfalso; linarith [hs.1, hu0 ▸ h]
          | succ k ih =>
            intro hk h
            rcases lt_or_ge s (u ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) with h1 | h1
            · exact ih (Nat.le_of_succ_le hk) h1
            · exact ⟨⟨k, hk⟩, h1, h⟩
        exact hgen r le_rfl (hut.symm ▸ hs.2)
      rcases hex with ⟨q₀, hq₀⟩
      rw [hr1.2.1 q₀ s hq₀ ω, hr2.2.1 q₀ s hq₀ ω]
      exact Finset.single_le_sum (f := fun q : Fin r => frobNorm (Ψ q ω) ^ 2)
        (fun q _ => sq_nonneg _) (Finset.mem_univ q₀)
    rcases hbd_s with ⟨Bs, hBs⟩
    have hmeas_s : Measurable (fun s => frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2) := by
      have hmS : ∀ (S : SimpleAdaptedProcess d m F t) i a,
          Measurable (fun s => S.evalAt s ω i a) := fun S i a => by
        have : (fun s => S.evalAt s ω i a) = fun s => ∑ k : Fin S.n,
            if S.pts k.castSucc ≤ s ∧ s < S.pts k.succ then S.val k ω i a else 0 := by
          ext s; unfold SimpleAdaptedProcess.evalAt; simp only [Matrix.sum_apply]; exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl)
        rw [this]
        exact Finset.measurable_sum _ (fun k _ => measurable_const.ite
          ((measurableSet_le measurable_const measurable_id).inter
            (measurableSet_lt measurable_id measurable_const)) measurable_const)
      exact (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun a _ =>
          ((hmS S₁ i a).sub (hmS S₂ i a)).pow_const 2)))).pow_const 2
    have hfinI : volume (Set.Ico 0 t) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hint_s : IntegrableOn (fun s => frobNorm (S₁.evalAt s ω - S₂.evalAt s ω) ^ 2)
        (Set.Ico 0 t) volume :=
      (integrableOn_const (C := Bs) hfinI.ne).mono' hmeas_s.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hBs s hs))
    exact (ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall (fun _ => sq_nonneg _))).symm
  have hrhs_int : Integrable
      (fun ω => ∑ q : Fin r, (u q.succ - u q.castSucc) * frobNorm (Ψ q ω) ^ 2) P :=
    integrable_finsetSum _ (fun q _ => (hΨsq_i q).const_mul _)
  simp_rw [← hpart_r, hpw_lint]
  rw [← ofReal_integral_eq_lintegral_ofReal hri (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall (fun ω =>
      Finset.sum_nonneg (fun q _ => mul_nonneg
        (sub_nonneg.mpr (hstrict Fin.castSucc_lt_succ).le) (sq_nonneg _)))),
    hre, integral_finsetSum _ (fun q _ => (hΨsq_i q).const_mul _)]
  congr 1
  exact Finset.sum_congr rfl (fun q _ => by rw [if_pos q.2, integral_const_mul])

/-- Extension of `σ` by `0` outside `[0, t)`. -/
noncomputable def sigmaExt {d m : ℕ} (t : ℝ) (σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ)
    (u : ℝ) (z : Euc d) : Matrix (Fin d) (Fin m) ℝ :=
  @ite _ (0 ≤ u ∧ u < t) (Classical.propDecidable _) (σ u z) 0

/-- Shifted-Steklov `𝔽_0`-measurable simple adapted approximation of `s ↦ σ(s, X_0)` on `[0, t]`. -/
noncomputable def steklovSimple {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (N : ℕ) :
    SimpleAdaptedProcess d m F t where
  n := N + 1
  pts j := (j : ℝ) * (t / ((N + 1 : ℕ) : ℝ))
  pts_zero := by simp
  pts_last := by
    change ((N + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) = t
    exact mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
  pts_mono j₁ j₂ h12 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h12) (div_nonneg ht0.le (Nat.cast_nonneg _))
  val j ω i a :=
    let h := t / ((N + 1 : ℕ) : ℝ)
    h⁻¹ * ∫ u in Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h), sigmaExt t σ u (X₀ ω) i a
  adapted j := by
    let h := t / ((N + 1 : ℕ) : ℝ)
    have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
    let Jsh := Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)
    have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hvolJ : volume.real Jsh = h := by
      rw [Measure.real, Real.volume_Ico, show (j : ℝ) * h - ((j : ℝ) - 1) * h = h by ring,
        ENNReal.toReal_ofReal hh.le]
    have hcont : ∀ i a, Continuous (fun z : Euc d =>
        h⁻¹ * ∫ u in Jsh, sigmaExt t σ u z i a) := fun i a => by
      refine continuous_const.mul (Metric.continuous_iff.mpr (fun z ε hε => ?_))
      let K := C + 1
      have hK : 0 < K := by positivity
      refine ⟨(ε / (h * K)) ^ (1 / β), Real.rpow_pos_of_pos (div_pos hε (mul_pos hh hK)) _,
        fun z' hz' => ?_⟩
      rw [dist_eq_norm] at hz'; rw [Real.dist_eq]
      by_cases hi_pair : IntegrableOn (fun u => sigmaExt t σ u z' i a) Jsh volume ∧
          IntegrableOn (fun u => sigmaExt t σ u z i a) Jsh volume
      · rw [← integral_sub hi_pair.1 hi_pair.2]
        have hpw : ∀ u, |sigmaExt t σ u z' i a - sigmaExt t σ u z i a| ≤ C * ‖z' - z‖ ^ β :=
          fun u => by
            unfold sigmaExt; split_ifs with hu
            · exact (entry_abs_le_frobNormA (σ u z' - σ u z) i a).trans
                (hhold u ⟨hu.1, hu.2.le.trans htT⟩ z' z)
            · rw [Matrix.zero_apply, sub_self, abs_zero]; exact mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) β)
        calc |∫ u in Jsh, (sigmaExt t σ u z' i a - sigmaExt t σ u z i a)|
            ≤ ∫ u in Jsh, ‖sigmaExt t σ u z' i a - sigmaExt t σ u z i a‖ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ ≤ ∫ _u in Jsh, C * ‖z' - z‖ ^ β :=
              setIntegral_mono_on (hi_pair.1.sub hi_pair.2).norm ((integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top)))
                measurableSet_Ico (fun u _ => (Real.norm_eq_abs _).trans_le (hpw u))
          _ = h * (C * ‖z' - z‖ ^ β) := by rw [setIntegral_const, smul_eq_mul, hvolJ]
          _ < ε := by
              have hlt : ‖z' - z‖ ^ β < ε / (h * K) := by
                rcases eq_or_lt_of_le (norm_nonneg (z' - z)) with h0 | h0
                · rw [← h0, Real.zero_rpow hβ0.ne']; positivity
                · calc ‖z' - z‖ ^ β < ((ε / (h * K)) ^ (1 / β)) ^ β :=
                        Real.rpow_lt_rpow h0.le hz' hβ0
                    _ = ε / (h * K) := by
                        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne',
                          Real.rpow_one]
              have hnn : 0 ≤ ‖z' - z‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
              calc h * (C * ‖z' - z‖ ^ β) ≤ h * (K * ‖z' - z‖ ^ β) := by
                    dsimp [K]; nlinarith
                _ = (h * K) * ‖z' - z‖ ^ β := by ring
                _ < (h * K) * (ε / (h * K)) := mul_lt_mul_of_pos_left hlt (mul_pos hh hK)
                _ = ε := mul_div_cancel₀ ε (mul_pos hh hK).ne'
      · exfalso; refine hi_pair ?_
        have hintz : ∀ w : Euc d, IntegrableOn (fun u => sigmaExt t σ u w i a) Jsh volume := fun w => by
          have hm : Measurable (fun u : ℝ => sigmaExt t σ u w i a) := by
            intro E hE
            have hsplit : (fun u : ℝ => sigmaExt t σ u w i a) ⁻¹' E =
                ((Set.Ico 0 t) ∩ ((fun u : ℝ => σ u w i a) ⁻¹' E)) ∪
                  ((Set.Ico 0 t)ᶜ ∩ ((fun _ : ℝ => (0 : ℝ)) ⁻¹' E)) := by
              ext u; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
                Set.mem_Ico, Set.mem_compl_iff, sigmaExt]
              by_cases hu : 0 ≤ u ∧ u < t
              · rw [if_pos hu]; simp [hu]
              · rw [if_neg hu]; simp [hu]
            rw [hsplit]
            refine MeasurableSet.union ?_ (measurableSet_Ico.compl.inter (measurable_const hE))
            have hsub_meas := hσ_meas w i a hE
            rw [MeasurableSpace.measurableSet_comap] at hsub_meas
            rcases hsub_meas with ⟨S0, hS0, hS0eq⟩
            have heqS : Set.Ico 0 t ∩ (fun u : ℝ => σ u w i a) ⁻¹' E = Set.Ico 0 t ∩ S0 := by
              ext u; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage]
              refine ⟨fun ⟨hu, hEu⟩ => ⟨hu, ?_⟩, fun ⟨hu, hSu⟩ => ⟨hu, ?_⟩⟩
              · have hmI : (⟨u, hu.1, hu.2.le.trans htT⟩ : Set.Icc (0 : ℝ) T) ∈
                    (Subtype.val ⁻¹' S0 : Set (Set.Icc (0 : ℝ) T)) := by
                  rw [hS0eq]; exact hEu
                exact hmI
              · have hmI : (⟨u, hu.1, hu.2.le.trans htT⟩ : Set.Icc (0 : ℝ) T) ∈
                    (fun s : Set.Icc (0 : ℝ) T => σ s.1 w i a) ⁻¹' E := by
                  rw [← hS0eq]; exact hSu
                exact hmI
            rw [heqS]; exact measurableSet_Ico.inter hS0
          let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
          exact (integrableOn_const (C := Bσ) (hs := hfinJ) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
            (Eventually.of_forall (fun u => by
              rw [Real.norm_eq_abs]; unfold sigmaExt; split_ifs with hu
              · exact (entry_abs_le_frobNormA _ i a).trans
                  (frobNormA_le_of_diffMatrixA hC.le (fun y =>
                    (hellip u ⟨hu.1, hu.2.le.trans htT⟩ _ y).2))
              · rw [Matrix.zero_apply, abs_zero]; positivity))
        exact ⟨hintz z', hintz z⟩
    let _ : MeasurableSpace Ω := F ((j.castSucc : ℝ) * h)
    have hX₀' : @Measurable Ω (Euc d) (F ((j.castSucc : ℝ) * h)) inferInstance X₀ :=
      hX₀.mono (hF.2.1 0 _ le_rfl (by positivity)) le_rfl
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun a =>
      (hcont i a).measurable.comp hX₀'))
  bounded j := by
    let h := t / ((N + 1 : ℕ) : ℝ)
    have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
    let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
    refine ⟨((d * m : ℕ) : ℝ) * Bσ + 1, fun ω => ?_⟩
    have hent : ∀ i a,
        |h⁻¹ * ∫ u in Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h),
          sigmaExt t σ u (X₀ ω) i a| ≤ Bσ := fun i a => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
      let Jsh := Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)
      have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
      have hpw : ∀ u, ‖sigmaExt t σ u (X₀ ω) i a‖ ≤ Bσ := fun u => by
        rw [Real.norm_eq_abs]; unfold sigmaExt; split_ifs with hu
        · exact (entry_abs_le_frobNormA _ i a).trans
            (frobNormA_le_of_diffMatrixA hC.le (fun y => (hellip u ⟨hu.1, hu.2.le.trans htT⟩ _ y).2))
        · rw [Matrix.zero_apply, abs_zero]; positivity
      have hle : |∫ u in Jsh, sigmaExt t σ u (X₀ ω) i a| ≤ h * Bσ := by
        by_cases hfi : IntegrableOn (fun u => ‖sigmaExt t σ u (X₀ ω) i a‖) Jsh volume
        · calc |∫ u in Jsh, sigmaExt t σ u (X₀ ω) i a|
              ≤ ∫ u in Jsh, ‖sigmaExt t σ u (X₀ ω) i a‖ :=
                (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
            _ ≤ ∫ _u in Jsh, Bσ :=
                setIntegral_mono_on hfi ((integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top))) measurableSet_Ico
                  (fun u _ => hpw u)
            _ = h * Bσ := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
                  show (j : ℝ) * h - ((j : ℝ) - 1) * h = h by ring, ENNReal.toReal_ofReal hh.le]
        · have hni : ¬ IntegrableOn (fun u => sigmaExt t σ u (X₀ ω) i a) Jsh volume :=
            fun h' => hfi h'.norm
          rw [integral_undef hni, abs_zero]; positivity
      calc h⁻¹ * |∫ u in Jsh, sigmaExt t σ u (X₀ ω) i a|
          ≤ h⁻¹ * (h * Bσ) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)
        _ = Bσ := inv_mul_cancel_left₀ hh.ne' Bσ
    unfold frobNorm
    calc Real.sqrt (∑ i : Fin d, ∑ a : Fin m, _)
        ≤ Real.sqrt (∑ _i : Fin d, ∑ _a : Fin m, Bσ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i a) 2)))
      _ ≤ ((d * m : ℕ) : ℝ) * Bσ + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have h1 : Real.sqrt ((d : ℝ) * (m : ℝ)) ≤ ((d * m : ℕ) : ℝ) := by
            rcases Nat.eq_zero_or_pos (d * m) with hz | hp
            · have : (d : ℝ) * (m : ℝ) = 0 := by
                rw [show (d : ℝ) * (m : ℝ) = ((d * m : ℕ) : ℝ) by push_cast; rfl, hz]; simp
              rw [this, Real.sqrt_zero]; positivity
            · have hge1 : (1 : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast hp
              set x : ℝ := ((d * m : ℕ) : ℝ)
              have hx1 : 1 ≤ x := hge1
              have hxx : x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
              rw [show (d : ℝ) * (m : ℝ) = x by dsimp [x]; push_cast; rfl]
              calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hxx
                _ = x := Real.sqrt_sq (by linarith : 0 ≤ x)
          have hBnn : 0 ≤ Bσ := Real.sqrt_nonneg _
          have hm1 : Real.sqrt ((d : ℝ) * (m : ℝ)) * Bσ ≤ ((d * m : ℕ) : ℝ) * Bσ :=
            mul_le_mul_of_nonneg_right h1 hBnn
          linarith


lemma sigmaExt_measurable {T : ℝ} {d m : ℕ}
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    {t : ℝ} (htT : t ≤ T) (z : Euc d) (i : Fin d) (a : Fin m) :
    Measurable (fun u : ℝ => sigmaExt t σ u z i a) := by
  intro E hE
  have hsplit : (fun u : ℝ => sigmaExt t σ u z i a) ⁻¹' E =
      (Set.Ico 0 t ∩ (fun u : ℝ => σ u z i a) ⁻¹' E) ∪
        ((Set.Ico 0 t)ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' E) := by
    ext u; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ico, Set.mem_compl_iff, sigmaExt]
    by_cases hu : 0 ≤ u ∧ u < t
    · rw [if_pos hu]; simp [hu]
    · rw [if_neg hu]; simp [hu]
  rw [hsplit]
  refine MeasurableSet.union ?_ (measurableSet_Ico.compl.inter (measurable_const hE))
  obtain ⟨S0, hS0, hS0eq⟩ := MeasurableSpace.measurableSet_comap.mp (hσ_meas z i a hE)
  have heqS : Set.Ico 0 t ∩ (fun u : ℝ => σ u z i a) ⁻¹' E = Set.Ico 0 t ∩ S0 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage]
    refine ⟨fun ⟨hu, hEu⟩ => ⟨hu, ?_⟩, fun ⟨hu, hSu⟩ => ⟨hu, ?_⟩⟩
    · change (⟨u, hu.1, hu.2.le.trans htT⟩ : Set.Icc (0 : ℝ) T) ∈ Subtype.val ⁻¹' S0
      rw [hS0eq]; exact hEu
    · change (⟨u, hu.1, hu.2.le.trans htT⟩ : Set.Icc (0 : ℝ) T) ∈
        (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a) ⁻¹' E
      rw [← hS0eq]; exact hSu
  rw [heqS]; exact measurableSet_Ico.inter hS0

lemma steklovSimple_evalAt_eq {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (N : ℕ)
    {s : ℝ} (_ : s ∈ Set.Ico (0 : ℝ) t) (ω : Ω) (i : Fin d) (a : Fin m) :
    (steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N).evalAt s ω i a =
      steklov1D t N (fun u => sigmaExt t σ u (X₀ ω) i a) s := by
  let GN := steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
  change GN.evalAt s ω i a = _
  unfold SimpleAdaptedProcess.evalAt steklov1D
  rw [Matrix.sum_apply]; dsimp only
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hp1 : GN.pts j.castSucc = (j : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) := rfl
  have hp2 : GN.pts j.succ = ((j : ℝ) + 1) * (t / ((N + 1 : ℕ) : ℝ)) := by
    change ((j.1 + 1 : ℕ) : ℝ) * _ = _; push_cast; rfl
  rw [hp1, hp2]
  by_cases hj : (j : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) ≤ s ∧
      s < ((j : ℝ) + 1) * (t / ((N + 1 : ℕ) : ℝ))
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj, Matrix.zero_apply]

/-- L² convergence of `steklovSimple` (both in time-space and for its Ito sum to `I`). -/
lemma steklovSimple_L2_converges {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {B : ℝ → Ω → Euc m} (hB : IsFiltrationBrownianMotion m P F B)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    {I : Ω → Euc d} (hI : IsItoIntegral P F B (fun s ω => σ s (X₀ ω)) t I) :
    let G := fun N => steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
    (∀ N : ℕ, Integrable (fun ω => ∫ s in Set.Ico 0 t,
      frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) P) ∧
    Tendsto (fun N : ℕ => ∫ ω, (∫ s in Set.Ico 0 t,
      frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) ∂P) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => ∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
      ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) ∂P) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal ‖(G N).itoSum B ω - I ω‖ ∂P) atTop (nhds 0) := by
  intro G
  let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
  have hBσ_nn : 0 ≤ Bσ := Real.sqrt_nonneg _
  have hσ_ebdd : ∀ z u i a, |sigmaExt t σ u z i a| ≤ Bσ := fun z u i a => by
    unfold sigmaExt; split_ifs with hu
    · exact (entry_abs_le_frobNormA _ i a).trans
        (frobNormA_le_of_diffMatrixA hC.le (fun y => (hellip u ⟨hu.1, hu.2.le.trans htT⟩ z y).2))
    · rw [Matrix.zero_apply, abs_zero]; exact hBσ_nn
  have hstek_ebdd : ∀ N z s, s ∈ Set.Ico 0 t → ∀ i a,
      |steklov1D t N (fun u => sigmaExt t σ u z i a) s| ≤ Bσ := fun N z s hs i a => by
    obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht0 N hs
    let h := t / ((N + 1 : ℕ) : ℝ)
    have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
    have hval : steklov1D t N (fun u => sigmaExt t σ u z i a) s =
        h⁻¹ * ∫ u in Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h), sigmaExt t σ u z i a := by
      unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
      · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
      · intro h'; exact (h' (Finset.mem_univ j₀)).elim
    rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    let Jsh := Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h)
    have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hfi : IntegrableOn (fun u => ‖sigmaExt t σ u z i a‖) Jsh volume :=
      (integrableOn_const (C := Bσ) (hs := hfinJ) (hC := ENNReal.coe_ne_top)).mono'
        (sigmaExt_measurable hσ_meas htT z i a).norm.aestronglyMeasurable
        (Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]; exact hσ_ebdd z u i a))
    have hle : |∫ u in Jsh, sigmaExt t σ u z i a| ≤ h * Bσ := by
      calc |∫ u in Jsh, sigmaExt t σ u z i a|
          ≤ ∫ u in Jsh, ‖sigmaExt t σ u z i a‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ _u in Jsh, Bσ := setIntegral_mono_on hfi ((integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top)))
            measurableSet_Ico (fun u _ => (Real.norm_eq_abs _).trans_le (hσ_ebdd z u i a))
        _ = h * Bσ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
              show (j₀ : ℝ) * h - ((j₀ : ℝ) - 1) * h = h by ring, ENNReal.toReal_ofReal hh.le]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)).trans_eq
      (inv_mul_cancel_left₀ hh.ne' Bσ)
  let errZ : ℕ → Euc d → ℝ := fun N z =>
    ∑ i : Fin d, ∑ a : Fin m,
      ∫ s in Set.Ico 0 t,
        (steklov1D t N (fun u => sigmaExt t σ u z i a) s - sigmaExt t σ s z i a) ^ 2
  have hfinI : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hvolI : volume.real (Set.Ico 0 t) = t := by
    rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le]
  have hint_diff2 : ∀ N z i a, IntegrableOn
      (fun s => (steklov1D t N (fun u => sigmaExt t σ u z i a) s - sigmaExt t σ s z i a) ^ 2)
      (Set.Ico 0 t) volume := fun N z i a => by
    have hsm : Measurable (steklov1D t N (fun u => sigmaExt t σ u z i a)) :=
      Finset.measurable_sum _ (fun j _ => measurable_const.ite
        ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)) measurable_const)
    exact (integrableOn_const (C := (2 * Bσ) ^ 2) (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono'
      ((hsm.sub (sigmaExt_measurable hσ_meas htT z i a)).pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |steklov1D t N (fun u => sigmaExt t σ u z i a) s - sigmaExt t σ s z i a|
            ≤ |steklov1D t N (fun u => sigmaExt t σ u z i a) s| + |sigmaExt t σ s z i a| :=
              abs_sub _ _
          _ ≤ Bσ + Bσ := add_le_add (hstek_ebdd N z s hs i a) (hσ_ebdd z s i a)
          _ = 2 * Bσ := by ring))
  have herr_eq : ∀ N ω, (∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) =
      errZ N (X₀ ω) ∧
      (∫⁻ s in Set.Ico 0 t, ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) =
        ENNReal.ofReal (errZ N (X₀ ω)) := fun N ω => by
    have hpw : ∀ s ∈ Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2 =
        ∑ i : Fin d, ∑ a : Fin m,
          (steklov1D t N (fun u => sigmaExt t σ u (X₀ ω) i a) s -
            sigmaExt t σ s (X₀ ω) i a) ^ 2 := fun s hs => by
      exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))).trans
        (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => by
          rw [Matrix.sub_apply,
            steklovSimple_evalAt_eq hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N hs]
          have hse0 : sigmaExt t σ s (X₀ ω) = σ s (X₀ ω) := if_pos hs; rw [hse0])))
    have hsum_int : IntegrableOn (fun s => ∑ i : Fin d, ∑ a : Fin m,
        (steklov1D t N (fun u => sigmaExt t σ u (X₀ ω) i a) s -
          sigmaExt t σ s (X₀ ω) i a) ^ 2) (Set.Ico 0 t) volume :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
        hint_diff2 N (X₀ ω) i a))
    have he1 : (∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) =
        errZ N (X₀ ω) := by
      rw [setIntegral_congr_fun measurableSet_Ico hpw,
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
          hint_diff2 N (X₀ ω) i a))]
      exact Finset.sum_congr rfl (fun i _ =>
        integral_finsetSum _ (fun a _ => hint_diff2 N (X₀ ω) i a))
    refine ⟨he1, ?_⟩
    rw [setLIntegral_congr_fun measurableSet_Ico (fun s hs => by rw [hpw s hs]),
      ← ofReal_integral_eq_lintegral_ofReal hsum_int
        (Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)))), ← he1]
    congr 1; exact setIntegral_congr_fun measurableSet_Ico (fun s hs => (hpw s hs).symm)
  -- `errZ N` is continuous on `Euc d` (by β-Holder continuity of `σ`)!
  have herr_cont : ∀ N, Continuous (errZ N) := fun N => by
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun a _ => ?_))
    refine Metric.continuous_iff.mpr (fun z ε hε => ?_)
    let Lip : ℝ := 8 * t * Bσ * C + 1
    have hLip : 0 < Lip := by positivity
    refine ⟨(ε / Lip) ^ (1 / β), Real.rpow_pos_of_pos (div_pos hε hLip) _, fun z' hz' => ?_⟩
    rw [dist_eq_norm] at hz'; rw [Real.dist_eq]
    rw [← integral_sub (hint_diff2 N z' i a) (hint_diff2 N z i a)]
    have hpw : ∀ s ∈ Set.Ico 0 t,
        |(steklov1D t N (fun u => sigmaExt t σ u z' i a) s - sigmaExt t σ s z' i a) ^ 2 -
          (steklov1D t N (fun u => sigmaExt t σ u z i a) s - sigmaExt t σ s z i a) ^ 2| ≤
        8 * Bσ * C * ‖z' - z‖ ^ β := fun s hs => by
      set u1 := steklov1D t N (fun u => sigmaExt t σ u z' i a) s
      set v1 := sigmaExt t σ s z' i a
      set u2 := steklov1D t N (fun u => sigmaExt t σ u z i a) s
      set v2 := sigmaExt t σ s z i a
      have hsum4 : |(u1 - v1) + (u2 - v2)| ≤ 4 * Bσ := by
        have h1 := hstek_ebdd N z' s hs i a
        have h2 := hσ_ebdd z' s i a
        have h3 := hstek_ebdd N z s hs i a
        have h4 := hσ_ebdd z s i a
        calc |(u1 - v1) + (u2 - v2)| ≤ |u1 - v1| + |u2 - v2| := abs_add_le _ _
          _ ≤ (|u1| + |v1|) + (|u2| + |v2|) := add_le_add (abs_sub _ _) (abs_sub _ _)
          _ ≤ 4 * Bσ := by linarith
      have hdv : |v1 - v2| ≤ C * ‖z' - z‖ ^ β := by
        have hs1 : sigmaExt t σ s z' = σ s z' := if_pos hs
        have hs2 : sigmaExt t σ s z = σ s z := if_pos hs
        dsimp only [v1, v2]; rw [hs1, hs2]
        exact (entry_abs_le_frobNormA (σ s z' - σ s z) i a).trans
          (hhold s ⟨hs.1, hs.2.le.trans htT⟩ z' z)
      have hdu : |u1 - u2| ≤ C * ‖z' - z‖ ^ β := by
        obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht0 N hs
        let h := t / ((N + 1 : ℕ) : ℝ)
        have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
        let Jsh := Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h)
        have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
        have heq_st : ∀ w, steklov1D t N (fun u => sigmaExt t σ u w i a) s =
            h⁻¹ * ∫ u in Jsh, sigmaExt t σ u w i a := fun w => by
          unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
          · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
          · intro h'; exact (h' (Finset.mem_univ j₀)).elim
        have hintw : ∀ w, IntegrableOn (fun u => sigmaExt t σ u w i a) Jsh volume := fun w =>
          (integrableOn_const (C := Bσ) (hs := hfinJ) (hC := ENNReal.coe_ne_top)).mono'
            (sigmaExt_measurable hσ_meas htT w i a).aestronglyMeasurable
            (Eventually.of_forall (fun u => (Real.norm_eq_abs _).trans_le (hσ_ebdd w u i a)))
        change |steklov1D t N _ s - steklov1D t N _ s| ≤ _
        rw [heq_st z', heq_st z, ← mul_sub, ← integral_sub (hintw z') (hintw z),
          abs_mul, abs_of_pos (inv_pos.mpr hh)]
        have hleJ : |∫ u in Jsh, (sigmaExt t σ u z' i a - sigmaExt t σ u z i a)| ≤
            h * (C * ‖z' - z‖ ^ β) := by
          calc |∫ u in Jsh, (sigmaExt t σ u z' i a - sigmaExt t σ u z i a)|
              ≤ ∫ u in Jsh, ‖sigmaExt t σ u z' i a - sigmaExt t σ u z i a‖ :=
                (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
            _ ≤ ∫ _u in Jsh, C * ‖z' - z‖ ^ β :=
                setIntegral_mono_on ((hintw z').sub (hintw z)).norm ((integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top)))
                  measurableSet_Ico (fun u _ => by
                    rw [Real.norm_eq_abs]; unfold sigmaExt; split_ifs with hu
                    · exact (entry_abs_le_frobNormA _ i a).trans
                        (hhold u ⟨hu.1, hu.2.le.trans htT⟩ z' z)
                    · rw [Matrix.zero_apply, sub_self, abs_zero]; positivity)
            _ = h * (C * ‖z' - z‖ ^ β) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
                  show (j₀ : ℝ) * h - ((j₀ : ℝ) - 1) * h = h by ring,
                  ENNReal.toReal_ofReal hh.le]
        exact (mul_le_mul_of_nonneg_left hleJ (inv_nonneg.mpr hh.le)).trans_eq
          (inv_mul_cancel_left₀ hh.ne' _)
      have hfac : (u1 - v1) ^ 2 - (u2 - v2) ^ 2 = ((u1 - v1) + (u2 - v2)) * ((u1 - u2) - (v1 - v2)) :=
        by ring
      rw [hfac, abs_mul]
      calc |(u1 - v1) + (u2 - v2)| * |(u1 - u2) - (v1 - v2)|
          ≤ (4 * Bσ) * (C * ‖z' - z‖ ^ β + C * ‖z' - z‖ ^ β) :=
            mul_le_mul hsum4 ((abs_sub _ _).trans (add_le_add hdu hdv))
              (abs_nonneg _) (by positivity)
        _ = 8 * Bσ * C * ‖z' - z‖ ^ β := by ring
    calc |∫ s in Set.Ico 0 t, _|
        ≤ ∫ s in Set.Ico 0 t, ‖(steklov1D t N (fun u => sigmaExt t σ u z' i a) s -
            sigmaExt t σ s z' i a) ^ 2 -
          (steklov1D t N (fun u => sigmaExt t σ u z i a) s -
            sigmaExt t σ s z i a) ^ 2‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _s in Set.Ico 0 t, (8 * Bσ * C * ‖z' - z‖ ^ β : ℝ) :=
          setIntegral_mono_on (((hint_diff2 N z' i a).sub (hint_diff2 N z i a)).norm.congr
              (Eventually.of_forall (fun _ => rfl)))
            ((integrableOn_const (hs := hfinI) (hC := ENNReal.coe_ne_top))) measurableSet_Ico
            (fun s hs => (Real.norm_eq_abs _).trans_le (hpw s hs))
      _ = t * (8 * Bσ * C * ‖z' - z‖ ^ β) := by rw [setIntegral_const, smul_eq_mul, hvolI]
      _ < ε := by
          have hlt : ‖z' - z‖ ^ β < ε / Lip := by
            rcases eq_or_lt_of_le (norm_nonneg (z' - z)) with h0 | h0
            · rw [← h0, Real.zero_rpow hβ0.ne']; positivity
            · calc ‖z' - z‖ ^ β < ((ε / Lip) ^ (1 / β)) ^ β := Real.rpow_lt_rpow h0.le hz' hβ0
                _ = ε / Lip := by
                    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
          have hnn : 0 ≤ ‖z' - z‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
          calc t * (8 * Bσ * C * ‖z' - z‖ ^ β) = (8 * t * Bσ * C) * ‖z' - z‖ ^ β := by ring
            _ ≤ Lip * ‖z' - z‖ ^ β := by dsimp [Lip]; nlinarith
            _ < Lip * (ε / Lip) := mul_lt_mul_of_pos_left hlt hLip
            _ = ε := mul_div_cancel₀ ε hLip.ne'
  have herr_nn : ∀ N z, 0 ≤ errZ N z := fun N z =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      integral_nonneg (fun _ => sq_nonneg _)))
  let Mdom : ℝ := ((d * m : ℕ) : ℝ) * (t * (2 * Bσ) ^ 2)
  have herr_bdd : ∀ N z, errZ N z ≤ Mdom := fun N z => by
    calc errZ N z ≤ ∑ _i : Fin d, ∑ _a : Fin m, t * (2 * Bσ) ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => by
            calc (∫ s in Set.Ico 0 t, _) ≤ ∫ _s in Set.Ico 0 t, (2 * Bσ) ^ 2 :=
                  setIntegral_mono_on (hint_diff2 N z i a) ((integrableOn_const (hs := hfinI) (hC := ENNReal.coe_ne_top)))
                    measurableSet_Ico (fun s hs => by
                      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                      linarith [(abs_sub (steklov1D t N (fun u => sigmaExt t σ u z i a) s)
                        (sigmaExt t σ s z i a)), hstek_ebdd N z s hs i a, hσ_ebdd z s i a])
              _ = t * (2 * Bσ) ^ 2 := by rw [setIntegral_const, smul_eq_mul, hvolI]))
      _ = Mdom := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Mdom]
          push_cast; ring
  have herr_tend : ∀ z, Tendsto (fun N => errZ N z) atTop (nhds 0) := fun z => by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun a _ =>
        steklov1D_L2_tendsto ht0 hBσ_nn (sigmaExt_measurable hσ_meas htT z i a)
          (fun u => hσ_ebdd z u i a) (fun u (hu : ¬ (0 ≤ u ∧ u < t)) => by unfold sigmaExt; rw [if_neg hu, Matrix.zero_apply])))
  have hX₀m : Measurable X₀ := hX₀.mono (hF.1 0 le_rfl) le_rfl
  have hint_err : ∀ N, Integrable (fun ω => errZ N (X₀ ω)) P := fun N =>
    (integrable_const Mdom).mono' ((herr_cont N).measurable.comp hX₀m).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn N _)]; exact herr_bdd N _))
  have htend_boch : Tendsto (fun N => ∫ ω, errZ N (X₀ ω) ∂P) atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => Mdom) (fun N => (hint_err N).aestronglyMeasurable) (integrable_const Mdom)
      (fun N => Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn N _)]; exact herr_bdd N _))
      (Eventually.of_forall (fun ω => herr_tend (X₀ ω)))
  have htend1 : Tendsto (fun N => ∫ ω, (∫ s in Set.Ico 0 t,
      frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) ∂P) atTop (nhds 0) :=
    htend_boch.congr (fun N => integral_congr_ae (Eventually.of_forall (fun ω => (herr_eq N ω).1.symm)))
  have htend2 : Tendsto (fun N => ∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
      ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) ∂P) atTop (nhds 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp htend_boch
    rw [ENNReal.ofReal_zero] at h
    refine h.congr (fun N => ?_)
    dsimp only [Function.comp_def]
    rw [ofReal_integral_eq_lintegral_ofReal (hint_err N)
      (Eventually.of_forall (fun ω => herr_nn N _))]
    exact lintegral_congr (fun ω => (herr_eq N ω).2.symm)
  have hint_all : ∀ N, Integrable (fun ω => ∫ s in Set.Ico 0 t,
      frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) P := fun N =>
    (hint_err N).congr (Eventually.of_forall (fun ω => (herr_eq N ω).1.symm))
  refine ⟨hint_all, htend1, htend2, ?_⟩
  -- Deduce `∫⁻ ofReal (‖(G N).itoSum B - I‖^2) → 0` via `simple_ito_isometry_sub`!
  refine tendsto_lintegral_of_sq P (fun _ _ => norm_nonneg _) ?_
  obtain ⟨_, S, hS_ts, hS_ito⟩ := hI
  rw [ENNReal.tendsto_atTop_zero] at htend2 hS_ts hS_ito ⊢
  intro ε hε
  have hε10 : 0 < ε / 10 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N₀, hN₀⟩ := htend2 (ε / 10) hε10
  obtain ⟨k₁, hk₁⟩ := hS_ts (ε / 10) hε10
  obtain ⟨k₂, hk₂⟩ := hS_ito (ε / 10) hε10
  let k := max k₁ k₂
  refine ⟨N₀, fun N hN => ?_⟩
  have h2norm : ∀ ω, ENNReal.ofReal (‖(G N).itoSum B ω - I ω‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2) +
        2 * ENNReal.ofReal (‖(S k).itoSum B ω - I ω‖ ^ 2) := fun ω => by
    have htri : ‖(G N).itoSum B ω - I ω‖ ≤
        ‖(G N).itoSum B ω - (S k).itoSum B ω‖ + ‖(S k).itoSum B ω - I ω‖ := by
      simpa using norm_add_le ((G N).itoSum B ω - (S k).itoSum B ω) ((S k).itoSum B ω - I ω)
    have hsq : ‖(G N).itoSum B ω - I ω‖ ^ 2 ≤
        2 * ‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2 + 2 * ‖(S k).itoSum B ω - I ω‖ ^ 2 := by
      nlinarith [norm_nonneg ((G N).itoSum B ω - I ω),
        sq_nonneg (‖(G N).itoSum B ω - (S k).itoSum B ω‖ - ‖(S k).itoSum B ω - I ω‖)]
    calc ENNReal.ofReal (‖(G N).itoSum B ω - I ω‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2 +
            2 * ‖(S k).itoSum B ω - I ω‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = 2 * ENNReal.ofReal (‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2) +
            2 * ENNReal.ofReal (‖(S k).itoSum B ω - I ω‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  have h2frob : ∀ ω s, ENNReal.ofReal (frobNorm ((G N).evalAt s ω - (S k).evalAt s ω) ^ 2) ≤
      2 * ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) +
        2 * ENNReal.ofReal (frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2) := fun ω s => by
    have htri : frobNorm ((G N).evalAt s ω - (S k).evalAt s ω) ≤
        frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) + frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) := by
      calc frobNorm ((G N).evalAt s ω - (S k).evalAt s ω)
          = frobNorm (((G N).evalAt s ω - σ s (X₀ ω)) - ((S k).evalAt s ω - σ s (X₀ ω))) := by
            congr 1; ext i a; simp
        _ ≤ _ := frobNorm_sub_le _ _
    have hsq : frobNorm ((G N).evalAt s ω - (S k).evalAt s ω) ^ 2 ≤
        2 * frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2 +
          2 * frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2 := by
      have ha := frobNormA_nonneg ((G N).evalAt s ω - (S k).evalAt s ω)
      have hb := frobNormA_nonneg ((G N).evalAt s ω - σ s (X₀ ω))
      have hc := frobNormA_nonneg ((S k).evalAt s ω - σ s (X₀ ω))
      have h1 : frobNorm ((G N).evalAt s ω - (S k).evalAt s ω) ^ 2 ≤
          (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) +
            frobNorm ((S k).evalAt s ω - σ s (X₀ ω))) ^ 2 := pow_le_pow_left₀ ha htri 2
      nlinarith [sq_nonneg (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) -
        frobNorm ((S k).evalAt s ω - σ s (X₀ ω)))]
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal hsq
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  have hitoSum_m : ∀ (Sp : SimpleAdaptedProcess d m F t), Measurable (Sp.itoSum B) := fun Sp => by
    unfold SimpleAdaptedProcess.itoSum
    exact Finset.measurable_sum Finset.univ (fun j _ => measurable_matApply mΩ
      ((Sp.adapted j).mono (hF.1 _ (Sp.pts_zero ▸ Sp.pts_mono (Fin.zero_le j.castSucc))) le_rfl)
      (bm_inc_measurable hF hB (Sp.pts_zero ▸ Sp.pts_mono (Fin.zero_le j.castSucc))
        (Sp.pts_zero ▸ Sp.pts_mono (Fin.zero_le j.succ))))
  have hm_a : Measurable (fun ω => ENNReal.ofReal (‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp
      ((hitoSum_m (G N)).sub (hitoSum_m (S k))))
  have hiso_le : (∫⁻ ω, ENNReal.ofReal (‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2) ∂P) ≤
      2 * (∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
          ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) ∂P) +
        2 * (∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
          ENNReal.ofReal (frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2)) ∂P) := by
    rw [simple_ito_isometry_sub P hF hB ht0 (G N) (S k)]
    have hinner : ∀ ω, (∫⁻ s in Set.Ico 0 t,
        ENNReal.ofReal (frobNorm ((G N).evalAt s ω - (S k).evalAt s ω) ^ 2)) ≤
        2 * (∫⁻ s in Set.Ico 0 t, ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) +
          2 * (∫⁻ s in Set.Ico 0 t, ENNReal.ofReal (frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2)) :=
      fun ω => by
        have hcongr1 : (∫⁻ s in Set.Ico 0 t,
            ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) =
            ∫⁻ s in Set.Ico 0 t,
              ENNReal.ofReal (frobNorm ((G N).evalAt s ω - sigmaExt t σ s (X₀ ω)) ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by dsimp only [sigmaExt]; rw [if_pos hs])
        have hcongr2 : (∫⁻ s in Set.Ico 0 t,
            ENNReal.ofReal (frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2)) =
            ∫⁻ s in Set.Ico 0 t,
              ENNReal.ofReal (frobNorm ((S k).evalAt s ω - sigmaExt t σ s (X₀ ω)) ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by dsimp only [sigmaExt]; rw [if_pos hs])
        have hm1s : Measurable (fun s =>
            2 * ENNReal.ofReal (frobNorm ((G N).evalAt s ω - sigmaExt t σ s (X₀ ω)) ^ 2)) := by
          refine (ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
            (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun a _ => ?_)))).pow_const 2)).const_mul 2
          have hmG : Measurable (fun s => (G N).evalAt s ω i a) := by
            have : (fun s => (G N).evalAt s ω i a) = fun s => ∑ j : Fin (G N).n,
                if (G N).pts j.castSucc ≤ s ∧ s < (G N).pts j.succ then (G N).val j ω i a else 0 := by
              ext s; unfold SimpleAdaptedProcess.evalAt; simp only [Matrix.sum_apply]; exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl)
            rw [this]; exact Finset.measurable_sum _ (fun j _ => measurable_const.ite
              ((measurableSet_le measurable_const measurable_id).inter
                (measurableSet_lt measurable_id measurable_const)) measurable_const)
          exact (hmG.sub (sigmaExt_measurable hσ_meas htT (X₀ ω) i a)).pow_const 2
        rw [hcongr1, hcongr2, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
          ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top, ← lintegral_add_left hm1s]
        refine setLIntegral_mono' measurableSet_Ico (fun s hs => ?_)
        have hse : sigmaExt t σ s (X₀ ω) = σ s (X₀ ω) := if_pos hs; rw [hse]; exact h2frob ω s
    have hm1ω : Measurable (fun ω => 2 * ∫⁻ s in Set.Ico 0 t,
        ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) := by
      have : (fun ω => 2 * ∫⁻ s in Set.Ico 0 t,
          ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) =
          fun ω => 2 * ENNReal.ofReal (errZ N (X₀ ω)) := by
        ext ω; rw [(herr_eq N ω).2]
      rw [this]
      exact (ENNReal.measurable_ofReal.comp ((herr_cont N).measurable.comp hX₀m)).const_mul 2
    calc _ ≤ ∫⁻ ω, (2 * (∫⁻ s in Set.Ico 0 t,
              ENNReal.ofReal (frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2)) +
            2 * (∫⁻ s in Set.Ico 0 t,
              ENNReal.ofReal (frobNorm ((S k).evalAt s ω - σ s (X₀ ω)) ^ 2))) ∂P :=
          lintegral_mono hinner
      _ = _ := by
          rw [lintegral_add_left hm1ω, lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  calc (∫⁻ ω, ENNReal.ofReal (‖(G N).itoSum B ω - I ω‖ ^ 2) ∂P)
      ≤ 2 * (∫⁻ ω, ENNReal.ofReal (‖(G N).itoSum B ω - (S k).itoSum B ω‖ ^ 2) ∂P) +
          2 * (∫⁻ ω, ENNReal.ofReal (‖(S k).itoSum B ω - I ω‖ ^ 2) ∂P) := by
        refine (lintegral_mono h2norm).trans_eq ?_
        rw [lintegral_add_left (hm_a.const_mul 2),
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * (2 * (ε / 10) + 2 * (ε / 10)) + 2 * (ε / 10) :=
        add_le_add
          (mul_le_mul_right (hiso_le.trans (add_le_add
            (mul_le_mul_right (hN₀ N hN) 2)
            (mul_le_mul_right (hk₁ k (le_max_left _ _)) 2))) 2)
          (mul_le_mul_right (hk₂ k (le_max_right _ _)) 2)
    _ ≤ ε := by
        rcases eq_or_ne ε ⊤ with rfl | hεt
        · exact le_top
        · have hring : 2 * (2 * (ε / 10) + 2 * (ε / 10)) + 2 * (ε / 10) = 10 * (ε / 10) := by
            have h4 : (2 : ENNReal) * (2 * (ε / 10) + 2 * (ε / 10)) + 2 * (ε / 10) =
                (2 * 2 + 2 * 2 + 2) * (ε / 10) := by
              rw [mul_add, ← mul_assoc, ← add_mul, ← add_mul]
            rw [h4]; norm_num
          rw [hring, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Characteristic function of `X₀ + (G N).itoSum B` via backward conditioning on `𝔽_{pts k}`. -/
lemma steklovSimple_charFun {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {B : ℝ → Ω → Euc m} (hB : IsFiltrationBrownianMotion m P F B)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (N : ℕ) (ξ : Euc d) :
    let GN := steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
    (∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + GN.itoSum B ω) ξ) * Complex.I) ∂P) =
      ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) *
          ↑(∫ s in Set.Ico 0 t, ‖matApply ((GN.evalAt s ω).transpose) ξ‖ ^ 2)) ∂P := by
  intro GN
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
  -- Every `GN.val j` is `F 0`-measurable!
  have hval_F0 : ∀ j : Fin (N + 1),
      @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F 0) inferInstance (GN.val j) := fun j => by
    let Jsh := Set.Ico (((j : ℝ) - 1) * h) ((j : ℝ) * h)
    have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    have hcont : ∀ i a, Continuous (fun z : Euc d =>
        h⁻¹ * ∫ u in Jsh, sigmaExt t σ u z i a) := fun i a => by
      refine continuous_const.mul (Metric.continuous_iff.mpr (fun z ε hε => ?_))
      let K := C + 1; have hK : 0 < K := by positivity
      refine ⟨(ε / (h * K)) ^ (1 / β), Real.rpow_pos_of_pos (div_pos hε (mul_pos hh hK)) _,
        fun z' hz' => ?_⟩
      rw [dist_eq_norm] at hz'; rw [Real.dist_eq]
      let Bσ := Real.sqrt ((d : ℝ) * C)
      have hintw : ∀ w, IntegrableOn (fun u => sigmaExt t σ u w i a) Jsh volume := fun w =>
        (integrableOn_const (C := Bσ) (hs := hfinJ) (hC := ENNReal.coe_ne_top)).mono'
          (sigmaExt_measurable hσ_meas htT w i a).aestronglyMeasurable
          (Eventually.of_forall (fun u => by
            rw [Real.norm_eq_abs]; unfold sigmaExt; split_ifs with hu
            · exact (entry_abs_le_frobNormA _ i a).trans
                (frobNormA_le_of_diffMatrixA hC.le (fun y =>
                  (hellip u ⟨hu.1, hu.2.le.trans htT⟩ w y).2))
            · rw [Matrix.zero_apply, abs_zero]; positivity))
      rw [← integral_sub (hintw z') (hintw z)]
      calc |∫ u in Jsh, (sigmaExt t σ u z' i a - sigmaExt t σ u z i a)|
          ≤ ∫ u in Jsh, ‖sigmaExt t σ u z' i a - sigmaExt t σ u z i a‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ _u in Jsh, C * ‖z' - z‖ ^ β :=
            setIntegral_mono_on ((hintw z').sub (hintw z)).norm ((integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top)))
              measurableSet_Ico (fun u _ => by
                rw [Real.norm_eq_abs]; unfold sigmaExt; split_ifs with hu
                · exact (entry_abs_le_frobNormA _ i a).trans
                    (hhold u ⟨hu.1, hu.2.le.trans htT⟩ z' z)
                · rw [Matrix.zero_apply, sub_self, abs_zero]; positivity)
        _ = h * (C * ‖z' - z‖ ^ β) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
              show (j : ℝ) * h - ((j : ℝ) - 1) * h = h by ring, ENNReal.toReal_ofReal hh.le]
        _ < ε := by
            have hlt : ‖z' - z‖ ^ β < ε / (h * K) := by
              rcases eq_or_lt_of_le (norm_nonneg (z' - z)) with h0 | h0
              · rw [← h0, Real.zero_rpow hβ0.ne']; positivity
              · calc ‖z' - z‖ ^ β < ((ε / (h * K)) ^ (1 / β)) ^ β := Real.rpow_lt_rpow h0.le hz' hβ0
                  _ = ε / (h * K) := by
                      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
            have hnn : 0 ≤ ‖z' - z‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
            calc h * (C * ‖z' - z‖ ^ β) ≤ (h * K) * ‖z' - z‖ ^ β := by dsimp [K]; nlinarith
              _ < (h * K) * (ε / (h * K)) := mul_lt_mul_of_pos_left hlt (mul_pos hh hK)
              _ = ε := mul_div_cancel₀ ε (mul_pos hh hK).ne'
    let _ : MeasurableSpace Ω := F 0
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun a =>
      (hcont i a).measurable.comp hX₀))
  let Ssum : ℕ → Ω → Euc d := fun k ω =>
    X₀ ω + ∑ j : Fin (N + 1), if (j : ℕ) < k then
      matApply (GN.val j ω) (B (GN.pts j.succ) ω - B (GN.pts j.castSucc) ω) else 0
  let grem : ℕ → Ω → ℝ := fun k ω =>
    ∑ j : Fin (N + 1), if k ≤ (j : ℕ) then
      (h / 2) * ‖matApply ((GN.val j ω).transpose) ξ‖ ^ 2 else 0
  let Jval : ℕ → ℂ := fun k =>
    ∫ ω, Complex.exp (↑(inner ℝ (Ssum k ω) ξ) * Complex.I) *
      Complex.exp (-(grem k ω : ℂ)) ∂P
  have hpts_nn : ∀ j : Fin (N + 2), 0 ≤ GN.pts j := fun j => by
    change 0 ≤ (j : ℝ) * h; positivity
  have hSsum_m : ∀ (k : ℕ) (hk : k ≤ N + 1),
      @Measurable Ω (Euc d) (F (GN.pts ⟨k, Nat.lt_succ_of_le hk⟩)) inferInstance (Ssum k) := by
    intro k hk
    let tk := GN.pts ⟨k, Nat.lt_succ_of_le hk⟩
    let _ : MeasurableSpace Ω := F tk
    refine (hX₀.mono (hF.2.1 0 tk le_rfl (hpts_nn _)) le_rfl).add
      (Finset.measurable_sum _ (fun j _ => ?_))
    by_cases hj : (j : ℕ) < k
    · simp only [hj, ↓reduceIte]
      have hle1 : F 0 ≤ F tk := hF.2.1 0 tk le_rfl (hpts_nn _)
      have hle2 : F (GN.pts j.succ) ≤ F tk :=
        hF.2.1 _ _ (hpts_nn _) (GN.pts_mono (Fin.le_def.mpr hj))
      have hle3 : F (GN.pts j.castSucc) ≤ F tk :=
        hF.2.1 _ _ (hpts_nn _) (GN.pts_mono (Fin.le_def.mpr hj.le))
      have hmV : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F tk) inferInstance (GN.val j) :=
        (hval_F0 j).mono hle1 le_rfl
      have hmB : @Measurable Ω (Euc m) (F tk) inferInstance
          (fun ω => B (GN.pts j.succ) ω - B (GN.pts j.castSucc) ω) :=
        ((hB.2.1 _ (hpts_nn _)).mono hle2 le_rfl).sub ((hB.2.1 _ (hpts_nn _)).mono hle3 le_rfl)
      exact measurable_matApply (F tk) hmV hmB
    · simp only [hj, ↓reduceIte]; exact measurable_const
  have hstep_J : ∀ (k : ℕ), k < N + 1 → Jval (k + 1) = Jval k := fun k hk => by
    let jk : Fin (N + 1) := ⟨k, hk⟩
    have htk_nn : 0 ≤ GN.pts jk.castSucc := hpts_nn _
    have hdiff_pts : GN.pts jk.succ - GN.pts jk.castSucc = h := by
      change ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h; push_cast; ring
    have htk_lt : GN.pts jk.castSucc < GN.pts jk.succ := by linarith
    have hg_m : @Measurable Ω ℝ (F (GN.pts jk.castSucc)) inferInstance (grem (k + 1)) := by
      let _ : MeasurableSpace Ω := F (GN.pts jk.castSucc)
      refine Finset.measurable_sum _ (fun j _ => ?_)
      by_cases hj : k + 1 ≤ (j : ℕ)
      · simp only [hj, ↓reduceIte]
        have hmV : @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (GN.pts jk.castSucc))
            inferInstance (GN.val j) :=
          (hval_F0 j).mono (hF.2.1 0 _ le_rfl htk_nn) le_rfl
        have hmM : @Measurable Ω (Euc m) (F (GN.pts jk.castSucc)) inferInstance
            (fun ω => matApply (GN.val j ω).transpose ξ) :=
          measurable_matApply (F (GN.pts jk.castSucc)) (M := fun ω => (GN.val j ω).transpose)
            (by let _ : MeasurableSpace Ω := F (GN.pts jk.castSucc)
                exact measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun i =>
                  (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hmV))))
            (@measurable_const (Euc d) Ω _ (F (GN.pts jk.castSucc)) ξ)
        exact measurable_const.mul ((continuous_norm.pow 2).measurable.comp hmM)
      · simp only [hj, ↓reduceIte]; exact measurable_const
    have hg_nn : ∀ ω, 0 ≤ grem (k + 1) ω := fun ω =>
      Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    obtain ⟨Mjk, hMjk⟩ := GN.bounded jk
    have hbdd_jk : ∃ K : ℝ, ∀ ω i a, |GN.val jk ω i a| ≤ K :=
      ⟨Mjk, fun ω i a => (entry_abs_le_frobNormA _ i a).trans (hMjk ω)⟩
    have hSsplit : ∀ ω, Ssum (k + 1) ω = Ssum k ω +
        matApply (GN.val jk ω) (B (GN.pts jk.succ) ω - B (GN.pts jk.castSucc) ω) := fun ω => by
      dsimp only [Ssum]; rw [add_assoc]; congr 1
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ jk),
        ← Finset.sum_erase_add Finset.univ (fun j : Fin (N + 1) => if (j : ℕ) < k then _ else 0)
          (Finset.mem_univ jk)]
      simp only [jk, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, add_zero]
      congr 1; refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : (j : ℕ) ≠ k := fun h' => (Finset.ne_of_mem_erase hj) (Fin.ext h')
      have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
      by_cases h' : (j : ℕ) < k
      · rw [if_pos (this.mpr h'), if_pos h']
      · rw [if_neg (fun h'' => h' (this.mp h'')), if_neg h']
    have hgsplit : ∀ ω, grem (k + 1) ω + (h / 2) * ‖matApply (GN.val jk ω).transpose ξ‖ ^ 2 =
        grem k ω := fun ω => by
      dsimp only [grem]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ jk),
        ← Finset.sum_erase_add Finset.univ (fun j : Fin (N + 1) => if k ≤ (j : ℕ) then _ else 0)
          (Finset.mem_univ jk)]
      have h1 : ¬ k + 1 ≤ (jk : ℕ) := by change ¬ k + 1 ≤ k; omega
      have h2 : k ≤ (jk : ℕ) := le_rfl
      rw [if_neg h1, if_pos h2, add_zero]; congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : (j : ℕ) ≠ k := fun h' => (Finset.ne_of_mem_erase hj) (Fin.ext h')
      have : k + 1 ≤ (j : ℕ) ↔ k ≤ (j : ℕ) := by omega
      by_cases h' : k ≤ (j : ℕ)
      · rw [if_pos (this.mpr h'), if_pos h']
      · rw [if_neg (fun h'' => h' (this.mp h'')), if_neg h']
    have hstep := indep_gaussian_charFun_step P (hF.1 _ htk_nn) (hSsum_m k (Nat.le_of_lt hk))
      (GN.adapted jk) (bm_inc_measurable hF hB htk_nn (hpts_nn _))
      (hB.2.2.2.1 _ _ htk_nn htk_lt.le) hh
      (fun η => (bm_inc_charFun hF hB htk_nn htk_lt η).trans (by rw [hdiff_pts]; simp only [Complex.ofReal_div, Complex.ofReal_ofNat]))
      (fun M ξ' => (bm_inc_charFun_mat hF hB htk_nn htk_lt M ξ').trans (by rw [hdiff_pts]; simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; rfl))
      hg_m hg_nn hbdd_jk ξ
    dsimp only [Jval]
    simp_rw [hSsplit]
    refine hstep.trans (integral_congr_ae (Eventually.of_forall (fun ω => ?_)))
    dsimp only; congr 2; rw [← hgsplit ω]; rfl
  have hchain : ∀ k ≤ N + 1, Jval k = Jval 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (hstep_J k hk).trans (ih (Nat.le_of_lt hk))
  have htop : Jval (N + 1) =
      ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + GN.itoSum B ω) ξ) * Complex.I) ∂P := by
    dsimp only [Jval]; refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
    have hs : Ssum (N + 1) ω = X₀ ω + GN.itoSum B ω := by
      dsimp only [Ssum]; unfold SimpleAdaptedProcess.itoSum
      congr 1; exact Finset.sum_congr rfl (fun j _ => if_pos j.2)
    have hg : grem (N + 1) ω = 0 :=
      Finset.sum_eq_zero (fun j _ => if_neg (Nat.not_le_of_lt j.2))
    dsimp only; rw [hs, hg, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  have hbot : Jval 0 = ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
      Complex.exp (-((1 / 2 : ℝ) : ℂ) *
        ↑(∫ s in Set.Ico 0 t, ‖matApply ((GN.evalAt s ω).transpose) ξ‖ ^ 2)) ∂P := by
    dsimp only [Jval]; refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
    have hs : Ssum 0 ω = X₀ ω := by
      dsimp only [Ssum]; simp only [not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    have hstrict_pts : StrictMono GN.pts := fun j₁ j₂ h12 =>
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hh
    have hpw_int : (∫ s in Set.Ico 0 t, ‖matApply ((GN.evalAt s ω).transpose) ξ‖ ^ 2) =
        ∑ j : Fin (N + 1), h * ‖matApply ((GN.val j ω).transpose) ξ‖ ^ 2 := by
      refine (mesh_piecewise_integral GN.pts_zero GN.pts_last hstrict_pts
        (fun j => ‖matApply ((GN.val j ω).transpose) ξ‖ ^ 2) (fun j s hs => ?_)).trans ?_
      · have hev : GN.evalAt s ω = GN.val j ω := by
          unfold SimpleAdaptedProcess.evalAt
          have hs' : GN.pts j.castSucc ≤ s ∧ s < GN.pts j.succ := hs
          rw [Finset.sum_eq_single j, if_pos hs']
          · intro j' _ hne; refine if_neg (fun h' => ?_)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hle : GN.pts j'.succ ≤ GN.pts j.castSucc := GN.pts_mono (Fin.le_def.mpr hlt)
              linarith [h'.2, hs.1]
            · have hle : GN.pts j.succ ≤ GN.pts j'.castSucc := GN.pts_mono (Fin.le_def.mpr hgt)
              linarith [hs.2, h'.1]
          · intro h'; exact (h' (Finset.mem_univ j)).elim
        rw [hev]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; change ((j.1 + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h; push_cast; ring
    have hg : -(grem 0 ω : ℂ) = -((1 / 2 : ℝ) : ℂ) *
        ↑(∫ s in Set.Ico 0 t, ‖matApply ((GN.evalAt s ω).transpose) ξ‖ ^ 2) := by
      rw [hpw_int]; dsimp only [grem]
      simp only [Nat.zero_le, ↓reduceIte, Complex.ofReal_sum, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
    dsimp only; rw [hs, hg]
  rw [← htop, hchain (N + 1) le_rfl, hbot]

/-- Convergence of the RHS of `steklovSimple_charFun` as `N → ∞`. -/
lemma setIntegral_Ico_cs {t : ℝ} (ht0 : 0 < t) {f : ℝ → ℝ}
    (hf1 : IntegrableOn f (Set.Ico 0 t) volume)
    (hf2 : IntegrableOn (fun s => f s ^ 2) (Set.Ico 0 t) volume) :
    (∫ s in Set.Ico 0 t, f s) ≤ Real.sqrt (t * ∫ s in Set.Ico 0 t, f s ^ 2) := by
  have hfinI : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  let c := (∫ s in Set.Ico 0 t, f s) / t
  have hnn : 0 ≤ ∫ s in Set.Ico 0 t, (f s - c) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hfn : ∀ s, (f s - c) ^ 2 = (f s ^ 2 - 2 * c * f s) + c ^ 2 := fun _ => by ring
  simp_rw [hfn] at hnn
  have hi_sub : Integrable (fun s => f s ^ 2 - 2 * c * f s) (volume.restrict (Set.Ico 0 t)) :=
    hf2.sub (hf1.const_mul (2 * c))
  have hi_c : Integrable (fun _ => c ^ 2) (volume.restrict (Set.Ico 0 t)) :=
    integrableOn_const (hs := hfinI) (hC := ENNReal.coe_ne_top)
  rw [integral_add hi_sub hi_c, integral_sub hf2 (hf1.const_mul (2 * c)),
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le] at hnn
  have hct : c * t = ∫ s in Set.Ico 0 t, f s := div_mul_cancel₀ _ ht0.ne'
  have hmul := mul_nonneg ht0.le hnn
  exact Real.le_sqrt_of_sq_le (by nlinarith [hct])

lemma avgDiff_quad_integral {T C : ℝ} (hC : 0 < C) {d m : ℕ}
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (ξ z : Euc d) :
    t * inner ℝ (matApply (avgDiff σ t z) ξ) ξ =
      ∫ s in Set.Ico 0 t, ‖matApply ((σ s z).transpose) ξ‖ ^ 2 := by
  let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
  have hquad : ∀ M : Matrix (Fin d) (Fin m) ℝ,
      ‖matApply M.transpose ξ‖ ^ 2 = inner ℝ (matApply (diffMatrix M) ξ) ξ := fun M => by
    rw [← real_inner_self_eq_norm_sq]
    have hadj : inner ℝ (matApply M.transpose ξ) (matApply M.transpose ξ) =
        inner ℝ ξ (matApply M (matApply M.transpose ξ)) :=
      inner_matApplyA_transpose M.transpose ξ (matApply M.transpose ξ)
    rw [hadj, real_inner_comm]; congr 1; ext i
    change (M.mulVec (M.transpose.mulVec ξ.ofLp)) i = ((M * M.transpose).mulVec ξ.ofLp) i
    rw [Matrix.mulVec_mulVec]
  simp_rw [hquad]
  have hfinI : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hint_ij : ∀ i j, IntegrableOn (fun s => diffMatrix (σ s z) i j) (Set.Ico 0 t) volume :=
    fun i j => by
      have hms : ∀ k l, Measurable (fun s => sigmaExt t σ s z k l) :=
        fun k l => sigmaExt_measurable hσ_meas htT z k l
      have hmd : Measurable (fun s => diffMatrix (sigmaExt t σ s z) i j) := by
        change Measurable (fun s => ∑ a : Fin m, sigmaExt t σ s z i a * sigmaExt t σ s z j a)
        exact Finset.measurable_sum Finset.univ (fun a _ => (hms i a).mul (hms j a))
      refine ((integrableOn_const (C := Bσ ^ 2) (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono'
        hmd.aestronglyMeasurable (Eventually.of_forall (fun s => by
          rw [Real.norm_eq_abs]
          calc |diffMatrix (sigmaExt t σ s z) i j|
              ≤ frobNorm (diffMatrix (sigmaExt t σ s z)) := entry_abs_le_frobNormA _ i j
            _ ≤ frobNorm (sigmaExt t σ s z) * frobNorm (sigmaExt t σ s z).transpose :=
                frobNormA_mul_le _ _
            _ = frobNorm (sigmaExt t σ s z) ^ 2 := by
                change _ * frobNormA (sigmaExt t σ s z).transpose = _
                rw [frobNormA_transpose, sq]; rfl
            _ ≤ Bσ ^ 2 := pow_le_pow_left₀ (frobNormA_nonneg _) (by
                by_cases hs : 0 ≤ s ∧ s < t
                · have hse : sigmaExt t σ s z = σ s z := if_pos hs; rw [hse]
                  exact frobNormA_le_of_diffMatrixA hC.le
                    (fun y => (hellip s ⟨hs.1, hs.2.le.trans htT⟩ z y).2)
                · have hse : sigmaExt t σ s z = 0 := if_neg hs; rw [hse]
                  exact (frobNormA_zero (d := d) (m := m)).trans_le (by positivity)) 2))).congr
        (ae_restrict_of_forall_mem measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by
          dsimp only [sigmaExt]; rw [if_pos hs]))
  have hexp_in : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      inner ℝ (matApply A ξ) ξ = ∑ i : Fin d, ∑ j : Fin d, (ξ.ofLp i * ξ.ofLp j) * A i j :=
    fun A => by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl (fun i _ => ?_)
      change ξ.ofLp i * (∑ j : Fin d, A i j * ξ.ofLp j) = _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [hexp_in]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (hint_ij i j).const_mul _)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => (hint_ij i j).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul]
  have hav : avgDiff σ t z i j = t⁻¹ * ∫ s in Set.Ico 0 t, diffMatrix (σ s z) i j := rfl
  rw [hav]; have : t ≠ 0 := ht0.ne'; field_simp

lemma steklovSimple_evalAt_frob_le {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (N : ℕ) (ω : Ω) {s : ℝ} (hs : s ∈ Set.Ico 0 t) :
    frobNorm ((steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N).evalAt s ω) ≤
      ((d * m : ℕ) : ℝ) * Real.sqrt ((d : ℝ) * C) + Real.sqrt ((d : ℝ) * C) := by
  let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
  have hent : ∀ i a,
      |(steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N).evalAt s ω i a| ≤ Bσ :=
    fun i a => by
      rw [steklovSimple_evalAt_eq hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N hs]
      obtain ⟨j₀, hj₀, hun⟩ := steklov1D_bin_unique ht0 N hs
      let h := t / ((N + 1 : ℕ) : ℝ)
      have hh : 0 < h := div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
      let Jsh := Set.Ico (((j₀ : ℝ) - 1) * h) ((j₀ : ℝ) * h)
      have hfinJ : volume Jsh ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
      have hval : steklov1D t N (fun u => sigmaExt t σ u (X₀ ω) i a) s =
          h⁻¹ * ∫ u in Jsh, sigmaExt t σ u (X₀ ω) i a := by
        unfold steklov1D; rw [Finset.sum_eq_single j₀, if_pos hj₀]
        · intro j _ hne; rw [if_neg (fun h' => hne (hun j h'))]
        · intro h'; exact (h' (Finset.mem_univ j₀)).elim
      rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hpw : ∀ u, ‖sigmaExt t σ u (X₀ ω) i a‖ ≤ Bσ := fun u => by
        rw [Real.norm_eq_abs]
        by_cases hu : 0 ≤ u ∧ u < t
        · have hse : sigmaExt t σ u (X₀ ω) = σ u (X₀ ω) := if_pos hu; rw [hse]
          exact (entry_abs_le_frobNormA _ i a).trans
            (frobNormA_le_of_diffMatrixA hC.le (fun y => (hellip u ⟨hu.1, hu.2.le.trans htT⟩ _ y).2))
        · have hse : sigmaExt t σ u (X₀ ω) = 0 := if_neg hu; rw [hse, Matrix.zero_apply, abs_zero]
          exact Real.sqrt_nonneg _
      have hfi : IntegrableOn (fun u => ‖sigmaExt t σ u (X₀ ω) i a‖) Jsh volume :=
        (integrableOn_const (C := Bσ) (hs := hfinJ) (hC := ENNReal.coe_ne_top)).mono'
          (sigmaExt_measurable hσ_meas htT (X₀ ω) i a).norm.aestronglyMeasurable
          (Eventually.of_forall (fun u => by rw [Real.norm_eq_abs, abs_norm]; exact hpw u))
      have hle : |∫ u in Jsh, sigmaExt t σ u (X₀ ω) i a| ≤ h * Bσ :=
        ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
          ((setIntegral_mono_on hfi (integrableOn_const (hs := hfinJ) (hC := ENNReal.coe_ne_top))
            measurableSet_Ico (fun u _ => hpw u)).trans_eq (by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
                show (j₀ : ℝ) * h - ((j₀ : ℝ) - 1) * h = h by ring, ENNReal.toReal_ofReal hh.le]))
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)).trans_eq
        (inv_mul_cancel_left₀ hh.ne' Bσ)
  unfold frobNorm
  calc Real.sqrt (∑ i : Fin d, ∑ a : Fin m, _)
      ≤ Real.sqrt (∑ _i : Fin d, ∑ _a : Fin m, Bσ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ =>
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hent i a) 2))))
    _ ≤ ((d * m : ℕ) : ℝ) * Bσ + Bσ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        have h1 : Real.sqrt ((d : ℝ) * (m : ℝ)) ≤ ((d * m : ℕ) : ℝ) + 1 := by
          set x : ℝ := ((d * m : ℕ) : ℝ)
          have hx : 0 ≤ x := Nat.cast_nonneg _
          rw [show (d : ℝ) * (m : ℝ) = x by dsimp [x]; push_cast; rfl]
          exact (Real.sqrt_le_sqrt (show x ≤ (x + 1) ^ 2 by nlinarith)).trans_eq
            (Real.sqrt_sq (by linarith))
        have hB : 0 ≤ Bσ := Real.sqrt_nonneg _
        have hm1 := mul_le_mul_of_nonneg_right h1 hB
        linarith

/-- Generic pointwise bound on the RHS charFun difference for ANY simple adapted process `Sp`. -/
lemma simple_rhs_pw_bound {d m : ℕ} {T C : ℝ} (hC : 0 < C)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (ξ z : Euc d)
    (ev : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (hm_ev : ∀ i a, Measurable (fun s => ev s i a))
    (hev_bdd : ∀ s ∈ Set.Ico 0 t,
      frobNorm (ev s) ≤ ((d * m : ℕ) : ℝ) * Real.sqrt ((d : ℝ) * C) + Real.sqrt ((d : ℝ) * C)) :
    let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
    let K0 : ℝ := (((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) * ‖ξ‖ ^ 2 + 1
    ‖Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) *
          ↑(∫ s in Set.Ico 0 t, ‖matApply ((ev s).transpose) ξ‖ ^ 2)) -
      Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) *
          ↑(inner ℝ (matApply (avgDiff σ t z) ξ) ξ))‖ ≤
    K0 * Real.sqrt (t * ∫ s in Set.Ico 0 t, frobNorm (ev s - σ s z) ^ 2) := by
  intro Bσ K0
  have hBσ_nn : 0 ≤ Bσ := Real.sqrt_nonneg _
  have hK0 : 0 < K0 := by positivity
  have hmat_norm : ∀ M : Matrix (Fin d) (Fin m) ℝ, ‖matApply M.transpose ξ‖ ≤ frobNorm M * ‖ξ‖ :=
    fun M => (matApplyA_norm_le M.transpose ξ).trans_eq (by rw [frobNormA_transpose]; rfl)
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrw1 : -((1 / 2 : ℝ) : ℂ) * ↑(∫ s in Set.Ico 0 t, ‖matApply ((ev s).transpose) ξ‖ ^ 2) =
      -↑((1 / 2 : ℝ) * ∫ s in Set.Ico 0 t, ‖matApply ((ev s).transpose) ξ‖ ^ 2) := by
    push_cast; ring
  have hrw2 : -((t / 2 : ℝ) : ℂ) * ↑(inner ℝ (matApply (avgDiff σ t z) ξ) ξ) =
      -↑((1 / 2 : ℝ) * ∫ s in Set.Ico 0 t, ‖matApply ((σ s z).transpose) ξ‖ ^ 2) := by
    rw [← avgDiff_quad_integral hC hσ_meas hellip ht0 htT ξ z]; push_cast; ring
  rw [hrw1, hrw2]
  refine (norm_cexp_neg_sub_le
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))).trans ?_
  have hfinI : volume (Set.Ico 0 t) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hσ_frob : ∀ s ∈ Set.Ico 0 t, frobNorm (σ s z) ≤ Bσ := fun s hs =>
    frobNormA_le_of_diffMatrixA hC.le (fun y => (hellip s ⟨hs.1, hs.2.le.trans htT⟩ z y).2)
  have hi1 : IntegrableOn (fun s => ‖matApply ((ev s).transpose) ξ‖ ^ 2) (Set.Ico 0 t) volume :=
    (integrableOn_const (C := ((((d * m : ℕ) : ℝ) * Bσ + Bσ) * ‖ξ‖) ^ 2)
      (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono'
      ((continuous_norm.pow 2).measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_lambda _ (fun a => Finset.measurable_sum Finset.univ (fun i _ =>
          (hm_ev i a).mul measurable_const))))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hmat_norm _).trans (mul_le_mul_of_nonneg_right (hev_bdd s hs) (norm_nonneg _))) 2))
  have hi2 : IntegrableOn (fun s => ‖matApply ((σ s z).transpose) ξ‖ ^ 2) (Set.Ico 0 t) volume :=
    ((integrableOn_const (C := (Bσ * ‖ξ‖) ^ 2) (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono'
      ((continuous_norm.pow 2).measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_lambda _ (fun a => Finset.measurable_sum Finset.univ (fun i _ =>
          (sigmaExt_measurable hσ_meas htT z i a).mul (measurable_const (a := ξ.ofLp i))))))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
        change ‖‖matApply ((sigmaExt t σ s z).transpose) ξ‖ ^ 2‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hse : sigmaExt t σ s z = σ s z := if_pos hs; rw [hse]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hmat_norm _).trans (mul_le_mul_of_nonneg_right (hσ_frob s hs) (norm_nonneg _))) 2))).congr
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by
        change ‖matApply ((sigmaExt t σ s z).transpose) ξ‖ ^ 2 = _
        have hse : sigmaExt t σ s z = σ s z := if_pos hs; rw [hse]))
  have hmdiff : Measurable (fun s => frobNorm (ev s - sigmaExt t σ s z)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ (fun i _ =>
      Finset.measurable_sum Finset.univ (fun a _ =>
        ((hm_ev i a).sub (sigmaExt_measurable hσ_meas htT z i a)).pow_const 2)))
  have hif : IntegrableOn (fun s => frobNorm (ev s - σ s z)) (Set.Ico 0 t) volume :=
    ((integrableOn_const (C := ((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ)
      (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono' hmdiff.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
        have hse : sigmaExt t σ s z = σ s z := if_pos hs
        have hnn_f : 0 ≤ frobNorm (ev s - sigmaExt t σ s z) := frobNormA_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn_f, hse]
        linarith [frobNorm_sub_le (ev s) (σ s z), hev_bdd s hs, hσ_frob s hs]))).congr
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by
        dsimp only [sigmaExt]; rw [if_pos hs]))
  have hif2 : IntegrableOn (fun s => frobNorm (ev s - σ s z) ^ 2) (Set.Ico 0 t) volume :=
    ((integrableOn_const (C := (((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) ^ 2)
      (hs := hfinI) (hC := ENNReal.coe_ne_top)).mono' (hmdiff.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s hs => by
        have hse : sigmaExt t σ s z = σ s z := if_pos hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hse]
        exact pow_le_pow_left₀ (frobNormA_nonneg _)
          (calc frobNorm (ev s - σ s z) ≤ frobNorm (ev s) + frobNorm (σ s z) := frobNorm_sub_le _ _
            _ ≤ (((d * m : ℕ) : ℝ) * Bσ + Bσ) + Bσ := add_le_add (hev_bdd s hs) (hσ_frob s hs)
            _ = ((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ := by ring) 2))).congr
      (ae_restrict_of_forall_mem measurableSet_Ico (fun s (hs : 0 ≤ s ∧ s < t) => by
        dsimp only [sigmaExt]; rw [if_pos hs]))
  have hcs := setIntegral_Ico_cs ht0 hif hif2
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← integral_sub hi1 hi2]
  calc (1 / 2 : ℝ) * |∫ s in Set.Ico 0 t, _|
      ≤ (1 / 2 : ℝ) * ∫ s in Set.Ico 0 t,
          ‖‖matApply ((ev s).transpose) ξ‖ ^ 2 - ‖matApply ((σ s z).transpose) ξ‖ ^ 2‖ :=
        mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ s in Set.Ico 0 t, (2 * K0) * frobNorm (ev s - σ s z) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on ((hi1.sub hi2).norm.congr (Eventually.of_forall (fun _ => rfl)))
          (hif.const_mul (2 * K0)) measurableSet_Ico (fun s hs => by
            rw [Real.norm_eq_abs]
            set u := matApply ((ev s).transpose) ξ
            set v := matApply ((σ s z).transpose) ξ
            have h1 : ‖u‖ + ‖v‖ ≤ (((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) * ‖ξ‖ := by
              linarith [(hmat_norm (ev s)).trans (mul_le_mul_of_nonneg_right (hev_bdd s hs) (norm_nonneg _)),
                (hmat_norm (σ s z)).trans (mul_le_mul_of_nonneg_right (hσ_frob s hs) (norm_nonneg _))]
            have h2 : |‖u‖ - ‖v‖| ≤ frobNorm (ev s - σ s z) * ‖ξ‖ := by
              refine (abs_norm_sub_norm_le u v).trans ?_
              have hsub : u - v = matApply ((ev s - σ s z).transpose) ξ := by
                ext a; change (matApply (ev s).transpose ξ).ofLp a -
                  (matApply (σ s z).transpose ξ).ofLp a = _
                simp [matApply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
              rw [hsub]; exact hmat_norm _
            calc |‖u‖ ^ 2 - ‖v‖ ^ 2| = (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| := by
                  rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring,
                    abs_mul, abs_of_nonneg (by positivity)]
              _ ≤ ((((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) * ‖ξ‖) * (frobNorm (ev s - σ s z) * ‖ξ‖) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = ((((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) * ‖ξ‖ ^ 2) * frobNorm (ev s - σ s z) := by ring
              _ ≤ (2 * K0) * frobNorm (ev s - σ s z) :=
                  mul_le_mul_of_nonneg_right
                    (by dsimp [K0]; nlinarith [sq_nonneg ‖ξ‖, hBσ_nn])
                    (frobNormA_nonneg _))) (by norm_num)
    _ = K0 * ∫ s in Set.Ico 0 t, frobNorm (ev s - σ s z) := by rw [integral_const_mul]; ring
    _ ≤ K0 * Real.sqrt (t * ∫ s in Set.Ico 0 t, frobNorm (ev s - σ s z) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hK0.le

lemma steklovSimple_rhs_pw {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (ξ : Euc d) :
    let G := fun N => steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ (N : ℕ) (ω : Ω),
      ‖Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) *
            ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2)) -
        Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
          Complex.exp (-((t / 2 : ℝ) : ℂ) *
            ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ))‖ ≤
      K0 * Real.sqrt (t * ∫ s in Set.Ico 0 t,
        frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) := by
  intro G
  let Bσ : ℝ := Real.sqrt ((d : ℝ) * C)
  refine ⟨(((d * m : ℕ) : ℝ) * Bσ + 2 * Bσ) * ‖ξ‖ ^ 2 + 1, by positivity, fun N ω => ?_⟩
  refine simple_rhs_pw_bound hC hσ_meas hellip ht0 htT ξ (X₀ ω) (fun s => (G N).evalAt s ω)
    (fun i a => ?_)
    (fun s hs => steklovSimple_evalAt_frob_le hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N ω hs)
  have hfn : (fun s => (G N).evalAt s ω i a) = fun s => ∑ j : Fin (G N).n,
      if (G N).pts j.castSucc ≤ s ∧ s < (G N).pts j.succ then (G N).val j ω i a else 0 := by
    ext s; unfold SimpleAdaptedProcess.evalAt; rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  rw [hfn]
  exact Finset.measurable_sum Finset.univ (fun j _ => measurable_const.ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const)

lemma steklovSimple_rhs_tendsto {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → MeasurableSpace Ω} (hF : IsAdmissibleFiltration P F)
    {T C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    {σ : ℝ → Euc d → Matrix (Fin d) (Fin m) ℝ}
    (hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a))
    (hellip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
      inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2)
    (hhold : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Euc d,
      frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β)
    {X₀ : Ω → Euc d} (hX₀ : @Measurable Ω (Euc d) (F 0) inferInstance X₀)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hG_int : ∀ N : ℕ, Integrable (fun ω => ∫ s in Set.Ico 0 t,
      frobNorm ((steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N).evalAt s ω -
        σ s (X₀ ω)) ^ 2) P)
    (hG_boch : Tendsto (fun N : ℕ => ∫ ω, (∫ s in Set.Ico 0 t,
      frobNorm ((steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N).evalAt s ω -
        σ s (X₀ ω)) ^ 2) ∂P) atTop (nhds 0))
    (ξ : Euc d) :
    let G := fun N => steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
    Tendsto (fun N =>
      ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) *
          ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2)) ∂P)
      atTop (nhds (∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) *
          ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ)) ∂P)) := by
  intro G
  have hX₀m : Measurable X₀ := hX₀.mono (hF.1 0 le_rfl) le_rfl
  have hc_exp : Continuous (fun x : Euc d => Complex.exp (↑(inner ℝ x ξ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  -- Bound difference pointwise by `Kξ * √(∫_{Ico 0 t} frobNorm (G_N - σ)^2)` and use Jensen!
  obtain ⟨K0, hK0, hpw_R⟩ := steklovSimple_rhs_pw hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT ξ
  -- Conclude `hR_conv` using `√x ≤ η + η⁻¹ * x` and `hG_boch → 0`!
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (3 * K0)
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hG_boch) (η ^ 2 / t) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hbochN : (∫ ω, (∫ s in Set.Ico 0 t,
      frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) ∂P) < η ^ 2 / t := by
    have := hN₀ N hN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _)))]
      at this
    exact this
  have hpw_lin : ∀ ω, ‖Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) *
          ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2)) -
      Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) *
          ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ))‖ ≤
      K0 * η + (K0 * η⁻¹ * t) *
        (∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) := fun ω => by
    refine (hpw_R N ω).trans ?_
    set r := ∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2
    have hr : 0 ≤ r := integral_nonneg (fun _ => sq_nonneg _)
    have hsr : Real.sqrt (t * r) ≤ η + η⁻¹ * (t * r) := by
      have h1 : 2 * η * Real.sqrt (t * r) ≤ η ^ 2 + (Real.sqrt (t * r)) ^ 2 := by
        nlinarith [sq_nonneg (η - Real.sqrt (t * r))]
      rw [Real.sq_sqrt (mul_nonneg ht0.le hr)] at h1
      have h2 : Real.sqrt (t * r) ≤ (η ^ 2 + t * r) / η := by
        rw [le_div_iff₀ hη]; nlinarith [Real.sqrt_nonneg (t * r)]
      exact h2.trans_eq (by field_simp)
    calc K0 * Real.sqrt (t * r) ≤ K0 * (η + η⁻¹ * (t * r)) :=
          mul_le_mul_of_nonneg_left hsr hK0.le
      _ = K0 * η + (K0 * η⁻¹ * t) * r := by ring
  -- Integrability of both complex integrands (norm ≤ 1) and the RHS linear bound:
  have hf1_i : Integrable (fun ω => Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
      Complex.exp (-((1 / 2 : ℝ) : ℂ) *
        ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2))) P := by
    have hsc : ∀ ω, (∫ s in Set.Ico 0 t,
        ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2) =
        ∑ j : Fin (N + 1), (t / ((N + 1 : ℕ) : ℝ)) *
          ‖matApply (((G N).val j ω).transpose) ξ‖ ^ 2 := fun ω => by
      have hh : 0 < t / ((N + 1 : ℕ) : ℝ) :=
        div_pos ht0 (Nat.cast_pos.mpr (Nat.succ_pos N))
      have hst : StrictMono (G N).pts :=
        fun j₁ j₂ h12 => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hh
      refine (mesh_piecewise_integral (G N).pts_zero (G N).pts_last hst
        (fun j => ‖matApply (((G N).val j ω).transpose) ξ‖ ^ 2) (fun j s hs => ?_)).trans
        (Finset.sum_congr rfl (fun j _ => by
          congr 1; change ((j.1 + 1 : ℕ) : ℝ) * _ - (j : ℝ) * _ = _; push_cast; ring))
      have hev : (G N).evalAt s ω = (G N).val j ω := by
        unfold SimpleAdaptedProcess.evalAt; have hs' : (G N).pts j.castSucc ≤ s ∧ s < (G N).pts j.succ := hs
        rw [Finset.sum_eq_single j, if_pos hs']
        · intro j' _ hne; refine if_neg (fun h' => ?_)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : (G N).pts j'.succ ≤ (G N).pts j.castSucc := (G N).pts_mono (Fin.le_def.mpr hlt)
            linarith [h'.2, hs.1]
          · have hle : (G N).pts j.succ ≤ (G N).pts j'.castSucc := (G N).pts_mono (Fin.le_def.mpr hgt)
            linarith [hs.2, h'.1]
        · intro h'; exact (h' (Finset.mem_univ j)).elim
      rw [hev]
    have hm_int : Measurable (fun ω =>
        ∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2) := by
      simp_rw [hsc]; refine Finset.measurable_sum _ (fun j _ => ?_)
      have hp0 : 0 ≤ (G N).pts j.castSucc :=
        (G N).pts_zero ▸ (G N).pts_mono (Fin.zero_le j.castSucc)
      have hmV : Measurable ((G N).val j) := ((G N).adapted j).mono (hF.1 _ hp0) le_rfl
      have hmVt : Measurable (fun ω => ((G N).val j ω).transpose) :=
        measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun i =>
          (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hmV)))
      exact measurable_const.mul ((continuous_norm.pow 2).measurable.comp
        (measurable_matApply mΩ hmVt measurable_const))
    refine (integrable_const (1 : ℝ)).mono'
      ((hc_exp.measurable.comp hX₀m).mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_int)))).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
          Real.exp_le_one_iff]
        have hr : 0 ≤ ∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        have : (-((1 / 2 : ℝ) : ℂ) *
            ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2)).re =
            -(1 / 2 : ℝ) *
              ∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2 := by
          have hc : -((1 / 2 : ℝ) : ℂ) *
              ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2) =
              ↑(-(1 / 2 : ℝ) *
                ∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2) := by
            push_cast; ring
          rw [hc, Complex.ofReal_re]
        rw [this]; linarith))
  have hf2_i : Integrable (fun ω => Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
      Complex.exp (-((t / 2 : ℝ) : ℂ) *
        ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ))) P := by
    have hprop := avgDiff_properties hC hβ0 hσ_meas hellip hhold ht0 htT
    have hcm : Continuous (fun z : Euc d => inner ℝ (matApply (avgDiff σ t z) ξ) ξ) :=
      Continuous.inner ((PiLp.continuous_toLp 2 _).comp
        ((continuous_pi (fun i => continuous_pi (fun j => hprop.2.2 i j))).matrix_mulVec
          continuous_const)) continuous_const
    refine (integrable_const (1 : ℝ)).mono'
      ((hc_exp.measurable.comp hX₀m).mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (hcm.measurable.comp hX₀m))))).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
          Real.exp_le_one_iff]
        have hq : 0 ≤ inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ :=
          le_trans (by positivity) ((hprop.1 (X₀ ω)).2 ξ).1
        have hc : -((t / 2 : ℝ) : ℂ) *
            ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ) =
            ↑(-(t / 2) * inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ) := by
          push_cast; ring
        rw [hc, Complex.ofReal_re]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))
  have hr_i := hG_int N
  rw [dist_eq_norm, ← integral_sub hf1_i hf2_i]
  calc ‖∫ ω, _ ∂P‖ ≤ ∫ ω, ‖_‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (K0 * η + (K0 * η⁻¹ * t) *
          ∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) ∂P :=
        integral_mono (hf1_i.sub hf2_i).norm
          ((integrable_const _).add (hr_i.const_mul _)) hpw_lin
    _ = K0 * η + (K0 * η⁻¹ * t) *
          ∫ ω, (∫ s in Set.Ico 0 t, frobNorm ((G N).evalAt s ω - σ s (X₀ ω)) ^ 2) ∂P := by
        rw [integral_add (integrable_const _) (hr_i.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ K0 * η + (K0 * η⁻¹ * t) * (η ^ 2 / t) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hbochN.le (by positivity)) _
    _ = (2 / 3 : ℝ) * ε := by
        dsimp [η]; have : t ≠ 0 := ht0.ne'; have : K0 ≠ 0 := hK0.ne'; field_simp; ring
    _ < ε := by linarith

theorem main_proof :
    ∀ (T : ℝ), 0 < T →
    ∀ (d m : ℕ), 0 < d → 0 < m →
    ∀ (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
      Measurable (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) => σ p.1.1 p.2) →
    ∀ (C β : ℝ), 0 < C → 0 < β → β < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
        inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin d),
        frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β) →
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω),
      @IsProbabilityMeasure Ω mΩ P →
    ∀ (F : ℝ → MeasurableSpace Ω), IsAdmissibleFiltration P F →
    ∀ (B : ℝ → Ω → EuclideanSpace ℝ (Fin m)), IsFiltrationBrownianMotion m P F B →
    ∀ (X₀ : Ω → EuclideanSpace ℝ (Fin d)),
      @Measurable Ω (EuclideanSpace ℝ (Fin d)) (F 0) inferInstance X₀ →
    ∀ (ℓ₀ : EuclideanSpace ℝ (Fin d) → ℝ), IsPDF P X₀ ℓ₀ →
    ∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∃ I : Ω → EuclideanSpace ℝ (Fin d),
        IsItoIntegral P F B (fun s ω => σ s (X₀ ω)) t I ∧
        ∀ᵐ ω ∂P, X t ω = X₀ ω + I ω) →
    ∀ (α : ℝ), 0 < α → α < β → MemHolderBounded α ℓ₀ →
      ∃ ℓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ℓ 0 = ℓ₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, IsPDF P (X t) (ℓ t)) ∧
        (⨆ t ∈ Set.Icc (0 : ℝ) T,
          ⨆ x : EuclideanSpace ℝ (Fin d),
            ⨆ y : EuclideanSpace ℝ (Fin d),
              ⨆ (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ 1),
                ENNReal.ofReal (|ℓ t x - ℓ t y| / ‖x - y‖ ^ α)) < ⊤ := by
  intro T _ d m _ _ σ hσ_joint C β hC hβ0 _ hellip hhold
    Ω mΩ P hP F hF B hB X₀ hX₀ ℓ₀ hℓ₀_pdf X hX α hα0 hαβ hℓ₀_hold
  have : IsProbabilityMeasure P := hP
  have hσ_meas : ∀ z : Euc d, ∀ i a, Measurable (fun s : Set.Icc (0 : ℝ) T => σ s.1 z i a) :=
    fun z i a => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp
      (hσ_joint.comp (measurable_id.prodMk (measurable_const (a := z)))))
  obtain ⟨hℓ₀_int, hℓ₀_one⟩ := isPDF_integrable_and_integral_one hℓ₀_pdf
  rcases hℓ₀_hold with ⟨⟨M₀, hM₀, hℓ₀_bdd⟩, ⟨L₀, hL₀, hℓ₀_lip⟩⟩
  have hX₀m : Measurable X₀ := hX₀.mono (hF.1 0 le_rfl) le_rfl
  refine ⟨frozenDensity σ ℓ₀, ?_, ?_, ?_⟩
  · ext x; simp [frozenDensity]
  · intro t ht
    obtain ⟨I, hI, hX_ae⟩ := hX t ht
    have hXt_aem : AEMeasurable (X t) P :=
      (hX₀m.add hI.1).aemeasurable.congr (hX_ae.mono (fun _ h => h.symm))
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · -- Case `t = 0`: every simple Ito sum on `[0, 0]` is identically `0`, so `I =ᵐ 0` and `X 0 =ᵐ X₀`!
      have hfd0 : frozenDensity σ ℓ₀ 0 = ℓ₀ := by ext x; simp [frozenDensity]
      rw [hfd0]
      obtain ⟨hIm, S, _, hS_ito⟩ := hI
      have hS0 : ∀ k ω, (S k).itoSum B ω = 0 := fun k ω => by
        unfold SimpleAdaptedProcess.itoSum
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hpt : ∀ q : Fin ((S k).n + 1), (S k).pts q = 0 := fun q =>
          by linarith [(S k).pts_last, (S k).pts_mono (Fin.le_last q),
            (S k).pts_zero, (S k).pts_mono (Fin.zero_le q)]
        rw [hpt j.succ, hpt j.castSucc, sub_self]
        ext i; simp [matApply]
      simp_rw [hS0, zero_sub, norm_neg] at hS_ito
      have hI_lint : (∫⁻ ω, ENNReal.ofReal (‖I ω‖ ^ 2) ∂P) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hS_ito
      have hI_ae0 : ∀ᵐ ω ∂P, I ω = 0 := by
        have hm : Measurable (fun ω => ENNReal.ofReal (‖I ω‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp hIm)
        exact ((lintegral_eq_zero_iff hm).mp hI_lint).mono (fun ω hω => by
          have hle : ‖I ω‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
      have hX0_eq : X 0 =ᵐ[P] X₀ :=
        hX_ae.mp (hI_ae0.mono (fun ω h1 h2 => by rw [h2, h1, add_zero]))
      refine ⟨hXt_aem, hℓ₀_pdf.2.1, hℓ₀_pdf.2.2.1, fun E hE => ?_⟩
      have hmc : P (X 0 ⁻¹' E) = P (X₀ ⁻¹' E) :=
        measure_congr (hX0_eq.mono (fun ω h => show (X 0 ω ∈ E) = (X₀ ω ∈ E) by rw [h]))
      rw [hmc, hℓ₀_pdf.2.2.2 E hE]
    · -- Case `0 < t ≤ T`: equate characteristic functions and invoke `Measure.ext_of_charFun`!
      have htT : t ≤ T := ht.2
      obtain ⟨hfd_nn, hfd_meas, hfd_int, hfd_one, hfd_cf⟩ := frozenDensity_pdf_and_charFun hC hβ0
        hσ_meas hellip hhold hℓ₀_pdf.2.1 hℓ₀_pdf.2.2.1 hℓ₀_one hℓ₀_int ht0 htT
      let ν : Measure (Euc d) :=
        volume.withDensity (fun x => ENNReal.ofReal (frozenDensity σ ℓ₀ t x))
      have hν_eq : P.map (X t) = ν := by
        have : IsFiniteMeasure (P.map (X t)) :=
          ⟨by rw [Measure.map_apply_of_aemeasurable hXt_aem MeasurableSet.univ,
              Set.preimage_univ, measure_univ]; exact ENNReal.one_lt_top⟩
        have : IsFiniteMeasure ν := by
          refine ⟨?_⟩
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          rw [← ofReal_integral_eq_lintegral_ofReal hfd_int (Eventually.of_forall hfd_nn), hfd_one]
          exact ENNReal.ofReal_lt_top
        refine Measure.ext_of_charFun (funext (fun ξ => ?_))
        -- LHS: `charFun (P.map (X t)) ξ = ∫ ω, exp(i ⟨X₀ ω + I ω, ξ⟩) ∂P`
        have hc_exp : Continuous (fun x : Euc d => Complex.exp (↑(inner ℝ x ξ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
              continuous_const)
        have hcf_lhs : charFun (P.map (X t)) ξ =
            ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + I ω) ξ) * Complex.I) ∂P := by
          rw [charFun_apply, integral_map hXt_aem hc_exp.aestronglyMeasurable]
          exact integral_congr_ae (hX_ae.mono (fun ω h => by dsimp; rw [h]))
        -- RHS: `charFun ν ξ = ∫ z, exp(i ⟨z, ξ⟩) * exp(-(t/2) ⟨avgDiff σ t z ξ, ξ⟩) * ℓ₀ z`
        have hcf_rhs : charFun ν ξ =
            ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
              Complex.exp (-((t / 2 : ℝ) : ℂ) *
                ↑(inner ℝ (matApply (avgDiff σ t (X₀ ω)) ξ) ξ)) ∂P := by
          dsimp only [ν]; rw [charFun_apply,
            integral_withDensity_eq_integral_toReal_smul
              (f := fun x => ENNReal.ofReal (frozenDensity σ ℓ₀ t x))
              (ENNReal.measurable_ofReal.comp hfd_meas)
              (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
          have h1 : (∫ x : Euc d, (ENNReal.ofReal (frozenDensity σ ℓ₀ t x)).toReal •
              Complex.exp (↑(inner ℝ x ξ) * Complex.I)) =
              ∫ x : Euc d, Complex.exp (↑(inner ℝ x ξ) * Complex.I) *
                ↑(frozenDensity σ ℓ₀ t x) :=
            integral_congr_ae (Eventually.of_forall (fun x => by
              dsimp only; rw [ENNReal.toReal_ofReal (hfd_nn x), Complex.real_smul, mul_comm]))
          rw [h1, hfd_cf ξ]
          have hprop := avgDiff_properties hC hβ0 hσ_meas hellip hhold ht0 htT
          let ψ : Euc d → ℂ := fun z => Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
            Complex.exp (-((t / 2 : ℝ) : ℂ) * ↑(inner ℝ (matApply (avgDiff σ t z) ξ) ξ))
          have hψ_cont : Continuous ψ :=
            hc_exp.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (Continuous.inner
                ((PiLp.continuous_toLp 2 _).comp
                  ((continuous_pi (fun i => continuous_pi (fun j => hprop.2.2 i j))).matrix_mulVec
                    continuous_const)) continuous_const))))
          have hmap0 := isPDF_map_eq hℓ₀_pdf
          rw [← integral_map hX₀m.aemeasurable hψ_cont.aestronglyMeasurable, hmap0,
            integral_withDensity_eq_integral_toReal_smul
              (f := fun x => ENNReal.ofReal (ℓ₀ x))
              (ENNReal.measurable_ofReal.comp hℓ₀_pdf.2.2.1)
              (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
          refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
          change Complex.exp (↑(inner ℝ z ξ) * Complex.I) *
              Complex.exp (-(↑t / 2 : ℂ) * ↑(inner ℝ (matApplyA (avgDiff σ t z) ξ) ξ)) * ↑(ℓ₀ z) =
            (ENNReal.ofReal (ℓ₀ z)).toReal • ψ z
          dsimp only [ψ]
          rw [ENNReal.toReal_ofReal (hℓ₀_pdf.2.1 z), Complex.real_smul,
            mul_comm (↑(ℓ₀ z) : ℂ)]
          congr 2; simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; rfl
        -- Pass `N → ∞` in `steklovSimple_charFun`!
        obtain ⟨hG_int, hG_boch, _, hG_l1⟩ := steklovSimple_L2_converges P hF hB hC hβ0
          hσ_meas hellip hhold hX₀ ht0 htT hI
        let G := fun N => steklovSimple hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N
        have hL_conv : Tendsto (fun N =>
            ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + (G N).itoSum B ω) ξ) * Complex.I) ∂P)
            atTop (nhds (∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + I ω) ξ) * Complex.I) ∂P)) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          let cξ : ℝ := ‖ξ‖ + 1
          have hcξ : 0 < cξ := by positivity
          have hl1 := (ENNReal.tendsto_atTop_zero.mp hG_l1)
            (ENNReal.ofReal (ε / (2 * cξ))) (ENNReal.ofReal_pos.mpr (by positivity))
          rcases hl1 with ⟨N₀, hN₀⟩
          refine ⟨N₀, fun N hN => ?_⟩
          have hitoM : Measurable ((G N).itoSum B) :=
            Finset.measurable_sum _ (fun j _ => by
              have hp0 : 0 ≤ (G N).pts j.castSucc :=
                (G N).pts_zero ▸ (G N).pts_mono (Fin.zero_le j.castSucc)
              have hp1 : 0 ≤ (G N).pts j.succ :=
                (G N).pts_zero ▸ (G N).pts_mono (Fin.zero_le j.succ)
              exact measurable_matApply mΩ (((G N).adapted j).mono (hF.1 _ hp0) le_rfl)
                (bm_inc_measurable hF hB hp0 hp1))
          have hiA : Integrable (fun ω => Complex.exp (↑(inner ℝ (X₀ ω + (G N).itoSum B ω) ξ) * Complex.I)) P :=
            (integrable_const (1 : ℝ)).mono' (hc_exp.measurable.comp (hX₀m.add hitoM)).aestronglyMeasurable
              (Eventually.of_forall (fun _ => by rw [Complex.norm_exp_ofReal_mul_I]))
          have hiB : Integrable (fun ω => Complex.exp (↑(inner ℝ (X₀ ω + I ω) ξ) * Complex.I)) P :=
            (integrable_const (1 : ℝ)).mono' (hc_exp.measurable.comp (hX₀m.add hI.1)).aestronglyMeasurable
              (Eventually.of_forall (fun _ => by rw [Complex.norm_exp_ofReal_mul_I]))
          have hnorm_int : Integrable (fun ω => ‖(G N).itoSum B ω - I ω‖) P := by
            refine ⟨(continuous_norm.measurable.comp (hitoM.sub hI.1)).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_enorm]
            simpa only [show ∀ ω, ‖‖(G N).itoSum B ω - I ω‖‖ₑ =
                ENNReal.ofReal ‖(G N).itoSum B ω - I ω‖ from
              fun _ => Real.enorm_eq_ofReal (norm_nonneg _)] using
              lt_of_le_of_lt (hN₀ N hN) ENNReal.ofReal_lt_top
          rw [dist_eq_norm, ← integral_sub hiA hiB]
          have hpw : ∀ ω, ‖Complex.exp (↑(inner ℝ (X₀ ω + (G N).itoSum B ω) ξ) * Complex.I) -
              Complex.exp (↑(inner ℝ (X₀ ω + I ω) ξ) * Complex.I)‖ ≤
              cξ * ‖(G N).itoSum B ω - I ω‖ := fun ω => by
            refine (norm_exp_I_sub_le _ _).trans ?_
            rw [← inner_sub_left, show (X₀ ω + (G N).itoSum B ω) - (X₀ ω + I ω) =
              (G N).itoSum B ω - I ω by abel]
            calc |inner ℝ ((G N).itoSum B ω - I ω) ξ|
                ≤ ‖(G N).itoSum B ω - I ω‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
              _ ≤ cξ * ‖(G N).itoSum B ω - I ω‖ := by
                  dsimp [cξ]; nlinarith [norm_nonneg ((G N).itoSum B ω - I ω)]
          have hli : (∫ ω, ‖(G N).itoSum B ω - I ω‖ ∂P) ≤ ε / (2 * cξ) := by
            have hof := ofReal_integral_eq_lintegral_ofReal hnorm_int
              (Eventually.of_forall (fun _ => norm_nonneg _))
            exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hof ▸ hN₀ N hN)
          calc ‖∫ ω, _ ∂P‖ ≤ ∫ ω, ‖_‖ ∂P := norm_integral_le_integral_norm _
            _ ≤ ∫ ω, cξ * ‖(G N).itoSum B ω - I ω‖ ∂P :=
                integral_mono (hiA.sub hiB).norm (hnorm_int.const_mul cξ) hpw
            _ = cξ * ∫ ω, ‖(G N).itoSum B ω - I ω‖ ∂P := integral_const_mul _ _
            _ ≤ cξ * (ε / (2 * cξ)) := mul_le_mul_of_nonneg_left hli hcξ.le
            _ = ε / 2 := by field_simp
            _ < ε := half_lt_self hε
        have hR_conv := steklovSimple_rhs_tendsto P hF hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT hG_int hG_boch ξ
        have hstep_eq : ∀ N,
            (∫ ω, Complex.exp (↑(inner ℝ (X₀ ω + (G N).itoSum B ω) ξ) * Complex.I) ∂P) =
              ∫ ω, Complex.exp (↑(inner ℝ (X₀ ω) ξ) * Complex.I) *
                Complex.exp (-((1 / 2 : ℝ) : ℂ) *
                  ↑(∫ s in Set.Ico 0 t, ‖matApply (((G N).evalAt s ω).transpose) ξ‖ ^ 2)) ∂P :=
          fun N => steklovSimple_charFun P hF hB hC hβ0 hσ_meas hellip hhold hX₀ ht0 htT N ξ
        rw [hcf_lhs, hcf_rhs]
        exact tendsto_nhds_unique hL_conv (hR_conv.congr (fun N => (hstep_eq N).symm))
      refine ⟨hXt_aem, hfd_nn, hfd_meas, fun E hE => ?_⟩
      rw [← Measure.map_apply_of_aemeasurable hXt_aem hE, hν_eq, withDensity_apply _ hE]
  · -- Uniform `α`-Holder bound over `t ∈ [0, T]` and `0 < ‖x - y‖ ≤ 1`!
    obtain ⟨K, _, hK_bound⟩ := frozenDensity_uniform_holder hC hα0 hαβ d m
      hσ_meas hellip hhold hM₀ hL₀ hℓ₀_bdd hℓ₀_lip hℓ₀_pdf.2.2.1
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := K))
    refine iSup_le (fun t => iSup_le (fun ht => iSup_le (fun x => iSup_le (fun y =>
      iSup_le (fun hxy => ENNReal.ofReal_le_ofReal (hK_bound t ht x y hxy.1 hxy.2))))))

end MO472595Final

theorem OMA.solution : type_of% @OMA.S_mo_472595.main :=
  main_proof
