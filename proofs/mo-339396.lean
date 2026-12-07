import OMAStatements.S_mo_339396
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Disproof of MathOverflow 339396: Friedrichs extension fails for Hilbert C*-modules

Source: https://mathoverflow.net/questions/339396

We construct a counterexample over the commutative unital `C*`-algebra `A = C(OnePoint ℕ, ℂ)` on
the right Hilbert `A`-module `M = C(OnePoint ℕ, ℓ²(ℕ, ℂ))`:

1. On `H = ℓ²(ℕ, ℂ)`, let `opF` be multiplication by `n + 1` on its maximal domain `domF`, let
   `vecV n = (n + 1)⁻¹` (`vecV ∈ H \ domF`), and restrict `opF` to the norm-dense subspace
   `domS = {x ∈ domF | ⟪vecV, x + opF x⟫ = 0}`.
2. Setting `vecR n = (n + 1)⁻² ∈ domF` (`opF vecR = vecV`) and `vecW = vecV + vecR ∈ H \ domF`,
   the Krein-von Neumann extension `opK` on `domK = domS ⊕ ℂ · vecW` defined by
   `opK (x + c • vecW) = opF x` is symmetric, non-negative, and self-adjoint (`1 + opK` is
   surjective), satisfies `opK vecW = 0`, and satisfies `domF ∩ domK = domS`.
3. Define `opT` on `M` with fiber `opF` at even `n ∈ ℕ`, fiber `opK` at odd `n ∈ ℕ`, and fiber
   `opF|_{domS}` at `∞`. Then `opT` is densely defined, symmetric, and non-negative.
4. Any self-adjoint operator `S` extending `opT` satisfies `S ⊆ opT* = opT` (using pointwise
   self-adjointness at finite `n` and resolvent contractivity along even and odd subsequences into
   `domF ∩ domK = domS` at `∞`). However, `1 + S* S` cannot approximate the constant section
   `vecW` within `(1 / 8) ‖vecW‖`, since `(1 + opF²)⁻¹ vecW` has norm at most `(1 / 2) ‖vecW‖`
   while `(1 + opK²)⁻¹ vecW = vecW`, contradicting continuity at `∞`.
-/

namespace Mo339396Proof

open Filter Topology
open scoped ComplexInnerProductSpace
open OMA.S_mo_339396

/-! ## Section 1: Diagonal operator and symmetric extensions on `ℓ²(ℕ, ℂ)` -/

private abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

private def wt (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem wt_pos (n : ℕ) : 0 < wt n := by
  unfold wt; positivity

private theorem wt_ge_one (n : ℕ) : (1 : ℝ) ≤ wt n := by
  unfold wt; linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem memℓp_two_iff (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable (fun n : ℕ => ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp

private theorem memℓp_two_of_bound {f : ℕ → ℂ} {C : ℝ} (g : H)
    (hfg : ∀ n : ℕ, ‖f n‖ ≤ C * ‖g n‖) : Memℓp f 2 := by
  rw [memℓp_two_iff]
  have hg : Summable (fun n : ℕ => ‖g n‖ ^ 2) := (memℓp_two_iff _).mp g.2
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hg.mul_left (C ^ 2))
  have h1 := mul_self_le_mul_self (norm_nonneg _) (hfg n)
  linarith [show ‖f n‖ * ‖f n‖ = ‖f n‖ ^ 2 by ring,
    show C * ‖g n‖ * (C * ‖g n‖) = C ^ 2 * ‖g n‖ ^ 2 by ring]

private def InDomQ (x : H) : Prop :=
  Memℓp (fun n : ℕ => (wt n : ℂ) * x n) 2

private def opQRaw (x : H) (hx : InDomQ x) : H :=
  ⟨fun n : ℕ => (wt n : ℂ) * x n, hx⟩

private def domF : Submodule ℂ H where
  carrier := {x : H | InDomQ x}
  zero_mem' := by
    show Memℓp _ 2
    convert zero_memℓp (E := fun _ : ℕ => ℂ) (p := 2) using 1
    ext n; simp
  add_mem' {x y} hx hy := by
    show Memℓp _ 2
    convert Memℓp.add hx hy using 1
    ext n; simp [mul_add]
  smul_mem' c {x} hx := by
    show Memℓp _ 2
    convert hx.const_smul c using 1
    ext n; simp [mul_left_comm]

private def opF : domF →ₗ[ℂ] H where
  toFun x := opQRaw x.1 x.2
  map_add' x y := by
    ext n
    show (wt n : ℂ) * (x.1 n + y.1 n) = (wt n : ℂ) * x.1 n + (wt n : ℂ) * y.1 n
    exact mul_add _ _ _
  map_smul' c x := by
    ext n
    show (wt n : ℂ) * (c * x.1 n) = c * ((wt n : ℂ) * x.1 n)
    exact mul_left_comm _ _ _

private theorem opF_apply (x : domF) (n : ℕ) : (opF x) n = (wt n : ℂ) * x.1 n := rfl

private theorem opF_symm (x y : domF) : ⟪opF x, (y : H)⟫ = ⟪(x : H), opF y⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext n
  simp [opF_apply, mul_assoc, mul_left_comm]

private theorem opF_nonneg_re (x : domF) : 0 ≤ (⟪(x : H), opF x⟫).re := by
  have hre : HasSum (fun n : ℕ => (⟪x.1 n, (opF x) n⟫).re) (⟪(x : H), opF x⟫).re :=
    Complex.reCLM.hasSum (lp.hasSum_inner x.1 (opF x))
  refine hre.nonneg fun n => ?_
  have hterm : (⟪x.1 n, (opF x) n⟫).re = wt n * Complex.normSq (x.1 n) := by
    simp [opF_apply, Complex.normSq_apply]
    ring
  rw [hterm]
  exact mul_nonneg (wt_pos n).le (Complex.normSq_nonneg _)

private theorem opF_nonneg_im (x : domF) : (⟪(x : H), opF x⟫).im = 0 := by
  have h : (starRingEnd ℂ) ⟪(x : H), opF x⟫ = ⟪(x : H), opF x⟫ := by
    rw [inner_conj_symm]; exact opF_symm x x
  exact Complex.conj_eq_iff_im.mp h

private noncomputable def resF (y : H) : H :=
  ⟨fun n : ℕ => ((wt n + 1 : ℂ)⁻¹) * y n, by
    refine memℓp_two_of_bound (C := 1) y fun n => ?_
    rw [norm_mul, norm_inv, one_mul]
    have hp : (0 : ℝ) < wt n + 1 := by linarith [wt_pos n]
    have h1 : (1 : ℝ) ≤ ‖(wt n + 1 : ℂ)‖ := by
      rw [show (wt n + 1 : ℂ) = ((wt n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg hp.le]
      linarith [wt_pos n]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)⟩

private theorem resF_mem (y : H) : resF y ∈ domF := by
  refine memℓp_two_of_bound (C := 1) y fun n => ?_
  show ‖(wt n : ℂ) * ((wt n + 1 : ℂ)⁻¹ * y n)‖ ≤ 1 * ‖y n‖
  rw [← mul_assoc, norm_mul, norm_mul, norm_inv, one_mul]
  have hp : 0 < wt n := wt_pos n
  have hq : 0 < wt n + 1 := by linarith
  have hn1 : ‖(wt n : ℂ)‖ = wt n := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hn2 : ‖(wt n + 1 : ℂ)‖ = wt n + 1 := by
    rw [show (wt n + 1 : ℂ) = ((wt n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
  rw [hn1, hn2]
  have hle : wt n * (wt n + 1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hq]; linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hle

private theorem resF_spec (y : H) : resF y + opF ⟨resF y, resF_mem y⟩ = y := by
  ext n
  show (wt n + 1 : ℂ)⁻¹ * y n + (wt n : ℂ) * ((wt n + 1 : ℂ)⁻¹ * y n) = y n
  have hne : (wt n + 1 : ℂ) ≠ 0 := by
    rw [show (wt n + 1 : ℂ) = ((wt n + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith [wt_pos n])
  calc
    (wt n + 1 : ℂ)⁻¹ * y n + (wt n : ℂ) * ((wt n + 1 : ℂ)⁻¹ * y n)
        = ((wt n + 1 : ℂ) * (wt n + 1 : ℂ)⁻¹) * y n := by ring
    _ = y n := by rw [mul_inv_cancel₀ hne, one_mul]

private theorem opF_surj (z : H) : ∃ x : domF, (x : H) + opF x = z :=
  ⟨⟨resF z, resF_mem z⟩, resF_spec z⟩

private theorem norm_one_add_wt_sq (n : ℕ) : ‖(1 + (wt n : ℂ) ^ 2)‖ = 1 + wt n ^ 2 := by
  have hq : 0 < 1 + wt n ^ 2 := by positivity
  rw [show (1 + (wt n : ℂ) ^ 2) = ((1 + wt n ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg hq.le]

private noncomputable def resF2 (y : H) : H :=
  ⟨fun n : ℕ => (1 + (wt n : ℂ) ^ 2)⁻¹ * y n, by
    refine memℓp_two_of_bound (C := 1 / 2) y fun n => ?_
    rw [norm_mul, norm_inv, norm_one_add_wt_sq, one_div]
    have hq : (2 : ℝ) ≤ 1 + wt n ^ 2 := by nlinarith [wt_ge_one n]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hq) (norm_nonneg _)⟩

private theorem norm_resF2_le_half (y : H) : ‖resF2 y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  have h1 : ∀ n : ℕ, ‖(resF2 y) n‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖y n‖ ^ 2 := fun n => by
    have hb : ‖(resF2 y) n‖ ≤ (1 / 2 : ℝ) * ‖y n‖ := by
      show ‖(1 + (wt n : ℂ) ^ 2)⁻¹ * y n‖ ≤ (1 / 2 : ℝ) * ‖y n‖
      rw [norm_mul, norm_inv, norm_one_add_wt_sq, one_div]
      have hq : (2 : ℝ) ≤ 1 + wt n ^ 2 := by nlinarith [wt_ge_one n]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hq) (norm_nonneg _)
    have hsq := mul_self_le_mul_self (norm_nonneg _) hb
    linarith [show ‖(resF2 y) n‖ * ‖(resF2 y) n‖ = ‖(resF2 y) n‖ ^ 2 by ring,
      show 1 / 2 * ‖y n‖ * (1 / 2 * ‖y n‖) = (1 / 4 : ℝ) * ‖y n‖ ^ 2 by ring]
  have hs1 : HasSum (fun n : ℕ => ‖(resF2 y) n‖ ^ 2) (‖resF2 y‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (resF2 y)
  have hs2 : HasSum (fun n : ℕ => (1 / 4 : ℝ) * ‖y n‖ ^ 2) ((1 / 4 : ℝ) * ‖y‖ ^ 2) := by
    have hy : HasSum (fun n : ℕ => ‖y n‖ ^ 2) (‖y‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) y
    exact hy.mul_left (1 / 4 : ℝ)
  have hsq : ‖resF2 y‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y‖) ^ 2 := by
    have hle : ‖resF2 y‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := hasSum_le h1 hs1 hs2
    linarith [show ((1 / 2 : ℝ) * ‖y‖) ^ 2 = (1 / 4 : ℝ) * ‖y‖ ^ 2 by ring]
  nlinarith [norm_nonneg (resF2 y), norm_nonneg y]

private theorem resF2_mem1 (y : H) : resF2 y ∈ domF := by
  refine memℓp_two_of_bound (C := 1) y fun n => ?_
  show ‖(wt n : ℂ) * ((1 + (wt n : ℂ) ^ 2)⁻¹ * y n)‖ ≤ 1 * ‖y n‖
  rw [← mul_assoc, norm_mul, norm_mul, norm_inv, norm_one_add_wt_sq, one_mul]
  have hp : 0 < wt n := wt_pos n
  have hq : 0 < 1 + wt n ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hle : wt n * (1 + wt n ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hq]; nlinarith [sq_nonneg (wt n - 1)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

private theorem resF2_mem2 (y : H) : opF ⟨resF2 y, resF2_mem1 y⟩ ∈ domF := by
  refine memℓp_two_of_bound (C := 1) y fun n => ?_
  show ‖(wt n : ℂ) * ((wt n : ℂ) * ((1 + (wt n : ℂ) ^ 2)⁻¹ * y n))‖ ≤ 1 * ‖y n‖
  have hq : 0 < 1 + wt n ^ 2 := by positivity
  have hrew : (wt n : ℂ) * ((wt n : ℂ) * ((1 + (wt n : ℂ) ^ 2)⁻¹ * y n)) =
      ((wt n : ℂ) ^ 2 * (1 + (wt n : ℂ) ^ 2)⁻¹) * y n := by ring
  rw [hrew, norm_mul, norm_mul, norm_pow, norm_inv, norm_one_add_wt_sq, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (wt_pos n).le]
  have hle : wt n ^ 2 * (1 + wt n ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hq]; linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hle

private theorem resF2_spec (y : H) :
    resF2 y + opF ⟨opF ⟨resF2 y, resF2_mem1 y⟩, resF2_mem2 y⟩ = y := by
  ext n
  show (1 + (wt n : ℂ) ^ 2)⁻¹ * y n +
    (wt n : ℂ) * ((wt n : ℂ) * ((1 + (wt n : ℂ) ^ 2)⁻¹ * y n)) = y n
  have hne : (1 + (wt n : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 + (wt n : ℂ) ^ 2) = ((1 + wt n ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    (1 + (wt n : ℂ) ^ 2)⁻¹ * y n +
        (wt n : ℂ) * ((wt n : ℂ) * ((1 + (wt n : ℂ) ^ 2)⁻¹ * y n))
        = ((1 + (wt n : ℂ) ^ 2) * (1 + (wt n : ℂ) ^ 2)⁻¹) * y n := by ring
    _ = y n := by rw [mul_inv_cancel₀ hne, one_mul]

/-! ## Section 2: Deficiency vector `vecV`, Krein vector `vecW`, and extension `opK` -/

private theorem summable_inv_wt_sq : Summable (fun n : ℕ => (wt n)⁻¹ ^ 2) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simp_rw [← Real.rpow_natCast, Real.summable_nat_rpow_inv]; norm_num
  have hs1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hs
  convert hs1 using 1
  ext n; simp [wt, inv_pow]

private noncomputable def vecV : H :=
  ⟨fun n : ℕ => (wt n : ℂ)⁻¹, by
    show Memℓp (fun n : ℕ => (wt n : ℂ)⁻¹) 2
    rw [memℓp_two_iff]
    convert summable_inv_wt_sq using 1
    ext n
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (wt_pos n).le]⟩

private theorem vecV_not_domF : vecV ∉ domF := by
  intro h
  have hs : Summable (fun n : ℕ => ‖(wt n : ℂ) * vecV n‖ ^ 2) := (memℓp_two_iff _).mp h
  have heq : (fun n : ℕ => ‖(wt n : ℂ) * vecV n‖ ^ 2) = fun _ : ℕ => (1 : ℝ) := by
    ext n
    have hne : (wt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos n).ne'
    show ‖(wt n : ℂ) * (wt n : ℂ)⁻¹‖ ^ 2 = 1
    rw [mul_inv_cancel₀ hne, norm_one, one_pow]
  rw [heq] at hs
  have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := hs.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem vecV_ne_zero : vecV ≠ 0 := by
  intro h
  have h0 : vecV 0 = 0 := by rw [h]; rfl
  simp [vecV, wt] at h0

private noncomputable def vecR : H :=
  ⟨fun n : ℕ => ((wt n : ℂ) ^ 2)⁻¹, by
    refine memℓp_two_of_bound (C := 1) vecV fun n => ?_
    rw [one_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (wt_pos n).le]
    have h2 : ‖vecV n‖ = (wt n)⁻¹ := by
      show ‖(wt n : ℂ)⁻¹‖ = (wt n)⁻¹
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (wt_pos n).le]
    rw [h2]
    exact inv_anti₀ (wt_pos n) (by nlinarith [wt_ge_one n])⟩

private theorem vecR_mem_domF : vecR ∈ domF := by
  have hv : Memℓp (fun n : ℕ => (wt n : ℂ)⁻¹) 2 := vecV.2
  show Memℓp (fun n : ℕ => (wt n : ℂ) * ((wt n : ℂ) ^ 2)⁻¹) 2
  convert hv using 1
  ext n
  have hne : (wt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos n).ne'
  show (wt n : ℂ) * ((wt n : ℂ) ^ 2)⁻¹ = (wt n : ℂ)⁻¹
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private theorem opF_vecR : opF ⟨vecR, vecR_mem_domF⟩ = vecV := by
  ext n
  have hne : (wt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos n).ne'
  show (wt n : ℂ) * ((wt n : ℂ) ^ 2)⁻¹ = (wt n : ℂ)⁻¹
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private noncomputable def vecW : H := vecV + vecR

private theorem vecW_not_domF : vecW ∉ domF := by
  intro hw
  have hv : vecV = vecW - vecR := by simp [vecW]
  exact vecV_not_domF (hv ▸ domF.sub_mem hw vecR_mem_domF)

private theorem norm_vecW_pos : 0 < ‖vecW‖ := by
  rw [norm_pos_iff]
  intro h
  have h0 : vecW 0 = 0 := by rw [h]; rfl
  have hval : vecW 0 = (2 : ℂ) := by
    show vecV 0 + vecR 0 = 2
    simp [vecV, vecR, wt]; norm_num
  rw [hval] at h0
  norm_num at h0

private theorem inner_vecV_vecW_ne_zero : ⟪vecV, vecW⟫ ≠ 0 := by
  intro h
  have hre0 : (⟪vecV, vecW⟫).re = 0 := by rw [h]; simp
  let f : ℕ → ℝ := fun n => (⟪vecV n, vecW n⟫).re
  have hsum : HasSum f (⟪vecV, vecW⟫).re :=
    Complex.reCLM.hasSum (lp.hasSum_inner vecV vecW)
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n => by
    have hp : 0 < wt n := wt_pos n
    have ht : f n = (wt n)⁻¹ * ((wt n)⁻¹ + (wt n ^ 2)⁻¹) := by
      have hv : vecV n = (((wt n)⁻¹ : ℝ) : ℂ) := by
        show (wt n : ℂ)⁻¹ = _; rw [Complex.ofReal_inv]
      have hw : vecW n = (((wt n)⁻¹ + (wt n ^ 2)⁻¹ : ℝ) : ℂ) := by
        show (wt n : ℂ)⁻¹ + ((wt n : ℂ) ^ 2)⁻¹ = _
        rw [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_pow]
      have hinner : ⟪vecV n, vecW n⟫ = (((wt n)⁻¹ * ((wt n)⁻¹ + (wt n ^ 2)⁻¹) : ℝ) : ℂ) := by
        rw [hv, hw, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
      show (⟪vecV n, vecW n⟫).re = _
      rw [hinner, Complex.ofReal_re]
    rw [ht]; positivity
  have hle : f 0 ≤ (⟪vecV, vecW⟫).re := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum 0 fun n _ => hnn n
  have hpos : 0 < f 0 := by
    show 0 < (⟪vecV 0, vecV 0 + vecR 0⟫).re
    simp [vecV, vecR, wt]
  linarith

private def domS : Submodule ℂ H where
  carrier := {x : H | ∃ hx : x ∈ domF, ⟪vecV, x + opF ⟨x, hx⟩⟫ = 0}
  zero_mem' := ⟨domF.zero_mem, by
    have hz : (⟨0, domF.zero_mem⟩ : domF) = 0 := rfl
    rw [hz, map_zero, add_zero, inner_zero_right]⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hxf, hxs⟩
    rcases hy with ⟨hyf, hys⟩
    refine ⟨domF.add_mem hxf hyf, ?_⟩
    have hadd : (⟨x + y, domF.add_mem hxf hyf⟩ : domF) = ⟨x, hxf⟩ + ⟨y, hyf⟩ := rfl
    rw [hadd, map_add, show x + y + (opF ⟨x, hxf⟩ + opF ⟨y, hyf⟩) =
      (x + opF ⟨x, hxf⟩) + (y + opF ⟨y, hyf⟩) by abel, inner_add_right, hxs, hys, add_zero]
  smul_mem' c {x} hx := by
    rcases hx with ⟨hxf, hxs⟩
    refine ⟨domF.smul_mem c hxf, ?_⟩
    have hsm : (⟨c • x, domF.smul_mem c hxf⟩ : domF) = c • ⟨x, hxf⟩ := rfl
    rw [hsm, map_smul, ← smul_add, inner_smul_right, hxs, mul_zero]

private theorem domS_dense : Dense (domS : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [← domS.topologicalClosure.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  let z : H := resF y
  have hzf : z ∈ domF := resF_mem y
  have hzy : z + opF ⟨z, hzf⟩ = y := resF_spec y
  have horth : ∀ u : H, ⟪vecV, u⟫ = 0 → ⟪u, z⟫ = 0 := by
    intro u hu
    have hum : resF u ∈ domS := ⟨resF_mem u, by rw [resF_spec]; exact hu⟩
    have h0 : ⟪resF u, y⟫ = 0 :=
      (Submodule.mem_orthogonal _ y).mp hy (resF u) (domS.le_topologicalClosure hum)
    calc
      ⟪u, z⟫ = ⟪resF u + opF ⟨resF u, resF_mem u⟩, z⟫ := by rw [resF_spec]
      _ = ⟪resF u, z⟫ + ⟪opF ⟨resF u, resF_mem u⟩, z⟫ := inner_add_left _ _ _
      _ = ⟪resF u, z⟫ + ⟪resF u, opF ⟨z, hzf⟩⟫ := by rw [opF_symm ⟨resF u, resF_mem u⟩ ⟨z, hzf⟩]
      _ = ⟪resF u, z + opF ⟨z, hzf⟩⟫ := (inner_add_right _ _ _).symm
      _ = ⟪resF u, y⟫ := by rw [hzy]
      _ = 0 := h0
  have hvv : ⟪vecV, vecV⟫ ≠ 0 := inner_self_ne_zero.mpr vecV_ne_zero
  let c : ℂ := ⟪vecV, z⟫ / ⟪vecV, vecV⟫
  let u : H := z - c • vecV
  have hvu : ⟪vecV, u⟫ = 0 := by
    simp only [u, c, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
  have huz : ⟪u, z⟫ = 0 := horth u hvu
  have huv : ⟪u, vecV⟫ = 0 := inner_eq_zero_symm.mpr hvu
  have huu : ⟪u, u⟫ = 0 := by
    show ⟪u, z - c • vecV⟫ = 0
    rw [inner_sub_right, inner_smul_right, huz, huv, mul_zero, sub_zero]
  have hz_eq : z = c • vecV := sub_eq_zero.mp (inner_self_eq_zero.mp huu)
  have hc : c = 0 := by
    by_contra hne
    have hv : vecV = c⁻¹ • z := by rw [hz_eq, inv_smul_smul₀ hne]
    exact vecV_not_domF (hv ▸ domF.smul_mem c⁻¹ hzf)
  have hz0 : z = 0 := by rw [hz_eq, hc, zero_smul]
  have hdz0 : (⟨z, hzf⟩ : domF) = 0 := Subtype.ext hz0
  rw [← hzy, hdz0, map_zero, hz0, add_zero]

private theorem inner_vecW_opF_of_domS {x : H} (hx : x ∈ domS) :
    ⟪vecW, opF ⟨x, hx.1⟩⟫ = 0 := by
  rcases hx with ⟨hxf, hxs⟩
  calc
    ⟪vecW, opF ⟨x, hxf⟩⟫ = ⟪vecV, opF ⟨x, hxf⟩⟫ + ⟪vecR, opF ⟨x, hxf⟩⟫ :=
      inner_add_left _ _ _
    _ = ⟪vecV, opF ⟨x, hxf⟩⟫ + ⟪opF ⟨vecR, vecR_mem_domF⟩, x⟫ := by
      rw [opF_symm ⟨vecR, vecR_mem_domF⟩ ⟨x, hxf⟩]
    _ = ⟪vecV, opF ⟨x, hxf⟩⟫ + ⟪vecV, x⟫ := by rw [opF_vecR]
    _ = ⟪vecV, x + opF ⟨x, hxf⟩⟫ := by rw [inner_add_right, add_comm]
    _ = 0 := hxs

private def domK : Submodule ℂ H where
  carrier := {y : H | ∃ (x : H), x ∈ domS ∧ ∃ c : ℂ, y = x + c • vecW}
  zero_mem' := ⟨0, domS.zero_mem, 0, by simp⟩
  add_mem' {y₁ y₂} h₁ h₂ := by
    rcases h₁ with ⟨x₁, hx₁, c₁, rfl⟩
    rcases h₂ with ⟨x₂, hx₂, c₂, rfl⟩
    refine ⟨x₁ + x₂, domS.add_mem hx₁ hx₂, c₁ + c₂, ?_⟩
    rw [add_smul]; abel
  smul_mem' a {y} hy := by
    rcases hy with ⟨x, hx, c, rfl⟩
    refine ⟨a • x, domS.smul_mem a hx, a * c, ?_⟩
    rw [smul_add, mul_smul]

private theorem domK_decomp_unique {x₁ x₂ : H} (hx₁ : x₁ ∈ domS) (hx₂ : x₂ ∈ domS)
    {c₁ c₂ : ℂ} (heq : x₁ + c₁ • vecW = x₂ + c₂ • vecW) : x₁ = x₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    by_contra hne
    have hsub : (c₁ - c₂) • vecW = x₂ - x₁ := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (c₁ • vecW), heq, add_comm]
    have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hw : vecW = (c₁ - c₂)⁻¹ • (x₂ - x₁) := by rw [← hsub, inv_smul_smul₀ hne']
    exact vecW_not_domF (hw ▸ domF.smul_mem _ (domF.sub_mem hx₂.1 hx₁.1))
  subst hc
  exact ⟨add_right_cancel heq, rfl⟩

private theorem domS_le_domK : domS ≤ domK := fun x hx => ⟨x, hx, 0, by simp⟩

private theorem vecW_mem_domK : vecW ∈ domK := ⟨0, domS.zero_mem, 1, by simp⟩

private theorem domF_inf_domK {y : H} (hf : y ∈ domF) (hk : y ∈ domK) : y ∈ domS := by
  rcases hk with ⟨x, hx, c, rfl⟩
  have hc : c = 0 := by
    by_contra hne
    have hcw : c • vecW = (x + c • vecW) - x := by abel
    have hw : vecW = c⁻¹ • ((x + c • vecW) - x) := by rw [← hcw, inv_smul_smul₀ hne]
    exact vecW_not_domF (hw ▸ domF.smul_mem _ (domF.sub_mem hf hx.1))
  rw [hc, zero_smul, add_zero]
  exact hx

private noncomputable def opKFun (y : domK) : H :=
  opF ⟨Classical.choose y.2, (Classical.choose_spec y.2).1.1⟩

private theorem opKFun_eq {y : domK} {x : H} (hx : x ∈ domS) {c : ℂ}
    (hy : (y : H) = x + c • vecW) : opKFun y = opF ⟨x, hx.1⟩ := by
  rcases Classical.choose_spec y.2 with ⟨hx₀, c₀, hy₀⟩
  have heq := (domK_decomp_unique hx₀ hx (hy₀.symm.trans hy)).1
  exact congrArg opF (Subtype.ext heq)

private noncomputable def opK : domK →ₗ[ℂ] H where
  toFun := opKFun
  map_add' y₁ y₂ := by
    rcases y₁.2 with ⟨x₁, hx₁, c₁, hy₁⟩
    rcases y₂.2 with ⟨x₂, hx₂, c₂, hy₂⟩
    rw [opKFun_eq hx₁ hy₁, opKFun_eq hx₂ hy₂,
      opKFun_eq (domS.add_mem hx₁ hx₂)
        (show ((y₁ + y₂ : domK) : H) = (x₁ + x₂) + (c₁ + c₂) • vecW by
          change (y₁ : H) + (y₂ : H) = _
          rw [hy₁, hy₂, add_smul]; abel)]
    exact map_add opF ⟨x₁, hx₁.1⟩ ⟨x₂, hx₂.1⟩
  map_smul' a y := by
    rcases y.2 with ⟨x, hx, c, hy⟩
    rw [opKFun_eq hx hy, RingHom.id_apply,
      opKFun_eq (domS.smul_mem a hx)
        (show ((a • y : domK) : H) = a • x + (a * c) • vecW by
          change a • (y : H) = _
          rw [hy, smul_add, mul_smul])]
    exact map_smul opF a ⟨x, hx.1⟩

private theorem opK_of_domS {x : H} (hx : x ∈ domS) :
    opK ⟨x, domS_le_domK hx⟩ = opF ⟨x, hx.1⟩ :=
  opKFun_eq hx (c := 0) (by simp)

private theorem opK_vecW : opK ⟨vecW, vecW_mem_domK⟩ = 0 := by
  have h : opK ⟨vecW, vecW_mem_domK⟩ = opF ⟨0, domF.zero_mem⟩ :=
    opKFun_eq (y := ⟨vecW, vecW_mem_domK⟩) domS.zero_mem (c := 1) (by simp)
  rw [h]
  exact map_zero opF

private theorem opK_symm (y₁ y₂ : domK) : ⟪opK y₁, (y₂ : H)⟫ = ⟪(y₁ : H), opK y₂⟫ := by
  rcases y₁.2 with ⟨x₁, hx₁, c₁, hy₁⟩
  rcases y₂.2 with ⟨x₂, hx₂, c₂, hy₂⟩
  have h1 : opK y₁ = opF ⟨x₁, hx₁.1⟩ := opKFun_eq hx₁ hy₁
  have h2 : opK y₂ = opF ⟨x₂, hx₂.1⟩ := opKFun_eq hx₂ hy₂
  rw [h1, h2, hy₁, hy₂, inner_add_right, inner_smul_right, inner_add_left, inner_smul_left]
  have hw1 : ⟪opF ⟨x₁, hx₁.1⟩, vecW⟫ = 0 :=
    inner_eq_zero_symm.mpr (inner_vecW_opF_of_domS hx₁)
  have hw2 : ⟪vecW, opF ⟨x₂, hx₂.1⟩⟫ = 0 := inner_vecW_opF_of_domS hx₂
  rw [hw1, hw2, mul_zero, mul_zero, add_zero, add_zero]
  exact opF_symm ⟨x₁, hx₁.1⟩ ⟨x₂, hx₂.1⟩

private theorem opK_nonneg_re (y : domK) : 0 ≤ (⟪(y : H), opK y⟫).re := by
  rcases y.2 with ⟨x, hx, c, hy⟩
  have h1 : opK y = opF ⟨x, hx.1⟩ := opKFun_eq hx hy
  rw [h1, hy, inner_add_left, inner_smul_left, inner_vecW_opF_of_domS hx, mul_zero, add_zero]
  exact opF_nonneg_re ⟨x, hx.1⟩

private theorem opK_nonneg_im (y : domK) : (⟪(y : H), opK y⟫).im = 0 := by
  have h : (starRingEnd ℂ) ⟪(y : H), opK y⟫ = ⟪(y : H), opK y⟫ := by
    rw [inner_conj_symm]; exact opK_symm y y
  exact Complex.conj_eq_iff_im.mp h

private theorem opK_surj (z : H) : ∃ y : domK, (y : H) + opK y = z := by
  let c : ℂ := ⟪vecV, z⟫ / ⟪vecV, vecW⟫
  let x : H := resF (z - c • vecW)
  have hxs : x ∈ domS := by
    refine ⟨resF_mem _, ?_⟩
    rw [resF_spec, inner_sub_right, inner_smul_right,
      div_mul_cancel₀ _ inner_vecV_vecW_ne_zero, sub_self]
  have hyk : x + c • vecW ∈ domK := ⟨x, hxs, c, rfl⟩
  refine ⟨⟨x + c • vecW, hyk⟩, ?_⟩
  have hop : opK ⟨x + c • vecW, hyk⟩ = opF ⟨x, hxs.1⟩ := opKFun_eq hxs rfl
  rw [hop]
  calc
    (x + c • vecW) + opF ⟨x, hxs.1⟩ = (x + opF ⟨x, resF_mem _⟩) + c • vecW := by abel
    _ = (z - c • vecW) + c • vecW := by rw [resF_spec]
    _ = z := sub_add_cancel z (c • vecW)

/-! ## Section 3: Self-adjointness and resolvent contractivity lemmas on `H` -/

private theorem sa_of_symm_surj (D : Submodule ℂ H) (L : D →ₗ[ℂ] H)
    (hsym : ∀ x y : D, ⟪L x, (y : H)⟫ = ⟪(x : H), L y⟫)
    (hsurj : ∀ z : H, ∃ x : D, (x : H) + L x = z)
    {p q : H} (hadj : ∀ x : D, ⟪L x, p⟫ = ⟪(x : H), q⟫) :
    ∃ hp : p ∈ D, L ⟨p, hp⟩ = q := by
  rcases hsurj (p + q) with ⟨x₀, hx₀⟩
  have hdiff : ∀ x : D, ⟪(x : H) + L x, p - (x₀ : H)⟫ = 0 := fun x => by
    have h1 : ⟪(x : H) + L x, p⟫ = ⟪(x : H), p + q⟫ := by
      rw [inner_add_left, hadj x, inner_add_right]
    have h2 : ⟪(x : H) + L x, (x₀ : H)⟫ = ⟪(x : H), p + q⟫ := by
      rw [inner_add_left, hsym x x₀, ← inner_add_right, hx₀]
    rw [inner_sub_right, h1, h2, sub_self]
  rcases hsurj (p - (x₀ : H)) with ⟨x₁, hx₁⟩
  have h0 : ⟪p - (x₀ : H), p - (x₀ : H)⟫ = 0 := by
    have := hdiff x₁; rwa [hx₁] at this
  have hpeq : p = (x₀ : H) := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  refine ⟨hpeq ▸ x₀.2, ?_⟩
  have hsub : (⟨p, hpeq ▸ x₀.2⟩ : D) = x₀ := Subtype.ext hpeq
  rw [hsub]
  exact add_left_cancel (a := (x₀ : H)) (hx₀.trans (hpeq ▸ rfl))

private theorem inner_self_re_eq_sq (u : H) : (⟪u, u⟫).re = ‖u‖ ^ 2 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) u
  exact h.symm

private theorem inner_self_im_eq_zero (u : H) : (⟪u, u⟫).im = 0 :=
  Complex.conj_eq_iff_im.mp (inner_conj_symm u u)

private theorem norm_le_one_add (D : Submodule ℂ H) (L : D →ₗ[ℂ] H)
    (hnn : ∀ x : D, 0 ≤ (⟪(x : H), L x⟫).re) (x : D) :
    ‖(x : H)‖ ≤ ‖(x : H) + L x‖ := by
  by_cases hx : (x : H) = 0
  · rw [hx, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx
    have hre : ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), (x : H) + L x⟫).re := by
      rw [inner_add_right, Complex.add_re, inner_self_re_eq_sq]
      linarith [hnn x]
    have hcs : (⟪(x : H), (x : H) + L x⟫).re ≤ ‖(x : H)‖ * ‖(x : H) + L x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

private theorem norm_le_one_add_sq (D : Submodule ℂ H) (L : D →ₗ[ℂ] H)
    (hsym : ∀ x y : D, ⟪L x, (y : H)⟫ = ⟪(x : H), L y⟫)
    (x : D) (hx : L x ∈ D) :
    ‖(x : H)‖ ≤ ‖(x : H) + L ⟨L x, hx⟩‖ := by
  by_cases h0 : (x : H) = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr h0
    have hnn : 0 ≤ (⟪(x : H), L ⟨L x, hx⟩⟫).re := by
      rw [← hsym x ⟨L x, hx⟩, inner_self_re_eq_sq]
      exact sq_nonneg _
    have hre : ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), (x : H) + L ⟨L x, hx⟩⟫).re := by
      rw [inner_add_right, Complex.add_re, inner_self_re_eq_sq]
      linarith
    have hcs : (⟪(x : H), (x : H) + L ⟨L x, hx⟩⟫).re ≤
        ‖(x : H)‖ * ‖(x : H) + L ⟨L x, hx⟩‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

/-! ## Section 4: The Hilbert `C(OnePoint ℕ, ℂ)`-module `C(OnePoint ℕ, H)` -/

private abbrev X : Type := OnePoint ℕ
private abbrev A : Type := C(X, ℂ)
private abbrev M : Type := C(X, H)

private theorem spectralOrder_nonneg_of_pointwise (a : A)
    (hre : ∀ t : X, 0 ≤ (a t).re) (him : ∀ t : X, (a t).im = 0) :
    (CStarAlgebra.spectralOrder A).le 0 a := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let b : A := ⟨fun t : X => (Real.sqrt (a t).re : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp a.2))⟩
  have hab : a = star b * b := ContinuousMap.ext fun t => by
    show a t = star (Real.sqrt (a t).re : ℂ) * (Real.sqrt (a t).re : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hre t)]
    exact Complex.ext rfl (him t)
  rw [hab]
  exact star_mul_self_nonneg b

private noncomputable def modE : HilbertCStarModule A M where
  smulRight f a := ⟨fun t : X => a t • f t, a.2.smul f.2⟩
  smulRight_add_left f g a := ContinuousMap.ext fun t => smul_add (a t) (f t) (g t)
  smulRight_add_right f a b := ContinuousMap.ext fun t => add_smul (a t) (b t) (f t)
  smulRight_mul f a b := ContinuousMap.ext fun t => by
    show b t • (a t • f t) = (a t * b t) • f t
    rw [smul_smul, mul_comm]
  smulRight_smul_left c f a := ContinuousMap.ext fun t => smul_comm (a t) c (f t)
  smulRight_smul_right c f a := ContinuousMap.ext fun t => by
    show (c * a t) • f t = c • (a t • f t)
    rw [mul_smul]
  inner f g := ⟨fun t : X => ⟪f t, g t⟫, f.2.inner g.2⟩
  inner_add_right f g h := ContinuousMap.ext fun t => inner_add_right (f t) (g t) (h t)
  inner_smul_right_complex c f g := ContinuousMap.ext fun t => inner_smul_right (f t) (g t) c
  inner_smulRight f g a := ContinuousMap.ext fun t => by
    show ⟪f t, a t • g t⟫ = ⟪f t, g t⟫ * a t
    rw [inner_smul_right, mul_comm]
  inner_conj_symm f g := ContinuousMap.ext fun t => (inner_conj_symm (g t) (f t)).symm
  inner_self_nonneg f := spectralOrder_nonneg_of_pointwise _
    (fun t => by
      show 0 ≤ (⟪f t, f t⟫).re
      rw [inner_self_re_eq_sq]; exact sq_nonneg _)
    (fun t => inner_self_im_eq_zero (f t))
  inner_self_eq_zero f hf := ContinuousMap.ext fun t => by
    have ht : ⟪f t, f t⟫ = 0 := congr_fun (congr_arg DFunLike.coe hf) t
    exact inner_self_eq_zero.mp ht
  norm_eq f := by
    set a : A := ⟨fun t : X => ⟪f t, f t⟫, f.2.inner f.2⟩
    have hpt : ∀ t : X, ‖a t‖ = ‖f t‖ ^ 2 := fun t => by
      show ‖⟪f t, f t⟫‖ = ‖f t‖ ^ 2
      have heq : ⟪f t, f t⟫ = ((‖f t‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ext (by rw [inner_self_re_eq_sq, Complex.ofReal_re])
          (by rw [inner_self_im_eq_zero, Complex.ofReal_im])
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_sq : ‖a‖ = ‖f‖ ^ 2 := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (sq_nonneg ‖f‖)]
        intro t
        rw [hpt t]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f t) 2
      · have hle : ‖f‖ ≤ Real.sqrt ‖a‖ := by
          rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
          intro t
          rw [← Real.sqrt_sq (norm_nonneg (f t)), ← hpt t]
          exact Real.sqrt_le_sqrt (ContinuousMap.norm_coe_le_norm a t)
        have hsq := mul_self_le_mul_self (norm_nonneg f) hle
        rw [Real.mul_self_sqrt (norm_nonneg a)] at hsq
        nlinarith [sq_nonneg ‖f‖]
    rw [hnorm_sq, Real.sqrt_sq (norm_nonneg f)]

/-! ## Section 5: The densely defined symmetric non-negative operator `opT` -/

private def IsPairAt (t : X) (u w : H) : Prop :=
  match t with
  | none => ∃ hu : u ∈ domS, opF ⟨u, hu.1⟩ = w
  | some n =>
      if Even n then ∃ hu : u ∈ domF, opF ⟨u, hu⟩ = w
      else ∃ hu : u ∈ domK, opK ⟨u, hu⟩ = w

private theorem isPairAt_unique {t : X} {u w₁ w₂ : H}
    (h₁ : IsPairAt t u w₁) (h₂ : IsPairAt t u w₂) : w₁ = w₂ := by
  cases t with
  | none =>
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  | some n =>
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · simp only [IsPairAt, if_neg hev] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

private theorem isPairAt_zero (t : X) : IsPairAt t 0 0 := by
  cases t with
  | none => exact ⟨domS.zero_mem, map_zero opF⟩
  | some n =>
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev]; exact ⟨domF.zero_mem, map_zero opF⟩
    · simp only [IsPairAt, if_neg hev]; exact ⟨domK.zero_mem, map_zero opK⟩

private theorem isPairAt_add {t : X} {u₁ w₁ u₂ w₂ : H}
    (h₁ : IsPairAt t u₁ w₁) (h₂ : IsPairAt t u₂ w₂) :
    IsPairAt t (u₁ + u₂) (w₁ + w₂) := by
  cases t with
  | none =>
    rcases h₁ with ⟨hu₁, rfl⟩; rcases h₂ with ⟨hu₂, rfl⟩
    exact ⟨domS.add_mem hu₁ hu₂, map_add opF ⟨u₁, hu₁.1⟩ ⟨u₂, hu₂.1⟩⟩
  | some n =>
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev] at h₁ h₂ ⊢
      rcases h₁ with ⟨hu₁, rfl⟩; rcases h₂ with ⟨hu₂, rfl⟩
      exact ⟨domF.add_mem hu₁ hu₂, map_add opF ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩⟩
    · simp only [IsPairAt, if_neg hev] at h₁ h₂ ⊢
      rcases h₁ with ⟨hu₁, rfl⟩; rcases h₂ with ⟨hu₂, rfl⟩
      exact ⟨domK.add_mem hu₁ hu₂, map_add opK ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩⟩

private theorem isPairAt_smul (c : ℂ) {t : X} {u w : H}
    (h : IsPairAt t u w) : IsPairAt t (c • u) (c • w) := by
  cases t with
  | none =>
    rcases h with ⟨hu, hw⟩
    exact ⟨domS.smul_mem c hu, by rw [← hw]; exact map_smul opF c ⟨u, hu.1⟩⟩
  | some n =>
    dsimp only [IsPairAt] at h ⊢
    by_cases hev : Even n
    · rw [if_pos hev] at h ⊢
      rcases h with ⟨hu, hw⟩
      exact ⟨domF.smul_mem c hu, by rw [← hw]; exact map_smul opF c ⟨u, hu⟩⟩
    · rw [if_neg hev] at h ⊢
      rcases h with ⟨hu, hw⟩
      exact ⟨domK.smul_mem c hu, by rw [← hw]; exact map_smul opK c ⟨u, hu⟩⟩

private theorem isPairAt_of_domS (t : X) {u : H} (hu : u ∈ domS) :
    IsPairAt t u (opF ⟨u, hu.1⟩) := by
  cases t with
  | none => exact ⟨hu, rfl⟩
  | some n =>
    dsimp only [IsPairAt]
    by_cases hev : Even n
    · rw [if_pos hev]; exact ⟨hu.1, rfl⟩
    · rw [if_neg hev]; exact ⟨domS_le_domK hu, opK_of_domS hu⟩

private theorem isPairAt_symm {t : X} {u₁ w₁ u₂ w₂ : H}
    (h₁ : IsPairAt t u₁ w₁) (h₂ : IsPairAt t u₂ w₂) : ⟪w₁, u₂⟫ = ⟪u₁, w₂⟫ := by
  cases t with
  | none =>
    rcases h₁ with ⟨hu₁, hw₁⟩; rcases h₂ with ⟨hu₂, hw₂⟩
    rw [← hw₁, ← hw₂]
    exact opF_symm ⟨u₁, hu₁.1⟩ ⟨u₂, hu₂.1⟩
  | some n =>
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev] at h₁ h₂
      rcases h₁ with ⟨hu₁, hw₁⟩; rcases h₂ with ⟨hu₂, hw₂⟩
      rw [← hw₁, ← hw₂]
      exact opF_symm ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    · simp only [IsPairAt, if_neg hev] at h₁ h₂
      rcases h₁ with ⟨hu₁, hw₁⟩; rcases h₂ with ⟨hu₂, hw₂⟩
      rw [← hw₁, ← hw₂]
      exact opK_symm ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩

private theorem isPairAt_nonneg {t : X} {u w : H} (h : IsPairAt t u w) :
    0 ≤ (⟪u, w⟫).re ∧ (⟪u, w⟫).im = 0 := by
  cases t with
  | none =>
    rcases h with ⟨hu, hw⟩; rw [← hw]
    exact ⟨opF_nonneg_re ⟨u, hu.1⟩, opF_nonneg_im ⟨u, hu.1⟩⟩
  | some n =>
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev] at h
      rcases h with ⟨hu, hw⟩; rw [← hw]
      exact ⟨opF_nonneg_re ⟨u, hu⟩, opF_nonneg_im ⟨u, hu⟩⟩
    · simp only [IsPairAt, if_neg hev] at h
      rcases h with ⟨hu, hw⟩; rw [← hw]
      exact ⟨opK_nonneg_re ⟨u, hu⟩, opK_nonneg_im ⟨u, hu⟩⟩

private def IsGraphT (f g : M) : Prop :=
  ∀ t : X, IsPairAt t (f t) (g t)

private theorem isGraphT_unique {f g₁ g₂ : M}
    (h₁ : IsGraphT f g₁) (h₂ : IsGraphT f g₂) : g₁ = g₂ :=
  ContinuousMap.ext fun t => isPairAt_unique (h₁ t) (h₂ t)

private noncomputable def domT : Submodule ℂ M where
  carrier := {f : M | ∃ g : M, IsGraphT f g}
  zero_mem' := ⟨0, fun t => by simpa using isPairAt_zero t⟩
  add_mem' {f₁ f₂} h₁ h₂ := by
    rcases h₁ with ⟨g₁, hg₁⟩; rcases h₂ with ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, fun t => isPairAt_add (hg₁ t) (hg₂ t)⟩
  smul_mem' c {f} hf := by
    rcases hf with ⟨g, hg⟩
    exact ⟨c • g, fun t => isPairAt_smul c (hg t)⟩

private theorem domT_smulRight_mem {f : M} (a : A) (hf : f ∈ domT) :
    modE.smulRight f a ∈ domT := by
  rcases hf with ⟨g, hg⟩
  exact ⟨modE.smulRight g a, fun t => isPairAt_smul (a t) (hg t)⟩

private noncomputable def opTFun (f : domT) : M := Classical.choose f.2

private theorem opTFun_spec (f : domT) : IsGraphT (f : M) (opTFun f) :=
  Classical.choose_spec f.2

private noncomputable def opTLin : domT →ₗ[ℂ] M where
  toFun := opTFun
  map_add' f₁ f₂ :=
    isGraphT_unique (opTFun_spec (f₁ + f₂))
      (fun t => isPairAt_add (opTFun_spec f₁ t) (opTFun_spec f₂ t))
  map_smul' c f :=
    isGraphT_unique (opTFun_spec (c • f))
      (fun t => isPairAt_smul c (opTFun_spec f t))

private noncomputable def opT : UnboundedOperator modE where
  domain := domT
  smulRight_mem := domT_smulRight_mem
  toFun := opTLin
  map_smulRight f a :=
    isGraphT_unique (opTFun_spec ⟨modE.smulRight (f : M) a, domT_smulRight_mem a f.2⟩)
      (fun t => isPairAt_smul (a t) (opTFun_spec f t))

private theorem opT_spec (f : opT.domain) : IsGraphT (f : M) (opT.toFun f) :=
  opTFun_spec f

private def inftyX : X := none

private theorem continuous_step_onePoint {Z : Type*} [TopologicalSpace Z]
    (N : ℕ) (val : ℕ → Z) (zInf : Z) (htail : ∀ n : ℕ, N ≤ n → val n = zInf) :
    Continuous (fun t : X => match t with | none => zInf | some n => val n) := by
  let F : X → Z := fun t => match t with | none => zInf | some n => val n
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro t
  cases t with
  | some n =>
    have hnot : (OnePoint.infty : X) ∉ ({(n : X)} : Set X) := by simp
    have hopen : IsOpen ({(n : X)} : Set X) :=
      (OnePoint.isOpen_iff_of_notMem hnot).mpr (isOpen_discrete _)
    have hev : (fun _ : X => val n) =ᶠ[𝓝 (n : X)] F :=
      Filter.mem_of_superset (hopen.mem_nhds rfl) fun s hs => by
        rw [Set.mem_singleton_iff.mp hs]; rfl
    exact continuousAt_const.congr hev
  | none =>
    let K : Set ℕ := (Finset.range N : Set ℕ)
    have hK : IsCompact K := (Finset.range N).finite_toSet.isCompact
    let U : Set X := (((↑) : ℕ → X) '' K)ᶜ
    have hmem : (OnePoint.infty : X) ∈ U := by
      rintro ⟨k, _, hk⟩; exact OnePoint.coe_ne_infty k hk
    have hpre : (((↑) : ℕ → X) ⁻¹' U)ᶜ = K := by
      ext m; simp [U, OnePoint.coe_injective.eq_iff]
    have hopen : IsOpen U :=
      (OnePoint.isOpen_iff_of_mem hmem).mpr ⟨by rw [hpre]; exact isClosed_discrete K,
        by rw [hpre]; exact hK⟩
    have hev : (fun _ : X => zInf) =ᶠ[𝓝 (OnePoint.infty : X)] F :=
      Filter.mem_of_superset (hopen.mem_nhds hmem) fun s hs => by
        cases s using OnePoint.rec with
        | infty => rfl
        | coe m =>
          have hm : m ∉ K := fun hmk => hs ⟨m, hmk, rfl⟩
          have hge : N ≤ m := by simpa [K, Finset.mem_range] using hm
          exact (htail m hge).symm
    exact continuousAt_const.congr hev

private theorem tendsto_coe_atTop_infty :
    Tendsto (fun n : ℕ => (n : X)) atTop (𝓝 inftyX) := by
  rw [tendsto_nhds]
  intro U hU hmem
  have hmem' : (OnePoint.infty : X) ∈ U := hmem
  rcases (OnePoint.isOpen_iff_of_mem hmem').mp hU with ⟨_, hK⟩
  have hfin : ((((↑) : ℕ → X) ⁻¹' U)ᶜ).Finite := hK.finite_of_discrete
  let S : Finset ℕ := hfin.toFinset
  refine Filter.mem_atTop_sets.mpr ⟨S.sup id + 1, fun n hn => ?_⟩
  by_contra hnot
  have hle : n ≤ S.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnot)
  omega

private theorem opT_dense : IsDenselyDefined opT := by
  rw [IsDenselyDefined, Metric.dense_iff]
  intro h ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hcont : Tendsto (fun n : ℕ => h (n : X)) atTop (𝓝 (h inftyX)) :=
    h.2.continuousAt.tendsto.comp tendsto_coe_atTop_infty
  rw [Metric.tendsto_atTop] at hcont
  obtain ⟨N, hN⟩ := hcont (ε / 2) hhalf
  obtain ⟨uInf, huInfD, huInfS⟩ := Metric.dense_iff.mp domS_dense (h inftyX) (ε / 2) hhalf
  rw [Metric.mem_ball] at huInfD
  have hex : ∀ n : ℕ, ∃ u : H, u ∈ domS ∧ dist u (h (n : X)) < ε := fun n => by
    obtain ⟨u, huD, huS⟩ := Metric.dense_iff.mp domS_dense (h (n : X)) ε hε
    rw [Metric.mem_ball] at huD
    exact ⟨u, huS, huD⟩
  choose uSeq huSeqS huSeqD using hex
  let val : ℕ → H := fun n => if n < N then uSeq n else uInf
  let f : M := ⟨fun t : X => match t with | none => uInf | some n => val n,
    continuous_step_onePoint N val uInf fun n hn => if_neg (not_lt.mpr hn)⟩
  let wVal : ℕ → H := fun n =>
    if hn : n < N then opF ⟨uSeq n, (huSeqS n).1⟩ else opF ⟨uInf, huInfS.1⟩
  let g : M := ⟨fun t : X => match t with | none => opF ⟨uInf, huInfS.1⟩ | some n => wVal n,
    continuous_step_onePoint N wVal (opF ⟨uInf, huInfS.1⟩) fun n hn => dif_neg (not_lt.mpr hn)⟩
  have hfg : IsGraphT f g := fun t => by
    cases t with
    | none => exact isPairAt_of_domS none huInfS
    | some n =>
      by_cases hn : n < N
      · show IsPairAt (some n) (val n) (wVal n)
        simp only [val, wVal, if_pos hn, dif_pos hn]
        exact isPairAt_of_domS (some n) (huSeqS n)
      · show IsPairAt (some n) (val n) (wVal n)
        simp only [val, wVal, if_neg hn, dif_neg hn]
        exact isPairAt_of_domS (some n) huInfS
  have hfmem : f ∈ opT.domain := ⟨g, hfg⟩
  have hdist : dist f h < ε := by
    obtain ⟨r, hr_lt, hr_bound⟩ : ∃ r : ℝ, r < ε ∧ ∀ t : X, dist (f t) (h t) ≤ r := by
      let S : Finset ℝ := (Finset.range N).image (fun n => dist (uSeq n) (h (n : X)))
      let r0 : ℝ := dist uInf (h inftyX) + ε / 2
      have hr0 : r0 < ε := by dsimp only [r0]; linarith
      let S' : Finset ℝ := insert r0 S
      have hne : S'.Nonempty := Finset.insert_nonempty r0 S
      refine ⟨S'.max' hne, (Finset.max'_lt_iff S' hne).mpr fun x hx => ?_, fun t => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hr0
        · rcases Finset.mem_image.mp hxS with ⟨n, _, rfl⟩
          exact huSeqD n
      · cases t with
        | none =>
          have h1 : dist uInf (h inftyX) ≤ r0 := by dsimp only [r0]; linarith
          exact h1.trans (Finset.le_max' S' r0 (Finset.mem_insert_self r0 S))
        | some n =>
          show dist (val n) (h (n : X)) ≤ S'.max' hne
          by_cases hn : n < N
          · simp only [val, if_pos hn]
            refine Finset.le_max' S' _ (Finset.mem_insert_of_mem ?_)
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
          · simp only [val, if_neg hn]
            have hge : N ≤ n := not_lt.mp hn
            have h1 : dist uInf (h (n : X)) ≤ r0 := by
              calc
                dist uInf (h (n : X)) ≤ dist uInf (h inftyX) + dist (h inftyX) (h (n : X)) :=
                  dist_triangle _ _ _
                _ = dist uInf (h inftyX) + dist (h (n : X)) (h inftyX) := by
                  rw [dist_comm (h inftyX)]
                _ ≤ dist uInf (h inftyX) + ε / 2 := by linarith [(hN n hge).le]
            exact h1.trans (Finset.le_max' S' r0 (Finset.mem_insert_self r0 S))
    have hle : dist f h ≤ r :=
      (ContinuousMap.dist_le (dist_nonneg.trans (hr_bound none))).mpr hr_bound
    exact lt_of_le_of_lt hle hr_lt
  refine ⟨f, ?_, hfmem⟩
  rwa [Metric.mem_ball]

private theorem opT_symm : IsSymmetric opT := fun f₁ f₂ =>
  ContinuousMap.ext fun t => isPairAt_symm (opT_spec f₁ t) (opT_spec f₂ t)

private theorem opT_nonneg : IsNonneg opT := fun f =>
  spectralOrder_nonneg_of_pointwise _
    (fun t => (isPairAt_nonneg (opT_spec f t)).1)
    (fun t => (isPairAt_nonneg (opT_spec f t)).2)

/-! ## Section 6: Self-adjointness `opT* = opT` and non-existence of regular extensions -/

private noncomputable def indMap (n : ℕ) (u : H) : M :=
  ⟨fun t : X => match t with | none => 0 | some m => if m = n then u else 0,
    continuous_step_onePoint (n + 1) (fun m => if m = n then u else 0) 0
      fun m hm => if_neg (by omega)⟩

private theorem indMap_self (n : ℕ) (u : H) : (indMap n u) (n : X) = u :=
  if_pos rfl

private theorem indMap_isGraphT (n : ℕ) {u w : H} (h : IsPairAt (some n) u w) :
    IsGraphT (indMap n u) (indMap n w) := fun t => by
  cases t with
  | none => exact isPairAt_zero none
  | some m =>
    show IsPairAt (some m) (if m = n then u else 0) (if m = n then w else 0)
    by_cases hmn : m = n
    · subst hmn; simp only [if_true]; exact h
    · simp only [if_neg hmn]; exact isPairAt_zero (some m)

private theorem opT_adjoint_sub {p q : M} (hadj : IsAdjointPair opT p q) :
    IsGraphT p q := by
  have hfin : ∀ n : ℕ, IsPairAt (some n) (p (n : X)) (q (n : X)) := fun n => by
    by_cases hev : Even n
    · simp only [IsPairAt, if_pos hev]
      refine sa_of_symm_surj domF opF opF_symm opF_surj fun x => ?_
      have hp0 : IsPairAt (some n) (x : H) (opF x) := by
        dsimp only [IsPairAt]; rw [if_pos hev]; exact ⟨x.2, rfl⟩
      have hgr : IsGraphT (indMap n (x : H)) (indMap n (opF x)) := indMap_isGraphT n hp0
      have hmem : indMap n (x : H) ∈ opT.domain := ⟨indMap n (opF x), hgr⟩
      have htf : opT.toFun ⟨indMap n (x : H), hmem⟩ = indMap n (opF x) :=
        isGraphT_unique (opT_spec ⟨indMap n (x : H), hmem⟩) hgr
      have heval := congr_fun (congr_arg DFunLike.coe (hadj ⟨indMap n (x : H), hmem⟩)) (n : X)
      change ⟪(opT.toFun ⟨indMap n (x : H), hmem⟩) (n : X), p (n : X)⟫ =
        ⟪(indMap n (x : H)) (n : X), q (n : X)⟫ at heval
      rwa [htf, indMap_self, indMap_self] at heval
    · simp only [IsPairAt, if_neg hev]
      refine sa_of_symm_surj domK opK opK_symm opK_surj fun x => ?_
      have hp0 : IsPairAt (some n) (x : H) (opK x) := by
        dsimp only [IsPairAt]; rw [if_neg hev]; exact ⟨x.2, rfl⟩
      have hgr : IsGraphT (indMap n (x : H)) (indMap n (opK x)) := indMap_isGraphT n hp0
      have hmem : indMap n (x : H) ∈ opT.domain := ⟨indMap n (opK x), hgr⟩
      have htf : opT.toFun ⟨indMap n (x : H), hmem⟩ = indMap n (opK x) :=
        isGraphT_unique (opT_spec ⟨indMap n (x : H), hmem⟩) hgr
      have heval := congr_fun (congr_arg DFunLike.coe (hadj ⟨indMap n (x : H), hmem⟩)) (n : X)
      change ⟪(opT.toFun ⟨indMap n (x : H), hmem⟩) (n : X), p (n : X)⟫ =
        ⟪(indMap n (x : H)) (n : X), q (n : X)⟫ at heval
      rwa [htf, indMap_self, indMap_self] at heval
  intro t
  cases t with
  | some n => exact hfin n
  | none =>
    have hp_tend : Tendsto (fun n : ℕ => p (n : X)) atTop (𝓝 (p inftyX)) :=
      p.2.continuousAt.tendsto.comp tendsto_coe_atTop_infty
    have hq_tend : Tendsto (fun n : ℕ => q (n : X)) atTop (𝓝 (q inftyX)) :=
      q.2.continuousAt.tendsto.comp tendsto_coe_atTop_infty
    have hpq_tend :
        Tendsto (fun n : ℕ => p (n : X) + q (n : X)) atTop (𝓝 (p inftyX + q inftyX)) :=
      hp_tend.add hq_tend
    -- Even subsequence yields `p inftyX ∈ domF` and `opF ⟨p inftyX, _⟩ = q inftyX`.
    rcases opF_surj (p inftyX + q inftyX) with ⟨xInf, hxInf⟩
    have hev_sub : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id
    have hev_conv : Tendsto (fun m : ℕ => p ((2 * m : ℕ) : X)) atTop (𝓝 (xInf : H)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp (hpq_tend.comp hev_sub))
      have hm := hfin (2 * m)
      have hev : Even (2 * m) := ⟨m, by ring⟩
      simp only [IsPairAt, if_pos hev] at hm
      rcases hm with ⟨hpm, hqm⟩
      let d : domF := ⟨p ((2 * m : ℕ) : X), hpm⟩ - xInf
      have h1 := norm_le_one_add domF opF opF_nonneg_re d
      have hd1 : (d : H) = p ((2 * m : ℕ) : X) - (xInf : H) := rfl
      have hd2 : (d : H) + opF d =
          (p ((2 * m : ℕ) : X) + q ((2 * m : ℕ) : X)) - (p inftyX + q inftyX) := by
        simp only [d, Submodule.coe_sub, map_sub, hqm, ← hxInf]; abel
      rw [hd2, hd1] at h1
      exact h1
    have hp_eq_x : p inftyX = (xInf : H) := tendsto_nhds_unique (hp_tend.comp hev_sub) hev_conv
    have hpF : p inftyX ∈ domF := hp_eq_x ▸ xInf.2
    have hqF : opF ⟨p inftyX, hpF⟩ = q inftyX := by
      have hsub : (⟨p inftyX, hpF⟩ : domF) = xInf := Subtype.ext hp_eq_x
      rw [hsub]
      exact add_left_cancel (a := p inftyX) (by rw [hp_eq_x, hxInf, ← hp_eq_x])
    -- Odd subsequence yields `p inftyX ∈ domK`.
    rcases opK_surj (p inftyX + q inftyX) with ⟨yInf, hyInf⟩
    have hodd_sub : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m + 1 by omega) tendsto_id
    have hodd_conv : Tendsto (fun m : ℕ => p ((2 * m + 1 : ℕ) : X)) atTop (𝓝 (yInf : H)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp (hpq_tend.comp hodd_sub))
      have hm := hfin (2 * m + 1)
      have hnotev : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
      simp only [IsPairAt, if_neg hnotev] at hm
      rcases hm with ⟨hpm, hqm⟩
      let d : domK := ⟨p ((2 * m + 1 : ℕ) : X), hpm⟩ - yInf
      have h1 := norm_le_one_add domK opK opK_nonneg_re d
      have hd1 : (d : H) = p ((2 * m + 1 : ℕ) : X) - (yInf : H) := rfl
      have hd2 : (d : H) + opK d =
          (p ((2 * m + 1 : ℕ) : X) + q ((2 * m + 1 : ℕ) : X)) - (p inftyX + q inftyX) := by
        simp only [d, Submodule.coe_sub, map_sub, hqm, ← hyInf]; abel
      rw [hd2, hd1] at h1
      exact h1
    have hp_eq_y : p inftyX = (yInf : H) := tendsto_nhds_unique (hp_tend.comp hodd_sub) hodd_conv
    have hpK : p inftyX ∈ domK := hp_eq_y ▸ yInf.2
    exact ⟨domF_inf_domK hpF hpK, hqF⟩

private theorem no_regular_selfAdjoint_extension (S : UnboundedOperator modE)
    (hext : IsExtension opT S) (hreg : IsRegular S) (hsa : IsSelfAdjointOp S) : False := by
  rcases hext with ⟨hle, hagree⟩
  rcases hsa with ⟨_, hSsym, hSadj⟩
  have hS_graph : ∀ y : S.domain, IsGraphT (y : M) (S.toFun y) := fun y =>
    opT_adjoint_sub fun f => by
      rw [← hagree f]
      exact hSsym ⟨(f : M), hle f.2⟩ y
  let g₀ : M := ContinuousMap.const X vecW
  let δ : ℝ := (1 / 8 : ℝ) * ‖vecW‖
  have hδ : 0 < δ := mul_pos (by norm_num) norm_vecW_pos
  obtain ⟨w, hw_ball, x, z, hxz_adj, hw_eq⟩ :=
    Metric.dense_iff.mp hreg.2.2.2 g₀ δ hδ
  have hwnorm : ‖w - g₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw_ball
  rcases hSadj (S.toFun x) z hxz_adj with ⟨hsx, hzsx⟩
  have hgx1 : IsGraphT (x : M) (S.toFun x) := hS_graph x
  have hgx2 : IsGraphT (S.toFun x) z := by
    rw [← hzsx]; exact hS_graph ⟨S.toFun x, hsx⟩
  let uF : H := resF2 vecW
  have hev_est : ∀ m : ℕ, ‖(x : M) ((2 * m : ℕ) : X) - uF‖ < δ := fun m => by
    have h1 := hgx1 ((2 * m : ℕ) : X)
    have h2 := hgx2 ((2 * m : ℕ) : X)
    have hev : Even (2 * m) := ⟨m, by ring⟩
    simp only [IsPairAt, if_pos hev] at h1 h2
    rcases h1 with ⟨hx1, hx1eq⟩
    rcases h2 with ⟨hx2, hx2eq⟩
    let d1 : domF := ⟨(x : M) ((2 * m : ℕ) : X), hx1⟩ - ⟨uF, resF2_mem1 vecW⟩
    have hd1_op : opF d1 = (S.toFun x) ((2 * m : ℕ) : X) - opF ⟨uF, resF2_mem1 vecW⟩ := by
      simp only [d1, map_sub, hx1eq]
    have hd1_mem : opF d1 ∈ domF := hd1_op ▸ domF.sub_mem hx2 (resF2_mem2 vecW)
    have hle1 := norm_le_one_add_sq domF opF opF_symm d1 hd1_mem
    have hsub2 : (⟨opF d1, hd1_mem⟩ : domF) =
        ⟨(S.toFun x) ((2 * m : ℕ) : X), hx2⟩ -
          ⟨opF ⟨uF, resF2_mem1 vecW⟩, resF2_mem2 vecW⟩ :=
      Subtype.ext hd1_op
    have hrhs : (d1 : H) + opF ⟨opF d1, hd1_mem⟩ = (w - g₀) ((2 * m : ℕ) : X) := by
      rw [hsub2, map_sub, hx2eq]
      change ((x : M) ((2 * m : ℕ) : X) - uF) +
        (z ((2 * m : ℕ) : X) - opF ⟨opF ⟨uF, resF2_mem1 vecW⟩, resF2_mem2 vecW⟩) =
        w ((2 * m : ℕ) : X) - vecW
      have hweval : (x : M) ((2 * m : ℕ) : X) + z ((2 * m : ℕ) : X) = w ((2 * m : ℕ) : X) :=
        congr_fun (congr_arg DFunLike.coe hw_eq) ((2 * m : ℕ) : X)
      have huf : uF + opF ⟨opF ⟨uF, resF2_mem1 vecW⟩, resF2_mem2 vecW⟩ = vecW :=
        resF2_spec vecW
      rw [show ((x : M) ((2 * m : ℕ) : X) - uF) +
          (z ((2 * m : ℕ) : X) - opF ⟨opF ⟨uF, resF2_mem1 vecW⟩, resF2_mem2 vecW⟩) =
          ((x : M) ((2 * m : ℕ) : X) + z ((2 * m : ℕ) : X)) -
            (uF + opF ⟨opF ⟨uF, resF2_mem1 vecW⟩, resF2_mem2 vecW⟩) by abel,
        hweval, huf]
    rw [hrhs] at hle1
    exact lt_of_le_of_lt
      (hle1.trans (ContinuousMap.norm_coe_le_norm (w - g₀) ((2 * m : ℕ) : X))) hwnorm
  have hodd_est : ∀ m : ℕ, ‖(x : M) ((2 * m + 1 : ℕ) : X) - vecW‖ < δ := fun m => by
    have h1 := hgx1 ((2 * m + 1 : ℕ) : X)
    have h2 := hgx2 ((2 * m + 1 : ℕ) : X)
    have hnotev : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    simp only [IsPairAt, if_neg hnotev] at h1 h2
    rcases h1 with ⟨hx1, hx1eq⟩
    rcases h2 with ⟨hx2, hx2eq⟩
    let d1 : domK := ⟨(x : M) ((2 * m + 1 : ℕ) : X), hx1⟩ - ⟨vecW, vecW_mem_domK⟩
    have hd1_op : opK d1 = (S.toFun x) ((2 * m + 1 : ℕ) : X) := by
      simp only [d1, map_sub, hx1eq, opK_vecW, sub_zero]
    have hd1_mem : opK d1 ∈ domK := hd1_op ▸ hx2
    have hle1 := norm_le_one_add_sq domK opK opK_symm d1 hd1_mem
    have hsub2 : (⟨opK d1, hd1_mem⟩ : domK) = ⟨(S.toFun x) ((2 * m + 1 : ℕ) : X), hx2⟩ :=
      Subtype.ext hd1_op
    have hrhs : (d1 : H) + opK ⟨opK d1, hd1_mem⟩ = (w - g₀) ((2 * m + 1 : ℕ) : X) := by
      rw [hsub2, hx2eq]
      change ((x : M) ((2 * m + 1 : ℕ) : X) - vecW) + z ((2 * m + 1 : ℕ) : X) =
        w ((2 * m + 1 : ℕ) : X) - vecW
      have hweval :
          (x : M) ((2 * m + 1 : ℕ) : X) + z ((2 * m + 1 : ℕ) : X) =
            w ((2 * m + 1 : ℕ) : X) :=
        congr_fun (congr_arg DFunLike.coe hw_eq) ((2 * m + 1 : ℕ) : X)
      rw [← hweval]; abel
    rw [hrhs] at hle1
    exact lt_of_le_of_lt
      (hle1.trans (ContinuousMap.norm_coe_le_norm (w - g₀) ((2 * m + 1 : ℕ) : X))) hwnorm
  have hx_tend : Tendsto (fun n : ℕ => (x : M) (n : X)) atTop (𝓝 ((x : M) inftyX)) :=
    (x : M).2.continuousAt.tendsto.comp tendsto_coe_atTop_infty
  rw [Metric.tendsto_atTop] at hx_tend
  obtain ⟨N, hN⟩ := hx_tend δ hδ
  let m : ℕ := N + 1
  have h1 : ‖vecW - (x : M) ((2 * m + 1 : ℕ) : X)‖ < δ := by
    rw [norm_sub_rev]; exact hodd_est m
  have h2 : ‖(x : M) ((2 * m + 1 : ℕ) : X) - (x : M) inftyX‖ < δ := by
    rw [← dist_eq_norm]; exact hN (2 * m + 1) (by omega)
  have h3 : ‖(x : M) inftyX - (x : M) ((2 * m : ℕ) : X)‖ < δ := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hN (2 * m) (by omega)
  have h4 : ‖(x : M) ((2 * m : ℕ) : X) - uF‖ < δ := hev_est m
  have hupper : ‖vecW - uF‖ < 4 * δ := by
    have htri : ‖vecW - uF‖ ≤
        ‖vecW - (x : M) ((2 * m + 1 : ℕ) : X)‖ +
        ‖(x : M) ((2 * m + 1 : ℕ) : X) - (x : M) inftyX‖ +
        ‖(x : M) inftyX - (x : M) ((2 * m : ℕ) : X)‖ +
        ‖(x : M) ((2 * m : ℕ) : X) - uF‖ := by
      calc
        ‖vecW - uF‖ =
            ‖(vecW - (x : M) ((2 * m + 1 : ℕ) : X)) +
              ((x : M) ((2 * m + 1 : ℕ) : X) - (x : M) inftyX) +
              ((x : M) inftyX - (x : M) ((2 * m : ℕ) : X)) +
              ((x : M) ((2 * m : ℕ) : X) - uF)‖ := by congr 1; abel
        _ ≤ ‖(vecW - (x : M) ((2 * m + 1 : ℕ) : X)) +
              ((x : M) ((2 * m + 1 : ℕ) : X) - (x : M) inftyX) +
              ((x : M) inftyX - (x : M) ((2 * m : ℕ) : X))‖ +
            ‖(x : M) ((2 * m : ℕ) : X) - uF‖ := norm_add_le _ _
        _ ≤ ‖(vecW - (x : M) ((2 * m + 1 : ℕ) : X)) +
              ((x : M) ((2 * m + 1 : ℕ) : X) - (x : M) inftyX)‖ +
            ‖(x : M) inftyX - (x : M) ((2 * m : ℕ) : X)‖ +
            ‖(x : M) ((2 * m : ℕ) : X) - uF‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ _ := by
          gcongr; exact norm_add_le _ _
    linarith
  have hlower : (1 / 2 : ℝ) * ‖vecW‖ ≤ ‖vecW - uF‖ := by
    have hsub : ‖vecW‖ - ‖uF‖ ≤ ‖vecW - uF‖ := norm_sub_norm_le vecW uF
    have huf : ‖uF‖ ≤ (1 / 2 : ℝ) * ‖vecW‖ := norm_resF2_le_half vecW
    linarith
  have h4δ : 4 * δ = (1 / 2 : ℝ) * ‖vecW‖ := by simp only [δ]; ring
  linarith

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_339396.main) := by
  intro hmain
  rcases hmain A M modE opT opT_dense opT_symm opT_nonneg with ⟨S, hext, hreg, hsa⟩
  exact no_regular_selfAdjoint_extension S hext hreg hsa

end Mo339396Proof

/-- Disproof of MO 339396: on the right Hilbert `C(OnePoint ℕ, ℂ)`-module
`C(OnePoint ℕ, ℓ²(ℕ, ℂ))`, the densely defined symmetric non-negative operator interpolating
alternating Friedrichs and Krein-von Neumann fiber extensions of a non-negative deficiency-`(1, 1)`
operator satisfies `T* = T` yet `1 + T* T` fails to have dense range, so `T` admits no regular
self-adjoint extension. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339396.main) :=
  Mo339396Proof.disproof_aux
