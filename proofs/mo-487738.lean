import OMAStatements.S_mo_487738
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases

/-!
# Disproof of MathOverflow 487738

We exhibit a singular zero-dimensional complete intersection germ `(X, 0) = (V(f), 0)` in
`(ℂ², 0)` that is not biholomorphically isomorphic to any zero-dimensional complete intersection
germ `(X̄, 0)` in `(ℂ^m, 0)` defined by real equations (and in particular admits no such real
model with an all-real smooth deformation).

Specifically, let `λ₀ = 2 + i ∈ ℂ` and define `f : ℂ² → ℂ²` by
`f(x, y) = (x y (x - y) (x - λ₀ y), x⁵ + y⁵)`.
* `f` is polynomial (hence complex-analytic at `0`) with `f(0) = 0`, `Df(0) = 0`, and sole complex
  zero `(0, 0)` because `λ₀⁵ + 1 = -37 + 41 i ≠ 0`.
* Every degree-`8` monomial `x^a y^(8 - a)` belongs to `(f₁, f₂)`, and iterated Hadamard expansion
  of convergent power series gives `dim_ℂ 𝒪_{X, 0} < ∞` (with `dim_ℂ 𝒪_{X, 0} ≥ 2`, since `1` and
  `x` are linearly independent modulo `I_f ⊆ 𝔪⁴`) and nilpotency of the maximal ideal `𝔪_X`
  (`𝔪_X⁸ = 0`).
* If `(V(g), 0)` in `(ℂ^m, 0)` has real equations, Schwarz reflection `φ ↦ (w ↦ conj(φ(conj w)))`
  preserves convergent power series and `I_g`, inducing an involutive conjugate-linear ring
  automorphism of `𝒪_{V(g), 0}`, hence an involutive conjugate-linear ring automorphism `τ` of
  `𝒪_{X, 0}`.
* Since `τ` preserves nilpotents, it preserves `𝔪_X` and induces an invertible linear map
  `(u, v) ↦ (a u + b v, c u + d v)` (`a d - b c ≠ 0`) sending the four lines of `f₁` onto the four
  lines of the conjugate quartic `x y (x - y) (x - conj(λ₀) y)`. Projective invariance of the
  cross-ratio then forces `λ₀` to lie among the six anharmonic ratios of `conj(λ₀) = 2 - i`, all
  six of which fail for `λ₀ = 2 + i`.
-/

namespace MO487738Disproof

open Complex Filter Topology
open OMA.S_mo_487738

/-! ## Section 1: The counterexample `f : ℂ² → ℂ²` and degree-8 monomial containment -/

private noncomputable def lam : ℂ := 2 + Complex.I

private noncomputable def clam : ℂ := starRingEnd ℂ lam

private lemma clam_eq : clam = 2 - Complex.I := by
  simp [clam, lam, map_ofNat, sub_eq_add_neg]

private lemma lam_pow5_add_one_ne_zero : lam ^ 5 + 1 ≠ 0 := by
  intro h
  have him : (lam ^ 5 + 1).im = 0 := by rw [h, zero_im]
  have hval : (lam ^ 5 + 1).im = 41 := by
    simp [lam, pow_succ, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
  linarith

private noncomputable def fPoly₁ (x y : ℂ) : ℂ :=
  x * y * (x - y) * (x - lam * y)

private noncomputable def fPoly₂ (x y : ℂ) : ℂ :=
  x ^ 5 + y ^ 5

private noncomputable def fMap (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then fPoly₁ (z 0) (z 1) else fPoly₂ (z 0) (z 1)

private lemma coord_analytic (j : Fin 2) : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z j) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt 0

private lemma fMap_analytic : ∀ i : Fin 2, AnalyticAt ℂ (fun z => fMap z i) 0 := by
  intro i
  have hx := coord_analytic 0
  have hy := coord_analytic 1
  fin_cases i
  · change AnalyticAt ℂ (fun z : Fin 2 → ℂ =>
      z 0 * z 1 * (z 0 - z 1) * (z 0 - lam * z 1)) 0
    exact (((hx.mul hy).mul (hx.sub hy)).mul (hx.sub (analyticAt_const.mul hy)))
  · change AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0 ^ 5 + z 1 ^ 5) 0
    exact (hx.pow 5).add (hy.pow 5)

private lemma fMap_zero : fMap 0 = 0 := by
  ext i
  fin_cases i <;> simp [fMap, fPoly₁, fPoly₂]

private lemma fMap_eq_zero_imp (z : Fin 2 → ℂ) (hz : fMap z = 0) : z = 0 := by
  have h1 : fPoly₁ (z 0) (z 1) = 0 := by simpa [fMap] using congrFun hz 0
  have h2 : fPoly₂ (z 0) (z 1) = 0 := by simpa [fMap] using congrFun hz 1
  simp only [fPoly₁, fPoly₂, mul_eq_zero, sub_eq_zero] at h1 h2
  have hpair : z 0 = 0 ∧ z 1 = 0 := by
    rcases h1 with ((hx | hy) | hxy) | hxl
    · refine ⟨hx, eq_zero_of_pow_eq_zero (n := 5) ?_⟩
      simpa [hx] using h2
    · refine ⟨eq_zero_of_pow_eq_zero (n := 5) ?_, hy⟩
      simpa [hy] using h2
    · have hy5 : (2 : ℂ) * z 1 ^ 5 = 0 := by
        rw [hxy] at h2
        linear_combination h2
      have hy : z 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy5).resolve_left two_ne_zero)
      exact ⟨hxy.trans hy, hy⟩
    · have hy5 : (lam ^ 5 + 1) * z 1 ^ 5 = 0 := by
        rw [hxl] at h2
        linear_combination h2
      have hy : z 1 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy5).resolve_left lam_pow5_add_one_ne_zero)
      exact ⟨by simp [hxl, hy], hy⟩
  ext i
  fin_cases i
  · exact hpair.1
  · exact hpair.2

private lemma fMap_hasFDerivAt_zero :
    HasFDerivAt fMap (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, fMap_zero, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := max ((2 : ℝ) * (1 + ‖lam‖)) 2
  have hC : 0 < C := lt_of_lt_of_le two_pos (le_max_right _ _)
  let δ : ℝ := min 1 (ε / C)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hC)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hδ] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hzε : C * ‖z‖ ≤ ε := by
    have hlt : ‖z‖ ≤ ε / C := (hz.trans_le (min_le_right _ _)).le
    exact (mul_le_mul_of_nonneg_left hlt hC.le).trans (le_of_eq (mul_div_cancel₀ ε hC.ne'))
  have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
  have h1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
  have hbound : ‖fMap z‖ ≤ C * ‖z‖ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (sq_nonneg ‖z‖))]
    intro i
    have hpow2 : ∀ k : ℕ, 2 ≤ k → ‖z‖ ^ k ≤ ‖z‖ ^ 2 := fun k hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add]
      exact mul_le_of_le_one_right (sq_nonneg ‖z‖) (pow_le_one₀ (norm_nonneg z) hz1)
    fin_cases i
    · change ‖fPoly₁ (z 0) (z 1)‖ ≤ C * ‖z‖ ^ 2
      have hsub1 : ‖z 0 - z 1‖ ≤ 2 * ‖z‖ :=
        (norm_sub_le _ _).trans (by linarith)
      have hsub2 : ‖z 0 - lam * z 1‖ ≤ (1 + ‖lam‖) * ‖z‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        nlinarith [norm_nonneg lam]
      have hmul1 : ‖fPoly₁ (z 0) (z 1)‖ ≤ (2 * (1 + ‖lam‖)) * ‖z‖ ^ 4 := by
        simp only [fPoly₁, norm_mul]
        have h01 : ‖z 0‖ * ‖z 1‖ ≤ ‖z‖ * ‖z‖ :=
          mul_le_mul h0 h1 (norm_nonneg _) (norm_nonneg _)
        have h012 : ‖z 0‖ * ‖z 1‖ * ‖z 0 - z 1‖ ≤ ‖z‖ * ‖z‖ * (2 * ‖z‖) :=
          mul_le_mul h01 hsub1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have h0123 : ‖z 0‖ * ‖z 1‖ * ‖z 0 - z 1‖ * ‖z 0 - lam * z 1‖ ≤
            ‖z‖ * ‖z‖ * (2 * ‖z‖) * ((1 + ‖lam‖) * ‖z‖) :=
          mul_le_mul h012 hsub2 (norm_nonneg _) (by positivity)
        exact h0123.trans (le_of_eq (by ring))
      exact hmul1.trans (mul_le_mul (le_max_left _ _) (hpow2 4 (by omega))
        (pow_nonneg (norm_nonneg z) 4) hC.le)
    · change ‖fPoly₂ (z 0) (z 1)‖ ≤ C * ‖z‖ ^ 2
      have hmul2 : ‖fPoly₂ (z 0) (z 1)‖ ≤ 2 * ‖z‖ ^ 5 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_pow]
        have hp0 : ‖z 0‖ ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (norm_nonneg _) h0 5
        have hp1 : ‖z 1‖ ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (norm_nonneg _) h1 5
        linarith
      exact hmul2.trans (mul_le_mul (le_max_right _ _) (hpow2 5 (by omega))
        (pow_nonneg (norm_nonneg z) 5) hC.le)
  calc ‖fMap z‖ ≤ C * ‖z‖ ^ 2 := hbound
    _ = (C * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hzε (norm_nonneg z)

private lemma fMap_not_bijective_fderiv : ¬ Function.Bijective (fderiv ℂ fMap 0) := by
  rw [fMap_hasFDerivAt_zero.fderiv]
  intro hbij
  have hne : (1 : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  exact hne (hbij.1 rfl)

/-- Every degree-`8` monomial `x^a * y^b` (`a + b = 8`) lies in the ideal `(f₁, f₂)` of any
commutative `ℂ`-algebra. -/
private lemma monom_deg8_mem {R : Type*} [CommRing R] [Algebra ℂ R] (x y : R) :
    let I := Ideal.span ({x * y * (x - y) * (x - algebraMap ℂ R lam * y),
      x ^ 5 + y ^ 5} : Set R)
    ∀ a b : ℕ, a + b = 8 → x ^ a * y ^ b ∈ I := by
  intro I
  set c : ℂ →+* R := algebraMap ℂ R
  set g₁ : R := x * y * (x - y) * (x - c lam * y)
  set g₂ : R := x ^ 5 + y ^ 5
  have hg₁ : g₁ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hg₂ : g₂ ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hI2 : c (Complex.I ^ 2) = -1 := by
    rw [Complex.I_sq, map_neg, map_one]
  -- Eliminate `x^5 * y` modulo `g₁`: `x^5 * y ≡ c(8 + 16 I) x^2 y^4 + c(-7 - 16 I) x y^5`.
  have hred3 : x ^ 3 * y - c (3 + Complex.I) * (x ^ 2 * y ^ 2) +
      c (2 + Complex.I) * (x * y ^ 3) = g₁ := by
    have h1 : c (3 + Complex.I) = 1 + c lam := by simp [lam, map_add, map_ofNat]; ring
    have h2 : c (2 + Complex.I) = c lam := rfl
    rw [h1, h2]
    simp only [g₁]
    ring
  have hx3y : ∀ p q : R, p * (x ^ 3 * y) * q -
      p * (c (3 + Complex.I) * (x ^ 2 * y ^ 2) - c (2 + Complex.I) * (x * y ^ 3)) * q ∈ I := by
    intro p q
    have heq : p * (x ^ 3 * y) * q -
        p * (c (3 + Complex.I) * (x ^ 2 * y ^ 2) - c (2 + Complex.I) * (x * y ^ 3)) * q =
        (p * q) * g₁ := by
      rw [← hred3]; ring
    rw [heq]
    exact I.mul_mem_left _ hg₁
  -- Direct polynomial division:
  -- `t^5 = (t^2 + (3+i)t + (6+5i)) t(t-1)(t-(2+i)) + (8+16i)t^2 - (7+16i)t`.
  have hx5y : ∀ k : ℕ, x ^ 5 * y ^ (k + 1) -
      (c (8 + 16 * Complex.I) * (x ^ 2 * y ^ (k + 4)) -
        c (7 + 16 * Complex.I) * (x * y ^ (k + 5))) ∈ I := by
    intro k
    have hmul : (x ^ 2 + c (3 + Complex.I) * (x * y) + c (6 + 5 * Complex.I) * y ^ 2) *
        y ^ k * g₁ ∈ I := I.mul_mem_left _ hg₁
    have hid : x ^ 5 * y ^ (k + 1) -
        (c (8 + 16 * Complex.I) * (x ^ 2 * y ^ (k + 4)) -
          c (7 + 16 * Complex.I) * (x * y ^ (k + 5))) =
        (x ^ 2 + c (3 + Complex.I) * (x * y) + c (6 + 5 * Complex.I) * y ^ 2) *
          y ^ k * g₁ := by
      simp only [g₁, lam, map_add, map_mul, map_ofNat, pow_succ]
      have hsq : c Complex.I * c Complex.I = -1 := by rw [← map_mul, ← sq, hI2]
      linear_combination
        (x ^ 3 * y ^ 3 * y ^ k + 4 * x ^ 2 * y ^ 4 * y ^ k -
          5 * x * y ^ 5 * y ^ k) * hsq
    rwa [hid]
  -- Helper: `a - b ∈ I` and `b ∈ I` imply `a ∈ I`.
  have mem_of_sub : ∀ {u v : R}, u - v ∈ I → v ∈ I → u ∈ I := fun h1 h2 => by
    simpa using I.add_mem h1 h2
  -- From `y^8 = y^3 * g₂ - x^5 * y^3`, express `y^8`, `x * y^7`, `x^2 * y^6` simultaneously.
  -- Let `A = x^2 * y^6`, `B = x * y^7`, `C = y^8`.
  -- (1) `C + c(8+16i) A - c(7+16i) B ∈ I` (from `y^3 * g₂` and `hx5y 2`).
  have eq1 : y ^ 8 + c (8 + 16 * Complex.I) * (x ^ 2 * y ^ 6) -
      c (7 + 16 * Complex.I) * (x * y ^ 7) ∈ I := by
    have h := I.sub_mem (I.mul_mem_left (y ^ 3) hg₂) (hx5y 2)
    convert h using 1
    simp only [g₂]; ring
  -- (2) `x * y^7` via `x * y^2 * g₂ = x^6 * y^2 + x * y^7` and reducing `x^6 * y^2`:
  -- `t^6 = (t+3+i) t^5 - (3+i)t^5` => `t^6 mod g = (8+16i)t^3 - (7+16i)t^2`
  -- `= (8+16i)((3+i)t^2 - (2+i)t) - (7+16i)t^2 = (1+40i)t^2 - (0+40i)t`.
  have eq2 : x * y ^ 7 + c (1 + 40 * Complex.I) * (x ^ 2 * y ^ 6) -
      c (40 * Complex.I) * (x * y ^ 7) ∈ I := by
    have hstep1 := I.mul_mem_left x (hx5y 1)
    have hstep2 := I.mul_mem_left (c (8 + 16 * Complex.I)) (hx3y 1 (y ^ 4))
    have hcomb := I.sub_mem (I.sub_mem (I.mul_mem_left (x * y ^ 2) hg₂) hstep1) hstep2
    have hid : x * y ^ 2 * g₂ -
        x * (x ^ 5 * y ^ 2 -
          (c (8 + 16 * Complex.I) * (x ^ 2 * y ^ 5) -
            c (7 + 16 * Complex.I) * (x * y ^ 6))) -
        c (8 + 16 * Complex.I) *
          (1 * (x ^ 3 * y) * y ^ 4 -
            1 * (c (3 + Complex.I) * (x ^ 2 * y ^ 2) - c (2 + Complex.I) * (x * y ^ 3)) * y ^ 4) =
        x * y ^ 7 + c (1 + 40 * Complex.I) * (x ^ 2 * y ^ 6) -
          c (40 * Complex.I) * (x * y ^ 7) := by
      have hsq : c Complex.I * c Complex.I = -1 := by rw [← map_mul, ← sq, hI2]
      simp only [g₂, map_add, map_one, map_mul, map_ofNat]
      linear_combination (16 * (x ^ 2 * y ^ 6) - 16 * (x * y ^ 7)) * hsq
    rwa [← hid]
  -- (3) `x^2 * y^6` via `x^2 * y * g₂ = x^7 * y + x^2 * y^6`:
  -- `t^7 mod g = (1+40i)t^3 - 40i t^2 = (1+40i)((3+i)t^2 - (2+i)t) - 40i t^2`
  -- `= (-37 + 81i) t^2 + (38 - 81i) t`.
  have eq3 : x ^ 2 * y ^ 6 + c (-37 + 81 * Complex.I) * (x ^ 2 * y ^ 6) +
      c (38 - 81 * Complex.I) * (x * y ^ 7) ∈ I := by
    have hstep1 := I.mul_mem_left (x ^ 2) (hx5y 0)
    have hstep2 := I.mul_mem_left (c (8 + 16 * Complex.I)) (hx3y x (y ^ 3))
    have hstep3 := I.mul_mem_left (c (1 + 40 * Complex.I)) (hx3y 1 (y ^ 3))
    have hcomb := I.sub_mem (I.sub_mem (I.sub_mem
      (I.mul_mem_left (x ^ 2 * y) hg₂) hstep1) hstep2) hstep3
    have hid : x ^ 2 * y * g₂ -
        x ^ 2 * (x ^ 5 * y ^ (0 + 1) -
          (c (8 + 16 * Complex.I) * (x ^ 2 * y ^ (0 + 4)) -
            c (7 + 16 * Complex.I) * (x * y ^ (0 + 5)))) -
        c (8 + 16 * Complex.I) *
          (x * (x ^ 3 * y) * y ^ 3 -
            x * (c (3 + Complex.I) * (x ^ 2 * y ^ 2) -
              c (2 + Complex.I) * (x * y ^ 3)) * y ^ 3) -
        c (1 + 40 * Complex.I) *
          (1 * (x ^ 3 * y) * y ^ 4 -
            1 * (c (3 + Complex.I) * (x ^ 2 * y ^ 2) -
              c (2 + Complex.I) * (x * y ^ 3)) * y ^ 4) =
        x ^ 2 * y ^ 6 + c (-37 + 81 * Complex.I) * (x ^ 2 * y ^ 6) +
          c (38 - 81 * Complex.I) * (x * y ^ 7) := by
      have hsq : c Complex.I * c Complex.I = -1 := by rw [← map_mul, ← sq, hI2]
      simp only [g₂, map_add, map_sub, map_neg, map_one, map_mul, map_ofNat]
      linear_combination
        (16 * (x ^ 3 * y ^ 5) + 24 * (x ^ 2 * y ^ 6) - 40 * (x * y ^ 7)) * hsq
    -- Note `hstep3` uses `y ^ 4` so that `x^3 * y * y^4 = x^3 * y^5`.
    clear hstep3 hcomb
    have hstep3' := I.mul_mem_left (c (1 + 40 * Complex.I)) (hx3y 1 (y ^ 4))
    have hcomb' := I.sub_mem (I.sub_mem (I.sub_mem
      (I.mul_mem_left (x ^ 2 * y) hg₂) hstep1) hstep2) hstep3'
    rwa [hid] at hcomb'
  -- Solve the 2×2 linear system `eq2`, `eq3` over `ℂ` for `A = x^2 * y^6` and `B = x * y^7`:
  -- `c(1 + 40i) A + c(1 - 40i) B ∈ I` and `c(-36 + 81i) A + c(38 - 81i) B ∈ I`,
  -- whose determinant `(1+40i)(38-81i) - (1-40i)(-36+81i) = 74 - 82i` is nonzero.
  have hdet_ne : ((1 + 40 * Complex.I) * (38 - 81 * Complex.I) -
      (1 - 40 * Complex.I) * (-36 + 81 * Complex.I)) ≠ 0 := by
    intro hd
    have hre : (((1 + 40 * Complex.I) * (38 - 81 * Complex.I) -
        (1 - 40 * Complex.I) * (-36 + 81 * Complex.I))).re = 0 := by rw [hd, zero_re]
    simp [Complex.sub_re, Complex.mul_re] at hre
    norm_num at hre
  set Δ : ℂ := (1 + 40 * Complex.I) * (38 - 81 * Complex.I) -
    (1 - 40 * Complex.I) * (-36 + 81 * Complex.I)
  have h2lin : c (1 + 40 * Complex.I) * (x ^ 2 * y ^ 6) +
      c (1 - 40 * Complex.I) * (x * y ^ 7) ∈ I := by
    convert eq2 using 1
    simp only [map_add, map_sub, map_one, map_mul, map_ofNat]; ring
  have h3lin : c (-36 + 81 * Complex.I) * (x ^ 2 * y ^ 6) +
      c (38 - 81 * Complex.I) * (x * y ^ 7) ∈ I := by
    convert eq3 using 1
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
  have h26 : x ^ 2 * y ^ 6 ∈ I := by
    have hΔA : c Δ * (x ^ 2 * y ^ 6) ∈ I := by
      have h := I.sub_mem (I.mul_mem_left (c (38 - 81 * Complex.I)) h2lin)
        (I.mul_mem_left (c (1 - 40 * Complex.I)) h3lin)
      convert h using 1
      simp only [Δ, map_sub, map_mul]; ring
    have := I.mul_mem_left (c Δ⁻¹) hΔA
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet_ne, map_one, one_mul] at this
  have h17 : x * y ^ 7 ∈ I := by
    have hΔB : c Δ * (x * y ^ 7) ∈ I := by
      have h := I.sub_mem (I.mul_mem_left (c (1 + 40 * Complex.I)) h3lin)
        (I.mul_mem_left (c (-36 + 81 * Complex.I)) h2lin)
      convert h using 1
      simp only [Δ, map_sub, map_mul]; ring
    have := I.mul_mem_left (c Δ⁻¹) hΔB
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet_ne, map_one, one_mul] at this
  have h08 : y ^ 8 ∈ I := by
    have h := I.add_mem (I.sub_mem eq1 (I.mul_mem_left (c (8 + 16 * Complex.I)) h26))
      (I.mul_mem_left (c (7 + 16 * Complex.I)) h17)
    convert h using 1; ring
  have h35 : x ^ 3 * y ^ 5 ∈ I := by
    have hsub : x ^ 3 * y ^ 5 -
        (c (3 + Complex.I) * (x ^ 2 * y ^ 6) - c (2 + Complex.I) * (x * y ^ 7)) ∈ I := by
      convert hx3y 1 (y ^ 4) using 1; ring
    exact mem_of_sub hsub (I.sub_mem (I.mul_mem_left _ h26) (I.mul_mem_left _ h17))
  have h44 : x ^ 4 * y ^ 4 ∈ I := by
    have hsub : x ^ 4 * y ^ 4 -
        (c (3 + Complex.I) * (x ^ 3 * y ^ 5) - c (2 + Complex.I) * (x ^ 2 * y ^ 6)) ∈ I := by
      convert hx3y x (y ^ 3) using 1; ring
    exact mem_of_sub hsub (I.sub_mem (I.mul_mem_left _ h35) (I.mul_mem_left _ h26))
  have h53 : x ^ 5 * y ^ 3 ∈ I := by
    have := I.sub_mem (I.mul_mem_left (y ^ 3) hg₂) h08
    convert this using 1; simp only [g₂]; ring
  have h62 : x ^ 6 * y ^ 2 ∈ I := by
    have := I.sub_mem (I.mul_mem_left (x * y ^ 2) hg₂) h17
    convert this using 1; simp only [g₂]; ring
  have h71 : x ^ 7 * y ∈ I := by
    have := I.sub_mem (I.mul_mem_left (x ^ 2 * y) hg₂) h26
    convert this using 1; simp only [g₂]; ring
  have h80 : x ^ 8 ∈ I := by
    have := I.sub_mem (I.mul_mem_left (x ^ 3) hg₂) h35
    convert this using 1; simp only [g₂]; ring
  intro a b hab
  match a with
  | 0 => obtain rfl : b = 8 := by omega
         simpa using h08
  | 1 => obtain rfl : b = 7 := by omega
         simpa using h17
  | 2 => obtain rfl : b = 6 := by omega
         exact h26
  | 3 => obtain rfl : b = 5 := by omega
         exact h35
  | 4 => obtain rfl : b = 4 := by omega
         exact h44
  | 5 => obtain rfl : b = 3 := by omega
         exact h53
  | 6 => obtain rfl : b = 2 := by omega
         exact h62
  | 7 => obtain rfl : b = 1 := by omega
         simpa using h71
  | 8 => obtain rfl : b = 0 := by omega
         simpa using h80
  | a + 9 => omega

/-! ## Section 2: Hadamard decomposition and homogeneous jets on `HoloAtOrigin 2` -/

private def coordX : HoloAtOrigin 2 := ⟨fun z => z 0, coord_analytic 0⟩

private def coordY : HoloAtOrigin 2 := ⟨fun z => z 1, coord_analytic 1⟩

private def pairVec (u v : ℂ) : Fin 2 → ℂ := fun i => if i = 0 then u else v

private lemma radius_mono_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p q : FormalMultilinearSeries ℂ E ℂ) (h : ∀ n, ‖q n‖ ≤ ‖p n‖) :
    p.radius ≤ q.radius := by
  unfold FormalMultilinearSeries.radius
  refine iSup₂_mono fun s C => iSup_mono' fun hC =>
    ⟨fun n => (mul_le_mul_of_nonneg_right (h n) (pow_nonneg s.coe_nonneg n)).trans (hC n), le_rfl⟩

/-- Hadamard's lemma for convergent power series at `0 ∈ ℂ²`: every `φ ∈ HoloAtOrigin 2` splits
as `φ(0) + x * ψ₀ + y * ψ₁` modulo `vanishNearOrigin 2`. -/
private lemma hadamard_step (φ : HoloAtOrigin 2) :
    ∃ ψ₀ ψ₁ : HoloAtOrigin 2,
      φ - (algebraMap ℂ (HoloAtOrigin 2) (φ.1 0) + coordX * ψ₀ + coordY * ψ₁) ∈
        vanishNearOrigin 2 := by
  obtain ⟨p, r, hpr⟩ := φ.2
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  let q₀ : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ := fun n => (p (n + 1)).curryLeft e₀
  let q₁ : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ := fun n => (p (n + 1)).curryLeft e₁
  have hnorm_e : ∀ j : Fin 2, ‖(Pi.single j (1 : ℂ) : Fin 2 → ℂ)‖ ≤ 1 := by
    intro j
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have hrad_shift : ∀ (q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
      (∀ n, ‖q n‖ ≤ ‖p (n + 1)‖) → p.radius ≤ q.radius := by
    intro q hle
    unfold FormalMultilinearSeries.radius
    refine iSup₂_le fun s C => iSup_le fun hC => ?_
    by_cases hs0 : (s : ℝ) = 0
    · have hs' : s = 0 := Subtype.ext hs0
      simp [hs']
    · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.coe_nonneg (Ne.symm hs0)
      have hC' : ∀ n, ‖q n‖ * (s : ℝ) ^ n ≤ C / (s : ℝ) := fun n => by
        rw [le_div_iff₀ hsp, mul_assoc, ← pow_succ]
        exact (mul_le_mul_of_nonneg_right (hle n) (pow_nonneg s.coe_nonneg _)).trans (hC (n + 1))
      exact le_iSup₂_of_le s (C / (s : ℝ)) (le_iSup_of_le hC' le_rfl)
  have hcurry : ∀ (n : ℕ) (e : Fin 2 → ℂ), ‖e‖ ≤ 1 →
      ‖(p (n + 1)).curryLeft e‖ ≤ ‖p (n + 1)‖ := fun n e he =>
    (ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        simpa [Fin.prod_univ_succ, mul_assoc] using (p (n + 1)).le_opNorm (Fin.cons e v)).trans
      (mul_le_of_le_one_right (norm_nonneg _) he)
  have hrad₀ : r ≤ q₀.radius := hpr.r_le.trans <| hrad_shift q₀ fun n => hcurry n e₀ (hnorm_e 0)
  have hrad₁ : r ≤ q₁.radius := hpr.r_le.trans <| hrad_shift q₁ fun n => hcurry n e₁ (hnorm_e 1)
  obtain ⟨r', hr'0, hr'lt⟩ := exists_between hpr.r_pos
  have hq₀ : HasFPowerSeriesOnBall (fun z => q₀.sum z) q₀ 0 r' :=
    (q₀.hasFPowerSeriesOnBall (hr'0.trans_le (hr'lt.le.trans hrad₀))).mono
      hr'0 (hr'lt.le.trans hrad₀)
  have hq₁ : HasFPowerSeriesOnBall (fun z => q₁.sum z) q₁ 0 r' :=
    (q₁.hasFPowerSeriesOnBall (hr'0.trans_le (hr'lt.le.trans hrad₁))).mono
      hr'0 (hr'lt.le.trans hrad₁)
  refine ⟨⟨fun z => q₀.sum z, hq₀.analyticAt⟩, ⟨fun z => q₁.sum z, hq₁.analyticAt⟩, ?_⟩
  have hball : Metric.eball (0 : Fin 2 → ℂ) r' ∈ nhds 0 := Metric.eball_mem_nhds 0 hr'0
  filter_upwards [hball] with z hz
  have hz_r : z ∈ Metric.eball (0 : Fin 2 → ℂ) r := Metric.eball_subset_eball hr'lt.le hz
  have hz_decomp : z = z 0 • e₀ + z 1 • e₁ := by
    ext j; fin_cases j <;> simp [e₀, e₁]
  have hterm : ∀ n : ℕ,
      p (n + 1) (fun _ => z) = z 0 * q₀ n (fun _ => z) + z 1 * q₁ n (fun _ => z) := by
    intro n
    have hcons : (fun _ : Fin (n + 1) => z) = Fin.cons z (fun _ : Fin n => z) := by
      ext k; cases k using Fin.cases <;> rfl
    have hlin : (p (n + 1)).curryLeft (z 0 • e₀ + z 1 • e₁) = z 0 • q₀ n + z 1 • q₁ n := by
      simp [q₀, q₁]
    calc p (n + 1) (fun _ => z)
        = p (n + 1) (Fin.cons z (fun _ => z)) := by rw [← hcons]
      _ = ((p (n + 1)).curryLeft z) (fun _ => z) := rfl
      _ = ((p (n + 1)).curryLeft (z 0 • e₀ + z 1 • e₁)) (fun _ => z) := by rw [← hz_decomp]
      _ = z 0 * q₀ n (fun _ => z) + z 1 * q₁ n (fun _ => z) := by rw [hlin]; rfl
  have hs₀ : HasSum (fun n => z 0 * q₀ n (fun _ => z)) (z 0 * q₀.sum z) :=
    (by simpa only [zero_add] using hq₀.hasSum hz : HasSum _ (q₀.sum z)).mul_left (z 0)
  have hs₁ : HasSum (fun n => z 1 * q₁ n (fun _ => z)) (z 1 * q₁.sum z) :=
    (by simpa only [zero_add] using hq₁.hasSum hz : HasSum _ (q₁.sum z)).mul_left (z 1)
  have hshift : HasSum (fun n => p (n + 1) (fun _ => z)) (z 0 * q₀.sum z + z 1 * q₁.sum z) := by
    simpa only [hterm] using hs₀.add hs₁
  have hp_all : HasSum (fun n => p n (fun _ => z)) (φ.1 z) := by
    simpa only [zero_add] using hpr.hasSum hz_r
  have hp0 : p 0 (fun _ => z) = φ.1 0 := hpr.coeff_zero (fun _ => z)
  have hsum_eq : φ.1 z = φ.1 0 + (z 0 * q₀.sum z + z 1 * q₁.sum z) := by
    have hsplit := (hasSum_nat_add_iff' 1).mpr hp_all
    simp only [Finset.sum_range_one, hp0] at hsplit
    have := hshift.unique hsplit
    linear_combination -this
  change φ.1 z - (φ.1 0 + z 0 * q₀.sum z + z 1 * q₁.sum z) = 0
  linear_combination hsum_eq

/-- Iterated Hadamard expansion: modulo `vanishNearOrigin 2`, every `φ ∈ HoloAtOrigin 2` is a
polynomial of total degree `< d` in `coordX, coordY` plus an element of `(coordX, coordY)^d`. -/
private lemma hadamard_iter : ∀ (d : ℕ) (φ : HoloAtOrigin 2),
    ∃ (p : HoloAtOrigin 2) (r : HoloAtOrigin 2),
      p ∈ Submodule.span ℂ
        {m : HoloAtOrigin 2 | ∃ a b : ℕ, a + b < d ∧ m = coordX ^ a * coordY ^ b} ∧
      r ∈ Submodule.span (HoloAtOrigin 2)
        {m : HoloAtOrigin 2 | ∃ a b : ℕ, a + b = d ∧ m = coordX ^ a * coordY ^ b} ∧
      φ - (p + r) ∈ vanishNearOrigin 2
  | 0, φ => by
      refine ⟨0, φ, Submodule.zero_mem _, ?_, by simp⟩
      have h1 : (1 : HoloAtOrigin 2) ∈
          {m : HoloAtOrigin 2 | ∃ a b : ℕ, a + b = 0 ∧ m = coordX ^ a * coordY ^ b} :=
        ⟨0, 0, rfl, by simp⟩
      have h := Submodule.smul_mem _ φ (Submodule.subset_span h1)
      rwa [smul_eq_mul, mul_one] at h
  | d + 1, φ => by
      let Slt (k : ℕ) : Set (HoloAtOrigin 2) :=
        {m | ∃ a b : ℕ, a + b < k ∧ m = coordX ^ a * coordY ^ b}
      let Seq (k : ℕ) : Set (HoloAtOrigin 2) :=
        {m | ∃ a b : ℕ, a + b = k ∧ m = coordX ^ a * coordY ^ b}
      obtain ⟨ψ₀, ψ₁, hφ⟩ := hadamard_step φ
      obtain ⟨p₀, r₀, hp₀, hr₀, h₀⟩ := hadamard_iter d ψ₀
      obtain ⟨p₁, r₁, hp₁, hr₁, h₁⟩ := hadamard_iter d ψ₁
      have hmulX_lt : ∀ u ∈ Submodule.span ℂ (Slt d),
          coordX * u ∈ Submodule.span ℂ (Slt (d + 1)) := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hu
        rintro _ ⟨a, b, hab, rfl⟩
        refine Submodule.subset_span ⟨a + 1, b, by omega, by ring⟩
      have hmulY_lt : ∀ u ∈ Submodule.span ℂ (Slt d),
          coordY * u ∈ Submodule.span ℂ (Slt (d + 1)) := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hu
        rintro _ ⟨a, b, hab, rfl⟩
        refine Submodule.subset_span ⟨a, b + 1, by omega, by ring⟩
      have hmulX_eq : ∀ u ∈ Submodule.span (HoloAtOrigin 2) (Seq d),
          coordX * u ∈ Submodule.span (HoloAtOrigin 2) (Seq (d + 1)) := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by
            simpa [smul_eq_mul, mul_left_comm] using Submodule.smul_mem _ c h1) hu
        rintro _ ⟨a, b, hab, rfl⟩
        exact Submodule.subset_span ⟨a + 1, b, by omega, by ring⟩
      have hmulY_eq : ∀ u ∈ Submodule.span (HoloAtOrigin 2) (Seq d),
          coordY * u ∈ Submodule.span (HoloAtOrigin 2) (Seq (d + 1)) := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by
            simpa [smul_eq_mul, mul_left_comm] using Submodule.smul_mem _ c h1) hu
        rintro _ ⟨a, b, hab, rfl⟩
        exact Submodule.subset_span ⟨a, b + 1, by omega, by ring⟩
      have hc_mem : algebraMap ℂ (HoloAtOrigin 2) (φ.1 0) ∈ Submodule.span ℂ (Slt (d + 1)) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, by omega, by simp⟩)
      refine ⟨algebraMap ℂ (HoloAtOrigin 2) (φ.1 0) + coordX * p₀ + coordY * p₁,
        coordX * r₀ + coordY * r₁,
        Submodule.add_mem _ (Submodule.add_mem _ hc_mem (hmulX_lt p₀ hp₀)) (hmulY_lt p₁ hp₁),
        Submodule.add_mem _ (hmulX_eq r₀ hr₀) (hmulY_eq r₁ hr₁), ?_⟩
      have hsum := (vanishNearOrigin 2).add_mem hφ
        ((vanishNearOrigin 2).add_mem ((vanishNearOrigin 2).mul_mem_left coordX h₀)
          ((vanishNearOrigin 2).mul_mem_left coordY h₁))
      convert hsum using 1
      ring

/-- One-variable slice `t ↦ φ(t • pairVec u v)` is analytic at `0 ∈ ℂ`. -/
private lemma slice_analytic (φ : HoloAtOrigin 2) (u v : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => φ.1 (t • pairVec u v)) 0 := by
  let L : ℂ →L[ℂ] (Fin 2 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight (pairVec u v)
  have hφ : AnalyticAt ℂ φ.1 (L 0) := by rw [map_zero]; exact φ.2
  exact hφ.comp (L.analyticAt 0)

/-- The `k`-th homogeneous jet `J_k(φ)(u, v)` of `φ ∈ HoloAtOrigin 2`, extracted as the `k`-th
coefficient of the convergent 1D power series of `t ↦ φ(t • (u, v))` at `t = 0`. -/
private noncomputable def jet (k : ℕ) (φ : HoloAtOrigin 2) (u v : ℂ) : ℂ :=
  (Classical.choose (slice_analytic φ u v)).coeff k

private lemma hasFPowerSeriesAt_slice (φ : HoloAtOrigin 2) (u v : ℂ) :
    HasFPowerSeriesAt (fun t : ℂ => φ.1 (t • pairVec u v))
      (Classical.choose (slice_analytic φ u v)) 0 :=
  Classical.choose_spec (slice_analytic φ u v)

private lemma jet_eq_of_hasFPowerSeriesAt {φ : HoloAtOrigin 2} {u v : ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun t : ℂ => φ.1 (t • pairVec u v)) p 0) (k : ℕ) :
    jet k φ u v = p.coeff k := by
  rw [jet, HasFPowerSeriesAt.eq_formalMultilinearSeries (hasFPowerSeriesAt_slice φ u v) hp]

private lemma jet_vanish {φ : HoloAtOrigin 2} (hφ : φ ∈ vanishNearOrigin 2)
    (k : ℕ) (u v : ℂ) : jet k φ u v = 0 := by
  have hcont : Continuous (fun t : ℂ => t • pairVec u v) :=
    continuous_id.smul continuous_const
  have hφ' : {z : Fin 2 → ℂ | φ.1 z = 0} ∈ nhds (0 : Fin 2 → ℂ) := hφ
  have hev : (fun t : ℂ => φ.1 (t • pairVec u v)) =ᶠ[nhds 0] (fun _ : ℂ => (0 : ℂ)) := by
    have h0 : (0 : ℂ) • pairVec u v = 0 := zero_smul ℂ _
    have hpre : (fun t : ℂ => t • pairVec u v) ⁻¹' {z | φ.1 z = 0} ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hφ')
    filter_upwards [hpre] with t ht using ht
  have hp := (hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ))).congr hev.symm
  rw [jet_eq_of_hasFPowerSeriesAt hp]
  cases k <;> simp [FormalMultilinearSeries.coeff, constFormalMultilinearSeries]

private lemma jet_add (k : ℕ) (φ ψ : HoloAtOrigin 2) (u v : ℂ) :
    jet k (φ + ψ) u v = jet k φ u v + jet k ψ u v := by
  rw [jet_eq_of_hasFPowerSeriesAt
    (HasFPowerSeriesAt.add (hasFPowerSeriesAt_slice φ u v) (hasFPowerSeriesAt_slice ψ u v)) k]
  rfl

private lemma jet_sub (k : ℕ) (φ ψ : HoloAtOrigin 2) (u v : ℂ) :
    jet k (φ - ψ) u v = jet k φ u v - jet k ψ u v := by
  have h := jet_add k (φ - ψ) ψ u v
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma jet_smul (k : ℕ) (c : ℂ) (φ : HoloAtOrigin 2) (u v : ℂ) :
    jet k (c • φ) u v = c * jet k φ u v := by
  rw [jet_eq_of_hasFPowerSeriesAt
    (HasFPowerSeriesAt.const_smul (c := c) (hasFPowerSeriesAt_slice φ u v)) k]
  rfl

private lemma ofScalars_apply_eq (c : ℕ → ℂ) (n : ℕ) (v : Fin n → ℂ) :
    FormalMultilinearSeries.ofScalars ℂ c n v = c n * ∏ i, v i := by
  simp [FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma ofScalars_coeff_eq (c : ℕ → ℂ) (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ c).coeff k = c k := by
  rw [FormalMultilinearSeries.coeff, ofScalars_apply_eq]
  simp

private lemma ofScalars_norm_le (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun v => by
    rw [ofScalars_apply_eq, norm_mul, norm_prod]

private lemma hasFPowerSeriesAt_ofScalars {f : ℂ → ℂ} (c : ℕ → ℂ) {r : ENNReal} (hr : 0 < r)
    (hs : ∀ {t : ℂ}, t ∈ Metric.eball (0 : ℂ) r → HasSum (fun n => c n * t ^ n) (f t)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  have hrad : r ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun s _ hsr => ?_
    have hns : ‖((s : ℝ) : ℂ)‖ = (s : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg]
    have hmem : ((s : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hnn : ‖((s : ℝ) : ℂ)‖₊ = s := Subtype.ext hns
      rwa [hnn]
    have hnt : Tendsto (fun n => ‖c n * ((s : ℝ) : ℂ) ^ n‖) Filter.cofinite (nhds 0) := by
      simpa only [norm_zero] using (hs hmem).summable.tendsto_cofinite_zero.norm
    have hcb : BddAbove (Set.range fun n => ‖c n‖ * (s : ℝ) ^ n) := by
      simpa only [norm_mul, norm_pow, hns] using hnt.bddAbove_range_of_cofinite
    obtain ⟨C, hC⟩ := hcb
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C fun n => ?_
    exact (mul_le_mul_of_nonneg_right (ofScalars_norm_le c n)
      (pow_nonneg s.coe_nonneg n)).trans (hC ⟨n, rfl⟩)
  refine ⟨r, ⟨hrad, hr, fun {y} hy => ?_⟩⟩
  simpa only [zero_add, ofScalars_apply_eq, Fin.prod_const] using hs hy

private lemma summable_norm_coeff_1d (p : FormalMultilinearSeries ℂ ℂ ℂ) (t : ℂ)
    (hlt : (‖t‖₊ : ENNReal) < p.radius) :
    Summable (fun i => ‖p.coeff i * t ^ i‖) := by
  have hex : ∃ (s : NNReal) (C : ℝ), (‖t‖₊ : ENNReal) < s ∧
      ∀ i, ‖p i‖ * (s : ℝ) ^ i ≤ C := by
    unfold FormalMultilinearSeries.radius at hlt
    simp only [lt_iSup_iff] at hlt
    rcases hlt with ⟨s, C, hC, hs⟩
    exact ⟨s, C, hs, hC⟩
  rcases hex with ⟨s, C, hts, hC⟩
  have hts_r : ‖t‖ < (s : ℝ) := by exact_mod_cast hts
  have hs_pos : 0 < (s : ℝ) := (norm_nonneg t).trans_lt hts_r
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg (p 0)) (by simp)).trans (hC 0)
  have hgeom : Summable (fun i : ℕ => C * (‖t‖ / (s : ℝ)) ^ i) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hs_pos.le)
      ((div_lt_one hs_pos).mpr hts_r)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
  have h1 : ‖p.coeff i‖ ≤ ‖p i‖ := by
    have h := (p i).le_opNorm (fun _ : Fin i => (1 : ℂ))
    simp only [Fin.prod_const, norm_one, one_pow, mul_one] at h
    exact h
  calc ‖p.coeff i * t ^ i‖ = ‖p.coeff i‖ * ‖t‖ ^ i := by rw [norm_mul, norm_pow]
    _ ≤ ‖p i‖ * ‖t‖ ^ i := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg t) i)
    _ = (‖p i‖ * (s : ℝ) ^ i) * (‖t‖ / (s : ℝ)) ^ i := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hs_pos.ne')]
    _ ≤ C * (‖t‖ / (s : ℝ)) ^ i :=
        mul_le_mul_of_nonneg_right (hC i) (pow_nonneg (div_nonneg (norm_nonneg t) hs_pos.le) i)

private lemma series_1d_hasSum_and_norm {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ENNReal} (hp : HasFPowerSeriesOnBall f p 0 r) {t : ℂ} (ht : t ∈ Metric.eball (0 : ℂ) r) :
    HasSum (fun i => p.coeff i * t ^ i) (f t) ∧ Summable (fun i => ‖p.coeff i * t ^ i‖) := by
  have hterm : ∀ i : ℕ, p i (fun _ => t) = p.coeff i * t ^ i := fun i => by
    have hfn : (fun _ : Fin i => t) = fun _ : Fin i => t • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfn]
    rw [(p i).map_smul_univ, Fin.prod_const, smul_eq_mul, mul_comm]
    rfl
  have hs : HasSum (fun i => p.coeff i * t ^ i) (f t) := by
    simpa only [zero_add, hterm] using hp.hasSum ht
  have hlt : (‖t‖₊ : ENNReal) < p.radius := by
    have h' := Metric.eball_subset_eball hp.r_le ht
    rwa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at h'
  exact ⟨hs, summable_norm_coeff_1d p t hlt⟩

private lemma hasFPowerSeriesAt_mul_1d {f g : ℂ → ℂ}
    {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0) :
    HasFPowerSeriesAt (fun t => f t * g t)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i))) 0 := by
  obtain ⟨r₁, h₁⟩ := hf
  obtain ⟨r₂, h₂⟩ := hg
  refine hasFPowerSeriesAt_ofScalars _ (lt_min h₁.r_pos h₂.r_pos) fun {t} ht => ?_
  have ht₁ : t ∈ Metric.eball (0 : ℂ) r₁ := Metric.eball_subset_eball (min_le_left _ _) ht
  have ht₂ : t ∈ Metric.eball (0 : ℂ) r₂ := Metric.eball_subset_eball (min_le_right _ _) ht
  obtain ⟨hs₁, hn₁⟩ := series_1d_hasSum_and_norm h₁ ht₁
  obtain ⟨hs₂, hn₂⟩ := series_1d_hasSum_and_norm h₂ ht₂
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hn₁ hn₂
  rw [hs₁.tsum_eq, hs₂.tsum_eq] at hcauchy
  have hfn : (fun n => ∑ i ∈ Finset.range (n + 1),
        (p.coeff i * t ^ i) * (q.coeff (n - i) * t ^ (n - i))) =
      fun n => (∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)) * t ^ n := by
    ext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range_succ_iff] at hi
    have hpow : t ^ n = t ^ i * t ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    rw [hpow]
    exact (mul_mul_mul_comm (p.coeff i) (q.coeff (n - i)) (t ^ i) (t ^ (n - i))).symm
  rwa [hfn] at hcauchy

private lemma jet_mul (k : ℕ) (φ ψ : HoloAtOrigin 2) (u v : ℂ) :
    jet k (φ * ψ) u v = ∑ i ∈ Finset.range (k + 1), jet i φ u v * jet (k - i) ψ u v := by
  have hp := hasFPowerSeriesAt_mul_1d
    (hasFPowerSeriesAt_slice φ u v) (hasFPowerSeriesAt_slice ψ u v)
  rw [jet_eq_of_hasFPowerSeriesAt hp k, ofScalars_coeff_eq]
  rfl

private lemma jet_const (c : ℂ) (k : ℕ) (u v : ℂ) :
    jet k (algebraMap ℂ (HoloAtOrigin 2) c) u v = if k = 0 then c else 0 := by
  rw [jet_eq_of_hasFPowerSeriesAt (hasFPowerSeriesAt_const (𝕜 := ℂ) (c := c) (e := (0 : ℂ))) k]
  cases k <;> simp [FormalMultilinearSeries.coeff, constFormalMultilinearSeries]

private lemma jet_zero_eq (φ : HoloAtOrigin 2) (u v : ℂ) : jet 0 φ u v = φ.1 0 := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_slice φ u v
  have h := hr.coeff_zero (fun _ : Fin 0 => (1 : ℂ))
  rw [zero_smul] at h
  exact h

private lemma jet_linear (a b : ℂ) (k : ℕ) (u v : ℂ) :
    jet k (a • coordX + b • coordY) u v = if k = 1 then a * u + b * v else 0 := by
  let L : ℂ →L[ℂ] ℂ := (a * u + b * v) • ContinuousLinearMap.id ℂ ℂ
  have hL : HasFPowerSeriesAt (fun t : ℂ => (a • coordX + b • coordY).1 (t • pairVec u v))
      (L.fpowerSeries 0) 0 := by
    have hfn : (fun t : ℂ => (a • coordX + b • coordY).1 (t • pairVec u v)) = L := by
      ext t; simp [L, coordX, coordY, pairVec]; ring
    rw [hfn]
    exact L.hasFPowerSeriesAt 0
  rw [jet_eq_of_hasFPowerSeriesAt hL k]
  rcases k with _ | _ | k
  · simp [FormalMultilinearSeries.coeff, ContinuousLinearMap.fpowerSeries]
  · simp [L, FormalMultilinearSeries.coeff, ContinuousLinearMap.fpowerSeries]
  · simp [FormalMultilinearSeries.coeff, ContinuousLinearMap.fpowerSeries]

private lemma jet_coordX (k : ℕ) (u v : ℂ) :
    jet k coordX u v = if k = 1 then u else 0 := by
  simpa using jet_linear 1 0 k u v

private lemma jet_coordY (k : ℕ) (u v : ℂ) :
    jet k coordY u v = if k = 1 then v else 0 := by
  simpa using jet_linear 0 1 k u v

private def HasOrder (d : ℕ) (φ : HoloAtOrigin 2) : Prop :=
  ∀ k < d, ∀ u v : ℂ, jet k φ u v = 0

private lemma hasOrder_zero (φ : HoloAtOrigin 2) : HasOrder 0 φ :=
  fun _ hk _ _ => absurd hk (Nat.not_lt_zero _)

private lemma hasOrder_add {d : ℕ} {φ ψ : HoloAtOrigin 2}
    (hφ : HasOrder d φ) (hψ : HasOrder d ψ) : HasOrder d (φ + ψ) :=
  fun k hk u v => by rw [jet_add, hφ k hk u v, hψ k hk u v, add_zero]

private lemma hasOrder_mul {d₁ d₂ : ℕ} {φ ψ : HoloAtOrigin 2}
    (hφ : HasOrder d₁ φ) (hψ : HasOrder d₂ ψ) : HasOrder (d₁ + d₂) (φ * ψ) := by
  intro k hk u v
  rw [jet_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hid : i < d₁
  · rw [hφ i hid u v, zero_mul]
  · rw [hψ (k - i) (by omega) u v, mul_zero]

private lemma jet_mul_of_hasOrder {d₁ d₂ : ℕ} {φ ψ : HoloAtOrigin 2}
    (hφ : HasOrder d₁ φ) (hψ : HasOrder d₂ ψ) (u v : ℂ) :
    jet (d₁ + d₂) (φ * ψ) u v = jet d₁ φ u v * jet d₂ ψ u v := by
  rw [jet_mul, Finset.sum_eq_single d₁]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    by_cases hid : i < d₁
    · rw [hφ i hid u v, zero_mul]
    · rw [hψ (d₁ + d₂ - i) (by omega) u v, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma hasOrder_coordX : HasOrder 1 coordX := by
  intro k hk u v
  have hk0 : k = 0 := by omega
  subst hk0; simp [jet_coordX]

private lemma hasOrder_coordY : HasOrder 1 coordY := by
  intro k hk u v
  have hk0 : k = 0 := by omega
  subst hk0; simp [jet_coordY]

private lemma hasOrder_pow {φ : HoloAtOrigin 2} (hφ : HasOrder 1 φ) :
    ∀ n : ℕ, HasOrder n (φ ^ n)
  | 0 => hasOrder_zero 1
  | n + 1 => by rw [pow_succ]; exact hasOrder_mul (hasOrder_pow hφ n) hφ

private lemma hasOrder_linear (a b : ℂ) : HasOrder 1 (a • coordX + b • coordY) := by
  intro k hk u v
  have hk0 : k = 0 := by omega
  subst hk0; simp [jet_linear]

private lemma hasOrder_f₁ : HasOrder 4 (componentHolo fMap fMap_analytic 0) ∧
    ∀ u v : ℂ, jet 4 (componentHolo fMap fMap_analytic 0) u v = fPoly₁ u v := by
  have heq : componentHolo fMap fMap_analytic 0 =
      coordX * coordY * ((1 : ℂ) • coordX + (-1 : ℂ) • coordY) *
        ((1 : ℂ) • coordX + (-lam) • coordY) := by
    ext z; simp [componentHolo, fMap, fPoly₁, coordX, coordY, sub_eq_add_neg]
  rw [heq]
  have h12 := hasOrder_mul hasOrder_coordX hasOrder_coordY
  have h3 := hasOrder_linear 1 (-1)
  have h4 := hasOrder_linear 1 (-lam)
  have h123 := hasOrder_mul h12 h3
  refine ⟨hasOrder_mul h123 h4, fun u v => ?_⟩
  rw [show (4 : ℕ) = (1 + 1 + 1) + 1 from rfl, jet_mul_of_hasOrder h123 h4,
    jet_mul_of_hasOrder h12 h3, jet_mul_of_hasOrder hasOrder_coordX hasOrder_coordY,
    jet_coordX, jet_coordY, jet_linear, jet_linear]
  simp only [↓reduceIte, fPoly₁]
  ring

private lemma hasOrder_f₂ : HasOrder 5 (componentHolo fMap fMap_analytic 1) := by
  have heq : componentHolo fMap fMap_analytic 1 = coordX ^ 5 + coordY ^ 5 := by
    ext z; simp [componentHolo, fMap, fPoly₂, coordX, coordY]
  rw [heq]
  exact hasOrder_add (hasOrder_pow hasOrder_coordX 5) (hasOrder_pow hasOrder_coordY 5)

/-- Every `φ ∈ icisIdeal fMap fMap_analytic` vanishes to order `4`, and its degree-`4` jet is a
scalar multiple of `fPoly₁`. -/
private lemma icisIdeal_jet4 {φ : HoloAtOrigin 2}
    (hφ : φ ∈ icisIdeal fMap fMap_analytic) :
    HasOrder 4 φ ∧ ∃ α : ℂ, ∀ u v : ℂ, jet 4 φ u v = α * fPoly₁ u v := by
  rw [icisIdeal, Submodule.mem_sup] at hφ
  rcases hφ with ⟨w, hw, s, hs, rfl⟩
  have hw4 : HasOrder 4 w := fun k _ u v => jet_vanish hw k u v
  suffices h : HasOrder 4 s ∧ ∃ α : ℂ, ∀ u v : ℂ, jet 4 s u v = α * fPoly₁ u v by
    rcases h with ⟨hs4, α, hα⟩
    exact ⟨hasOrder_add hw4 hs4, α, fun u v => by rw [jet_add, jet_vanish hw, zero_add, hα]⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨hasOrder_f₁.1, 1, fun u v => by simp [hasOrder_f₁.2]⟩
    · exact ⟨fun k hk => hasOrder_f₂ k (by omega), 0,
        fun u v => by simp [hasOrder_f₂ 4 (by omega) u v]⟩
  · exact ⟨fun k _ u v => by simpa using jet_const 0 k u v, 0,
      fun u v => by simpa using jet_const 0 4 u v⟩
  · rintro a b _ _ ⟨ha, α, hα⟩ ⟨hb, β, hβ⟩
    exact ⟨hasOrder_add ha hb, α + β, fun u v => by rw [jet_add, hα, hβ, add_mul]⟩
  · rintro r a _ ⟨ha, α, hα⟩
    refine ⟨by simpa using hasOrder_mul (hasOrder_zero r) ha, r.1 0 * α, fun u v => ?_⟩
    change jet (0 + 4) (r * a) u v = r.1 0 * α * fPoly₁ u v
    rw [jet_mul_of_hasOrder (hasOrder_zero r) ha, jet_zero_eq, hα, mul_assoc]

/-- First-order Taylor decomposition of any `φ ∈ HoloAtOrigin 2` with `φ(0) = 0`. -/
private lemma linear_part_of_eval_zero {φ : HoloAtOrigin 2} (h0 : φ.1 0 = 0) :
    ∃ (a b : ℂ) (r : HoloAtOrigin 2),
      HasOrder 2 r ∧ φ = a • coordX + b • coordY + r := by
  obtain ⟨ψ₀, ψ₁, hφ⟩ := hadamard_step φ
  obtain ⟨ξ₀₀, ξ₀₁, hψ₀⟩ := hadamard_step ψ₀
  obtain ⟨ξ₁₀, ξ₁₁, hψ₁⟩ := hadamard_step ψ₁
  let a : ℂ := ψ₀.1 0
  let b : ℂ := ψ₁.1 0
  refine ⟨a, b, φ - (a • coordX + b • coordY), ?_, by abel⟩
  have hv : φ - (a • coordX + b • coordY) -
      (coordX * (coordX * ξ₀₀ + coordY * ξ₀₁) +
        coordY * (coordX * ξ₁₀ + coordY * ξ₁₁)) ∈ vanishNearOrigin 2 := by
    have hsum := (vanishNearOrigin 2).add_mem hφ
      ((vanishNearOrigin 2).add_mem ((vanishNearOrigin 2).mul_mem_left coordX hψ₀)
        ((vanishNearOrigin 2).mul_mem_left coordY hψ₁))
    have hc0 : algebraMap ℂ (HoloAtOrigin 2) (φ.1 0) = 0 := by rw [h0, map_zero]
    rw [hc0] at hsum
    convert hsum using 1
    simp only [a, b, Algebra.smul_def]
    ring
  have hq : HasOrder 2
      (coordX * (coordX * ξ₀₀ + coordY * ξ₀₁) +
        coordY * (coordX * ξ₁₀ + coordY * ξ₁₁)) :=
    hasOrder_add
      (hasOrder_mul hasOrder_coordX
        (hasOrder_add (hasOrder_mul hasOrder_coordX (hasOrder_zero _))
          (hasOrder_mul hasOrder_coordY (hasOrder_zero _))))
      (hasOrder_mul hasOrder_coordY
        (hasOrder_add (hasOrder_mul hasOrder_coordX (hasOrder_zero _))
          (hasOrder_mul hasOrder_coordY (hasOrder_zero _))))
  intro k hk u v
  have hsub := jet_vanish hv k u v
  rw [jet_sub, hq k hk u v, sub_zero] at hsub
  exact hsub

/-! ## Section 3: `(V(fMap), 0)` is a singular zero-dimensional ICIS -/

private abbrev A₀ : Type := LocalAlgebra fMap fMap_analytic

private noncomputable def mkA (φ : HoloAtOrigin 2) : A₀ :=
  Ideal.Quotient.mk (icisIdeal fMap fMap_analytic) φ

private lemma mkA_add (φ ψ : HoloAtOrigin 2) : mkA (φ + ψ) = mkA φ + mkA ψ := rfl

private lemma mkA_smul (c : ℂ) (φ : HoloAtOrigin 2) : mkA (c • φ) = c • mkA φ := rfl

private lemma deg8_mem_icisIdeal {a b : ℕ} (hab : a + b = 8) :
    coordX ^ a * coordY ^ b ∈ icisIdeal fMap fMap_analytic := by
  have hmem := monom_deg8_mem coordX coordY a b hab
  refine Ideal.mem_sup_right (Ideal.span_mono ?_ hmem)
  rintro _ (rfl | rfl)
  · refine ⟨0, ?_⟩
    ext z; simp [componentHolo, fMap, fPoly₁, coordX, coordY]
  · refine ⟨1, ?_⟩
    ext z; simp [componentHolo, fMap, fPoly₂, coordX, coordY]

private lemma fMap_module_finite : Module.Finite ℂ A₀ := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.range 8 ×ˢ Finset.range 8).filter fun p => p.1 + p.2 < 8
  let B : Finset A₀ := S.image fun p => mkA (coordX ^ p.1 * coordY ^ p.2)
  refine ⟨⟨B, eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mkA φ ∈ Submodule.span ℂ (B : Set A₀)
  obtain ⟨p, r, hp, hr, hdiff⟩ := hadamard_iter 8 φ
  have hrI : r ∈ icisIdeal fMap fMap_analytic := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _)
      (fun c _ _ h => (icisIdeal fMap fMap_analytic).mul_mem_left c h) hr
    rintro _ ⟨a, b, hab, rfl⟩
    exact deg8_mem_icisIdeal hab
  have hφp : mkA φ = mkA p := by
    apply Ideal.Quotient.eq.mpr
    have := (icisIdeal fMap fMap_analytic).add_mem (Ideal.mem_sup_left hdiff) hrI
    convert this using 1; ring
  rw [hφp]
  have hmap : ∀ u ∈ Submodule.span ℂ
      {m : HoloAtOrigin 2 | ∃ a b : ℕ, a + b < 8 ∧ m = coordX ^ a * coordY ^ b},
      mkA u ∈ Submodule.span ℂ (B : Set A₀) := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp [mkA])
      (fun _ _ _ _ h1 h2 => by rw [mkA_add]; exact Submodule.add_mem _ h1 h2)
      (fun c v _ h1 => by rw [mkA_smul]; exact Submodule.smul_mem _ c h1) hu
    rintro _ ⟨a, b, hab, rfl⟩
    refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩))
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hab⟩
  exact hmap p hp

private lemma fMap_finrank_ge_two : 2 ≤ Module.finrank ℂ A₀ := by
  have : Module.Finite ℂ A₀ := fMap_module_finite
  let v : Fin 2 → A₀ := fun i => if i = 0 then mkA 1 else mkA coordX
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • mkA 1 + g 1 • mkA coordX = 0 := by
      simpa [Fin.sum_univ_two, v] using hg
    have hmem : g 0 • (1 : HoloAtOrigin 2) + g 1 • coordX ∈ icisIdeal fMap fMap_analytic := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hsum
    have hord := (icisIdeal_jet4 hmem).1
    have hg0 : g 0 = 0 := by
      have h0 := hord 0 (by omega) 1 0
      rw [jet_add, jet_smul, jet_smul, jet_coordX] at h0
      have h1 : jet 0 (1 : HoloAtOrigin 2) 1 0 = 1 := jet_zero_eq 1 1 0
      rw [h1] at h0
      simpa using h0
    have hg1 : g 1 = 0 := by
      have h1 := hord 1 (by omega) 1 0
      rw [hg0, zero_smul, zero_add, jet_smul, jet_coordX] at h1
      simpa using h1
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hcard := hli.cardinal_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_fin, ← Module.finrank_eq_rank] at hcard
  exact Nat.cast_le.mp hcard

private lemma fMap_is_icis : IsSingularZeroDimICIS fMap fMap_analytic :=
  ⟨by norm_num, fMap_zero, ⟨Set.univ, univ_mem, fun z _ => fMap_eq_zero_imp z⟩,
    fMap_not_bijective_fderiv, fMap_module_finite, fMap_finrank_ge_two⟩

private lemma eval_zero_iff_isNilpotent (φ : HoloAtOrigin 2) :
    φ.1 0 = 0 ↔ IsNilpotent (mkA φ) := by
  constructor
  · intro h0
    obtain ⟨ψ₀, ψ₁, hφ⟩ := hadamard_step φ
    have hEq : mkA φ = mkA coordX * mkA ψ₀ + mkA coordY * mkA ψ₁ := by
      apply Ideal.Quotient.eq.mpr
      have hc : algebraMap ℂ (HoloAtOrigin 2) (φ.1 0) = 0 := by rw [h0, map_zero]
      rw [hc, zero_add] at hφ
      exact Ideal.mem_sup_left hφ
    refine ⟨8, ?_⟩
    rw [hEq, add_pow (mkA coordX * mkA ψ₀) (mkA coordY * mkA ψ₁) 8]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range_succ_iff] at hi
    have hmon : mkA (coordX ^ i * coordY ^ (8 - i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (deg8_mem_icisIdeal (by omega))
    have hfac : (mkA coordX * mkA ψ₀) ^ i * (mkA coordY * mkA ψ₁) ^ (8 - i) * (Nat.choose 8 i) =
        mkA (coordX ^ i * coordY ^ (8 - i)) *
          (mkA ψ₀ ^ i * mkA ψ₁ ^ (8 - i) * (Nat.choose 8 i)) := by
      simp only [mkA, map_mul, map_pow]; ring
    rw [hfac, hmon, zero_mul]
  · rintro ⟨n, hn⟩
    have hmem : φ ^ n ∈ icisIdeal fMap fMap_analytic :=
      Ideal.Quotient.eq_zero_iff_mem.mp hn
    have h0 := (icisIdeal_jet4 hmem).1 0 (by omega) 0 0
    rw [jet_zero_eq] at h0
    exact eq_zero_of_pow_eq_zero h0

/-! ## Section 4: Schwarz reflection on real-equation germs -/

private lemma norm_conjVec {m : ℕ} (w : Fin m → ℂ) : ‖conjVec w‖ = ‖w‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro j; simpa [conjVec] using norm_le_pi_norm w j
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (conjVec w))]
    intro j; simpa [conjVec] using norm_le_pi_norm (conjVec w) j

private lemma conjVec_conjVec {m : ℕ} (w : Fin m → ℂ) : conjVec (conjVec w) = w := by
  ext j; simp [conjVec]

private lemma continuous_conjVec (m : ℕ) : Continuous (conjVec (n := m)) :=
  continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)

/-- Conjugate a continuous `ℂ`-multilinear map on `ℂ^m` by coordinatewise conjugation. -/
private noncomputable def conjMultilinear {m : ℕ} (k : ℕ)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin m → ℂ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin m → ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => starRingEnd ℂ (L (fun i => conjVec (v i)))
      map_update_add' := fun v i x y => by
        have hupd : (fun j => conjVec (Function.update v i (x + y) j)) =
            Function.update (fun j => conjVec (v j)) i (conjVec x + conjVec y) := by
          ext j l
          by_cases hj : j = i
          · subst hj; simp [conjVec]
          · simp [hj]
        have hx : Function.update (fun j => conjVec (v j)) i (conjVec x) =
            fun j => conjVec (Function.update v i x j) := by
          ext j l; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
        have hy : Function.update (fun j => conjVec (v j)) i (conjVec y) =
            fun j => conjVec (Function.update v i y j) := by
          ext j l; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
        rw [hupd, L.map_update_add, map_add, hx, hy]
      map_update_smul' := fun v i c x => by
        have hupd : (fun j => conjVec (Function.update v i (c • x) j)) =
            Function.update (fun j => conjVec (v j)) i (starRingEnd ℂ c • conjVec x) := by
          ext j l
          by_cases hj : j = i
          · subst hj; simp [conjVec]
          · simp [hj]
        have hx : Function.update (fun j => conjVec (v j)) i (conjVec x) =
            fun j => conjVec (Function.update v i x j) := by
          ext j l; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
        rw [hupd, L.map_update_smul, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, hx, smul_eq_mul] }
    ‖L‖
    (fun v => by
      simp only [MultilinearMap.coe_mk, RingHomIsometric.norm_map]
      refine (L.le_opNorm _).trans (le_of_eq ?_)
      simp [norm_conjVec])

private lemma analyticAt_schwarz {m : ℕ} {φ : (Fin m → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (fun w => starRingEnd ℂ (φ (conjVec w))) 0 := by
  obtain ⟨p, r, hpr⟩ := hφ
  let q : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ := fun k => conjMultilinear k (p k)
  have hrad : r ≤ q.radius := by
    refine le_trans hpr.r_le (radius_mono_of_norm_le p q fun k => ?_)
    exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p k)) _
  refine ⟨q, r, ⟨hrad, hpr.r_pos, ?_⟩⟩
  intro y hy
  have hy' : conjVec y ∈ Metric.eball (0 : Fin m → ℂ) r := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy ⊢
    have hnn : ‖conjVec y‖₊ = ‖y‖₊ := Subtype.ext (norm_conjVec y)
    rwa [hnn]
  have hs := hpr.hasSum hy'
  simp only [zero_add] at hs ⊢
  have hs' : HasSum (fun k => starRingEnd ℂ (p k (fun _ => conjVec y)))
      (starRingEnd ℂ (φ (conjVec y))) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs)
  simpa [q, conjMultilinear] using hs'

/-- Schwarz reflection as an involutive conjugate-linear ring endomorphism of `HoloAtOrigin m`. -/
private noncomputable def schwarzHom (m : ℕ) : HoloAtOrigin m →+* HoloAtOrigin m where
  toFun φ := ⟨fun w => starRingEnd ℂ (φ.1 (conjVec w)), analyticAt_schwarz φ.2⟩
  map_one' := by ext w; simp
  map_mul' φ ψ := by ext w; simp
  map_zero' := by ext w; simp
  map_add' φ ψ := by ext w; simp

private lemma schwarzHom_invol {m : ℕ} (φ : HoloAtOrigin m) :
    schwarzHom m (schwarzHom m φ) = φ := by
  ext w; simp [schwarzHom, conjVec_conjVec]

private lemma schwarzHom_algebraMap {m : ℕ} (c : ℂ) :
    schwarzHom m (algebraMap ℂ (HoloAtOrigin m) c) =
      algebraMap ℂ (HoloAtOrigin m) (starRingEnd ℂ c) := by
  ext w; rfl

/-- If `g` has real equations, `LocalAlgebra g hg` admits an involutive conjugate-linear ring
endomorphism. -/
private lemma real_icis_has_conj_involution {m : ℕ} {g : (Fin m → ℂ) → (Fin m → ℂ)}
    (hg : ∀ j, AnalyticAt ℂ (fun w => g w j) 0) (hreal : HasRealEquations g) :
    ∃ σ : LocalAlgebra g hg →+* LocalAlgebra g hg,
      (∀ x, σ (σ x) = x) ∧
      (∀ c : ℂ, σ (algebraMap ℂ (LocalAlgebra g hg) c) =
        algebraMap ℂ (LocalAlgebra g hg) (starRingEnd ℂ c)) := by
  have hmap : ∀ φ ∈ icisIdeal g hg, schwarzHom m φ ∈ icisIdeal g hg := by
    intro φ hφ
    rw [icisIdeal, Submodule.mem_sup] at hφ
    rcases hφ with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Ideal.mem_sup_left ?_) ?_
    · have h0 : conjVec (0 : Fin m → ℂ) = 0 := by ext j; simp [conjVec]
      have hu' : {w : Fin m → ℂ | u.1 w = 0} ∈ nhds (0 : Fin m → ℂ) := hu
      have hpre : conjVec ⁻¹' {w : Fin m → ℂ | u.1 w = 0} ∈ nhds (0 : Fin m → ℂ) :=
        (continuous_conjVec m).continuousAt.preimage_mem_nhds (h0.symm ▸ hu')
      filter_upwards [hpre] with w hw
      change starRingEnd ℂ (u.1 (conjVec w)) = 0
      rw [hw, map_zero]
    · refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun r _ _ h1 => by
          change schwarzHom m (r * _) ∈ _
          rw [map_mul]
          exact (icisIdeal g hg).mul_mem_left _ h1) hv
      rintro _ ⟨j, rfl⟩
      have hdiff : schwarzHom m (componentHolo g hg j) - componentHolo g hg j ∈
          vanishNearOrigin m := by
        filter_upwards [hreal] with w hw
        have hwj := congrFun hw j
        simp only [conjVec] at hwj
        change starRingEnd ℂ (g (conjVec w) j) - g w j = 0
        rw [hwj, RingHomCompTriple.comp_apply, RingHom.id_apply, sub_self]
      have := (icisIdeal g hg).add_mem (Ideal.mem_sup_left hdiff)
        (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
      simpa using this
  let σ : LocalAlgebra g hg →+* LocalAlgebra g hg :=
    Ideal.Quotient.lift (icisIdeal g hg)
      ((Ideal.Quotient.mk (icisIdeal g hg)).comp (schwarzHom m))
      (fun φ hφ => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap φ hφ))
  refine ⟨σ, ?_, ?_⟩
  · intro x
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [σ, schwarzHom_invol]
  · intro c
    change Ideal.Quotient.mk (icisIdeal g hg) (schwarzHom m (algebraMap ℂ _ c)) = _
    rw [schwarzHom_algebraMap]
    rfl

/-! ## Section 5: Cross-ratio obstruction to a conjugate-linear involution on `A₀` -/

private def det2 (p q : ℂ × ℂ) : ℂ :=
  p.1 * q.2 - p.2 * q.1

private lemma det2_linear (a b c d : ℂ) (p q : ℂ × ℂ) :
    det2 (a * p.1 + b * p.2, c * p.1 + d * p.2) (a * q.1 + b * q.2, c * q.1 + d * q.2) =
      (a * d - b * c) * det2 p q := by
  simp only [det2]; ring

private lemma proportional_of_det2_eq_zero {p q : ℂ × ℂ}
    (hq : q ≠ (0, 0)) (hd : det2 p q = 0) :
    ∃ s : ℂ, p = (s * q.1, s * q.2) := by
  simp only [det2, sub_eq_zero] at hd
  by_cases hq1 : q.1 ≠ 0
  · refine ⟨p.1 / q.1, Prod.ext (div_mul_cancel₀ _ hq1).symm ?_⟩
    dsimp only
    rw [div_mul_eq_mul_div, hd, mul_div_cancel_right₀ _ hq1]
  · push Not at hq1
    have hq2 : q.2 ≠ 0 := fun hq2 => hq (Prod.ext hq1 hq2)
    rw [hq1, mul_zero] at hd
    have hp1 : p.1 = 0 := (mul_eq_zero.mp hd).resolve_right hq2
    exact ⟨p.2 / q.2, Prod.ext (by simp [hp1, hq1]) (div_mul_cancel₀ _ hq2).symm⟩

private lemma lam_not_anharmonic_of_clam :
    lam ≠ clam ∧
    lam * clam ≠ 1 ∧
    lam + clam ≠ 1 ∧
    lam * (1 - clam) ≠ 1 ∧
    lam * (clam - 1) ≠ clam ∧
    lam * clam ≠ clam - 1 := by
  rw [clam_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrArg Complex.im h; simp [lam] at this; norm_num at this
  · have := congrArg Complex.re h; simp [lam] at this
  · have := congrArg Complex.re h; simp [lam] at this; norm_num at this
  · have := congrArg Complex.im h; simp [lam] at this
  · have := congrArg Complex.re h; simp [lam] at this; norm_num at this
  · have := congrArg Complex.im h; simp [lam] at this

private noncomputable def pPt : Fin 4 → ℂ × ℂ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (lam, 1)

private noncomputable def qPt : Fin 4 → ℂ × ℂ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (clam, 1)

private lemma pPt_det_ne_zero {i j : Fin 4} (hij : i ≠ j) : det2 (pPt i) (pPt j) ≠ 0 := by
  have hl0 : lam ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [lam] at this
  have hl1 : lam ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [lam] at this
  fin_cases i <;> fin_cases j <;> simp_all [pPt, det2, sub_eq_zero]
  exact fun h => hl1 h.symm

private lemma qPt_ne_zero (j : Fin 4) : qPt j ≠ (0, 0) := by
  fin_cases j <;> simp [qPt]

private lemma cross_ratio_contradiction (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ)
    (hcr : det2 (qPt (σ 0)) (qPt (σ 3)) * det2 (qPt (σ 1)) (qPt (σ 2)) =
      lam * (det2 (qPt (σ 0)) (qPt (σ 2)) * det2 (qPt (σ 1)) (qPt (σ 3)))) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lam_not_anharmonic_of_clam
  have hne : ∀ {i j : Fin 4}, i.1 ≠ j.1 → σ i ≠ σ j :=
    fun hij e => hij (congrArg Fin.val (hσ e))
  have ne01 : σ 0 ≠ σ 1 := hne (by norm_num)
  have ne02 : σ 0 ≠ σ 2 := hne (by norm_num)
  have ne03 : σ 0 ≠ σ 3 := hne (by norm_num)
  have ne12 : σ 1 ≠ σ 2 := hne (by norm_num)
  have ne13 : σ 1 ≠ σ 3 := hne (by norm_num)
  have ne23 : σ 2 ≠ σ 3 := hne (by norm_num)
  revert hcr ne01 ne02 ne03 ne12 ne13 ne23
  generalize σ 0 = i0, σ 1 = i1, σ 2 = i2, σ 3 = i3
  intro hcr ne01 ne02 ne03 ne12 ne13 ne23
  fin_cases i0 <;> fin_cases i1 <;> try exact ne01 rfl
  all_goals
    fin_cases i2 <;> try exact ne02 rfl
    all_goals try exact ne12 rfl
    all_goals
      fin_cases i3 <;> try exact ne03 rfl
      all_goals try exact ne13 rfl
      all_goals try exact ne23 rfl
      all_goals dsimp only [qPt, det2] at hcr
      all_goals
        first
        | exact h1 (by linear_combination hcr)
        | exact h2 (by linear_combination hcr)
        | exact h3 (by linear_combination -hcr)
        | exact h4 (by linear_combination -hcr)
        | exact h5 (by linear_combination -hcr)
        | exact h6 (by linear_combination -hcr)

private lemma no_conj_involution_on_A₀
    (τ : A₀ →+* A₀) (hτ_invol : ∀ x, τ (τ x) = x)
    (hτ_conj : ∀ c : ℂ, τ (algebraMap ℂ A₀ c) = algebraMap ℂ A₀ (starRingEnd ℂ c)) :
    False := by
  have hτ_smul : ∀ (c : ℂ) (x : A₀), τ (c • x) = starRingEnd ℂ c • τ x := fun c x => by
    rw [Algebra.smul_def c x, map_mul, hτ_conj, ← Algebra.smul_def]
  have hmap_nil : ∀ {x : A₀}, IsNilpotent x → IsNilpotent (τ x) :=
    fun ⟨n, hn⟩ => ⟨n, by rw [← map_pow, hn, map_zero]⟩
  obtain ⟨hX, hhX⟩ := Ideal.Quotient.mk_surjective (τ (mkA coordX))
  obtain ⟨hY, hhY⟩ := Ideal.Quotient.mk_surjective (τ (mkA coordY))
  have hhX0 : hX.1 0 = 0 := (eval_zero_iff_isNilpotent hX).mpr <| by
    change IsNilpotent (Ideal.Quotient.mk _ hX)
    rw [hhX]
    exact hmap_nil ((eval_zero_iff_isNilpotent coordX).mp rfl)
  have hhY0 : hY.1 0 = 0 := (eval_zero_iff_isNilpotent hY).mpr <| by
    change IsNilpotent (Ideal.Quotient.mk _ hY)
    rw [hhY]
    exact hmap_nil ((eval_zero_iff_isNilpotent coordY).mp rfl)
  obtain ⟨a, b, rX, hrX, hX_eq⟩ := linear_part_of_eval_zero hhX0
  obtain ⟨c, d, rY, hrY, hY_eq⟩ := linear_part_of_eval_zero hhY0
  have hτ_r : ∀ r : HoloAtOrigin 2, HasOrder 2 r →
      ∃ s : HoloAtOrigin 2, HasOrder 2 s ∧ τ (mkA r) = mkA s := by
    intro r hr
    have hr0 : r.1 0 = 0 := by simpa [jet_zero_eq] using hr 0 (by omega) 0 0
    obtain ⟨ψ₀, ψ₁, hstep⟩ := hadamard_step r
    have hψ0 : ∀ (u v : ℂ), ψ₀.1 0 * u + ψ₁.1 0 * v = 0 := by
      intro u v
      obtain ⟨u₀, u₁, hu⟩ := hadamard_step ψ₀
      obtain ⟨v₀, v₁, hv⟩ := hadamard_step ψ₁
      have hcomb := (vanishNearOrigin 2).add_mem hstep
        ((vanishNearOrigin 2).add_mem ((vanishNearOrigin 2).mul_mem_left coordX hu)
          ((vanishNearOrigin 2).mul_mem_left coordY hv))
      have h1 := jet_vanish hcomb 1 u v
      let q : HoloAtOrigin 2 :=
        coordX * (coordX * u₀ + coordY * u₁) + coordY * (coordX * v₀ + coordY * v₁)
      have hlin : jet 1 (r - ((ψ₀.1 0) • coordX + (ψ₁.1 0) • coordY) - q) u v = 0 := by
        convert h1 using 2
        have hc : algebraMap ℂ (HoloAtOrigin 2) (r.1 0) = 0 := by rw [hr0, map_zero]
        rw [hc]
        simp only [q, Algebra.smul_def]
        ring
      have hq2 : HasOrder 2 q :=
        hasOrder_add
          (hasOrder_mul hasOrder_coordX
            (hasOrder_add (hasOrder_mul hasOrder_coordX (hasOrder_zero _))
              (hasOrder_mul hasOrder_coordY (hasOrder_zero _))))
          (hasOrder_mul hasOrder_coordY
            (hasOrder_add (hasOrder_mul hasOrder_coordX (hasOrder_zero _))
              (hasOrder_mul hasOrder_coordY (hasOrder_zero _))))
      rw [jet_sub, jet_sub, hr 1 (by omega) u v, hq2 1 (by omega) u v, jet_linear] at hlin
      simp only [↓reduceIte] at hlin
      linear_combination -hlin
    have hψ₀0 : ψ₀.1 0 = 0 := by simpa using hψ0 1 0
    have hψ₁0 : ψ₁.1 0 = 0 := by simpa using hψ0 0 1
    obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective (τ (mkA ψ₀))
    obtain ⟨w₁, hw₁⟩ := Ideal.Quotient.mk_surjective (τ (mkA ψ₁))
    have hw₀0 : w₀.1 0 = 0 := (eval_zero_iff_isNilpotent w₀).mpr <| by
      change IsNilpotent (Ideal.Quotient.mk _ w₀); rw [hw₀]
      exact hmap_nil ((eval_zero_iff_isNilpotent ψ₀).mp hψ₀0)
    have hw₁0 : w₁.1 0 = 0 := (eval_zero_iff_isNilpotent w₁).mpr <| by
      change IsNilpotent (Ideal.Quotient.mk _ w₁); rw [hw₁]
      exact hmap_nil ((eval_zero_iff_isNilpotent ψ₁).mp hψ₁0)
    have hhX1 : HasOrder 1 hX := by
      intro k hk u v; have hk0 : k = 0 := by omega
      subst hk0; simp [jet_zero_eq, hhX0]
    have hhY1 : HasOrder 1 hY := by
      intro k hk u v; have hk0 : k = 0 := by omega
      subst hk0; simp [jet_zero_eq, hhY0]
    have hw₀1 : HasOrder 1 w₀ := by
      intro k hk u v; have hk0 : k = 0 := by omega
      subst hk0; simp [jet_zero_eq, hw₀0]
    have hw₁1 : HasOrder 1 w₁ := by
      intro k hk u v; have hk0 : k = 0 := by omega
      subst hk0; simp [jet_zero_eq, hw₁0]
    refine ⟨hX * w₀ + hY * w₁,
      hasOrder_add (hasOrder_mul hhX1 hw₀1) (hasOrder_mul hhY1 hw₁1), ?_⟩
    have hr_mk : mkA r = mkA coordX * mkA ψ₀ + mkA coordY * mkA ψ₁ := by
      apply Ideal.Quotient.eq.mpr
      have hc : algebraMap ℂ (HoloAtOrigin 2) (r.1 0) = 0 := by rw [hr0, map_zero]
      rw [hc, zero_add] at hstep
      exact Ideal.mem_sup_left hstep
    rw [hr_mk, map_add, map_mul, map_mul, ← hhX, ← hhY, ← hw₀, ← hw₁]
    rfl
  -- Deduce `a * d - b * c ≠ 0` from `τ (τ (mkA coordX)) = mkA coordX` and similarly for `coordY`.
  have hdet_ne : a * d - b * c ≠ 0 := by
    let ca := starRingEnd ℂ a
    let cb := starRingEnd ℂ b
    let cc := starRingEnd ℂ c
    let cd := starRingEnd ℂ d
    obtain ⟨sX, hsX, hτrX⟩ := hτ_r rX hrX
    obtain ⟨sY, hsY, hτrY⟩ := hτ_r rY hrY
    have hhX' : mkA hX = τ (mkA coordX) := hhX
    have hhY' : mkA hY = τ (mkA coordY) := hhY
    have hlin_expand : ∀ (p q : ℂ) (s : HoloAtOrigin 2),
        p • mkA hX + q • mkA hY + mkA s =
          mkA ((p * a + q * c) • coordX + (p * b + q * d) • coordY + (p • rX + q • rY + s)) := by
      intro p q s
      rw [hX_eq, hY_eq]
      simp only [mkA_add, mkA_smul, smul_add, smul_smul, add_smul]
      abel
    have hinvX : coordX - ((ca * a + cb * c) • coordX + (ca * b + cb * d) • coordY +
        (ca • rX + cb • rY + sX)) ∈ icisIdeal fMap fMap_analytic := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkA coordX - mkA _ = 0
      rw [← hlin_expand ca cb sX]
      have h : τ (mkA hX) = mkA coordX := by rw [hhX']; exact hτ_invol (mkA coordX)
      rw [hX_eq, mkA_add, mkA_add, mkA_smul, mkA_smul, map_add, map_add,
        hτ_smul, hτ_smul, ← hhX', ← hhY', hτrX] at h
      exact sub_eq_zero.mpr h.symm
    have hinvY : coordY - ((cc * a + cd * c) • coordX + (cc * b + cd * d) • coordY +
        (cc • rX + cd • rY + sY)) ∈ icisIdeal fMap fMap_analytic := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkA coordY - mkA _ = 0
      rw [← hlin_expand cc cd sY]
      have h : τ (mkA hY) = mkA coordY := by rw [hhY']; exact hτ_invol (mkA coordY)
      rw [hY_eq, mkA_add, mkA_add, mkA_smul, mkA_smul, map_add, map_add,
        hτ_smul, hτ_smul, ← hhX', ← hhY', hτrY] at h
      exact sub_eq_zero.mpr h.symm
    have hr2X : ∀ u v, jet 1 (ca • rX + cb • rY + sX) u v = 0 := fun u v => by
      simp [jet_add, jet_smul, hrX 1 (by omega), hrY 1 (by omega), hsX 1 (by omega)]
    have hr2Y : ∀ u v, jet 1 (cc • rX + cd • rY + sY) u v = 0 := fun u v => by
      simp [jet_add, jet_smul, hrX 1 (by omega), hrY 1 (by omega), hsY 1 (by omega)]
    have e11 : ca * a + cb * c = 1 := by
      have h := (icisIdeal_jet4 hinvX).1 1 (by omega) 1 0
      rw [jet_sub, jet_add, hr2X, jet_coordX, jet_linear] at h
      simp only [↓reduceIte] at h
      linear_combination -h
    have e12 : ca * b + cb * d = 0 := by
      have h := (icisIdeal_jet4 hinvX).1 1 (by omega) 0 1
      rw [jet_sub, jet_add, hr2X, jet_coordX, jet_linear] at h
      simp only [↓reduceIte] at h
      linear_combination -h
    have e21 : cc * a + cd * c = 0 := by
      have h := (icisIdeal_jet4 hinvY).1 1 (by omega) 1 0
      rw [jet_sub, jet_add, hr2Y, jet_coordY, jet_linear] at h
      simp only [↓reduceIte] at h
      linear_combination -h
    have e22 : cc * b + cd * d = 1 := by
      have h := (icisIdeal_jet4 hinvY).1 1 (by omega) 0 1
      rw [jet_sub, jet_add, hr2Y, jet_coordY, jet_linear] at h
      simp only [↓reduceIte] at h
      linear_combination -h
    have hprod : (ca * cd - cb * cc) * (a * d - b * c) = 1 := by
      calc (ca * cd - cb * cc) * (a * d - b * c)
          = (ca * a + cb * c) * (cc * b + cd * d) -
              (ca * b + cb * d) * (cc * a + cd * c) := by ring
        _ = 1 := by rw [e11, e22, e12, e21]; ring
    exact right_ne_zero_of_mul_eq_one hprod
  -- Apply `τ` to the quartic relation `f₁(coordX, coordY) = 0` in `A₀`.
  have hf1_zero : mkA coordX * mkA coordY * (mkA coordX - mkA coordY) *
      (mkA coordX - lam • mkA coordY) = 0 := by
    have hmem : componentHolo fMap fMap_analytic 0 ∈ icisIdeal fMap fMap_analytic :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
    have h0 : mkA (componentHolo fMap fMap_analytic 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have heq : componentHolo fMap fMap_analytic 0 =
        coordX * coordY * (coordX - coordY) * (coordX - lam • coordY) := by
      ext z; simp [componentHolo, fMap, fPoly₁, coordX, coordY]
    rw [heq] at h0
    change mkA coordX * mkA coordY * (mkA coordX - mkA coordY) *
      (mkA coordX - mkA (lam • coordY)) = 0 at h0
    rwa [mkA_smul] at h0
  have hτ_f1 : hX * hY * (hX - hY) * (hX - clam • hY) ∈ icisIdeal fMap fMap_analytic := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg τ hf1_zero
    simp only [map_zero, map_mul, map_sub, hτ_smul, ← hhX, ← hhY] at h
    exact h
  obtain ⟨α, hα⟩ := (icisIdeal_jet4 hτ_f1).2
  -- Evaluate the degree-4 jet of `hX * hY * (hX - hY) * (hX - clam • hY)`.
  have hord1 : ∀ (s t : ℂ), HasOrder 1 (s • hX + t • hY) ∧
      ∀ u v : ℂ, jet 1 (s • hX + t • hY) u v =
        (s * a + t * c) * u + (s * b + t * d) * v := by
    intro s t
    refine ⟨fun k hk u v => ?_, fun u v => ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0; simp [jet_add, jet_smul, jet_zero_eq, hhX0, hhY0]
    · rw [jet_add, jet_smul, jet_smul, hX_eq, hY_eq,
        jet_add 1 (a • coordX + b • coordY) rX, jet_add 1 (c • coordX + d • coordY) rY,
        hrX 1 (by omega), hrY 1 (by omega), jet_linear, jet_linear]
      simp only [↓reduceIte, add_zero]
      ring
  have hquartic : ∀ u v : ℂ,
      (a * u + b * v) * (c * u + d * v) *
        ((a * u + b * v) - (c * u + d * v)) *
        ((a * u + b * v) - clam * (c * u + d * v)) = α * fPoly₁ u v := by
    intro u v
    have heq : hX * hY * (hX - hY) * (hX - clam • hY) =
        ((1 : ℂ) • hX + (0 : ℂ) • hY) * ((0 : ℂ) • hX + (1 : ℂ) • hY) *
          ((1 : ℂ) • hX + (-1 : ℂ) • hY) * ((1 : ℂ) • hX + (-clam) • hY) := by
      simp [sub_eq_add_neg]
    have hj := hα u v
    rw [heq] at hj
    have o1 := (hord1 1 0).1
    have o2 := (hord1 0 1).1
    have o3 := (hord1 1 (-1)).1
    have o4 := (hord1 1 (-clam)).1
    rw [show (4 : ℕ) = (1 + 1 + 1) + 1 from rfl,
      jet_mul_of_hasOrder (hasOrder_mul (hasOrder_mul o1 o2) o3) o4,
      jet_mul_of_hasOrder (hasOrder_mul o1 o2) o3,
      jet_mul_of_hasOrder o1 o2,
      (hord1 1 0).2, (hord1 0 1).2, (hord1 1 (-1)).2, (hord1 1 (-clam)).2] at hj
    rw [← hj]; ring
  -- Each of the four points `pPt i` maps into the union of the four lines `qPt j`.
  let T : ℂ × ℂ → ℂ × ℂ := fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)
  have hmap_pt : ∀ i : Fin 4, ∃ j : Fin 4, det2 (T (pPt i)) (qPt j) = 0 := by
    intro i
    have hfp : fPoly₁ (pPt i).1 (pPt i).2 = 0 := by
      fin_cases i <;> simp [pPt, fPoly₁]
    have hq := hquartic (pPt i).1 (pPt i).2
    rw [hfp, mul_zero] at hq
    simp only [mul_eq_zero] at hq
    rcases hq with ((h0 | h1) | h2) | h3
    · exact ⟨0, by simp [T, qPt, det2, h0]⟩
    · exact ⟨1, by simpa [T, qPt, det2] using neg_eq_zero.mpr h1⟩
    · exact ⟨2, by simp [T, qPt, det2, h2]⟩
    · exact ⟨3, by simp only [T, qPt, det2, mul_one]; rw [mul_comm _ clam]; exact h3⟩
  choose σ hσ using hmap_pt
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h1 := hσ i
    have h2 : det2 (T (pPt j)) (qPt (σ i)) = 0 := hij ▸ hσ j
    obtain ⟨s₁, hs₁⟩ := proportional_of_det2_eq_zero (qPt_ne_zero (σ i)) h1
    obtain ⟨s₂, hs₂⟩ := proportional_of_det2_eq_zero (qPt_ne_zero (σ i)) h2
    have hdet0 : det2 (T (pPt i)) (T (pPt j)) = 0 := by
      rw [hs₁, hs₂]; simp only [det2]; ring
    rw [det2_linear] at hdet0
    exact pPt_det_ne_zero hne ((mul_eq_zero.mp hdet0).resolve_left hdet_ne)
  have hscale : ∀ i : Fin 4, ∃ s : ℂ, s ≠ 0 ∧
      T (pPt i) = (s * (qPt (σ i)).1, s * (qPt (σ i)).2) := by
    intro i
    obtain ⟨s, hs⟩ := proportional_of_det2_eq_zero (qPt_ne_zero (σ i)) (hσ i)
    refine ⟨s, fun hs0 => ?_, hs⟩
    have hT0 : T (pPt i) = (0, 0) := by simp [hs, hs0]
    let k : Fin 4 := if i = 0 then 1 else 0
    have hik : i ≠ k := by fin_cases i <;> simp [k]
    have hd : det2 (T (pPt i)) (T (pPt k)) = 0 := by rw [hT0]; simp [det2]
    rw [det2_linear] at hd
    exact pPt_det_ne_zero hik ((mul_eq_zero.mp hd).resolve_left hdet_ne)
  choose s hs_ne hs_eq using hscale
  have hdet_q : ∀ i j : Fin 4,
      det2 (T (pPt i)) (T (pPt j)) = s i * s j * det2 (qPt (σ i)) (qPt (σ j)) := by
    intro i j
    rw [hs_eq i, hs_eq j]; simp only [det2]; ring
  have hlhs : det2 (T (pPt 0)) (T (pPt 3)) * det2 (T (pPt 1)) (T (pPt 2)) =
      lam * (det2 (T (pPt 0)) (T (pPt 2)) * det2 (T (pPt 1)) (T (pPt 3))) := by
    simp only [T, pPt, det2]
    ring
  rw [hdet_q 0 3, hdet_q 1 2, hdet_q 0 2, hdet_q 1 3] at hlhs
  have hprod_ne : s 0 * s 1 * s 2 * s 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_ne 0) (hs_ne 1)) (hs_ne 2)) (hs_ne 3)
  have hcr : det2 (qPt (σ 0)) (qPt (σ 3)) * det2 (qPt (σ 1)) (qPt (σ 2)) =
      lam * (det2 (qPt (σ 0)) (qPt (σ 2)) * det2 (qPt (σ 1)) (qPt (σ 3))) := by
    apply mul_left_cancel₀ hprod_ne
    linear_combination hlhs
  exact cross_ratio_contradiction σ hσ_inj hcr

end MO487738Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487738.main) := by
  intro hmain
  obtain ⟨m, g, hg, _, ⟨e⟩, hreal, _⟩ :=
    hmain 2 MO487738Disproof.fMap MO487738Disproof.fMap_analytic MO487738Disproof.fMap_is_icis
  obtain ⟨σ, hσ_invol, hσ_conj⟩ :=
    MO487738Disproof.real_icis_has_conj_involution hg hreal
  let τ : MO487738Disproof.A₀ →+* MO487738Disproof.A₀ :=
    (e.symm.toRingHom.comp σ).comp e.toRingHom
  refine MO487738Disproof.no_conj_involution_on_A₀ τ (fun x => ?_) (fun c => ?_)
  · simp [τ, hσ_invol]
  · simp [τ, AlgEquiv.commutes, hσ_conj]
