import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof Eliminating Continuous Montgomery–Vaughan (`C_cont = 576`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Majorizes `‖D(u)‖²` on `[-1, T + 1]` by `8 * K(u) * ‖D(u)‖²` on `[-R, R]`, where
   `K(u) = (1 - u² / R²) * ψ_N(u)²`.
2. Symmetrizes `u ↦ -u` to obtain the pure cosine Gram expansion
   `2⁻¹ * (‖D(u)‖² + ‖D(-u)‖²) = ∑_{n ∈ I} ∑_{m ∈ I} (b_n * conj(b_m)).re * cos((ln(n / m)) * u)`.
3. Bounds every off-diagonal integral `n ≠ m` by `8 / N` via the 4-cosine product-to-sum identity
   and `Layer 9`'s parabolic cosine decay (`|Ω| ≥ 1 / (4 * N)`), while bounding the diagonal `n = m`
   by `64 * N` via `Layer 10`, concluding `C_cont = 576`.
-/

open Finset MeasureTheory Set
open scoped BigOperators

private lemma three_cos_product_to_sum (a b c : ℝ) :
    Real.cos a * Real.cos b * Real.cos c =
      (1 / 4 : ℝ) * (Real.cos (c + a + b) + Real.cos (c + a - b) +
        Real.cos (c - a + b) + Real.cos (c - a - b)) := by
  have h1 : Real.cos ((c + a) + b) = Real.cos (c + a) * Real.cos b - Real.sin (c + a) * Real.sin b :=
    Real.cos_add (c + a) b
  have h2 : Real.cos ((c + a) - b) = Real.cos (c + a) * Real.cos b + Real.sin (c + a) * Real.sin b :=
    Real.cos_sub (c + a) b
  have h3 : Real.cos ((c - a) + b) = Real.cos (c - a) * Real.cos b - Real.sin (c - a) * Real.sin b :=
    Real.cos_add (c - a) b
  have h4 : Real.cos ((c - a) - b) = Real.cos (c - a) * Real.cos b + Real.sin (c - a) * Real.sin b :=
    Real.cos_sub (c - a) b
  have h5 : Real.cos (c + a) = Real.cos c * Real.cos a - Real.sin c * Real.sin a := Real.cos_add c a
  have h6 : Real.cos (c - a) = Real.cos c * Real.cos a + Real.sin c * Real.sin a := Real.cos_sub c a
  have ha1 : c + a + b = (c + a) + b := by ring
  have ha2 : c + a - b = (c + a) - b := by ring
  have ha3 : c - a + b = (c - a) + b := by ring
  have ha4 : c - a - b = (c - a) - b := by ring
  rw [ha1, ha2, ha3, ha4, h1, h2, h3, h4, h5, h6]
  ring

private lemma symmetric_norm_sq_dirichlet {N : ℕ} (b : ℕ → ℂ) (u : ℝ) :
    let I := Finset.Ioc N (2 * N)
    let D : ℝ → ℂ := fun x => ∑ n ∈ I, b n * (n : ℂ) ^ (-((x : ℂ) * Complex.I))
    (1 / 2 : ℝ) * (‖D u‖ ^ 2 + ‖D (-u)‖ ^ 2) =
      ∑ n ∈ I, ∑ m ∈ I,
        (b n * star (b m)).re * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u) := by
  intro I D
  have hTermExp : ∀ (x : ℝ) (n : ℕ), n ∈ I →
      (n : ℂ) ^ (-((x : ℂ) * Complex.I)) =
        Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    intro x n hn
    have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
    have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
    have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
    rw [Complex.cpow_def_of_ne_zero hnNe, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnPosR.le]
    congr 1; push_cast; ring
  have hNormExpand : ∀ x : ℝ,
      ‖D x‖ ^ 2 = ∑ n ∈ I, ∑ m ∈ I,
        (b n * star (b m) *
          Complex.exp (-((Real.log ((n : ℝ) / (m : ℝ)) * x : ℝ) : ℂ) * Complex.I)).re := by
    intro x
    have hDx : D x = ∑ n ∈ I, b n * Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      dsimp [D]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hTermExp x n hn]
    rw [hDx, Complex.sq_norm]
    let Z : ℂ := ∑ n ∈ I, b n * Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I)
    have hZ : (Complex.normSq Z : ℝ) = (Z * star Z).re := by
      have hc : Z * star Z = ((Complex.normSq Z : ℝ) : ℂ) := Complex.mul_conj Z
      rw [hc, Complex.ofReal_re]
    change (Complex.normSq Z : ℝ) = _
    rw [hZ]
    have hZStar : Z * star Z =
        (∑ n ∈ I, b n * Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
          ∑ m ∈ I, star (b m * Complex.exp (-((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      dsimp [Z]
      rw [map_sum]
    rw [hZStar, Finset.sum_mul]
    have hSumCongr :
        (∑ n ∈ I, (b n * Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
            ∑ m ∈ I, star (b m * Complex.exp (-((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I))) =
          ∑ n ∈ I, ∑ m ∈ I, b n * star (b m) *
            Complex.exp (-((Real.log ((n : ℝ) / (m : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hnPos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
        exact_mod_cast this
      have hmPos : (0 : ℝ) < (m : ℝ) := by
        have : 0 < m := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hm).1
        exact_mod_cast this
      have hStarM : star (b m * Complex.exp (-((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
          star (b m) * Complex.exp (((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        rw [star_mul']
        congr 1
        change (starRingEnd ℂ) (Complex.exp (-((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) = _
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hStarM]
      have hProd :
          (b n * Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
              (star (b m) * Complex.exp (((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
            b n * star (b m) *
              (Complex.exp (-((Real.log (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((Real.log (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hProd, ← Complex.exp_add]
      congr 2
      rw [Real.log_div hnPos.ne' hmPos.ne']
      push_cast; ring
    rw [hSumCongr]
    simp_rw [Complex.re_sum]
  rw [hNormExpand u, hNormExpand (-u), ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  let w : ℂ := b n * star (b m)
  let θ : ℝ := Real.log ((n : ℝ) / (m : ℝ)) * u
  have hNegArg : -((Real.log ((n : ℝ) / (m : ℝ)) * -u : ℝ) : ℂ) * Complex.I =
      ((θ : ℝ) : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  have hPosArg : -((Real.log ((n : ℝ) / (m : ℝ)) * u : ℝ) : ℂ) * Complex.I =
      -((θ : ℝ) : ℂ) * Complex.I := by
    dsimp [θ]
  change (1 / 2 : ℝ) *
      ((w * Complex.exp (-((Real.log ((n : ℝ) / (m : ℝ)) * u : ℝ) : ℂ) * Complex.I)).re +
        (w * Complex.exp (-((Real.log ((n : ℝ) / (m : ℝ)) * -u : ℝ) : ℂ) * Complex.I)).re) =
    w.re * Real.cos θ
  rw [hPosArg, hNegArg]
  have hAvgExp : Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) + Complex.exp (((θ : ℝ) : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
    have hNegI : -((θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hNegI, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hReAdd :
      (w * Complex.exp (-((θ : ℝ) : ℂ) * Complex.I)).re +
          (w * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)).re =
        (w * (Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((θ : ℝ) : ℂ) * Complex.I))).re := by
    rw [← Complex.add_re, mul_add]
  rw [hReAdd, hAvgExp]
  have hMulReal : w * (2 * (Real.cos θ : ℂ)) = ((2 * Real.cos θ : ℝ) : ℂ) * w := by
    push_cast; ring
  rw [hMulReal, Complex.re_ofReal_mul]
  ring

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ⟨hLogGap, hParaCos⟩ hDiagPkg
  refine ⟨576, by norm_num, ?_⟩
  intro N T b hN2 hT1 hComp
  let I := Finset.Ioc N (2 * N)
  let J : ℕ := 64 * N ^ (3 : ℕ)
  let R : ℝ := 16 * (N : ℝ) ^ (3 : ℕ)
  let η : ℝ := 1 / (1024 * (N : ℝ) ^ (4 : ℕ))
  let ψ : ℝ → ℝ := fun u =>
    (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)
  let K : ℝ → ℝ := fun u => (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (ψ u) ^ (2 : ℕ)
  let D : ℝ → ℂ := fun u => ∑ n ∈ I, b n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))
  have hN1 : 1 ≤ N := by omega
  have hNGe2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  have hRPos : 0 < R := by dsimp [R]; positivity
  have hJPosNat : 0 < J := by dsimp [J]; positivity
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJPosNat
  have hJNe : (J : ℝ) ≠ 0 := hJPos.ne'
  have hJR : (J : ℝ) = 64 * (N : ℝ) ^ (3 : ℕ) := by dsimp [J]; push_cast; ring
  have hηPos : 0 < η := by dsimp [η]; positivity
  obtain ⟨hψLower, hKDiag⟩ := hDiagPkg N hN2
  have hψCont : Continuous ψ := by
    dsimp [ψ]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hKCont : Continuous K :=
    (continuous_const.sub ((continuous_pow 2).div_const _)).mul (hψCont.pow 2)
  have hDCont : Continuous D := by
    dsimp [D]
    apply continuous_finsetSum
    intro n hn
    have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
    have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
    have hEq : (fun u : ℝ => b n * (n : ℂ) ^ (-((u : ℂ) * Complex.I))) =
        fun u : ℝ => b n * Complex.exp (Complex.log (n : ℂ) * (-((u : ℂ) * Complex.I))) := by
      ext u; rw [Complex.cpow_def_of_ne_zero hnNe]
    rw [hEq]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).neg))
  have hD2Cont : Continuous (fun u : ℝ => ‖D u‖ ^ 2) := hDCont.norm.pow 2
  have hKD2Cont : Continuous (fun u : ℝ => K u * ‖D u‖ ^ 2) := hKCont.mul hD2Cont
  have hTPlus1Le3N : T + 1 ≤ 3 * (N : ℝ) := by
    have hPi : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have h3NLeR : 3 * (N : ℝ) ≤ R := by
    dsimp [R]; nlinarith [sq_nonneg ((N : ℝ) - 2)]
  have hKNN_Ioc : ∀ u ∈ Set.Ioc (-R) R, 0 ≤ K u := by
    intro u hu
    simp only [Set.mem_Ioc] at hu
    have huSq : u ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by nlinarith
    have hDivLe1 : u ^ (2 : ℕ) / R ^ (2 : ℕ) ≤ 1 :=
      (div_le_one (sq_pos_of_pos hRPos)).mpr huSq
    dsimp [K]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hPointwiseMaj : ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1), ‖D u‖ ^ 2 ≤ 8 * (K u * ‖D u‖ ^ 2) := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have huAbs : |u| ≤ 3 * (N : ℝ) := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hψGe : (1 / 2 : ℝ) ≤ ψ u := hψLower u huAbs
    have hψSqGe : (1 / 4 : ℝ) ≤ (ψ u) ^ (2 : ℕ) := by nlinarith
    have h6NLeR : 6 * (N : ℝ) ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((N : ℝ) - 2)]
    have huSqLe : u ^ (2 : ℕ) ≤ R ^ (2 : ℕ) / 2 := by
      have h1 : u ^ (2 : ℕ) ≤ 9 * (N : ℝ) ^ (2 : ℕ) := by
        have := abs_le.mp huAbs; nlinarith
      have h2 : 18 * (N : ℝ) ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by nlinarith [h6NLeR]
      linarith
    have hParaGe : (1 / 2 : ℝ) ≤ 1 - u ^ (2 : ℕ) / R ^ (2 : ℕ) := by
      have hDiv : u ^ (2 : ℕ) / R ^ (2 : ℕ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hRPos)]; linarith
      linarith
    have hKGe : (1 / 8 : ℝ) ≤ K u := by
      dsimp [K]
      calc
        (1 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
        _ ≤ (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (ψ u) ^ (2 : ℕ) :=
          mul_le_mul hParaGe hψSqGe (by norm_num) (by linarith)
    nlinarith [sq_nonneg ‖D u‖]
  have hStep1 : (∫ u in (-1 : ℝ)..(T + 1), ‖D u‖ ^ 2) ≤ 8 * ∫ u in (-R)..R, K u * ‖D u‖ ^ 2 := by
    have hSub : Set.Ioc (-1 : ℝ) (T + 1) ⊆ Set.Ioc (-R) R := fun u hu => by
      simp only [Set.mem_Ioc] at hu ⊢; exact ⟨by linarith, by linarith⟩
    calc
      (∫ u in (-1 : ℝ)..(T + 1), ‖D u‖ ^ 2)
        ≤ ∫ u in (-1 : ℝ)..(T + 1), 8 * (K u * ‖D u‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hD2Cont.intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul hKD2Cont).intervalIntegrable (μ := volume) _ _) hPointwiseMaj
      _ = 8 * ∫ u in Set.Ioc (-1 : ℝ) (T + 1), K u * ‖D u‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      _ ≤ 8 * ∫ u in Set.Ioc (-R) R, K u * ‖D u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact MeasureTheory.setIntegral_mono_set (hKD2Cont.integrableOn_Ioc)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
              mul_nonneg (hKNN_Ioc u hu) (sq_nonneg _))
            (Filter.Eventually.of_forall hSub)
      _ = 8 * ∫ u in (-R)..R, K u * ‖D u‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
  have hKEven : ∀ u : ℝ, K (-u) = K u := by
    intro u
    have hψEv : ψ (-u) = ψ u := by
      dsimp [ψ]; congr 1
      apply Finset.sum_congr rfl; intro j _; rw [mul_neg, Real.cos_neg]
    dsimp [K]; rw [neg_sq, hψEv]
  have hSymmInt :
      (∫ u in (-R)..R, K u * ‖D u‖ ^ 2) =
        ∑ n ∈ I, ∑ m ∈ I,
          (b n * star (b m)).re *
            ∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u) := by
    have hNegInt : (∫ u in (-R)..R, K u * ‖D (-u)‖ ^ 2) = ∫ u in (-R)..R, K u * ‖D u‖ ^ 2 := by
      have hCompNeg : (∫ u in (-R)..R, K (-u) * ‖D (-u)‖ ^ 2) =
          ∫ u in (-R)..(-(-R)), K u * ‖D u‖ ^ 2 :=
        intervalIntegral.integral_comp_neg (fun x => K x * ‖D x‖ ^ 2)
      simp only [hKEven, neg_neg] at hCompNeg
      exact hCompNeg
    have hHalfEq : (∫ u in (-R)..R, K u * ‖D u‖ ^ 2) =
        ∫ u in (-R)..R, K u * ((1 / 2 : ℝ) * (‖D u‖ ^ 2 + ‖D (-u)‖ ^ 2)) := by
      have hIntNeg : IntervalIntegrable (fun u : ℝ => K u * ‖D (-u)‖ ^ 2) volume (-R) R :=
        (hKCont.mul (hD2Cont.comp continuous_neg)).intervalIntegrable _ _
      have hSplit :
          (∫ u in (-R)..R, K u * ((1 / 2 : ℝ) * (‖D u‖ ^ 2 + ‖D (-u)‖ ^ 2))) =
            (1 / 2 : ℝ) * ((∫ u in (-R)..R, K u * ‖D u‖ ^ 2) +
              ∫ u in (-R)..R, K u * ‖D (-u)‖ ^ 2) := by
        have hFn : (fun u : ℝ => K u * ((1 / 2 : ℝ) * (‖D u‖ ^ 2 + ‖D (-u)‖ ^ 2))) =
            fun u : ℝ => (1 / 2 : ℝ) * (K u * ‖D u‖ ^ 2 + K u * ‖D (-u)‖ ^ 2) := by
          ext u; ring
        rw [hFn, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hKD2Cont.intervalIntegrable _ _) hIntNeg]
      rw [hSplit, hNegInt]
      ring
    rw [hHalfEq]
    have hExpandFn : (fun u : ℝ => K u * ((1 / 2 : ℝ) * (‖D u‖ ^ 2 + ‖D (-u)‖ ^ 2))) =
        fun u : ℝ => ∑ n ∈ I, ∑ m ∈ I,
          (b n * star (b m)).re * (K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u)) := by
      ext u
      rw [symmetric_norm_sq_dirichlet b u, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      ring
    rw [hExpandFn, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro n _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro m _
        rw [intervalIntegral.integral_const_mul]
      · intro m _
        exact (continuous_const.mul (hKCont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    · intro n _
      exact (continuous_finsetSum I fun m _ =>
        continuous_const.mul (hKCont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hOffDiagBound : ∀ ξ : ℝ, (1 : ℝ) / (2 * (N : ℝ)) ≤ |ξ| →
      |∫ u in (-R)..R, K u * Real.cos (ξ * u)| ≤ 8 / (N : ℝ) := by
    intro ξ hξ
    have hSingleOmega : ∀ Ω : ℝ, (1 : ℝ) / (4 * (N : ℝ)) ≤ |Ω| →
        |∫ u in (-R)..R, (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * Real.cos (Ω * u)| ≤ 8 / (N : ℝ) := by
      intro Ω hΩGe
      have hΩPos : 0 < |Ω| := lt_of_lt_of_le (by positivity) hΩGe
      have hΩNe : Ω ≠ 0 := abs_pos.mp hΩPos
      have hSqGe : (1 / (16 * (N : ℝ) ^ (2 : ℕ))) * R ≤ Ω ^ (2 : ℕ) * R := by
        have h1 : 1 / (16 * (N : ℝ) ^ (2 : ℕ)) ≤ |Ω| ^ (2 : ℕ) := by
          have hp := pow_le_pow_left₀ (by positivity) hΩGe 2
          have hEq : ((1 : ℝ) / (4 * (N : ℝ))) ^ (2 : ℕ) = 1 / (16 * (N : ℝ) ^ (2 : ℕ)) := by ring
          rwa [hEq] at hp
        rw [sq_abs] at h1
        exact mul_le_mul_of_nonneg_right h1 hRPos.le
      have hDen1GeN : (N : ℝ) ≤ Ω ^ (2 : ℕ) * R := by
        have hEq : (1 / (16 * (N : ℝ) ^ (2 : ℕ))) * R = (N : ℝ) := by
          dsimp [R]; field_simp [hNNe]
        linarith
      have hCubeGe : (1 / (64 * (N : ℝ) ^ (3 : ℕ))) * R ^ (2 : ℕ) ≤ |Ω| ^ (3 : ℕ) * R ^ (2 : ℕ) := by
        have h1 : 1 / (64 * (N : ℝ) ^ (3 : ℕ)) ≤ |Ω| ^ (3 : ℕ) := by
          have hp := pow_le_pow_left₀ (by positivity) hΩGe 3
          have hEq : ((1 : ℝ) / (4 * (N : ℝ))) ^ (3 : ℕ) = 1 / (64 * (N : ℝ) ^ (3 : ℕ)) := by ring
          rwa [hEq] at hp
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
      have hDen2GeN : (N : ℝ) ≤ |Ω| ^ (3 : ℕ) * R ^ (2 : ℕ) := by
        have hEq : (1 / (64 * (N : ℝ) ^ (3 : ℕ))) * R ^ (2 : ℕ) = 4 * (N : ℝ) ^ (3 : ℕ) := by
          dsimp [R]; field_simp [hNNe]; ring
        have hN3GeN : (N : ℝ) ≤ 4 * (N : ℝ) ^ (3 : ℕ) := by
          nlinarith [sq_nonneg ((N : ℝ) - 1)]
        linarith
      calc
        |∫ u in (-R)..R, (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * Real.cos (Ω * u)|
          ≤ 4 / (Ω ^ (2 : ℕ) * R) + 4 / (|Ω| ^ (3 : ℕ) * R ^ (2 : ℕ)) :=
            hParaCos R Ω hRPos hΩNe
        _ ≤ 4 / (N : ℝ) + 4 / (N : ℝ) :=
            add_le_add (div_le_div_of_nonneg_left (by norm_num) hNPos hDen1GeN)
              (div_le_div_of_nonneg_left (by norm_num) hNPos hDen2GeN)
        _ = 8 / (N : ℝ) := by ring
    let ω : ℕ → ℝ := fun j => ((2 * j + 1 : ℕ) : ℝ) * η
    have hωBound : ∀ j ∈ Finset.range J, 0 ≤ ω j ∧ ω j ≤ 1 / (8 * (N : ℝ)) := by
      intro j hj
      have hjLt : j < J := Finset.mem_range.mp hj
      have hOddLe : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by
        have : 2 * j + 1 ≤ 2 * J := by omega
        exact_mod_cast this
      refine ⟨by dsimp [ω]; positivity, ?_⟩
      calc
        ω j ≤ (2 * (J : ℝ)) * η := mul_le_mul_of_nonneg_right hOddLe hηPos.le
        _ = 1 / (8 * (N : ℝ)) := by rw [hJR]; dsimp [η]; field_simp [hNNe]; ring
    have hPairBound : ∀ j₁ ∈ Finset.range J, ∀ j₂ ∈ Finset.range J,
        |∫ u in (-R)..R,
          (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) *
            (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u))| ≤ 8 / (N : ℝ) := by
      intro j₁ hj₁ j₂ hj₂
      have hb₁ := hωBound j₁ hj₁
      have hb₂ := hωBound j₂ hj₂
      have hGap4 : ∀ s₁ s₂ : ℝ, |s₁| ≤ 1 / (8 * (N : ℝ)) → |s₂| ≤ 1 / (8 * (N : ℝ)) →
          (1 : ℝ) / (4 * (N : ℝ)) ≤ |ξ + s₁ + s₂| := by
        intro s₁ s₂ hs₁ hs₂
        have h1 := abs_le.mp hs₁
        have h2 := abs_le.mp hs₂
        have hf1 : (1 : ℝ) / (2 * (N : ℝ)) = 4 * (1 / (8 * (N : ℝ))) := by ring
        have hf2 : (1 : ℝ) / (4 * (N : ℝ)) = 2 * (1 / (8 * (N : ℝ))) := by ring
        rcases le_total 0 ξ with hξ0 | hξNeg
        · have hξ' : 4 * (1 / (8 * (N : ℝ))) ≤ ξ := by rwa [abs_of_nonneg hξ0, hf1] at hξ
          have hPos : 0 ≤ ξ + s₁ + s₂ := by linarith
          rw [abs_of_nonneg hPos, hf2]; linarith
        · have hξ' : 4 * (1 / (8 * (N : ℝ))) ≤ -ξ := by rwa [abs_of_nonpos hξNeg, hf1] at hξ
          have hNeg : ξ + s₁ + s₂ ≤ 0 := by linarith
          rw [abs_of_nonpos hNeg, hf2]; linarith
      let p : ℝ → ℝ := fun u => 1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)
      have hpCont : Continuous p := continuous_const.sub ((continuous_pow 2).div_const _)
      have hIntC : ∀ Ω : ℝ, IntervalIntegrable (fun u : ℝ => p u * Real.cos (Ω * u)) volume (-R) R :=
        fun Ω => (hpCont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hExpand4 :
          (∫ u in (-R)..R, p u * (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u))) =
            (1 / 4 : ℝ) * (
              (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u)) +
              (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)) +
              (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ + ω j₂) * u)) +
              (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ - ω j₂) * u))) := by
        have hFn : (fun u : ℝ => p u * (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u))) =
            fun u : ℝ => (1 / 4 : ℝ) * (
              (p u * Real.cos ((ξ + ω j₁ + ω j₂) * u) + p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)) +
              (p u * Real.cos ((ξ - ω j₁ + ω j₂) * u) + p u * Real.cos ((ξ - ω j₁ - ω j₂) * u))) := by
          ext u
          rw [three_cos_product_to_sum (ω j₁ * u) (ω j₂ * u) (ξ * u)]
          have e1 : ξ * u + ω j₁ * u + ω j₂ * u = (ξ + ω j₁ + ω j₂) * u := by ring
          have e2 : ξ * u + ω j₁ * u - ω j₂ * u = (ξ + ω j₁ - ω j₂) * u := by ring
          have e3 : ξ * u - ω j₁ * u + ω j₂ * u = (ξ - ω j₁ + ω j₂) * u := by ring
          have e4 : ξ * u - ω j₁ * u - ω j₂ * u = (ξ - ω j₁ - ω j₂) * u := by ring
          rw [e1, e2, e3, e4]
          ring
        rw [hFn, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((hIntC _).add (hIntC _)) ((hIntC _).add (hIntC _)),
          intervalIntegral.integral_add (hIntC _) (hIntC _),
          intervalIntegral.integral_add (hIntC _) (hIntC _)]
        ring
      change |∫ u in (-R)..R, p u * (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u))| ≤
        8 / (N : ℝ)
      rw [hExpand4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hAbsω1 : |ω j₁| ≤ 1 / (8 * (N : ℝ)) := by rw [abs_of_nonneg hb₁.1]; exact hb₁.2
      have hAbsω2 : |ω j₂| ≤ 1 / (8 * (N : ℝ)) := by rw [abs_of_nonneg hb₂.1]; exact hb₂.2
      have b1 := hSingleOmega (ξ + ω j₁ + ω j₂) (hGap4 (ω j₁) (ω j₂) hAbsω1 hAbsω2)
      have b2 := hSingleOmega (ξ + ω j₁ - ω j₂) (by
        simpa [sub_eq_add_neg] using hGap4 (ω j₁) (-ω j₂) hAbsω1 (by rwa [abs_neg]))
      have b3 := hSingleOmega (ξ - ω j₁ + ω j₂) (by
        simpa [sub_eq_add_neg] using hGap4 (-ω j₁) (ω j₂) (by rwa [abs_neg]) hAbsω2)
      have b4 := hSingleOmega (ξ - ω j₁ - ω j₂) (by
        simpa [sub_eq_add_neg] using hGap4 (-ω j₁) (-ω j₂) (by rwa [abs_neg]) (by rwa [abs_neg]))
      have hTri :
          |(∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ + ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ - ω j₂) * u))| ≤
          |∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u)| +
          |∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)| +
          |∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ + ω j₂) * u)| +
          |∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ - ω j₂) * u)| := by
        have t1 := abs_add_le
          ((∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ + ω j₂) * u)))
          (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ - ω j₂) * u))
        have t2 := abs_add_le
          ((∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u)) +
            (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u)))
          (∫ u in (-R)..R, p u * Real.cos ((ξ - ω j₁ + ω j₂) * u))
        have t3 := abs_add_le
          (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ + ω j₂) * u))
          (∫ u in (-R)..R, p u * Real.cos ((ξ + ω j₁ - ω j₂) * u))
        linarith
      linarith
    have hKExpand :
        (∫ u in (-R)..R, K u * Real.cos (ξ * u)) =
          (1 / (J : ℝ) ^ (2 : ℕ)) * ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
            ∫ u in (-R)..R, (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) *
              (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u)) := by
      have hFn : (fun u : ℝ => K u * Real.cos (ξ * u)) =
          fun u : ℝ => (1 / (J : ℝ) ^ (2 : ℕ)) * ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
            (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) *
              (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u)) := by
        ext u
        dsimp [K, ψ, ω]
        have hSqSum : (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) ^ (2 : ℕ) =
            ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
              Real.cos (((2 * j₁ + 1 : ℕ) : ℝ) * η * u) *
                Real.cos (((2 * j₂ + 1 : ℕ) : ℝ) * η * u) := by
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j₁ _; rw [Finset.mul_sum]
        have h1 : ((1 / (J : ℝ)) * ∑ j ∈ Finset.range J,
            Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) ^ (2 : ℕ) =
            (1 / (J : ℝ) ^ (2 : ℕ)) * (∑ j ∈ Finset.range J,
              Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) ^ (2 : ℕ) := by ring
        rw [h1, hSqSum]
        have hRearr :
            (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) *
                ((1 / (J : ℝ) ^ (2 : ℕ)) * ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
                  Real.cos (((2 * j₁ + 1 : ℕ) : ℝ) * η * u) *
                    Real.cos (((2 * j₂ + 1 : ℕ) : ℝ) * η * u)) * Real.cos (ξ * u) =
              (1 / (J : ℝ) ^ (2 : ℕ)) * (((1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * Real.cos (ξ * u)) *
                ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J,
                  Real.cos (((2 * j₁ + 1 : ℕ) : ℝ) * η * u) *
                    Real.cos (((2 * j₂ + 1 : ℕ) : ℝ) * η * u)) := by ring
        rw [hRearr]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j₂ _
        ring
      rw [hFn, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        apply Finset.sum_congr rfl; intro j₁ _
        rw [intervalIntegral.integral_finsetSum]
        intro j₂ _
        exact ((continuous_const.sub ((continuous_pow 2).div_const _)).mul
          (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      · intro j₁ _
        exact (continuous_finsetSum (Finset.range J) fun j₂ _ =>
          (continuous_const.sub ((continuous_pow 2).div_const _)).mul
            (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [hKExpand, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (J : ℝ) ^ (2 : ℕ))]
    let E : ℕ → ℕ → ℝ := fun j₁ j₂ =>
      ∫ u in (-R)..R, (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) *
        (Real.cos (ω j₁ * u) * Real.cos (ω j₂ * u) * Real.cos (ξ * u))
    change (1 / (J : ℝ) ^ (2 : ℕ)) * |∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, E j₁ j₂| ≤
      8 / (N : ℝ)
    have hDblSumLe :
        |∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, E j₁ j₂| ≤
        (J : ℝ) ^ (2 : ℕ) * (8 / (N : ℝ)) := by
      calc
        |∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, E j₁ j₂|
          ≤ ∑ j₁ ∈ Finset.range J, |∑ j₂ ∈ Finset.range J, E j₁ j₂| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, |E j₁ j₂| :=
            Finset.sum_le_sum fun j₁ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j₁ ∈ Finset.range J, ∑ _j₂ ∈ Finset.range J, (8 / (N : ℝ)) :=
            Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
              hPairBound j₁ hj₁ j₂ hj₂
        _ = (J : ℝ) ^ (2 : ℕ) * (8 / (N : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    calc
      (1 / (J : ℝ) ^ (2 : ℕ)) * |∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, E j₁ j₂|
        ≤ (1 / (J : ℝ) ^ (2 : ℕ)) * ((J : ℝ) ^ (2 : ℕ) * (8 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hDblSumLe (by positivity)
      _ = 8 / (N : ℝ) := by field_simp [hJNe]
  have hPairMaj : ∀ n ∈ I, ∀ m ∈ I,
      (b n * star (b m)).re *
          (∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u)) ≤
        (if m = n then (64 * (N : ℝ)) * ‖b n‖ ^ 2 else 0) +
          (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2) := by
    intro n hn m hm
    by_cases hmn : m = n
    · rw [hmn]
      simp only [ite_true]
      have hnPos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
        exact_mod_cast this
      have hLog1 : Real.log ((n : ℝ) / (n : ℝ)) = 0 := by
        rw [div_self hnPos.ne', Real.log_one]
      have hReDiag : (b n * star (b n)).re = ‖b n‖ ^ 2 := by
        rw [Complex.sq_norm]
        have hc : b n * star (b n) = ((Complex.normSq (b n) : ℝ) : ℂ) := Complex.mul_conj (b n)
        rw [hc, Complex.ofReal_re]
      rw [hLog1, hReDiag]
      simp only [zero_mul, Real.cos_zero, mul_one]
      have h1 : ‖b n‖ ^ 2 * (∫ u in (-R)..R, K u) ≤ ‖b n‖ ^ 2 * (64 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hKDiag (sq_nonneg _)
      have hExtra : 0 ≤ (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b n‖ ^ 2) := by positivity
      linarith
    · simp only [hmn, ite_false, zero_add]
      have hGap := hLogGap N n m hN1 hn hm (Ne.symm hmn)
      have hIntAbs := hOffDiagBound (Real.log ((n : ℝ) / (m : ℝ))) hGap
      have hReAbs : |(b n * star (b m)).re| ≤ (1 / 2 : ℝ) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2) := by
        have h1 : |(b n * star (b m)).re| ≤ ‖b n * star (b m)‖ := Complex.abs_re_le_norm _
        rw [norm_mul, norm_star] at h1
        have hSq : 0 ≤ (‖b n‖ - ‖b m‖) ^ 2 := sq_nonneg _
        linarith
      calc
        (b n * star (b m)).re * (∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u))
          ≤ |(b n * star (b m)).re *
              (∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u))| :=
            le_abs_self _
        _ = |(b n * star (b m)).re| *
              |∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u)| :=
            abs_mul _ _
        _ ≤ ((1 / 2 : ℝ) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2)) * (8 / (N : ℝ)) :=
            mul_le_mul hReAbs hIntAbs (abs_nonneg _) (by positivity)
        _ = (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2) := by ring
  have hCardI : (I.card : ℝ) = (N : ℝ) := by
    have hNat : I.card = 2 * N - N := Nat.card_Ioc N (2 * N)
    have hSub : 2 * N - N = N := by omega
    rw [hNat, hSub]
  have hSumMaj :
      (∫ u in (-R)..R, K u * ‖D u‖ ^ 2) ≤ (72 * (N : ℝ)) * ∑ n ∈ I, ‖b n‖ ^ 2 := by
    rw [hSymmInt]
    calc
      (∑ n ∈ I, ∑ m ∈ I,
          (b n * star (b m)).re *
            ∫ u in (-R)..R, K u * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * u))
        ≤ ∑ n ∈ I, ∑ m ∈ I,
            ((if m = n then (64 * (N : ℝ)) * ‖b n‖ ^ 2 else 0) +
              (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2)) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hPairMaj n hn m hm
      _ = (∑ n ∈ I, ∑ m ∈ I, if m = n then (64 * (N : ℝ)) * ‖b n‖ ^ 2 else 0) +
          ∑ n ∈ I, ∑ m ∈ I, (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (64 * (N : ℝ)) * (∑ n ∈ I, ‖b n‖ ^ 2) + 8 * (∑ n ∈ I, ‖b n‖ ^ 2) := by
          congr 1
          · trans ∑ n ∈ I, (64 * (N : ℝ)) * ‖b n‖ ^ 2
            · apply Finset.sum_congr rfl
              intro n hn
              rw [Finset.sum_ite_eq' I n]
              simp [hn]
            · rw [← Finset.mul_sum]
          · have hSplitOff :
                (∑ n ∈ I, ∑ m ∈ I, (4 / (N : ℝ)) * (‖b n‖ ^ 2 + ‖b m‖ ^ 2)) =
                  (4 / (N : ℝ)) * ((∑ n ∈ I, ∑ _m ∈ I, ‖b n‖ ^ 2) +
                    (∑ _n ∈ I, ∑ m ∈ I, ‖b m‖ ^ 2)) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro n _
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro m _
              ring
            rw [hSplitOff]
            have hA : (∑ n ∈ I, ∑ _m ∈ I, ‖b n‖ ^ 2) = (N : ℝ) * ∑ n ∈ I, ‖b n‖ ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul, hCardI, ← Finset.mul_sum]
            have hB : (∑ _n ∈ I, ∑ m ∈ I, ‖b m‖ ^ 2) = (N : ℝ) * ∑ n ∈ I, ‖b n‖ ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, hCardI]
            rw [hA, hB]
            field_simp [hNNe]
            ring
      _ ≤ (64 * (N : ℝ)) * (∑ n ∈ I, ‖b n‖ ^ 2) +
          (8 * (N : ℝ)) * (∑ n ∈ I, ‖b n‖ ^ 2) := by
          have hSumNN : 0 ≤ ∑ n ∈ I, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h8Le8N : (8 : ℝ) ≤ 8 * (N : ℝ) := by linarith
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h8Le8N hSumNN)
      _ = (72 * (N : ℝ)) * ∑ n ∈ I, ‖b n‖ ^ 2 := by ring
  calc
    (∫ u in (-1 : ℝ)..(T + 1), ‖D u‖ ^ 2)
      ≤ 8 * ∫ u in (-R)..R, K u * ‖D u‖ ^ 2 := hStep1
    _ ≤ 8 * ((72 * (N : ℝ)) * ∑ n ∈ I, ‖b n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hSumMaj (by norm_num)
    _ = (576 * (N : ℝ)) * ∑ n ∈ I, ‖b n‖ ^ 2 := by ring
