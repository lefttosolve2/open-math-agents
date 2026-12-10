import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of 1-Separated Pigeonhole Packing (`|W'| ≤ 5 D`) & Ultra-Long/Sparse Horizon Closure (`T ≥ |W| · N^(8/5)` and `D ≥ |W'| · N^(8/5)`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Finset
open scoped BigOperators

private lemma norm_nat_cpow_mul_I {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ‖(n : ℂ) ^ ((θ : ℂ) * Complex.I)‖ = 1 := by
  have hnPos : 0 < n := by omega
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
  rw [Complex.cpow_def_of_ne_zero hnNe, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnPosR.le]
  have hEq : (((Real.log (n : ℝ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      (((Real.log (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hEq, Complex.norm_exp_ofReal_mul_I]

private lemma prove_pigeonhole_five_D (D : ℝ) (W' : Finset ℝ) (hD1 : 1 ≤ D)
    (hSep : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y)
    (hIn4D : ∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) :
    (W'.card : ℝ) ≤ 5 * D := by
  let f : ℝ → ℕ := fun x => Nat.floor x
  have hInj : Set.InjOn f W' := by
    intro x hx y hy hflEq
    by_contra hxy
    have hDist := hSep x hx y hy hxy
    rw [Real.dist_eq] at hDist
    have hx0 := (hIn4D x hx).1
    have hy0 := (hIn4D y hy).1
    have hxLo : (f x : ℝ) ≤ x := Nat.floor_le hx0
    have hxHi : x < (f x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hyLo : (f y : ℝ) ≤ y := Nat.floor_le hy0
    have hyHi : y < (f y : ℝ) + 1 := Nat.lt_floor_add_one y
    have hEqR : (f x : ℝ) = (f y : ℝ) := by exact_mod_cast hflEq
    have hAbsLt : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let M : ℕ := Nat.floor (4 * D) + 1
  have hSub : W'.image f ⊆ Finset.range M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    rw [Finset.mem_range]
    have hle : Nat.floor x ≤ Nat.floor (4 * D) := Nat.floor_mono (hIn4D x hx).2
    dsimp [f, M]
    omega
  have hCardNat : W'.card ≤ (Finset.range M).card := by
    rw [← Finset.card_image_of_injOn hInj]
    exact Finset.card_le_card hSub
  rw [Finset.card_range] at hCardNat
  have hCardR : (W'.card : ℝ) ≤ (Nat.floor (4 * D) : ℝ) + 1 := by
    dsimp [M] at hCardNat
    exact_mod_cast hCardNat
  have hFlLe : (Nat.floor (4 * D) : ℝ) ≤ 4 * D := Nat.floor_le (by positivity)
  linarith

private lemma sparse_horizon_rpow_bound {N : ℕ} {C_card S_scale : ℝ}
    (hN1 : 1 ≤ N) (hCNN : 0 ≤ C_card) (hSNN : 0 ≤ S_scale)
    (hSparse : C_card * (N : ℝ) ^ (8 / 5 : ℝ) ≤ S_scale) :
    (N : ℝ) * C_card ≤ Real.sqrt C_card * Real.sqrt S_scale * (N : ℝ) ^ (1 / 5 : ℝ) := by
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hRHS_nn : 0 ≤ Real.sqrt C_card * Real.sqrt S_scale * (N : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have hLHS_nn : 0 ≤ (N : ℝ) * C_card := by positivity
  have hSqLe : ((N : ℝ) * C_card) ^ (2 : ℕ) ≤
      (Real.sqrt C_card * Real.sqrt S_scale * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := by
    have hRpowSq : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 5 : ℝ)) 2, ← Real.rpow_mul hNPos.le]
      congr 1
      ring
    have hRpowAdd : (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add hNPos, show (8 / 5 : ℝ) + 2 / 5 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    calc ((N : ℝ) * C_card) ^ (2 : ℕ)
        = C_card * (C_card * ((N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ))) := by
          rw [hRpowAdd]; ring
      _ = C_card * ((C_card * (N : ℝ) ^ (8 / 5 : ℝ)) * (N : ℝ) ^ (2 / 5 : ℝ)) := by ring
      _ ≤ C_card * (S_scale * (N : ℝ) ^ (2 / 5 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hCNN
          exact mul_le_mul_of_nonneg_right hSparse (by positivity)
      _ = (Real.sqrt C_card) ^ (2 : ℕ) * (Real.sqrt S_scale) ^ (2 : ℕ) *
            ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := by
          rw [Real.sq_sqrt hCNN, Real.sq_sqrt hSNN, hRpowSq]
          ring
      _ = (Real.sqrt C_card * Real.sqrt S_scale * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := by ring
  nlinarith

private lemma prove_dyad_sparse (N : ℕ) (T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ)
    (hN2 : 2 ≤ N) (hT1 : 1 ≤ T)
    (huUnit : ∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1)
    (hTriv : W.card ≤ 1 ∨ (W.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ T) :
    (∑ n ∈ Finset.Ioc N (2 * N),
      ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
      (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) := by
  have hEachN : ∀ n ∈ Finset.Ioc N (2 * N),
      ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ) ≤ (W.card : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      simp only [Finset.mem_Ioc] at hn
      omega
    have hTri : ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ ∑ t ∈ W, ‖u t‖ * 1 := by
      calc ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖
          ≤ ∑ t ∈ W, ‖u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ t ∈ W, ‖u t‖ * 1 := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [norm_mul, norm_nat_cpow_mul_I hn1 t]
    have hSqTri : ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ) ≤
        (∑ t ∈ W, ‖u t‖ * 1) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W (fun t => ‖u t‖) (fun _ => (1 : ℝ))
    rw [huUnit, one_mul] at hCS
    have hOnes : (∑ _t ∈ W, (1 : ℝ) ^ (2 : ℕ)) = (W.card : ℝ) := by simp
    rw [hOnes] at hCS
    exact hSqTri.trans hCS
  have hCardIoc : (Finset.Ioc N (2 * N)).card = N := by
    rw [Nat.card_Ioc]
    omega
  have hSumLe : (∑ n ∈ Finset.Ioc N (2 * N),
      ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
      (N : ℝ) * (W.card : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (W.card : ℝ) := Finset.sum_le_sum hEachN
      _ = ((Finset.Ioc N (2 * N)).card : ℝ) * (W.card : ℝ) := by simp
      _ = (N : ℝ) * (W.card : ℝ) := by rw [hCardIoc]
  have hTerm2NN : 0 ≤ Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
  have hTerm3NN : 0 ≤ Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) := by positivity
  rcases hTriv with hCard1 | hSparse
  · have hCardR : (W.card : ℝ) ≤ 1 := by exact_mod_cast hCard1
    have hNWLeN : (N : ℝ) * (W.card : ℝ) ≤ (N : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    linarith
  · have hSparseBnd := sparse_horizon_rpow_bound (by omega : 1 ≤ N)
      (Nat.cast_nonneg _) (by positivity : 0 ≤ T) hSparse
    linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]

private lemma quartic_envelope_le_two {N n : ℕ} (hN2 : 2 ≤ N)
    (hn : n ∈ Finset.Ioc (N / 2) ((5 * N) / 2)) :
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    0 ≤ w ((n : ℝ) / (N : ℝ)) ∧ w ((n : ℝ) / (N : ℝ)) ≤ 2 := by
  intro w
  simp only [Finset.mem_Ioc] at hn
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLoNat : N ≤ 2 * n := by omega
  have hHiNat : 2 * n ≤ 5 * N := by omega
  have hLoR : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hLoNat
  have hHiR : 2 * (n : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hHiNat
  let x : ℝ := (n : ℝ) / (N : ℝ)
  have hxLo : 1 / 2 ≤ x := by
    dsimp [x]
    rw [div_le_div_iff₀ (by norm_num) hNPos]
    linarith
  have hxHi : x ≤ 5 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ hNPos (by norm_num)]
    linarith
  refine ⟨by dsimp [w]; positivity, ?_⟩
  have hProdLe1 : (x - 1 / 2) * (5 / 2 - x) ≤ 1 := by
    have hSq : 0 ≤ (x - 3 / 2) ^ (2 : ℕ) := sq_nonneg _
    nlinarith
  have hProdNN : 0 ≤ (x - 1 / 2) * (5 / 2 - x) := mul_nonneg (by linarith) (by linarith)
  have hSqLe1 : ((x - 1 / 2) * (5 / 2 - x)) ^ (2 : ℕ) ≤ 1 := by nlinarith
  calc w x = (16 / 9 : ℝ) * ((x - 1 / 2) * (5 / 2 - x)) ^ (2 : ℕ) := by dsimp [w]; ring
    _ ≤ (16 / 9 : ℝ) * 1 := mul_le_mul_of_nonneg_left hSqLe1 (by norm_num)
    _ ≤ 2 := by norm_num

private lemma prove_octave_sparse (N : ℕ) (D : ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ)
    (hN2 : 2 ≤ N) (hD1 : 1 ≤ D)
    (hu1 : ∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1)
    (hu2 : ∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1)
    (hTriv : W'.card ≤ 1 ∨ (W'.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ D) :
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
          ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
            ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        else 0)).re) ≤
      6 * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  intro w
  rcases hTriv with hCard1 | hSparse
  · have hZero :
        (∑ t₁ ∈ W', ∑ t₂ ∈ W',
          (star (u₁ t₁) * u₂ t₂ *
            (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
              ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
            else 0)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro t₁ ht₁
      apply Finset.sum_eq_zero
      intro t₂ ht₂
      have hEq : t₁ = t₂ := Finset.card_le_one.mp hCard1 t₁ ht₁ t₂ ht₂
      have hNot : ¬ (D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D) := by
        rw [hEq, sub_self]
        intro h
        linarith
      rw [if_neg hNot, mul_zero, Complex.zero_re]
    rw [hZero]
    positivity
  · have hKerLe : ∀ Δ : ℝ,
        ‖∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
          ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
          6 * (N : ℝ) := by
      intro Δ
      have hTermLe : ∀ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
          ‖((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤ 2 := by
        intro n hn
        have hn1 : 1 ≤ n := by
          simp only [Finset.mem_Ioc] at hn
          omega
        have hwBnd := quartic_envelope_le_two hN2 hn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwBnd.1,
          norm_nat_cpow_mul_I hn1 Δ, mul_one]
        exact hwBnd.2
      have hCardLe : (Finset.Ioc (N / 2) ((5 * N) / 2)).card ≤ 3 * N := by
        rw [Nat.card_Ioc]
        omega
      have hCardR : ((Finset.Ioc (N / 2) ((5 * N) / 2)).card : ℝ) ≤ 3 * (N : ℝ) := by
        exact_mod_cast hCardLe
      calc ‖∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
              ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖
          ≤ ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
              ‖((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc (N / 2) ((5 * N) / 2), (2 : ℝ) := Finset.sum_le_sum hTermLe
        _ = ((Finset.Ioc (N / 2) ((5 * N) / 2)).card : ℝ) * 2 := by simp
        _ ≤ (3 * (N : ℝ)) * 2 := mul_le_mul_of_nonneg_right hCardR (by norm_num)
        _ = 6 * (N : ℝ) := by ring
    have hPointLe : ∀ t₁ ∈ W', ∀ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
            ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
              ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
          else 0)).re ≤
        6 * (N : ℝ) * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by
      intro t₁ _ t₂ _
      let z : ℂ := if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
        ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
          ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        else 0
      have hzNorm : ‖z‖ ≤ 6 * (N : ℝ) := by
        dsimp [z]
        split_ifs
        · exact hKerLe (t₂ - t₁)
        · rw [norm_zero]; positivity
      calc (star (u₁ t₁) * u₂ t₂ * z).re
          ≤ ‖star (u₁ t₁) * u₂ t₂ * z‖ := Complex.re_le_norm _
        _ = ‖u₁ t₁‖ * ‖u₂ t₂‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_star]
        _ ≤ ‖u₁ t₁‖ * ‖u₂ t₂‖ * (6 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hzNorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 6 * (N : ℝ) * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by ring
    have hL1_u1 : ∑ t ∈ W', ‖u₁ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₁ t‖) (fun _ => (1 : ℝ))
      have h1 : (∑ t ∈ W', ‖u₁ t‖ * 1) = ∑ t ∈ W', ‖u₁ t‖ := by simp
      have h2 : (∑ _t ∈ W', (1 : ℝ) ^ (2 : ℕ)) = (W'.card : ℝ) := by simp
      rw [h1, h2] at hCS
      have hSqLe : (∑ t ∈ W', ‖u₁ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu1)
      have hNN1 : 0 ≤ ∑ t ∈ W', ‖u₁ t‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hNN2 : 0 ≤ Real.sqrt (W'.card : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hL1_u2 : ∑ t ∈ W', ‖u₂ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₂ t‖) (fun _ => (1 : ℝ))
      have h1 : (∑ t ∈ W', ‖u₂ t‖ * 1) = ∑ t ∈ W', ‖u₂ t‖ := by simp
      have h2 : (∑ _t ∈ W', (1 : ℝ) ^ (2 : ℕ)) = (W'.card : ℝ) := by simp
      rw [h1, h2] at hCS
      have hSqLe : (∑ t ∈ W', ‖u₂ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu2)
      have hNN1 : 0 ≤ ∑ t ∈ W', ‖u₂ t‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hNN2 : 0 ≤ Real.sqrt (W'.card : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hProdL1 : (∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖) ≤ (W'.card : ℝ) := by
      have hMul := mul_le_mul hL1_u1 hL1_u2
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.sqrt_nonneg _)
      rwa [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hMul
    have hSumBnd :
        (∑ t₁ ∈ W', ∑ t₂ ∈ W',
          (star (u₁ t₁) * u₂ t₂ *
            (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
              ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
            else 0)).re) ≤ 6 * ((N : ℝ) * (W'.card : ℝ)) := by
      calc _ ≤ ∑ t₁ ∈ W', ∑ t₂ ∈ W', 6 * (N : ℝ) * ‖u₁ t₁‖ * ‖u₂ t₂‖ :=
            Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => hPointLe t₁ ht₁ t₂ ht₂))
        _ = 6 * (N : ℝ) * ((∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖)) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t₁ _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t₂ _ => ?_)
            ring
        _ ≤ 6 * (N : ℝ) * (W'.card : ℝ) :=
            mul_le_mul_of_nonneg_left hProdL1 (by positivity)
        _ = 6 * ((N : ℝ) * (W'.card : ℝ)) := by ring
    have hSparseBnd := sparse_horizon_rpow_bound (by omega : 1 ≤ N)
      (Nat.cast_nonneg _) (by positivity : 0 ≤ D) hSparse
    have hN_nn : 0 ≤ (N : ℝ) := by positivity
    have hT2_nn : 0 ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
    linarith

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨prove_pigeonhole_five_D, prove_dyad_sparse, prove_octave_sparse⟩
