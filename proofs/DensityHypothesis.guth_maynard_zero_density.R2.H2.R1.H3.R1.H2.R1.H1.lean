import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H1`

Proves Guth–Maynard Lemma 4.1 (`arXiv:2405.20552`, Section 4) together with exact diagonal
subtraction on the `|W| × |W|` phase Gram matrix:
1. Aligning unit phases `c(t) = star(D(t)) / ‖D(t)‖` and normalizing `u(t) = c(t) / √|W|`
   gives `∑_{t ∈ W} ‖u(t)‖² = 1` and `|W| * V² / N ≤ ∑_{N < n ≤ 2N} ‖∑_{t ∈ W} u(t) n^{it}‖²`
   by Cauchy–Schwarz over `Ioc N (2 * N)`.
2. Expanding `‖∑_{t ∈ W} u(t) n^{it}‖²` into pairs `(t₁, t₂) ∈ W × W` isolates the exact
   diagonal sum `∑_{t ∈ W} ‖u(t)‖² * N = N`, yielding
   `|W| * V² / (2 * N) ≤ ‖⟨u, H u⟩‖` whenever `2 * N² < |W| * V²`.
-/

open Complex Finset
open scoped BigOperators

private lemma sum_sq_le_card_mul_sum_sq_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  have hOne : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  have hF : ∑ i ∈ s, f i * 1 = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_one]
  rw [hF, hOne, mul_comm] at hCS
  exact hCS

private lemma star_nat_cpow_mul_nat_cpow (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro N V b W hN hV hCard hb hLarge
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmPos : 0 < (W.card : ℝ) := by
    by_contra hmLe
    push Not at hmLe
    have hmZero : (W.card : ℝ) = 0 := le_antisymm hmLe (Nat.cast_nonneg _)
    rw [hmZero, zero_mul] at hCard
    linarith [pow_pos hNR 2]
  let m : ℝ := (W.card : ℝ)
  let s : ℝ := Real.sqrt m
  have hsPos : 0 < s := Real.sqrt_pos.mpr hmPos
  have hsSq : s ^ 2 = m := Real.sq_sqrt hmPos.le
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  have hICard : I.card = N := by
    dsimp [I]
    rw [Nat.card_Ioc]
    omega
  let D : ℝ → ℂ := fun t => ∑ n ∈ I, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let c : ℝ → ℂ := fun t => if t ∈ W then star (D t) / ((‖D t‖ : ℝ) : ℂ) else 0
  let u : ℝ → ℂ := fun t => c t / (s : ℂ)
  have hcNorm : ∀ t ∈ W, ‖c t‖ = 1 := by
    intro t ht
    have hDtPos : 0 < ‖D t‖ := lt_of_lt_of_le hV (hLarge t ht)
    simp only [c, ht, ↓reduceIte, norm_div, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hDtPos]
    exact div_self hDtPos.ne'
  have huNormSq : ∑ t ∈ W, ‖u t‖ ^ 2 = 1 := by
    have hTerm : ∀ t ∈ W, ‖u t‖ ^ 2 = 1 / m := by
      intro t ht
      simp only [u, norm_div, hcNorm t ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsPos]
      rw [div_pow, one_pow, hsSq]
    calc
      ∑ t ∈ W, ‖u t‖ ^ 2 = ∑ _t ∈ W, (1 / m) := Finset.sum_congr rfl hTerm
      _ = m * (1 / m) := by dsimp [m]; rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_one_div_cancel hmPos.ne'
  have hcMulD : ∀ t ∈ W, c t * D t = ((‖D t‖ : ℝ) : ℂ) := by
    intro t ht
    have hDtPos : 0 < ‖D t‖ := lt_of_lt_of_le hV (hLarge t ht)
    have hDtC : ((‖D t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hDtPos.ne'
    simp only [c, ht, ↓reduceIte]
    have hStarMul : star (D t) * D t = ((‖D t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [div_mul_eq_mul_div, hStarMul, ← Complex.ofReal_div]
    congr 1
    field_simp [hDtPos.ne']
  have hPairLower : m * V ≤
      s * ∑ n ∈ I, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ := by
    have hSumD : m * V ≤ ∑ t ∈ W, ‖D t‖ := by
      calc
        m * V = ∑ _t ∈ W, V := by dsimp [m]; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ W, ‖D t‖ := Finset.sum_le_sum (fun t ht => hLarge t ht)
    have hSwap : ∑ t ∈ W, c t * D t =
        (s : ℂ) * ∑ n ∈ I, b n * ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
      have hcu : ∀ t ∈ W, c t = (s : ℂ) * u t := by
        intro t _ht
        dsimp [u]
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hsPos.ne'
        field_simp [hsC]
      calc
        ∑ t ∈ W, c t * D t =
            ∑ t ∈ W, ∑ n ∈ I, (s : ℂ) * u t * (b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) := by
          apply Finset.sum_congr rfl
          intro t ht
          dsimp [D]
          rw [hcu t ht, Finset.mul_sum]
        _ = ∑ n ∈ I, ∑ t ∈ W, (s : ℂ) * (b n * (u t * (n : ℂ) ^ ((t : ℂ) * Complex.I))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _hn
          apply Finset.sum_congr rfl
          intro t _ht
          ring
        _ = (s : ℂ) * ∑ n ∈ I, b n * ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _hn
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hSumNorm : ∑ t ∈ W, ‖D t‖ = ‖∑ t ∈ W, c t * D t‖ := by
      have hEqC : ∑ t ∈ W, c t * D t = ((∑ t ∈ W, ‖D t‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl hcMulD
      rw [hEqC, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun t _ => norm_nonneg (D t)))]
    calc
      m * V ≤ ∑ t ∈ W, ‖D t‖ := hSumD
      _ = ‖∑ t ∈ W, c t * D t‖ := hSumNorm
      _ = s * ‖∑ n ∈ I, b n * ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ := by
        rw [hSwap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsPos]
      _ ≤ s * ∑ n ∈ I, ‖b n * ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hsPos.le
      _ ≤ s * ∑ n ∈ I, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ := by
        apply mul_le_mul_of_nonneg_left _ hsPos.le
        apply Finset.sum_le_sum
        intro n _hn
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb n)
  let E : ℝ := ∑ n ∈ I, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
  have hELower : m * V ^ 2 / (N : ℝ) ≤ E := by
    have hSq : (m * V) ^ 2 ≤
        (s * ∑ n ∈ I, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hPairLower 2
    have hCS := sum_sq_le_card_mul_sum_sq_fin I
      (fun n => ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖)
    rw [hICard] at hCS
    have hComb : m ^ 2 * V ^ 2 ≤ m * ((N : ℝ) * E) := by
      calc
        m ^ 2 * V ^ 2 = (m * V) ^ 2 := by ring
        _ ≤ s ^ 2 * (∑ n ∈ I, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) ^ 2 := by
          nlinarith [hSq]
        _ ≤ m * ((N : ℝ) * E) := by
          rw [← hsSq]
          exact mul_le_mul_of_nonneg_left hCS (sq_nonneg s)
    have hmCancel : m * V ^ 2 ≤ (N : ℝ) * E := by
      nlinarith [hmPos, hComb]
    rw [div_le_iff₀ hNR]
    linarith
  let Q : ℂ := ∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then (0 : ℂ) else
    star (u t₁) * u t₂ * ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  have hExpand : (E : ℂ) = (N : ℂ) + Q := by
    have hPoint : ∀ n ∈ I,
        ((‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ *
            (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
      intro n hn
      have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t₁ _ht₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _ht₂
      rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ hnPos]
      ring
    calc
      (E : ℂ) = ∑ n ∈ I, ((‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [E]; push_cast; rfl
      _ = ∑ n ∈ I, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ *
            (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := Finset.sum_congr rfl hPoint
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ *
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₁ _ht₁
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₂ _ht₂
        rw [← Finset.mul_sum]
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
            ((if t₁ = t₂ then star (u t₁) * u t₂ *
                ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
              (if t₁ = t₂ then 0 else star (u t₁) * u t₂ *
                ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
        apply Finset.sum_congr rfl
        intro t₁ _ht₁
        apply Finset.sum_congr rfl
        intro t₂ _ht₂
        by_cases hEq : t₁ = t₂ <;> simp [hEq]
      _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (u t₁) * u t₂ *
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) + Q := by
        simp only [Finset.sum_add_distrib, Q]
      _ = (N : ℂ) + Q := by
        congr 1
        have hDiagCollapse :
            (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (u t₁) * u t₂ *
                ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
              ∑ t₁ ∈ W, ((‖u t₁‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) := by
          apply Finset.sum_congr rfl
          intro t₁ ht₁
          rw [Finset.sum_ite_eq W t₁, if_pos ht₁]
          simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
          have hSumOne : (∑ _n ∈ I, (1 : ℂ)) = (N : ℂ) := by
            rw [Finset.sum_const, hICard, nsmul_eq_mul, mul_one]
          have hStarU : star (u t₁) * u t₁ = ((‖u t₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          rw [hSumOne, hStarU]
        rw [hDiagCollapse, ← Finset.sum_mul, ← Complex.ofReal_sum, huNormSq]
        simp
  have hQNorm : m * V ^ 2 / (2 * (N : ℝ)) ≤ ‖Q‖ := by
    have hQEq : Q = ((E - (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination -hExpand
    rw [hQEq, Complex.norm_real, Real.norm_eq_abs]
    have hHalf : (N : ℝ) < m * V ^ 2 / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hCard]
    have hDiff : m * V ^ 2 / (2 * (N : ℝ)) ≤ E - (N : ℝ) := by
      have hSplit : m * V ^ 2 / (N : ℝ) =
          m * V ^ 2 / (2 * (N : ℝ)) + m * V ^ 2 / (2 * (N : ℝ)) := by ring
      linarith [hELower, hHalf, hSplit]
    exact hDiff.trans (le_abs_self _)
  exact ⟨u, huNormSq, hELower, hQNorm⟩
