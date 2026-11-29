import OMAStatements.S_oeis_a395838
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Proof of OEIS A395838

For every `n ≥ 2`, we construct the unique formal power series `F : PowerSeries ℤ` satisfying
`F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)` as the coefficientwise limit of the Picard iteration
`P 0 = 1`, `P (k + 1) = 1 + X * (P k) ^ 2 - X ^ n * (P k) ^ (2 * n)`.

To prove that `F` has a negative coefficient, we argue by contradiction via Pringsheim's theorem.
Assuming all coefficients `c m = coeff m F` are nonnegative:
1. Dropping the nonnegative subtracted term gives `c m ≤ catalan m ≤ 4 ^ m`, so the series
   `y(x) = ∑' m, c m * x ^ m` converges on `[0, 1 / 4)`.
2. For every `x ≥ 0` where the series converges, Cauchy products yield
   `y(x) = 1 + u - u ^ n` with `u = x * y(x) ^ 2`, which forces `1 + x ≤ y(x) ≤ 2` and hence
   `x ≤ 1`. Thus the convergence threshold `R = sSup S` lies in `[1 / 4, 1]`, and by monotone
   convergence `y(x)` converges at `R` to `y_R ∈ [1, 2]`.
3. Setting `u_R = R * y_R ^ 2`, the rational map `ψ(u) = u / (1 + u - u ^ n) ^ 2` is analytic at
   `u_R` with strictly positive derivative `(1 - u_R + (2 * n - 1) * u_R ^ n) / y_R ^ 3 > 0`.
   By the analytic inverse function theorem (`OpenPartialHomeomorph.hasFPowerSeriesAt_symm`),
   `y_ext(x) = 1 + ψ⁻¹(x) - ψ⁻¹(x) ^ n` is analytic at `R` and agrees with `y` on a left
   neighborhood `(R - ε, R]`.
4. Changing origin to `x₀ = R - δ / 2` gives a power series for `y` converging beyond `R` (at
   `x₀ + δ = R + δ / 2`). Nonnegativity of `c m` then forces `∑' m, c m * (R + δ / 2) ^ m` to
   converge, contradicting `R = sSup S`.
-/

namespace OMA.S_oeis_a395838_proof

open PowerSeries Filter Topology
open scoped NNReal ENNReal

section Existence

private lemma coeff_mul_congr {d : ℕ} {A A' B B' : PowerSeries ℤ}
    (hA : ∀ j ≤ d, coeff j A = coeff j A') (hB : ∀ j ≤ d, coeff j B = coeff j B') :
    ∀ j ≤ d, coeff j (A * B) = coeff j (A' * B') := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private lemma coeff_pow_congr {d : ℕ} {A B : PowerSeries ℤ}
    (hAB : ∀ j ≤ d, coeff j A = coeff j B) (r : ℕ) :
    ∀ j ≤ d, coeff j (A ^ r) = coeff j (B ^ r) := by
  induction r with
  | zero => intro j _; rfl
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih hAB

private lemma coeff_X_pow_mul_congr {d k : ℕ} {A B : PowerSeries ℤ}
    (hAB : ∀ j ≤ d, coeff j A = coeff j B) :
    ∀ j ≤ d + k, coeff j (X ^ k * A) = coeff j (X ^ k * B) := by
  intro j hj
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact hAB (j - k) (by omega)
  · rfl

private noncomputable def picard (n : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => 1 + X * (picard n k) ^ 2 - X ^ n * (picard n k) ^ (2 * n)

private lemma picard_stabilize (n : ℕ) (hn : 2 ≤ n) :
    ∀ m k, m ≤ k → coeff m (picard n k) = coeff m (picard n m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hk
    cases m with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [picard, map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
          map_one, map_mul, map_pow, PowerSeries.constantCoeff_X]
        have hn0 : n ≠ 0 := by omega
        simp [zero_pow hn0]
    | succ m =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hagree : ∀ j ≤ m, coeff j (picard n k') = coeff j (picard n m) := fun j hj => by
        rw [ih j (by omega) k' (by omega), ih j (by omega) m (by omega)]
      simp only [picard, map_sub, map_add]
      have h1 : coeff (m + 1) (X * (picard n k') ^ 2) = coeff (m + 1) (X * (picard n m) ^ 2) := by
        simpa [pow_one] using coeff_X_pow_mul_congr (k := 1) (coeff_pow_congr hagree 2) (m + 1) (by omega)
      have h2 : coeff (m + 1) (X ^ n * (picard n k') ^ (2 * n)) =
          coeff (m + 1) (X ^ n * (picard n m) ^ (2 * n)) :=
        coeff_X_pow_mul_congr (k := n) (coeff_pow_congr hagree (2 * n)) (m + 1) (by omega)
      rw [h1, h2]

private lemma exists_series (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : PowerSeries ℤ, F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n) := by
  refine ⟨PowerSeries.mk (fun m => coeff m (picard n m)), ?_⟩
  set F : PowerSeries ℤ := PowerSeries.mk (fun m => coeff m (picard n m))
  have hF : ∀ m, coeff m F = coeff m (picard n m) := fun m => PowerSeries.coeff_mk m _
  ext m
  cases m with
  | zero =>
    rw [hF 0]
    simp only [picard, map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
      map_one, map_mul, map_pow, PowerSeries.constantCoeff_X]
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  | succ m =>
    rw [hF (m + 1)]
    have hagree : ∀ j ≤ m, coeff j (picard n m) = coeff j F := fun j hj => by
      rw [hF j, picard_stabilize n hn j m hj]
    simp only [picard, map_sub, map_add]
    have h1 : coeff (m + 1) (X * (picard n m) ^ 2) = coeff (m + 1) (X * F ^ 2) := by
      simpa [pow_one] using coeff_X_pow_mul_congr (k := 1) (coeff_pow_congr hagree 2) (m + 1) (by omega)
    have h2 : coeff (m + 1) (X ^ n * (picard n m) ^ (2 * n)) =
        coeff (m + 1) (X ^ n * F ^ (2 * n)) :=
      coeff_X_pow_mul_congr (k := n) (coeff_pow_congr hagree (2 * n)) (m + 1) (by omega)
    rw [h1, h2]

end Existence

section Pringsheim

private lemma coeff_pow_nonneg {F : PowerSeries ℤ} (hnn : ∀ m, 0 ≤ coeff m F) (r : ℕ) :
    ∀ m, 0 ≤ coeff m (F ^ r) := by
  induction r with
  | zero =>
    intro m
    rw [pow_zero]
    cases m <;> simp
  | succ r ih =>
    intro m
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1) (hnn p.2)

private lemma coeff_X_pow_mul_nonneg {G : PowerSeries ℤ} (hnn : ∀ m, 0 ≤ coeff m G) (k m : ℕ) :
    0 ≤ coeff m (X ^ k * G) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  · exact hnn _
  · exact le_refl 0

private lemma coeff_zero_eq_one {n : ℕ} (hn : 2 ≤ n) {F : PowerSeries ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) : coeff 0 F = 1 := by
  have h := congrArg (coeff 0) hF
  simp only [map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
    map_one, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
  have hn0 : n ≠ 0 := by omega
  simpa [zero_pow hn0] using h

private lemma coeff_one_eq_one {n : ℕ} (hn : 2 ≤ n) {F : PowerSeries ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) : coeff 1 F = 1 := by
  have h0 := coeff_zero_eq_one hn hF
  have h := congrArg (coeff 1) hF
  simp only [map_sub, map_add, PowerSeries.coeff_one] at h
  have h1 : coeff 1 (X * F ^ 2) = coeff 0 (F ^ 2) := by
    have := PowerSeries.coeff_X_pow_mul' (n := 1) (d := 1) (F ^ 2)
    simp only [pow_one, le_refl, ↓reduceIte, tsub_self] at this
    exact this
  have h2 : coeff 1 (X ^ n * F ^ (2 * n)) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ n ≤ 1 by omega]
  rw [h1, h2] at h
  have h3 : coeff 0 (F ^ 2) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, h0]
    norm_num
  simp only [one_ne_zero, ↓reduceIte, zero_add, sub_zero, h3] at h
  exact h

private lemma coeff_le_catalan {n : ℕ} (hn : 2 ≤ n) {F : PowerSeries ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) (hnn : ∀ m, 0 ≤ coeff m F) :
    ∀ m, coeff m F ≤ (catalan m : ℤ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      rw [coeff_zero_eq_one hn hF, catalan_zero]
      simp
    | succ m =>
      have h := congrArg (coeff (m + 1)) hF
      simp only [map_sub, map_add] at h
      have hsub : 0 ≤ coeff (m + 1) (X ^ n * F ^ (2 * n)) :=
        coeff_X_pow_mul_nonneg (coeff_pow_nonneg hnn (2 * n)) n (m + 1)
      have h1 : coeff (m + 1) (1 : PowerSeries ℤ) = 0 := by simp
      have h2 : coeff (m + 1) (X * F ^ 2) = coeff m (F ^ 2) := by
        have := PowerSeries.coeff_X_pow_mul' (n := 1) (d := m + 1) (F ^ 2)
        simp only [pow_one, Nat.le_add_left, ↓reduceIte, add_tsub_cancel_right] at this
        exact this
      rw [h1, h2, zero_add] at h
      have hle : coeff (m + 1) F ≤ coeff m (F ^ 2) := by linarith
      calc coeff (m + 1) F
          ≤ coeff m (F ^ 2) := hle
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 F * coeff p.2 F := by
            rw [sq, PowerSeries.coeff_mul]
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (catalan p.1 : ℤ) * (catalan p.2 : ℤ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega)) (hnn p.2) (Nat.cast_nonneg _)
        _ = (catalan (m + 1) : ℤ) := by
            rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (catalan i : ℤ) * (catalan j : ℤ)),
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => catalan i * catalan j)]
            push_cast
            rfl

private lemma catalan_le_four_pow (m : ℕ) : catalan m ≤ 4 ^ m := by
  have h1 : catalan m ≤ (2 * m).choose m := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.div_le_self _ _
  have h2 : (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
  have h3 : 2 ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]
    norm_num
  omega

private lemma hasSum_pow_series {F : PowerSeries ℤ} (hnn : ∀ m, 0 ≤ coeff m F)
    {x y : ℝ} (hx : 0 ≤ x) (hsum : HasSum (fun m => ((coeff m F : ℤ) : ℝ) * x ^ m) y) (r : ℕ) :
    HasSum (fun m => ((coeff m (F ^ r) : ℤ) : ℝ) * x ^ m) (y ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero]
    have : (fun m => ((coeff m (1 : PowerSeries ℤ) : ℤ) : ℝ) * x ^ m) =
        fun m => if m = 0 then 1 else 0 := by
      ext m
      cases m <;> simp
    rw [this]
    exact hasSum_ite_eq 0 1
  | succ r ih =>
    rw [pow_succ, pow_succ]
    let a : ℕ → ℝ := fun m => ((coeff m (F ^ r) : ℤ) : ℝ) * x ^ m
    let b : ℕ → ℝ := fun m => ((coeff m F : ℤ) : ℝ) * x ^ m
    have hnorm1 : Summable (fun m => ‖a m‖) := by
      have hge : ∀ m, 0 ≤ a m := fun m =>
        mul_nonneg (by exact_mod_cast coeff_pow_nonneg hnn r m) (pow_nonneg hx m)
      simpa [Real.norm_of_nonneg (hge _)] using ih.summable
    have hnorm2 : Summable (fun m => ‖b m‖) := by
      have hge : ∀ m, 0 ≤ b m := fun m =>
        mul_nonneg (by exact_mod_cast hnn m) (pow_nonneg hx m)
      simpa [Real.norm_of_nonneg (hge _)] using hsum.summable
    have hsum_anti : Summable (fun m => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, a kl.1 * b kl.2) :=
      summable_sum_mul_antidiagonal_of_summable_norm' hnorm1 ih.summable hnorm2 hsum.summable
    have htsum_eq : (∑' m, a m) * (∑' m, b m) =
        ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, a kl.1 * b kl.2 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, hsum.tsum_eq] at htsum_eq
    have hpt : ∀ m, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, a kl.1 * b kl.2) =
        ((coeff m (F ^ r * F) : ℤ) : ℝ) * x ^ m := by
      intro m
      simp only [a, b, PowerSeries.coeff_mul]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp, pow_add]
      ring
    have hsum' : Summable (fun m => ((coeff m (F ^ r * F) : ℤ) : ℝ) * x ^ m) :=
      hsum_anti.congr hpt
    have htsum' : y ^ r * y = ∑' m, ((coeff m (F ^ r * F) : ℤ) : ℝ) * x ^ m :=
      htsum_eq.trans (tsum_congr hpt)
    rw [htsum']
    exact hsum'.hasSum

private lemma hasSum_X_pow_mul_series {G : PowerSeries ℤ} {x y : ℝ} (k : ℕ)
    (hsum : HasSum (fun m => ((coeff m G : ℤ) : ℝ) * x ^ m) y) :
    HasSum (fun m => ((coeff m (X ^ k * G) : ℤ) : ℝ) * x ^ m) (x ^ k * y) := by
  have h1 : HasSum (fun m => ((coeff m G : ℤ) : ℝ) * x ^ (m + k)) (x ^ k * y) := by
    have := hsum.mul_left (x ^ k)
    refine this.congr_fun fun m => ?_
    rw [pow_add]
    ring
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, ((coeff i (X ^ k * G) : ℤ) : ℝ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ k ≤ i by omega]
  rw [hzero, sub_zero]
  refine h1.congr_fun fun m => ?_
  rw [PowerSeries.coeff_X_pow_mul']
  simp

private lemma func_eq_of_summable {n : ℕ} {F : PowerSeries ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) (hnn : ∀ m, 0 ≤ coeff m F)
    {x : ℝ} (hx : 0 ≤ x) (hs : Summable (fun m => ((coeff m F : ℤ) : ℝ) * x ^ m)) :
    let y := ∑' m, ((coeff m F : ℤ) : ℝ) * x ^ m
    y = 1 + x * y ^ 2 - (x * y ^ 2) ^ n := by
  intro y
  have hy : HasSum (fun m => ((coeff m F : ℤ) : ℝ) * x ^ m) y := hs.hasSum
  have h1 : HasSum (fun m => ((coeff m (1 : PowerSeries ℤ) : ℤ) : ℝ) * x ^ m) 1 := by
    have : (fun m => ((coeff m (1 : PowerSeries ℤ) : ℤ) : ℝ) * x ^ m) =
        fun m => if m = 0 then 1 else 0 := by
      ext m; cases m <;> simp
    rw [this]; exact hasSum_ite_eq 0 1
  have h2 : HasSum (fun m => ((coeff m (X * F ^ 2) : ℤ) : ℝ) * x ^ m) (x * y ^ 2) := by
    simpa [pow_one] using hasSum_X_pow_mul_series 1 (hasSum_pow_series hnn hx hy 2)
  have h3 : HasSum (fun m => ((coeff m (X ^ n * F ^ (2 * n)) : ℤ) : ℝ) * x ^ m)
      (x ^ n * y ^ (2 * n)) :=
    hasSum_X_pow_mul_series n (hasSum_pow_series hnn hx hy (2 * n))
  have hrhs : HasSum (fun m => ((coeff m (1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) : ℤ) : ℝ) * x ^ m)
      (1 + x * y ^ 2 - x ^ n * y ^ (2 * n)) := by
    have hcomb := (h1.add h2).sub h3
    refine hcomb.congr_fun fun m => ?_
    simp only [map_sub, map_add, Int.cast_sub, Int.cast_add]
    ring
  rw [← hF] at hrhs
  have heq := hy.unique hrhs
  rw [mul_pow, ← pow_mul]
  exact heq

private lemma sub_pow_le_one {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) : u - u ^ n ≤ 1 := by
  by_cases h : u ≤ 1
  · have : 0 ≤ u ^ n := pow_nonneg hu n
    linarith
  · push Not at h
    have hpow : u ≤ u ^ n := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ n := pow_le_pow_right₀ (le_of_lt h) (by omega)
    linarith

private lemma deriv_num_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    0 < 1 - u + (2 * (n : ℝ) - 1) * u ^ n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : u ≤ 1 / 2
  · have h1 : 0 ≤ (2 * (n : ℝ) - 1) * u ^ n := mul_nonneg (by linarith) (pow_nonneg hu n)
    linarith
  · push Not at h
    by_cases h1 : u ≤ 1
    · have hpos : 0 < (2 * (n : ℝ) - 1) * u ^ n :=
        mul_pos (by linarith) (pow_pos (by linarith) n)
      linarith
    · push Not at h1
      have hpow' : u ^ 2 ≤ u ^ n := pow_le_pow_right₀ (le_of_lt h1) hn
      have hcoef : 3 * u ^ 2 ≤ (2 * (n : ℝ) - 1) * u ^ n := by
        nlinarith [sq_nonneg u]
      nlinarith [sq_nonneg (u - 1)]

private lemma changeOrigin_ofScalars_term {c : ℕ → ℝ} (x₀ : ℝ) (k l : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ c).changeOriginSeries k l (fun _ => x₀) (fun _ => 1) =
      ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  rw [FormalMultilinearSeries.changeOriginSeries, sum_apply, sum_apply]
  have hterm : ∀ s : { s : Finset (Fin (k + l)) // s.card = l },
      p.changeOriginSeriesTerm k l s.1 s.2 (fun _ => x₀) (fun _ => 1) = c (k + l) * x₀ ^ l := by
    intro s
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
    congr 1
    simp only [Finset.piecewise]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin (k + l) => i ∈ s.1)).card = l := by
      simpa [Finset.filter_mem_eq_inter] using s.2
    rw [hcard]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card { s : Finset (Fin (k + l)) // s.card = l } = (k + l).choose l := by
    have hset : Finset.univ.filter (fun s : Finset (Fin (k + l)) => s.card = l) =
        Finset.powersetCard l (Finset.univ : Finset (Fin (k + l))) := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [Fintype.card_subtype, hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, hcard]
  ring

private lemma changeOrigin_ofScalars_hasSum {c : ℕ → ℝ} {x₀ : ℝ}
    (hx₀ : (‖x₀‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius) (k : ℕ) :
    HasSum (fun l : ℕ => ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l)
      (((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin x₀ k) (fun _ => 1)) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  rw [FormalMultilinearSeries.changeOrigin]
  have hrad : (‖x₀‖₊ : ℝ≥0∞) < (p.changeOriginSeries k).radius :=
    lt_of_lt_of_le hx₀ (p.le_changeOriginSeries_radius k)
  have hs : Summable (fun l => p.changeOriginSeries k l (fun _ => x₀)) :=
    (p.changeOriginSeries k).summable
      (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using hrad)
  have hsum := hs.hasSum.map
    (ContinuousMultilinearMap.applyAddHom (fun _ : Fin k => (1 : ℝ)))
    (continuous_eval_const (fun _ : Fin k => (1 : ℝ)))
  refine hsum.congr_fun fun l => ?_
  exact (changeOrigin_ofScalars_term x₀ k l).symm

private lemma sum_range_binomial_le {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) {x₀ d : ℝ}
    (hx₀ : 0 ≤ x₀) (hd : 0 ≤ d) (N : ℕ) :
    ∑ m ∈ Finset.range N, c m * (x₀ + d) ^ m ≤
      ∑ k ∈ Finset.range N, (∑ l ∈ Finset.range N, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * d ^ k := by
  have hexp : ∀ m, c m * (x₀ + d) ^ m =
      ∑ k ∈ Finset.range (m + 1), (((m.choose k : ℝ) * c m * x₀ ^ (m - k)) * d ^ k) := by
    intro m
    rw [add_comm x₀ d, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hexp]
  have hsig : (∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1),
        (((m.choose k : ℝ) * c m * x₀ ^ (m - k)) * d ^ k)) =
      ∑ p ∈ (Finset.range N).sigma (fun m => Finset.range (m + 1)),
        (((p.1.choose p.2 : ℝ) * c p.1 * x₀ ^ (p.1 - p.2)) * d ^ p.2) :=
    Finset.sum_sigma' (Finset.range N) (fun m => Finset.range (m + 1))
      (fun m k => (((m.choose k : ℝ) * c m * x₀ ^ (m - k)) * d ^ k))
  rw [hsig]
  have hprod : ∑ k ∈ Finset.range N,
      (∑ l ∈ Finset.range N, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * d ^ k =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        (((p.1 + p.2).choose p.2 : ℝ) * c (p.1 + p.2) * x₀ ^ p.2) * d ^ p.1 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_product]
  rw [hprod]
  let S₁ := (Finset.range N).sigma (fun m => Finset.range (m + 1))
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  let g : ℕ × ℕ → ℝ := fun q => (((q.1 + q.2).choose q.2 : ℝ) * c (q.1 + q.2) * x₀ ^ q.2) * d ^ q.1
  have hfg : ∑ p ∈ S₁, (((p.1.choose p.2 : ℝ) * c p.1 * x₀ ^ (p.1 - p.2)) * d ^ p.2) =
      ∑ p ∈ S₁, g (f p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [g, f]
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    rw [hadd, Nat.choose_symm (by omega)]
  have hinj : Set.InjOn f S₁ := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, S₁, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [f, Prod.mk.injEq] at heq
    rcases p₁ with ⟨m₁, k₁⟩
    rcases p₂ with ⟨m₂, k₂⟩
    dsimp at hp₁ hp₂ heq
    have hm : m₁ = m₂ := by omega
    subst hm
    have hk : k₁ = k₂ := heq.1
    subst hk
    rfl
  have hsub : S₁.image f ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [f, Finset.mem_product, Finset.mem_range]
    omega
  rw [hfg, ← Finset.sum_image (f := g) (g := f) (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) (pow_nonneg hx₀ _))
      (pow_nonneg hd _)

private lemma exists_neg_coeff (n : ℕ) (hn : 2 ≤ n) {F : PowerSeries ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) : ∃ m : ℕ, coeff m F < 0 := by
  by_contra hall
  push Not at hall
  set c : ℕ → ℝ := fun m => ((coeff m F : ℤ) : ℝ)
  have hc_nn : ∀ m, 0 ≤ c m := fun m => by dsimp only [c]; exact_mod_cast hall m
  have hc0 : c 0 = 1 := by simp [c, coeff_zero_eq_one hn hF]
  have hc1 : c 1 = 1 := by simp [c, coeff_one_eq_one hn hF]
  have hc_bound : ∀ m, c m ≤ (4 : ℝ) ^ m := fun m => by
    have h1 : coeff m F ≤ (catalan m : ℤ) := coeff_le_catalan hn hF hall m
    have h2 : catalan m ≤ 4 ^ m := catalan_le_four_pow m
    have h1' : c m ≤ (catalan m : ℝ) := by dsimp only [c]; exact_mod_cast h1
    have h2' : (catalan m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast h2
    linarith
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable (fun m => c m * x ^ m)}
  have hS_small : ∀ x : ℝ, 0 ≤ x → x < 1 / 4 → x ∈ S := by
    intro x hx hx4
    refine ⟨hx, ?_⟩
    have hgeom : Summable (fun m : ℕ => (4 * x) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hc_nn m) (pow_nonneg hx m))
      (fun m => ?_) hgeom
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hc_bound m) (pow_nonneg hx m)
  have hS_nonempty : S.Nonempty := ⟨0, hS_small 0 le_rfl (by norm_num)⟩
  set y : ℝ → ℝ := fun x => ∑' m, c m * x ^ m
  have hy_ge : ∀ x ∈ S, 1 + x ≤ y x := by
    intro x ⟨hx, hs⟩
    have hsub := hs.sum_le_tsum (Finset.range 2) (fun m _ => mul_nonneg (hc_nn m) (pow_nonneg hx m))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, hc0, hc1, one_mul] at hsub
    exact hsub
  have hy_eq : ∀ x ∈ S, y x = 1 + x * (y x) ^ 2 - (x * (y x) ^ 2) ^ n :=
    fun x ⟨hx, hs⟩ => func_eq_of_summable hF hall hx hs
  have hy_le : ∀ x ∈ S, y x ≤ 2 := by
    intro x hxS
    have h1 := hy_eq x hxS
    have hu : 0 ≤ x * (y x) ^ 2 := mul_nonneg hxS.1 (sq_nonneg _)
    have h2 := sub_pow_le_one hn hu
    linarith
  have hS_bdd : BddAbove S := by
    refine ⟨1, fun x hxS => ?_⟩
    have := hy_ge x hxS
    have := hy_le x hxS
    linarith
  set R : ℝ := sSup S
  have hR_ge : 1 / 4 ≤ R := by
    by_contra hlt
    push Not at hlt
    have hmid : (R + 1 / 4) / 2 ∈ S := hS_small _ (by
      have h0 : 0 ≤ R := le_csSup hS_bdd (hS_small 0 le_rfl (by norm_num))
      linarith) (by linarith)
    have hle := le_csSup hS_bdd hmid
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_le : R ≤ 1 := csSup_le hS_nonempty (fun x hxS => by
    have := hy_ge x hxS; have := hy_le x hxS; linarith)
  have hIco_S : ∀ x : ℝ, 0 ≤ x → x < R → x ∈ S := by
    intro x hx hxR
    obtain ⟨x', hx'S, hxx'⟩ := exists_lt_of_lt_csSup hS_nonempty hxR
    refine ⟨hx, Summable.of_nonneg_of_le (fun m => mul_nonneg (hc_nn m) (pow_nonneg hx m))
      (fun m => ?_) hx'S.2⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (le_of_lt hxx') m) (hc_nn m)
  -- Convergence at R
  have hR_S : R ∈ S := by
    refine ⟨le_of_lt hR_pos, summable_of_sum_range_le
      (fun m => mul_nonneg (hc_nn m) (pow_nonneg (le_of_lt hR_pos) m)) (c := 2) fun N => ?_⟩
    have hcont : Continuous (fun x : ℝ => ∑ m ∈ Finset.range N, c m * x ^ m) := by fun_prop
    have htend : Tendsto (fun k : ℕ => R * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 R) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul R
      simpa using this
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Eventually.of_forall fun k => ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hx_nn : 0 ≤ R * (1 - 1 / ((k : ℝ) + 2)) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one hk_pos]; linarith
      exact mul_nonneg (le_of_lt hR_pos) (by linarith)
    have hx_lt : R * (1 - 1 / ((k : ℝ) + 2)) < R := by
      have : 0 < 1 / ((k : ℝ) + 2) := div_pos one_pos hk_pos
      nlinarith
    have hxS := hIco_S _ hx_nn hx_lt
    exact (hxS.2.sum_le_tsum (Finset.range N)
      (fun m _ => mul_nonneg (hc_nn m) (pow_nonneg hx_nn m))).trans (hy_le _ hxS)
  set yR : ℝ := y R
  have hyR_ge : 1 ≤ yR := by linarith [hy_ge R hR_S]
  have hyR_pos : 0 < yR := by linarith
  have hyR_eq : yR = 1 + R * yR ^ 2 - (R * yR ^ 2) ^ n := hy_eq R hR_S
  set uR : ℝ := R * yR ^ 2
  have huR_nn : 0 ≤ uR := mul_nonneg (le_of_lt hR_pos) (sq_nonneg _)
  have hdenR : 1 + uR - uR ^ n = yR := hyR_eq.symm
  -- Rational function ψ(u) = u / (1 + u - u ^ n) ^ 2
  let ψ : ℝ → ℝ := fun u => u / (1 + u - u ^ n) ^ 2
  have hψ_uR : ψ uR = R := by
    simp only [ψ, hdenR]
    field_simp [ne_of_gt hyR_pos]
    ring
  have hψ_analytic : AnalyticAt ℝ ψ uR := by
    have hnum : AnalyticAt ℝ (fun u : ℝ => u) uR := analyticAt_id
    have hbase : AnalyticAt ℝ (fun u : ℝ => 1 + u - u ^ n) uR :=
      (analyticAt_const.add analyticAt_id).sub (analyticAt_id.pow n)
    have hden : AnalyticAt ℝ (fun u : ℝ => (1 + u - u ^ n) ^ 2) uR := hbase.pow 2
    exact hnum.div hden (by rw [hdenR]; exact pow_ne_zero 2 (ne_of_gt hyR_pos))
  -- Derivative of ψ at uR is strictly positive
  set dψ : ℝ := (1 - uR + (2 * (n : ℝ) - 1) * uR ^ n) / yR ^ 3
  have hdψ_pos : 0 < dψ := div_pos (deriv_num_pos hn huR_nn) (pow_pos hyR_pos 3)
  have hdψ_ne : dψ ≠ 0 := ne_of_gt hdψ_pos
  have hψ_sderiv : HasStrictDerivAt ψ dψ uR := by
    have hbase : HasStrictDerivAt (fun u : ℝ => 1 + u - u ^ n) (1 - (n : ℝ) * uR ^ (n - 1)) uR :=
      HasStrictDerivAt.sub (HasStrictDerivAt.const_add (1 : ℝ) (hasStrictDerivAt_id uR))
        (hasStrictDerivAt_pow n uR)
    have hden : HasStrictDerivAt (fun u : ℝ => (1 + u - u ^ n) ^ 2)
        (2 * (1 + uR - uR ^ n) * (1 - (n : ℝ) * uR ^ (n - 1))) uR := by
      have := HasStrictDerivAt.pow hbase 2
      refine this.congr_deriv ?_
      ring
    have hq := HasStrictDerivAt.div (hasStrictDerivAt_id uR) hden
      (by rw [hdenR]; exact pow_ne_zero 2 (ne_of_gt hyR_pos))
    refine hq.congr_deriv ?_
    have hun : uR * uR ^ (n - 1) = uR ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hdenR]
    simp only [id_eq, dψ]
    field_simp [ne_of_gt hyR_pos]
    nlinarith [hyR_eq, hun]
  -- Local inverse of ψ around uR -> R, and its analyticity
  have hψ_sfderiv := hψ_sderiv.hasStrictFDerivAt_equiv hdψ_ne
  let φ : OpenPartialHomeomorph ℝ ℝ := hψ_sfderiv.toOpenPartialHomeomorph ψ
  have huR_mem : uR ∈ φ.source := hψ_sfderiv.mem_toOpenPartialHomeomorph_source
  have hφ_apply : (φ : ℝ → ℝ) = ψ := rfl
  have hφ_uR : φ uR = R := hψ_uR
  obtain ⟨pψ, hpψ⟩ := hψ_analytic
  have hpψ_φ : HasFPowerSeriesAt φ pψ uR := hpψ
  let iψ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 dψ hdψ_ne)
  have hpψ1 : pψ 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm iψ := by
    have hfd1 : HasFDerivAt ψ (continuousMultilinearCurryFin1 ℝ ℝ ℝ (pψ 1)) uR := hpψ.hasFDerivAt
    have hfd2 : HasFDerivAt ψ (iψ : ℝ →L[ℝ] ℝ) uR := hψ_sfderiv.hasFDerivAt
    have heq := hfd1.unique hfd2
    exact (continuousMultilinearCurryFin1 ℝ ℝ ℝ).eq_symm_apply.mpr heq
  have hsymm_fps : HasFPowerSeriesAt φ.symm (pψ.leftInv iψ uR) R := by
    rw [← hφ_uR]
    exact φ.hasFPowerSeriesAt_symm huR_mem hpψ_φ hpψ1
  have hsymm_analytic : AnalyticAt ℝ φ.symm R := ⟨_, hsymm_fps⟩
  let y_ext : ℝ → ℝ := fun x => 1 + φ.symm x - (φ.symm x) ^ n
  have hy_ext_analytic : AnalyticAt ℝ y_ext R :=
    (analyticAt_const.add hsymm_analytic).sub (hsymm_analytic.pow n)
  -- Left-continuity of y at R
  have hy_tendsto : Tendsto y (𝓝[Set.Icc 0 R] R) (𝓝 yR) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsumR := hR_S.2.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hsumR
    obtain ⟨N, hN⟩ := hsumR (ε / 2) (half_pos hε)
    have hSN : yR - ε / 2 < ∑ m ∈ Finset.range N, c m * R ^ m := by
      have h := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hcontN : ContinuousAt (fun x : ℝ => ∑ m ∈ Finset.range N, c m * x ^ m) R :=
      (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m)).continuousAt
    have hopen : ∀ᶠ x in 𝓝 R,
        (∑ m ∈ Finset.range N, c m * R ^ m) - ε / 2 < ∑ m ∈ Finset.range N, c m * x ^ m :=
      hcontN.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hε)))
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with x hx hmem
    have hxS : x ∈ S := by
      rcases eq_or_lt_of_le hmem.2 with rfl | hlt
      · exact hR_S
      · exact hIco_S x hmem.1 hlt
    have hle1 : ∑ m ∈ Finset.range N, c m * x ^ m ≤ y x :=
      hxS.2.sum_le_tsum (Finset.range N) (fun m _ => mul_nonneg (hc_nn m) (pow_nonneg hmem.1 m))
    have hle2 : y x ≤ yR := by
      refine Summable.tsum_le_tsum (fun m => ?_) hxS.2 hR_S.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmem.1 hmem.2 m) (hc_nn m)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Hence u(x) = x * y(x)^2 tends to uR as x -> R within [0, R]
  have hu_tendsto : Tendsto (fun x => x * (y x) ^ 2) (𝓝[Set.Icc 0 R] R) (𝓝 uR) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[Set.Icc 0 R] R) (𝓝 R) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.mul (hy_tendsto.pow 2)
  have hu_mem : ∀ᶠ x in 𝓝[Set.Icc 0 R] R, x * (y x) ^ 2 ∈ φ.source :=
    hu_tendsto (φ.open_source.mem_nhds huR_mem)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hu_mem
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hu_mem
  have hy_eq_ext : ∀ x : ℝ, 0 ≤ x → x ≤ R → |x - R| < ε₁ → y x = y_ext x := by
    intro x hx0 hxR hdist
    have hmem : x * (y x) ^ 2 ∈ φ.source := hε₁ (by rwa [Real.dist_eq]) ⟨hx0, hxR⟩
    have hxS : x ∈ S := by
      rcases eq_or_lt_of_le hxR with rfl | hlt
      · exact hR_S
      · exact hIco_S x hx0 hlt
    have hyx_ge : 1 ≤ y x := by linarith [hy_ge x hxS]
    have hyx_pos : 0 < y x := by linarith
    have hyx_eq : y x = 1 + x * (y x) ^ 2 - (x * (y x) ^ 2) ^ n := hy_eq x hxS
    have hψ_ux : φ (x * (y x) ^ 2) = x := by
      simp only [hφ_apply, ψ, ← hyx_eq]
      field_simp [ne_of_gt hyx_pos]
    have hsymm_x : φ.symm x = x * (y x) ^ 2 := by
      conv_lhs => rw [← hψ_ux]
      exact φ.left_inv hmem
    simp only [y_ext, hsymm_x]
    exact hyx_eq
  -- Power series of y_ext at R
  obtain ⟨q, r, hq⟩ := hy_ext_analytic
  have hr_pos : (0 : ℝ≥0∞) < r := hq.r_pos
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < r := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr_pos with ⟨r₀, _, hr₀0, hr₀_lt⟩
    exact ⟨r₀, ENNReal.ofReal_pos.mp hr₀0, hr₀_lt⟩
  set δ : ℝ := min (min (R / 2) ε₁) (r₀ / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hR_pos) hε₁_pos) (by linarith)
  have hδ_R : δ ≤ R / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_ε : δ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_r : δ ≤ r₀ / 4 := min_le_right _ _
  set x₀ : ℝ := R - δ / 2
  have hx₀_pos : 0 < x₀ := by simp only [x₀]; linarith
  have hx₀_lt_R : x₀ < R := by simp only [x₀]; linarith
  -- Change origin of y_ext from R to x₀ = R + (-δ/2)
  have hneg_lt_r : (‖-(δ / 2)‖₊ : ℝ≥0∞) < r := by
    have h1 : (‖-(δ / 2)‖₊ : ℝ≥0∞) = ENNReal.ofReal (δ / 2) := by
      rw [nnnorm_neg, Real.nnnorm_of_nonneg (by linarith), ENNReal.ofReal_eq_coe_nnreal (by linarith)]
    rw [h1]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr₀_lt
  have hq_x₀ : HasFPowerSeriesOnBall y_ext (q.changeOrigin (-(δ / 2))) x₀ (r - ‖-(δ / 2)‖₊) := by
    have htmp := hq.changeOrigin hneg_lt_r
    have hcenter : R + -(δ / 2) = x₀ := by simp only [x₀]; ring
    rw [hcenter] at htmp
    exact htmp
  -- Power series of y at 0 with radius ≥ R, and change origin to x₀
  set P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hP_rad : ENNReal.ofReal R ≤ P.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun t ht0 htR => ?_
    have ht_lt_R : (t : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR_pos] at htR
    have htS : (t : ℝ) ∈ S := hIco_S t (NNReal.coe_nonneg t) ht_lt_R
    apply FormalMultilinearSeries.le_radius_of_summable_nnnorm
    have hsum : Summable (fun m => ‖P m‖ * (t : ℝ) ^ m) := by
      refine htS.2.congr fun m => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (hc_nn m)]
    exact (NNReal.summable_coe (f := fun m => ‖P m‖₊ * t ^ m)).mp (by simpa using hsum)
  have hP_ball : HasFPowerSeriesOnBall y P 0 (ENNReal.ofReal R) := by
    refine ⟨hP_rad, ENNReal.ofReal_pos.mpr hR_pos, fun {z} hz => ?_⟩
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hR_pos] at hz
    have hsum_abs : Summable (fun m => c m * |z| ^ m) := (hIco_S |z| (abs_nonneg z) hz).2
    have hsum_z : Summable (fun m => c m * z ^ m) := by
      refine Summable.of_norm ?_
      refine hsum_abs.congr fun m => ?_
      rw [norm_mul, Real.norm_of_nonneg (hc_nn m), norm_pow, Real.norm_eq_abs]
    have h := hsum_z.hasSum
    rw [zero_add]
    refine h.congr_fun fun m => ?_
    simp [P, FormalMultilinearSeries.ofScalars]
  have hx₀_lt_R' : (‖x₀‖₊ : ℝ≥0∞) < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg (le_of_lt hx₀_pos),
      ENNReal.ofReal_lt_ofReal_iff hR_pos]
    exact hx₀_lt_R
  have hP_x₀ : HasFPowerSeriesOnBall y (P.changeOrigin x₀) x₀ (ENNReal.ofReal R - ‖x₀‖₊) := by
    have := hP_ball.changeOrigin hx₀_lt_R'
    simpa using this
  -- y and y_ext agree in a neighborhood of x₀, so their power series at x₀ coincide!
  have hy_eq_nhds : y =ᶠ[𝓝 x₀] y_ext := by
    have hopen : Set.Ioo (R - δ) R ∈ 𝓝 x₀ := Ioo_mem_nhds (by simp only [x₀]; linarith) hx₀_lt_R
    filter_upwards [hopen] with x ⟨hx1, hx2⟩
    exact hy_eq_ext x (by linarith) (le_of_lt hx2) (by rw [abs_lt]; constructor <;> linarith)
  have hseries_eq : P.changeOrigin x₀ = q.changeOrigin (-(δ / 2)) :=
    (hP_x₀.hasFPowerSeriesAt.congr hy_eq_nhds).eq_formalMultilinearSeries hq_x₀.hasFPowerSeriesAt
  -- Evaluate q.changeOrigin (-(δ/2)) at δ: since δ < r - δ/2, it is summable!
  have hδ_lt : (‖δ‖₊ : ℝ≥0∞) < r - ‖-(δ / 2)‖₊ := by
    rw [lt_tsub_iff_right]
    have h1 : (‖δ‖₊ : ℝ≥0∞) + ‖-(δ / 2)‖₊ = ENNReal.ofReal (δ + δ / 2) := by
      rw [ENNReal.ofReal_add (le_of_lt hδ_pos) (by linarith), nnnorm_neg,
        Real.nnnorm_of_nonneg (le_of_lt hδ_pos), Real.nnnorm_of_nonneg (by linarith),
        ENNReal.ofReal_eq_coe_nnreal (le_of_lt hδ_pos), ENNReal.ofReal_eq_coe_nnreal (by linarith)]
    rw [h1]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr₀_lt
  have hP_δ_summable : Summable (fun k => ((P.changeOrigin x₀) k) (fun _ => δ)) := by
    rw [hseries_eq]
    exact (hq_x₀.hasSum (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using hδ_lt)).summable
  have hx₀_lt_Prad : (‖x₀‖₊ : ℝ≥0∞) < P.radius := lt_of_lt_of_le hx₀_lt_R' hP_rad
  have hinner : ∀ k, HasSum (fun l : ℕ => ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l)
      (((P.changeOrigin x₀) k) (fun _ => 1)) :=
    fun k => changeOrigin_ofScalars_hasSum hx₀_lt_Prad k
  have hP_δ_eq : ∀ k, ((P.changeOrigin x₀) k) (fun _ => δ) =
      (∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k := by
    intro k
    have hmap : ((P.changeOrigin x₀) k) (fun _ => δ) =
        δ ^ k * ((P.changeOrigin x₀) k) (fun _ => 1) := by
      have := ((P.changeOrigin x₀) k).map_smul_univ (fun _ : Fin k => δ) (fun _ : Fin k => (1 : ℝ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      exact this
    rw [hmap, (hinner k).tsum_eq, mul_comm]
  have hsummable_k : Summable (fun k =>
      (∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k) := by
    simp only [← hP_δ_eq]
    exact hP_δ_summable
  -- Conclude x₀ + δ = R + δ / 2 ∈ S!
  have hbeyond : x₀ + δ ∈ S := by
    refine ⟨by linarith, summable_of_sum_range_le
      (fun m => mul_nonneg (hc_nn m) (pow_nonneg (by linarith) m))
      (c := ∑' k, (∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k) fun N => ?_⟩
    calc ∑ m ∈ Finset.range N, c m * (x₀ + δ) ^ m
        ≤ ∑ k ∈ Finset.range N,
            (∑ l ∈ Finset.range N, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k :=
          sum_range_binomial_le hc_nn (le_of_lt hx₀_pos) (le_of_lt hδ_pos) N
      _ ≤ ∑ k ∈ Finset.range N,
            (∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hδ_pos) k)
          exact (hinner k).summable.sum_le_tsum (Finset.range N) fun l _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nn _)) (pow_nonneg (le_of_lt hx₀_pos) l)
      _ ≤ ∑' k, (∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x₀ ^ l) * δ ^ k := by
          refine hsummable_k.sum_le_tsum (Finset.range N) fun k _ => mul_nonneg ?_ (pow_nonneg (le_of_lt hδ_pos) k)
          exact tsum_nonneg fun l =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nn _)) (pow_nonneg (le_of_lt hx₀_pos) l)
  have hleR : x₀ + δ ≤ R := le_csSup hS_bdd hbeyond
  simp only [x₀] at hleR
  linarith

end Pringsheim

end OMA.S_oeis_a395838_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395838.main := by
  intro n hn
  obtain ⟨F, hF⟩ := OMA.S_oeis_a395838_proof.exists_series n hn
  exact ⟨F, hF, OMA.S_oeis_a395838_proof.exists_neg_coeff n hn hF⟩
