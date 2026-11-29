import OMAStatements.S_oeis_a332938
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proof of Kimberling's Wythoff row conjecture (OEIS A332938)

We prove all four parts of `OMA.S_oeis_a332938.main`:
1. There exist 5 consecutive primitive rows of the Wythoff array (`n = 36..40`).
2. Every 6 consecutive rows contain a non-primitive row (parity obstruction via `3 < 2φ` and `4φ < 7`).
3. The asymptotic density of primitive rows is `6 / π^2`, proved via:
   - reduction `primitive n ↔ (beat n).Coprime (n - 1)`,
   - Möbius inversion over `d ∈ [1, N]`,
   - Weyl equidistribution of `m ↦ Int.fract (m * φ + φ / d)` on `[0, 1 / d)` via density of Fourier polynomials on `AddCircle 1`,
   - uniform tail bound for `d > D` using the badly approximable property `|k - m * φ| ≥ 1 / (4 * m)`,
   - evaluation `∑' d, μ(d) / d^2 = 6 / π^2` from `LSeries_one_mul_Lseries_moebius` and `riemannZeta_two`.
4. Numerical bounds `0.6075 < 6 / π^2 < 0.6085` from `Real.pi_gt_d4` and `Real.pi_lt_d4`.
-/

namespace OMA.A332938Proof

open OMA.S_oeis_a332938 Filter Topology Classical Finset MeasureTheory
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-! ### Part 1: Elementary properties of `beat`, `row`, and `primitive` -/

private lemma goldenRatio_pos : (0 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have h5 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma goldenRatio_bounds : (3 / 2 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 7 / 4 := by
  rw [Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma beat_eq_iff {n m : ℕ} :
    beat n = m ↔ (m : ℝ) ≤ (n : ℝ) * Real.goldenRatio ∧ (n : ℝ) * Real.goldenRatio < (m : ℝ) + 1 := by
  unfold beat
  have hnn : 0 ≤ (n : ℝ) * Real.goldenRatio := mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le
  rw [Nat.floor_eq_iff hnn]

private lemma beat_le (n : ℕ) : (beat n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) goldenRatio_pos.le)

private lemma lt_beat_add_one (n : ℕ) : (n : ℝ) * Real.goldenRatio < (beat n : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

private lemma beat_one : beat 1 = 1 := by
  rw [beat_eq_iff]
  have ⟨h1, h2⟩ := goldenRatio_bounds
  push_cast
  constructor <;> linarith

private lemma beat_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ beat n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hg : (1 : ℝ) ≤ Real.goldenRatio := by linarith [goldenRatio_bounds.1]
    nlinarith
  have := lt_beat_add_one n
  have hlt : (0 : ℝ) < (beat n : ℝ) := by linarith
  by_contra h
  have : beat n = 0 := by omega
  simp [this] at hlt

private lemma row_add_two (n k : ℕ) : row n (k + 2) = row n (k + 1) + row n k := by
  unfold row
  rw [Nat.fib_add_two, Nat.fib_add_two]
  ring

private lemma gcd_row (n k : ℕ) : Nat.gcd (row n k) (row n (k + 1)) = Nat.gcd (beat n) (n - 1) := by
  induction k with
  | zero =>
    have h0 : row n 0 = beat n := by simp [row]
    have h1 : row n 1 = beat n + (n - 1) := by simp [row, Nat.fib_two]
    rw [h0, h1, Nat.gcd_self_add_right]
  | succ k ih =>
    rw [row_add_two, Nat.gcd_self_add_right, Nat.gcd_comm, ih]

private lemma primitive_iff (n : ℕ) : primitive n ↔ (beat n).Coprime (n - 1) := by
  unfold primitive Nat.Coprime
  constructor
  · intro h
    have h0 := h 0
    rwa [gcd_row] at h0
  · intro h k
    rwa [gcd_row]

/-! ### Part 2: Five consecutive primitive rows (`n = 36..40`) -/

private lemma beat_36 : beat 36 = 58 := by
  rw [beat_eq_iff, Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  push_cast; constructor <;> nlinarith

private lemma beat_37 : beat 37 = 59 := by
  rw [beat_eq_iff, Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  push_cast; constructor <;> nlinarith

private lemma beat_38 : beat 38 = 61 := by
  rw [beat_eq_iff, Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  push_cast; constructor <;> nlinarith

private lemma beat_39 : beat 39 = 63 := by
  rw [beat_eq_iff, Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  push_cast; constructor <;> nlinarith

private lemma beat_40 : beat 40 = 64 := by
  rw [beat_eq_iff, Real.goldenRatio]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  push_cast; constructor <;> nlinarith

private theorem part1 : ∃ n : ℕ, 1 ≤ n ∧ ∀ j : ℕ, n ≤ j → j < n + 5 → primitive j := by
  refine ⟨36, by omega, fun j hj1 hj2 => ?_⟩
  rw [primitive_iff]
  have hcases : j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [beat_36]; norm_num
  · rw [beat_37]; norm_num
  · rw [beat_38]; norm_num
  · rw [beat_39]; norm_num
  · rw [beat_40]; norm_num

/-! ### Part 3: Every 6 consecutive rows contain a non-primitive row -/

private lemma beat_add_two_ge (m : ℕ) : beat m + 3 ≤ beat (m + 2) := by
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h2phi : (3 : ℝ) < 2 * Real.goldenRatio := by
    rw [Real.goldenRatio]; nlinarith
  have h1 := beat_le m
  have h2 := lt_beat_add_one (m + 2)
  have hlt : (beat m : ℝ) + 3 < (beat (m + 2) : ℝ) + 1 := by
    push_cast at h2
    linarith
  have : (beat m : ℝ) + 2 < (beat (m + 2) : ℝ) := by linarith
  have hnat : beat m + 2 < beat (m + 2) := by exact_mod_cast this
  omega

private lemma not_primitive_of_odd_even {j : ℕ} (hodd : j % 2 = 1) (heven : beat j % 2 = 0) :
    ¬ primitive j := by
  rw [primitive_iff]
  intro hcop
  have h2a : 2 ∣ beat j := Nat.dvd_of_mod_eq_zero heven
  have h2b : 2 ∣ j - 1 := by omega
  have h2g : 2 ∣ Nat.gcd (beat j) (j - 1) := Nat.dvd_gcd h2a h2b
  rw [hcop.gcd_eq_one] at h2g
  omega

private theorem part2 : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, n ≤ j ∧ j < n + 6 ∧ ¬ primitive j := by
  intro n hn
  let j₀ := if n % 2 = 1 then n else n + 1
  have hj₀_odd : j₀ % 2 = 1 := by dsimp [j₀]; split_ifs <;> omega
  have hj₀_ge : n ≤ j₀ := by dsimp [j₀]; split_ifs <;> omega
  have hj₀_lt : j₀ + 4 < n + 6 := by dsimp [j₀]; split_ifs <;> omega
  by_cases h0 : beat j₀ % 2 = 0
  · exact ⟨j₀, hj₀_ge, by omega, not_primitive_of_odd_even hj₀_odd h0⟩
  by_cases h2 : beat (j₀ + 2) % 2 = 0
  · exact ⟨j₀ + 2, by omega, by omega, not_primitive_of_odd_even (by omega) h2⟩
  by_cases h4 : beat (j₀ + 4) % 2 = 0
  · exact ⟨j₀ + 4, by omega, hj₀_lt, not_primitive_of_odd_even (by omega) h4⟩
  exfalso
  have hge1 := beat_add_two_ge j₀
  have hge2 := beat_add_two_ge (j₀ + 2)
  rw [show j₀ + 2 + 2 = j₀ + 4 by omega] at hge2
  have hstep1 : beat j₀ + 4 ≤ beat (j₀ + 2) := by omega
  have hstep2 : beat (j₀ + 2) + 4 ≤ beat (j₀ + 4) := by omega
  have h8 : beat j₀ + 8 ≤ beat (j₀ + 4) := by omega
  have h8r : (beat j₀ : ℝ) + 8 ≤ (beat (j₀ + 4) : ℝ) := by exact_mod_cast h8
  have hlo := lt_beat_add_one j₀
  have hhi := beat_le (j₀ + 4)
  push_cast at hhi
  have h4phi : (7 : ℝ) < 4 * Real.goldenRatio := by linarith
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [Real.goldenRatio] at h4phi
  nlinarith

/-! ### Part 4: Numerical bounds on `6 / π^2` -/

private theorem part4 : (0.6075 : ℝ) < 6 / Real.pi ^ 2 ∧ 6 / Real.pi ^ 2 < (0.6085 : ℝ) := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ### Part 5: Exact density `6 / π^2` -/

/-- Badly approximable property of the golden ratio: `|k - m * φ| ≥ 1 / (4 * m)`. -/
private lemma goldenRatio_badly_approx (m : ℕ) (hm : 0 < m) (k : ℤ) :
    (1 : ℝ) / (4 * (m : ℝ)) ≤ |(k : ℝ) - (m : ℝ) * Real.goldenRatio| := by
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : ((k : ℝ) - (m : ℝ) * Real.goldenRatio) * ((k : ℝ) - (m : ℝ) * ψ) =
      ((k ^ 2 - k * (m : ℤ) - (m : ℤ) ^ 2 : ℤ) : ℝ) := by
    rw [Real.goldenRatio]
    dsimp [ψ]
    push_cast
    nlinarith
  have hne : k ^ 2 - k * (m : ℤ) - (m : ℤ) ^ 2 ≠ 0 := by
    intro hzero
    have hprod0 : ((k : ℝ) - (m : ℝ) * Real.goldenRatio) * ((k : ℝ) - (m : ℝ) * ψ) = 0 := by
      rw [hprod, hzero]; simp
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · have hrat : (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
        push_cast; rw [div_eq_iff hm0]; linarith
      exact Real.goldenRatio_irrational ⟨(k : ℚ) / (m : ℚ), hrat⟩
    · have hrat : (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.goldenConj := by
        rw [Real.goldenConj]
        push_cast; rw [div_eq_iff hm0]; dsimp [ψ] at h2; linarith
      exact Real.goldenConj_irrational ⟨(k : ℚ) / (m : ℚ), hrat⟩
  have hone : (1 : ℝ) ≤ |((k : ℝ) - (m : ℝ) * Real.goldenRatio) * ((k : ℝ) - (m : ℝ) * ψ)| := by
    rw [hprod, ← Int.cast_abs]
    have : (1 : ℤ) ≤ |k ^ 2 - k * (m : ℤ) - (m : ℤ) ^ 2| := Int.one_le_abs hne
    exact_mod_cast this
  rw [abs_mul] at hone
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hbig : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ) * Real.goldenRatio|
  · have h4m : (1 : ℝ) ≤ 4 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (1 : ℝ) / (4 * (m : ℝ)) ≤ 1 := div_le_one_of_le₀ h4m (by positivity)
      _ ≤ |(k : ℝ) - (m : ℝ) * Real.goldenRatio| := hbig
  · push Not at hbig
    have hdiff : (k : ℝ) - (m : ℝ) * ψ =
        ((k : ℝ) - (m : ℝ) * Real.goldenRatio) + (m : ℝ) * Real.sqrt 5 := by
      rw [Real.goldenRatio]; dsimp [ψ]; ring
    have h5lt : Real.sqrt 5 < 3 := by
      have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      nlinarith
    have hψ_le : |(k : ℝ) - (m : ℝ) * ψ| ≤ 4 * (m : ℝ) := by
      rw [hdiff]
      have htri := abs_add_le ((k : ℝ) - (m : ℝ) * Real.goldenRatio) ((m : ℝ) * Real.sqrt 5)
      rw [abs_mul, abs_of_pos hmpos, abs_of_nonneg (Real.sqrt_nonneg 5)] at htri
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg ((k : ℝ) - (m : ℝ) * Real.goldenRatio)]

/-- Count of `x < N` such that `d ∣ x` and `d ∣ beat (x + 1)`. -/
private def divCount (d N : ℕ) : ℕ :=
  ((range N).filter fun x => d ∣ x ∧ d ∣ beat (x + 1)).card

/-- Möbius inversion identity for `primitiveCount N`. -/
private lemma primitiveCount_eq_sum_moebius (N : ℕ) (hN : 1 ≤ N) :
    (primitiveCount N : ℝ) = ∑ d ∈ Icc 1 N, (μ d : ℝ) * (divCount d N : ℝ) := by
  have hstep1 : (primitiveCount N : ℝ) =
      ∑ x ∈ range N, if (beat (x + 1)).Coprime x then (1 : ℝ) else 0 := by
    unfold primitiveCount
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [primitive_iff]
  have hstep2 : ∀ x ∈ range N,
      (if (beat (x + 1)).Coprime x then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 N, if d ∣ x ∧ d ∣ beat (x + 1) then (μ d : ℝ) else 0 := by
    intro x hx
    have hxN : x < N := mem_range.mp hx
    set g := Nat.gcd (beat (x + 1)) x
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x (beat_pos (by omega))
    have hg_le : g ≤ N := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp [g, beat_one]; exact hN
      · exact le_trans (Nat.gcd_le_right _ hxpos) hxN.le
    have hmob : ∑ d ∈ g.divisors, (μ d : ℝ) = if g = 1 then (1 : ℝ) else 0 := by
      have h := ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)
      have happly := congr_arg (fun f : ArithmeticFunction ℝ => f g) h
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b => ((μ : ArithmeticFunction ℝ) a) * ((ζ : ArithmeticFunction ℝ) b))] at happly
      have h1 : ∑ d ∈ g.divisors, ((μ : ArithmeticFunction ℝ) d) * ((ζ : ArithmeticFunction ℝ) (g / d)) =
          ∑ d ∈ g.divisors, (μ d : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : g / d ≠ 0 := by
          have hd_le := Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd)
          exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', hd_le⟩
        simp [ArithmeticFunction.zeta_apply, hd_pos]
      rw [h1] at happly
      simpa [ArithmeticFunction.one_apply] using happly
    have hcop : (beat (x + 1)).Coprime x ↔ g = 1 := Iff.rfl
    simp only [hcop]
    rw [← hmob, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdg, -⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdg hg_pos
      have hd_le : d ≤ N := le_trans (Nat.le_of_dvd hg_pos hdg) hg_le
      have hpair : d ∣ beat (x + 1) ∧ d ∣ x := Nat.dvd_gcd_iff.mp hdg
      exact ⟨⟨hd_pos, hd_le⟩, hpair.2, hpair.1⟩
    · rintro ⟨_, hd2, hd1⟩
      exact ⟨Nat.dvd_gcd hd1 hd2, hg_pos.ne'⟩
  rw [hstep1, Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- For `d ≥ 2`, `divCount d N = 0` whenever `8 * N ≤ d ^ 2`. -/
private lemma divCount_eq_zero_of_sq_ge {d N : ℕ} (hd : 2 ≤ d) (hsq : 8 * N ≤ d ^ 2) :
    divCount d N = 0 := by
  unfold divCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨hdx, hdb⟩
  have hxN : x < N := mem_range.mp hx
  obtain ⟨m, rfl⟩ := hdx
  obtain ⟨k, hk⟩ := hdb
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    rw [mul_zero, zero_add, beat_one] at hk
    have : d ∣ 1 := ⟨k, hk⟩
    have := Nat.le_of_dvd (by omega) this
    omega
  have hlo : (d * k : ℝ) ≤ ((d * m + 1 : ℕ) : ℝ) * Real.goldenRatio := by
    have := beat_le (d * m + 1); rw [hk] at this; exact_mod_cast this
  have hhi : ((d * m + 1 : ℕ) : ℝ) * Real.goldenRatio < (d * k : ℝ) + 1 := by
    have := lt_beat_add_one (d * m + 1); rw [hk] at this; exact_mod_cast this
  push_cast at hlo hhi
  have ⟨hg1, hg2⟩ := goldenRatio_bounds
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have habs : |(k : ℝ) - (m : ℝ) * Real.goldenRatio| < 2 / (d : ℝ) := by
    rw [abs_lt, ← neg_div, div_lt_iff₀ hdpos, lt_div_iff₀ hdpos]
    constructor <;> nlinarith
  have hbad := goldenRatio_badly_approx m hm_pos (k : ℤ)
  push_cast at hbad
  have hdm : (1 : ℝ) / (4 * (m : ℝ)) < 2 / (d : ℝ) := lt_of_le_of_lt hbad habs
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [div_lt_div_iff₀ (by positivity) hdpos] at hdm
  have hd_lt_8m : d < 8 * m := by
    have : (d : ℝ) < 8 * (m : ℝ) := by linarith
    exact_mod_cast this
  have : d ^ 2 < 8 * (d * m) := by nlinarith
  omega

/-- For `d ≥ 2`, `divCount d N ≤ 8 * N / d ^ 2 + 1`. -/
private lemma divCount_le {d N : ℕ} (hd : 2 ≤ d) :
    divCount d N ≤ 8 * N / d ^ 2 + 1 := by
  unfold divCount
  set S := (range N).filter fun x => d ∣ x ∧ d ∣ beat (x + 1)
  have hcard := Finset.card_le_card_of_injOn (f := fun x => 8 * x / d ^ 2)
    (s := S) (t := range (8 * N / d ^ 2 + 1))
    (fun x hx => by
      simp only [Finset.mem_coe, mem_range]
      have hxN : x < N := mem_range.mp (mem_filter.mp hx).1
      have : 8 * x / d ^ 2 ≤ 8 * N / d ^ 2 := Nat.div_le_div_right (by omega)
      omega)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      dsimp only at heq
      by_contra hne
      wlog hlt : x₁ < x₂ generalizing x₁ x₂
      · exact this x₂ hx₂ x₁ hx₁ heq.symm (Ne.symm hne) (by omega)
      obtain ⟨hdx₁, hdb₁⟩ := (mem_filter.mp hx₁).2
      obtain ⟨hdx₂, hdb₂⟩ := (mem_filter.mp hx₂).2
      obtain ⟨m₁, rfl⟩ := hdx₁
      obtain ⟨m₂, rfl⟩ := hdx₂
      obtain ⟨k₁, hk₁⟩ := hdb₁
      obtain ⟨k₂, hk₂⟩ := hdb₂
      have hm_lt : m₁ < m₂ := by nlinarith
      have hlo₁ : (d * k₁ : ℝ) ≤ ((d * m₁ + 1 : ℕ) : ℝ) * Real.goldenRatio := by
        have := beat_le (d * m₁ + 1); rw [hk₁] at this; exact_mod_cast this
      have hhi₁ : ((d * m₁ + 1 : ℕ) : ℝ) * Real.goldenRatio < (d * k₁ : ℝ) + 1 := by
        have := lt_beat_add_one (d * m₁ + 1); rw [hk₁] at this; exact_mod_cast this
      have hlo₂ : (d * k₂ : ℝ) ≤ ((d * m₂ + 1 : ℕ) : ℝ) * Real.goldenRatio := by
        have := beat_le (d * m₂ + 1); rw [hk₂] at this; exact_mod_cast this
      have hhi₂ : ((d * m₂ + 1 : ℕ) : ℝ) * Real.goldenRatio < (d * k₂ : ℝ) + 1 := by
        have := lt_beat_add_one (d * m₂ + 1); rw [hk₂] at this; exact_mod_cast this
      push_cast at hlo₁ hhi₁ hlo₂ hhi₂
      have ⟨hg1, hg2⟩ := goldenRatio_bounds
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have h1_pos : (0 : ℝ) < (k₁ : ℝ) - (m₁ : ℝ) * Real.goldenRatio := by nlinarith
      have h1_lt : (k₁ : ℝ) - (m₁ : ℝ) * Real.goldenRatio < 2 / (d : ℝ) := by
        rw [lt_div_iff₀ hdpos]; nlinarith
      have h2_pos : (0 : ℝ) < (k₂ : ℝ) - (m₂ : ℝ) * Real.goldenRatio := by nlinarith
      have h2_lt : (k₂ : ℝ) - (m₂ : ℝ) * Real.goldenRatio < 2 / (d : ℝ) := by
        rw [lt_div_iff₀ hdpos]; nlinarith
      have hdiff_abs : |(((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) - ((m₂ - m₁ : ℕ) : ℝ) * Real.goldenRatio| <
          2 / (d : ℝ) := by
        have hcast : ((m₂ - m₁ : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm_lt.le
        rw [hcast]
        push_cast
        have heq' : ((k₂ : ℝ) - (k₁ : ℝ)) - ((m₂ : ℝ) - (m₁ : ℝ)) * Real.goldenRatio =
            ((k₂ : ℝ) - (m₂ : ℝ) * Real.goldenRatio) - ((k₁ : ℝ) - (m₁ : ℝ) * Real.goldenRatio) := by
          ring
        rw [heq', abs_lt]
        constructor <;> linarith
      have hbad := goldenRatio_badly_approx (m₂ - m₁) (by omega) ((k₂ : ℤ) - (k₁ : ℤ))
      have hdm : (1 : ℝ) / (4 * ((m₂ - m₁ : ℕ) : ℝ)) < 2 / (d : ℝ) := lt_of_le_of_lt hbad hdiff_abs
      have hmpos : (0 : ℝ) < ((m₂ - m₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ (by positivity) hdpos] at hdm
      have hd_lt : d < 8 * (m₂ - m₁) := by
        have : (d : ℝ) < 8 * ((m₂ - m₁ : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      have hgap : 8 * (d * m₁) + d ^ 2 ≤ 8 * (d * m₂) := by
        have : d ^ 2 < 8 * (d * (m₂ - m₁)) := by nlinarith
        have hmul : d * (m₂ - m₁) = d * m₂ - d * m₁ := Nat.mul_sub_left_distrib d m₂ m₁
        omega
      have hdiv_lt : 8 * (d * m₁) / d ^ 2 < 8 * (d * m₂) / d ^ 2 := by
        have hd2_pos : 0 < d ^ 2 := by positivity
        have h1 : 8 * (d * m₁) / d ^ 2 + 1 = (8 * (d * m₁) + d ^ 2) / d ^ 2 := by
          rw [Nat.add_div_right _ hd2_pos]
        have h2 : (8 * (d * m₁) + d ^ 2) / d ^ 2 ≤ 8 * (d * m₂) / d ^ 2 :=
          Nat.div_le_div_right hgap
        omega
      omega)
  simpa using hcard

/-- Telescoping identity for `∑_{d = D+1}^M (1/(d-1) - 1/d)`. -/
private lemma sum_Icc_telescope (D M : ℕ) (hDM : D + 1 ≤ M) :
    ∑ d ∈ Icc (D + 1) M, ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
      1 / (D : ℝ) - 1 / (M : ℝ) := by
  induction M, hDM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Telescoping bound on `∑_{d = D+1}^M 1 / d^2 ≤ 1 / D`. -/
private lemma sum_inv_sq_le (D M : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc (D + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  have hterm : ∀ d ∈ Icc (D + 1) M,
      (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    have hd2 : 2 ≤ d := by have := (mem_Icc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    rw [hcast]
    have hsub : (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
      field_simp; ring
    rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ d ∈ Icc (D + 1) M, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Icc (D + 1) M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / (D : ℝ) := by
        by_cases hDM : D + 1 ≤ M
        · rw [sum_Icc_telescope D M hDM]
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
        · rw [Icc_eq_empty hDM, sum_empty]
          positivity

/-- Uniform tail bound on `∑_{d = D+1}^N |μ d| * divCount d N`. -/
private lemma tail_sum_bound (D N : ℕ) (hD : 1 ≤ D) :
    |∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)| ≤
      8 * (N : ℝ) / (D : ℝ) + Real.sqrt (8 * (N : ℝ)) := by
  have h1 : |∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)| ≤
      ∑ d ∈ Icc (D + 1) N, (divCount d N : ℝ) := by
    calc |∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)|
        ≤ ∑ d ∈ Icc (D + 1) N, |(μ d : ℝ) * (divCount d N : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc (D + 1) N, (divCount d N : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (divCount d N))]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
              push_cast
              simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
              simp
          nlinarith [Nat.cast_nonneg (α := ℝ) (divCount d N)]
  set M := Nat.sqrt (8 * N)
  have h2 : ∑ d ∈ Icc (D + 1) N, (divCount d N : ℝ) ≤
      ∑ d ∈ Icc (D + 1) M, (8 * (N : ℝ) / (d : ℝ) ^ 2 + 1) := by
    have hsplit : ∑ d ∈ Icc (D + 1) N, (divCount d N : ℝ) =
        ∑ d ∈ (Icc (D + 1) N).filter (fun d => d ≤ M), (divCount d N : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      simp only [mem_filter, not_and, not_le] at hnot
      have hdM : M < d := hnot hd
      have hsq : 8 * N ≤ d ^ 2 := by
        have hle : Nat.sqrt (8 * N) + 1 ≤ d := hdM
        have hpow : (Nat.sqrt (8 * N) + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hle 2
        have hlt2 : 8 * N < (Nat.sqrt (8 * N) + 1) ^ 2 := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (8 * N)
        omega
      have hd2 : 2 ≤ d := by have := (mem_Icc.mp hd).1; omega
      simp [divCount_eq_zero_of_sq_ge hd2 hsq]
    rw [hsplit]
    calc ∑ d ∈ (Icc (D + 1) N).filter (fun d => d ≤ M), (divCount d N : ℝ)
        ≤ ∑ d ∈ Icc (D + 1) M, (divCount d N : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro d hd
          simp only [mem_filter, mem_Icc] at hd ⊢
          exact ⟨hd.1.1, hd.2⟩
      _ ≤ ∑ d ∈ Icc (D + 1) M, (8 * (N : ℝ) / (d : ℝ) ^ 2 + 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd2 : 2 ≤ d := by have := (mem_Icc.mp hd).1; omega
          have hle := divCount_le (d := d) (N := N) hd2
          have hcast : (divCount d N : ℝ) ≤ ((8 * N / d ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hle
          have hdiv : ((8 * N / d ^ 2 : ℕ) : ℝ) ≤ 8 * (N : ℝ) / (d : ℝ) ^ 2 := by
            have := Nat.cast_div_le (m := 8 * N) (n := d ^ 2) (α := ℝ)
            simpa using this
          linarith
  have h3 : ∑ d ∈ Icc (D + 1) M, (8 * (N : ℝ) / (d : ℝ) ^ 2 + 1) ≤
      8 * (N : ℝ) / (D : ℝ) + Real.sqrt (8 * (N : ℝ)) := by
    rw [Finset.sum_add_distrib]
    have ha : ∑ d ∈ Icc (D + 1) M, 8 * (N : ℝ) / (d : ℝ) ^ 2 ≤ 8 * (N : ℝ) / (D : ℝ) := by
      have : ∑ d ∈ Icc (D + 1) M, 8 * (N : ℝ) / (d : ℝ) ^ 2 =
          8 * (N : ℝ) * ∑ d ∈ Icc (D + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [this]
      have hinv := sum_inv_sq_le D M hD
      calc 8 * (N : ℝ) * ∑ d ∈ Icc (D + 1) M, (1 : ℝ) / (d : ℝ) ^ 2
          ≤ 8 * (N : ℝ) * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 8 * (N : ℝ) / (D : ℝ) := by ring
    have hb : ∑ _d ∈ Icc (D + 1) M, (1 : ℝ) ≤ Real.sqrt (8 * (N : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hle : M + 1 - (D + 1) ≤ M := by omega
      have hM : (M : ℝ) ≤ Real.sqrt (8 * (N : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg M) (by positivity)]
        have : M * M ≤ 8 * N := Nat.sqrt_le (8 * N)
        have : (M : ℝ) ^ 2 ≤ (8 * N : ℕ) := by rw [sq]; exact_mod_cast this
        simpa using this
      exact le_trans (by exact_mod_cast hle) hM
    linarith
  linarith

/-! ### Part 5B: Weyl equidistribution on `[0, β)` for irrational `α` -/

/-- Average of a Fourier character `fourier n` along an irrational rotation `m ↦ m * α + γ`. -/
private lemma tendsto_avg_fourier {α : ℝ} (hα : Irrational α) (γ : ℝ) (n : ℤ) :
    Tendsto
      (fun M : ℕ => (1 / (M : ℂ)) *
        ∑ m ∈ range M, fourier (T := (1 : ℝ)) n (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) n (x : AddCircle (1 : ℝ)))) := by
  by_cases hn : n = 0
  · subst hn
    have hint : ∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) 0 (x : AddCircle (1 : ℝ)) = 1 := by
      simp
    rw [hint]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hM0]
  · -- Integral of `fourier n` over `[0, 1]` is `0` for `n ≠ 0`
    have hint : ∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) n (x : AddCircle (1 : ℝ)) = 0 := by
      have hfeq : (fun x : ℝ => fourier (T := (1 : ℝ)) n (x : AddCircle (1 : ℝ))) =
          fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) := by
        ext x
        rw [fourier_coe_apply]
        congr 1; push_cast; ring
      rw [hfeq]
      have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Int.cast_ne_zero.mpr hn
      rw [integral_exp_mul_complex hc]
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
        rw [show 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I n
      simp [hexp1]
    rw [hint]
    -- Geometric sum bound
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hna : (n : ℂ) * (α : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * ((n : ℂ) * (α : ℂ))
            = 2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hnar : (n : ℝ) * α = (k : ℝ) := by
        have := congr_arg Complex.re hna
        simpa using this
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact hα ⟨(k : ℚ) / (n : ℚ), by push_cast; rw [div_eq_iff hn0]; linarith⟩
    have hz_norm : ‖z‖ = 1 := by
      dsimp [z]
      have : 2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ) =
          (((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsum : ∀ M : ℕ,
        ∑ m ∈ range M, fourier (T := (1 : ℝ)) n (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (γ : ℂ)) * ((z ^ M - 1) / (z - 1)) := by
      intro M
      have hterm : ∀ m : ℕ,
          fourier (T := (1 : ℝ)) n (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (γ : ℂ)) * z ^ m := by
        intro m
        rw [fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hz_ne_one]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hz_sub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖z - 1‖))
    refine ⟨max N₀ 1, fun M hM => ?_⟩
    rw [dist_zero_right, hsum M]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hγ_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (γ : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (n : ℂ) * (γ : ℂ) =
          (((2 * Real.pi * (n : ℝ) * γ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnum : ‖z ^ M - 1‖ ≤ 2 := by
      calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
        _ = 2 := by norm_num
    have hbound : ‖(1 / (M : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (γ : ℂ)) *
        ((z ^ M - 1) / (z - 1)))‖ ≤ 2 / ((M : ℝ) * ‖z - 1‖) := by
      rw [norm_mul, norm_mul, norm_div, norm_div, norm_one, Complex.norm_natCast, hγ_norm, one_mul]
      calc (1 / (M : ℝ)) * (‖z ^ M - 1‖ / ‖z - 1‖)
          ≤ (1 / (M : ℝ)) * (2 / ‖z - 1‖) := by
            gcongr
        _ = 2 / ((M : ℝ) * ‖z - 1‖) := by ring
    refine lt_of_le_of_lt hbound ?_
    have hM_gt : 2 / (ε * ‖z - 1‖) < (M : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hM)
    rw [div_lt_iff₀ (by positivity)] at hM_gt ⊢
    nlinarith

/-- Weyl equidistribution for any continuous function `f : C(AddCircle 1, ℂ)`. -/
private lemma tendsto_avg_continuous_complex {α : ℝ} (hα : Irrational α) (γ : ℝ)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto
      (fun M : ℕ => (1 / (M : ℂ)) *
        ∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  -- First prove for any `g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))`
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      Tendsto
        (fun M : ℕ => (1 / (M : ℂ)) *
          ∑ m ∈ range M, g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)))
        atTop (𝓝 (∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ)))) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨n, rfl⟩ := hh
      exact tendsto_avg_fourier hα γ n
    | zero =>
      simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have h1 : ∀ M : ℕ,
          (1 / (M : ℂ)) * ∑ m ∈ range M, (g₁ + g₂) (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) =
          (1 / (M : ℂ)) * ∑ m ∈ range M, g₁ (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) +
          (1 / (M : ℂ)) * ∑ m ∈ range M, g₂ (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) := by
        intro M
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
      have h2 : ∫ x in (0 : ℝ)..1, (g₁ + g₂) (x : AddCircle (1 : ℝ)) =
          (∫ x in (0 : ℝ)..1, g₁ (x : AddCircle (1 : ℝ))) +
          (∫ x in (0 : ℝ)..1, g₂ (x : AddCircle (1 : ℝ))) := by
        have hc1 : Continuous (fun x : ℝ => g₁ (x : AddCircle (1 : ℝ))) :=
          g₁.continuous.comp QuotientAddGroup.continuous_mk
        have hc2 : Continuous (fun x : ℝ => g₂ (x : AddCircle (1 : ℝ))) :=
          g₂.continuous.comp QuotientAddGroup.continuous_mk
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
      simp_rw [h1, h2]
      exact ih₁.add ih₂
    | smul c g₁ _ ih =>
      have h1 : ∀ M : ℕ,
          (1 / (M : ℂ)) * ∑ m ∈ range M, (c • g₁) (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) =
          c * ((1 / (M : ℂ)) * ∑ m ∈ range M, g₁ (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))) := by
        intro M
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      have h2 : ∫ x in (0 : ℝ)..1, (c • g₁) (x : AddCircle (1 : ℝ)) =
          c * ∫ x in (0 : ℝ)..1, g₁ (x : AddCircle (1 : ℝ)) := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      simp_rw [h1, h2]
      exact ih.const_mul c
  -- Now approximate `f` uniformly using `span_fourier_closure_eq_top`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set _) := by
    change f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨g, hg_mem, hfg⟩ := hdense (ε / 3) (by linarith)
  have hfg_pt : ∀ t : AddCircle (1 : ℝ), ‖f t - g t‖ < ε / 3 := by
    intro t
    calc ‖f t - g t‖ = ‖(f - g) t‖ := rfl
      _ ≤ ‖f - g‖ := ContinuousMap.norm_coe_le_norm (f - g) t
      _ = dist f g := (dist_eq_norm f g).symm
      _ < ε / 3 := hfg
  have hlim_g := Metric.tendsto_atTop.mp (hspan g hg_mem) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hlim_g
  refine ⟨max N₀ 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right N₀ 1) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_diff :
      ‖(1 / (M : ℂ)) * ∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) -
       (1 / (M : ℂ)) * ∑ m ∈ range M, g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / (M : ℝ)) * ‖∑ m ∈ range M, (f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) -
            g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)))‖
        ≤ (1 / (M : ℝ)) * ∑ m ∈ range M, ‖f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) -
            g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (1 / (M : ℝ)) * ∑ _m ∈ range M, (ε / 3) := by
          gcongr with m _; exact (hfg_pt _).le
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hint_diff :
      ‖(∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))) -
       (∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ)))‖ ≤ ε / 3 := by
    have hcf : Continuous (fun x : ℝ => f (x : AddCircle (1 : ℝ))) :=
      f.continuous.comp QuotientAddGroup.continuous_mk
    have hcg : Continuous (fun x : ℝ => g (x : AddCircle (1 : ℝ))) :=
      g.continuous.comp QuotientAddGroup.continuous_mk
    rw [← intervalIntegral.integral_sub (hcf.intervalIntegrable 0 1) (hcg.intervalIntegrable 0 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => f (x : AddCircle (1 : ℝ)) - g (x : AddCircle (1 : ℝ)))
      (C := ε / 3) (fun x _ => (hfg_pt (x : AddCircle (1 : ℝ))).le)
    simpa using hle
  have hg_close :
      ‖(1 / (M : ℂ)) * ∑ m ∈ range M, g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) -
       (∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ)))‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hN₀ M (le_trans (le_max_left N₀ 1) hM)
  rw [dist_eq_norm]
  set Af := (1 / (M : ℂ)) * ∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))
  set Ag := (1 / (M : ℂ)) * ∑ m ∈ range M, g (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))
  set If := ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))
  set Ig := ∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ))
  have htri : ‖Af - If‖ ≤ ‖Af - Ag‖ + ‖Ag - Ig‖ + ‖Ig - If‖ := by
    calc ‖Af - If‖ = ‖(Af - Ag) + ((Ag - Ig) + (Ig - If))‖ := by ring_nf
      _ ≤ ‖Af - Ag‖ + ‖(Ag - Ig) + (Ig - If)‖ := norm_add_le _ _
      _ ≤ ‖Af - Ag‖ + (‖Ag - Ig‖ + ‖Ig - If‖) := by gcongr; exact norm_add_le _ _
      _ = ‖Af - Ag‖ + ‖Ag - Ig‖ + ‖Ig - If‖ := by ring
  rw [norm_sub_rev Ig If] at htri
  linarith

/-- Real-valued version of Weyl equidistribution for `f : C(AddCircle 1, ℝ)`. -/
private lemma tendsto_avg_continuous_real {α : ℝ} (hα : Irrational α) (γ : ℝ)
    (f : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto
      (fun M : ℕ => (∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))) / (M : ℝ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  let fc : C(AddCircle (1 : ℝ), ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_avg_continuous_complex hα γ fc)
  have hlim : (∫ x in (0 : ℝ)..1, fc (x : AddCircle (1 : ℝ))).re =
      ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)) := by
    change (∫ x in (0 : ℝ)..1, (f (x : AddCircle (1 : ℝ)) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hlim] at h
  refine h.congr fun M => ?_
  simp only [Function.comp_apply, fc, ContinuousMap.coe_mk]
  rw [← Complex.ofReal_sum, show (1 / (M : ℂ)) * ((∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) : ℝ) : ℂ) =
      (((∑ m ∈ range M, f (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))) / (M : ℝ) : ℝ) : ℂ) by
    push_cast; ring]
  exact Complex.ofReal_re _

/-- Lift of a periodic real function on `[0, 1]` evaluates to `f (Int.fract y)` at `y : AddCircle 1`. -/
private lemma liftIco_coe_eq_fract (f : ℝ → ℝ) (y : ℝ) :
    AddCircle.liftIco (1 : ℝ) 0 f (y : AddCircle (1 : ℝ)) = f (Int.fract y) := by
  have hcoe : (y : AddCircle (1 : ℝ)) = ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    have hsub : -y + Int.fract y = -((⌊y⌋ : ℤ) : ℝ) := by
      unfold Int.fract; ring
    rw [hsub]
    exact ⟨-⌊y⌋, by simp⟩
  rw [hcoe]
  apply AddCircle.liftIco_coe_apply
  simp only [zero_add, Set.mem_Ico]
  exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩

/-- Weyl equidistribution of `Int.fract (m * α + γ) < β` for irrational `α` and `β ∈ (0, 1)`. -/
private lemma tendsto_fract_lt {α : ℝ} (hα : Irrational α) (γ : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto
      (fun M : ℕ => (((range M).filter fun m : ℕ => Int.fract ((m : ℝ) * α + γ) < β).card : ℝ) / (M : ℝ))
      atTop (𝓝 β) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 3) (min (β / 4) ((1 - β) / 4))
  have hδ_pos : 0 < δ := by positivity
  have hδ_ε : δ ≤ ε / 3 := min_le_left _ _
  have hδ_β : 2 * δ < β := by
    have : δ ≤ β / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ_1β : 2 * δ < 1 - β := by
    have : δ ≤ (1 - β) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  -- Lower continuous approximation `f_lo`
  let g_lo : ℝ → ℝ := fun x => max 0 (min 1 (min (x / δ) ((β - x) / δ)))
  have hg_lo_cont : Continuous g_lo := by
    dsimp [g_lo]; fun_prop
  have hg_lo_01 : g_lo 0 = g_lo 1 := by
    dsimp [g_lo]
    have h0 : min (0 / δ) ((β - 0) / δ) = 0 := by
      rw [zero_div]; exact min_eq_left (by positivity)
    have h1 : (β - 1) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    have h1' : min (1 / δ) ((β - 1) / δ) ≤ 0 := le_trans (min_le_right _ _) h1
    have h1'' : min 1 (min (1 / δ) ((β - 1) / δ)) ≤ 0 := le_trans (min_le_right _ _) h1'
    rw [h0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_left h1'', max_self]
  let f_lo : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g_lo, AddCircle.liftIco_zero_continuous hg_lo_01 hg_lo_cont.continuousOn⟩
  -- Upper continuous approximation `f_hi`
  let g_hi : ℝ → ℝ := fun x =>
    max (max 0 (min 1 ((β + δ - x) / δ))) (max 0 (min 1 ((x - (1 - δ)) / δ)))
  have hg_hi_cont : Continuous g_hi := by
    dsimp [g_hi]; fun_prop
  have hg_hi_01 : g_hi 0 = g_hi 1 := by
    dsimp [g_hi]
    have ha0 : 1 ≤ (β + δ - 0) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have hb0 : (0 - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    have ha1 : (β + δ - 1) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    have hb1 : 1 ≤ (1 - (1 - δ)) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have hL : max (max 0 (min 1 ((β + δ - 0) / δ))) (max 0 (min 1 ((0 - (1 - δ)) / δ))) = 1 := by
      rw [min_eq_left ha0, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_left (le_trans (min_le_right _ _) hb0), max_eq_left (by norm_num)]
    have hR : max (max 0 (min 1 ((β + δ - 1) / δ))) (max 0 (min 1 ((1 - (1 - δ)) / δ))) = 1 := by
      rw [max_eq_left (le_trans (min_le_right _ _) ha1), min_eq_left hb1,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num)]
    rw [hL, hR]
  let f_hi : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g_hi, AddCircle.liftIco_zero_continuous hg_hi_01 hg_hi_cont.continuousOn⟩
  -- Pointwise sandwich on `[0, 1)`
  have hlo_le : ∀ x ∈ Set.Ico (0 : ℝ) 1, g_lo x ≤ if x < β then (1 : ℝ) else 0 := by
    intro x _
    dsimp [g_lo]
    split_ifs with hx
    · exact max_le (by norm_num) (min_le_left _ _)
    · have : (β - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      exact max_le le_rfl (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) this))
  have hhi_ge : ∀ x ∈ Set.Ico (0 : ℝ) 1, (if x < β then (1 : ℝ) else 0) ≤ g_hi x := by
    intro x _
    dsimp [g_hi]
    split_ifs with hx
    · have h1 : 1 ≤ (β + δ - x) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      calc (1 : ℝ) = min 1 ((β + δ - x) / δ) := (min_eq_left h1).symm
        _ ≤ max 0 (min 1 ((β + δ - x) / δ)) := le_max_right _ _
        _ ≤ _ := le_max_left _ _
    · exact le_trans (le_max_left 0 _) (le_max_left _ _)
  -- Integral bounds
  have hint_lo_eq : ∫ x in (0 : ℝ)..1, f_lo (x : AddCircle (1 : ℝ)) = ∫ x in (0 : ℝ)..1, g_lo x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hne1 hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx_ico : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hne1⟩
    exact AddCircle.liftIco_coe_apply (f := g_lo) hx_ico
  have hint_hi_eq : ∫ x in (0 : ℝ)..1, f_hi (x : AddCircle (1 : ℝ)) = ∫ x in (0 : ℝ)..1, g_hi x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hne1 hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx_ico : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hne1⟩
    exact AddCircle.liftIco_coe_apply (f := g_hi) hx_ico
  have hint_lo_ge : β - 2 * δ ≤ ∫ x in (0 : ℝ)..1, g_lo x := by
    have hsplit1 : (∫ x in (0 : ℝ)..δ, g_lo x) + (∫ x in δ..1, g_lo x) = ∫ x in (0 : ℝ)..1, g_lo x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_lo_cont.intervalIntegrable 0 δ) (hg_lo_cont.intervalIntegrable δ 1)
    have hsplit2 : (∫ x in δ..(β - δ), g_lo x) + (∫ x in (β - δ)..1, g_lo x) = ∫ x in δ..1, g_lo x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_lo_cont.intervalIntegrable δ (β - δ)) (hg_lo_cont.intervalIntegrable (β - δ) 1)
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..δ, g_lo x :=
      intervalIntegral.integral_nonneg hδ_pos.le fun x _ => le_max_left 0 _
    have hnn3 : 0 ≤ ∫ x in (β - δ)..1, g_lo x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => le_max_left 0 _
    have hmid : ∫ x in δ..(β - δ), g_lo x = β - 2 * δ := by
      have heq : ∀ x ∈ Set.uIcc δ (β - δ), g_lo x = 1 := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        dsimp [g_lo]
        have h1 : 1 ≤ x / δ := by rw [le_div_iff₀ hδ_pos]; linarith [hx.1]
        have h2 : 1 ≤ (β - x) / δ := by rw [le_div_iff₀ hδ_pos]; linarith [hx.2]
        rw [min_eq_left (le_min h1 h2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
      simp; ring
    linarith
  have hint_hi_le : ∫ x in (0 : ℝ)..1, g_hi x ≤ β + 2 * δ := by
    have hsplit1 : (∫ x in (0 : ℝ)..(β + δ), g_hi x) + (∫ x in (β + δ)..1, g_hi x) = ∫ x in (0 : ℝ)..1, g_hi x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_hi_cont.intervalIntegrable 0 (β + δ)) (hg_hi_cont.intervalIntegrable (β + δ) 1)
    have hsplit2 : (∫ x in (β + δ)..(1 - δ), g_hi x) + (∫ x in (1 - δ)..1, g_hi x) = ∫ x in (β + δ)..1, g_hi x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_hi_cont.intervalIntegrable (β + δ) (1 - δ)) (hg_hi_cont.intervalIntegrable (1 - δ) 1)
    have hle_one : ∀ x : ℝ, g_hi x ≤ 1 := fun x =>
      max_le (max_le (by norm_num) (min_le_left _ _)) (max_le (by norm_num) (min_le_left _ _))
    have h1 : ∫ x in (0 : ℝ)..(β + δ), g_hi x ≤ β + δ := by
      calc ∫ x in (0 : ℝ)..(β + δ), g_hi x
          ≤ ∫ _x in (0 : ℝ)..(β + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hg_hi_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hle_one x)
        _ = β + δ := by simp
    have h2 : ∫ x in (β + δ)..(1 - δ), g_hi x = 0 := by
      have heq : ∀ x ∈ Set.uIcc (β + δ) (1 - δ), g_hi x = 0 := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        dsimp [g_hi]
        have ha : (β + δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hδ_pos.le
        have hb : (x - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ_pos.le
        rw [max_eq_left (le_trans (min_le_right _ _) ha),
          max_eq_left (le_trans (min_le_right _ _) hb), max_self]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have h3 : ∫ x in (1 - δ)..1, g_hi x ≤ δ := by
      calc ∫ x in (1 - δ)..1, g_hi x
          ≤ ∫ _x in (1 - δ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hg_hi_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hle_one x)
        _ = δ := by simp
    linarith
  -- Apply Weyl equidistribution to `f_lo` and `f_hi`
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_avg_continuous_real hα γ f_lo) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_avg_continuous_real hα γ f_hi) (ε / 3) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcount : (((range M).filter fun m : ℕ => Int.fract ((m : ℝ) * α + γ) < β).card : ℝ) =
      ∑ m ∈ range M, if Int.fract ((m : ℝ) * α + γ) < β then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  have hlo_avg :
      (∑ m ∈ range M, f_lo (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))) / (M : ℝ) ≤
      (((range M).filter fun m : ℕ => Int.fract ((m : ℝ) * α + γ) < β).card : ℝ) / (M : ℝ) := by
    rw [hcount]
    gcongr with m _
    change AddCircle.liftIco (1 : ℝ) 0 g_lo (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ)) ≤ _
    rw [liftIco_coe_eq_fract]
    exact hlo_le _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hhi_avg :
      (((range M).filter fun m : ℕ => Int.fract ((m : ℝ) * α + γ) < β).card : ℝ) / (M : ℝ) ≤
      (∑ m ∈ range M, f_hi (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))) / (M : ℝ) := by
    rw [hcount]
    gcongr with m _
    change _ ≤ AddCircle.liftIco (1 : ℝ) 0 g_hi (((m : ℝ) * α + γ : ℝ) : AddCircle (1 : ℝ))
    rw [liftIco_coe_eq_fract]
    exact hhi_ge _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h1 := hN₁ M (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hM)
  have h2 := hN₂ M (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hM)
  rw [Real.dist_eq, hint_lo_eq, abs_lt] at h1
  rw [Real.dist_eq, hint_hi_eq, abs_lt] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For fixed `d ≥ 1`, `divCount d N / N → 1 / d ^ 2`. -/
private lemma tendsto_divCount_div (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => (divCount d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  -- Express `divCount d N` in terms of `M = (N + d - 1) / d`
  have hcount : ∀ N : ℕ, divCount d N =
      ((range ((N + d - 1) / d)).filter fun m : ℕ =>
        Int.fract ((m : ℝ) * Real.goldenRatio + Real.goldenRatio / (d : ℝ)) < 1 / (d : ℝ)).card := by
    intro N
    unfold divCount
    refine Finset.card_bij (fun x _ => x / d) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      obtain ⟨hxN, ⟨m, rfl⟩, ⟨k, hk⟩⟩ := hx
      have hdiv : d * m / d = m := Nat.mul_div_right m (by omega)
      rw [hdiv]
      refine ⟨?_, ?_⟩
      · have hle : m + 1 ≤ (N + d - 1) / d := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
          have : (m + 1) * d = d * m + d := by ring
          omega
        omega
      · have hlo : (d * k : ℝ) ≤ ((d * m + 1 : ℕ) : ℝ) * Real.goldenRatio := by
          have := beat_le (d * m + 1); rw [hk] at this; exact_mod_cast this
        have hhi : ((d * m + 1 : ℕ) : ℝ) * Real.goldenRatio < (d * k : ℝ) + 1 := by
          have := lt_beat_add_one (d * m + 1); rw [hk] at this; exact_mod_cast this
        push_cast at hlo hhi
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        set y : ℝ := (m : ℝ) * Real.goldenRatio + Real.goldenRatio / (d : ℝ)
        have hyd : (d : ℝ) * y = ((d : ℝ) * (m : ℝ) + 1) * Real.goldenRatio := by
          dsimp [y]; rw [mul_add, mul_div_cancel₀ _ hdpos.ne']; ring
        have hy_lo : (k : ℝ) ≤ y := by
          rw [← mul_le_mul_iff_right₀ hdpos, hyd]; linarith
        have hy_hi : y < (k : ℝ) + 1 / (d : ℝ) := by
          rw [← mul_lt_mul_iff_right₀ hdpos, hyd, mul_add, mul_one_div_cancel hdpos.ne']; linarith
        have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hdpos.le
        have hfl : ⌊y⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨hy_lo, by linarith⟩
        unfold Int.fract
        rw [hfl]; push_cast; linarith
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨_, ⟨m₁, rfl⟩, _⟩ := mem_filter.mp hx₁
      obtain ⟨_, ⟨m₂, rfl⟩, _⟩ := mem_filter.mp hx₂
      simp only [Nat.mul_div_right _ (by omega : 0 < d)] at heq
      rw [heq]
    · intro m hm
      simp only [mem_filter, mem_range] at hm
      obtain ⟨hmM, hfr⟩ := hm
      refine ⟨d * m, ?_, Nat.mul_div_right m (by omega)⟩
      simp only [mem_filter, mem_range]
      have hdmN : d * m < N := by
        have hle : (m + 1) * d ≤ N + d - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmM
        have : (m + 1) * d = d * m + d := by ring
        omega
      refine ⟨hdmN, dvd_mul_right d m, ?_⟩
      set y : ℝ := (m : ℝ) * Real.goldenRatio + Real.goldenRatio / (d : ℝ)
      have hy_nn : 0 ≤ y := by
        dsimp [y]; positivity [goldenRatio_pos.le]
      set k : ℕ := ⌊y⌋₊
      refine ⟨k, ?_⟩
      rw [beat_eq_iff]
      have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy_nn
      have hy_lt_k1 : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
      have hy_lt : y < (k : ℝ) + 1 / (d : ℝ) := by
        have hfl : ⌊y⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨hk_le, hy_lt_k1⟩
        unfold Int.fract at hfr
        rw [hfl] at hfr
        push_cast at hfr
        linarith
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hyd : (d : ℝ) * y = ((d : ℝ) * (m : ℝ) + 1) * Real.goldenRatio := by
        dsimp [y]; rw [mul_add, mul_div_cancel₀ _ hdpos.ne']; ring
      push_cast
      constructor
      · have := mul_le_mul_of_nonneg_left hk_le hdpos.le
        rw [hyd] at this; linarith
      · have := mul_lt_mul_of_pos_left hy_lt hdpos
        rw [hyd, mul_add, mul_one_div_cancel hdpos.ne'] at this; linarith
  -- Limit of `((N + d - 1) / d : ℝ) / N → 1 / d`
  have hM_div : Tendsto (fun N : ℕ => (((N + d - 1) / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hq_lo : (N : ℝ) / (d : ℝ) ≤ (((N + d - 1) / d : ℕ) : ℝ) := by
      rw [div_le_iff₀ hdpos]
      have h1 : N ≤ d * ((N + d - 1) / d) := by
        have := Nat.div_add_mod (N + d - 1) d
        have hmod : (N + d - 1) % d < d := Nat.mod_lt _ (by omega)
        omega
      have : (N : ℝ) ≤ (d : ℝ) * (((N + d - 1) / d : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hq_hi : (((N + d - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
      have h1 : d * ((N + d - 1) / d) ≤ N + d - 1 := Nat.mul_div_le (N + d - 1) d
      have h2 : (d : ℝ) * (((N + d - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) + (d : ℝ) := by
        have : d * ((N + d - 1) / d) ≤ N + d := by omega
        exact_mod_cast this
      rw [← mul_le_mul_iff_right₀ hdpos]
      field_simp; linarith
    rw [Real.dist_eq, abs_lt]
    have hlo' : (1 : ℝ) / (d : ℝ) ≤ (((N + d - 1) / d : ℕ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      calc (1 : ℝ) / (d : ℝ) * (N : ℝ) = (N : ℝ) / (d : ℝ) := by ring
        _ ≤ _ := hq_lo
    have hhi' : (((N + d - 1) / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) + 1 / (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      calc (((N + d - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := hq_hi
        _ = (1 / (d : ℝ) + 1 / (N : ℝ)) * (N : ℝ) := by field_simp
    have h1N : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have hNgt : 2 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
      rw [div_lt_iff₀ hε] at hNgt
      linarith
    constructor <;> linarith
  -- Case split on `d = 1` vs `2 ≤ d`
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : ∀ N : ℕ, divCount 1 N = N := by
      intro N
      simp [divCount]
    simp_rw [h1]
    simp only [Nat.cast_one, one_pow, div_one]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hN0).symm
  · have hd2 : 2 ≤ d := by omega
    have hβ0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    have hβ1 : (1 : ℝ) / (d : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < d)
    have hweyl := tendsto_fract_lt Real.goldenRatio_irrational (Real.goldenRatio / (d : ℝ)) hβ0 hβ1
    have hM_top : Tendsto (fun N : ℕ => (N + d - 1) / d) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * d, fun N hN => ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hcomp := hweyl.comp hM_top
    have hmul := hcomp.mul hM_div
    have hlim : (1 : ℝ) / (d : ℝ) * (1 / (d : ℝ)) = 1 / (d : ℝ) ^ 2 := by ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Function.comp_apply, hcount N]
    have hMpos : ((N + d - 1) / d : ℕ) ≠ 0 := by
      have : 1 ≤ (N + d - 1) / d := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      omega
    have hM0 : (((N + d - 1) / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos
    exact div_mul_div_cancel₀ hM0

/-! ### Part 5C: `∑' d, μ(d) / d^2 = 6 / π^2` -/

private lemma hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hprod := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two] at hprod
  have hpi0 : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    apply mul_left_cancel₀ hpi0
    rw [hprod]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hsum_c : HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) (6 / (Real.pi : ℂ) ^ 2) := by
    rw [← hL]
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hterm : ∀ d : ℕ, LSeries.term (fun n => (μ n : ℂ)) 2 d = (((μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro d
    by_cases hd : d = 0
    · subst hd; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hd]
      rw [show ((d : ℂ) ^ (2 : ℂ)) = (d : ℂ) ^ (2 : ℕ) by norm_cast]
      push_cast; rfl
  rw [funext hterm] at hsum_c
  have hre := Complex.hasSum_re hsum_c
  have hre' : (fun x : ℕ => ((((μ x : ℝ) / (x : ℝ) ^ 2 : ℝ) : ℂ)).re) =
      fun x : ℕ => (μ x : ℝ) / (x : ℝ) ^ 2 := by
    ext x; exact Complex.ofReal_re _
  rw [hre'] at hre
  have htarget : (6 / (Real.pi : ℂ) ^ 2).re = 6 / Real.pi ^ 2 := by
    rw [show (6 / (Real.pi : ℂ) ^ 2) = (((6 / Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
    exact Complex.ofReal_re _
  rwa [htarget] at hre

private lemma tendsto_sum_moebius_div_sq :
    Tendsto (fun D : ℕ => ∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have h := hasSum_moebius_div_sq.tendsto_sum_nat
  have hshift := h.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun D => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < D + 1)]
  simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero, zero_add]
  rfl

/-! ### Part 5D: Combine everything for `part3` -/

private theorem part3 :
    Tendsto (fun N : ℕ => (primitiveCount N : ℝ) / (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `D ≥ 1` large enough that `|∑_{d=1}^D μ(d)/d^2 - 6/π^2| < ε/3` and `8 / D < ε / 6`
  obtain ⟨D₁, hD₁⟩ := Metric.tendsto_atTop.mp tendsto_sum_moebius_div_sq (ε / 3) (by linarith)
  obtain ⟨D₂, hD₂⟩ := exists_nat_gt (48 / ε)
  set D : ℕ := max (max D₁ D₂) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD_lim : |∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hD₁ D (le_trans (le_max_left D₁ D₂) (le_max_left _ 1))
  have h8D : 8 / (D : ℝ) < ε / 6 := by
    have hDgt : 48 / ε < (D : ℝ) :=
      lt_of_lt_of_le hD₂ (by exact_mod_cast le_trans (le_max_right D₁ D₂) (le_max_left _ 1))
    rw [div_lt_iff₀ (by positivity)] at hDgt ⊢
    linarith
  -- Finite sum limit for fixed `D`
  have hfin : Tendsto
      (fun N : ℕ => ∑ d ∈ Icc 1 D, (μ d : ℝ) * ((divCount d N : ℝ) / (N : ℝ)))
      atTop (𝓝 (∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2)) := by
    have h1 := tendsto_finsetSum (Icc 1 D) fun d hd =>
      (tendsto_divCount_div d (mem_Icc.mp hd).1).const_mul (μ d : ℝ)
    have heq : ∑ d ∈ Icc 1 D, (μ d : ℝ) * (1 / (d : ℝ) ^ 2) =
        ∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun d _ => by ring
    rwa [heq] at h1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfin (ε / 3) (by linarith)
  -- `Real.sqrt (8 * N) / N → 0`
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 * (6 / ε) ^ 2)
  refine ⟨max (max N₁ N₂) (D + 1), fun N hN => ?_⟩
  have hN_ge_D : D ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Split `primitiveCount N / N` at `D`
  have hsplit : (primitiveCount N : ℝ) / (N : ℝ) =
      (∑ d ∈ Icc 1 D, (μ d : ℝ) * ((divCount d N : ℝ) / (N : ℝ))) +
      (∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)) / (N : ℝ) := by
    rw [primitiveCount_eq_sum_moebius N hN1]
    have hIcc : Icc 1 N = Icc 1 D ∪ Icc (D + 1) N := by
      ext d; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 D) (Icc (D + 1) N) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ => by ring
  have hfin_close :
      |∑ d ∈ Icc 1 D, (μ d : ℝ) * ((divCount d N : ℝ) / (N : ℝ)) -
       ∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hN₁ N (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN)
  have htail_close :
      |(∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)) / (N : ℝ)| < ε / 3 := by
    rw [abs_div, abs_of_pos hNpos]
    have htb := tail_sum_bound D N hD1
    have hsqrt : Real.sqrt (8 * (N : ℝ)) / (N : ℝ) < ε / 6 := by
      rw [div_lt_iff₀ hNpos]
      have hNgt : 8 * (6 / ε) ^ 2 < (N : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN)
      have hsq : 8 * (N : ℝ) < (ε / 6 * (N : ℝ)) ^ 2 := by
        have h1 : 8 * (6 / ε) ^ 2 * (ε / 6) ^ 2 = 8 := by field_simp
        have h2 : 8 < (ε / 6) ^ 2 * (N : ℝ) := by
          have := mul_lt_mul_of_pos_right hNgt (by positivity : (0 : ℝ) < (ε / 6) ^ 2)
          linarith
        nlinarith
      calc Real.sqrt (8 * (N : ℝ))
          < Real.sqrt ((ε / 6 * (N : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = ε / 6 * (N : ℝ) := Real.sqrt_sq (by positivity)
    calc |∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)| / (N : ℝ)
        ≤ (8 * (N : ℝ) / (D : ℝ) + Real.sqrt (8 * (N : ℝ))) / (N : ℝ) := by gcongr
      _ = 8 / (D : ℝ) + Real.sqrt (8 * (N : ℝ)) / (N : ℝ) := by field_simp
      _ < ε / 6 + ε / 6 := add_lt_add h8D hsqrt
      _ = ε / 3 := by ring
  rw [Real.dist_eq, hsplit]
  set A := ∑ d ∈ Icc 1 D, (μ d : ℝ) * ((divCount d N : ℝ) / (N : ℝ))
  set B := (∑ d ∈ Icc (D + 1) N, (μ d : ℝ) * (divCount d N : ℝ)) / (N : ℝ)
  set S := ∑ d ∈ Icc 1 D, (μ d : ℝ) / (d : ℝ) ^ 2
  set L := 6 / Real.pi ^ 2
  have htri : |A + B - L| ≤ |A - S| + |S - L| + |B| := by
    calc |A + B - L| = |(A - S) + (S - L) + B| := by ring_nf
      _ ≤ |(A - S) + (S - L)| + |B| := abs_add_le _ _
      _ ≤ |A - S| + |S - L| + |B| := by gcongr; exact abs_add_le _ _
  linarith

end

end OMA.A332938Proof

open OMA.A332938Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a332938.main :=
  ⟨part1, part2, part3, part4⟩
