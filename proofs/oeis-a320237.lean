import OMAStatements.S_oeis_a320237
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Proof of OEIS A320237 Asymptotics

We prove that the coefficients `a(n)` of the generating function
`Product_{m >= 1} ((1 + x^m) / (1 - x^m))^(2 * d(m))` satisfy
`log(a(n)) ~ pi * sqrt(n * log n)` as `n -> infty`.

The proof is purely real and elementary:
1. All power series factors have nonnegative coefficients, yielding Rankin's upper bound
   `log(a(n)) <= t * n + U(t, n)` at `t = pi * sqrt(log n / (4 * n))`, where
   `U(t, N) <= (pi^2 / 2) * (log(1 / t) + 4) / t`.
2. For the lower bound, we pick `t = (1 + eps) * t_n` and `M = floor(C / t)`, and extract
   a single term from the product by choosing the binomial mode `k_m` of `(1 + x^m)^(2 d(m))`
   and the negative-binomial mode `l_m` of `(1 - x^m)^(-2 d(m))` for `1 <= m <= M`, and the
   linear term from `m = n - S_n > M`. All log-prefactor errors are `o(sqrt(n * log n))`.
-/

namespace A320237Proof

open Filter Topology PowerSeries Finset Real

private noncomputable abbrev a := OMA.S_oeis_a320237.a

private noncomputable def g (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

private noncomputable def t_n (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ)))

/-! ### Section 1: Power series algebra and coefficient bounds -/

private def HasNonnegCoeff (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, 0 ≤ PowerSeries.coeff k f

private lemma hasNonnegCoeff_one : HasNonnegCoeff (1 : PowerSeries ℚ) := by
  intro k
  simp [PowerSeries.coeff_one]
  split_ifs <;> norm_num

private lemma hasNonnegCoeff_X_pow (m : ℕ) : HasNonnegCoeff ((PowerSeries.X : PowerSeries ℚ) ^ m) := by
  intro k
  simp [PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private lemma hasNonnegCoeff_add {f g : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) (hg : HasNonnegCoeff g) : HasNonnegCoeff (f + g) := by
  intro k
  rw [map_add]
  exact add_nonneg (hf k) (hg k)

private lemma hasNonnegCoeff_mul {f g : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) (hg : HasNonnegCoeff g) : HasNonnegCoeff (f * g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

private lemma hasNonnegCoeff_pow {f : PowerSeries ℚ} (hf : HasNonnegCoeff f) (N : ℕ) :
    HasNonnegCoeff (f ^ N) := by
  induction N with
  | zero => simpa using hasNonnegCoeff_one
  | succ N ih => rw [pow_succ]; exact hasNonnegCoeff_mul ih hf

private lemma hasNonnegCoeff_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, HasNonnegCoeff (f i)) : HasNonnegCoeff (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNonnegCoeff_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hasNonnegCoeff_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma inv_one_sub_X_pow (m : ℕ) (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ =
      PowerSeries.mk (fun k => if m ∣ k then (1 : ℚ) else 0) := by
  set P : PowerSeries ℚ := PowerSeries.mk (fun k => if m ∣ k then (1 : ℚ) else 0)
  have hmul : (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * P = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    have h1 : PowerSeries.coeff k P = if m ∣ k then (1 : ℚ) else 0 := PowerSeries.coeff_mk k _
    have h2 : PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℚ) ^ m * P) =
        if m ≤ k then PowerSeries.coeff (k - m) P else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
    rw [h2, h1, PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0
      have hnot : ¬ m ≤ 0 := by omega
      simp [hnot]
    · simp only [hk0, ↓reduceIte]
      by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte]
        have hdiv : m ∣ k ↔ m ∣ (k - m) := by
          constructor
          · intro ⟨c, hc⟩
            refine ⟨c - 1, ?_⟩
            have hc1 : 1 ≤ c := by
              by_contra h
              push Not at h
              have : c = 0 := by omega
              rw [this, mul_zero] at hc
              omega
            zify [hmk, hc1]
            linarith
          · intro ⟨c, hc⟩
            refine ⟨c + 1, ?_⟩
            rw [Nat.mul_add, mul_one]
            omega
        by_cases hd : m ∣ k
        · simp [hd, hdiv.mp hd]
        · simp [hd, mt hdiv.mpr hd]
      · simp only [hmk, ↓reduceIte, sub_zero]
        have hndiv : ¬ m ∣ k := by
          intro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hc; exact hk0 hc
          have : m ≤ m * c := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hc0)
          omega
        simp [hndiv]
  have hconst : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
    exact one_ne_zero
  have hinv_mul : (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) = 1 :=
    PowerSeries.inv_mul_cancel _ hconst
  calc
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹
      = (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ * 1 := (mul_one _).symm
    _ = (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * P) := by rw [hmul]
    _ = ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)) * P := by ring
    _ = 1 * P := by rw [hinv_mul]
    _ = P := one_mul P

private lemma hasNonnegCoeff_inv_one_sub_X_pow (m : ℕ) (hm : 1 ≤ m) :
    HasNonnegCoeff ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) := by
  rw [inv_one_sub_X_pow m hm]
  intro k
  rw [PowerSeries.coeff_mk]
  split_ifs <;> norm_num

private lemma hasNonnegCoeff_factor (m : ℕ) (hm : 1 ≤ m) :
    HasNonnegCoeff
      (((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
        (2 * m.divisors.card)) := by
  exact hasNonnegCoeff_pow
    (hasNonnegCoeff_mul (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m))
      (hasNonnegCoeff_inv_one_sub_X_pow m hm)) _

private lemma coeff_mul_ge {f g : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) (hg : HasNonnegCoeff g) (i j : ℕ) :
    PowerSeries.coeff i f * PowerSeries.coeff j g ≤ PowerSeries.coeff (i + j) (f * g) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
    (fun p _ => mul_nonneg (hf p.1) (hg p.2)) hmem

private lemma coeff_prod_ge {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (k : ι → ℕ)
    (hf : ∀ i ∈ s, HasNonnegCoeff (f i)) :
    ∏ i ∈ s, PowerSeries.coeff (k i) (f i) ≤ PowerSeries.coeff (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h2 := coeff_mul_ge (hf i (Finset.mem_insert_self i s))
      (hasNonnegCoeff_prod s f fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (k i) (∑ j ∈ s, k j)
    calc
      PowerSeries.coeff (k i) (f i) * ∏ j ∈ s, PowerSeries.coeff (k j) (f j)
        ≤ PowerSeries.coeff (k i) (f i) * PowerSeries.coeff (∑ j ∈ s, k j) (∏ j ∈ s, f j) :=
          mul_le_mul_of_nonneg_left h1 (hf i (Finset.mem_insert_self i s) (k i))
      _ ≤ PowerSeries.coeff (k i + ∑ j ∈ s, k j) (f i * ∏ j ∈ s, f j) := h2

private lemma one_le_prod_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    (1 : ℚ) ≤ ∏ i ∈ s, f i := by
  have h1 : (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
  rw [h1]
  exact Finset.prod_le_prod (fun _ _ => zero_le_one) hf

private lemma coeff_one_add_X_pow_pow_ge (m N k : ℕ) (hm : 1 ≤ m) (hk : k ≤ N) :
    (Nat.choose N k : ℚ) ≤ PowerSeries.coeff (m * k) ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ N) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hterm : ∀ j : ℕ,
      PowerSeries.coeff (m * k) (((PowerSeries.X : PowerSeries ℚ) ^ m) ^ j * (Nat.choose N j : PowerSeries ℚ)) =
      if m * k = m * j then (Nat.choose N j : ℚ) else 0 := by
    intro j
    rw [← pow_mul, ← map_natCast (PowerSeries.C (R := ℚ)),
      mul_comm ((PowerSeries.X : PowerSeries ℚ) ^ (m * j)), PowerSeries.coeff_C_mul_X_pow]
  have hnonneg : ∀ j ∈ Finset.range (N + 1),
      0 ≤ PowerSeries.coeff (m * k) (((PowerSeries.X : PowerSeries ℚ) ^ m) ^ j * (Nat.choose N j : PowerSeries ℚ)) := by
    intro j _
    rw [hterm j]
    split_ifs <;> positivity
  have hle := Finset.single_le_sum hnonneg hmem
  rw [hterm k, if_pos rfl] at hle
  exact hle

private lemma sum_choose_hockey (N l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), Nat.choose (N + j) j = Nat.choose (N + 1 + l) l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    have h : N + 1 + (l + 1) = (N + 1 + l) + 1 := by omega
    rw [h, Nat.choose_succ_succ]
    have h2 : N + (l + 1) = N + 1 + l := by omega
    rw [h2, add_comm]

private lemma coeff_inv_one_sub_X_pow_pow_ge (m N : ℕ) (hm : 1 ≤ m) :
    ∀ l : ℕ, (Nat.choose (N + l) l : ℚ) ≤
      PowerSeries.coeff (m * l) (((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^ (N + 1)) := by
  induction N with
  | zero =>
    intro l
    simp only [zero_add, pow_one, Nat.choose_self, Nat.cast_one]
    rw [inv_one_sub_X_pow m hm, PowerSeries.coeff_mk]
    simp [dvd_mul_right]
  | succ N ih =>
    intro l
    rw [pow_succ, PowerSeries.coeff_mul]
    set P := (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹
    have hP : HasNonnegCoeff P := hasNonnegCoeff_inv_one_sub_X_pow m hm
    have hPN : HasNonnegCoeff (P ^ (N + 1)) := hasNonnegCoeff_pow hP (N + 1)
    let φ : ℕ → ℕ × ℕ := fun j => (m * j, m * (l - j))
    have hinj : Set.InjOn φ (Finset.range (l + 1)) := by
      intro j₁ _ j₂ _ heq
      have h1 : m * j₁ = m * j₂ := congrArg Prod.fst heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hsub : (Finset.range (l + 1)).image φ ⊆ Finset.HasAntidiagonal.antidiagonal (m * l) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [φ]
      rw [← mul_add, Nat.add_sub_of_le hjl]
    calc
      (Nat.choose (N + 1 + l) l : ℚ)
        = ∑ j ∈ Finset.range (l + 1), (Nat.choose (N + j) j : ℚ) := by
          rw [← Nat.cast_sum, sum_choose_hockey]
      _ ≤ ∑ j ∈ Finset.range (l + 1),
            PowerSeries.coeff (m * j) (P ^ (N + 1)) * PowerSeries.coeff (m * (l - j)) P := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : PowerSeries.coeff (m * (l - j)) P = 1 := by
            dsimp [P]
            rw [inv_one_sub_X_pow m hm, PowerSeries.coeff_mk]
            simp [dvd_mul_right]
          rw [h2, mul_one]
          exact ih j
      _ = ∑ p ∈ (Finset.range (l + 1)).image φ,
            PowerSeries.coeff p.1 (P ^ (N + 1)) * PowerSeries.coeff p.2 P := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * l),
            PowerSeries.coeff p.1 (P ^ (N + 1)) * PowerSeries.coeff p.2 P := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            mul_nonneg (hPN p.1) (hP p.2)

private lemma constantCoeff_factor (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff 0
      (((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
        (2 * m.divisors.card)) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_mul, map_add, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero, one_mul]
  have h1 : PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, inv_one_sub_X_pow m hm, PowerSeries.coeff_mk]
    simp
  rw [h1, one_pow]

private lemma coeff_self_factor_ge_one (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℚ) ≤ PowerSeries.coeff r
      (((1 + (PowerSeries.X : PowerSeries ℚ) ^ r) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ r)⁻¹) ^
        (2 * r.divisors.card)) := by
  rw [mul_pow]
  have hd : 1 ≤ r.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hN : 1 ≤ 2 * r.divisors.card := by omega
  have h1 : (Nat.choose (2 * r.divisors.card) 1 : ℚ) ≤
      PowerSeries.coeff (r * 1) ((1 + (PowerSeries.X : PowerSeries ℚ) ^ r) ^ (2 * r.divisors.card)) :=
    coeff_one_add_X_pow_pow_ge r (2 * r.divisors.card) 1 hr hN
  have h2 : PowerSeries.coeff 0 (((1 - (PowerSeries.X : PowerSeries ℚ) ^ r)⁻¹) ^ (2 * r.divisors.card)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    have h0 : PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries ℚ) ^ r)⁻¹) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, inv_one_sub_X_pow r hr, PowerSeries.coeff_mk]
      simp
    rw [h0, one_pow]
  have hmul := coeff_mul_ge
    (hasNonnegCoeff_pow (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow r)) (2 * r.divisors.card))
    (hasNonnegCoeff_pow (hasNonnegCoeff_inv_one_sub_X_pow r hr) (2 * r.divisors.card)) r 0
  rw [add_zero, h2, mul_one] at hmul
  rw [mul_one, Nat.choose_one_right] at h1
  have hge : (1 : ℚ) ≤ (2 * r.divisors.card : ℕ) := by exact_mod_cast hN
  exact le_trans hge (le_trans h1 hmul)

private lemma a_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < ((a n : ℚ) : ℝ) := by
  have h1 : (1 : ℚ) ≤ a n := by
    unfold a OMA.S_oeis_a320237.a
    let f : ℕ → PowerSeries ℚ := fun m =>
      ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
        (2 * m.divisors.card)
    let k : ℕ → ℕ := fun m => if m = n then n else 0
    have hsum : ∑ m ∈ Finset.Icc 1 n, k m = n := by
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_Icc, hn]
    have hge := coeff_prod_ge (Finset.Icc 1 n) f k (fun m hm => hasNonnegCoeff_factor m (Finset.mem_Icc.mp hm).1)
    rw [hsum] at hge
    refine le_trans ?_ hge
    refine one_le_prod_rat (Finset.Icc 1 n) (fun m => PowerSeries.coeff (k m) (f m)) fun m hm => ?_
    by_cases hmn : m = n
    · subst hmn
      simp only [k, ↓reduceIte]
      exact coeff_self_factor_ge_one m hn
    · simp only [k, hmn, ↓reduceIte]
      rw [constantCoeff_factor m (Finset.mem_Icc.mp hm).1]
  have h1r : (1 : ℝ) ≤ ((a n : ℚ) : ℝ) := by exact_mod_cast h1
  linarith

private lemma single_term_lower_bound (n M : ℕ) (k l : ℕ → ℕ)
    (hMn : M < n)
    (hk : ∀ m ∈ Finset.Icc 1 M, k m ≤ 2 * m.divisors.card)
    (hS : (∑ m ∈ Finset.Icc 1 M, m * (k m + l m)) + M < n) :
    ∏ m ∈ Finset.Icc 1 M,
      (Nat.choose (2 * m.divisors.card) (k m) : ℝ) *
      (Nat.choose (2 * m.divisors.card + l m - 1) (l m) : ℝ)
      ≤ ((a n : ℚ) : ℝ) := by
  set S := ∑ m ∈ Finset.Icc 1 M, m * (k m + l m)
  set r := n - S
  have hrM : M < r := by omega
  have hrn : r ≤ n := Nat.sub_le n S
  have hr1 : 1 ≤ r := by omega
  let f : ℕ → PowerSeries ℚ := fun m =>
    ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
      (2 * m.divisors.card)
  let deg : ℕ → ℕ := fun m =>
    if m ∈ Finset.Icc 1 M then m * (k m + l m) else if m = r then r else 0
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (le_of_lt hMn)
  have hr_mem : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
  have hr_not_M : r ∉ Finset.Icc 1 M := by
    intro h; have := (Finset.mem_Icc.mp h).2; omega
  have hsum : ∑ m ∈ Finset.Icc 1 n, deg m = n := by
    have hsplit : ∑ m ∈ Finset.Icc 1 n, deg m =
        (∑ m ∈ Finset.Icc 1 M, deg m) + ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, deg m :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    rw [hsplit]
    have h1 : ∑ m ∈ Finset.Icc 1 M, deg m = S := by
      refine Finset.sum_congr rfl fun m hm => by simp only [deg, hm, ↓reduceIte]
    have h2 : ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, deg m = r := by
      have hrm : r ∈ Finset.Icc 1 n \ Finset.Icc 1 M := Finset.mem_sdiff.mpr ⟨hr_mem, hr_not_M⟩
      have hcongr : ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, deg m =
          ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, (if m = r then r else 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hnot : m ∉ Finset.Icc 1 M := (Finset.mem_sdiff.mp hm).2
        simp only [deg, hnot, ↓reduceIte]
      rw [hcongr, Finset.sum_ite_eq', if_pos hrm]
    rw [h1, h2]
    dsimp [r]
    omega
  have hq : ∏ m ∈ Finset.Icc 1 M,
      (Nat.choose (2 * m.divisors.card) (k m) : ℚ) *
      (Nat.choose (2 * m.divisors.card + l m - 1) (l m) : ℚ) ≤ a n := by
    unfold a OMA.S_oeis_a320237.a
    have hge := coeff_prod_ge (Finset.Icc 1 n) f deg
      (fun m hm => hasNonnegCoeff_factor m (Finset.mem_Icc.mp hm).1)
    rw [hsum] at hge
    refine le_trans ?_ hge
    rw [← Finset.prod_sdiff hsub, mul_comm]
    have hrest : (1 : ℚ) ≤ ∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m) := by
      refine one_le_prod_rat _ _ fun m hm => ?_
      have h1m : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
      have hnot : m ∉ Finset.Icc 1 M := (Finset.mem_sdiff.mp hm).2
      simp only [deg, hnot, ↓reduceIte]
      by_cases hmr : m = r
      · rw [if_pos hmr, hmr]
        exact coeff_self_factor_ge_one r hr1
      · simp only [hmr, ↓reduceIte]
        rw [constantCoeff_factor m h1m]
    have hmain : ∏ m ∈ Finset.Icc 1 M,
        (Nat.choose (2 * m.divisors.card) (k m) : ℚ) *
        (Nat.choose (2 * m.divisors.card + l m - 1) (l m) : ℚ) ≤
        ∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m) := by
      refine Finset.prod_le_prod (fun m _ => by positivity) fun m hm => ?_
      simp only [deg, hm, ↓reduceIte]
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      set N := 2 * m.divisors.card
      have hN1 : 1 ≤ N := by omega
      have h1 := coeff_one_add_X_pow_pow_ge m N (k m) hm1 (hk m hm)
      have h2 := coeff_inv_one_sub_X_pow_pow_ge m (N - 1) hm1 (l m)
      have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      have hN_eq2 : N - 1 + l m = N + l m - 1 := by omega
      rw [hN_eq, hN_eq2] at h2
      have hmul := coeff_mul_ge
        (hasNonnegCoeff_pow (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m)) N)
        (hasNonnegCoeff_pow (hasNonnegCoeff_inv_one_sub_X_pow m hm1) N)
        (m * k m) (m * l m)
      rw [← mul_add, ← mul_pow] at hmul
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by
        exact hasNonnegCoeff_pow (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m)) N _)) hmul
    have hmain_nn : 0 ≤ ∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m) :=
      Finset.prod_nonneg fun m hm => hasNonnegCoeff_factor m (Finset.mem_Icc.mp hm).1 _
    calc
      ∏ m ∈ Finset.Icc 1 M,
          (Nat.choose (2 * m.divisors.card) (k m) : ℚ) *
          (Nat.choose (2 * m.divisors.card + l m - 1) (l m) : ℚ)
        ≤ (∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m)) * 1 := by
          rw [mul_one]; exact hmain
      _ ≤ (∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m)) *
          (∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (deg m) (f m)) :=
          mul_le_mul_of_nonneg_left hrest hmain_nn
  exact_mod_cast hq

/-! ### Truncated evaluation and Rankin upper bound -/

private noncomputable def evalTrunc (n : ℕ) (x : ℝ) (f : PowerSeries ℚ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k f : ℚ) : ℝ) * x ^ k

private lemma evalTrunc_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {f : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) : 0 ≤ evalTrunc n x f := by
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (pow_nonneg hx k)
  exact_mod_cast hf k

private lemma coeff_mul_pow_le_evalTrunc (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {f : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) :
    ((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n ≤ evalTrunc n x f := by
  unfold evalTrunc
  refine Finset.single_le_sum (f := fun k => ((PowerSeries.coeff k f : ℚ) : ℝ) * x ^ k)
    (fun k _ => mul_nonneg (by exact_mod_cast hf k) (pow_nonneg hx k))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma evalTrunc_mul_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {f g : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) (hg : HasNonnegCoeff g) :
    evalTrunc n x (f * g) ≤ evalTrunc n x f * evalTrunc n x g := by
  unfold evalTrunc
  rw [Finset.sum_mul_sum]
  have h1 : ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (f * g) : ℚ) : ℝ) * x ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (((PowerSeries.coeff p.1 f : ℚ) : ℝ) * x ^ p.1) *
          (((PowerSeries.coeff p.2 g : ℚ) : ℝ) * x ^ p.2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Rat.cast_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  rw [h1]
  let S := (Finset.range (n + 1)).biUnion Finset.HasAntidiagonal.antidiagonal
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) Finset.HasAntidiagonal.antidiagonal := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Finset.HasAntidiagonal.antidiagonal k₁) (Finset.HasAntidiagonal.antidiagonal k₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂))
  rw [← Finset.sum_biUnion hdisj]
  have hsub : S ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    mul_nonneg (mul_nonneg (by exact_mod_cast hf p.1) (pow_nonneg hx p.1))
      (mul_nonneg (by exact_mod_cast hg p.2) (pow_nonneg hx p.2))

private lemma evalTrunc_pow_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {f : PowerSeries ℚ}
    (hf : HasNonnegCoeff f) (N : ℕ) :
    evalTrunc n x (f ^ N) ≤ (evalTrunc n x f) ^ N := by
  induction N with
  | zero =>
    unfold evalTrunc
    rw [pow_zero, pow_zero]
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro k _ hk; simp [PowerSeries.coeff_one, hk]
    · intro h; exact absurd h0 h
  | succ N ih =>
    rw [pow_succ, pow_succ]
    calc
      evalTrunc n x (f ^ N * f)
        ≤ evalTrunc n x (f ^ N) * evalTrunc n x f :=
          evalTrunc_mul_le n hx (hasNonnegCoeff_pow hf N) hf
      _ ≤ (evalTrunc n x f) ^ N * evalTrunc n x f :=
          mul_le_mul_of_nonneg_right ih (evalTrunc_nonneg n hx hf)

private lemma evalTrunc_prod_le {ι : Type*} (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (s : Finset ι) (f : ι → PowerSeries ℚ) (hf : ∀ i ∈ s, HasNonnegCoeff (f i)) :
    evalTrunc n x (∏ i ∈ s, f i) ≤ ∏ i ∈ s, evalTrunc n x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    simpa [pow_zero] using evalTrunc_pow_le n hx hasNonnegCoeff_one 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    calc
      evalTrunc n x (f i * ∏ j ∈ s, f j)
        ≤ evalTrunc n x (f i) * evalTrunc n x (∏ j ∈ s, f j) :=
          evalTrunc_mul_le n hx (hf i (Finset.mem_insert_self i s))
            (hasNonnegCoeff_prod s f fun j hj => hf j (Finset.mem_insert_of_mem hj))
      _ ≤ evalTrunc n x (f i) * ∏ j ∈ s, evalTrunc n x (f j) :=
          mul_le_mul_of_nonneg_left
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
            (evalTrunc_nonneg n hx (hf i (Finset.mem_insert_self i s)))

private lemma evalTrunc_one_add_X_pow_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    evalTrunc n x (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ≤ 1 + x ^ m := by
  unfold evalTrunc
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ((PowerSeries.coeff k (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) : ℚ) : ℝ) * x ^ k =
      (if k = 0 then (1 : ℝ) else 0) + (if k = m then x ^ m else 0) := by
    intro k _
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, Rat.cast_add, add_mul]
    congr 1
    · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hs1 : ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
  have hs2 : ∑ k ∈ Finset.range (n + 1), (if k = m then x ^ m else 0) ≤ x ^ m := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hx m
  linarith

private lemma evalTrunc_inv_one_sub_X_pow_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    evalTrunc n x ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ≤ 1 / (1 - x ^ m) := by
  unfold evalTrunc
  rw [inv_one_sub_X_pow m hm]
  have hterm : ∑ k ∈ Finset.range (n + 1),
      ((PowerSeries.coeff k (PowerSeries.mk fun k => if m ∣ k then (1 : ℚ) else 0) : ℚ) : ℝ) * x ^ k =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => m ∣ k), x ^ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [hterm]
  have hsub : (Finset.range (n + 1)).filter (fun k => m ∣ k) ⊆
      (Finset.range (n + 1)).image (fun j => m * j) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, ⟨j, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    rw [Finset.mem_range] at hkr ⊢
    have : j ≤ m * j := Nat.le_mul_of_pos_left j (by omega)
    omega
  have hinj : Set.InjOn (fun j => m * j) (Finset.range (n + 1)) := by
    intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hle1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => m ∣ k), x ^ k ≤
      ∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j := by
    calc
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => m ∣ k), x ^ k
        ≤ ∑ k ∈ (Finset.range (n + 1)).image (fun j => m * j), x ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _
      _ = ∑ j ∈ Finset.range (n + 1), x ^ (m * j) := Finset.sum_image hinj
      _ = ∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j := by
          refine Finset.sum_congr rfl fun j _ => pow_mul x m j
  have hq_lt : x ^ m < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hq_ne : x ^ m ≠ 1 := ne_of_lt hq_lt
  have hgeom : ∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j =
      (1 - (x ^ m) ^ (n + 1)) / (1 - x ^ m) := by
    rw [geom_sum_eq hq_ne]
    field_simp
    ring
  rw [hgeom] at hle1
  refine le_trans hle1 ?_
  have hpos : 0 < 1 - x ^ m := sub_pos.mpr hq_lt
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (pow_nonneg hx0 m) (n + 1)]) hpos.le

private noncomputable def U (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N,
    2 * (m.divisors.card : ℝ) *
      Real.log ((1 + Real.exp (-t * m)) / (1 - Real.exp (-t * m)))

private lemma rankin_upper_bound (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.log ((a n : ℚ) : ℝ) ≤ t * (n : ℝ) + U t n := by
  set x := Real.exp (-t)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod : ((a n : ℚ) : ℝ) * x ^ n ≤
      ∏ m ∈ Finset.Icc 1 n, ((1 + x ^ m) / (1 - x ^ m)) ^ (2 * m.divisors.card) := by
    unfold a OMA.S_oeis_a320237.a
    let f : ℕ → PowerSeries ℚ := fun m =>
      ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
        (2 * m.divisors.card)
    have hf : ∀ m ∈ Finset.Icc 1 n, HasNonnegCoeff (f m) :=
      fun m hm => hasNonnegCoeff_factor m (Finset.mem_Icc.mp hm).1
    calc
      ((PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, f m) : ℚ) : ℝ) * x ^ n
        ≤ evalTrunc n x (∏ m ∈ Finset.Icc 1 n, f m) :=
          coeff_mul_pow_le_evalTrunc n hx0.le (hasNonnegCoeff_prod _ _ hf)
      _ ≤ ∏ m ∈ Finset.Icc 1 n, evalTrunc n x (f m) :=
          evalTrunc_prod_le n hx0.le _ f hf
      _ ≤ ∏ m ∈ Finset.Icc 1 n, ((1 + x ^ m) / (1 - x ^ m)) ^ (2 * m.divisors.card) := by
          refine Finset.prod_le_prod (fun m hm => evalTrunc_nonneg n hx0.le (hf m hm)) fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hfac := evalTrunc_pow_le n hx0.le
            (hasNonnegCoeff_mul (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m))
              (hasNonnegCoeff_inv_one_sub_X_pow m hm1)) (2 * m.divisors.card)
          refine le_trans hfac ?_
          refine pow_le_pow_left₀ (evalTrunc_nonneg n hx0.le
            (hasNonnegCoeff_mul (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m))
              (hasNonnegCoeff_inv_one_sub_X_pow m hm1))) ?_ _
          calc
            evalTrunc n x ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) *
                (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹)
              ≤ evalTrunc n x (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) *
                evalTrunc n x ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) :=
                  evalTrunc_mul_le n hx0.le
                    (hasNonnegCoeff_add hasNonnegCoeff_one (hasNonnegCoeff_X_pow m))
                    (hasNonnegCoeff_inv_one_sub_X_pow m hm1)
            _ ≤ (1 + x ^ m) * (1 / (1 - x ^ m)) :=
                  mul_le_mul (evalTrunc_one_add_X_pow_le n m hm1 hx0.le)
                    (evalTrunc_inv_one_sub_X_pow_le n m hm1 hx0.le hx1)
                    (evalTrunc_nonneg n hx0.le (hasNonnegCoeff_inv_one_sub_X_pow m hm1))
                    (by positivity)
            _ = (1 + x ^ m) / (1 - x ^ m) := by ring
  have hpos_lhs : 0 < ((a n : ℚ) : ℝ) * x ^ n := mul_pos (a_pos n hn) (pow_pos hx0 n)
  have hlog := Real.log_le_log hpos_lhs hprod
  rw [Real.log_mul (ne_of_gt (a_pos n hn)) (ne_of_gt (pow_pos hx0 n)), Real.log_pow,
    Real.log_exp] at hlog
  have hlog_prod : Real.log (∏ m ∈ Finset.Icc 1 n, ((1 + x ^ m) / (1 - x ^ m)) ^ (2 * m.divisors.card)) =
      U t n := by
    rw [Real.log_prod]
    · unfold U
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Real.log_pow]
      have hxm : x ^ m = Real.exp (-t * m) := by
        dsimp [x]; rw [← Real.exp_nat_mul]; ring_nf
      rw [hxm]
      push_cast
      ring
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hxm_lt : x ^ m < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
      exact ne_of_gt (pow_pos (div_pos (by positivity) (sub_pos.mpr hxm_lt)) _)
  rw [hlog_prod] at hlog
  linarith

/-! ### Section 2: Elementary real, harmonic, and divisor inequalities -/

private lemma hasSum_odd_inv_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have hzeta := hasSum_zeta_two
  have heven_fun : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) =
      fun k : ℕ => (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    ext k; push_cast; ring
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    rw [heven_fun]
    have h1 := hzeta.mul_left ((1 : ℝ) / 4)
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rwa [hval] at h1
  have hodd_summ : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)
      hzeta.summable ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast; linarith
  have heq : (∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) +
      (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
    rw [← hzeta.tsum_eq]
    exact tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      heven.summable hodd_summ
  have hodd_val : ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    linarith [heven.tsum_eq]
  have hodd_has : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
    rw [← hodd_val]; exact hodd_summ.hasSum
  have hfun_eq : (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) =
      fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
    ext j; push_cast; rfl
  rwa [hfun_eq] at hodd_has

private lemma harmonic_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0; simp
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hlog : (1 : ℝ) / ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 1) - Real.log (K : ℝ) := by
        have hposK : (0 : ℝ) < K := by exact_mod_cast hK1
        have hposK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
        have hle := Real.log_le_sub_one_of_pos (div_pos hposK hposK1)
        rw [Real.log_div hposK.ne' hposK1.ne'] at hle
        have : (K : ℝ) / ((K : ℝ) + 1) - 1 = -(1 / ((K : ℝ) + 1)) := by field_simp; ring
        linarith
      push_cast
      linarith [ih hK1]

private lemma harmonic_lower (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos)
    rw [Real.log_div hpos2.ne' hpos.ne'] at hlog
    have hdiff : ((K : ℝ) + 2) / ((K : ℝ) + 1) - 1 = 1 / ((K : ℝ) + 1) := by field_simp; ring
    have hK2 : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
    rw [hK2]
    push_cast
    linarith

private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) := by
      have hpos : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((M + 1 : ℕ) : ℝ) ^ 2 = (M : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq2 : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
      have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith
    linarith

private lemma inv_exp_sub_one_ge {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ 1 / (Real.exp x - 1) := by
  have hexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show 1 / x - 1 = (1 - x) / x by field_simp, div_le_div_iff₀ hx hexp]
  linarith

private lemma two_sinh_ge {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
  let f : ℝ → ℝ := fun y => Real.exp y - Real.exp (-y) - 2 * y
  have hderiv : ∀ y : ℝ, HasDerivAt f (Real.exp y + Real.exp (-y) - 2) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have h3 : HasDerivAt f (Real.exp y - (-Real.exp (-y)) - 2) y :=
      ((Real.hasDerivAt_exp y).sub h1).sub h2
    have hval : Real.exp y - (-Real.exp (-y)) - 2 = Real.exp y + Real.exp (-y) - 2 := by ring
    rwa [hval] at h3
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hderiv y).deriv]
      have hsq : 0 ≤ (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := sq_nonneg _
      have hexp : (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 = Real.exp y + Real.exp (-y) - 2 := by
        have h1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
          rw [← Real.exp_add, add_halves]
        have h2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      linarith
  have h0 : f 0 ≤ f (x / 2) := hmono (by simp) (by show (0 : ℝ) ≤ x / 2; linarith) (by linarith)
  dsimp [f] at h0
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma exp_div_exp_sub_one_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp x / (Real.exp x - 1) ^ 2 ≤ 1 / x ^ 2 := by
  have hexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [div_le_div_iff₀ (sq_pos_of_pos hexp) (sq_pos_of_pos hx), one_mul]
  have hsinh := two_sinh_ge hx.le
  have hmul : x * Real.exp (x / 2) ≤ Real.exp x - 1 := by
    calc
      x * Real.exp (x / 2)
        ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (x / 2) :=
          mul_le_mul_of_nonneg_right hsinh (Real.exp_pos _).le
      _ = Real.exp (x / 2) * Real.exp (x / 2) - Real.exp (-(x / 2)) * Real.exp (x / 2) := by ring
      _ = Real.exp x - 1 := by
          rw [← Real.exp_add, ← Real.exp_add, add_halves, neg_add_cancel, Real.exp_zero]
  have hsq : (x * Real.exp (x / 2)) ^ 2 ≤ (Real.exp x - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have heq : (x * Real.exp (x / 2)) ^ 2 = x ^ 2 * Real.exp x := by
    rw [mul_pow, sq (Real.exp (x / 2)), ← Real.exp_add, add_halves]
  linarith

private lemma exp_sub_one_ge_half_exp {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x / 2 ≤ Real.exp x - 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hex : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr hx
  linarith

private lemma sum_mul_geom {q : ℝ} (hq : q ≠ 1) (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, (b : ℝ) * q ^ b =
      (q - q ^ (B + 1) * ((B : ℝ) * (1 - q) + 1)) / (1 - q) ^ 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : B + 1 ∉ Finset.Icc 1 B := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hne : (1 - q) ≠ 0 := sub_ne_zero.mpr hq.symm
    push_cast
    field_simp
    ring

private lemma sum_divisors_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) * f m =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) * f m =
      ∑ m ∈ Finset.Icc 1 N, ∑ a ∈ m.divisors, f m := by
    refine Finset.sum_congr rfl fun m _ => by simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, a⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hm, ha⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hdvd : a ∣ m := Nat.dvd_of_mem_divisors ha
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hmN
    have hb1 : 1 ≤ m / a := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hbN : m / a ≤ N / a := Nat.div_le_div_right hmN
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩
  · intro ⟨m₁, a₁⟩ hp₁ ⟨m₂, a₂⟩ hp₂ heq
    have ha : a₁ = a₂ := congrArg Sigma.fst heq
    have hb : m₁ / a₁ = m₂ / a₂ := by
      simpa using congrArg Sigma.snd heq
    have hd₁ : a₁ ∣ m₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).2
    have hd₂ : a₂ ∣ m₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).2
    have hm : m₁ = m₂ := by
      calc m₁ = a₁ * (m₁ / a₁) := (Nat.mul_div_cancel' hd₁).symm
        _ = a₁ * (m₂ / a₂) := by rw [hb]
        _ = a₂ * (m₂ / a₂) := by rw [ha]
        _ = m₂ := Nat.mul_div_cancel' hd₂
    exact Sigma.ext hm (heq_of_eq ha)
  · intro ⟨a, b⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbN : b ≤ N / a := (Finset.mem_Icc.mp hb).2
    have habN : a * b ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hbN |> fun h => by rwa [mul_comm] at h
    have hab0 : a * b ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr hab0
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hab1, habN⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right a b, hab0⟩⟩
    · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left b (by omega)))
  · intro ⟨m, a⟩ hp
    have hd : a ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
    exact congrArg f (Nat.mul_div_cancel' hd).symm

private lemma sum_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have h1 := sum_divisors_mul M (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  rw [h1]
  calc
    ∑ a ∈ Finset.Icc 1 M, ((M / a + 1 - 1 : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        rw [Nat.add_sub_cancel]
        exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_upper M hM) (by positivity)

/-! ### Section 3: Bounds on L_fin, L1_fin, U, and V -/

private noncomputable def L_fin (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) * Real.exp (-s * m)

private noncomputable def L1_fin (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-s * m)

private noncomputable def V (t : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M,
    4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m))

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, q ^ b ≤ q / (1 - q) := by
  have h1 : ∑ b ∈ Finset.Icc 1 B, q ^ b = q * ∑ j ∈ Finset.range B, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
    · intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_Icc.mp hb₁).1
      have h2 := (Finset.mem_Icc.mp hb₂).1
      omega
    · intro j hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)⟩, by omega⟩
    · intro b hb
      have h1 := (Finset.mem_Icc.mp hb).1
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  rw [h1, geom_sum_eq (ne_of_lt hq1)]
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 ≤ q ^ B := pow_nonneg hq0.le B
  have h2 : (q ^ B - 1) / (q - 1) = (1 - q ^ B) / (1 - q) := by
    have : q - 1 = -(1 - q) := by ring
    rw [this, div_neg]; ring
  rw [h2]
  calc
    q * ((1 - q ^ B) / (1 - q)) = (q * (1 - q ^ B)) / (1 - q) := by ring
    _ ≤ q / (1 - q) := div_le_div_of_nonneg_right (by nlinarith) hpos.le

private lemma L_fin_upper (N : ℕ) {s : ℝ} (hs : 0 < s) :
    L_fin N s ≤ (1 / s) * (max 0 (Real.log (1 / s)) + 4) := by
  unfold L_fin
  rw [sum_divisors_mul]
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) ≤
        1 / (Real.exp (s * a) - 1) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
    set q := Real.exp (-(s * (a : ℝ)))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrew : ∑ b ∈ Finset.Icc 1 (N / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ Finset.Icc 1 (N / a), q ^ b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [q]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hrew]
    refine le_trans (sum_geom_Icc_le hq0 hq1 (N / a)) ?_
    have heq : q / (1 - q) = 1 / (Real.exp (s * a) - 1) := by
      dsimp [q]
      have hpos : Real.exp (s * a) ≠ 0 := (Real.exp_pos _).ne'
      have h1 : 1 - Real.exp (-(s * a)) ≠ 0 := (sub_pos.mpr hq1).ne'
      have h2 : Real.exp (s * a) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsa)).ne'
      rw [Real.exp_neg]
      field_simp
    rw [heq]
  refine le_trans (Finset.sum_le_sum hinner) ?_
  set K := ⌊1 / s⌋₊
  have hsplit : ∑ a ∈ Finset.Icc 1 N, 1 / (Real.exp (s * a) - 1) =
      (∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K), 1 / (Real.exp (s * a) - 1)) +
      (∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K), 1 / (Real.exp (s * a) - 1)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hpart1 : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K), 1 / (Real.exp (s * a) - 1) ≤
      (1 / s) * (max 0 (Real.log (1 / s)) + 1) := by
    by_cases hK0 : K = 0
    · have hempty : (Finset.Icc 1 N).filter (fun a => a ≤ K) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha; have := (Finset.mem_Icc.mp ha).1; omega
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
      positivity
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hsub : (Finset.Icc 1 N).filter (fun a => a ≤ K) ⊆ Finset.Icc 1 K := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha1, ha2⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha1).1, ha2⟩
      calc
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K), 1 / (Real.exp (s * a) - 1)
          ≤ ∑ a ∈ Finset.Icc 1 K, 1 / (Real.exp (s * a) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => by
              have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
              have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
              exact div_nonneg zero_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsa)).le
        _ ≤ ∑ a ∈ Finset.Icc 1 K, 1 / (s * a) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
            exact one_div_le_one_div_of_le hsa (by linarith [Real.add_one_le_exp (s * a)])
        _ = (1 / s) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (1 / s) * (Real.log (K : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_upper K hK1) (by positivity)
        _ ≤ (1 / s) * (max 0 (Real.log (1 / s)) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hKle : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
            have hlogle : Real.log (K : ℝ) ≤ Real.log (1 / s) :=
              Real.log_le_log (by exact_mod_cast hK1) hKle
            linarith [le_max_right (0 : ℝ) (Real.log (1 / s))]
  have hpart2 : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K), 1 / (Real.exp (s * a) - 1) ≤
      3 / s := by
    have hterm : ∀ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K),
        1 / (Real.exp (s * a) - 1) ≤ 2 * Real.exp (-s * a) := by
      intro a ha
      have hgt : K < a := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
      have h1 : 1 / s < (a : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (1 / s)) (by exact_mod_cast hgt)
      have hsa : 1 ≤ s * (a : ℝ) := by
        have := (div_lt_iff₀ hs).mp h1
        linarith
      have hge := exp_sub_one_ge_half_exp hsa
      have hpos : 0 < Real.exp (s * a) / 2 := by positivity
      calc
        1 / (Real.exp (s * a) - 1) ≤ 1 / (Real.exp (s * a) / 2) :=
          one_div_le_one_div_of_le hpos hge
        _ = 2 * Real.exp (-s * a) := by
          rw [show -s * a = -(s * a) by ring, Real.exp_neg]; field_simp
    calc
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K), 1 / (Real.exp (s * a) - 1)
        ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K), 2 * Real.exp (-s * a) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ a ∈ Finset.Icc 1 N, 2 * Real.exp (-s * a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * ∑ a ∈ Finset.Icc 1 N, (Real.exp (-s)) ^ a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 2 * (Real.exp (-s) / (1 - Real.exp (-s))) :=
          mul_le_mul_of_nonneg_left
            (sum_geom_Icc_le (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)) N) (by norm_num)
      _ = 2 / (Real.exp s - 1) := by
          have h1 : 1 - Real.exp (-s) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
          have h2 : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
          rw [Real.exp_neg]; field_simp
      _ ≤ 2 / s := div_le_div_of_nonneg_left (by norm_num) hs (by linarith [Real.add_one_le_exp s])
      _ ≤ 3 / s := by gcongr; norm_num
  have hcomb : (1 / s) * (max 0 (Real.log (1 / s)) + 1) + 3 / s =
      (1 / s) * (max 0 (Real.log (1 / s)) + 4) := by ring
  linarith

private lemma L_fin_lower (M : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hM : 2 / s ≤ M) :
    (1 - Real.exp (-s * M / 2)) * (1 / s) * (Real.log (1 / s) - 1) ≤ L_fin M s := by
  unfold L_fin
  rw [sum_divisors_mul]
  set K := ⌊1 / s⌋₊
  have hK1 : 1 ≤ K := Nat.floor_pos.mpr (by rw [one_le_div hs]; linarith)
  have hKM2 : 2 * K ≤ M := by
    have h1 : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have h2 : (2 * K : ℝ) ≤ M := by linarith [show (2 : ℝ) * (1 / s) = 2 / s by ring]
    exact_mod_cast h2
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (by omega)
  have hnonneg : ∀ a ∈ Finset.Icc 1 M,
      0 ≤ ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) :=
    fun a _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnonneg a ha)
  have hinner : ∀ a ∈ Finset.Icc 1 K,
      (1 - Real.exp (-s * M / 2)) * (1 / (s * a) - 1) ≤
        ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
    have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
    set q := Real.exp (-(s * (a : ℝ)))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrew : ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) =
        (1 - q ^ (M / a)) / (Real.exp (s * a) - 1) := by
      have h1 : ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-s * ((a * b : ℕ) : ℝ)) =
          q * ∑ j ∈ Finset.range (M / a), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
        · intro b hb; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega)
        · intro b₁ hb₁ b₂ hb₂ heq; have := (Finset.mem_Icc.mp hb₁).1; have := (Finset.mem_Icc.mp hb₂).1; omega
        · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)⟩, by omega⟩
        · intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          dsimp [q]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          have : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hb1).symm
          push_cast; rw [this]; ring
      rw [h1, geom_sum_eq (ne_of_lt hq1)]
      have hne1 : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
      have hne2 : Real.exp (s * a) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsa)).ne'
      have hne3 : 1 - Real.exp (s * a) ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hsa]
      dsimp [q]
      rw [Real.exp_neg]
      field_simp
      ring
    rw [hrew]
    have haM : 2 * a ≤ M := by omega
    have hdiv_ge : (M : ℝ) / 2 ≤ (a : ℝ) * ((M / a : ℕ) : ℝ) := by
      have hmod : a * (M / a) + M % a = M := Nat.div_add_mod M a
      have hrem : M % a < a := Nat.mod_lt M (by omega)
      have hnat : M ≤ 2 * (a * (M / a)) := by omega
      have hreal : (M : ℝ) ≤ 2 * ((a : ℝ) * ((M / a : ℕ) : ℝ)) := by exact_mod_cast hnat
      linarith
    have hqpow : q ^ (M / a) ≤ Real.exp (-s * M / 2) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : -s * (M : ℝ) / 2 = -s * ((M : ℝ) / 2) := by ring
      rw [this]
      nlinarith
    have hfac1 : 0 ≤ 1 - Real.exp (-s * M / 2) := by
      have : Real.exp (-s * M / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hsa1 : s * (a : ℝ) ≤ 1 := by
      have h1 : (a : ℝ) ≤ 1 / s := le_trans (by exact_mod_cast haK) (Nat.floor_le (by positivity))
      exact (le_div_iff₀' hs).mp h1
    have hfac2 : 0 ≤ 1 / (s * a) - 1 := by
      rw [sub_nonneg, one_le_div hsa]; exact hsa1
    calc
      (1 - Real.exp (-s * M / 2)) * (1 / (s * a) - 1)
        ≤ (1 - q ^ (M / a)) * (1 / (Real.exp (s * a) - 1)) :=
          mul_le_mul (by linarith) (inv_exp_sub_one_ge hsa) hfac2 (by linarith)
      _ = (1 - q ^ (M / a)) / (Real.exp (s * a) - 1) := by ring
  refine le_trans ?_ (Finset.sum_le_sum hinner)
  rw [← Finset.mul_sum]
  have hfac1 : 0 ≤ 1 - Real.exp (-s * M / 2) := by
    have : Real.exp (-s * M / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hsum_ge : (1 / s) * (Real.log (1 / s) - 1) ≤ ∑ a ∈ Finset.Icc 1 K, (1 / (s * a) - 1) := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (s * a) = (1 / s) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have h2 : ∑ _a ∈ Finset.Icc 1 K, (1 : ℝ) = (K : ℝ) := by simp
    rw [h1, h2]
    have hlog : Real.log (1 / s) ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_le_log (by positivity) (Nat.lt_floor_add_one (1 / s)).le
    have hharm := le_trans hlog (harmonic_lower K)
    have hKle : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ 1 / s by positivity)
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_ge hfac1

private lemma L1_fin_upper (N : ℕ) {s : ℝ} (hs : 0 < s) :
    L1_fin N s ≤ (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 5) := by
  unfold L1_fin
  have hrew : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-s * m) =
      ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) * ((m : ℝ) * Real.exp (-s * m)) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew, sum_divisors_mul]
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) ≤
        (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
    set q := Real.exp (-(s * (a : ℝ)))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : ∑ b ∈ Finset.Icc 1 (N / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) =
        (a : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) * q ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [q]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h1, sum_mul_geom (ne_of_lt hq1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnonneg : 0 ≤ q ^ (N / a + 1) * (((N / a : ℕ) : ℝ) * (1 - q) + 1) := by
      have : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
      positivity
    have hle : (q - q ^ (N / a + 1) * (((N / a : ℕ) : ℝ) * (1 - q) + 1)) / (1 - q) ^ 2 ≤
        q / (1 - q) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    refine le_trans hle ?_
    have heq : q / (1 - q) ^ 2 = Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2 := by
      dsimp [q]
      have hne1 : 1 - Real.exp (-(s * a)) ≠ 0 := (sub_pos.mpr hq1).ne'
      have hne2 : Real.exp (s * a) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsa)).ne'
      rw [Real.exp_neg]
      field_simp
    rw [heq]
  refine le_trans (Finset.sum_le_sum hinner) ?_
  set K := ⌊1 / s⌋₊
  have hsplit : ∑ a ∈ Finset.Icc 1 N, (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) =
      (∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K),
        (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2)) +
      (∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K),
        (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hpart1 : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K),
      (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) ≤
      (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 1) := by
    by_cases hK0 : K = 0
    · have hempty : (Finset.Icc 1 N).filter (fun a => a ≤ K) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha; have := (Finset.mem_Icc.mp ha).1; omega
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
      positivity
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hsub : (Finset.Icc 1 N).filter (fun a => a ≤ K) ⊆ Finset.Icc 1 K := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha1, ha2⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha1).1, ha2⟩
      calc
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a ≤ K),
            (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * (1 / (s * a) ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            exact mul_le_mul_of_nonneg_left
              (exp_div_exp_sub_one_sq_le (mul_pos hs (by exact_mod_cast ha1))) (by positivity)
        _ = (1 / s ^ 2) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by have := (Finset.mem_Icc.mp ha).1; omega)
            have hs0 : s ≠ 0 := hs.ne'
            field_simp
        _ ≤ (1 / s ^ 2) * (Real.log (K : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_upper K hK1) (by positivity)
        _ ≤ (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hKle : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
            have hlogle : Real.log (K : ℝ) ≤ Real.log (1 / s) :=
              Real.log_le_log (by exact_mod_cast hK1) hKle
            linarith [le_max_right (0 : ℝ) (Real.log (1 / s))]
  have hpart2 : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K),
      (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) ≤ 4 / s ^ 2 := by
    have hterm : ∀ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K),
        (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2) ≤ 4 * (a : ℝ) * Real.exp (-s * a) := by
      intro a ha
      have hgt : K < a := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
      have h1 : 1 / s < (a : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (1 / s)) (by exact_mod_cast hgt)
      have hsa : 1 ≤ s * (a : ℝ) := by have := (div_lt_iff₀ hs).mp h1; linarith
      have hge := exp_sub_one_ge_half_exp hsa
      have hsq : (Real.exp (s * a) / 2) ^ 2 ≤ (Real.exp (s * a) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hdiv : Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2 ≤ 4 * Real.exp (-s * a) := by
        calc
          Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2
            ≤ Real.exp (s * a) / (Real.exp (s * a) / 2) ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
          _ = 4 * Real.exp (-s * a) := by
              rw [show -s * a = -(s * a) by ring, Real.exp_neg]
              have : Real.exp (s * a) ≠ 0 := (Real.exp_pos _).ne'
              field_simp; norm_num
      nlinarith
    calc
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K),
          (a : ℝ) * (Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2)
        ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => ¬ a ≤ K), 4 * (a : ℝ) * Real.exp (-s * a) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ a ∈ Finset.Icc 1 N, 4 * (a : ℝ) * Real.exp (-s * a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 4 * ∑ a ∈ Finset.Icc 1 N, (a : ℝ) * (Real.exp (-s)) ^ a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 4 * (Real.exp s / (Real.exp s - 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          set q := Real.exp (-s)
          have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          rw [sum_mul_geom (ne_of_lt hq1)]
          have hnonneg : 0 ≤ q ^ (N + 1) * ((N : ℝ) * (1 - q) + 1) := by
            have : 0 ≤ 1 - q := (sub_pos.mpr hq1).le; positivity
          have hle : (q - q ^ (N + 1) * ((N : ℝ) * (1 - q) + 1)) / (1 - q) ^ 2 ≤ q / (1 - q) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          refine le_trans hle ?_
          have heq : q / (1 - q) ^ 2 = Real.exp s / (Real.exp s - 1) ^ 2 := by
            dsimp [q]
            have hne1 : 1 - Real.exp (-s) ≠ 0 := (sub_pos.mpr hq1).ne'
            have hne2 : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
            rw [Real.exp_neg]; field_simp
          rw [heq]
      _ ≤ 4 * (1 / s ^ 2) := mul_le_mul_of_nonneg_left (exp_div_exp_sub_one_sq_le hs) (by norm_num)
      _ = 4 / s ^ 2 := by ring
  have hcomb : (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 1) + 4 / s ^ 2 =
      (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 5) := by ring
  linarith

private lemma L1_fin_lower (M : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (hM : 2 / s ≤ M) (hfac : 2 * Real.exp (-s * M / 4) ≤ 1) :
    (1 - 2 * Real.exp (-s * M / 4)) * (1 / s ^ 2) * (Real.log (1 / s) - 2) ≤ L1_fin M s := by
  unfold L1_fin
  have hrew : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-s * m) =
      ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) * ((m : ℝ) * Real.exp (-s * m)) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew, sum_divisors_mul]
  set K := ⌊1 / s⌋₊
  have hK1 : 1 ≤ K := Nat.floor_pos.mpr (by rw [one_le_div hs]; linarith)
  have hKM2 : 2 * K ≤ M := by
    have h1 : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have h2 : (2 * K : ℝ) ≤ M := by linarith [show (2 : ℝ) * (1 / s) = 2 / s by ring]
    exact_mod_cast h2
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (by omega)
  have hnonneg : ∀ a ∈ Finset.Icc 1 M,
      0 ≤ ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) :=
    fun a _ => Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnonneg a ha)
  have hfac1 : 0 ≤ 1 - 2 * Real.exp (-s * M / 4) := by linarith
  have hinner : ∀ a ∈ Finset.Icc 1 K,
      (1 - 2 * Real.exp (-s * M / 4)) * ((a : ℝ) * (1 / (s * a) - 1) ^ 2) ≤
        ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
    have hsa : 0 < s * (a : ℝ) := mul_pos hs (by exact_mod_cast ha1)
    set q := Real.exp (-(s * (a : ℝ)))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) =
        (a : ℝ) * ((q / (1 - q) ^ 2) * (1 - q ^ (M / a) * (((M / a : ℕ) : ℝ) * (1 - q) + 1))) := by
      have hsum : ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-s * ((a * b : ℕ) : ℝ)) =
          (a : ℝ) * ∑ b ∈ Finset.Icc 1 (M / a), (b : ℝ) * q ^ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp [q]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [hsum, sum_mul_geom (ne_of_lt hq1)]
      congr 1
      rw [pow_succ']
      ring
    rw [h1]
    have haM : 2 * a ≤ M := by omega
    have hdiv_ge : (M : ℝ) / 2 ≤ (a : ℝ) * ((M / a : ℕ) : ℝ) := by
      have hmod : a * (M / a) + M % a = M := Nat.div_add_mod M a
      have hrem : M % a < a := Nat.mod_lt M (by omega)
      have hnat : M ≤ 2 * (a * (M / a)) := by omega
      have hreal : (M : ℝ) ≤ 2 * ((a : ℝ) * ((M / a : ℕ) : ℝ)) := by exact_mod_cast hnat
      linarith
    set u := ((M / a : ℕ) : ℝ) * (s * (a : ℝ))
    have hu_ge : s * (M : ℝ) / 2 ≤ u := by
      dsimp [u]
      have : s * (M : ℝ) / 2 = s * ((M : ℝ) / 2) := by ring
      rw [this]
      nlinarith
    have hu0 : 0 ≤ u := by positivity
    have h1q : 1 - q ≤ s * (a : ℝ) := by
      dsimp [q]
      linarith [Real.add_one_le_exp (-(s * (a : ℝ)))]
    have htail : q ^ (M / a) * (((M / a : ℕ) : ℝ) * (1 - q) + 1) ≤ 2 * Real.exp (-s * M / 4) := by
      have hqpow : q ^ (M / a) = Real.exp (-u) := by
        dsimp [q, u]; rw [← Real.exp_nat_mul]; ring_nf
      rw [hqpow]
      have hstep1 : ((M / a : ℕ) : ℝ) * (1 - q) + 1 ≤ u + 1 := by
        dsimp [u]
        have : ((M / a : ℕ) : ℝ) * (1 - q) ≤ ((M / a : ℕ) : ℝ) * (s * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left h1q (by positivity)
        linarith
      have hstep2 : u + 1 ≤ 2 * Real.exp (u / 2) := by
        linarith [Real.add_one_le_exp (u / 2)]
      calc
        Real.exp (-u) * (((M / a : ℕ) : ℝ) * (1 - q) + 1)
          ≤ Real.exp (-u) * (2 * Real.exp (u / 2)) :=
            mul_le_mul_of_nonneg_left (le_trans hstep1 hstep2) (Real.exp_pos _).le
        _ = 2 * Real.exp (-(u / 2)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-s * M / 4) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            linarith
    have hq_ge : (1 / (s * a) - 1) ^ 2 ≤ q / (1 - q) ^ 2 := by
      have heq : q / (1 - q) ^ 2 = Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2 := by
        dsimp [q]
        have hne1 : 1 - Real.exp (-(s * a)) ≠ 0 := (sub_pos.mpr hq1).ne'
        have hne2 : Real.exp (s * a) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsa)).ne'
        rw [Real.exp_neg]; field_simp
      rw [heq]
      have hsa1 : s * (a : ℝ) ≤ 1 := by
        have hle : (a : ℝ) ≤ 1 / s := le_trans (by exact_mod_cast haK) (Nat.floor_le (by positivity))
        exact (le_div_iff₀' hs).mp hle
      have hnn : 0 ≤ 1 / (s * a) - 1 := by rw [sub_nonneg, one_le_div hsa]; exact hsa1
      have hsq : (1 / (s * a) - 1) ^ 2 ≤ (1 / (Real.exp (s * a) - 1)) ^ 2 :=
        pow_le_pow_left₀ hnn (inv_exp_sub_one_ge hsa) 2
      have hexp1 : (1 : ℝ) ≤ Real.exp (s * a) := Real.one_le_exp hsa.le
      calc
        (1 / (s * a) - 1) ^ 2 ≤ 1 / (Real.exp (s * a) - 1) ^ 2 := by
          simpa [div_pow] using hsq
        _ ≤ Real.exp (s * a) / (Real.exp (s * a) - 1) ^ 2 :=
          div_le_div_of_nonneg_right hexp1 (sq_nonneg _)
    calc
      (1 - 2 * Real.exp (-s * M / 4)) * ((a : ℝ) * (1 / (s * a) - 1) ^ 2)
        = (a : ℝ) * ((1 / (s * a) - 1) ^ 2 * (1 - 2 * Real.exp (-s * M / 4))) := by ring
      _ ≤ (a : ℝ) * ((q / (1 - q) ^ 2) * (1 - q ^ (M / a) * (((M / a : ℕ) : ℝ) * (1 - q) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hq_ge (by linarith) hfac1 (by positivity)
  refine le_trans ?_ (Finset.sum_le_sum hinner)
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hfac1
  have hsum_ge : (1 / s ^ 2) * (Real.log (1 / s) - 2) ≤
      ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * (1 / (s * a) - 1) ^ 2 := by
    have hpt : ∀ a ∈ Finset.Icc 1 K,
        (1 / s ^ 2) * ((1 : ℝ) / a) - 2 / s ≤ (a : ℝ) * (1 / (s * a) - 1) ^ 2 := by
      intro a ha
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by have := (Finset.mem_Icc.mp ha).1; omega)
      have heq : (a : ℝ) * (1 / (s * a) - 1) ^ 2 = (1 / s ^ 2) * ((1 : ℝ) / a) - 2 / s + a := by
        field_simp; ring
      rw [heq]; linarith [show (0 : ℝ) ≤ a by positivity]
    refine le_trans ?_ (Finset.sum_le_sum hpt)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ _a ∈ Finset.Icc 1 K, (2 / s) = (K : ℝ) * (2 / s) := by simp
    rw [h2]
    have hlog : Real.log (1 / s) ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_le_log (by positivity) (Nat.lt_floor_add_one (1 / s)).le
    have hharm := le_trans hlog (harmonic_lower K)
    have hKle : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ 1 / s ^ 2 by positivity)
    have hKmul : (K : ℝ) * (2 / s) ≤ 2 / s ^ 2 := by
      calc (K : ℝ) * (2 / s) ≤ (1 / s) * (2 / s) := mul_le_mul_of_nonneg_right hKle (by positivity)
        _ = 2 / s ^ 2 := by ring
    have heq2 : (1 / s ^ 2) * (Real.log (1 / s) - 2) = (1 / s ^ 2) * Real.log (1 / s) - 2 / s ^ 2 := by ring
    linarith
  exact hsum_ge

private lemma U_eq_tsum (N : ℕ) {t : ℝ} (ht : 0 < t) :
    U t N = 4 * ∑' j : ℕ, (1 / (2 * (j : ℝ) + 1)) * L_fin N ((2 * (j : ℝ) + 1) * t) := by
  unfold U L_fin
  have hsumm : ∀ m ∈ Finset.Icc 1 N,
      HasSum (fun j : ℕ => 4 * (1 / (2 * (j : ℝ) + 1)) * (m.divisors.card : ℝ) *
        Real.exp (-((2 * (j : ℝ) + 1) * t) * m))
        (2 * (m.divisors.card : ℝ) * Real.log ((1 + Real.exp (-t * m)) / (1 - Real.exp (-t * m)))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    set u := Real.exp (-t * m)
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
    have habs : |u| < 1 := by rwa [abs_of_pos hu0]
    have hs := (Real.hasSum_log_sub_log_of_abs_lt_one habs).mul_left (2 * (m.divisors.card : ℝ))
    rw [← Real.log_div (by linarith) (by linarith)] at hs
    have hfun : (fun j : ℕ => 2 * (m.divisors.card : ℝ) * ((2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1))) =
        fun j : ℕ => 4 * (1 / (2 * (j : ℝ) + 1)) * (m.divisors.card : ℝ) *
          Real.exp (-((2 * (j : ℝ) + 1) * t) * m) := by
      ext j
      have hpow : u ^ (2 * j + 1) = Real.exp (-((2 * (j : ℝ) + 1) * t) * m) := by
        dsimp [u]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [hpow]; ring
    rwa [hfun] at hs
  have hsum_all := hasSum_sum hsumm
  rw [← hsum_all.tsum_eq, ← tsum_mul_left]
  congr 1
  ext j
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma U_upper (N : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    U t N ≤ (Real.pi ^ 2 / 2) * (Real.log (1 / t) + 4) / t := by
  rw [U_eq_tsum N ht]
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
  have hterm : ∀ j : ℕ,
      (1 / (2 * (j : ℝ) + 1)) * L_fin N ((2 * (j : ℝ) + 1) * t) ≤
        ((Real.log (1 / t) + 4) / t) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
    intro j
    have hjpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hs : 0 < (2 * (j : ℝ) + 1) * t := mul_pos hjpos ht
    have hL := L_fin_upper N hs
    have hlog_le : max 0 (Real.log (1 / ((2 * (j : ℝ) + 1) * t))) ≤ Real.log (1 / t) := by
      refine max_le hlog0 (Real.log_le_log (by positivity) ?_)
      rw [div_le_div_iff₀ hs ht]
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
      nlinarith
    calc
      (1 / (2 * (j : ℝ) + 1)) * L_fin N ((2 * (j : ℝ) + 1) * t)
        ≤ (1 / (2 * (j : ℝ) + 1)) * ((1 / ((2 * (j : ℝ) + 1) * t)) * (Real.log (1 / t) + 4)) := by
          refine mul_le_mul_of_nonneg_left (le_trans hL ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((Real.log (1 / t) + 4) / t) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
          have : 2 * (j : ℝ) + 1 ≠ 0 := hjpos.ne'
          field_simp
  have hsumm_rhs : Summable (fun j : ℕ => ((Real.log (1 / t) + 4) / t) * (1 / (2 * (j : ℝ) + 1) ^ 2)) :=
    hasSum_odd_inv_sq.summable.mul_left _
  have hsumm_lhs : Summable (fun j : ℕ => (1 / (2 * (j : ℝ) + 1)) * L_fin N ((2 * (j : ℝ) + 1) * t)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) hterm hsumm_rhs
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hle := hsumm_lhs.tsum_le_tsum hterm hsumm_rhs
  rw [tsum_mul_left, hasSum_odd_inv_sq.tsum_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have heq : 4 * (((Real.log (1 / t) + 4) / t) * (Real.pi ^ 2 / 8)) =
      (Real.pi ^ 2 / 2) * (Real.log (1 / t) + 4) / t := by ring
  linarith

private lemma U_lower (M J : ℕ) {t : ℝ} (hJ : 1 ≤ J) (ht : 0 < t)
    (htJ : (2 * (J : ℝ) + 1) * t ≤ 1 / 2) (hM : 2 / t ≤ M) :
    4 * (1 - Real.exp (-t * M / 2)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t ≤ U t M := by
  rw [U_eq_tsum M ht]
  have hsumm : Summable (fun j : ℕ => (1 / (2 * (j : ℝ) + 1)) * L_fin M ((2 * (j : ℝ) + 1) * t)) := by
    have ht1 : t ≤ 1 := by
      have : (1 : ℝ) ≤ 2 * (J : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ J by positivity]
      nlinarith
    have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)) (fun j => ?_)
      (hasSum_odd_inv_sq.summable.mul_left ((Real.log (1 / t) + 4) / t))
    have hjpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hs : 0 < (2 * (j : ℝ) + 1) * t := mul_pos hjpos ht
    have hL := L_fin_upper M hs
    have hlog_le : max 0 (Real.log (1 / ((2 * (j : ℝ) + 1) * t))) ≤ Real.log (1 / t) := by
      refine max_le hlog0 (Real.log_le_log (by positivity) ?_)
      rw [div_le_div_iff₀ hs ht]
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
      nlinarith
    calc
      (1 / (2 * (j : ℝ) + 1)) * L_fin M ((2 * (j : ℝ) + 1) * t)
        ≤ (1 / (2 * (j : ℝ) + 1)) * ((1 / ((2 * (j : ℝ) + 1) * t)) * (Real.log (1 / t) + 4)) :=
          mul_le_mul_of_nonneg_left (le_trans hL (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
      _ = ((Real.log (1 / t) + 4) / t) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
          have : 2 * (j : ℝ) + 1 ≠ 0 := hjpos.ne'
          field_simp
  have htrunc : ∑ j ∈ Finset.range J, (1 / (2 * (j : ℝ) + 1)) * L_fin M ((2 * (j : ℝ) + 1) * t) ≤
      ∑' j : ℕ, (1 / (2 * (j : ℝ) + 1)) * L_fin M ((2 * (j : ℝ) + 1) * t) :=
    hsumm.sum_le_tsum (Finset.range J) fun j _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hterm : ∀ j ∈ Finset.range J,
      (1 - Real.exp (-t * M / 2)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t ≤
        (1 / (2 * (j : ℝ) + 1)) * L_fin M ((2 * (j : ℝ) + 1) * t) := by
    intro j hj
    have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    set s := (2 * (j : ℝ) + 1) * t
    have hj1 : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
    have hs : 0 < s := mul_pos (by positivity) ht
    have hs2 : s ≤ 1 / 2 := by dsimp [s]; nlinarith
    have hMs : 2 / s ≤ M := by
      have : 2 / s ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht (by dsimp [s]; nlinarith)
      linarith
    have hL := L_fin_lower M hs hs2 hMs
    have hexp : Real.exp (-s * M / 2) ≤ Real.exp (-t * M / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hMnn : (0 : ℝ) ≤ M := by positivity
      have hts : t ≤ s := by dsimp [s]; nlinarith
      nlinarith
    have hfac0 : 0 ≤ 1 - Real.exp (-t * M / 2) := by
      have : Real.exp (-t * M / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have hMnn : (0 : ℝ) ≤ M := by positivity
        nlinarith)
      linarith
    have hlog : Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) ≤ Real.log (1 / s) := by
      have h1 : 1 / s = (1 / t) / (2 * (j : ℝ) + 1) := by
        dsimp [s]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      conv_rhs => rw [h1, Real.log_div (by positivity) (by positivity)]
      have : Real.log (2 * (j : ℝ) + 1) ≤ Real.log (2 * (J : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hL2 : (1 - Real.exp (-t * M / 2)) * (1 / s) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) ≤ L_fin M s := by
      rcases le_or_gt 0 (Real.log (1 / s) - 1) with hpos | hneg
      · calc
          (1 - Real.exp (-t * M / 2)) * (1 / s) * (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1)
            ≤ (1 - Real.exp (-t * M / 2)) * (1 / s) * (Real.log (1 / s) - 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (1 - Real.exp (-s * M / 2)) * (1 / s) * (Real.log (1 / s) - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpos
          _ ≤ L_fin M s := hL
      · have hneg2 : Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1 ≤ 0 := by linarith
        refine le_trans ?_ (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ L_fin M s)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg2
    have hmul := mul_le_mul_of_nonneg_left hL2 (show (0 : ℝ) ≤ 1 / (2 * (j : ℝ) + 1) by positivity)
    have hrew : (1 - Real.exp (-t * M / 2)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t =
        (1 / (2 * (j : ℝ) + 1)) * ((1 - Real.exp (-t * M / 2)) * (1 / s) *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1)) := by
      dsimp [s]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rwa [hrew]
  have hsum_le := Finset.sum_le_sum hterm
  have hfactor : ∑ j ∈ Finset.range J,
      (1 - Real.exp (-t * M / 2)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t =
      (1 - Real.exp (-t * M / 2)) *
        (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [hfactor] at hsum_le
  have h4 := mul_le_mul_of_nonneg_left (le_trans hsum_le htrunc) (by norm_num : (0 : ℝ) ≤ 4)
  have heq4 : 4 * ((1 - Real.exp (-t * M / 2)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t) =
      4 * (1 - Real.exp (-t * M / 2)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) / t := by ring
  linarith

private lemma V_eq_tsum (M : ℕ) {t : ℝ} (ht : 0 < t) :
    V t M = 4 * ∑' j : ℕ, L1_fin M ((2 * (j : ℝ) + 1) * t) := by
  unfold V L1_fin
  have hsumm : ∀ m ∈ Finset.Icc 1 M,
      HasSum (fun j : ℕ => 4 * (m : ℝ) * (m.divisors.card : ℝ) *
        Real.exp (-((2 * (j : ℝ) + 1) * t) * m))
        (4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    set r := Real.exp (-2 * t * m)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      (4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m))
    have hfun : (fun j : ℕ => 4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) * r ^ j) =
        fun j : ℕ => 4 * (m : ℝ) * (m.divisors.card : ℝ) *
          Real.exp (-((2 * (j : ℝ) + 1) * t) * m) := by
      ext j
      dsimp [r]
      rw [← Real.exp_nat_mul, mul_assoc (4 * (m : ℝ) * (m.divisors.card : ℝ)), ← Real.exp_add]
      congr 2; push_cast; ring
    have hval : 4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) * (1 - r)⁻¹ =
        4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m)) := by
      dsimp [r]; ring
    rwa [hfun, hval] at hgeom
  have hsum_all := hasSum_sum hsumm
  rw [← hsum_all.tsum_eq, ← tsum_mul_left]
  congr 1
  ext j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma V_upper (M : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    V t M ≤ (Real.pi ^ 2 / 2) * (Real.log (1 / t) + 5) / t ^ 2 := by
  rw [V_eq_tsum M ht]
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
  have hterm : ∀ j : ℕ,
      L1_fin M ((2 * (j : ℝ) + 1) * t) ≤
        ((Real.log (1 / t) + 5) / t ^ 2) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
    intro j
    have hjpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hs : 0 < (2 * (j : ℝ) + 1) * t := mul_pos hjpos ht
    have hL := L1_fin_upper M hs
    have hlog_le : max 0 (Real.log (1 / ((2 * (j : ℝ) + 1) * t))) ≤ Real.log (1 / t) := by
      refine max_le hlog0 (Real.log_le_log (by positivity) ?_)
      rw [div_le_div_iff₀ hs ht]
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
      nlinarith
    calc
      L1_fin M ((2 * (j : ℝ) + 1) * t)
        ≤ (1 / ((2 * (j : ℝ) + 1) * t) ^ 2) * (Real.log (1 / t) + 5) :=
          le_trans hL (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = ((Real.log (1 / t) + 5) / t ^ 2) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
          have : 2 * (j : ℝ) + 1 ≠ 0 := hjpos.ne'
          field_simp
  have hsumm_rhs : Summable (fun j : ℕ => ((Real.log (1 / t) + 5) / t ^ 2) * (1 / (2 * (j : ℝ) + 1) ^ 2)) :=
    hasSum_odd_inv_sq.summable.mul_left _
  have hsumm_lhs : Summable (fun j : ℕ => L1_fin M ((2 * (j : ℝ) + 1) * t)) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) hterm hsumm_rhs
  have hle := hsumm_lhs.tsum_le_tsum hterm hsumm_rhs
  rw [tsum_mul_left, hasSum_odd_inv_sq.tsum_eq] at hle
  have h4 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have heq : 4 * (((Real.log (1 / t) + 5) / t ^ 2) * (Real.pi ^ 2 / 8)) =
      (Real.pi ^ 2 / 2) * (Real.log (1 / t) + 5) / t ^ 2 := by ring
  linarith

private lemma V_lower (M J : ℕ) {t : ℝ} (hJ : 1 ≤ J) (ht : 0 < t)
    (htJ : (2 * (J : ℝ) + 1) * t ≤ 1 / 2) (hM : 2 / t ≤ M)
    (hfac : 2 * Real.exp (-t * M / 4) ≤ 1) :
    4 * (1 - 2 * Real.exp (-t * M / 4)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 ≤ V t M := by
  rw [V_eq_tsum M ht]
  have ht1 : t ≤ 1 := by
    have : (1 : ℝ) ≤ 2 * (J : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ J by positivity]
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
  have hsumm : Summable (fun j : ℕ => L1_fin M ((2 * (j : ℝ) + 1) * t)) := by
    refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) (fun j => ?_)
      (hasSum_odd_inv_sq.summable.mul_left ((Real.log (1 / t) + 5) / t ^ 2))
    have hjpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hs : 0 < (2 * (j : ℝ) + 1) * t := mul_pos hjpos ht
    have hL := L1_fin_upper M hs
    have hlog_le : max 0 (Real.log (1 / ((2 * (j : ℝ) + 1) * t))) ≤ Real.log (1 / t) := by
      refine max_le hlog0 (Real.log_le_log (by positivity) ?_)
      rw [div_le_div_iff₀ hs ht]
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
      nlinarith
    calc
      L1_fin M ((2 * (j : ℝ) + 1) * t)
        ≤ (1 / ((2 * (j : ℝ) + 1) * t) ^ 2) * (Real.log (1 / t) + 5) :=
          le_trans hL (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = ((Real.log (1 / t) + 5) / t ^ 2) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
          have : 2 * (j : ℝ) + 1 ≠ 0 := hjpos.ne'
          field_simp
  have htrunc : ∑ j ∈ Finset.range J, L1_fin M ((2 * (j : ℝ) + 1) * t) ≤
      ∑' j : ℕ, L1_fin M ((2 * (j : ℝ) + 1) * t) :=
    hsumm.sum_le_tsum (Finset.range J) fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hterm : ∀ j ∈ Finset.range J,
      (1 - 2 * Real.exp (-t * M / 4)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 ≤
        L1_fin M ((2 * (j : ℝ) + 1) * t) := by
    intro j hj
    have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    set s := (2 * (j : ℝ) + 1) * t
    have hj1 : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j by positivity]
    have hs : 0 < s := mul_pos (by positivity) ht
    have hs2 : s ≤ 1 / 2 := by dsimp [s]; nlinarith
    have hMs : 2 / s ≤ M := by
      have : 2 / s ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht (by dsimp [s]; nlinarith)
      linarith
    have hexp : Real.exp (-s * M / 4) ≤ Real.exp (-t * M / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have hMnn : (0 : ℝ) ≤ M := by positivity
      have hts : t ≤ s := by dsimp [s]; nlinarith
      nlinarith
    have hfac_s : 2 * Real.exp (-s * M / 4) ≤ 1 := by linarith
    have hL := L1_fin_lower M hs hs2 hMs hfac_s
    have hfac0 : 0 ≤ 1 - 2 * Real.exp (-t * M / 4) := by linarith
    have hlog : Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) ≤ Real.log (1 / s) := by
      have h1 : 1 / s = (1 / t) / (2 * (j : ℝ) + 1) := by
        dsimp [s]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      conv_rhs => rw [h1, Real.log_div (by positivity) (by positivity)]
      have : Real.log (2 * (j : ℝ) + 1) ≤ Real.log (2 * (J : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hL2 : (1 - 2 * Real.exp (-t * M / 4)) * (1 / s ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) ≤ L1_fin M s := by
      rcases le_or_gt 0 (Real.log (1 / s) - 2) with hpos | hneg
      · calc
          (1 - 2 * Real.exp (-t * M / 4)) * (1 / s ^ 2) *
              (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2)
            ≤ (1 - 2 * Real.exp (-t * M / 4)) * (1 / s ^ 2) * (Real.log (1 / s) - 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (1 - 2 * Real.exp (-s * M / 4)) * (1 / s ^ 2) * (Real.log (1 / s) - 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpos
          _ ≤ L1_fin M s := hL
      · have hneg2 : Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2 ≤ 0 := by linarith
        refine le_trans ?_ (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ L1_fin M s)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg2
    have hrew : (1 - 2 * Real.exp (-t * M / 4)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 =
        (1 - 2 * Real.exp (-t * M / 4)) * (1 / s ^ 2) *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) := by
      dsimp [s]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rwa [hrew]
  have hsum_le := Finset.sum_le_sum hterm
  have hfactor : ∑ j ∈ Finset.range J,
      (1 - 2 * Real.exp (-t * M / 4)) * (1 / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 =
      (1 - 2 * Real.exp (-t * M / 4)) *
        (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [hfactor] at hsum_le
  have h4 := mul_le_mul_of_nonneg_left (le_trans hsum_le htrunc) (by norm_num : (0 : ℝ) ≤ 4)
  have heq4 : 4 * ((1 - 2 * Real.exp (-t * M / 4)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2) =
      4 * (1 - 2 * Real.exp (-t * M / 4)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2 := by ring
  linarith

/-! ### Section 4: Binomial and negative-binomial mode lower bounds -/

private lemma binom_mode_bounds (N : ℕ) (hN : 2 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let k := ⌊((N : ℝ) + 1) * q / (1 + q)⌋₊
    k ≤ N ∧
    (1 + q) ^ N / ((N : ℝ) + 1) ≤ (Nat.choose N k : ℝ) * q ^ k ∧
    (N : ℝ) * q / (1 + q) - 1 ≤ (k : ℝ) ∧
    (k : ℝ) ≤ (N : ℝ) * q / (1 + q) + 1 := by
  intro k
  have hk_le_real : (k : ℝ) ≤ ((N : ℝ) + 1) * q / (1 + q) := Nat.floor_le (by positivity)
  have hk_gt_real : ((N : ℝ) + 1) * q / (1 + q) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one (((N : ℝ) + 1) * q / (1 + q))]
  have hq_half : q / (1 + q) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hk_le_N : k ≤ N := by
    have h1 : ((N : ℝ) + 1) * q / (1 + q) < (N : ℝ) := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : ((N : ℝ) + 1) * (q / (1 + q)) < ((N : ℝ) + 1) * (1 / 2) :=
        mul_lt_mul_of_pos_left hq_half (by positivity)
      have heq : ((N : ℝ) + 1) * q / (1 + q) = ((N : ℝ) + 1) * (q / (1 + q)) := by ring
      linarith
    have h2 : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt hk_le_real h1
    exact le_of_lt (by exact_mod_cast h2)
  have hmax : ∀ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * q ^ j ≤ (Nat.choose N k : ℝ) * q ^ k := by
    have hstep_up : ∀ j : ℕ, j < k →
        (Nat.choose N j : ℝ) * q ^ j ≤ (Nat.choose N (j + 1) : ℝ) * q ^ (j + 1) := by
      intro j hjk
      have hjN : j < N := lt_of_lt_of_le hjk hk_le_N
      have hsucc : (j + 1 : ℕ) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
        rw [mul_comm, Nat.choose_succ_right_eq N j, mul_comm]
      have hsucc_r : ((j : ℝ) + 1) * (Nat.choose N (j + 1) : ℝ) = ((N : ℝ) - j) * (Nat.choose N j : ℝ) := by
        have hcast : (((j + 1) * Nat.choose N (j + 1) : ℕ) : ℝ) = (((N - j) * Nat.choose N j : ℕ) : ℝ) := by
          exact_mod_cast hsucc
        push_cast [Nat.cast_sub hjN.le] at hcast
        linarith
      have hle_k : ((j : ℝ) + 1) ≤ ((N : ℝ) + 1) * q / (1 + q) := by
        have : (j + 1 : ℕ) ≤ k := hjk
        exact le_trans (by exact_mod_cast this) hk_le_real
      have hcmp : ((j : ℝ) + 1) ≤ ((N : ℝ) - j) * q := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + q)).mp hle_k
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcmp (show (0 : ℝ) ≤ (Nat.choose N j : ℝ) * q ^ j by positivity)
      rw [pow_succ]
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hstep : ((j : ℝ) + 1) * ((Nat.choose N (j + 1) : ℝ) * (q ^ j * q)) =
          ((N : ℝ) - j) * q * ((Nat.choose N j : ℝ) * q ^ j) := by
        linear_combination (q ^ j * q) * hsucc_r
      nlinarith only [hmul, hpos, hstep]
    have hstep_dn : ∀ j : ℕ, k ≤ j → j < N →
        (Nat.choose N (j + 1) : ℝ) * q ^ (j + 1) ≤ (Nat.choose N j : ℝ) * q ^ j := by
      intro j hkj hjN
      have hsucc : (j + 1 : ℕ) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
        rw [mul_comm, Nat.choose_succ_right_eq N j, mul_comm]
      have hsucc_r : ((j : ℝ) + 1) * (Nat.choose N (j + 1) : ℝ) = ((N : ℝ) - j) * (Nat.choose N j : ℝ) := by
        have hcast : (((j + 1) * Nat.choose N (j + 1) : ℕ) : ℝ) = (((N - j) * Nat.choose N j : ℕ) : ℝ) := by
          exact_mod_cast hsucc
        push_cast [Nat.cast_sub hjN.le] at hcast
        linarith
      have hgt : ((N : ℝ) + 1) * q / (1 + q) < ((j : ℝ) + 1) := by
        have hkj_r : (k : ℝ) ≤ j := by exact_mod_cast hkj
        linarith
      have hcmp : ((N : ℝ) - j) * q ≤ ((j : ℝ) + 1) := by
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + q)).mp hgt
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcmp (show (0 : ℝ) ≤ (Nat.choose N j : ℝ) * q ^ j by positivity)
      rw [pow_succ]
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hstep : ((j : ℝ) + 1) * ((Nat.choose N (j + 1) : ℝ) * (q ^ j * q)) =
          ((N : ℝ) - j) * q * ((Nat.choose N j : ℝ) * q ^ j) := by
        linear_combination (q ^ j * q) * hsucc_r
      nlinarith only [hmul, hpos, hstep]
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_or_gt j k with hjk | hkj
    · have hup : ∀ d : ℕ, j + d ≤ k →
          (Nat.choose N j : ℝ) * q ^ j ≤ (Nat.choose N (j + d) : ℝ) * q ^ (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      have h1 := hup (k - j) (by omega)
      rwa [Nat.add_sub_of_le hjk] at h1
    · have hdn : ∀ d : ℕ, k + d ≤ N →
          (Nat.choose N (k + d) : ℝ) * q ^ (k + d) ≤ (Nat.choose N k : ℝ) * q ^ k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact le_trans (hstep_dn (k + d) (by omega) (by omega)) (ih (by omega))
      have h1 := hdn (j - k) (by omega)
      rwa [Nat.add_sub_of_le hkj.le] at h1
  have hsum : (1 + q) ^ N ≤ ((N : ℝ) + 1) * ((Nat.choose N k : ℝ) * q ^ k) := by
    have hbinom : (1 + q) ^ N = ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * q ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbinom]
    calc
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * q ^ j
        ≤ ∑ _j ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * q ^ k := Finset.sum_le_sum hmax
      _ = ((N : ℝ) + 1) * ((Nat.choose N k : ℝ) * q ^ k) := by simp
  refine ⟨hk_le_N, ?_, ?_, ?_⟩
  · exact (div_le_iff₀' (by positivity)).mpr hsum
  · have hq0' : 0 ≤ q / (1 + q) := by positivity
    have : (N : ℝ) * q / (1 + q) ≤ ((N : ℝ) + 1) * q / (1 + q) := by
      rw [div_le_div_iff_of_pos_right (by linarith)]; nlinarith
    linarith
  · have : ((N : ℝ) + 1) * q / (1 + q) = (N : ℝ) * q / (1 + q) + q / (1 + q) := by ring
    linarith

private lemma hasSum_neg_binom (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun l : ℕ => (Nat.choose (N + l) l : ℝ) * q ^ l) (1 / (1 - q) ^ (N + 1)) := by
  induction N with
  | zero =>
    simpa [pow_one, one_div] using hasSum_geometric_of_lt_one hq0.le hq1
  | succ N ih =>
    have hgeom := hasSum_geometric_of_lt_one hq0.le hq1
    have hnorm1 : Summable (fun l : ℕ => ‖(Nat.choose (N + l) l : ℝ) * q ^ l‖) := by
      have hfun : (fun l : ℕ => ‖(Nat.choose (N + l) l : ℝ) * q ^ l‖) =
          fun l : ℕ => (Nat.choose (N + l) l : ℝ) * q ^ l := by
        ext l; exact Real.norm_of_nonneg (by positivity)
      rw [hfun]; exact ih.summable
    have hnorm2 : Summable (fun l : ℕ => ‖q ^ l‖) := by
      have hfun : (fun l : ℕ => ‖q ^ l‖) = fun l : ℕ => q ^ l := by
        ext l; exact Real.norm_of_nonneg (by positivity)
      rw [hfun]; exact hgeom.summable
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, hgeom.tsum_eq] at hprod
    have hfun : (fun l : ℕ => ∑ j ∈ Finset.range (l + 1),
        (Nat.choose (N + j) j : ℝ) * q ^ j * q ^ (l - j)) =
        fun l : ℕ => (Nat.choose (N + 1 + l) l : ℝ) * q ^ l := by
      ext l
      have h1 : ∑ j ∈ Finset.range (l + 1), (Nat.choose (N + j) j : ℝ) * q ^ j * q ^ (l - j) =
          (∑ j ∈ Finset.range (l + 1), (Nat.choose (N + j) j : ℝ)) * q ^ l := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjl]
      rw [h1, ← Nat.cast_sum, sum_choose_hockey]
    have hval : 1 / (1 - q) ^ (N + 1) * (1 - q)⁻¹ = 1 / (1 - q) ^ (N + 1 + 1) := by
      have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
      rw [pow_succ]; field_simp; ring
    rwa [hfun, hval] at hprod

private lemma hasSum_mul_neg_binom (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun l : ℕ => (l : ℝ) * (Nat.choose (N + l) l : ℝ) * q ^ l)
      (((N : ℝ) + 1) * q / (1 - q) ^ (N + 2)) := by
  have hshift := (hasSum_neg_binom (N + 1) hq0 hq1).mul_left (((N : ℝ) + 1) * q)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hfun : (fun k : ℕ => (((N : ℝ) + 1) * q) * ((Nat.choose (N + 1 + k) k : ℝ) * q ^ k)) =
      fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (Nat.choose (N + (k + 1)) (k + 1) : ℝ) * q ^ (k + 1) := by
    ext k
    have hchoose : (k + 1) * Nat.choose (N + (k + 1)) (k + 1) =
        (N + 1) * Nat.choose (N + 1 + k) k := by
      have h1 := Nat.choose_succ_right_eq (N + 1 + k) k
      have h2 : N + (k + 1) = N + 1 + k := by omega
      have h3 : N + 1 + k - k = N + 1 := by omega
      rw [h3] at h1
      rw [h2, mul_comm, h1, mul_comm]
    have hcast : (((k + 1) * Nat.choose (N + (k + 1)) (k + 1) : ℕ) : ℝ) =
        (((N + 1) * Nat.choose (N + 1 + k) k : ℕ) : ℝ) := by exact_mod_cast hchoose
    push_cast at hcast ⊢
    rw [pow_succ]
    linear_combination -(q ^ k * q) * hcast
  have hval : ((N : ℝ) + 1) * q * (1 / (1 - q) ^ (N + 1 + 1)) =
      ((N : ℝ) + 1) * q / (1 - q) ^ (N + 2) := by ring
  rwa [hfun, hval] at hshift

private lemma neg_binom_mode_bounds (N : ℕ) (hN : 2 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let μ := (N : ℝ) * q / (1 - q)
    let L := ⌊2 * μ⌋₊ + 1
    let l := ⌊((N : ℝ) - 1) * q / (1 - q)⌋₊
    1 / (2 * ((L : ℝ) + 1) * (1 - q) ^ N) ≤ (Nat.choose (N + l - 1) l : ℝ) * q ^ l ∧
    ((N : ℝ) - 1) * q / (1 - q) - 1 ≤ (l : ℝ) ∧
    (l : ℝ) ≤ (N : ℝ) * q / (1 - q) := by
  intro μ L l
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hN1 : 1 ≤ N := by omega
  have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  have hsum_tot : HasSum (fun j : ℕ => (Nat.choose (N + j - 1) j : ℝ) * q ^ j) (1 / (1 - q) ^ N) := by
    have h := hasSum_neg_binom (N - 1) hq0 hq1
    rw [hNsub] at h
    have hfun : (fun j : ℕ => (Nat.choose (N - 1 + j) j : ℝ) * q ^ j) =
        fun j : ℕ => (Nat.choose (N + j - 1) j : ℝ) * q ^ j := by
      ext j
      have hidx : N - 1 + j = N + j - 1 := by omega
      rw [hidx]
    rwa [hfun] at h
  have hsum_mean : HasSum (fun j : ℕ => (j : ℝ) * (Nat.choose (N + j - 1) j : ℝ) * q ^ j)
      (μ / (1 - q) ^ N) := by
    have h := hasSum_mul_neg_binom (N - 1) hq0 hq1
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNsub
    have hpow : N - 1 + 2 = N + 1 := by omega
    rw [hcast, hpow] at h
    have hfun : (fun j : ℕ => (j : ℝ) * (Nat.choose (N - 1 + j) j : ℝ) * q ^ j) =
        fun j : ℕ => (j : ℝ) * (Nat.choose (N + j - 1) j : ℝ) * q ^ j := by
      ext j
      have hidx : N - 1 + j = N + j - 1 := by omega
      rw [hidx]
    have hval : (N : ℝ) * q / (1 - q) ^ (N + 1) = μ / (1 - q) ^ N := by
      dsimp [μ]; rw [pow_succ]; field_simp
    rwa [hfun, hval] at h
  have hsplit := hsum_tot.summable.sum_add_tsum_nat_add (L + 1)
  rw [hsum_tot.tsum_eq] at hsplit
  have htail_le : ∑' k : ℕ, (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1)) ≤
      (1 / 2) * (1 / (1 - q) ^ N) := by
    have hL_pos : (0 : ℝ) < L := by positivity
    have hL_ge : 2 * μ ≤ (L : ℝ) := by
      dsimp [L]; push_cast; exact (Nat.lt_floor_add_one (2 * μ)).le
    have hsumm_tail : Summable (fun k : ℕ =>
        (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1))) :=
      (summable_nat_add_iff (f := fun j : ℕ => (Nat.choose (N + j - 1) j : ℝ) * q ^ j) (L + 1)).mpr
        hsum_tot.summable
    have hsumm_mean_tail : Summable (fun k : ℕ =>
        ((k + (L + 1) : ℕ) : ℝ) * (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) *
          q ^ (k + (L + 1))) :=
      (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) * (Nat.choose (N + j - 1) j : ℝ) * q ^ j) (L + 1)).mpr
        hsum_mean.summable
    have h1 : (L : ℝ) * ∑' k : ℕ,
        (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1)) ≤
        ∑' k : ℕ, ((k + (L + 1) : ℕ) : ℝ) *
          (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1)) := by
      rw [← tsum_mul_left]
      refine (hsumm_tail.mul_left (L : ℝ)).tsum_le_tsum (fun k => ?_) hsumm_mean_tail
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (L : ℝ) ≤ ((k + (L + 1) : ℕ) : ℝ) := by exact_mod_cast (show L ≤ k + (L + 1) by omega)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : ∑' k : ℕ, ((k + (L + 1) : ℕ) : ℝ) *
        (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1)) ≤
        μ / (1 - q) ^ N := by
      have hsp := hsum_mean.summable.sum_add_tsum_nat_add (L + 1)
      rw [hsum_mean.tsum_eq] at hsp
      have hnn : 0 ≤ ∑ j ∈ Finset.range (L + 1),
          (j : ℝ) * (Nat.choose (N + j - 1) j : ℝ) * q ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h3 := le_trans h1 h2
    have hμ0 : 0 ≤ μ := by positivity
    have h4 : (2 * μ) * (∑' k : ℕ,
        (Nat.choose (N + (k + (L + 1)) - 1) (k + (L + 1)) : ℝ) * q ^ (k + (L + 1))) ≤
        μ / (1 - q) ^ N :=
      le_trans (mul_le_mul_of_nonneg_right hL_ge (tsum_nonneg fun _ => by positivity)) h3
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    nlinarith [show μ / (1 - q) ^ N = μ * (1 / (1 - q) ^ N) by ring]
  have hfin_ge : 1 / (2 * (1 - q) ^ N) ≤
      ∑ j ∈ Finset.range (L + 1), (Nat.choose (N + j - 1) j : ℝ) * q ^ j := by
    linarith [show (1 / 2) * (1 / (1 - q) ^ N) = 1 / (2 * (1 - q) ^ N) by ring]
  have hl_le : (l : ℝ) ≤ ((N : ℝ) - 1) * q / (1 - q) := by
    refine Nat.floor_le ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact div_nonneg (mul_nonneg (by linarith) hq0.le) h1q.le
  have hl_gt : ((N : ℝ) - 1) * q / (1 - q) - 1 < (l : ℝ) := by
    linarith [Nat.lt_floor_add_one (((N : ℝ) - 1) * q / (1 - q))]
  have hmax : ∀ j ∈ Finset.range (L + 1),
      (Nat.choose (N + j - 1) j : ℝ) * q ^ j ≤ (Nat.choose (N + l - 1) l : ℝ) * q ^ l := by
    have hstep_up : ∀ j : ℕ, j < l →
        (Nat.choose (N + j - 1) j : ℝ) * q ^ j ≤
          (Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) * q ^ (j + 1) := by
      intro j hjl
      have hsucc : (j + 1) * Nat.choose (N + (j + 1) - 1) (j + 1) =
          (N + j) * Nat.choose (N + j - 1) j := by
        have hA := Nat.add_one_mul_choose_eq (N + j - 1) j
        have hB : N + j - 1 + 1 = N + j := by omega
        have h2 : N + (j + 1) - 1 = N + j := by omega
        rw [hB] at hA; rw [h2, mul_comm, ← hA]
      have hsucc_r : ((j : ℝ) + 1) * (Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) =
          ((N : ℝ) + j) * (Nat.choose (N + j - 1) j : ℝ) := by
        have hcast : (((j + 1) * Nat.choose (N + (j + 1) - 1) (j + 1) : ℕ) : ℝ) =
            (((N + j) * Nat.choose (N + j - 1) j : ℕ) : ℝ) := by exact_mod_cast hsucc
        push_cast at hcast; linarith
      have hle_l : ((j : ℝ) + 1) ≤ ((N : ℝ) - 1) * q / (1 - q) := by
        have : (j + 1 : ℕ) ≤ l := hjl
        exact le_trans (by exact_mod_cast this) hl_le
      have hcmp : ((j : ℝ) + 1) ≤ ((N : ℝ) + j) * q := by
        have := (le_div_iff₀ h1q).mp hle_l
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcmp
        (show (0 : ℝ) ≤ (Nat.choose (N + j - 1) j : ℝ) * q ^ j by positivity)
      rw [pow_succ]
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hstep : ((j : ℝ) + 1) * ((Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) * (q ^ j * q)) =
          ((N : ℝ) + j) * q * ((Nat.choose (N + j - 1) j : ℝ) * q ^ j) := by
        linear_combination (q ^ j * q) * hsucc_r
      nlinarith only [hmul, hpos, hstep]
    have hstep_dn : ∀ j : ℕ, l ≤ j →
        (Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) * q ^ (j + 1) ≤
          (Nat.choose (N + j - 1) j : ℝ) * q ^ j := by
      intro j hlj
      have hsucc : (j + 1) * Nat.choose (N + (j + 1) - 1) (j + 1) =
          (N + j) * Nat.choose (N + j - 1) j := by
        have hA := Nat.add_one_mul_choose_eq (N + j - 1) j
        have hB : N + j - 1 + 1 = N + j := by omega
        have h2 : N + (j + 1) - 1 = N + j := by omega
        rw [hB] at hA; rw [h2, mul_comm, ← hA]
      have hsucc_r : ((j : ℝ) + 1) * (Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) =
          ((N : ℝ) + j) * (Nat.choose (N + j - 1) j : ℝ) := by
        have hcast : (((j + 1) * Nat.choose (N + (j + 1) - 1) (j + 1) : ℕ) : ℝ) =
            (((N + j) * Nat.choose (N + j - 1) j : ℕ) : ℝ) := by exact_mod_cast hsucc
        push_cast at hcast; linarith
      have hgt : ((N : ℝ) - 1) * q / (1 - q) < ((j : ℝ) + 1) := by
        have hlj_r : (l : ℝ) ≤ j := by exact_mod_cast hlj
        linarith
      have hcmp : ((N : ℝ) + j) * q ≤ ((j : ℝ) + 1) := by
        have := (div_lt_iff₀ h1q).mp hgt
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcmp
        (show (0 : ℝ) ≤ (Nat.choose (N + j - 1) j : ℝ) * q ^ j by positivity)
      rw [pow_succ]
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hstep : ((j : ℝ) + 1) * ((Nat.choose (N + (j + 1) - 1) (j + 1) : ℝ) * (q ^ j * q)) =
          ((N : ℝ) + j) * q * ((Nat.choose (N + j - 1) j : ℝ) * q ^ j) := by
        linear_combination (q ^ j * q) * hsucc_r
      nlinarith only [hmul, hpos, hstep]
    intro j _
    rcases le_or_gt j l with hjl | hlj
    · have hup : ∀ d : ℕ, j + d ≤ l →
          (Nat.choose (N + j - 1) j : ℝ) * q ^ j ≤
            (Nat.choose (N + (j + d) - 1) (j + d) : ℝ) * q ^ (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      have h1 := hup (l - j) (by omega)
      rwa [Nat.add_sub_of_le hjl] at h1
    · have hdn : ∀ d : ℕ,
          (Nat.choose (N + (l + d) - 1) (l + d) : ℝ) * q ^ (l + d) ≤
            (Nat.choose (N + l - 1) l : ℝ) * q ^ l := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          exact le_trans (hstep_dn (l + d) (by omega)) ih
      have h1 := hdn (j - l)
      rwa [Nat.add_sub_of_le hlj.le] at h1
  have hsum_ub : ∑ j ∈ Finset.range (L + 1), (Nat.choose (N + j - 1) j : ℝ) * q ^ j ≤
      ((L : ℝ) + 1) * ((Nat.choose (N + l - 1) l : ℝ) * q ^ l) := by
    calc
      ∑ j ∈ Finset.range (L + 1), (Nat.choose (N + j - 1) j : ℝ) * q ^ j
        ≤ ∑ _j ∈ Finset.range (L + 1), (Nat.choose (N + l - 1) l : ℝ) * q ^ l :=
          Finset.sum_le_sum hmax
      _ = ((L : ℝ) + 1) * ((Nat.choose (N + l - 1) l : ℝ) * q ^ l) := by simp
  refine ⟨?_, hl_gt.le, ?_⟩
  · have hcomb := le_trans hfin_ge hsum_ub
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hrew : 1 / (2 * ((L : ℝ) + 1) * (1 - q) ^ N) = (1 / (2 * (1 - q) ^ N)) / ((L : ℝ) + 1) := by
      have h1q_ne : (1 - q) ^ N ≠ 0 := (pow_pos h1q N).ne'
      field_simp
    rw [hrew]
    exact (div_le_iff₀' hpos).mpr hcomb
  · have : ((N : ℝ) - 1) * q / (1 - q) ≤ (N : ℝ) * q / (1 - q) :=
      div_le_div_of_nonneg_right (by nlinarith) h1q.le
    linarith

/-! ### Section 5: Asymptotic assembly -/

private lemma g_pos {n : ℕ} (hn : 3 ≤ n) : 0 < g n := by
  unfold g
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos (by linarith) hlog))

private lemma t_n_pos {n : ℕ} (hn : 3 ≤ n) : 0 < t_n n := by
  unfold t_n
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hlog (by linarith)))

private lemma t_n_mul_n {n : ℕ} (hn : 3 ≤ n) : t_n n * (n : ℝ) = g n / 2 := by
  unfold t_n g
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsq : Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) * (n : ℝ) =
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 2 := by
    rw [Real.sqrt_div hlog.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul hn0.le]
    have hns : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    field_simp
    nlinarith [hsqn]
  calc
    Real.pi * Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) * (n : ℝ)
      = Real.pi * (Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) * (n : ℝ)) := by ring
    _ = Real.pi * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 2) := by rw [hsq]
    _ = Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 2 := by ring

private lemma t_n_mul_g {n : ℕ} (hn : 3 ≤ n) :
    t_n n * g n = (Real.pi ^ 2 / 2) * Real.log (n : ℝ) := by
  unfold t_n g
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hprod : Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      Real.log (n : ℝ) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : Real.log (n : ℝ) / (4 * (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) =
        (Real.log (n : ℝ) / 2) ^ 2 := by
      field_simp; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  calc
    Real.pi * Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) *
        (Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      = Real.pi ^ 2 * (Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
    _ = Real.pi ^ 2 * (Real.log (n : ℝ) / 2) := by rw [hprod]
    _ = (Real.pi ^ 2 / 2) * Real.log (n : ℝ) := by ring

private lemma t_n_sq_mul_n {n : ℕ} (hn : 3 ≤ n) :
    t_n n ^ 2 * (n : ℝ) = (Real.pi ^ 2 / 4) * Real.log (n : ℝ) := by
  unfold t_n
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

private lemma tendsto_log_div_id_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

private lemma tendsto_t_n_zero : Tendsto t_n atTop (𝓝 0) := by
  unfold t_n
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_log_div_id_nat.div_const 4
    simpa [div_div, mul_comm] using h
  have h2 : Tendsto (fun n : ℕ => Real.pi * Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))))
      atTop (𝓝 (Real.pi * Real.sqrt 0)) :=
    tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h1)
  simpa using h2

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_log_nat_atTop

private lemma tendsto_log_inv_c_t_n_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * t_n n)) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      Real.log (1 / (c * t_n n)) / Real.log (n : ℝ) =
        1 / 2 + Real.log (2 / (c * Real.pi)) / Real.log (n : ℝ) -
          (1 / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have h1 : 1 / (c * t_n n) = (2 / (c * Real.pi)) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      unfold t_n
      rw [Real.sqrt_div hlog.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_div hn0.le]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hs1 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
      have hs2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      field_simp
    rw [h1, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (div_pos hn0 hlog)).ne',
      Real.log_sqrt (by positivity), Real.log_div hn0.ne' hlog.ne']
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog.ne'
    field_simp
    ring
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun n : ℕ => Real.log (2 / (c * Real.pi)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h2 : Tendsto (fun n : ℕ => (1 / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 ((1 / 2) * 0)) :=
    tendsto_const_nhds.mul tendsto_log_log_div_log
  simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add h1).sub h2

private lemma upper_bound_eventually {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, Real.log ((a n : ℚ) : ℝ) / g n < b := by
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (Real.log (1 / t_n n) + 4) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have h1 := tendsto_log_inv_c_t_n_div_log (c := 1) one_pos
    simp only [one_mul] at h1
    have h2 : Tendsto (fun n : ℕ => (4 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h3 : Tendsto (fun n : ℕ => Real.log (1 / t_n n) / Real.log (n : ℝ) + 4 / Real.log (n : ℝ))
        atTop (𝓝 (1 / 2 + 0)) := h1.add h2
    have h4 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h3
    convert h4 using 1
    · ext n; ring
    · norm_num
  have ht_small : ∀ᶠ n : ℕ in atTop, t_n n ≤ 1 :=
    tendsto_t_n_zero.eventually (Iic_mem_nhds one_pos)
  filter_upwards [Filter.eventually_ge_atTop 3, ht_small, hlim.eventually (Iio_mem_nhds hb)]
    with n hn ht1 hlt
  have hgpos : 0 < g n := g_pos hn
  have htpos : 0 < t_n n := t_n_pos hn
  have hrankin := rankin_upper_bound n (by omega) htpos
  have hU := U_upper n htpos ht1
  have hle : Real.log ((a n : ℚ) : ℝ) ≤
      t_n n * (n : ℝ) + (Real.pi ^ 2 / 2) * (Real.log (1 / t_n n) + 4) / t_n n := by linarith
  have hdiv : Real.log ((a n : ℚ) : ℝ) / g n ≤
      (1 / 2 : ℝ) + (Real.log (1 / t_n n) + 4) / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hgpos]
    have htn := t_n_mul_n hn
    have htg := t_n_mul_g hn
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.log_pos (by linarith)).ne'
    have hterm2 : (Real.pi ^ 2 / 2) * (Real.log (1 / t_n n) + 4) / t_n n =
        ((Real.log (1 / t_n n) + 4) / Real.log (n : ℝ)) * g n := by
      rw [div_eq_iff htpos.ne']
      calc
        (Real.pi ^ 2 / 2) * (Real.log (1 / t_n n) + 4)
          = ((Real.log (1 / t_n n) + 4) / Real.log (n : ℝ)) * ((Real.pi ^ 2 / 2) * Real.log (n : ℝ)) := by
            field_simp
        _ = ((Real.log (1 / t_n n) + 4) / Real.log (n : ℝ)) * (t_n n * g n) := by rw [htg]
        _ = ((Real.log (1 / t_n n) + 4) / Real.log (n : ℝ)) * g n * t_n n := by ring
    linarith
  exact lt_of_le_of_lt hdiv hlt

private lemma log_le_div_add_log {x A : ℝ} (hx : 0 < x) (hA : 0 < A) :
    Real.log x ≤ x / A + Real.log A := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA)
  rw [Real.log_div hx.ne' hA.ne'] at h
  linarith

private lemma log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ 2 * Real.sqrt y := by
  have h1 : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have h3 : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]
  linarith

private lemma log_prefactor_error_bound (n M : ℕ) {C t : ℝ}
    (hM1 : 1 ≤ M) (hMn : M < n) (hC0 : 0 ≤ C) (htpos : 0 < t) (hM_le : (M : ℝ) ≤ C / t) :
    let L_m : ℕ → ℕ := fun m =>
      ⌊2 * (((2 * m.divisors.card : ℕ) : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-t * m)))⌋₊ + 1
    (∑ m ∈ Finset.Icc 1 M, Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1)) +
    (∑ m ∈ Finset.Icc 1 M, Real.log (2 * ((L_m m : ℝ) + 1))) ≤
      17 * (M : ℝ) + 2 * (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) + 4 * Real.sqrt C / t := by
  intro L_m
  set A := Real.log (M : ℝ) + 1
  have hA1 : 1 ≤ A := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    dsimp [A]; linarith
  have hA_le : Real.log A ≤ Real.log (Real.log (n : ℝ) + 1) := by
    refine Real.log_le_log (by linarith) ?_
    dsimp [A]
    have : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hM1) (by exact_mod_cast hMn.le)
    linarith
  have hE1 : ∑ m ∈ Finset.Icc 1 M, Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1) ≤
      3 * (M : ℝ) + (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) := by
    calc
      ∑ m ∈ Finset.Icc 1 M, Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1)
        ≤ ∑ m ∈ Finset.Icc 1 M, ((((2 * m.divisors.card : ℕ) : ℝ) + 1) / A + Real.log A) := by
          refine Finset.sum_le_sum fun m _ => log_le_div_add_log (by positivity) (by linarith)
      _ = (2 * ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) + (M : ℝ)) / A +
            (M : ℝ) * Real.log A := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
          have h2 : ∑ m ∈ Finset.Icc 1 M, ((2 * m.divisors.card : ℕ) : ℝ) =
              2 * ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
          rw [h2]; simp
      _ ≤ (2 * ((M : ℝ) * (Real.log (M : ℝ) + 1)) + (M : ℝ)) / A +
            (M : ℝ) * Real.log A := by
          gcongr; exact sum_divisors_le M hM1
      _ ≤ 3 * (M : ℝ) + (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) := by
          have h1 : (2 * ((M : ℝ) * A) + (M : ℝ)) / A ≤ 3 * (M : ℝ) := by
            rw [div_le_iff₀ (by linarith only [hA1])]
            have hMnn : (0 : ℝ) ≤ M := by positivity
            nlinarith only [hA1, hMnn]
          have h2 : (M : ℝ) * Real.log A ≤ (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
          dsimp [A] at h1; linarith only [h1, h2]
  have hE2 : ∑ m ∈ Finset.Icc 1 M, Real.log (2 * ((L_m m : ℝ) + 1)) ≤
      14 * (M : ℝ) + (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) + 4 * Real.sqrt C / t := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        Real.log (2 * ((L_m m : ℝ) + 1)) ≤
          Real.log (8 * (m.divisors.card : ℝ) + 6) + 2 * Real.sqrt (1 / (t * m)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have htm : 0 < t * (m : ℝ) := mul_pos htpos (by exact_mod_cast hm1)
      set q := Real.exp (-t * m)
      have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hq_le : q / (1 - q) ≤ 1 / (t * m) := by
        have heq : q / (1 - q) = 1 / (Real.exp (t * m) - 1) := by
          dsimp [q]
          have h1 : 1 - Real.exp (-t * m) ≠ 0 := by linarith
          have h2 : Real.exp (t * m) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr htm)).ne'
          rw [show -t * m = -(t * m) by ring, Real.exp_neg]; field_simp
        rw [heq]
        exact one_div_le_one_div_of_le htm (by linarith [Real.add_one_le_exp (t * m)])
      have hL_le : (L_m m : ℝ) ≤ 4 * (m.divisors.card : ℝ) / (t * m) + 1 := by
        dsimp [L_m]
        rw [Nat.cast_add, Nat.cast_one]
        have hfl : (⌊2 * (((2 * m.divisors.card : ℕ) : ℝ) * q / (1 - q))⌋₊ : ℝ) ≤
            2 * (((2 * m.divisors.card : ℕ) : ℝ) * q / (1 - q)) :=
          Nat.floor_le (by have : 0 < 1 - q := sub_pos.mpr hq1; positivity)
        have hmul : 2 * (((2 * m.divisors.card : ℕ) : ℝ) * (q / (1 - q))) ≤
            4 * (m.divisors.card : ℝ) * (1 / (t * m)) := by
          push_cast
          have := mul_le_mul_of_nonneg_left hq_le (show (0 : ℝ) ≤ 4 * (m.divisors.card : ℝ) by positivity)
          linarith
        linarith [show 2 * (((2 * m.divisors.card : ℕ) : ℝ) * q / (1 - q)) =
          2 * (((2 * m.divisors.card : ℕ) : ℝ) * (q / (1 - q))) by ring,
          show 4 * (m.divisors.card : ℝ) * (1 / (t * m)) = 4 * (m.divisors.card : ℝ) / (t * m) by ring]
      have h2L : 2 * ((L_m m : ℝ) + 1) ≤ (8 * (m.divisors.card : ℝ) + 6) * (1 + 1 / (t * m)) := by
        have hpos1 : 0 ≤ 1 / (t * m) := by positivity
        have hpos2 : 0 ≤ (m.divisors.card : ℝ) := by positivity
        have hexp : (8 * (m.divisors.card : ℝ) + 6) * (1 + 1 / (t * m)) =
            8 * (m.divisors.card : ℝ) + 6 + 8 * (m.divisors.card : ℝ) / (t * m) + 6 * (1 / (t * m)) := by
          ring
        have h8 : 2 * (4 * (m.divisors.card : ℝ) / (t * m)) = 8 * (m.divisors.card : ℝ) / (t * m) := by ring
        linarith only [hL_le, hpos1, hpos2, hexp, h8]
      calc
        Real.log (2 * ((L_m m : ℝ) + 1))
          ≤ Real.log ((8 * (m.divisors.card : ℝ) + 6) * (1 + 1 / (t * m))) :=
            Real.log_le_log (by positivity) h2L
        _ = Real.log (8 * (m.divisors.card : ℝ) + 6) + Real.log (1 + 1 / (t * m)) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Real.log (8 * (m.divisors.card : ℝ) + 6) + 2 * Real.sqrt (1 / (t * m)) := by
            linarith [log_one_add_le_two_sqrt (show 0 ≤ 1 / (t * m) by positivity)]
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_add_distrib]
    have hE2a : ∑ m ∈ Finset.Icc 1 M, Real.log (8 * (m.divisors.card : ℝ) + 6) ≤
        14 * (M : ℝ) + (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) := by
      calc
        ∑ m ∈ Finset.Icc 1 M, Real.log (8 * (m.divisors.card : ℝ) + 6)
          ≤ ∑ m ∈ Finset.Icc 1 M, ((8 * (m.divisors.card : ℝ) + 6) / A + Real.log A) :=
            Finset.sum_le_sum fun m _ => log_le_div_add_log (by positivity) (by linarith)
        _ = (8 * ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) + 6 * (M : ℝ)) / A +
              (M : ℝ) * Real.log A := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [mul_comm]
        _ ≤ (8 * ((M : ℝ) * (Real.log (M : ℝ) + 1)) + 6 * (M : ℝ)) / A +
              (M : ℝ) * Real.log A := by
            gcongr; exact sum_divisors_le M hM1
        _ ≤ 14 * (M : ℝ) + (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) := by
            have h1 : (8 * ((M : ℝ) * A) + 6 * (M : ℝ)) / A ≤ 14 * (M : ℝ) := by
              rw [div_le_iff₀ (by linarith only [hA1])]
              have hMnn : (0 : ℝ) ≤ M := by positivity
              nlinarith only [hA1, hMnn]
            have h2 : (M : ℝ) * Real.log A ≤ (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
            dsimp [A] at h1; linarith only [h1, h2]
    have hE2b : ∑ m ∈ Finset.Icc 1 M, 2 * Real.sqrt (1 / (t * m)) ≤
        4 * Real.sqrt C / t := by
      calc
        ∑ m ∈ Finset.Icc 1 M, 2 * Real.sqrt (1 / (t * m))
          = (2 / Real.sqrt t) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul htpos.le]
            ring
        _ ≤ (2 / Real.sqrt t) * (2 * Real.sqrt (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le M) (by positivity)
        _ ≤ (2 / Real.sqrt t) * (2 * Real.sqrt (C / t)) := by
            gcongr
        _ = 4 * Real.sqrt C / t := by
            rw [Real.sqrt_div hC0]
            have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
            field_simp
            rw [Real.sq_sqrt htpos.le]
            ring
    linarith only [hE2a, hE2b]
  linarith only [hE1, hE2]

private lemma S_nat_bounds (M : ℕ) {t : ℝ} (htpos : 0 < t) :
    let k_m : ℕ → ℕ := fun m =>
      ⌊((2 * m.divisors.card : ℕ) + 1 : ℝ) * Real.exp (-t * m) / (1 + Real.exp (-t * m))⌋₊
    let l_m : ℕ → ℕ := fun m =>
      ⌊(((2 * m.divisors.card : ℕ) : ℝ) - 1) * Real.exp (-t * m) / (1 - Real.exp (-t * m))⌋₊
    let S_nat : ℕ := ∑ m ∈ Finset.Icc 1 M, m * (k_m m + l_m m)
    (S_nat : ℝ) ≤ V t M + (M : ℝ) ^ 2 ∧
    V t M - (M : ℝ) / t - 2 * (M : ℝ) ^ 2 ≤ (S_nat : ℝ) := by
  intro k_m l_m S_nat
  have hS_upper : (S_nat : ℝ) ≤ V t M + (M : ℝ) ^ 2 := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        ((m * (k_m m + l_m m) : ℕ) : ℝ) ≤
          4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m)) +
            (M : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      set q := Real.exp (-t * m)
      have hq0 : 0 < q := Real.exp_pos _
      have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
        have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
      have hb1 := (binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).2.2.2
      have hb2 := (neg_binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).2.2
      have hq2 : Real.exp (-2 * t * m) = q ^ 2 := by
        dsimp [q]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hcomb : ((2 * m.divisors.card : ℕ) : ℝ) * q / (1 + q) +
          ((2 * m.divisors.card : ℕ) : ℝ) * q / (1 - q) =
          4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) := by
        have h1 : 1 + q ≠ 0 := by linarith
        have h2 : 1 - q ≠ 0 := by linarith
        have h3 : 1 - q ^ 2 ≠ 0 := by nlinarith
        push_cast; field_simp; ring
      rw [hq2]
      push_cast
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have hsum_kl : (k_m m : ℝ) + (l_m m : ℝ) ≤ 4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) + 1 := by
        dsimp [k_m, l_m]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_kl (show (0 : ℝ) ≤ m by positivity)
      linarith [show (m : ℝ) * (4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) + 1) =
        4 * (m : ℝ) * (m.divisors.card : ℝ) * q / (1 - q ^ 2) + m by ring]
    calc
      (S_nat : ℝ) = ∑ m ∈ Finset.Icc 1 M, ((m * (k_m m + l_m m) : ℕ) : ℝ) := by
        dsimp [S_nat]; push_cast; rfl
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            (4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m)) +
              (M : ℝ)) := Finset.sum_le_sum hpt
      _ = V t M + (M : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib]; unfold V; simp [sq]
  have hS_lower : V t M - (M : ℝ) / t - 2 * (M : ℝ) ^ 2 ≤ (S_nat : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        4 * (m : ℝ) * (m.divisors.card : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-2 * t * m)) -
          1 / t - 2 * (M : ℝ) ≤ ((m * (k_m m + l_m m) : ℕ) : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      set q := Real.exp (-t * m)
      have hq0 : 0 < q := Real.exp_pos _
      have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
        have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
      have hb1 := (binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).2.2.1
      have hb2 := (neg_binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).2.1
      have hq2 : Real.exp (-2 * t * m) = q ^ 2 := by
        dsimp [q]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hcomb : ((2 * m.divisors.card : ℕ) : ℝ) * q / (1 + q) +
          (((2 * m.divisors.card : ℕ) : ℝ) - 1) * q / (1 - q) =
          4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) - q / (1 - q) := by
        have h1 : 1 + q ≠ 0 := by linarith
        have h2 : 1 - q ≠ 0 := by linarith
        have h3 : 1 - q ^ 2 ≠ 0 := by nlinarith
        push_cast; field_simp; ring
      have hmq : (m : ℝ) * (q / (1 - q)) ≤ 1 / t := by
        have htm : 0 < t * (m : ℝ) := mul_pos htpos (by exact_mod_cast hm1)
        have heq : q / (1 - q) = 1 / (Real.exp (t * m) - 1) := by
          dsimp [q]
          have h1 : 1 - Real.exp (-t * m) ≠ 0 := by linarith
          have h2 : Real.exp (t * m) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr htm)).ne'
          rw [show -t * m = -(t * m) by ring, Real.exp_neg]; field_simp
        rw [heq]
        have hle : 1 / (Real.exp (t * m) - 1) ≤ 1 / (t * m) :=
          one_div_le_one_div_of_le htm (by linarith [Real.add_one_le_exp (t * m)])
        calc
          (m : ℝ) * (1 / (Real.exp (t * m) - 1)) ≤ (m : ℝ) * (1 / (t * m)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 / t := by
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            field_simp
      rw [hq2]
      push_cast
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have hsum_kl : 4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) - q / (1 - q) - 2 ≤
          (k_m m : ℝ) + (l_m m : ℝ) := by
        dsimp [k_m, l_m]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_kl (show (0 : ℝ) ≤ m by positivity)
      linarith [show (m : ℝ) * (4 * (m.divisors.card : ℝ) * q / (1 - q ^ 2) - q / (1 - q) - 2) =
        4 * (m : ℝ) * (m.divisors.card : ℝ) * q / (1 - q ^ 2) - (m : ℝ) * (q / (1 - q)) - 2 * m by ring]
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul] at hsum
    have heqS : (S_nat : ℝ) = ∑ m ∈ Finset.Icc 1 M, ((m * (k_m m + l_m m) : ℕ) : ℝ) := by
      dsimp [S_nat]; push_cast; rfl
    rw [← heqS] at hsum
    unfold V
    linarith [show (M : ℝ) * (1 / t) = (M : ℝ) / t by ring,
      show (M : ℝ) * (2 * (M : ℝ)) = 2 * (M : ℝ) ^ 2 by ring]
  exact ⟨hS_upper, hS_lower⟩

private lemma log_a_ge_S_add_U_sub_E (n M : ℕ) {t : ℝ}
    (htpos : 0 < t) (hM_lt_n : M < n)
    (hS_lt_n : (∑ m ∈ Finset.Icc 1 M,
      m * (⌊((2 * m.divisors.card : ℕ) + 1 : ℝ) * Real.exp (-t * m) / (1 + Real.exp (-t * m))⌋₊ +
        ⌊(((2 * m.divisors.card : ℕ) : ℝ) - 1) * Real.exp (-t * m) / (1 - Real.exp (-t * m))⌋₊)) + M < n) :
    let k_m : ℕ → ℕ := fun m =>
      ⌊((2 * m.divisors.card : ℕ) + 1 : ℝ) * Real.exp (-t * m) / (1 + Real.exp (-t * m))⌋₊
    let l_m : ℕ → ℕ := fun m =>
      ⌊(((2 * m.divisors.card : ℕ) : ℝ) - 1) * Real.exp (-t * m) / (1 - Real.exp (-t * m))⌋₊
    let L_m : ℕ → ℕ := fun m =>
      ⌊2 * (((2 * m.divisors.card : ℕ) : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-t * m)))⌋₊ + 1
    let S_nat : ℕ := ∑ m ∈ Finset.Icc 1 M, m * (k_m m + l_m m)
    t * (S_nat : ℝ) + U t M -
      (∑ m ∈ Finset.Icc 1 M, Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1)) -
      (∑ m ∈ Finset.Icc 1 M, Real.log (2 * ((L_m m : ℝ) + 1))) ≤
      Real.log ((a n : ℚ) : ℝ) := by
  intro k_m l_m L_m S_nat
  have hkm_le : ∀ m ∈ Finset.Icc 1 M, k_m m ≤ 2 * m.divisors.card := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hq0 : 0 < Real.exp (-t * m) := Real.exp_pos _
    have hq1 : Real.exp (-t * m) < 1 := Real.exp_lt_one_iff.mpr (by
      have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
    exact (binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).1
  have ha_ge := single_term_lower_bound n M k_m l_m hM_lt_n hkm_le hS_lt_n
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 M,
      (Nat.choose (2 * m.divisors.card) (k_m m) : ℝ) *
      (Nat.choose (2 * m.divisors.card + l_m m - 1) (l_m m) : ℝ) := by
    refine Finset.prod_pos fun m hm => mul_pos ?_ ?_
    · exact_mod_cast Nat.choose_pos (hkm_le m hm)
    · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast Nat.choose_pos (show l_m m ≤ 2 * m.divisors.card + l_m m - 1 by omega)
  have hlog_a : ∑ m ∈ Finset.Icc 1 M,
      Real.log ((Nat.choose (2 * m.divisors.card) (k_m m) : ℝ) *
        (Nat.choose (2 * m.divisors.card + l_m m - 1) (l_m m) : ℝ)) ≤
      Real.log ((a n : ℚ) : ℝ) := by
    rw [← Real.log_prod]
    · exact Real.log_le_log hprod_pos ha_ge
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact (mul_pos (by exact_mod_cast Nat.choose_pos (hkm_le m hm))
        (by exact_mod_cast Nat.choose_pos (show l_m m ≤ 2 * m.divisors.card + l_m m - 1 by omega))).ne'
  have hterm_log : ∀ m ∈ Finset.Icc 1 M,
      t * ((m * (k_m m + l_m m) : ℕ) : ℝ) +
        2 * (m.divisors.card : ℝ) * Real.log ((1 + Real.exp (-t * m)) / (1 - Real.exp (-t * m))) -
        Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1) -
        Real.log (2 * ((L_m m : ℝ) + 1)) ≤
      Real.log ((Nat.choose (2 * m.divisors.card) (k_m m) : ℝ) *
        (Nat.choose (2 * m.divisors.card + l_m m - 1) (l_m m) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    set N := 2 * m.divisors.card
    set q := Real.exp (-t * m)
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
      have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hb1 := (binom_mode_bounds N (by omega) hq0 hq1).2.1
    have hb2 := (neg_binom_mode_bounds N (by omega) hq0 hq1).1
    have hmul : ((1 + q) ^ N / ((N : ℝ) + 1)) * (1 / (2 * ((L_m m : ℝ) + 1) * (1 - q) ^ N)) ≤
        ((Nat.choose N (k_m m) : ℝ) * q ^ k_m m) *
          ((Nat.choose (N + l_m m - 1) (l_m m) : ℝ) * q ^ l_m m) :=
      mul_le_mul hb1 hb2 (by positivity) (by positivity)
    have hlog := Real.log_le_log (by positivity) hmul
    have hlog_lhs : Real.log (((1 + q) ^ N / ((N : ℝ) + 1)) *
        (1 / (2 * ((L_m m : ℝ) + 1) * (1 - q) ^ N))) =
        (N : ℝ) * Real.log ((1 + q) / (1 - q)) -
          Real.log ((N : ℝ) + 1) - Real.log (2 * ((L_m m : ℝ) + 1)) := by
      have heq : ((1 + q) ^ N / ((N : ℝ) + 1)) * (1 / (2 * ((L_m m : ℝ) + 1) * (1 - q) ^ N)) =
          ((1 + q) / (1 - q)) ^ N / (((N : ℝ) + 1) * (2 * ((L_m m : ℝ) + 1))) := by
        have h1qN : (1 - q) ^ N ≠ 0 := (pow_pos h1q N).ne'
        rw [div_pow]; field_simp
      rw [heq, Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hlog_rhs : Real.log (((Nat.choose N (k_m m) : ℝ) * q ^ k_m m) *
        ((Nat.choose (N + l_m m - 1) (l_m m) : ℝ) * q ^ l_m m)) =
        Real.log ((Nat.choose N (k_m m) : ℝ) * (Nat.choose (N + l_m m - 1) (l_m m) : ℝ)) -
          t * ((m * (k_m m + l_m m) : ℕ) : ℝ) := by
      have heq : ((Nat.choose N (k_m m) : ℝ) * q ^ k_m m) *
          ((Nat.choose (N + l_m m - 1) (l_m m) : ℝ) * q ^ l_m m) =
          ((Nat.choose N (k_m m) : ℝ) * (Nat.choose (N + l_m m - 1) (l_m m) : ℝ)) *
            q ^ (k_m m + l_m m) := by rw [pow_add]; ring
      have hc1 : (0 : ℝ) < (Nat.choose N (k_m m) : ℝ) := by exact_mod_cast Nat.choose_pos (hkm_le m hm)
      have hc2 : (0 : ℝ) < (Nat.choose (N + l_m m - 1) (l_m m) : ℝ) := by
        exact_mod_cast Nat.choose_pos (show l_m m ≤ N + l_m m - 1 by omega)
      rw [heq, Real.log_mul (mul_pos hc1 hc2).ne' (pow_pos hq0 _).ne', Real.log_pow]
      dsimp [q]
      rw [Real.log_exp]
      push_cast
      ring
    rw [hlog_lhs, hlog_rhs] at hlog
    have hNcast : (N : ℝ) = 2 * (m.divisors.card : ℝ) := by dsimp [N]; push_cast; rfl
    have hlog2 : 2 * (m.divisors.card : ℝ) * Real.log ((1 + q) / (1 - q)) -
        Real.log (((2 * m.divisors.card : ℕ) : ℝ) + 1) - Real.log (2 * ((L_m m : ℝ) + 1)) ≤
        Real.log ((Nat.choose N (k_m m) : ℝ) * (Nat.choose (N + l_m m - 1) (l_m m) : ℝ)) -
          t * ((m * (k_m m + l_m m) : ℕ) : ℝ) := by
      have h1 : (N : ℝ) * Real.log ((1 + q) / (1 - q)) =
          2 * (m.divisors.card : ℝ) * Real.log ((1 + q) / (1 - q)) := by rw [hNcast]
      linarith only [hlog, h1]
    linarith only [hlog2]
  have hsum_log := le_trans (Finset.sum_le_sum hterm_log) hlog_a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_log
  have hS_term : ∑ m ∈ Finset.Icc 1 M, t * ((m * (k_m m + l_m m) : ℕ) : ℝ) =
      t * (S_nat : ℝ) := by
    rw [← Finset.mul_sum]; dsimp [S_nat]; push_cast; rfl
  rw [hS_term] at hsum_log
  exact hsum_log

private lemma lower_bound_pointwise (n J : ℕ) {C t : ℝ}
    (hn : 3 ≤ n) (hJ1 : 1 ≤ J) (hC20 : 20 ≤ C)
    (htpos : 0 < t) (ht1 : t ≤ 1) (htJ : (2 * (J : ℝ) + 1) * t ≤ 1 / 2)
    (hCexp : 2 * Real.exp (-C / 8) ≤ 1)
    (hSlt : ((Real.pi ^ 2 / 2) * (Real.log (1 / t) + 5) / t ^ 2 + (C / t) ^ 2 + C / t) / (n : ℝ) < 1) :
    8 * (1 - 2 * Real.exp (-C / 8)) *
      (∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t -
    (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / t -
    (2 * C / t) * Real.log (Real.log (n : ℝ) + 1) ≤
    Real.log ((a n : ℚ) : ℝ) := by
  set M : ℕ := ⌊C / t⌋₊
  set SJ : ℝ := ∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)
  have hM_le_real : (M : ℝ) ≤ C / t := Nat.floor_le (by positivity)
  have hM_gt_real : C / t - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (C / t)]
  have htM_ge : C / 2 ≤ t * (M : ℝ) := by
    have hmul : t * (C / t - 1) = C - t := by field_simp
    have hle : t * (C / t - 1) ≤ t * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_gt_real.le htpos.le
    linarith only [hmul, hle, ht1, hC20]
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ C / t := by rw [one_le_div htpos]; linarith
    exact Nat.floor_pos.mpr this
  have hM_ge_2t : 2 / t ≤ (M : ℝ) := by
    have : 2 ≤ t * (M : ℝ) := by linarith
    exact (div_le_iff₀' htpos).mpr this
  have hM_lt_n : M < n := by
    have h1 : (M : ℝ) < (n : ℝ) := by
      have hpos1 : 0 ≤ (Real.pi ^ 2 / 2) * (Real.log (1 / t) + 5) / t ^ 2 := by
        have : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div htpos]; exact ht1)
        positivity
      have hpos2 : 0 ≤ (C / t) ^ 2 := sq_nonneg _
      have h2 := (div_lt_one hn0).mp hSlt
      linarith
    exact_mod_cast h1
  let k_m : ℕ → ℕ := fun m =>
    ⌊((2 * m.divisors.card : ℕ) + 1 : ℝ) * Real.exp (-t * m) / (1 + Real.exp (-t * m))⌋₊
  let l_m : ℕ → ℕ := fun m =>
    ⌊(((2 * m.divisors.card : ℕ) : ℝ) - 1) * Real.exp (-t * m) / (1 - Real.exp (-t * m))⌋₊
  let L_m : ℕ → ℕ := fun m =>
    ⌊2 * (((2 * m.divisors.card : ℕ) : ℝ) * Real.exp (-t * m) / (1 - Real.exp (-t * m)))⌋₊ + 1
  have hkm_le : ∀ m ∈ Finset.Icc 1 M, k_m m ≤ 2 * m.divisors.card := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hd1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hq0 : 0 < Real.exp (-t * m) := Real.exp_pos _
    have hq1 : Real.exp (-t * m) < 1 := Real.exp_lt_one_iff.mpr (by
      have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
    exact (binom_mode_bounds (2 * m.divisors.card) (by omega) hq0 hq1).1
  set S_nat : ℕ := ∑ m ∈ Finset.Icc 1 M, m * (k_m m + l_m m)
  have ⟨hS_upper, hS_lower⟩ := S_nat_bounds M htpos
  have hS_lt_n : S_nat + M < n := by
    have hV := V_upper M htpos ht1
    have h1 : (S_nat : ℝ) + (M : ℝ) < (n : ℝ) := by
      have h2 := (div_lt_one hn0).mp hSlt
      have hMsq : (M : ℝ) ^ 2 ≤ (C / t) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le_real 2
      linarith
    exact_mod_cast h1
  have hsum_log := log_a_ge_S_add_U_sub_E n M htpos hM_lt_n hS_lt_n
  have hE := log_prefactor_error_bound n M hM1 hM_lt_n (by linarith only [hC20]) htpos hM_le_real
  have hfac_tM : 2 * Real.exp (-t * (M : ℝ) / 4) ≤ 1 := by
    have h1 : Real.exp (-t * (M : ℝ) / 4) ≤ Real.exp (-C / 8) :=
      Real.exp_le_exp.mpr (by linarith only [htM_ge])
    linarith only [h1, hCexp]
  have hU_lo := U_lower M J hJ1 htpos htJ hM_ge_2t
  have hV_lo := V_lower M J hJ1 htpos htJ hM_ge_2t hfac_tM
  have hexp_C1 : 1 - 2 * Real.exp (-C / 8) ≤ 1 - Real.exp (-t * (M : ℝ) / 2) := by
    have h1 : Real.exp (-t * (M : ℝ) / 2) ≤ Real.exp (-C / 8) :=
      Real.exp_le_exp.mpr (by linarith only [htM_ge, hC20])
    have h2 : 0 < Real.exp (-C / 8) := Real.exp_pos _
    linarith only [h1, h2]
  have hexp_C2 : 1 - 2 * Real.exp (-C / 8) ≤ 1 - 2 * Real.exp (-t * (M : ℝ) / 4) := by
    have h1 : Real.exp (-t * (M : ℝ) / 4) ≤ Real.exp (-C / 8) :=
      Real.exp_le_exp.mpr (by linarith only [htM_ge])
    linarith only [h1]
  have hfacC_pos : 0 ≤ 1 - 2 * Real.exp (-C / 8) := by linarith only [hCexp]
  have hSJ_pos : 0 ≤ SJ := Finset.sum_nonneg fun _ _ => by positivity
  have hU_lo2 : 4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ≤ U t M := by
    rcases le_or_gt 0 (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) with hpos | hneg
    · refine le_trans ?_ hU_lo
      have h1 : 4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) ≤
          4 * (1 - Real.exp (-t * (M : ℝ) / 2)) * SJ *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) := by
        have hfac1 : 0 ≤ 1 - Real.exp (-t * (M : ℝ) / 2) := by linarith only [hfacC_pos, hexp_C1]
        have hstep1 : 4 * (1 - 2 * Real.exp (-C / 8)) * SJ ≤
            4 * (1 - Real.exp (-t * (M : ℝ) / 2)) * SJ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_C1 (by norm_num)) hSJ_pos
        calc
          4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
              (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2)
            ≤ 4 * (1 - Real.exp (-t * (M : ℝ) / 2)) * SJ *
              (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) :=
              mul_le_mul_of_nonneg_right hstep1 hpos
          _ ≤ 4 * (1 - Real.exp (-t * (M : ℝ) / 2)) * SJ *
              (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hfac1) hSJ_pos)
      exact div_le_div_of_nonneg_right h1 htpos.le
    · have hU_nn : 0 ≤ U t M := by
        unfold U
        refine Finset.sum_nonneg fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hq0 : 0 < Real.exp (-t * m) := Real.exp_pos _
        have hq1 : Real.exp (-t * m) < 1 := Real.exp_lt_one_iff.mpr (by
          have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
        have hlog_nn : 0 ≤ Real.log ((1 + Real.exp (-t * m)) / (1 - Real.exp (-t * m))) :=
          Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith)
        positivity
      refine le_trans ?_ hU_nn
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) hfacC_pos) hSJ_pos) hneg.le) htpos.le
  have hV_lo2 : 4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ≤ t * V t M := by
    rcases le_or_gt 0 (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) with hpos | hneg
    · have hmul := mul_le_mul_of_nonneg_left hV_lo htpos.le
      refine le_trans ?_ hmul
      have heq : t * (4 * (1 - 2 * Real.exp (-t * (M : ℝ) / 4)) * SJ *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t ^ 2) =
          4 * (1 - 2 * Real.exp (-t * (M : ℝ) / 4)) * SJ *
          (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t := by
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_C2 (by norm_num)) hSJ_pos) hpos)
        htpos.le
    · have hV_nn : 0 ≤ t * V t M := by
        refine mul_nonneg htpos.le (Finset.sum_nonneg fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have h1 : Real.exp (-2 * t * m) < 1 := Real.exp_lt_one_iff.mpr (by
          have : (0 : ℝ) < m := (by exact_mod_cast hm1); nlinarith)
        exact div_nonneg (by positivity) (sub_pos.mpr h1).le
      refine le_trans ?_ hV_nn
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) hfacC_pos) hSJ_pos) hneg.le) htpos.le
  have htS_lo : t * V t M - (M : ℝ) - 2 * t * (M : ℝ) ^ 2 ≤ t * (S_nat : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hS_lower htpos.le
    have heq : t * (V t M - (M : ℝ) / t - 2 * (M : ℝ) ^ 2) =
        t * V t M - (M : ℝ) - 2 * t * (M : ℝ) ^ 2 := by field_simp
    linarith
  have h1 : (M : ℝ) ≤ C / t := hM_le_real
  have h2 : 2 * t * (M : ℝ) ^ 2 ≤ 2 * C ^ 2 / t := by
    have hsq : (M : ℝ) ^ 2 ≤ (C / t) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le_real 2
    calc 2 * t * (M : ℝ) ^ 2 ≤ 2 * t * (C / t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * C ^ 2 / t := by field_simp
  have h3 : 2 * (M : ℝ) * Real.log (Real.log (n : ℝ) + 1) ≤
      (2 * C / t) * Real.log (Real.log (n : ℝ) + 1) := by
    have hll : 0 ≤ Real.log (Real.log (n : ℝ) + 1) := Real.log_nonneg (by linarith only [hlogn])
    have : 2 * (M : ℝ) ≤ 2 * C / t := by linarith only [h1, show 2 * (C / t) = 2 * C / t by ring]
    exact mul_le_mul_of_nonneg_right this hll
  have h8 : 8 * (1 - 2 * Real.exp (-C / 8)) * SJ *
      (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t =
      4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t +
      4 * (1 - 2 * Real.exp (-C / 8)) * SJ *
        (Real.log (1 / t) - Real.log (2 * (J : ℝ) + 1) - 2) / t := by ring
  have h18 : (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / t =
      18 * (C / t) + 2 * C ^ 2 / t + 4 * Real.sqrt C / t := by ring
  linarith only [hsum_log, htS_lo, hU_lo2, hV_lo2, hE, h1, h2, h3, h8, h18]

private lemma S_bound_eventually {ε C : ℝ} (hε0 : 0 < ε) (hC20 : 20 ≤ C) :
    let t : ℕ → ℝ := fun n => (1 + ε) * t_n n
    ∀ᶠ n : ℕ in atTop,
      ((Real.pi ^ 2 / 2) * (Real.log (1 / t n) + 5) / (t n) ^ 2 + (C / t n) ^ 2 + C / t n) / (n : ℝ) < 1 := by
  intro t
  have hlog_inv_t : Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_log_inv_c_t_n_div_log (by linarith)
  have hlim : Tendsto (fun n : ℕ =>
      (2 / (1 + ε) ^ 2) * ((Real.log (1 / t n) + 5) / Real.log (n : ℝ)) +
      4 * C ^ 2 / ((1 + ε) ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)) +
      (C / (1 + ε)) * (Real.sqrt (4 / (Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ)))))
      atTop (𝓝 (1 / (1 + ε) ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ => (2 / (1 + ε) ^ 2) * ((Real.log (1 / t n) + 5) / Real.log (n : ℝ)))
        atTop (𝓝 ((2 / (1 + ε) ^ 2) * (1 / 2))) := by
      have hadd : Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ) + 5 / Real.log (n : ℝ))
          atTop (𝓝 (1 / 2 + 0)) :=
        hlog_inv_t.add (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
      convert (tendsto_const_nhds (x := 2 / (1 + ε) ^ 2)).mul hadd using 1
      · ext n; ring
      · ring
    have h2 : Tendsto (fun n : ℕ => 4 * C ^ 2 / ((1 + ε) ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => (1 + ε) ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_log_nat_atTop
      exact tendsto_const_nhds.div_atTop hden
    have h3 : Tendsto (fun n : ℕ =>
        (C / (1 + ε)) * Real.sqrt (4 / (Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ)) atTop atTop := by
        have := (Tendsto.const_mul_atTop (by positivity : 0 < Real.pi ^ 2)
          tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ tendsto_log_nat_atTop
        simpa [mul_assoc] using this
      have hdiv : Tendsto (fun n : ℕ => 4 / (Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
      simpa using (tendsto_const_nhds (x := C / (1 + ε))).mul hsq
    have htot := (h1.add h2).add h3
    convert htot using 1
    ring
  have hlt1 : 1 / (1 + ε) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  filter_upwards [Filter.eventually_ge_atTop 3, hlim.eventually (Iio_mem_nhds hlt1)] with n hn hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog0 : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)
  have htsq : (t n) ^ 2 * (n : ℝ) = (1 + ε) ^ 2 * (Real.pi ^ 2 / 4) * Real.log (n : ℝ) := by
    dsimp [t]; rw [mul_pow, mul_assoc, t_n_sq_mul_n hn]; ring
  have ht_eq1 : ((Real.pi ^ 2 / 2) * (Real.log (1 / t n) + 5) / (t n) ^ 2) / (n : ℝ) =
      (2 / (1 + ε) ^ 2) * ((Real.log (1 / t n) + 5) / Real.log (n : ℝ)) := by
    rw [div_div, htsq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1e : 1 + ε ≠ 0 := by linarith
    field_simp; ring
  have ht_eq2 : ((C / t n) ^ 2) / (n : ℝ) =
      4 * C ^ 2 / ((1 + ε) ^ 2 * Real.pi ^ 2 * Real.log (n : ℝ)) := by
    rw [div_pow, div_div, htsq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1e : 1 + ε ≠ 0 := by linarith
    field_simp
  have ht_eq3 : (C / t n) / (n : ℝ) =
      (C / (1 + ε)) * Real.sqrt (4 / (Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ))) := by
    dsimp [t, t_n]
    have hsq : Real.sqrt (4 / (Real.pi ^ 2 * (n : ℝ) * Real.log (n : ℝ))) =
        1 / (Real.pi * Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) * (n : ℝ)) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hlog0.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_mul (by positivity : 0 ≤ Real.pi ^ 2 * (n : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ Real.pi ^ 2),
        Real.sqrt_sq Real.pi_pos.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog0).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
      field_simp
      nlinarith [hsqn]
    rw [hsq]
    have h1e : 1 + ε ≠ 0 := by linarith
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsl : Real.sqrt (Real.log (n : ℝ) / (4 * (n : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hlog0 (by positivity))).ne'
    field_simp
  have hsplit : ((Real.pi ^ 2 / 2) * (Real.log (1 / t n) + 5) / (t n) ^ 2 + (C / t n) ^ 2 + C / t n) / (n : ℝ) =
      ((Real.pi ^ 2 / 2) * (Real.log (1 / t n) + 5) / (t n) ^ 2) / (n : ℝ) +
      ((C / t n) ^ 2) / (n : ℝ) + (C / t n) / (n : ℝ) := by ring
  rw [hsplit, ht_eq1, ht_eq2, ht_eq3]
  exact hlt

private lemma lower_bound_eventually {b : ℝ} (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, b < Real.log ((a n : ℚ) : ℝ) / g n := by
  -- Choose ε > 0, C > 10, J ≥ 1 such that (1 - 2 e^(-C/8)) * (S_J / (π^2/8)) / (1 + ε) > b
  set b0 := max b (1 / 2)
  have hb0_lt : b0 < 1 := max_lt hb (by norm_num)
  have hb0_pos : 0 < b0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  -- Pick three factors each > b0^(1/3), or simply pick δ = (1 - b0) / 4 > 0
  have h1_gt : b0 < (1 + b0) / 2 := by linarith
  -- Choose ε ∈ (0, 1/4) so 1 / (1 + ε) > (2 + b0) / 3
  set r1 := (1 + 2 * b0) / 3
  set r2 := (2 + b0) / 3
  have hr1_gt : b0 < r1 := by dsimp [r1]; linarith
  have hr2_gt : r1 < r2 := by dsimp [r1, r2]; linarith
  have hr2_lt : r2 < 1 := by dsimp [r2]; linarith
  -- Choose ε > 0 small enough: 1 / (1 + ε) = (1 + r2) / 2
  set ε : ℝ := (1 - r2) / (1 + r2)
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hinv_eps : 1 / (1 + ε) = (1 + r2) / 2 := by
    dsimp [ε]
    have hne : 1 + r2 ≠ 0 := by linarith
    field_simp
    ring
  -- Choose C > 10 large enough so 1 - 2 * exp(-C / 8) > (r2 / ((1 + r2) / 2))
  -- Actually simpler: just pick C so 2 * exp(-C / 8) < (1 - r2) / 4 and C ≥ 20
  have hC_exists : ∃ C : ℝ, 20 ≤ C ∧ 2 * Real.exp (-C / 8) < (1 - r2) / 4 := by
    have hlim : Tendsto (fun C : ℝ => 2 * Real.exp (-C / 8)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun C : ℝ => -C / 8) atTop atBot := by
        have h := Filter.tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 8)
        simpa using h
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    have h1 := hlim.eventually (Iio_mem_nhds (show 0 < (1 - r2) / 4 by linarith))
    have h2 : ∀ᶠ C : ℝ in atTop, 20 ≤ C := Filter.eventually_ge_atTop 20
    exact (h2.and h1).exists
  rcases hC_exists with ⟨C, hC20, hCexp⟩
  -- Choose J ≥ 1 so ∑_{j < J} 1/(2j+1)^2 > (π^2/8) * (1 - (1 - r2) / 4)
  have hJ_exists : ∃ J : ℕ, 1 ≤ J ∧
      (Real.pi ^ 2 / 8) * (1 - (1 - r2) / 4) <
        ∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
    have hlim := hasSum_odd_inv_sq.tendsto_sum_nat
    have hlt : (Real.pi ^ 2 / 8) * (1 - (1 - r2) / 4) < Real.pi ^ 2 / 8 := by
      have : 0 < Real.pi ^ 2 / 8 := by positivity
      nlinarith
    have h1 := hlim.eventually (Ioi_mem_nhds hlt)
    have h2 : ∀ᶠ J : ℕ in atTop, 1 ≤ J := Filter.eventually_ge_atTop 1
    exact (h2.and h1).exists
  rcases hJ_exists with ⟨J, hJ1, hJsum⟩
  set SJ := ∑ j ∈ Finset.range J, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2
  set L_target := (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε))
  have hL_gt_b : b < L_target := by
    have h1 : 1 - (1 - r2) / 4 < 1 - 2 * Real.exp (-C / 8) := by linarith
    have h2 : 1 - (1 - r2) / 4 < SJ / (Real.pi ^ 2 / 8) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2 / 8)]
      linarith
    have h3 : (1 - (1 - r2) / 4) ^ 2 * ((1 + r2) / 2) > r2 := by
      -- Since 0 < 1 - r2 < 1/2: (1 - d/4)^2 * (1 - d/2) > 1 - d
      set d := 1 - r2
      have hd0 : 0 < d := by dsimp [d]; linarith
      have hd1 : d < 1 / 2 := by
        dsimp [d, r2]; linarith
      have : (1 - d / 4) ^ 2 * (1 - d / 2) - (1 - d) =
          d ^ 2 * (5 / 16 - d / 32) := by ring
      have hpos : 0 < d ^ 2 * (5 / 16 - d / 32) := mul_pos (sq_pos_of_pos hd0) (by linarith)
      have heq : (1 + r2) / 2 = 1 - d / 2 := by dsimp [d]; ring
      rw [heq]; dsimp [d] at this ⊢; linarith
    have hprod : (1 - (1 - r2) / 4) * (1 - (1 - r2) / 4) <
        (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) := by
      refine mul_lt_mul'' h1 h2 (by linarith) (by linarith)
    have hfinal : r2 < L_target := by
      dsimp [L_target]
      rw [hinv_eps]
      have : (1 - (1 - r2) / 4) ^ 2 * ((1 + r2) / 2) <
          (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * ((1 + r2) / 2) :=
        mul_lt_mul_of_pos_right (by simpa [sq] using hprod) (by linarith)
      linarith
    have hb_le : b ≤ b0 := le_max_left _ _
    linarith
  -- Now define t(n) = (1 + ε) * t_n(n) and M(n) = ⌊C / t(n)⌋₊
  let t : ℕ → ℝ := fun n => (1 + ε) * t_n n
  let M : ℕ → ℕ := fun n => ⌊C / t n⌋₊
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    simpa [t] using tendsto_t_n_zero.const_mul (1 + ε)
  have hlog_inv_t : Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_log_inv_c_t_n_div_log (by linarith)
  -- Check (S_n + M) / n → 1 / (1 + ε)^2 < 1
  have hS_bound := S_bound_eventually hε0 hC20
  -- Main lower bound limit
  have hmain_lim : Tendsto (fun n : ℕ =>
      (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
        (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) -
      ((18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ))) -
      ((2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ))))
      atTop (𝓝 L_target) := by
    have h1 : Tendsto (fun n : ℕ =>
        2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      have ha : Tendsto (fun n : ℕ =>
          2 * (Real.log (1 / t n) / Real.log (n : ℝ)) -
          2 * (Real.log (2 * (J : ℝ) + 1) + 2) / Real.log (n : ℝ))
          atTop (𝓝 (2 * (1 / 2) - 0)) :=
        (hlog_inv_t.const_mul 2).sub (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
      have hfun : (fun n : ℕ =>
          2 * (Real.log (1 / t n) / Real.log (n : ℝ)) -
          2 * (Real.log (2 * (J : ℝ) + 1) + 2) / Real.log (n : ℝ)) =
          fun n : ℕ => 2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ) := by
        ext n; ring
      have hval : (2 : ℝ) * (1 / 2) - 0 = 1 := by norm_num
      rwa [hfun, hval] at ha
    have h2 : Tendsto (fun n : ℕ =>
        (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by positivity) tendsto_log_nat_atTop)
    have h3 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun x : ℝ => Real.log (x + 1) / x) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun x : ℝ => Real.log (x + 1) / (x + 1)) atTop (𝓝 0) := by
          have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          simp only [pow_one, one_mul, add_zero] at h0
          exact h0.comp (tendsto_id.atTop_add tendsto_const_nhds)
        have hratio : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
          have : ∀ᶠ x : ℝ in atTop, (x + 1) / x = 1 + 1 / x := by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
            field_simp
          rw [tendsto_congr' this]
          have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
          simpa using hadd
        have hmul := hcomp.mul hratio
        simp only [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hx1 : x + 1 ≠ 0 := by linarith
        field_simp
      exact hlog1.comp tendsto_log_nat_atTop
    have h4 : Tendsto (fun n : ℕ =>
        (2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using h3.const_mul (2 * C / ((1 + ε) * (Real.pi ^ 2 / 2)))
    have htot := ((tendsto_const_nhds (x := L_target)).mul h1).sub h2 |>.sub h4
    have hval : L_target * 1 - 0 - 0 = L_target := by ring
    rwa [hval] at htot
  -- Collect all eventually conditions
  have ht_small1 : ∀ᶠ n : ℕ in atTop, (2 * (J : ℝ) + 1) * t n ≤ 1 / 2 := by
    have h := ht_zero.const_mul (2 * (J : ℝ) + 1)
    simp only [mul_zero] at h
    exact h.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ht_small2 : ∀ᶠ n : ℕ in atTop, t n ≤ 1 :=
    ht_zero.eventually (Iic_mem_nhds one_pos)
  filter_upwards [Filter.eventually_ge_atTop 3, ht_small1, ht_small2, hS_bound,
    hmain_lim.eventually (Ioi_mem_nhds hL_gt_b)] with n hn htJ ht1 hSlt hmain_gt
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)
  have hgpos : 0 < g n := g_pos hn
  have htpos : 0 < t n := mul_pos (by linarith) (t_n_pos hn)
  have hCexp1 : 2 * Real.exp (-C / 8) ≤ 1 := by linarith
  have hlog_final := lower_bound_pointwise n J hn hJ1 hC20 htpos ht1 htJ hCexp1 hSlt
  -- Divide by g n and match hmain_gt!
  have htg : t n * g n = (1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ) := by
    dsimp [t]; rw [mul_assoc, t_n_mul_g hn]; ring
  have hdiv_final :
      (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
        (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) -
      ((18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ))) -
      ((2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) * (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ))) ≤
      Real.log ((a n : ℚ) : ℝ) / g n := by
    rw [le_div_iff₀ hgpos]
    refine le_trans ?_ hlog_final
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1e : 1 + ε ≠ 0 := by linarith
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
    have hterm1 : (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
        (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) * g n =
        8 * (1 - 2 * Real.exp (-C / 8)) * SJ *
          (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / t n := by
      rw [eq_div_iff htpos.ne']
      calc
        (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
            (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) * g n * t n
          = (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
            (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) * (t n * g n) := by
              ring
        _ = (1 - 2 * Real.exp (-C / 8)) * (SJ / (Real.pi ^ 2 / 8)) * (1 / (1 + ε)) *
            (2 * (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) / Real.log (n : ℝ)) *
            ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ)) := by rw [htg]
        _ = 8 * (1 - 2 * Real.exp (-C / 8)) * SJ *
            (Real.log (1 / t n) - Real.log (2 * (J : ℝ) + 1) - 2) := by field_simp
    have hterm2 : (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) /
        ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ)) * g n =
        (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) / t n := by
      rw [eq_div_iff htpos.ne']
      calc
        (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) /
            ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ)) * g n * t n
          = (18 * C + 2 * C ^ 2 + 4 * Real.sqrt C) /
            ((1 + ε) * (Real.pi ^ 2 / 2) * Real.log (n : ℝ)) * (t n * g n) := by ring
        _ = 18 * C + 2 * C ^ 2 + 4 * Real.sqrt C := by rw [htg]; field_simp
    have hterm3 : (2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) *
        (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) * g n =
        (2 * C / t n) * Real.log (Real.log (n : ℝ) + 1) := by
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [eq_div_iff htpos.ne']
      calc
        (2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) *
            (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) * g n * t n
          = (2 * C / ((1 + ε) * (Real.pi ^ 2 / 2))) *
            (Real.log (Real.log (n : ℝ) + 1) / Real.log (n : ℝ)) * (t n * g n) := by ring
        _ = 2 * C * Real.log (Real.log (n : ℝ) + 1) := by rw [htg]; field_simp
    rw [sub_mul, sub_mul, hterm1, hterm2, hterm3]
  exact lt_of_lt_of_le hmain_gt hdiv_final

private lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((a n : ℚ) : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact (g_pos hn).ne'
  change Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => Real.log ((a n : ℚ) : ℝ)) g
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  rw [tendsto_order]
  exact ⟨fun b hb => lower_bound_eventually hb, fun b hb => upper_bound_eventually hb⟩

end A320237Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320237.main :=
  A320237Proof.main_proof

