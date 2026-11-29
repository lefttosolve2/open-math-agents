import OMAStatements.S_oeis_a255912
import Mathlib

/-!
# Proof of OEIS A255912: `a(n)` is an integer congruent to `5 (mod 100)` for `n ≥ 1`

We prove that for `a(0) = 1` and `n * a(n) = ∑_{k=1}^n E(2k) * a(n - k)`, every `a(n)` (`n ≥ 1`)
is an integer `m` with `m % 100 = 5`.

Main ingredients:
1. A finite-difference representation of the Euler (secant) numbers `E(N)` via exponential
   generating functions in `PowerSeries ℚ`.
2. `2`-adic congruence `(-1)^N * E(N) ≡ 1 [ZMOD 2^(v_2(N) + 1)]` for `N ≥ 1`, yielding
   `E(2k) ≡ 1 [ZMOD 2^(v_2(k) + 2)]`.
3. Odd prime congruence `p^r ∣ E(2 * p^r * d) - E(2 * p^(r - 1) * d)` for odd primes `p`.
4. Integrality of `a(n)` via Möbius inversion and the integer Euler product
   `∏_{d=1}^N (1 - X^d)^(-c_d)` in `PowerSeries ℤ`.
5. A general `p`-adic exponential integrality lemma applied to `p = 2` (giving `m ≡ 1 [ZMOD 4]`)
   and `p = 5` (using `5^(r+2) ∣ E(2 * 5^(r+1))` and `E(2k) ≡ 5k ≡ 1 - (-4)^k [ZMOD 5^(v_5(k)+2)]`,
   giving `m ≡ 5 [ZMOD 25]`).
-/

namespace OMA.A255912Proof

open OMA.S_oeis_a255912
open scoped BigOperators

/-! ### Part 1: Exponential generating functions and finite-difference formula for `E` -/

lemma coeff_mul_range {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

noncomputable def expPS (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => c ^ k / (k.factorial : ℚ)

@[simp]
lemma coeff_expPS (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (expPS c) = c ^ k / (k.factorial : ℚ) := by
  simp [expPS]

lemma expPS_zero : expPS 0 = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

lemma expPS_mul (a b : ℚ) : expPS a * expPS b = expPS (a + b) := by
  ext n
  rw [coeff_mul_range, coeff_expPS, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_expPS, coeff_expPS]
  field_simp [hk0, hnk0, hn0]
  rw [← hfac]
  ring

lemma expPS_pow (c : ℚ) (m : ℕ) : expPS c ^ m = expPS ((m : ℚ) * c) := by
  induction m with
  | zero => simp [expPS_zero]
  | succ m ih =>
    rw [pow_succ, ih, expPS_mul]
    push_cast
    ring_nf

noncomputable def coshPS (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (expPS c + expPS (-c))

lemma coeff_coshPS (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (coshPS c) = if Even k then c ^ k / (k.factorial : ℚ) else 0 := by
  simp only [coshPS, PowerSeries.coeff_C_mul, map_add, coeff_expPS]
  split_ifs with h
  · rw [h.neg_pow]
    ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp h
    rw [hodd.neg_pow]
    ring

noncomputable def E_ps : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if Even k then (-1 : ℚ) ^ (k / 2) * (E (k / 2) : ℚ) / (k.factorial : ℚ) else 0

@[simp]
lemma coeff_E_ps (k : ℕ) :
    PowerSeries.coeff k E_ps =
      if Even k then (-1 : ℚ) ^ (k / 2) * (E (k / 2) : ℚ) / (k.factorial : ℚ) else 0 := by
  simp [E_ps]

lemma E_sum_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((2 * n).choose (2 * k) : ℤ) * E k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  change (∑ x ∈ Finset.range (m + 1), (-1 : ℤ) ^ x * ((2 * (m + 1)).choose (2 * x) : ℤ) * E x) +
      (-1 : ℤ) ^ (m + 1) * E (m + 1) = 0
  simp only [E]
  rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m + 1) *
        (if h : k < m + 1 then
          (-1 : ℤ) ^ (m + 1 - k + 1) * ((2 * (m + 1)).choose (2 * k) : ℤ) * E k
        else 0) =
      -((-1 : ℤ) ^ k * ((2 * (m + 1)).choose (2 * k) : ℤ) * E k) := by
    intro k hk
    have hlt : k < m + 1 := Finset.mem_range.mp hk
    rw [dif_pos hlt]
    have hexp : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1 - k + 1) = -((-1 : ℤ) ^ k) := by
      rw [← pow_add]
      have h1 : m + 1 + (m + 1 - k + 1) = 2 * (m + 1 - k) + k + 1 := by omega
      rw [h1, pow_succ, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ (m + 1) * ((-1) ^ (m + 1 - k + 1) * ↑((2 * (m + 1)).choose (2 * k)) * E k)
          = ((-1 : ℤ) ^ (m + 1) * (-1) ^ (m + 1 - k + 1)) * ↑((2 * (m + 1)).choose (2 * k)) * E k := by ring
      _ = -((-1 : ℤ) ^ k * ↑((2 * (m + 1)).choose (2 * k)) * E k) := by rw [hexp]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]

lemma coshPS_one_mul_E_ps : coshPS 1 * E_ps = 1 := by
  ext n
  rw [coeff_mul_range, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    simp [coeff_coshPS, E]
  · rw [if_neg hn]
    by_cases heven : Even n
    · obtain ⟨m, rfl⟩ := heven
      have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by ring
      rw [h2m]
      have hsum :
          ∑ k ∈ Finset.range (2 * m + 1),
            PowerSeries.coeff k (coshPS 1) * PowerSeries.coeff (2 * m - k) E_ps =
          ∑ j ∈ Finset.range (m + 1),
            (1 / ((2 * (m - j)).factorial : ℚ)) *
              ((-1 : ℚ) ^ j * (E j : ℚ) / ((2 * j).factorial : ℚ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) (fun k => Even k)]
        have hodd_zero :
            ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k => ¬ Even k),
              PowerSeries.coeff k (coshPS 1) * PowerSeries.coeff (2 * m - k) E_ps = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : ¬ Even k := (Finset.mem_filter.mp hk).2
          simp [coeff_coshPS, hne]
        rw [hodd_zero, add_zero]
        refine Finset.sum_nbij (fun k => m - k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
          obtain ⟨a, rfl⟩ := hk₁.2
          obtain ⟨b, rfl⟩ := hk₂.2
          dsimp only at heq
          omega
        · intro j hj
          have hj' : j < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
          refine ⟨2 * (m - j), ?_, ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul _⟩)
          · dsimp only
            omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨a, rfl⟩ := hk.2
          have hsub : 2 * m - (a + a) = 2 * (m - a) := by omega
          have he1 : Even (a + a) := ⟨a, rfl⟩
          have he2 : Even (2 * (m - a)) := even_two_mul _
          have hdiv1 : (a + a) / 2 = a := by omega
          have hdiv2 : 2 * (m - a) / 2 = m - a := by omega
          have hsub2 : m - (m - a) = a := by omega
          rw [coeff_coshPS, coeff_E_ps, hsub, if_pos he1, if_pos he2, hdiv1, hdiv2, hsub2, one_pow]
          have ha2 : a + a = 2 * a := by ring
          rw [ha2]
      rw [hsum]
      have h2m0 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrewrite :
          ∑ j ∈ Finset.range (m + 1),
            (1 / ((2 * (m - j)).factorial : ℚ)) *
              ((-1 : ℚ) ^ j * (E j : ℚ) / ((2 * j).factorial : ℚ)) =
          (∑ j ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ j * ((2 * m).choose (2 * j) : ℚ) * (E j : ℚ)) / ((2 * m).factorial : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h2j : 2 * j ≤ 2 * m := by omega
        have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
        have hfac : ((2 * m).choose (2 * j) : ℚ) * ((2 * j).factorial : ℚ) *
            ((2 * (m - j)).factorial : ℚ) = ((2 * m).factorial : ℚ) := by
          rw [← hsub]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2j
        have hf1 : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (m - j)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hf1, hf2, h2m0]
        rw [← hfac]
        ring
      rw [hrewrite]
      have hz : (∑ j ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ j * ((2 * m).choose (2 * j) : ℚ) * (E j : ℚ)) = 0 := by
        exact_mod_cast E_sum_eq_zero m hm
      rw [hz, zero_div]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hk_even : Even k
      · have hnk_odd : ¬ Even (n - k) := by
          intro h
          apply heven
          have : k + (n - k) = n := Nat.add_sub_cancel' hkn
          rw [← this]
          exact hk_even.add h
        simp [coeff_E_ps, hnk_odd]
      · simp [coeff_coshPS, hk_even]

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ j k : ℕ, k < j → PowerSeries.coeff k (f ^ j) = 0
  | 0, _, hk => by omega
  | j + 1, k, hk => by
    rw [pow_succ, coeff_mul_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : i < j
    · rw [coeff_pow_eq_zero_of_lt f hf j i h, zero_mul]
    · have hki : k - i = 0 := by omega
      rw [hki, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]

lemma coeff_mul_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] (g f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0) (j k : ℕ) (hk : k < j) :
    PowerSeries.coeff k (g * f ^ j) = 0 := by
  rw [coeff_mul_range]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_pow_eq_zero_of_lt f hf j (k - i) (by omega), mul_zero]

/-- Integer finite difference operator `Δ^j f = ∑_{i=0}^j (-1)^(j-i) C(j, i) f(i)`. -/
def finDiffZ (j : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * f i

/-- Rational finite difference operator. -/
def finDiffQ (j : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f i

lemma finDiffQ_intCast (j : ℕ) (f : ℕ → ℤ) :
    finDiffQ j (fun i => (f i : ℚ)) = (finDiffZ j f : ℚ) := by
  simp [finDiffQ, finDiffZ]

lemma E_finDiff_formula (N M : ℕ) (hM : 2 * N ≤ M) :
    (-1 : ℚ) ^ N * (E N : ℚ) =
      ∑ j ∈ Finset.range (M + 1),
        (-1 : ℚ) ^ j / (2 : ℚ) ^ j *
          finDiffQ j (fun i => ((2 * i + 1 : ℚ)) ^ (2 * N)) := by
  set u : PowerSeries ℚ := PowerSeries.C (1 / 2 : ℚ) * (expPS 2 - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, expPS]
  have hhalf : PowerSeries.C (1 / 2 : ℚ) + PowerSeries.C (1 / 2 : ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_add]
    norm_num
  have hcu : coshPS 1 * expPS 1 = 1 + u := by
    simp only [coshPS, u]
    rw [mul_assoc, add_mul, expPS_mul, expPS_mul]
    norm_num [expPS_zero]
    linear_combination hhalf
  have hgeom : (1 + u) * ∑ j ∈ Finset.range (M + 1), (-u) ^ j = 1 - (-u) ^ (M + 1) := by
    have h1 : (1 - (-u)) * ∑ j ∈ Finset.range (M + 1), (-u) ^ j = 1 - (-u) ^ (M + 1) := by
      have := geom_sum_mul (-u) (M + 1)
      linear_combination -this
    simpa [sub_neg_eq_add] using h1
  have hEeq : E_ps - E_ps * (-u) ^ (M + 1) = expPS 1 * ∑ j ∈ Finset.range (M + 1), (-u) ^ j := by
    calc
      E_ps - E_ps * (-u) ^ (M + 1)
          = E_ps * (1 - (-u) ^ (M + 1)) := by ring
      _ = E_ps * ((1 + u) * ∑ j ∈ Finset.range (M + 1), (-u) ^ j) := by rw [← hgeom]
      _ = E_ps * ((coshPS 1 * expPS 1) * ∑ j ∈ Finset.range (M + 1), (-u) ^ j) := by rw [← hcu]
      _ = (coshPS 1 * E_ps) * (expPS 1 * ∑ j ∈ Finset.range (M + 1), (-u) ^ j) := by ring
      _ = expPS 1 * ∑ j ∈ Finset.range (M + 1), (-u) ^ j := by rw [coshPS_one_mul_E_ps, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff (2 * N)) hEeq
  have hzero : PowerSeries.coeff (2 * N) (E_ps * (-u) ^ (M + 1)) = 0 := by
    apply coeff_mul_pow_eq_zero_of_lt
    · simp [hu0]
    · omega
  rw [map_sub, hzero, sub_zero, coeff_E_ps, if_pos (even_two_mul N),
      Nat.mul_div_right N (by norm_num)] at hcoeff
  rw [Finset.mul_sum, map_sum] at hcoeff
  have hfac0 : ((2 * N).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul : (-1 : ℚ) ^ N * (E N : ℚ) =
      ((2 * N).factorial : ℚ) * PowerSeries.coeff (2 * N) (E_ps) := by
    rw [coeff_E_ps, if_pos (even_two_mul N), Nat.mul_div_right N (by norm_num)]
    field_simp [hfac0]
  rw [hmul, coeff_E_ps, if_pos (even_two_mul N), Nat.mul_div_right N (by norm_num), hcoeff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : expPS 1 * (-u) ^ j =
      PowerSeries.C ((-1 : ℚ) ^ j / (2 : ℚ) ^ j) *
        ∑ i ∈ Finset.range (j + 1),
          PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) * expPS (2 * (i : ℚ) + 1) := by
    have h1 : (-u) ^ j = PowerSeries.C ((-1 : ℚ) ^ j / (2 : ℚ) ^ j) * (expPS 2 - 1) ^ j := by
      simp only [u]
      have : -(PowerSeries.C (1 / 2 : ℚ) * (expPS 2 - 1)) =
          PowerSeries.C (-1 / 2 : ℚ) * (expPS 2 - 1) := by
        rw [← neg_mul, ← map_neg]
        congr 1
        ring
      rw [this, mul_pow, ← map_pow, div_pow]
    rw [h1]
    have hbin : (expPS 2 - 1) ^ j =
        ∑ i ∈ Finset.range (j + 1),
          PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) * expPS (2 * (i : ℚ)) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expPS_pow]
      have hC : (-1 : PowerSeries ℚ) ^ (j - i) * (j.choose i : PowerSeries ℚ) =
          PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) := by
        rw [map_mul, map_pow, map_neg, map_one, map_natCast]
      calc
        expPS ((i : ℚ) * 2) * (-1) ^ (j - i) * ↑(j.choose i)
            = ((-1 : PowerSeries ℚ) ^ (j - i) * ↑(j.choose i)) * expPS ((i : ℚ) * 2) := by ring
        _ = PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) * expPS (2 * (i : ℚ)) := by
            rw [hC, mul_comm (i : ℚ) 2]
    rw [hbin]
    calc
      expPS 1 * (PowerSeries.C ((-1 : ℚ) ^ j / (2 : ℚ) ^ j) *
          ∑ i ∈ Finset.range (j + 1),
            PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) * expPS (2 * (i : ℚ)))
          = PowerSeries.C ((-1 : ℚ) ^ j / (2 : ℚ) ^ j) *
              ∑ i ∈ Finset.range (j + 1),
                PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) *
                  (expPS (2 * (i : ℚ)) * expPS 1) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = PowerSeries.C ((-1 : ℚ) ^ j / (2 : ℚ) ^ j) *
            ∑ i ∈ Finset.range (j + 1),
              PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) * expPS (2 * (i : ℚ) + 1) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [expPS_mul]
  rw [hterm, PowerSeries.coeff_C_mul, map_sum]
  simp only [PowerSeries.coeff_C_mul, coeff_expPS, finDiffQ]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hfac0]

/-! ### Part 2: Finite differences of polynomials and the `p = 2` congruence -/

lemma finDiffQ_succ (j : ℕ) (f : ℕ → ℚ) :
    finDiffQ (j + 1) f = finDiffQ j (fun i => f (i + 1) - f i) := by
  simp only [finDiffQ]
  have h1 : ∑ i ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (f (i + 1) - f i) =
    (∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f (i + 1)) -
    (∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℚ) ^ (j + 1 - i) * ((j + 1).choose i : ℚ) * f i)]
  rw [Finset.sum_range_succ (fun i => (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f (i + 1))]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f i)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
  rw [Finset.sum_range_succ (fun i => (-1 : ℚ) ^ (j + 1 - (i + 1)) * ((j + 1).choose (i + 1) : ℚ) * f (i + 1))]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
  have hmid :
      ∑ i ∈ Finset.range j,
        (-1 : ℚ) ^ (j + 1 - (i + 1)) * ((j + 1).choose (i + 1) : ℚ) * f (i + 1) =
      (∑ i ∈ Finset.range j, (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * f (i + 1)) -
      (∑ i ∈ Finset.range j, (-1 : ℚ) ^ (j - (i + 1)) * (j.choose (i + 1) : ℚ) * f (i + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i < j := Finset.mem_range.mp hi
    have hch : ((j + 1).choose (i + 1) : ℚ) = (j.choose i : ℚ) + (j.choose (i + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ j i
    have hsub1 : j + 1 - (i + 1) = j - i := by omega
    have hsub2 : j - i = (j - (i + 1)) + 1 := by omega
    rw [hsub1, hch, hsub2, pow_succ]
    ring
  rw [hmid, pow_succ]
  ring

lemma finDiffQ_const_mul (j : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    finDiffQ j (fun i => c * f i) = c * finDiffQ j f := by
  simp only [finDiffQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma finDiffQ_sum {ι : Type*} (s : Finset ι) (j : ℕ) (f : ι → ℕ → ℚ) :
    finDiffQ j (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, finDiffQ j (f a) := by
  simp only [finDiffQ, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma finDiffQ_pow_eq_zero : ∀ j d : ℕ, d < j → finDiffQ j (fun i => (i : ℚ) ^ d) = 0
  | 0, _, h => by omega
  | j + 1, d, h => by
    rw [finDiffQ_succ]
    have hdiff : ∀ i : ℕ, ((i + 1 : ℕ) : ℚ) ^ d - (i : ℚ) ^ d =
        ∑ m ∈ Finset.range d, (d.choose m : ℚ) * (i : ℚ) ^ m := by
      intro i
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hdiff]
    rw [finDiffQ_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [finDiffQ_const_mul, finDiffQ_pow_eq_zero j m (by have := Finset.mem_range.mp hm; omega), mul_zero]

/-- Triangular number `i * (i + 1) / 2` as an integer. -/
def tri (i : ℕ) : ℤ := ((i * (i + 1) / 2 : ℕ) : ℤ)

lemma two_mul_tri (i : ℕ) : 2 * tri i = (i : ℤ) * ((i : ℤ) + 1) := by
  have heven : 2 ∣ i * (i + 1) := Nat.even_mul_succ_self i |>.two_dvd
  have hnat : 2 * (i * (i + 1) / 2) = i * (i + 1) := Nat.mul_div_cancel' heven
  simp only [tri]
  exact_mod_cast hnat

lemma sq_two_mul_add_one (i : ℕ) : (2 * (i : ℤ) + 1) ^ 2 = 1 + 8 * tri i := by
  have h := two_mul_tri i
  linarith [show (2 * (i : ℤ) + 1) ^ 2 = 1 + 4 * ((i : ℤ) * ((i : ℤ) + 1)) by ring]

lemma finDiffQ_tri_pow_eq_zero (j d : ℕ) (h : 2 * d < j) :
    finDiffQ j (fun i => (tri i : ℚ) ^ d) = 0 := by
  have htri : ∀ i : ℕ, (tri i : ℚ) ^ d =
      (1 / (2 : ℚ) ^ d) * ∑ m ∈ Finset.range (d + 1), (d.choose m : ℚ) * (i : ℚ) ^ (d + m) := by
    intro i
    have ht : (tri i : ℚ) = (1 / 2 : ℚ) * ((i : ℚ) * ((i : ℚ) + 1)) := by
      have h2 : (2 : ℚ) * (tri i : ℚ) = (i : ℚ) * ((i : ℚ) + 1) := by exact_mod_cast two_mul_tri i
      linarith
    rw [ht, mul_pow, one_div, inv_pow, ← one_div, mul_pow]
    congr 1
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_one]
    rw [pow_add]
    ring
  simp_rw [htri]
  rw [finDiffQ_const_mul, finDiffQ_sum]
  have hzero : ∑ m ∈ Finset.range (d + 1), finDiffQ j (fun i => (d.choose m : ℚ) * (i : ℚ) ^ (d + m)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [finDiffQ_const_mul, finDiffQ_pow_eq_zero j (d + m) (by omega), mul_zero]
  rw [hzero, mul_zero]

lemma padicValNat_lt_self (p d : ℕ) [hp : Fact p.Prime] (hd : 1 ≤ d) :
    padicValNat p d < d := by
  have h1 : p ^ padicValNat p d ∣ d := pow_padicValNat_dvd
  have h2 : p ^ padicValNat p d ≤ d := Nat.le_of_dvd (by omega) h1
  have h3 : padicValNat p d < p ^ padicValNat p d := Nat.lt_pow_self hp.out.one_lt
  omega

lemma two_pow_dvd_choose_mul (N d j : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hdN : d ≤ N) (hj : j ≤ 2 * d) :
    2 ^ (padicValNat 2 N + 1) ∣ 2 ^ (3 * d - j) * N.choose d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hch_ne : N.choose d ≠ 0 := Nat.choose_pos hdN |>.ne'
  have hrec : d * N.choose d = N * (N - 1).choose (d - 1) := by
    cases N with
    | zero => omega
    | succ N' =>
      cases d with
      | zero => omega
      | succ d' =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq N' d').symm
  have hv_le : padicValNat 2 N ≤ padicValNat 2 d + padicValNat 2 (N.choose d) := by
    have hch2_ne : (N - 1).choose (d - 1) ≠ 0 := Nat.choose_pos (by omega) |>.ne'
    have hval := congrArg (padicValNat 2) hrec
    rw [padicValNat.mul (by omega) hch_ne, padicValNat.mul (by omega) hch2_ne] at hval
    omega
  have hvd : padicValNat 2 d < d := padicValNat_lt_self 2 d hd
  have hexp : padicValNat 2 N + 1 ≤ (3 * d - j) + padicValNat 2 (N.choose d) := by omega
  calc
    2 ^ (padicValNat 2 N + 1)
        ∣ 2 ^ ((3 * d - j) + padicValNat 2 (N.choose d)) := Nat.pow_dvd_pow 2 hexp
    _ = 2 ^ (3 * d - j) * 2 ^ padicValNat 2 (N.choose d) := pow_add 2 _ _
    _ ∣ 2 ^ (3 * d - j) * N.choose d := Nat.mul_dvd_mul_left _ pow_padicValNat_dvd

lemma E_two_adic_dvd (N : ℕ) (hN : 1 ≤ N) :
    ((2 : ℤ) ^ (padicValNat 2 N + 1)) ∣ (-1 : ℤ) ^ N * E N - 1 := by
  have hfd := E_finDiff_formula N (2 * N) le_rfl
  rw [Finset.sum_range_succ'] at hfd
  have hj0 : (-1 : ℚ) ^ 0 / (2 : ℚ) ^ 0 * finDiffQ 0 (fun i => (2 * (i : ℚ) + 1) ^ (2 * N)) = 1 := by
    simp [finDiffQ]
  rw [hj0] at hfd
  have hsub : ((-1 : ℤ) ^ N * E N - 1 : ℚ) =
      ∑ j ∈ Finset.range (2 * N),
        (-1 : ℚ) ^ (j + 1) / (2 : ℚ) ^ (j + 1) *
          finDiffQ (j + 1) (fun i => (2 * (i : ℚ) + 1) ^ (2 * N)) := by
    push_cast
    linarith
  have hpow : ∀ i : ℕ, (2 * (i : ℚ) + 1) ^ (2 * N) =
      ∑ d ∈ Finset.range (N + 1), (N.choose d : ℚ) * (8 : ℚ) ^ d * (tri i : ℚ) ^ d := by
    intro i
    have hsq : (2 * (i : ℚ) + 1) ^ 2 = 1 + 8 * (tri i : ℚ) := by
      exact_mod_cast sq_two_mul_add_one i
    rw [pow_mul, hsq, add_comm, add_pow]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [one_pow, mul_one, mul_pow]
    ring
  simp_rw [hpow] at hsub
  have hterm_dvd : ∀ j ∈ Finset.range (2 * N),
      ∃ z : ℤ, (-1 : ℚ) ^ (j + 1) / (2 : ℚ) ^ (j + 1) *
        finDiffQ (j + 1) (fun i => ∑ d ∈ Finset.range (N + 1),
          (N.choose d : ℚ) * (8 : ℚ) ^ d * (tri i : ℚ) ^ d) =
        ((2 : ℤ) ^ (padicValNat 2 N + 1) * z : ℚ) := by
    intro j _
    rw [finDiffQ_sum, Finset.mul_sum]
    suffices hinner : ∀ d ∈ Finset.range (N + 1),
        ∃ z : ℤ, (-1 : ℚ) ^ (j + 1) / (2 : ℚ) ^ (j + 1) *
          finDiffQ (j + 1) (fun i => (N.choose d : ℚ) * (8 : ℚ) ^ d * (tri i : ℚ) ^ d) =
          ((2 : ℤ) ^ (padicValNat 2 N + 1) * z : ℚ) by
      choose f hf using hinner
      refine ⟨∑ d ∈ (Finset.range (N + 1)).attach, f d.1 d.2, ?_⟩
      rw [← Finset.sum_attach (Finset.range (N + 1))]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => hf d.1 d.2
    intro d hd
    have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [finDiffQ_const_mul]
    by_cases hlt : 2 * d < j + 1
    · rw [finDiffQ_tri_pow_eq_zero (j + 1) d hlt, mul_zero, mul_zero]
      exact ⟨0, by simp⟩
    · have hjle : j + 1 ≤ 2 * d := by omega
      have hd1 : 1 ≤ d := by omega
      have hdiv_nat := two_pow_dvd_choose_mul N d (j + 1) hN hd1 hdN hjle
      obtain ⟨q, hq⟩ := hdiv_nat
      refine ⟨(-1 : ℤ) ^ (j + 1) * (q : ℤ) * finDiffZ (j + 1) (fun i => (tri i) ^ d), ?_⟩
      have hcast : finDiffQ (j + 1) (fun i => (tri i : ℚ) ^ d) =
          (finDiffZ (j + 1) (fun i => (tri i) ^ d) : ℚ) := by
        simpa [Int.cast_pow] using finDiffQ_intCast (j + 1) (fun i => (tri i) ^ d)
      rw [hcast]
      have h8 : (8 : ℚ) ^ d = (2 : ℚ) ^ (3 * d - (j + 1)) * (2 : ℚ) ^ (j + 1) := by
        have h3 : (8 : ℚ) ^ d = (2 : ℚ) ^ (3 * d) := by
          rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul]
        rw [h3, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h2ne : (2 : ℚ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hqQ : (2 : ℚ) ^ (3 * d - (j + 1)) * (N.choose d : ℚ) =
          (2 : ℚ) ^ (padicValNat 2 N + 1) * (q : ℚ) := by
        exact_mod_cast hq
      push_cast
      rw [h8]
      calc
        (-1 : ℚ) ^ (j + 1) / 2 ^ (j + 1) *
            (↑(N.choose d) * (2 ^ (3 * d - (j + 1)) * 2 ^ (j + 1)) *
              ↑(finDiffZ (j + 1) fun i => tri i ^ d))
            = (-1 : ℚ) ^ (j + 1) * (2 ^ (3 * d - (j + 1)) * ↑(N.choose d)) *
                ↑(finDiffZ (j + 1) fun i => tri i ^ d) := by
              field_simp [h2ne]
        _ = (-1 : ℚ) ^ (j + 1) * (2 ^ (padicValNat 2 N + 1) * ↑q) *
              ↑(finDiffZ (j + 1) fun i => tri i ^ d) := by rw [hqQ]
        _ = 2 ^ (padicValNat 2 N + 1) *
              ((-1 : ℚ) ^ (j + 1) * ↑q * ↑(finDiffZ (j + 1) fun i => tri i ^ d)) := by ring
  choose g hg using hterm_dvd
  have hsum_eq : ((-1 : ℤ) ^ N * E N - 1 : ℚ) =
      ((2 : ℤ) ^ (padicValNat 2 N + 1) * ∑ j ∈ (Finset.range (2 * N)).attach, g j.1 j.2 : ℚ) := by
    rw [hsub, ← Finset.sum_attach (Finset.range (2 * N))]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => hg j.1 j.2
  have hint : (-1 : ℤ) ^ N * E N - 1 =
      (2 : ℤ) ^ (padicValNat 2 N + 1) * ∑ j ∈ (Finset.range (2 * N)).attach, g j.1 j.2 := by
    exact_mod_cast hsum_eq
  exact ⟨_, hint⟩

lemma E_two_mul_two_adic_dvd (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℤ) ^ (padicValNat 2 k + 2)) ∣ E (2 * k) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := E_two_adic_dvd (2 * k) (by omega)
  have hv : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num), add_comm]
  rw [hv, Even.neg_one_pow (even_two_mul k), one_mul] at h
  exact h

/-! ### Part 3: Odd prime congruence `p^r ∣ E(2 * p^r * d) - E(2 * p^(r-1) * d)` -/

lemma pow_sub_pow_dvd_prime_pow (p r d : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hd : 1 ≤ d) (u : ℤ) :
    ((p : ℤ) ^ r) ∣ u ^ (4 * p ^ r * d) - u ^ (4 * p ^ (r - 1) * d) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases hdiv : (p : ℤ) ∣ u
  · have hge : r ≤ 4 * p ^ (r - 1) * d := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpow : r - 1 < p ^ (r - 1) := Nat.lt_pow_self hp.one_lt
      have : r ≤ p ^ (r - 1) := by omega
      nlinarith
    have hge2 : r ≤ 4 * p ^ r * d := by
      have : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      nlinarith
    have h1 : ((p : ℤ) ^ r) ∣ u ^ (4 * p ^ r * d) :=
      dvd_trans (pow_dvd_pow_of_dvd hdiv r) (pow_dvd_pow u hge2)
    have h2 : ((p : ℤ) ^ r) ∣ u ^ (4 * p ^ (r - 1) * d) :=
      dvd_trans (pow_dvd_pow_of_dvd hdiv r) (pow_dvd_pow u hge)
    have hz1 : ((u ^ (4 * p ^ r * d) : ℤ) : ZMod (p ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
    have hz2 : ((u ^ (4 * p ^ (r - 1) * d) : ℤ) : ZMod (p ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
    push_cast at hz1 hz2
    rw [hz1, hz2, sub_self]
  · have hcop : IsCoprime u ((p : ℤ) ^ r) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpz.coprime_iff_not_dvd.mpr hdiv).symm.pow_right
    have hunit : IsUnit (u : ZMod (p ^ r)) := by
      obtain ⟨x, y, hxy⟩ := hcop
      refine isUnit_iff_exists_inv.mpr ⟨(x : ZMod (p ^ r)), ?_⟩
      have hcast := congrArg (Int.cast (R := ZMod (p ^ r))) hxy
      push_cast at hcast
      have hpr0 : ((p : ZMod (p ^ r)) ^ r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpr0, mul_zero, add_zero] at hcast
      rw [mul_comm]
      exact hcast
    obtain ⟨v, hv⟩ := hunit
    rw [← hv]
    have htot : Nat.totient (p ^ r) = p ^ (r - 1) * (p - 1) := Nat.totient_prime_pow hp hr
    have hexp : 4 * p ^ r * d = 4 * p ^ (r - 1) * d + Nat.totient (p ^ r) * (4 * d) := by
      rw [htot]
      have hpr : p ^ r = p ^ (r - 1) * p := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      rw [hpr]
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1]
      ring
    rw [hexp, pow_add, pow_mul (v : ZMod (p ^ r)) (p ^ r).totient (4 * d),
        ← Units.val_pow_eq_pow_val v (p ^ r).totient, ZMod.pow_totient v,
        Units.val_one, one_pow, mul_one, sub_self]

lemma E_prime_pow_sub_dvd (p r d : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    ((p : ℤ) ^ r) ∣ E (2 * p ^ r * d) - E (2 * p ^ (r - 1) * d) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h1 := E_two_mul_two_adic_dvd (2 ^ r * d) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have h2 := E_two_mul_two_adic_dvd (2 ^ (r - 1) * d) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv1 : r ≤ padicValNat 2 (2 ^ r * d) + 2 := by
      rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
      omega
    have hv2 : r ≤ padicValNat 2 (2 ^ (r - 1) * d) + 2 := by
      rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
      omega
    have hd1 : ((2 : ℤ) ^ r) ∣ E (2 * (2 ^ r * d)) - 1 :=
      dvd_trans (pow_dvd_pow _ hv1) h1
    have hd2 : ((2 : ℤ) ^ r) ∣ E (2 * (2 ^ (r - 1) * d)) - 1 :=
      dvd_trans (pow_dvd_pow _ hv2) h2
    have hsub := dvd_sub hd1 hd2
    simpa [mul_assoc] using hsub
  · set N₁ := 2 * p ^ r * d
    set N₂ := 2 * p ^ (r - 1) * d
    set M := 4 * p ^ r * d
    have hle1 : 2 * N₁ ≤ M := by
      change 2 * (2 * p ^ r * d) ≤ 4 * p ^ r * d
      linarith
    have hle2 : 2 * N₂ ≤ M := by
      have : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      change 2 * (2 * p ^ (r - 1) * d) ≤ 4 * p ^ r * d
      nlinarith
    have hf1 := E_finDiff_formula N₁ M hle1
    have hf2 := E_finDiff_formula N₂ M hle2
    have hev1 : Even N₁ := ⟨p ^ r * d, by change 2 * p ^ r * d = p ^ r * d + p ^ r * d; ring⟩
    have hev2 : Even N₂ := ⟨p ^ (r - 1) * d, by change 2 * p ^ (r - 1) * d = p ^ (r - 1) * d + p ^ (r - 1) * d; ring⟩
    rw [hev1.neg_one_pow, one_mul] at hf1
    rw [hev2.neg_one_pow, one_mul] at hf2
    have hdiff : ((2 : ℤ) ^ M * (E N₁ - E N₂) : ℚ) =
        ((∑ j ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (M - j) *
            finDiffZ j (fun i => (2 * (i : ℤ) + 1) ^ (2 * N₁) - (2 * (i : ℤ) + 1) ^ (2 * N₂)) : ℤ) : ℚ) := by
      push_cast
      rw [hf1, hf2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2ne : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2M : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - j) * (2 : ℚ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjM]
      have hfdsub : finDiffQ j (fun i => (2 * (i : ℚ) + 1) ^ (2 * N₁)) -
          finDiffQ j (fun i => (2 * (i : ℚ) + 1) ^ (2 * N₂)) =
          (finDiffZ j (fun i => (2 * (i : ℤ) + 1) ^ (2 * N₁) - (2 * (i : ℤ) + 1) ^ (2 * N₂)) : ℚ) := by
        rw [← finDiffQ_intCast]
        simp only [finDiffQ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [← mul_sub, hfdsub, h2M]
      field_simp [h2ne]
    have hdiffZ : (2 : ℤ) ^ M * (E N₁ - E N₂) =
        ∑ j ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (M - j) *
            finDiffZ j (fun i => (2 * (i : ℤ) + 1) ^ (2 * N₁) - (2 * (i : ℤ) + 1) ^ (2 * N₂)) := by
      exact_mod_cast hdiff
    have hdvd_mul : ((p : ℤ) ^ r) ∣ (2 : ℤ) ^ M * (E N₁ - E N₂) := by
      rw [hdiffZ]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
      refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
      have h2N1 : 2 * N₁ = 4 * p ^ r * d := by ring
      have h2N2 : 2 * N₂ = 4 * p ^ (r - 1) * d := by ring
      rw [h2N1, h2N2]
      exact pow_sub_pow_dvd_prime_pow p r d hp hr hd (2 * (i : ℤ) + 1)
    have hcop : IsCoprime ((p : ℤ) ^ r) ((2 : ℤ) ^ M) := by
      have hnat : Nat.Coprime (p ^ r) (2 ^ M) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow r M
      exact_mod_cast hnat.isCoprime
    exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-! ### Part 4: Formal derivative, Möbius inversion, and integrality of `a(n)` -/

noncomputable def psDeriv (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

@[simp]
lemma coeff_psDeriv (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

lemma psDeriv_zero : psDeriv 0 = 0 := by
  ext n; simp

lemma psDeriv_one : psDeriv 1 = 0 := by
  ext n; simp [PowerSeries.coeff_one]

lemma psDeriv_C (c : ℚ) : psDeriv (PowerSeries.C c) = 0 := by
  ext n; simp

lemma psDeriv_add (f g : PowerSeries ℚ) : psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n; simp [mul_add]

lemma psDeriv_sub (f g : PowerSeries ℚ) : psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n; simp [mul_sub]

lemma psDeriv_neg (f : PowerSeries ℚ) : psDeriv (-f) = -psDeriv f := by
  ext n; simp

lemma psDeriv_C_mul (c : ℚ) (f : PowerSeries ℚ) :
    psDeriv (PowerSeries.C c * f) = PowerSeries.C c * psDeriv f := by
  ext n; simp [PowerSeries.coeff_C_mul]; ring

lemma psDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    psDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, psDeriv (f i) := by
  ext n; simp [Finset.mul_sum]

lemma psDeriv_mul (f g : PowerSeries ℚ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  rw [coeff_psDeriv, map_add, coeff_mul_range, coeff_mul_range, coeff_mul_range]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (psDeriv f) * PowerSeries.coeff (n - k) g =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n + 1 - (k + 1)) g := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Nat.succ_sub_succ_eq_sub]
  have h2 :
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k f * PowerSeries.coeff (n - k) (psDeriv g) =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n - k + 1 = n + 1 - k := by omega
    rw [coeff_psDeriv, hsub]
    ring
  rw [h1, h2]
  have hlhs :
      ((n + 1 : ℕ) : ℚ) *
        ∑ k ∈ Finset.range (n + 2), PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      (∑ k ∈ Finset.range (n + 2),
        ((k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) +
      (∑ k ∈ Finset.range (n + 2),
        ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : ((k : ℕ) : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hkn
    calc
      ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g)
          = (((k : ℕ) : ℚ) + ((n + 1 - k : ℕ) : ℚ)) *
              (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by rw [hadd]
      _ = ((k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
          ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by ring
  rw [hlhs]
  have ha :
      ∑ k ∈ Finset.range (n + 2),
        ((k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n + 1 - (k + 1)) g := by
    rw [Finset.sum_range_succ']
    simp
  have hb :
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
    rw [Finset.sum_range_succ]
    simp
  rw [ha, hb]

lemma psDeriv_pow (f : PowerSeries ℚ) :
    ∀ k : ℕ, psDeriv (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * psDeriv f
  | 0 => by simp [psDeriv_one]
  | k + 1 => by
    rw [pow_succ, psDeriv_mul, psDeriv_pow f k]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hC : PowerSeries.C ((k' + 1 + 1 : ℕ) : ℚ) =
          PowerSeries.C ((k' + 1 : ℕ) : ℚ) + 1 := by
        push_cast
        rw [map_add, map_one]
      rw [hC, pow_succ]
      ring

lemma psDeriv_unit_inv (u : (PowerSeries ℚ)ˣ) :
    psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ) =
      -(((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ^ 2 * psDeriv (u : PowerSeries ℚ)) := by
  have h1 : psDeriv ((u : PowerSeries ℚ) * (u⁻¹ : (PowerSeries ℚ)ˣ)) = 0 := by
    rw [Units.mul_inv, psDeriv_one]
  rw [psDeriv_mul] at h1
  have h2 : ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
      (psDeriv (u : PowerSeries ℚ) * (u⁻¹ : (PowerSeries ℚ)ˣ) +
        (u : PowerSeries ℚ) * psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ)) = 0 := by
    rw [h1, mul_zero]
  have hmul : ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (u : PowerSeries ℚ) = 1 := Units.inv_mul u
  have h3 : ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ^ 2 * psDeriv (u : PowerSeries ℚ) +
      psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ) = 0 := by
    calc
      ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ^ 2 * psDeriv (u : PowerSeries ℚ) +
          psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ)
          = ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
              (psDeriv (u : PowerSeries ℚ) * (u⁻¹ : (PowerSeries ℚ)ˣ)) +
            (((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (u : PowerSeries ℚ)) *
              psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ) := by rw [hmul]; ring
      _ = ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            (psDeriv (u : PowerSeries ℚ) * (u⁻¹ : (PowerSeries ℚ)ˣ) +
              (u : PowerSeries ℚ) * psDeriv (u⁻¹ : (PowerSeries ℚ)ˣ)) := by ring
      _ = 0 := h2
  linear_combination h3

lemma psDeriv_unit_zpow (u : (PowerSeries ℚ)ˣ) (k : ℤ) :
    psDeriv ((u ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.C (k : ℚ) * ((u ^ (k - 1) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        psDeriv (u : PowerSeries ℚ) := by
  cases k with
  | ofNat n =>
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [psDeriv_pow]
    cases n with
    | zero => simp
    | succ n' =>
      have : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by omega
      rw [this, zpow_natCast, Units.val_pow_eq_pow_val, Nat.add_sub_cancel]
  | negSucc n =>
    simp only [zpow_negSucc]
    have hinv : ((u ^ (n + 1))⁻¹ : (PowerSeries ℚ)ˣ) = (u⁻¹) ^ (n + 1) := by
      rw [inv_pow]
    rw [hinv, Units.val_pow_eq_pow_val, psDeriv_pow, psDeriv_unit_inv]
    simp only [Nat.add_sub_cancel, Int.cast_negSucc]
    have hpow : (((u ^ (Int.negSucc n - 1) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
        ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ^ (n + 2) := by
      have heq : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [heq, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hpow, map_neg]
    ring

lemma psDeriv_X_pow (d : ℕ) (hd : 1 ≤ d) :
    psDeriv (PowerSeries.X ^ d : PowerSeries ℚ) =
      PowerSeries.C (d : ℚ) * PowerSeries.X ^ (d - 1) := by
  ext n
  rw [coeff_psDeriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2
  · rw [h1]
  · omega
  · omega
  · ring

lemma psDeriv_X : psDeriv (PowerSeries.X : PowerSeries ℚ) = 1 := by
  have h := psDeriv_X_pow 1 le_rfl
  simpa using h

lemma psDeriv_prod_units {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries ℚ)ˣ)
    (L : ι → PowerSeries ℚ)
    (hL : ∀ i ∈ s, psDeriv (u i : PowerSeries ℚ) = L i * (u i : PowerSeries ℚ)) :
    psDeriv ((∏ i ∈ s, u i : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (∑ i ∈ s, L i) * ((∏ i ∈ s, u i : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psDeriv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul, psDeriv_mul, Finset.sum_insert ha]
    rw [hL a (Finset.mem_insert_self a s)]
    rw [ih (fun i hi => hL i (Finset.mem_insert_of_mem hi))]
    ring

/-- Möbius transform `b(n) = ∑_{d ∣ n} μ(n / d) * E(2 * d)`. -/
def bSeq (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * E (2 * d)

lemma sum_divisors_bSeq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, bSeq d = E (2 * n) := by
  have h1 := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => if k = 0 then (0 : ℤ) else bSeq k)
    (g := fun k => if k = 0 then (0 : ℤ) else E (2 * k))
  have hmb : ∀ m : ℕ, 0 < m →
      ∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * (if x.2 = 0 then (0 : ℤ) else E (2 * x.2)) =
      (if m = 0 then (0 : ℤ) else bSeq m) := by
    intro m hm
    rw [if_neg hm.ne', Nat.sum_divisorsAntidiagonal' (fun a b =>
      (ArithmeticFunction.moebius a : ℤ) * (if b = 0 then (0 : ℤ) else E (2 * b)))]
    unfold bSeq
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
    rw [if_neg hd0]
  have hinv := (h1.mpr (fun m hm => by
    have := hmb m hm
    simpa [mul_comm] using this)) n (by omega)
  rw [if_neg (by omega)] at hinv
  rw [← hinv]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
  rw [if_neg hd0]

lemma prime_pow_dvd_bSeq (p r m : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hcop : Nat.Coprime (p ^ r) m) :
    ((p : ℤ) ^ r) ∣ bSeq (p ^ r * m) := by
  unfold bSeq
  have hdiv : (p ^ r * m).divisors =
      ((p ^ r).divisors ×ˢ m.divisors).image (fun x => x.1 * x.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd, hne⟩
      have hne1 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
      have hne2 : m ≠ 0 := by omega
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      exact ⟨a, b, ⟨⟨ha, hne1⟩, ⟨hb, hne2⟩⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hne1⟩, ⟨hb, hne2⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ha hb, mul_ne_zero hne1 hne2⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ((p ^ r).divisors ×ˢ m.divisors : Finset (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have hcop1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1
    have hcop2 : Nat.Coprime a₂ b₁ := (hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1
    have ha12 : a₁ ∣ a₂ := hcop1.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
    have ha21 : a₂ ∣ a₁ := hcop2.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
    have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
    have ha0 : a₁ ≠ 0 := ne_zero_of_dvd_ne_zero h₁.1.2 h₁.1.1
    dsimp only at heq
    rw [ha] at heq
    have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (ha ▸ ha0)) heq
    exact Prod.ext ha hb
  rw [hdiv, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy), Finset.sum_product_right]
  refine Finset.dvd_sum fun d₂ hd₂ => ?_
  have hd₂_dvd : d₂ ∣ m := (Nat.mem_divisors.mp hd₂).1
  have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
  have hinner :
      ∑ d₁ ∈ (p ^ r).divisors,
        (ArithmeticFunction.moebius (p ^ r * m / (d₁ * d₂)) : ℤ) * E (2 * (d₁ * d₂)) =
      (ArithmeticFunction.moebius (m / d₂) : ℤ) *
        (E (2 * p ^ r * d₂) - E (2 * p ^ (r - 1) * d₂)) := by
    have hrewrite :
        ∑ d₁ ∈ (p ^ r).divisors,
          (ArithmeticFunction.moebius (p ^ r * m / (d₁ * d₂)) : ℤ) * E (2 * (d₁ * d₂)) =
        (ArithmeticFunction.moebius (m / d₂) : ℤ) *
          ∑ d₁ ∈ (p ^ r).divisors,
            (ArithmeticFunction.moebius (p ^ r / d₁) : ℤ) * E (2 * d₁ * d₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      have hd₁_dvd : d₁ ∣ p ^ r := (Nat.mem_divisors.mp hd₁).1
      have hdiv_eq : p ^ r * m / (d₁ * d₂) = (p ^ r / d₁) * (m / d₂) := by
        exact Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
      have hcop_q : Nat.Coprime (p ^ r / d₁) (m / d₂) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hd₂_dvd)
      rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]
      ring_nf
    rw [hrewrite]
    congr 1
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hpow_sum :
        ∑ k ∈ Finset.range (r + 1),
          (ArithmeticFunction.moebius (p ^ r / p ^ k) : ℤ) * E (2 * p ^ k * d₂) =
        E (2 * p ^ r * d₂) - E (2 * p ^ (r - 1) * d₂) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest :
          ∑ k ∈ Finset.range r',
            (ArithmeticFunction.moebius (p ^ (r' + 1) / p ^ k) : ℤ) * E (2 * p ^ k * d₂) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < r' := Finset.mem_range.mp hk
        have hdiv_p : p ^ (r' + 1) / p ^ k = p ^ (r' + 1 - k) :=
          Nat.pow_div (by omega) hp.pos
        rw [hdiv_p]
        have hnsq : ¬ Squarefree (p ^ (r' + 1 - k)) := by
          intro hsq
          have hd2 : p * p ∣ p ^ (r' + 1 - k) := by
            rw [← sq]
            exact Nat.pow_dvd_pow p (by omega)
          exact hp.not_isUnit (hsq p hd2)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
      rw [hrest, zero_add]
      have hdiv1 : p ^ (r' + 1) / p ^ r' = p := by
        rw [Nat.pow_div (by omega) hp.pos, show r' + 1 - r' = 1 by omega, pow_one]
      have hdiv2 : p ^ (r' + 1) / p ^ (r' + 1) = 1 := Nat.div_self (pow_pos hp.pos _)
      rw [hdiv1, hdiv2, ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
      simp only [Nat.succ_sub_one]
      ring
    exact hpow_sum
  rw [hinner]
  exact dvd_mul_of_dvd_right (E_prime_pow_sub_dvd p r d₂ hp hr hd₂_pos) _

lemma dvd_bSeq (n : ℕ) (hn : 1 ≤ n) : (n : ℤ) ∣ bSeq n := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)).symm
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ) fun p q =>
      IsCoprime ((p : ℤ) ^ n.factorization p) ((q : ℤ) ^ n.factorization q) := by
    intro p hp q hq hpq
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hnat : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
      ((Nat.coprime_primes hpp hpq').mpr hpq).pow _ _
    exact_mod_cast hnat.isCoprime
  have hprod : (∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.factorization p)) ∣ bSeq n := by
    refine Finset.prod_dvd_of_coprime hcop fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    set r := n.factorization p with hr_def
    have hr : 1 ≤ r := by
      have : r ≠ 0 := Finsupp.mem_support_iff.mp hp
      omega
    have hdvd_n : p ^ r ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ r
    have hnm : n = p ^ r * m := (Nat.mul_div_cancel' hdvd_n).symm
    have hm1 : 1 ≤ m := by
      have hne : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hnm
        omega
      exact Nat.one_le_iff_ne_zero.mpr hne
    have hcop_pm : Nat.Coprime (p ^ r) m := by
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have h1 : p ^ (r + 1) ∣ n := by
          rw [hnm, pow_succ]
          exact mul_dvd_mul_left _ hpm
        have hle := (hpp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp h1
        omega
      exact (hpp.coprime_iff_not_dvd.mpr hndvd).pow_left _
    rw [hnm]
    exact prime_pow_dvd_bSeq p r m hpp hr hm1 hcop_pm
  have hcast : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.factorization p) := by
    conv_lhs => rw [hfac]
    push_cast
    rfl
  rw [hcast]
  exact hprod

/-- Integer Euler-product exponents `c(n) = b(n) / n`. -/
def cSeq (n : ℕ) : ℤ := bSeq n / (n : ℤ)

lemma sum_divisors_mul_cSeq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * cSeq d = E (2 * n) := by
  rw [← sum_divisors_bSeq n hn]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  exact Int.mul_ediv_cancel' (dvd_bSeq d hd1)

lemma one_sub_X_pow_isUnit {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    IsUnit (1 - PowerSeries.X ^ d : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hd0 : d ≠ 0 := by omega
  simp [PowerSeries.constantCoeff_X, zero_pow hd0]

lemma one_sub_X_pow_mul_geom (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d : PowerSeries ℚ) *
      PowerSeries.mk (fun n => if d ∣ n then (1 : ℚ) else 0) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    have hcoeff : PowerSeries.coeff 0 (PowerSeries.X ^ d * PowerSeries.mk (fun n => if d ∣ n then (1 : ℚ) else 0)) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (by omega), zero_mul]
    rw [hcoeff]
    simp
  · rw [if_neg hn]
    have hX : PowerSeries.coeff n (PowerSeries.X ^ d * PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0)) =
        if d ≤ n then (if d ∣ (n - d) then (1 : ℚ) else 0) else 0 := by
      rw [coeff_mul_range]
      by_cases hdn : d ≤ n
      · rw [if_pos hdn]
        rw [Finset.sum_eq_single d]
        · simp [PowerSeries.coeff_X_pow]
        · intro k _ hkd
          rw [PowerSeries.coeff_X_pow, if_neg hkd, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [if_neg hdn]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
    rw [hX]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn]
      have hdvd_iff : d ∣ n ↔ d ∣ (n - d) := by
        constructor
        · intro h; exact Nat.dvd_sub h dvd_rfl
        · intro h
          have : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
          rw [this]
          exact dvd_add h dvd_rfl
      by_cases h : d ∣ n
      · rw [if_pos h, if_pos (hdvd_iff.mp h), sub_self]
      · rw [if_neg h, if_neg (mt hdvd_iff.mpr h), sub_self]
    · rw [if_neg hdn]
      have hndvd : ¬ d ∣ n := by
        intro h
        exact hdn (Nat.le_of_dvd (by omega) h)
      rw [if_neg hndvd, sub_self]

lemma a_is_int (n : ℕ) : ∃ m : ℤ, a n = (m : ℚ) := by
  let uZ : ℕ → (PowerSeries ℤ)ˣ := fun d =>
    if hd : 1 ≤ d then (one_sub_X_pow_isUnit (R := ℤ) d hd).unit else 1
  let PNZ : PowerSeries ℤ :=
    ((∏ d ∈ Finset.Icc 1 n, (uZ d) ^ (-cSeq d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  refine ⟨PowerSeries.coeff n PNZ, ?_⟩
  let fMap : PowerSeries ℤ →+* PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)
  let uQ : ℕ → (PowerSeries ℚ)ˣ := fun d => Units.map fMap.toMonoidHom (uZ d)
  let PNQ : PowerSeries ℚ := fMap PNZ
  have hPNQ_eq : PNQ = ((∏ d ∈ Finset.Icc 1 n, (uQ d) ^ (-cSeq d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
    simp only [PNQ, PNZ, uQ]
    change (Units.map fMap.toMonoidHom (∏ d ∈ Finset.Icc 1 n, (uZ d) ^ (-cSeq d)) : PowerSeries ℚ) = _
    rw [map_prod]
    congr 1
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [map_zpow]
  have huQ_val : ∀ d, 1 ≤ d → (uQ d : PowerSeries ℚ) = 1 - PowerSeries.X ^ d := by
    intro d hd
    simp only [uQ, uZ, dif_pos hd, Units.coe_map, IsUnit.unit_spec]
    simp [fMap, PowerSeries.map_X]
  have hgeom_inv : ∀ d, 1 ≤ d →
      ((uQ d)⁻¹ : (PowerSeries ℚ)ˣ) =
        PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0) := by
    intro d hd
    have hmul : (uQ d : PowerSeries ℚ) * PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0) = 1 := by
      rw [huQ_val d hd]
      exact one_sub_X_pow_mul_geom d hd
    calc
      (((uQ d)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
          = ((uQ d)⁻¹ : (PowerSeries ℚ)ˣ) *
              ((uQ d : PowerSeries ℚ) * PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0)) := by
            rw [hmul, mul_one]
      _ = (((uQ d)⁻¹ : (PowerSeries ℚ)ˣ) * (uQ d : PowerSeries ℚ)) *
            PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0) := by ring
      _ = PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0) := by
            rw [Units.inv_mul, one_mul]
  let L : ℕ → PowerSeries ℚ := fun d =>
    PowerSeries.C ((cSeq d : ℚ) * (d : ℚ)) * PowerSeries.X ^ (d - 1) *
      PowerSeries.mk (fun k => if d ∣ k then (1 : ℚ) else 0)
  have hderiv : psDeriv PNQ = (∑ d ∈ Finset.Icc 1 n, L d) * PNQ := by
    rw [hPNQ_eq]
    refine psDeriv_prod_units (Finset.Icc 1 n) (fun d => (uQ d) ^ (-cSeq d)) L ?_
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [psDeriv_unit_zpow, huQ_val d hd1, psDeriv_sub, psDeriv_one, psDeriv_X_pow d hd1, zero_sub]
    have hexp : (uQ d) ^ (-cSeq d - 1) = (uQ d)⁻¹ * (uQ d) ^ (-cSeq d) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_comm]
    rw [hexp, Units.val_mul, hgeom_inv d hd1]
    simp only [L, Int.cast_neg, map_neg, map_mul]
    ring
  have hconst : PowerSeries.coeff 0 PNQ = 1 := by
    rw [hPNQ_eq, PowerSeries.coeff_zero_eq_constantCoeff]
    have hprod_const : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
        PowerSeries.constantCoeff
          ((∏ d ∈ s, (uQ d) ^ (-cSeq d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Units.val_mul, map_mul, ih (fun d hd => hs d (Finset.mem_insert_of_mem hd)), mul_one]
        have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
        have hca : PowerSeries.constantCoeff (uQ a : PowerSeries ℚ) = 1 := by
          rw [huQ_val a ha1]
          have ha0 : a ≠ 0 := by omega
          simp [PowerSeries.constantCoeff_X, zero_pow ha0]
        have hunit : (PowerSeries.constantCoeff (uQ a : PowerSeries ℚ)) = 1 := hca
        have hmap := map_zpow (Units.map PowerSeries.constantCoeff.toMonoidHom) (uQ a) (-cSeq a)
        have h1 : Units.map PowerSeries.constantCoeff.toMonoidHom (uQ a) = 1 := by
          ext
          exact hunit
        have h2 := congrArg Units.val hmap
        simp only [Units.coe_map, h1, one_zpow, Units.val_one] at h2
        exact h2
    exact hprod_const (Finset.Icc 1 n) (fun d hd => (Finset.mem_Icc.mp hd).1)
  have hL_coeff : ∀ k : ℕ, k < n →
      PowerSeries.coeff k (∑ d ∈ Finset.Icc 1 n, L d) = (E (2 * (k + 1)) : ℚ) := by
    intro k hk
    rw [map_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 n,
        PowerSeries.coeff k (L d) = if d ∣ (k + 1) then (d : ℚ) * (cSeq d : ℚ) else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      simp only [L]
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have hX : PowerSeries.coeff k
          (PowerSeries.X ^ (d - 1) * PowerSeries.mk (fun m => if d ∣ m then (1 : ℚ) else 0)) =
          if d ∣ (k + 1) then 1 else 0 := by
        rw [coeff_mul_range]
        by_cases hle : d - 1 ≤ k
        · rw [Finset.sum_eq_single (d - 1)]
          · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul, PowerSeries.coeff_mk]
            have hsub : k - (d - 1) + d = k + 1 := by omega
            have hdvd : d ∣ (k - (d - 1)) ↔ d ∣ (k + 1) := by
              constructor
              · intro h; rw [← hsub]; exact dvd_add h dvd_rfl
              · intro h
                have h1 : k - (d - 1) = (k + 1) - d := by omega
                rw [h1]
                exact Nat.dvd_sub h dvd_rfl
            by_cases h : d ∣ (k + 1)
            · rw [if_pos (hdvd.mpr h), if_pos h]
            · rw [if_neg (mt hdvd.mp h), if_neg h]
          · intro j _ hjd
            rw [PowerSeries.coeff_X_pow, if_neg hjd, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · have hndvd : ¬ d ∣ (k + 1) := by
            intro h
            have := Nat.le_of_dvd (Nat.succ_pos k) h
            omega
          rw [if_neg hndvd]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      rw [hX]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun d => d ∣ (k + 1)) = (k + 1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, Nat.succ_ne_zero k⟩
      · rintro ⟨hd, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos k)
        have hdle : d ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hd
        exact ⟨⟨hd1, by omega⟩, hd⟩
    rw [hfilt]
    exact_mod_cast sum_divisors_mul_cSeq (k + 1) (by omega)
  have hagree : ∀ k : ℕ, k ≤ n → a k = PowerSeries.coeff k PNQ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      cases k with
      | zero =>
        rw [hconst]
        simp [a]
      | succ m =>
        have hmul : ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) PNQ =
            ∑ j ∈ Finset.range (m + 1), (E (2 * (j + 1)) : ℚ) * a (m - j) := by
          rw [← coeff_psDeriv, hderiv, coeff_mul_range]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hL_coeff j (by omega), ih (m - j) (by omega) (by omega)]
        have ha_succ : a (m + 1) =
            (∑ j ∈ Finset.range (m + 1), (E (2 * (j + 1)) : ℚ) * a (m - j)) / ((m + 1 : ℕ) : ℚ) := by
          simp only [a]
          congr 1
          · rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [dif_pos (Finset.mem_range.mp hj)]
          · push_cast; rfl
        have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [ha_succ, ← hmul, mul_div_cancel_left₀ _ hm0]
  rw [hagree n le_rfl]
  simp [PNQ, fMap]

/-! ### Part 5: General `p`-adic exponential integrality lemma -/

def isPAdicInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x = (a : ℚ) / (b : ℚ)

def isPAdicSqDvd (p : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x = ((p : ℤ) ^ 2 * a : ℚ) / (b : ℚ)

lemma isPAdicInt_zero (p : ℕ) (hp : p.Prime) : isPAdicInt p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

lemma isPAdicInt_one (p : ℕ) (hp : p.Prime) : isPAdicInt p 1 :=
  ⟨1, 1, hp.not_dvd_one, by simp⟩

lemma isPAdicInt_add (p : ℕ) (hp : p.Prime) {x y : ℚ}
    (hx : isPAdicInt p x) (hy : isPAdicInt p y) : isPAdicInt p (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  have hb10 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₁ (h ▸ dvd_zero p))
  have hb20 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₂ (h ▸ dvd_zero p))
  push_cast
  field_simp [hb10, hb20]

lemma isPAdicInt_mul (p : ℕ) (hp : p.Prime) {x y : ℚ}
    (hx : isPAdicInt p x) (hy : isPAdicInt p y) : isPAdicInt p (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  ring

lemma isPAdicInt_sum {ι : Type*} (p : ℕ) (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isPAdicInt p (f i)) : isPAdicInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPAdicInt_zero p hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPAdicInt_add p hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPAdicSqDvd_zero (p : ℕ) (hp : p.Prime) : isPAdicSqDvd p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

lemma isPAdicSqDvd_add (p : ℕ) (hp : p.Prime) {x y : ℚ}
    (hx : isPAdicSqDvd p x) (hy : isPAdicSqDvd p y) : isPAdicSqDvd p (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  have hb10 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₁ (h ▸ dvd_zero p))
  have hb20 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₂ (h ▸ dvd_zero p))
  push_cast
  field_simp [hb10, hb20]

lemma isPAdicSqDvd_mul_int (p : ℕ) (hp : p.Prime) {x y : ℚ}
    (hx : isPAdicSqDvd p x) (hy : isPAdicInt p y) : isPAdicSqDvd p (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  ring

lemma isPAdicSqDvd_sum {ι : Type*} (p : ℕ) (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isPAdicSqDvd p (f i)) : isPAdicSqDvd p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPAdicSqDvd_zero p hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPAdicSqDvd_add p hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPAdicSqDvd_of_intCast (p : ℕ) (hp : p.Prime) {z : ℤ}
    (hz : isPAdicSqDvd p (z : ℚ)) : ((p : ℤ) ^ 2) ∣ z := by
  obtain ⟨a, b, hb, hq⟩ := hz
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  have hmulQ : ((b : ℤ) * z : ℚ) = ((p : ℤ) ^ 2 * a : ℚ) := by
    push_cast at hq ⊢
    rw [hq]
    field_simp [hb0]
  have hmulZ : (b : ℤ) * z = (p : ℤ) ^ 2 * a := by exact_mod_cast hmulQ
  have hcop : IsCoprime ((p : ℤ) ^ 2) (b : ℤ) := by
    have hnat : Nat.Coprime (p ^ 2) b := (hp.coprime_iff_not_dvd.mpr hb).pow_left 2
    exact_mod_cast hnat.isCoprime
  exact hcop.dvd_of_dvd_mul_left ⟨a, hmulZ⟩

lemma padicValNat_factorial_lt (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    padicValNat p m.factorial < m := by
  have : Fact p.Prime := ⟨hp⟩
  set b := Nat.log p m + 1
  have hlt : Nat.log p m < b := Nat.lt_succ_self (Nat.log p m)
  rw [padicValNat_factorial hlt]
  have hstep : ∀ i ∈ Finset.Ico 1 b,
      ((p - 1 : ℕ) : ℤ) * (m / p ^ i : ℕ) ≤ (m / p ^ (i - 1) : ℕ) - (m / p ^ i : ℕ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hmul_le : p * (m / p ^ i) ≤ m / p ^ (i - 1) := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _)]
      have hpow : p ^ (i - 1) * p = p ^ i := by
        rw [← pow_succ, Nat.sub_add_cancel hi1]
      calc
        p * (m / p ^ i) * p ^ (i - 1) = (p ^ (i - 1) * p) * (m / p ^ i) := by ring
        _ = p ^ i * (m / p ^ i) := by rw [hpow]
        _ ≤ m := Nat.mul_div_le m (p ^ i)
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1] at hmul_le ⊢
    linarith
  have hsum_le :
      ∑ i ∈ Finset.Ico 1 b, ((p - 1 : ℕ) : ℤ) * (m / p ^ i : ℕ) ≤
      ∑ i ∈ Finset.Ico 1 b, ((m / p ^ (i - 1) : ℕ) - (m / p ^ i : ℕ) : ℤ) :=
    Finset.sum_le_sum hstep
  have htel :
      ∑ i ∈ Finset.Ico 1 b, ((m / p ^ (i - 1) : ℕ) - (m / p ^ i : ℕ) : ℤ) =
      (m : ℤ) - (m / p ^ (b - 1) : ℕ) := by
    have hshift :
        ∑ i ∈ Finset.Ico 1 b, ((m / p ^ (i - 1) : ℕ) - (m / p ^ i : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (b - 1), ((m / p ^ i : ℕ) - (m / p ^ (i + 1) : ℕ) : ℤ) := by
      refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        simp only [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
        dsimp only at heq
        omega
      · intro j hj
        have hj' : j < b - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only
        omega
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have : i - 1 + 1 = i := by omega
        rw [this]
    rw [hshift]
    have hrange := Finset.sum_range_sub' (fun i => (m / p ^ i : ℤ)) (b - 1)
    simpa [pow_zero, Nat.div_one] using hrange
  rw [← Finset.mul_sum, htel] at hsum_le
  have hdiv_pos : 1 ≤ m / p ^ (b - 1) := by
    have hle : p ^ (b - 1) ≤ m := by
      simpa [b] using Nat.pow_log_le_self p (by omega : m ≠ 0)
    exact Nat.div_pos hle (pow_pos hp.pos _)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hsum_int :
      (((p - 1) * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + m / p ^ (b - 1) : ℕ) : ℤ) ≤ (m : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    linarith
  have hsum_nat :
      (p - 1) * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + m / p ^ (b - 1) ≤ m := by
    exact_mod_cast hsum_int
  have hle_mul : ∑ i ∈ Finset.Ico 1 b, m / p ^ i ≤ (p - 1) * ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    Nat.le_mul_of_pos_left _ hp1
  omega

lemma isPAdicSqDvd_pow_div_factorial (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    isPAdicSqDvd p (((p : ℚ) ^ 2) ^ m / (m.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p m.factorial
  have hvlt : v < m := padicValNat_factorial_lt p m hp hm
  have hdvd : p ^ v ∣ m.factorial := pow_padicValNat_dvd
  set b := m.factorial / p ^ v
  have hfac : m.factorial = p ^ v * b := (Nat.mul_div_cancel' hdvd).symm
  have hndvd : ¬ p ∣ b := by
    intro hpb
    have h1 : p ^ (v + 1) ∣ m.factorial := by
      rw [hfac, pow_succ]
      exact mul_dvd_mul_left _ hpb
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp h1
    omega
  refine ⟨(p : ℤ) ^ (2 * m - v - 2), b, hndvd, ?_⟩
  have hp0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hndvd (h ▸ dvd_zero p))
  have hfacQ : (m.factorial : ℚ) = (p : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hfac
  have hexp : 2 * m = v + (2 + (2 * m - v - 2)) := by omega
  push_cast
  rw [hfacQ]
  conv_lhs => rw [← pow_mul, hexp, pow_add, pow_add]
  field_simp [hp0, hb0]

lemma isPAdicInt_pow_ps (p : ℕ) (hp : p.Prime) (f : PowerSeries ℚ)
    (hf : ∀ k, isPAdicInt p (PowerSeries.coeff k f)) :
    ∀ m k, isPAdicInt p (PowerSeries.coeff k (f ^ m))
  | 0, k => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact isPAdicInt_one p hp
    · exact isPAdicInt_zero p hp
  | m + 1, k => by
    rw [pow_succ, coeff_mul_range]
    refine isPAdicInt_sum p hp _ _ fun i _ => ?_
    exact isPAdicInt_mul p hp (isPAdicInt_pow_ps p hp f hf m i) (hf (k - i))

lemma padic_exp_sq_dvd (p : ℕ) (hp : p.Prime) (q : ℕ → ℚ) (c : ℕ → ℤ)
    (hq0 : q 0 = 1)
    (hq_rec : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * q (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (c (k + 1) : ℚ) * q (n - k))
    (hc : ∀ k : ℕ, 1 ≤ k → ((p : ℤ) ^ (padicValNat p k + 2)) ∣ c k) :
    ∀ n : ℕ, 1 ≤ n → isPAdicSqDvd p (q n) := by
  intro N hN
  have : Fact p.Prime := ⟨hp⟩
  let M_N : PowerSeries ℚ :=
    ∑ k ∈ Finset.Icc 1 N,
      PowerSeries.C (((c k : ℚ) / (k : ℚ)) / (p : ℚ) ^ 2) * PowerSeries.X ^ k
  let L_N : PowerSeries ℚ := PowerSeries.C ((p : ℚ) ^ 2) * M_N
  let E_N : PowerSeries ℚ :=
    ∑ m ∈ Finset.range (N + 1), PowerSeries.C (1 / (m.factorial : ℚ)) * L_N ^ m
  have hp0 : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hM0 : PowerSeries.constantCoeff M_N = 0 := by
    simp only [M_N, map_sum, map_mul, map_pow, PowerSeries.constantCoeff_X]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [zero_pow (by omega), mul_zero]
  have hL0 : PowerSeries.constantCoeff L_N = 0 := by
    simp [L_N, hM0]
  have hL_eq : L_N = ∑ k ∈ Finset.Icc 1 N, PowerSeries.C ((c k : ℚ) / (k : ℚ)) * PowerSeries.X ^ k := by
    simp only [L_N, M_N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hp0]
  have hL_deriv : ∀ k : ℕ, k < N → PowerSeries.coeff k (psDeriv L_N) = (c (k + 1) : ℚ) := by
    intro k hk
    rw [hL_eq, psDeriv_sum, map_sum]
    rw [Finset.sum_eq_single (k + 1)]
    · rw [psDeriv_C_mul, psDeriv_X_pow (k + 1) (by omega), Nat.add_sub_cancel,
          ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
      have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact div_mul_cancel₀ _ hk0
    · intro j hj hjk
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [psDeriv_C_mul, psDeriv_X_pow j hj1, ← mul_assoc, ← map_mul,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
  have hE0 : PowerSeries.coeff 0 E_N = 1 := by
    simp only [E_N, map_sum]
    rw [Finset.sum_range_succ']
    have hrest : ∑ m ∈ Finset.range N,
        PowerSeries.coeff 0 (PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * L_N ^ (m + 1)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt L_N hL0 (m + 1) 0 (by omega), mul_zero]
    rw [hrest, zero_add]
    simp
  have hE_deriv : ∀ k : ℕ, k < N →
      PowerSeries.coeff k (psDeriv E_N) = PowerSeries.coeff k (psDeriv L_N * E_N) := by
    intro k hk
    have hpsE : psDeriv E_N =
        psDeriv L_N * ∑ m ∈ Finset.range N, PowerSeries.C (1 / (m.factorial : ℚ)) * L_N ^ m := by
      simp only [E_N, psDeriv_sum]
      rw [Finset.sum_range_succ', pow_zero, mul_one, psDeriv_C, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [psDeriv_C_mul, psDeriv_pow, Nat.add_sub_cancel]
      have hfac : (((m + 1).factorial : ℚ)) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hC : PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.C ((m + 1 : ℕ) : ℚ) =
          PowerSeries.C (1 / (m.factorial : ℚ)) := by
        rw [← map_mul]
        congr 1
        rw [hfac]
        field_simp [hm0, hmf0]
      calc
        PowerSeries.C (1 / ↑(m + 1).factorial) * (PowerSeries.C ↑(m + 1) * L_N ^ m * psDeriv L_N)
            = (PowerSeries.C (1 / ↑(m + 1).factorial) * PowerSeries.C ↑(m + 1)) * L_N ^ m * psDeriv L_N := by ring
        _ = PowerSeries.C (1 / ↑m.factorial) * L_N ^ m * psDeriv L_N := by rw [hC]
        _ = psDeriv L_N * (PowerSeries.C (1 / ↑m.factorial) * L_N ^ m) := by ring
    have hE_split : E_N =
        (∑ m ∈ Finset.range N, PowerSeries.C (1 / (m.factorial : ℚ)) * L_N ^ m) +
        PowerSeries.C (1 / (N.factorial : ℚ)) * L_N ^ N := Finset.sum_range_succ _ N
    rw [hpsE, hE_split, mul_add, map_add]
    have hrem : PowerSeries.coeff k (psDeriv L_N * (PowerSeries.C (1 / (N.factorial : ℚ)) * L_N ^ N)) = 0 := by
      have : psDeriv L_N * (PowerSeries.C (1 / (N.factorial : ℚ)) * L_N ^ N) =
          (psDeriv L_N * PowerSeries.C (1 / (N.factorial : ℚ))) * L_N ^ N := by ring
      rw [this]
      exact coeff_mul_pow_eq_zero_of_lt _ L_N hL0 N k hk
    rw [hrem, add_zero]
  have hagree : ∀ k : ℕ, k ≤ N → q k = PowerSeries.coeff k E_N := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkN
      cases k with
      | zero => rw [hq0, hE0]
      | succ m =>
        have hmul : ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) E_N =
            ((m + 1 : ℕ) : ℚ) * q (m + 1) := by
          rw [← coeff_psDeriv, hE_deriv m (by omega), coeff_mul_range, hq_rec m]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hL_deriv j (by omega), ih (m - j) (by omega) (by omega)]
        have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact mul_left_cancel₀ hm0 hmul.symm
  rw [hagree N le_rfl]
  have hM_int : ∀ j : ℕ, isPAdicInt p (PowerSeries.coeff j M_N) := by
    intro j
    simp only [M_N, map_sum]
    refine isPAdicInt_sum p hp _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs
    · rw [mul_one]
      set v := padicValNat p k
      have hdvd_k : p ^ v ∣ k := pow_padicValNat_dvd
      set b := k / p ^ v
      have hk_eq : k = p ^ v * b := (Nat.mul_div_cancel' hdvd_k).symm
      have hndvd : ¬ p ∣ b := by
        intro hpb
        have h1 : p ^ (v + 1) ∣ k := by
          rw [hk_eq, pow_succ]
          exact mul_dvd_mul_left _ hpb
        have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp h1
        omega
      obtain ⟨a, ha⟩ := hc k hk1
      refine ⟨a, b, hndvd, ?_⟩
      have hp1 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v hp1
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hndvd (h ▸ dvd_zero p))
      have hkQ : (k : ℚ) = (p : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hk_eq
      have haQ : (c k : ℚ) = (p : ℚ) ^ (v + 2) * (a : ℚ) := by exact_mod_cast ha
      rw [haQ, hkQ, pow_add]
      field_simp [hp1, hpv0, hb0, hp0]
    · rw [mul_zero]
      exact isPAdicInt_zero p hp
  simp only [E_N, map_sum]
  rw [Finset.sum_range_succ']
  have hm0 : PowerSeries.coeff N (PowerSeries.C (1 / (Nat.factorial 0 : ℚ)) * L_N ^ 0) = 0 := by
    rw [pow_zero, mul_one, PowerSeries.coeff_C, if_neg (by omega)]
  rw [hm0, add_zero]
  refine isPAdicSqDvd_sum p hp _ _ fun m _ => ?_
  have hLpow : L_N ^ (m + 1) = PowerSeries.C (((p : ℚ) ^ 2) ^ (m + 1)) * M_N ^ (m + 1) := by
    simp only [L_N, mul_pow, map_pow]
  rw [hLpow, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul]
  have hfac_eq : 1 / ((m + 1).factorial : ℚ) * ((p : ℚ) ^ 2) ^ (m + 1) =
      ((p : ℚ) ^ 2) ^ (m + 1) / ((m + 1).factorial : ℚ) := by ring
  rw [hfac_eq]
  exact isPAdicSqDvd_mul_int p hp
    (isPAdicSqDvd_pow_div_factorial p (m + 1) hp (by omega))
    (isPAdicInt_pow_ps p hp M_N hM_int (m + 1) N)

/-! ### Part 6: `m % 4 = 1` for all `n ≥ 1` -/

noncomputable def A_ps : PowerSeries ℚ := PowerSeries.mk a

@[simp]
lemma coeff_A_ps (n : ℕ) : PowerSeries.coeff n A_ps = a n := by
  simp [A_ps]

noncomputable def E_shift_ps : PowerSeries ℚ :=
  PowerSeries.mk fun k => (E (2 * (k + 1)) : ℚ)

lemma psDeriv_A_ps : psDeriv A_ps = E_shift_ps * A_ps := by
  ext n
  rw [coeff_psDeriv, coeff_A_ps, coeff_mul_range]
  have ha_succ : a (n + 1) =
      (∑ j ∈ Finset.range (n + 1), (E (2 * (j + 1)) : ℚ) * a (n - j)) / ((n + 1 : ℕ) : ℚ) := by
    simp only [a]
    congr 1
    · rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dif_pos (Finset.mem_range.mp hj)]
    · push_cast; rfl
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [ha_succ, mul_div_cancel₀ _ hn0]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [E_shift_ps]

lemma one_sub_X_mul_geom1 :
    (1 - PowerSeries.X : PowerSeries ℚ) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
  have h := one_sub_X_pow_mul_geom 1 le_rfl
  simpa [pow_one] using h

lemma a_mod_four (n : ℕ) (m : ℤ) (hm : a n = (m : ℚ)) : m % 4 = 1 := by
  let Q₂ : PowerSeries ℚ := (1 - PowerSeries.X) * A_ps
  let q₂ : ℕ → ℚ := fun k => PowerSeries.coeff k Q₂
  have hq₂0 : q₂ 0 = 1 := by
    simp [q₂, Q₂, PowerSeries.coeff_zero_eq_constantCoeff, A_ps, a]
  have hq₂_succ : ∀ k : ℕ, q₂ (k + 1) = a (k + 1) - a k := by
    intro k
    simp only [q₂, Q₂, sub_mul, one_mul, map_sub, coeff_A_ps]
    congr 1
    rw [coeff_mul_range, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro j _ hj1
      rw [PowerSeries.coeff_X, if_neg hj1, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hderivQ₂ : psDeriv Q₂ = (E_shift_ps - PowerSeries.mk (fun _ => (1 : ℚ))) * Q₂ := by
    simp only [Q₂]
    rw [psDeriv_mul, psDeriv_sub, psDeriv_one, psDeriv_X, psDeriv_A_ps]
    calc
      (0 - 1) * A_ps + (1 - PowerSeries.X) * (E_shift_ps * A_ps)
          = E_shift_ps * ((1 - PowerSeries.X) * A_ps) -
              (PowerSeries.mk (fun _ => (1 : ℚ)) * (1 - PowerSeries.X)) * A_ps := by
            rw [mul_comm (PowerSeries.mk (fun _ => (1 : ℚ))), one_sub_X_mul_geom1]
            ring
      _ = (E_shift_ps - PowerSeries.mk (fun _ => (1 : ℚ))) * ((1 - PowerSeries.X) * A_ps) := by ring
  have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ) * q₂ (k + 1) =
      ∑ j ∈ Finset.range (k + 1), ((E (2 * (j + 1)) - 1 : ℤ) : ℚ) * q₂ (k - j) := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) hderivQ₂
    rw [coeff_psDeriv] at hc
    rw [show q₂ (k + 1) = PowerSeries.coeff (k + 1) Q₂ from rfl, hc, coeff_mul_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [E_shift_ps, q₂]
  have hsq : ∀ k : ℕ, 1 ≤ k → isPAdicSqDvd 2 (q₂ k) :=
    padic_exp_sq_dvd 2 Nat.prime_two q₂ (fun k => E (2 * k) - 1) hq₂0 hrec
      (fun k hk => E_two_mul_two_adic_dvd k hk)
  have hall : ∀ k : ℕ, ∃ z : ℤ, a k = (z : ℚ) ∧ z % 4 = 1 := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp [a], by norm_num⟩
    | succ k ih =>
      obtain ⟨z_k, hzk, hzk4⟩ := ih
      obtain ⟨z_s, hzs⟩ := a_is_int (k + 1)
      have hdiff_q : q₂ (k + 1) = ((z_s - z_k : ℤ) : ℚ) := by
        rw [hq₂_succ, hzs, hzk]
        push_cast
        rfl
      have h4 : ((2 : ℤ) ^ 2) ∣ z_s - z_k :=
        isPAdicSqDvd_of_intCast 2 Nat.prime_two (hdiff_q ▸ hsq (k + 1) (by omega))
      obtain ⟨t, ht⟩ := h4
      exact ⟨z_s, hzs, by omega⟩
  obtain ⟨z, hz, hz4⟩ := hall n
  have hmz : m = z := by exact_mod_cast (hm.symm.trans hz)
  rw [hmz]
  exact hz4

/-! ### Part 7: `m % 25 = 5` for all `n ≥ 1` and final assembly -/

lemma coshPS_five :
    coshPS 5 = coshPS 1 * (1 - PowerSeries.C 2 * coshPS 2 + PowerSeries.C 2 * coshPS 4) := by
  simp only [coshPS]
  have hC2 : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have h1 : 1 - PowerSeries.C 2 * (PowerSeries.C (1 / 2 : ℚ) * (expPS 2 + expPS (-2))) +
      PowerSeries.C 2 * (PowerSeries.C (1 / 2 : ℚ) * (expPS 4 + expPS (-4))) =
      1 - (expPS 2 + expPS (-2)) + (expPS 4 + expPS (-4)) := by
    rw [← mul_assoc, ← mul_assoc, hC2, one_mul, one_mul]
  rw [h1]
  have hmul : (expPS 1 + expPS (-1)) * (1 - (expPS 2 + expPS (-2)) + (expPS 4 + expPS (-4))) =
      expPS 5 + expPS (-5) := by
    have hA : (expPS 1 + expPS (-1)) * (1 - (expPS 2 + expPS (-2)) + (expPS 4 + expPS (-4))) =
        expPS 1 - expPS 1 * expPS 2 - expPS 1 * expPS (-2) + expPS 1 * expPS 4 + expPS 1 * expPS (-4) +
        expPS (-1) - expPS (-1) * expPS 2 - expPS (-1) * expPS (-2) + expPS (-1) * expPS 4 +
        expPS (-1) * expPS (-4) := by ring
    rw [hA]
    simp only [expPS_mul]
    norm_num
    ring
  rw [mul_assoc, hmul]

noncomputable def E_ps_5 : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if Even k then (5 : ℚ) ^ k * (-1 : ℚ) ^ (k / 2) * (E (k / 2) : ℚ) / (k.factorial : ℚ) else 0

lemma coshPS_five_mul_E_ps_5 : coshPS 5 * E_ps_5 = 1 := by
  ext n
  rw [coeff_mul_range]
  have hscale :
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (coshPS 5) * PowerSeries.coeff (n - k) E_ps_5 =
      (5 : ℚ) ^ n * PowerSeries.coeff n (coshPS 1 * E_ps) := by
    rw [coeff_mul_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_coshPS, coeff_coshPS]
    simp only [E_ps_5, coeff_E_ps, PowerSeries.coeff_mk, one_pow]
    split_ifs <;> try ring
    have hpow : (5 : ℚ) ^ n = (5 : ℚ) ^ k * (5 : ℚ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpow]
    ring
  rw [hscale, coshPS_one_mul_E_ps, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

lemma five_pow_dvd_sixteen_pow_sub_one : ∀ r : ℕ, ((5 : ℤ) ^ (r + 2)) ∣ (16 : ℤ) ^ (5 ^ (r + 1)) - 1
  | 0 => by norm_num
  | r + 1 => by
    have ih := five_pow_dvd_sixteen_pow_sub_one r
    set a : ℤ := (16 : ℤ) ^ (5 ^ (r + 1))
    have hpow : (16 : ℤ) ^ (5 ^ (r + 1 + 1)) = a ^ 5 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    have hfac : a ^ 5 - 1 = (a - 1) * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) := by ring
    rw [hfac, pow_succ]
    have h5a : (5 : ℤ) ∣ a - 1 := dvd_trans (dvd_pow_self 5 (by omega)) ih
    have h5sum : (5 : ℤ) ∣ a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
      obtain ⟨t, ht⟩ := h5a
      have ha : a = 5 * t + 1 := by linarith
      rw [ha]
      refine ⟨125 * t ^ 4 + 125 * t ^ 3 + 50 * t ^ 2 + 10 * t + 1, by ring⟩
    exact mul_dvd_mul ih h5sum

lemma five_pow_dvd_E_two_mul_five_pow (r : ℕ) :
    ((5 : ℤ) ^ (r + 2)) ∣ E (2 * 5 ^ (r + 1)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set N := 2 * 5 ^ (r + 1)
  let G : PowerSeries ℚ := 1 - PowerSeries.C 2 * coshPS 2 + PowerSeries.C 2 * coshPS 4
  have hEq : E_ps = E_ps_5 * G := by
    calc
      E_ps = 1 * E_ps := (one_mul _).symm
      _ = (coshPS 5 * E_ps_5) * E_ps := by rw [coshPS_five_mul_E_ps_5]
      _ = ((coshPS 1 * G) * E_ps_5) * E_ps := by rw [coshPS_five]
      _ = (coshPS 1 * E_ps) * (E_ps_5 * G) := by ring
      _ = E_ps_5 * G := by rw [coshPS_one_mul_E_ps, one_mul]
  let c5 : ℕ → ℤ := fun m => if m = 0 then 1 else 2 * (4 : ℤ) ^ (2 * m) - 2 * (2 : ℤ) ^ (2 * m)
  have hcoeffG : ∀ k : ℕ, PowerSeries.coeff k G =
      if Even k then (c5 (k / 2) : ℚ) / (k.factorial : ℚ) else 0 := by
    intro k
    simp only [G, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, coeff_coshPS]
    by_cases hk : k = 0
    · subst hk; simp [c5]
    · rw [if_neg hk]
      by_cases he : Even k
      · rw [if_pos he, if_pos he, if_pos he]
        obtain ⟨m, rfl⟩ := he
        have hm0 : m ≠ 0 := by omega
        have hdiv : (m + m) / 2 = m := by omega
        have h2m : m + m = 2 * m := by ring
        rw [hdiv, h2m]
        simp only [c5, if_neg hm0]
        push_cast
        ring
      · rw [if_neg he, if_neg he, if_neg he]
        ring
  have hcoeff := congrArg (PowerSeries.coeff (2 * N)) hEq
  rw [coeff_E_ps, if_pos (even_two_mul N), Nat.mul_div_right N (by norm_num), coeff_mul_range] at hcoeff
  have hsum_even :
      ∑ k ∈ Finset.range (2 * N + 1), PowerSeries.coeff k E_ps_5 * PowerSeries.coeff (2 * N - k) G =
      ∑ j ∈ Finset.range (N + 1),
        ((5 : ℚ) ^ (2 * j) * (-1 : ℚ) ^ j * (E j : ℚ) / ((2 * j).factorial : ℚ)) *
          ((c5 (N - j) : ℚ) / ((2 * (N - j)).factorial : ℚ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N + 1)) (fun k => Even k)]
    have hodd :
        ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => ¬ Even k),
          PowerSeries.coeff k E_ps_5 * PowerSeries.coeff (2 * N - k) G = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : ¬ Even k := (Finset.mem_filter.mp hk).2
      simp [E_ps_5, hne]
    rw [hodd, add_zero]
    refine Finset.sum_nbij (fun k => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      obtain ⟨a, rfl⟩ := hk₁.2
      obtain ⟨b, rfl⟩ := hk₂.2
      dsimp only at heq
      omega
    · intro j hj
      have hj' : j < N + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      refine ⟨2 * j, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul j⟩)
      · dsimp only
        omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨j, rfl⟩ := hk.2
      have h2j : j + j = 2 * j := by ring
      have hdiv1 : 2 * j / 2 = j := by omega
      have hsub : 2 * N - 2 * j = 2 * (N - j) := by omega
      have hdiv2 : 2 * (N - j) / 2 = N - j := by omega
      rw [h2j, hsub, hcoeffG, if_pos (even_two_mul (N - j)), hdiv2]
      simp only [E_ps_5, PowerSeries.coeff_mk, if_pos (even_two_mul j), hdiv1]
  rw [hsum_even] at hcoeff
  have h2N0 : ((2 * N).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hQ_eq : ((-1 : ℤ) ^ N * E N : ℚ) =
      ((∑ j ∈ Finset.range (N + 1),
        ((2 * N).choose (2 * j) : ℤ) * (5 : ℤ) ^ (2 * j) * (-1 : ℤ) ^ j * E j * c5 (N - j) : ℤ) : ℚ) := by
    have hmul := congrArg (fun x => ((2 * N).factorial : ℚ) * x) hcoeff
    rw [mul_div_cancel₀ _ h2N0, Finset.mul_sum] at hmul
    push_cast
    rw [hmul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j : 2 * j ≤ 2 * N := by omega
    have hsub : 2 * N - 2 * j = 2 * (N - j) := by omega
    have hfac : ((2 * N).choose (2 * j) : ℚ) * ((2 * j).factorial : ℚ) *
        ((2 * (N - j)).factorial : ℚ) = ((2 * N).factorial : ℚ) := by
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2j
    have hf1 : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (N - j)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2]
    rw [← hfac]
    ring
  have hZ_eq : (-1 : ℤ) ^ N * E N =
      ∑ j ∈ Finset.range (N + 1),
        ((2 * N).choose (2 * j) : ℤ) * (5 : ℤ) ^ (2 * j) * (-1 : ℤ) ^ j * E j * c5 (N - j) := by
    exact_mod_cast hQ_eq
  have hevN : Even N := even_two_mul _
  rw [hevN.neg_one_pow, one_mul] at hZ_eq
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, hevN.neg_one_pow] at hZ_eq
  have hc50 : c5 0 = 1 := rfl
  rw [hc50] at hZ_eq
  simp only [Nat.cast_one, one_mul, mul_one] at hZ_eq
  have hmove : (1 - (5 : ℤ) ^ (2 * N)) * E N =
      ∑ j ∈ Finset.range N,
        ((2 * N).choose (2 * j) : ℤ) * (5 : ℤ) ^ (2 * j) * (-1 : ℤ) ^ j * E j * c5 (N - j) := by
    linarith [hZ_eq]
  have hdvd_rhs : ((5 : ℤ) ^ (r + 2)) ∣
      ∑ j ∈ Finset.range N,
        ((2 * N).choose (2 * j) : ℤ) * (5 : ℤ) ^ (2 * j) * (-1 : ℤ) ^ j * E j * c5 (N - j) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    cases j with
    | zero =>
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, E, Nat.sub_zero]
      have hNne : N ≠ 0 := by positivity
      simp only [c5, if_neg hNne]
      have hfac : 2 * (4 : ℤ) ^ (2 * N) - 2 * (2 : ℤ) ^ (2 * N) =
          2 * (4 : ℤ) ^ N * ((16 : ℤ) ^ (5 ^ (r + 1)) - 1) := by
        have h1 : (4 : ℤ) ^ (2 * N) = (4 : ℤ) ^ N * (4 : ℤ) ^ N := by rw [two_mul, pow_add]
        have h2 : (2 : ℤ) ^ (2 * N) = (4 : ℤ) ^ N := by rw [pow_mul]; norm_num
        have h3 : (4 : ℤ) ^ N = (16 : ℤ) ^ (5 ^ (r + 1)) := by
          change (4 : ℤ) ^ (2 * 5 ^ (r + 1)) = _
          rw [pow_mul]
          norm_num
        rw [h1, h2, h3]
        ring
      rw [hfac]
      exact dvd_mul_of_dvd_right (five_pow_dvd_sixteen_pow_sub_one r) _
    | succ j' =>
      set j1 := j' + 1
      have hrec : (2 * j1) * (2 * N).choose (2 * j1) = (2 * N) * (2 * N - 1).choose (2 * j1 - 1) := by
        have h2N : 1 ≤ 2 * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h2j1 : 1 ≤ 2 * j1 := by omega
        obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * N ≠ 0)
        obtain ⟨B, hB⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * j1 ≠ 0)
        rw [hA, hB, Nat.succ_sub_one, Nat.succ_sub_one]
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq A B).symm
      have hch_ne : (2 * N).choose (2 * j1) ≠ 0 := Nat.choose_pos (by omega) |>.ne'
      have hch2_ne : (2 * N - 1).choose (2 * j1 - 1) ≠ 0 := Nat.choose_pos (by omega) |>.ne'
      have hv_rec := congrArg (padicValNat 5) hrec
      rw [padicValNat.mul (by omega) hch_ne, padicValNat.mul (by positivity) hch2_ne] at hv_rec
      have hv2j : padicValNat 5 (2 * j1) = padicValNat 5 j1 := by
        rw [padicValNat.mul (by norm_num) (by omega),
            padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2), zero_add]
      have hv2N : r + 1 ≤ padicValNat 5 (2 * N) := by
        have h5N : 5 ^ (r + 1) ∣ 2 * N := ⟨4, by change 2 * (2 * 5 ^ (r + 1)) = 5 ^ (r + 1) * 4; ring⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mp h5N
      have hvj_lt : padicValNat 5 j1 < j1 := padicValNat_lt_self 5 j1 (by omega)
      have hexp : r + 2 ≤ 2 * j1 + padicValNat 5 ((2 * N).choose (2 * j1)) := by omega
      have hnat_dvd : 5 ^ (r + 2) ∣ (2 * N).choose (2 * j1) * 5 ^ (2 * j1) := by
        calc
          5 ^ (r + 2) ∣ 5 ^ (2 * j1 + padicValNat 5 ((2 * N).choose (2 * j1))) := Nat.pow_dvd_pow 5 hexp
          _ = 5 ^ padicValNat 5 ((2 * N).choose (2 * j1)) * 5 ^ (2 * j1) := by rw [pow_add, mul_comm]
          _ ∣ (2 * N).choose (2 * j1) * 5 ^ (2 * j1) := Nat.mul_dvd_mul_right pow_padicValNat_dvd _
      have hint_dvd : ((5 : ℤ) ^ (r + 2)) ∣ ((2 * N).choose (2 * j1) : ℤ) * (5 : ℤ) ^ (2 * j1) := by
        exact_mod_cast hnat_dvd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hint_dvd _) _) _
  rw [← hmove] at hdvd_rhs
  have hcop : IsCoprime ((5 : ℤ) ^ (r + 2)) (1 - (5 : ℤ) ^ (2 * N)) := by
    have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
    have hndvd : ¬ (5 : ℤ) ∣ 1 - (5 : ℤ) ^ (2 * N) := by
      intro h
      have h5p : (5 : ℤ) ∣ (5 : ℤ) ^ (2 * N) := dvd_pow_self 5 (by positivity)
      have h1 : (5 : ℤ) ∣ 1 := by
        have := dvd_add h h5p
        simp at this
      norm_num at h1
    exact (hp5.coprime_iff_not_dvd.mpr hndvd).pow_left
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs

lemma padicValNat_five_choose_bound (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (hdk : d ≤ k) :
    ((5 : ℤ) ^ (padicValNat 5 k + 2)) ∣ (k.choose d : ℤ) * (5 : ℤ) ^ d := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hrec : d * k.choose d = k * (k - 1).choose (d - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq k' d').symm
  have hch1 : k.choose d ≠ 0 := Nat.choose_pos hdk |>.ne'
  have hch2 : (k - 1).choose (d - 1) ≠ 0 := Nat.choose_pos (by omega) |>.ne'
  have hv := congrArg (padicValNat 5) hrec
  rw [padicValNat.mul (by omega) hch1, padicValNat.mul (by omega) hch2] at hv
  have hvd_le : padicValNat 5 d + 2 ≤ d := by
    by_cases h0 : padicValNat 5 d = 0
    · omega
    · have h1 : 5 ^ padicValNat 5 d ≤ d := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : padicValNat 5 d + 2 ≤ 5 ^ padicValNat 5 d := by
        have haux : ∀ v : ℕ, 1 ≤ v → v + 2 ≤ 5 ^ v := by
          intro v hv1
          induction v with
          | zero => omega
          | succ v' ih =>
            cases v' with
            | zero => norm_num
            | succ v'' =>
              have hih := ih (by omega)
              rw [pow_succ]
              omega
        exact haux (padicValNat 5 d) (Nat.one_le_iff_ne_zero.mpr h0)
      omega
  have hexp : padicValNat 5 k + 2 ≤ d + padicValNat 5 (k.choose d) := by omega
  have hnat : 5 ^ (padicValNat 5 k + 2) ∣ k.choose d * 5 ^ d := by
    calc
      5 ^ (padicValNat 5 k + 2) ∣ 5 ^ (d + padicValNat 5 (k.choose d)) := Nat.pow_dvd_pow 5 hexp
      _ = 5 ^ padicValNat 5 (k.choose d) * 5 ^ d := by rw [pow_add, mul_comm]
      _ ∣ k.choose d * 5 ^ d := Nat.mul_dvd_mul_right pow_padicValNat_dvd _
  exact_mod_cast hnat

lemma one_add_five_mul_pow_mod (k : ℕ) (hk : 1 ≤ k) (c : ℤ) :
    ((5 : ℤ) ^ (padicValNat 5 k + 2)) ∣ (1 + 5 * c) ^ k - (1 + 5 * (k : ℤ) * c) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have h0 : (1 + 5 * c) ^ 1 - (1 + 5 * ((1 : ℕ) : ℤ) * c) = 0 := by ring
      rw [h0]
      exact dvd_zero _
    | succ k'' =>
      rw [add_comm (1 : ℤ) (5 * c), add_pow]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
      have hlin : (∑ x ∈ Finset.range (k'' + 1),
          (5 * c) ^ (x + 1 + 1) * ((k'' + 1 + 1).choose (x + 1 + 1) : ℤ)) +
          5 * c * ((k'' + 1 + 1 : ℕ) : ℤ) + 1 - (1 + 5 * ((k'' + 1 + 1 : ℕ) : ℤ) * c) =
        ∑ x ∈ Finset.range (k'' + 1),
          ((k'' + 1 + 1).choose (x + 1 + 1) : ℤ) * (5 : ℤ) ^ (x + 1 + 1) * c ^ (x + 1 + 1) := by
        have h1 : ∑ x ∈ Finset.range (k'' + 1),
            (5 * c) ^ (x + 1 + 1) * ((k'' + 1 + 1).choose (x + 1 + 1) : ℤ) =
          ∑ x ∈ Finset.range (k'' + 1),
            ((k'' + 1 + 1).choose (x + 1 + 1) : ℤ) * (5 : ℤ) ^ (x + 1 + 1) * c ^ (x + 1 + 1) := by
          refine Finset.sum_congr rfl fun x _ => by rw [mul_pow]; ring
        rw [h1]
        ring
      rw [hlin]
      refine Finset.dvd_sum fun x hx => ?_
      have hxk : x < k'' + 1 := Finset.mem_range.mp hx
      exact dvd_mul_of_dvd_left
        (padicValNat_five_choose_bound (k'' + 1 + 1) (x + 1 + 1) (by omega) (by omega) (by omega)) _

lemma E_five_adic_sub_dvd (k : ℕ) (hk : 1 ≤ k) :
    ((5 : ℤ) ^ (padicValNat 5 k + 2)) ∣ E (2 * k) - (1 - (-4 : ℤ) ^ k) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set r := padicValNat 5 k
  set M := max (4 * k) (4 * 5 ^ (r + 1))
  have hf_k := E_finDiff_formula (2 * k) M (by omega)
  have hf_2 := E_finDiff_formula 2 M (by
    have h4k : 4 ≤ 4 * k := by omega
    omega)
  have hf_5 := E_finDiff_formula (2 * 5 ^ (r + 1)) M (by omega)
  rw [Even.neg_one_pow (even_two_mul k), one_mul] at hf_k
  rw [Even.neg_one_pow (by decide : Even 2), one_mul] at hf_2
  rw [Even.neg_one_pow (even_two_mul _), one_mul] at hf_5
  have hcombQ :
      ((2 : ℤ) ^ M * (E (2 * k) - (k : ℤ) * E 2 - (1 - (k : ℤ)) * E (2 * 5 ^ (r + 1))) : ℚ) =
      ((∑ j ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (M - j) *
          finDiffZ j (fun i =>
            (2 * (i : ℤ) + 1) ^ (4 * k) - (k : ℤ) * (2 * (i : ℤ) + 1) ^ 4 -
              (1 - (k : ℤ)) * (2 * (i : ℤ) + 1) ^ (4 * 5 ^ (r + 1))) : ℤ) : ℚ) := by
    push_cast
    rw [hf_k, hf_2, hf_5]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2ne : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2M : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - j) * (2 : ℚ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjM]
    have hfd :
        finDiffQ j (fun i => (2 * (i : ℚ) + 1) ^ (2 * (2 * k))) -
        (k : ℚ) * finDiffQ j (fun i => (2 * (i : ℚ) + 1) ^ (2 * 2)) -
        (1 - (k : ℚ)) * finDiffQ j (fun i => (2 * (i : ℚ) + 1) ^ (2 * (2 * 5 ^ (r + 1)))) =
        (finDiffZ j (fun i =>
          (2 * (i : ℤ) + 1) ^ (4 * k) - (k : ℤ) * (2 * (i : ℤ) + 1) ^ 4 -
            (1 - (k : ℤ)) * (2 * (i : ℤ) + 1) ^ (4 * 5 ^ (r + 1))) : ℚ) := by
      rw [← finDiffQ_intCast]
      simp only [finDiffQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4k : 2 * (2 * k) = 4 * k := by ring
      have h45 : 2 * (2 * 5 ^ (r + 1)) = 4 * 5 ^ (r + 1) := by ring
      rw [h4k, h45]
      push_cast
      ring
    have hpull :
        (-1 : ℚ) ^ j / 2 ^ j * finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * (2 * k))) -
        ↑k * ((-1 : ℚ) ^ j / 2 ^ j * finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * 2))) -
        (1 - ↑k) * ((-1 : ℚ) ^ j / 2 ^ j * finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * (2 * 5 ^ (r + 1))))) =
        (-1 : ℚ) ^ j / 2 ^ j *
          (finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * (2 * k))) -
           ↑k * finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * 2)) -
           (1 - ↑k) * finDiffQ j (fun i => (2 * ↑i + 1) ^ (2 * (2 * 5 ^ (r + 1))))) := by ring
    rw [hpull, hfd, h2M]
    field_simp [h2ne]
  have hcombZ :
      (2 : ℤ) ^ M * (E (2 * k) - (k : ℤ) * E 2 - (1 - (k : ℤ)) * E (2 * 5 ^ (r + 1))) =
      ∑ j ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (M - j) *
          finDiffZ j (fun i =>
            (2 * (i : ℤ) + 1) ^ (4 * k) - (k : ℤ) * (2 * (i : ℤ) + 1) ^ 4 -
              (1 - (k : ℤ)) * (2 * (i : ℤ) + 1) ^ (4 * 5 ^ (r + 1))) := by
    exact_mod_cast hcombQ
  have hu_dvd : ∀ u : ℤ,
      ((5 : ℤ) ^ (r + 2)) ∣ u ^ (4 * k) - (k : ℤ) * u ^ 4 - (1 - (k : ℤ)) * u ^ (4 * 5 ^ (r + 1)) := by
    intro u
    by_cases h5u : (5 : ℤ) ∣ u
    · have hrk : 5 ^ r ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have hge1 : r + 2 ≤ 4 * k := by
        have : r < 5 ^ r := Nat.lt_pow_self (by norm_num : 1 < 5)
        omega
      have hge2 : r + 2 ≤ 4 * 5 ^ (r + 1) := by
        have : r + 1 < 5 ^ (r + 1) := Nat.lt_pow_self (by norm_num : 1 < 5)
        omega
      have hd1 : ((5 : ℤ) ^ (r + 2)) ∣ u ^ (4 * k) :=
        dvd_trans (pow_dvd_pow_of_dvd h5u (r + 2)) (pow_dvd_pow u hge1)
      have hd2 : ((5 : ℤ) ^ (r + 2)) ∣ (k : ℤ) * u ^ 4 := by
        have hkr : ((5 : ℤ) ^ r) ∣ (k : ℤ) := by exact_mod_cast (pow_padicValNat_dvd : 5 ^ r ∣ k)
        have hu4 : ((5 : ℤ) ^ 4) ∣ u ^ 4 := pow_dvd_pow_of_dvd h5u 4
        have hmul := mul_dvd_mul hkr hu4
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow 5 (by omega : r + 2 ≤ r + 4)) hmul
      have hd3 : ((5 : ℤ) ^ (r + 2)) ∣ (1 - (k : ℤ)) * u ^ (4 * 5 ^ (r + 1)) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd h5u (r + 2)) (pow_dvd_pow u hge2)) _
      exact dvd_sub (dvd_sub hd1 hd2) hd3
    · have hferm : (5 : ℤ) ∣ u ^ 4 - 1 := by
        have h5ne : (u : ZMod 5) ≠ 0 := by
          intro h
          exact h5u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp h)
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card_sub_one_eq_one h5ne, sub_self]
      obtain ⟨c, hc⟩ := hferm
      have hu4 : u ^ 4 = 1 + 5 * c := by linarith
      have hpow_k : ((5 : ℤ) ^ (r + 2)) ∣ u ^ (4 * k) - (1 + 5 * (k : ℤ) * c) := by
        rw [pow_mul, hu4]
        exact one_add_five_mul_pow_mod k hk c
      have heuler : ((5 : ℤ) ^ (r + 2)) ∣ u ^ (4 * 5 ^ (r + 1)) - 1 := by
        have : NeZero (5 ^ (r + 2)) := ⟨by positivity⟩
        rw [show (5 : ℤ) ^ (r + 2) = (((5 ^ (r + 2) : ℕ) : ℤ)) by push_cast; rfl,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hcop : IsCoprime u ((5 : ℤ) ^ (r + 2)) := by
          have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
          exact (hp5.coprime_iff_not_dvd.mpr h5u).symm.pow_right
        have hunit : IsUnit (u : ZMod (5 ^ (r + 2))) := by
          obtain ⟨x, y, hxy⟩ := hcop
          refine isUnit_iff_exists_inv.mpr ⟨(x : ZMod (5 ^ (r + 2))), ?_⟩
          have hcast := congrArg (Int.cast (R := ZMod (5 ^ (r + 2)))) hxy
          push_cast at hcast
          have h0 : ((5 : ZMod (5 ^ (r + 2))) ^ (r + 2)) = 0 := by
            exact_mod_cast ZMod.natCast_self (5 ^ (r + 2))
          rw [h0, mul_zero, add_zero] at hcast
          rw [mul_comm]
          exact hcast
        obtain ⟨v, hv⟩ := hunit
        rw [← hv]
        have htot : Nat.totient (5 ^ (r + 2)) = 4 * 5 ^ (r + 1) := by
          rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
          norm_num
          ring
        rw [← htot, ← Units.val_pow_eq_pow_val, ZMod.pow_totient v, Units.val_one, sub_self]
      have hrewrite :
          u ^ (4 * k) - (k : ℤ) * u ^ 4 - (1 - (k : ℤ)) * u ^ (4 * 5 ^ (r + 1)) =
          (u ^ (4 * k) - (1 + 5 * (k : ℤ) * c)) - (1 - (k : ℤ)) * (u ^ (4 * 5 ^ (r + 1)) - 1) := by
        rw [hu4]
        ring
      rw [hrewrite]
      exact dvd_sub hpow_k (dvd_mul_of_dvd_right heuler _)
  have hdvd_mul : ((5 : ℤ) ^ (r + 2)) ∣
      (2 : ℤ) ^ M * (E (2 * k) - (k : ℤ) * E 2 - (1 - (k : ℤ)) * E (2 * 5 ^ (r + 1))) := by
    rw [hcombZ]
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    exact hu_dvd (2 * (i : ℤ) + 1)
  have hcop : IsCoprime ((5 : ℤ) ^ (r + 2)) ((2 : ℤ) ^ M) := by
    have hnat : Nat.Coprime (5 ^ (r + 2)) (2 ^ M) :=
      (by norm_num : Nat.Coprime 5 2).pow _ _
    exact_mod_cast hnat.isCoprime
  have h1 : ((5 : ℤ) ^ (r + 2)) ∣ E (2 * k) - (k : ℤ) * E 2 - (1 - (k : ℤ)) * E (2 * 5 ^ (r + 1)) :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  have h2 : ((5 : ℤ) ^ (r + 2)) ∣ (1 - (k : ℤ)) * E (2 * 5 ^ (r + 1)) :=
    dvd_mul_of_dvd_right (five_pow_dvd_E_two_mul_five_pow r) _
  have h3 : ((5 : ℤ) ^ (r + 2)) ∣ E (2 * k) - (k : ℤ) * E 2 := by
    have := dvd_add h1 h2
    simpa using this
  have hE2 : E 2 = 5 := by
    simp [E, Fin.sum_univ_succ]
    decide
  rw [hE2] at h3
  have h4 : ((5 : ℤ) ^ (r + 2)) ∣ (-4 : ℤ) ^ k - (1 - 5 * (k : ℤ)) := by
    have h := one_add_five_mul_pow_mod k hk (-1)
    have h15 : (1 + 5 * (-1 : ℤ)) = -4 := by norm_num
    rw [h15] at h
    convert h using 1
    ring
  have h5 : E (2 * k) - (1 - (-4 : ℤ) ^ k) =
      (E (2 * k) - (k : ℤ) * 5) + ((-4 : ℤ) ^ k - (1 - 5 * (k : ℤ))) := by ring
  rw [h5]
  exact dvd_add h3 h4

lemma one_add_four_X_mul_geom :
    (1 + PowerSeries.C 4 * PowerSeries.X : PowerSeries ℚ) *
      PowerSeries.mk (fun k => (-4 : ℚ) ^ k) = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    have h0 : PowerSeries.coeff 0 (PowerSeries.C 4 * PowerSeries.X * PowerSeries.mk (fun k => (-4 : ℚ) ^ k)) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    rw [h0]
    simp
  · rw [if_neg hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hX : PowerSeries.coeff (m + 1)
        (PowerSeries.C 4 * PowerSeries.X * PowerSeries.mk (fun k => (-4 : ℚ) ^ k)) =
        4 * (-4 : ℚ) ^ m := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_mul_range, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro j _ hj1
        rw [PowerSeries.coeff_X, if_neg hj1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hX, pow_succ]
    ring

lemma a_mod_twenty_five (n : ℕ) (hn : 1 ≤ n) (m : ℤ) (hm : a n = (m : ℚ)) : m % 25 = 5 := by
  let inv4 : PowerSeries ℚ := PowerSeries.mk fun k => (-4 : ℚ) ^ k
  let Q₅ : PowerSeries ℚ := (1 - PowerSeries.X) * inv4 * A_ps
  let q₅ : ℕ → ℚ := fun k => PowerSeries.coeff k Q₅
  have hq₅0 : q₅ 0 = 1 := by
    simp [q₅, Q₅, inv4, PowerSeries.coeff_zero_eq_constantCoeff, A_ps, a]
  have hinv4_deriv : psDeriv inv4 = -PowerSeries.C 4 * inv4 * inv4 := by
    have h1 := congrArg psDeriv one_add_four_X_mul_geom
    rw [psDeriv_one, psDeriv_mul, psDeriv_add, psDeriv_one, psDeriv_C_mul, psDeriv_X] at h1
    simp only [mul_one, zero_add] at h1
    have h2 : inv4 * (PowerSeries.C 4 * inv4 + (1 + PowerSeries.C 4 * PowerSeries.X) * psDeriv inv4) = 0 := by
      rw [h1, mul_zero]
    have h3 : PowerSeries.C 4 * inv4 * inv4 + psDeriv inv4 = 0 := by
      calc
        PowerSeries.C 4 * inv4 * inv4 + psDeriv inv4
            = inv4 * (PowerSeries.C 4 * inv4) +
              ((1 + PowerSeries.C 4 * PowerSeries.X) * inv4) * psDeriv inv4 := by
                rw [one_add_four_X_mul_geom]; ring
        _ = inv4 * (PowerSeries.C 4 * inv4 + (1 + PowerSeries.C 4 * PowerSeries.X) * psDeriv inv4) := by ring
        _ = 0 := h2
    linear_combination h3
  have hderivQ₅ :
      psDeriv Q₅ =
        (E_shift_ps - PowerSeries.mk (fun _ => (1 : ℚ)) - PowerSeries.C 4 * inv4) * Q₅ := by
    simp only [Q₅]
    rw [psDeriv_mul, psDeriv_mul, psDeriv_sub, psDeriv_one, psDeriv_X,
        hinv4_deriv, psDeriv_A_ps]
    calc
      (((0 - 1) * inv4 + (1 - PowerSeries.X) * (-PowerSeries.C 4 * inv4 * inv4)) * A_ps +
        (1 - PowerSeries.X) * inv4 * (E_shift_ps * A_ps))
          = E_shift_ps * ((1 - PowerSeries.X) * inv4 * A_ps) -
            (PowerSeries.mk (fun _ => (1 : ℚ)) * (1 - PowerSeries.X)) * (inv4 * A_ps) -
            PowerSeries.C 4 * inv4 * ((1 - PowerSeries.X) * inv4 * A_ps) := by
              rw [mul_comm (PowerSeries.mk (fun _ => (1 : ℚ))), one_sub_X_mul_geom1]
              ring
      _ = (E_shift_ps - PowerSeries.mk (fun _ => (1 : ℚ)) - PowerSeries.C 4 * inv4) *
            ((1 - PowerSeries.X) * inv4 * A_ps) := by ring
  have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ) * q₅ (k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        ((E (2 * (j + 1)) - (1 - (-4 : ℤ) ^ (j + 1)) : ℤ) : ℚ) * q₅ (k - j) := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) hderivQ₅
    rw [coeff_psDeriv] at hc
    rw [show q₅ (k + 1) = PowerSeries.coeff (k + 1) Q₅ from rfl, hc, coeff_mul_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_sub, E_shift_ps, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, inv4, q₅]
    push_cast
    rw [pow_succ]
    ring
  have hsq : ∀ k : ℕ, 1 ≤ k → isPAdicSqDvd 5 (q₅ k) :=
    padic_exp_sq_dvd 5 (by norm_num) q₅ (fun k => E (2 * k) - (1 - (-4 : ℤ) ^ k)) hq₅0 hrec
      (fun k hk => E_five_adic_sub_dvd k hk)
  have hrel : (1 - PowerSeries.X) * A_ps = (1 + PowerSeries.C 4 * PowerSeries.X) * Q₅ := by
    simp only [Q₅]
    calc
      (1 - PowerSeries.X) * A_ps
          = (1 - PowerSeries.X) * ((1 + PowerSeries.C 4 * PowerSeries.X) * inv4) * A_ps := by
            rw [one_add_four_X_mul_geom, mul_one]
      _ = (1 + PowerSeries.C 4 * PowerSeries.X) * ((1 - PowerSeries.X) * inv4 * A_ps) := by ring
  have hcoeff_rel : ∀ k : ℕ, a (k + 1) - a k = q₅ (k + 1) + 4 * q₅ k := by
    intro k
    have hc := congrArg (PowerSeries.coeff (k + 1)) hrel
    have hlhs : PowerSeries.coeff (k + 1) ((1 - PowerSeries.X) * A_ps) = a (k + 1) - a k := by
      rw [sub_mul, one_mul, map_sub, coeff_A_ps]
      congr 1
      rw [coeff_mul_range, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro j _ hj1
        rw [PowerSeries.coeff_X, if_neg hj1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hrhs : PowerSeries.coeff (k + 1) ((1 + PowerSeries.C 4 * PowerSeries.X) * Q₅) =
        q₅ (k + 1) + 4 * q₅ k := by
      rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
      congr 1
      rw [coeff_mul_range, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X, q₅]
      · intro j _ hj1
        rw [PowerSeries.coeff_X, if_neg hj1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [← hlhs, ← hrhs, hc]
  have hall : ∀ k : ℕ, 1 ≤ k → ∃ z : ℤ, a k = (z : ℚ) ∧ z % 25 = 5 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      obtain ⟨z_s, hzs⟩ := a_is_int (k + 1)
      cases k with
      | zero =>
        have h1 := hcoeff_rel 0
        rw [hzs, show a 0 = 1 by simp [a], hq₅0] at h1
        have hq1 : q₅ 1 = ((z_s - 5 : ℤ) : ℚ) := by
          push_cast
          linarith
        have h25 : ((5 : ℤ) ^ 2) ∣ z_s - 5 :=
          isPAdicSqDvd_of_intCast 5 (by norm_num) (hq1 ▸ hsq 1 le_rfl)
        obtain ⟨t, ht⟩ := h25
        exact ⟨z_s, hzs, by omega⟩
      | succ k' =>
        obtain ⟨z_k, hzk, hzk25⟩ := ih (by omega)
        have h1 := hcoeff_rel (k' + 1)
        rw [hzs, hzk] at h1
        have hdiff : ((z_s - z_k : ℤ) : ℚ) = q₅ (k' + 2) + 4 * q₅ (k' + 1) := by
          push_cast
          linarith
        have hsq_sum : isPAdicSqDvd 5 (q₅ (k' + 2) + 4 * q₅ (k' + 1)) := by
          refine isPAdicSqDvd_add 5 (by norm_num) (hsq (k' + 2) (by omega)) ?_
          rw [mul_comm]
          exact isPAdicSqDvd_mul_int 5 (by norm_num) (hsq (k' + 1) (by omega))
            ⟨4, 1, (by norm_num : ¬ 5 ∣ 1), by simp⟩
        have h25 : ((5 : ℤ) ^ 2) ∣ z_s - z_k :=
          isPAdicSqDvd_of_intCast 5 (by norm_num) (hdiff ▸ hsq_sum)
        obtain ⟨t, ht⟩ := h25
        exact ⟨z_s, hzs, by omega⟩
  obtain ⟨z, hz, hz25⟩ := hall n hn
  have hmz : m = z := by exact_mod_cast (hm.symm.trans hz)
  rw [hmz]
  exact hz25

theorem main_proof : ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, a n = m ∧ m % 100 = 5 := by
  intro n hn
  obtain ⟨m, hm⟩ := a_is_int n
  have h4 : m % 4 = 1 := a_mod_four n m hm
  have h25 : m % 25 = 5 := a_mod_twenty_five n hn m hm
  exact ⟨m, hm, by omega⟩

end OMA.A255912Proof

open OMA.A255912Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a255912.main :=
  main_proof


