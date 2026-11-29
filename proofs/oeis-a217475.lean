import OMAStatements.S_oeis_a217475
import Mathlib

/-!
# Proof of Melham's conjecture (OEIS A217475)

We prove that for every `m ≥ 1`, there exists an integer polynomial `P : Polynomial ℤ` of degree
`2 * m - 1` such that for all `n : ℕ`,
`(∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) * ∑ k ∈ Finset.range (n + 1), F(2 * k)^(2 * m + 1)`
`= (F(2 * n + 1) - 1)^2 * P.eval (F(2 * n + 1))`.

## Proof strategy
1. Define odd integer polynomials `diffPoly t : Polynomial ℤ` by `diffPoly 0 = X`,
   `diffPoly 1 = 4 * X ^ 3 + 3 * X`, and
   `diffPoly (t + 2) = (3 * X ^ 2 + 2) * diffPoly (t + 1) - (X ^ 2 + 1) ^ 2 * diffPoly t`.
   Whenever `y - x = d` and `x * y = d ^ 2 + 1` (which holds for `x = F(2n+1)`, `y = F(2n+3)`,
   `d = F(2n+2)` by Cassini's identity), `(diffPoly t).eval d = y ^ (2 * t + 1) - x ^ (2 * t + 1)`.
2. By induction, `diffPoly t` is an odd polynomial of degree `2 * t + 1` with leading coefficient
   `lucas (2 * t + 1)` and linear coefficient `2 * t + 1`.
3. Triangular back-substitution expresses
   `(∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) * X ^ (2 * m + 1)` as an integer linear
   combination `∑ t ∈ Finset.range (m + 1), C (b t) * diffPoly t` with
   `b m = ∏ i ∈ Finset.range m, lucas (2 * i + 1) > 0`.
4. Setting `Q := ∑ t ∈ Finset.range (m + 1), C (b t) * (X ^ (2 * t + 1) - 1)`, telescoping gives
   `Q.eval (F(2 * n + 1)) = (∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) * ∑_{k=0}^n F(2k)^(2m+1)`.
   Moreover, `Q.eval 1 = 0`, and comparing the `X ^ 1` coefficient in step 3 gives
   `Q'.eval 1 = ∑ t, b t * (2 * t + 1) = 0` for `m ≥ 1`. Hence `(X - 1) ^ 2 ∣ Q` in `ℤ[X]`,
   yielding `P : Polynomial ℤ` of degree `(2 * m + 1) - 2 = 2 * m - 1`.
-/

namespace OMA.S_oeis_a217475

open Polynomial

private lemma lucas_pos : ∀ n : ℕ, 1 ≤ lucas n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n + 2 => by
    have h1 := lucas_pos (n + 1)
    have h0 := lucas_pos n
    simp only [lucas]
    omega

private lemma lucas_rec4 (n : ℕ) : lucas (n + 4) = 3 * lucas (n + 2) - lucas n := by
  simp only [lucas]
  ring

private lemma fib_cassini : ∀ k : ℕ,
    (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := fib_cassini k
    have h1 : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have h2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    rw [h1]
    have hpow : (-1 : ℤ) ^ (k + 1 + 1) = -((-1 : ℤ) ^ (k + 1)) := by
      rw [pow_succ]
      ring
    rw [hpow, ← ih]
    linear_combination -(Nat.fib (k + 2) : ℤ) * h2

private lemma fib_odd_diff (n : ℕ) :
    (Nat.fib (2 * n + 3) : ℤ) - (Nat.fib (2 * n + 1) : ℤ) = (Nat.fib (2 * n + 2) : ℤ) := by
  have h : (Nat.fib (2 * n + 3) : ℤ) = (Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n + 2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 1)
  linarith

private lemma fib_odd_mul (n : ℕ) :
    (Nat.fib (2 * n + 1) : ℤ) * (Nat.fib (2 * n + 3) : ℤ) = (Nat.fib (2 * n + 2) : ℤ) ^ 2 + 1 := by
  have h := fib_cassini (2 * n + 1)
  have heven : (-1 : ℤ) ^ (2 * n + 1 + 1) = 1 := by
    have : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [this, pow_mul]
    norm_num
  linarith

private noncomputable def diffPoly : ℕ → Polynomial ℤ
  | 0 => X
  | 1 => 4 * X ^ 3 + 3 * X
  | t + 2 => (3 * X ^ 2 + 2) * diffPoly (t + 1) - (X ^ 2 + 1) ^ 2 * diffPoly t

private lemma coeff_three_X_sq_add_two_mul (p : Polynomial ℤ) (k : ℕ) :
    ((3 * X ^ 2 + 2) * p).coeff k =
      (if 2 ≤ k then 3 * p.coeff (k - 2) else 0) + 2 * p.coeff k := by
  have h : (3 * X ^ 2 + 2) * p = C (3 : ℤ) * (X ^ 2 * p) + C (2 : ℤ) * p := by
    simp [add_mul, mul_assoc]
  rw [h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_X_sq_add_one_sq_mul (p : Polynomial ℤ) (k : ℕ) :
    ((X ^ 2 + 1) ^ 2 * p).coeff k =
      (if 4 ≤ k then p.coeff (k - 4) else 0) +
      (if 2 ≤ k then 2 * p.coeff (k - 2) else 0) + p.coeff k := by
  have h : (X ^ 2 + 1) ^ 2 * p = X ^ 4 * p + C (2 : ℤ) * (X ^ 2 * p) + p := by
    simp only [map_ofNat]
    ring
  rw [h, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs <;> ring

private lemma diffPoly_eval : ∀ (t : ℕ) (x y d : ℤ),
    y - x = d → x * y = d ^ 2 + 1 →
    (diffPoly t).eval d = y ^ (2 * t + 1) - x ^ (2 * t + 1)
  | 0, x, y, d, h1, _ => by
    simp [diffPoly, h1]
  | 1, x, y, d, h1, h2 => by
    subst h1
    simp only [diffPoly, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    linear_combination -3 * (y - x) * h2
  | t + 2, x, y, d, h1, h2 => by
    have ih1 := diffPoly_eval (t + 1) x y d h1 h2
    have ih0 := diffPoly_eval t x y d h1 h2
    simp only [diffPoly, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, eval_one,
      ih1, ih0]
    subst h1
    have hsq : 3 * (y - x) ^ 2 + 2 = y ^ 2 + x ^ 2 := by
      linear_combination -2 * h2
    have hmul : ((y - x) ^ 2 + 1) ^ 2 = x ^ 2 * y ^ 2 := by
      rw [← h2]
      ring
    rw [hsq, hmul]
    ring

private lemma diffPoly_coeff_gt : ∀ (t k : ℕ), 2 * t + 1 < k → (diffPoly t).coeff k = 0
  | 0, k, hk => by
    simp only [diffPoly, coeff_X]
    split_ifs <;> omega
  | 1, k, hk => by
    have h : diffPoly 1 = C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X := by
      simp [diffPoly]
    rw [h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
    split_ifs <;> omega
  | t + 2, k, hk => by
    simp only [diffPoly, coeff_sub, coeff_three_X_sq_add_two_mul, coeff_X_sq_add_one_sq_mul]
    have h1 : (diffPoly (t + 1)).coeff k = 0 := diffPoly_coeff_gt (t + 1) k (by omega)
    have h2 : (diffPoly t).coeff k = 0 := diffPoly_coeff_gt t k (by omega)
    have h3 : (if 2 ≤ k then 3 * (diffPoly (t + 1)).coeff (k - 2) else 0) = 0 := by
      split_ifs with hle
      · rw [diffPoly_coeff_gt (t + 1) (k - 2) (by omega), mul_zero]
      · rfl
    have h4 : (if 4 ≤ k then (diffPoly t).coeff (k - 4) else 0) = 0 := by
      split_ifs with hle
      · exact diffPoly_coeff_gt t (k - 4) (by omega)
      · rfl
    have h5 : (if 2 ≤ k then 2 * (diffPoly t).coeff (k - 2) else 0) = 0 := by
      split_ifs with hle
      · rw [diffPoly_coeff_gt t (k - 2) (by omega), mul_zero]
      · rfl
    rw [h1, h2, h3, h4, h5]
    ring

private lemma diffPoly_coeff_top : ∀ t : ℕ, (diffPoly t).coeff (2 * t + 1) = lucas (2 * t + 1)
  | 0 => by simp [diffPoly, lucas]
  | 1 => by
    have h : diffPoly 1 = C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X := by simp [diffPoly]
    rw [h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
    simp [lucas]
  | t + 2 => by
    simp only [diffPoly, coeff_sub, coeff_three_X_sq_add_two_mul, coeff_X_sq_add_one_sq_mul]
    have hge2 : 2 ≤ 2 * (t + 2) + 1 := by omega
    have hge4 : 4 ≤ 2 * (t + 2) + 1 := by omega
    simp only [hge2, hge4, ↓reduceIte]
    have heq2 : 2 * (t + 2) + 1 - 2 = 2 * (t + 1) + 1 := by omega
    have heq4 : 2 * (t + 2) + 1 - 4 = 2 * t + 1 := by omega
    rw [heq2, heq4, diffPoly_coeff_top (t + 1), diffPoly_coeff_top t,
      diffPoly_coeff_gt (t + 1) (2 * (t + 2) + 1) (by omega),
      diffPoly_coeff_gt t (2 * (t + 1) + 1) (by omega),
      diffPoly_coeff_gt t (2 * (t + 2) + 1) (by omega)]
    have hrec := lucas_rec4 (2 * t + 1)
    have he1 : 2 * t + 1 + 4 = 2 * (t + 2) + 1 := by omega
    have he2 : 2 * t + 1 + 2 = 2 * (t + 1) + 1 := by omega
    rw [he1, he2] at hrec
    linarith

private lemma diffPoly_coeff_even : ∀ (t k : ℕ), (diffPoly t).coeff (2 * k) = 0
  | 0, k => by
    simp only [diffPoly, coeff_X]
    split_ifs <;> omega
  | 1, k => by
    have h : diffPoly 1 = C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X := by simp [diffPoly]
    rw [h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
    split_ifs <;> omega
  | t + 2, k => by
    simp only [diffPoly, coeff_sub, coeff_three_X_sq_add_two_mul, coeff_X_sq_add_one_sq_mul]
    have h1 := diffPoly_coeff_even (t + 1) k
    have h2 := diffPoly_coeff_even t k
    have h3 : (if 2 ≤ 2 * k then 3 * (diffPoly (t + 1)).coeff (2 * k - 2) else 0) = 0 := by
      split_ifs with hle
      · have heq : 2 * k - 2 = 2 * (k - 1) := by omega
        rw [heq, diffPoly_coeff_even (t + 1) (k - 1), mul_zero]
      · rfl
    have h4 : (if 4 ≤ 2 * k then (diffPoly t).coeff (2 * k - 4) else 0) = 0 := by
      split_ifs with hle
      · have heq : 2 * k - 4 = 2 * (k - 2) := by omega
        rw [heq, diffPoly_coeff_even t (k - 2)]
      · rfl
    have h5 : (if 2 ≤ 2 * k then 2 * (diffPoly t).coeff (2 * k - 2) else 0) = 0 := by
      split_ifs with hle
      · have heq : 2 * k - 2 = 2 * (k - 1) := by omega
        rw [heq, diffPoly_coeff_even t (k - 1), mul_zero]
      · rfl
    rw [h1, h2, h3, h4, h5]
    ring

private lemma diffPoly_coeff_one : ∀ t : ℕ, (diffPoly t).coeff 1 = 2 * (t : ℤ) + 1
  | 0 => by simp [diffPoly]
  | 1 => by
    have h : diffPoly 1 = C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X := by simp [diffPoly]
    rw [h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  | t + 2 => by
    simp only [diffPoly, coeff_sub, coeff_three_X_sq_add_two_mul, coeff_X_sq_add_one_sq_mul]
    simp only [show ¬(2 ≤ 1) by omega, show ¬(4 ≤ 1) by omega, ↓reduceIte]
    rw [diffPoly_coeff_one (t + 1), diffPoly_coeff_one t]
    push_cast
    ring

private lemma diffPoly_eq_sum (m : ℕ) :
    diffPoly m = C (lucas (2 * m + 1)) * X ^ (2 * m + 1) +
      ∑ j ∈ Finset.range m, C ((diffPoly m).coeff (2 * j + 1)) * X ^ (2 * j + 1) := by
  ext k
  rw [coeff_add, coeff_C_mul, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have h2 : r + r = 2 * r := by omega
    rw [h2, diffPoly_coeff_even]
    have hne : 2 * r ≠ 2 * m + 1 := by omega
    simp only [hne, ↓reduceIte, mul_zero, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hnej : 2 * r ≠ 2 * j + 1 := by omega
    simp [hnej]
  · subst hr
    by_cases hlt : r < m
    · have hne : 2 * r + 1 ≠ 2 * m + 1 := by omega
      simp only [hne, ↓reduceIte, mul_zero, zero_add]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro hr'
        exact absurd (Finset.mem_range.mpr hlt) hr'
    · by_cases heq : r = m
      · subst heq
        simp only [↓reduceIte, mul_one, diffPoly_coeff_top]
        have hsum : ∑ j ∈ Finset.range r,
            (diffPoly r).coeff (2 * j + 1) * (if 2 * r + 1 = 2 * j + 1 then (1 : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hltj := Finset.mem_range.mp hj
          simp [ne_of_gt hltj]
        rw [hsum, add_zero]
      · have hgt : 2 * m + 1 < 2 * r + 1 := by omega
        rw [diffPoly_coeff_gt m (2 * r + 1) hgt]
        have hne : 2 * r + 1 ≠ 2 * m + 1 := by omega
        simp only [hne, ↓reduceIte, mul_zero, zero_add]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hltj := Finset.mem_range.mp hj
        simp [show r ≠ j by omega]

private def lucasProd (m : ℕ) : ℤ := ∏ i ∈ Finset.range m, lucas (2 * i + 1)

private lemma lucasProd_ne_zero (m : ℕ) : lucasProd m ≠ 0 := by
  unfold lucasProd
  rw [Finset.prod_ne_zero_iff]
  intro i _
  have := lucas_pos (2 * i + 1)
  omega

private lemma lucasProd_succ (m : ℕ) : lucasProd (m + 1) = lucasProd m * lucas (2 * m + 1) := by
  unfold lucasProd
  rw [Finset.prod_range_succ]

private lemma lucasProd_dvd (j m : ℕ) (h : j ≤ m) : lucasProd j ∣ lucasProd m := by
  unfold lucasProd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

private lemma exists_diffPoly_repr (m : ℕ) :
    ∃ b : ℕ → ℤ, b m = lucasProd m ∧
      C (lucasProd (m + 1)) * X ^ (2 * m + 1) =
        ∑ t ∈ Finset.range (m + 1), C (b t) * diffPoly t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hsub : ∀ j < m, ∃ c : ℕ → ℤ,
        C (lucasProd m) * X ^ (2 * j + 1) = ∑ t ∈ Finset.range m, C (c t) * diffPoly t := by
      intro j hj
      obtain ⟨bj, _, hbj⟩ := ih j hj
      obtain ⟨q, hq⟩ := lucasProd_dvd (j + 1) m (by omega)
      refine ⟨fun t => if t < j + 1 then q * bj t else 0, ?_⟩
      have hmul : C (lucasProd m) * X ^ (2 * j + 1) =
          C q * (C (lucasProd (j + 1)) * X ^ (2 * j + 1)) := by
        rw [hq, map_mul]
        ring
      rw [hmul, hbj, Finset.mul_sum]
      have hsplit : ∑ t ∈ Finset.range m,
          C (if t < j + 1 then q * bj t else 0) * diffPoly t =
          ∑ t ∈ Finset.range (j + 1), C (q * bj t) * diffPoly t := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          simp [Finset.mem_range.mp ht]
        · intro t _ hnot
          have : ¬(t < j + 1) := by simpa [Finset.mem_range] using hnot
          simp [this]
      rw [hsplit]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, mul_assoc]
    choose c hc using hsub
    let b : ℕ → ℤ := fun t =>
      if t = m then lucasProd m
      else - ∑ j ∈ Finset.range m,
        if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0
    refine ⟨b, by simp [b], ?_⟩
    have hAm := diffPoly_eq_sum m
    have hmul : C (lucasProd (m + 1)) * X ^ (2 * m + 1) =
        C (lucasProd m) * diffPoly m -
        ∑ j ∈ Finset.range m, C ((diffPoly m).coeff (2 * j + 1)) *
          (C (lucasProd m) * X ^ (2 * j + 1)) := by
      have h1 : C (lucasProd m) * diffPoly m =
          C (lucasProd (m + 1)) * X ^ (2 * m + 1) +
          ∑ j ∈ Finset.range m, C ((diffPoly m).coeff (2 * j + 1)) *
            (C (lucasProd m) * X ^ (2 * j + 1)) := by
        conv_lhs => rw [hAm]
        rw [mul_add, Finset.mul_sum, lucasProd_succ, map_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          ring
      linear_combination -h1
    rw [hmul]
    have hsum : ∑ j ∈ Finset.range m, C ((diffPoly m).coeff (2 * j + 1)) *
        (C (lucasProd m) * X ^ (2 * j + 1)) =
        ∑ t ∈ Finset.range m,
          C (∑ j ∈ Finset.range m,
            if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0) * diffPoly t := by
      calc ∑ j ∈ Finset.range m, C ((diffPoly m).coeff (2 * j + 1)) *
            (C (lucasProd m) * X ^ (2 * j + 1))
          = ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m,
            C (if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0) * diffPoly t := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < m := Finset.mem_range.mp hj
            rw [hc j hj', Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp [hj', map_mul, mul_assoc]
        _ = ∑ t ∈ Finset.range m, ∑ j ∈ Finset.range m,
            C (if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0) * diffPoly t :=
            Finset.sum_comm
        _ = ∑ t ∈ Finset.range m,
            C (∑ j ∈ Finset.range m,
              if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0) * diffPoly t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_sum, Finset.sum_mul]
    rw [hsum, Finset.sum_range_succ]
    have hlast : b m = lucasProd m := by simp [b]
    rw [hlast]
    have hrest : ∑ t ∈ Finset.range m, C (b t) * diffPoly t =
        - ∑ t ∈ Finset.range m,
          C (∑ j ∈ Finset.range m,
            if hj : j < m then (diffPoly m).coeff (2 * j + 1) * c j hj t else 0) * diffPoly t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ m := ne_of_lt (Finset.mem_range.mp ht)
      simp [b, hne]
    rw [hrest]
    ring

private lemma dvd_X_sub_one_sq (Q : Polynomial ℤ)
    (h0 : Q.eval 1 = 0) (h1 : (Polynomial.derivative Q).eval 1 = 0) :
    ∃ P : Polynomial ℤ, Q = (X - 1) ^ 2 * P := by
  have hd1 : (X - C (1 : ℤ)) ∣ Q := Polynomial.dvd_iff_isRoot.mpr h0
  rcases hd1 with ⟨Q1, hQ1⟩
  have hderiv : Polynomial.derivative Q = Q1 + (X - C (1 : ℤ)) * Polynomial.derivative Q1 := by
    rw [hQ1]
    simp [Polynomial.derivative_mul]
  have hQ1_root : Q1.eval 1 = 0 := by
    have := congrArg (Polynomial.eval (1 : ℤ)) hderiv
    simp [h1] at this
    exact this.symm
  have hd2 : (X - C (1 : ℤ)) ∣ Q1 := Polynomial.dvd_iff_isRoot.mpr hQ1_root
  rcases hd2 with ⟨P, hP⟩
  refine ⟨P, ?_⟩
  rw [hQ1, hP]
  simp [sq, mul_assoc]

private theorem main_proof :
    ∀ m : ℕ, 1 ≤ m → ∃ P : Polynomial ℤ, P.natDegree = 2 * m - 1 ∧
      ∀ n : ℕ, (∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) *
          ∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
        ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 * P.eval (Nat.fib (2 * n + 1) : ℤ) := by
  intro m hm
  obtain ⟨b, hbm, hrepr⟩ := exists_diffPoly_repr m
  let Q : Polynomial ℤ := ∑ t ∈ Finset.range (m + 1), C (b t) * (X ^ (2 * t + 1) - 1)
  have hQ1 : Q.eval 1 = 0 := by
    simp [Q, eval_finsetSum]
  have hQ1' : (Polynomial.derivative Q).eval 1 = 0 := by
    have hder : (Polynomial.derivative Q).eval 1 =
        ∑ t ∈ Finset.range (m + 1), b t * (2 * (t : ℤ) + 1) := by
      simp only [Q, map_sum, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_sub, derivative_one, sub_zero, derivative_X_pow,
        eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [hder]
    have hc1 := congrArg (fun p => p.coeff 1) hrepr
    simp only [coeff_C_mul, coeff_X_pow, finsetSum_coeff, diffPoly_coeff_one] at hc1
    have hne : (1 : ℕ) ≠ 2 * m + 1 := by omega
    simp only [hne, ↓reduceIte, mul_zero] at hc1
    exact hc1.symm
  obtain ⟨P, hQP⟩ := dvd_X_sub_one_sq Q hQ1 hQ1'
  have hQ_coeff_top : Q.coeff (2 * m + 1) = lucasProd m := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
    rw [Finset.sum_eq_single m]
    · simp [hbm]
    · intro t _ hne
      simp [hne.symm]
    · intro hm'
      exact absurd (Finset.mem_range.mpr (by omega)) hm'
  have hQ_coeff_gt : ∀ k, 2 * m + 1 < k → Q.coeff k = 0 := by
    intro k hk
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
    apply Finset.sum_eq_zero
    intro t ht
    have hlt := Finset.mem_range.mp ht
    have hne1 : k ≠ 2 * t + 1 := by omega
    have hne0 : k ≠ 0 := by omega
    simp [hne1, hne0]
  have hQ_deg : Q.natDegree = 2 * m + 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ_coeff_gt
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_coeff_top]
      exact lucasProd_ne_zero m
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hQ_coeff_top
    exact lucasProd_ne_zero m hQ_coeff_top.symm
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQP
    exact hQ_ne hQP
  have hX1_ne : ((X : Polynomial ℤ) - 1) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have := congrArg (fun p => p.eval 0) h0
    simp at this
  have hX1_deg : (((X : Polynomial ℤ) - 1) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, show (X : Polynomial ℤ) - 1 = X - C 1 by simp,
      Polynomial.natDegree_X_sub_C]
  have hP_deg : P.natDegree = 2 * m - 1 := by
    have hmul_deg : Q.natDegree = (((X : Polynomial ℤ) - 1) ^ 2).natDegree + P.natDegree := by
      rw [hQP, Polynomial.natDegree_mul hX1_ne hP_ne]
    rw [hQ_deg, hX1_deg] at hmul_deg
    omega
  refine ⟨P, hP_deg, ?_⟩
  have hQ_eval_fib : ∀ n : ℕ,
      (∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) *
        ∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
      Q.eval (Nat.fib (2 * n + 1) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [hQ1]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : Q.eval (Nat.fib (2 * (n + 1) + 1) : ℤ) - Q.eval (Nat.fib (2 * n + 1) : ℤ) =
          (∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) *
            (Nat.fib (2 * (n + 1)) : ℤ) ^ (2 * m + 1) := by
        have hdiff : Q.eval (Nat.fib (2 * n + 3) : ℤ) - Q.eval (Nat.fib (2 * n + 1) : ℤ) =
            ∑ t ∈ Finset.range (m + 1),
              b t * ((Nat.fib (2 * n + 3) : ℤ) ^ (2 * t + 1) -
                (Nat.fib (2 * n + 1) : ℤ) ^ (2 * t + 1)) := by
          simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
        have hidx1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
        have hidx2 : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx1, hidx2, hdiff]
        have hev := congrArg (Polynomial.eval (Nat.fib (2 * n + 2) : ℤ)) hrepr
        simp only [eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at hev
        rw [← lucasProd, hev]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [diffPoly_eval t (Nat.fib (2 * n + 1) : ℤ) (Nat.fib (2 * n + 3) : ℤ)
          (Nat.fib (2 * n + 2) : ℤ) (fib_odd_diff n) (fib_odd_mul n)]
      linarith
  intro n
  rw [hQ_eval_fib n, hQP]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one]

end OMA.S_oeis_a217475

theorem OMA.solution : type_of% @OMA.S_oeis_a217475.main :=
  OMA.S_oeis_a217475.main_proof
