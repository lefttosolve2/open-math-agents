import OMAStatements.S_oeis_a167193
import Mathlib

/-!
* **Binomial transform.** `3 b(k) = 2^k - (-1)^k + 3 [k = 0]`, so by the binomial theorem
  `3 Σ_k (-1)^(n-k) C(n,k) b(k) = (2 - 1)^n - (-1 - 1)^n + 3 (-1)^n`. Dividing by 3 gives `a(n)`.
* **Cosine product.** Let `ζ = exp(2πi/n)`.
  * `Π_{k<n} (X - ζ^k) = X^n - 1`. At `X = -2` this gives `Π_{k<n} (2 + ζ^k) = 2^n - (-1)^n`,
    so `Π_{k=1}^{n-1} (2 + ζ^k) = J(n)`.
  * Pairing `k` with `n - k` gives `(2 + ζ^k)(2 + ζ^(n-k)) = 5 + 4 cos(2πk/n) = 1 + 8 cos²(πk/n)`.
  * When `n` is even, the middle factor is `2 + ζ^(n/2) = 1`.
-/

namespace OMA.P167193

open OMA.S_oeis_a167193 Finset

lemma jac3 : ∀ n, 3 * (jacobsthal n : ℤ) = 2 ^ n - (-1) ^ n
  | 0 => by simp [jacobsthal]
  | 1 => by norm_num [jacobsthal]
  | n + 2 => by
    have h1 := jac3 (n + 1)
    have h0 := jac3 n
    show 3 * ((jacobsthal (n + 1) + 2 * jacobsthal n : ℕ) : ℤ) = _
    push_cast
    linear_combination h1 + 2 * h0

lemma part1 (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (b k : ℤ) = a n := by
  have key : 3 * ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (b k : ℤ) =
      1 - (-2) ^ n + 3 * (-1) ^ n := by
    have e1 := (add_pow (2 : ℤ) (-1) n).symm
    have e2 := (add_pow (-1 : ℤ) (-1) n).symm
    rw [mul_sum]
    have h : ∀ k ∈ range (n + 1), 3 * ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (b k : ℤ)) =
        2 ^ k * (-1) ^ (n - k) * (n.choose k : ℤ) - (-1) ^ k * (-1) ^ (n - k) * (n.choose k : ℤ) +
          (if k = 0 then 3 * (-1) ^ n else 0) := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [b]
      · rw [if_neg hk0.ne', b, if_neg hk0.ne']
        linear_combination ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) * jac3 k
    rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, e1, e2, sum_ite_eq']
    norm_num
  rw [a, ← key, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- The primitive `n`-th root of unity `exp(2πi/n)`. -/
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

lemma prod_X_sub (n : ℕ) (hn : 0 < n) :
    ∏ i ∈ range n, (Polynomial.X - Polynomial.C (zeta n ^ i)) = Polynomial.X ^ n - 1 := by
  have hp : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hinj : Set.InjOn (fun i => zeta n ^ i) (range n : Set ℕ) := fun i hi j hj h =>
    hp.pow_inj (mem_range.mp hi) (mem_range.mp hj) h
  have himg : (range n).image (fun i => zeta n ^ i) = Polynomial.nthRootsFinset n (1 : ℂ) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    · rw [hp.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  rw [Polynomial.X_pow_sub_one_eq_prod hn hp, ← himg, prod_image hinj]

lemma prod_two_add (n : ℕ) (hn : 0 < n) :
    ∏ i ∈ range n, (2 + zeta n ^ i) = 2 ^ n - (-1) ^ n := by
  have h := congrArg (Polynomial.eval (-2 : ℂ)) (prod_X_sub n hn)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one] at h
  have h2 : ∏ i ∈ range n, (-2 - zeta n ^ i) = ∏ i ∈ range n, ((-1) * (2 + zeta n ^ i)) :=
    prod_congr rfl fun i _ => by ring
  rw [h2, prod_mul_distrib, prod_const, card_range, neg_pow (2 : ℂ) n] at h
  have E : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℂ) ^ n * h + (2 ^ n - ∏ i ∈ range n, (2 + zeta n ^ i)) * E

lemma Q_eq (n : ℕ) (hn : 0 < n) :
    3 * ∏ i ∈ range (n - 1), (2 + zeta n ^ (i + 1)) = 2 ^ n - (-1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := prod_two_add (m + 1) hn
  rw [prod_range_succ', pow_zero] at h
  rw [Nat.add_sub_cancel]
  linear_combination h

lemma pair (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (2 + zeta n ^ k) * (2 + zeta n ^ (n - k)) =
      1 + 8 * Complex.cos ((k : ℂ) * (Real.pi : ℂ) / (n : ℂ)) ^ 2 := by
  have hp : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  set y : ℂ := (k : ℂ) * (Real.pi : ℂ) / (n : ℂ) with hy
  have hx : zeta n ^ k = Complex.exp (2 * y * Complex.I) := by
    rw [zeta, ← Complex.exp_nat_mul]
    congr 1
    rw [hy]
    ring
  have hinv : zeta n ^ (n - k) = Complex.exp (-(2 * y * Complex.I)) := by
    have h1 : zeta n ^ (n - k) * zeta n ^ k = 1 := by
      rw [pow_sub_mul_pow _ hk]
      exact hp.pow_eq_one
    rw [hx] at h1
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_left h1
  have he : Complex.exp (2 * y * Complex.I) * Complex.exp (-(2 * y * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have H : 2 * Complex.cos y ^ 2 - 1 =
      (Complex.exp (2 * y * Complex.I) + Complex.exp (-(2 * y * Complex.I))) / 2 := by
    rw [← Complex.cos_two_mul, Complex.cos, neg_mul]
  rw [hx, hinv]
  linear_combination he - 4 * H

lemma Icc_range (g : ℕ → ℂ) : ∀ h : ℕ, ∏ k ∈ Icc 1 h, g k = ∏ i ∈ range h, g (i + 1)
  | 0 => by simp
  | h + 1 => by rw [prod_Icc_succ_top (by omega), Icc_range g h, prod_range_succ]

lemma A_eq (n : ℕ) (hn : 0 < n) :
    ((A152046 n : ℝ) : ℂ) = ∏ i ∈ range (n - 1), (2 + zeta n ^ (i + 1)) := by
  unfold A152046
  push_cast
  rw [prod_congr rfl fun k hk => (pair n k hn (by have := mem_Icc.mp hk; omega)).symm,
    Icc_range, prod_mul_distrib]
  obtain ⟨h, rfl | rfl⟩ : ∃ h, n = 2 * h + 1 ∨ n = 2 * h + 2 := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · exact ⟨k - 1, Or.inr (by omega)⟩
    · exact ⟨k, Or.inl hk⟩
  · have hsecond : ∏ i ∈ range h, (2 + zeta (2 * h + 1) ^ (2 * h + 1 - (i + 1))) =
        ∏ i ∈ range h, (2 + zeta (2 * h + 1) ^ (h + i + 1)) := by
      have := prod_range_reflect (fun i => 2 + zeta (2 * h + 1) ^ (h + i + 1)) h
      rw [← this]
      refine prod_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [show h + (h - 1 - i) + 1 = 2 * h + 1 - (i + 1) by omega]
    rw [show (2 * h + 1 - 1) / 2 = h by omega, show 2 * h + 1 - 1 = h + h by omega,
      prod_range_add, hsecond]
  · have hp : IsPrimitiveRoot (zeta (2 * h + 2)) (2 * h + 2) :=
      Complex.isPrimitiveRoot_exp (2 * h + 2) (by omega)
    have hm : zeta (2 * h + 2) ^ (h + 1) = -1 := by
      have h2 : zeta (2 * h + 2) ^ (h + 1) * zeta (2 * h + 2) ^ (h + 1) = 1 := by
        rw [← pow_add, show h + 1 + (h + 1) = 2 * h + 2 by ring]
        exact hp.pow_eq_one
      exact (mul_self_eq_one_iff.mp h2).resolve_left
        (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hsecond : ∏ i ∈ range h, (2 + zeta (2 * h + 2) ^ (2 * h + 2 - (i + 1))) =
        ∏ i ∈ range h, (2 + zeta (2 * h + 2) ^ (h + (i + 1) + 1)) := by
      have := prod_range_reflect (fun i => 2 + zeta (2 * h + 2) ^ (h + (i + 1) + 1)) h
      rw [← this]
      refine prod_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [show h + (h - 1 - i + 1) + 1 = 2 * h + 2 - (i + 1) by omega]
    rw [show (2 * h + 2 - 1) / 2 = h by omega, show 2 * h + 2 - 1 = h + (h + 1) by omega,
      prod_range_add, prod_range_succ', hsecond, add_zero, hm]
    ring

lemma part2 (n : ℕ) : A152046 n = (b n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A152046, b]
  apply Complex.ofReal_injective
  rw [A_eq n hn]
  have hb : (b n : ℂ) * 3 = 2 ^ n - (-1) ^ n := by
    rw [b, if_neg hn.ne']
    have := congrArg (fun z : ℤ => (z : ℂ)) (jac3 n)
    push_cast at this
    linear_combination this
  have hQ := Q_eq n hn
  push_cast
  linear_combination (1 / 3 : ℂ) * hQ - (1 / 3 : ℂ) * hb

end OMA.P167193

theorem OMA.solution : type_of% @OMA.S_oeis_a167193.main :=
  ⟨OMA.P167193.part1, OMA.P167193.part2⟩
