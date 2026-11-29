import OMAStatements.S_oeis_a290268

/-!
# A290268 via the exact support of the derivative coefficients

`c n i j` is the coefficient of `x^i log(x)^j` in `P_n`. With `m = (n + i)/2 - j` and
`r = (n - i)/2` one has `c n i j = n!/(j! m!) [u^r] (2+u)^j psi(u)^m`, where
`psi(u) = (1+u)^2 log(1+u)/u` (substitute `x -> x + h` in `x^(x^2)` and expand).
The support of `c n` is the box of `(i, j)` with `i <= n`, `n + i` even, `2j <= n + i`,
`i >= 0` when `2j = n + i`, minus the holes `2j = n + 2i + 1` with `4 | n + i`.

Proved here: vanishing outside the box (`vanish_outside`, induction on `n`), the count of
the support (`count`), the generating function (`gf`) and the trigonometric closed form
(`closed`).

* `H1`: `c n i j = 0` at the holes. Strictly easier: a vanishing identity on one line per `n`,
  forced by a symmetry (after `1 + u = e^s` the residue integrand
  `s^m (e^s+1)^j e^((2m+1)s) / (e^s-1)^(r+m+1)` at `r = j + 3m + 1` is even in `s` when `j + m`
  is even), with no counting or closed form.
* `H2`: `c n i j ≠ 0` on the rest of the box. Strictly easier: a pure nonvanishing statement
  for an explicit integer recursion; the target additionally needs the exact zero set, the
  count of the support, the generating function and the closed form.

Tested: both hypotheses hold for every `(n, i, j)` with `n <= 110` (exact rational
arithmetic), and the support count equals the closed form for `n < 200`.
-/

namespace OMA.R_oeis_a290268_R1

open OMA.S_oeis_a290268

/-- Coefficients vanish outside the box (induction on `n`). -/
theorem vanish_outside :
  ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    ¬ (i ≤ n ∧ Even ((n : ℤ) + i) ∧ 2 * (j : ℤ) ≤ n + i ∧ (2 * (j : ℤ) = n + i → 0 ≤ i)) →
      c n i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j h
    simp only [c]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h ⟨by simp, by simp, by simp, fun _ => le_refl _⟩
  | succ n ih =>
    intro i j h
    simp only [Int.even_iff] at h ih
    have h1 : c n (i - 1) j = 0 := ih _ _ (fun ⟨a, b, d, e⟩ =>
      h ⟨by omega, by omega, by omega, fun x => by omega⟩)
    have h3 : c n (i + 1) (j + 1) = 0 := ih _ _ (fun ⟨a, b, d, e⟩ =>
      h ⟨by omega, by omega, by omega, fun x => by omega⟩)
    have h2 : (i + 1) * c n (i + 1) j = 0 := by
      by_cases hi : i = -1
      · subst hi; simp
      · rw [ih _ _ (fun ⟨a, b, d, e⟩ =>
          h ⟨by omega, by omega, by omega, fun x => by omega⟩), mul_zero]
    have h4 : (if j = 0 then 0 else 2 * c n (i - 1) (j - 1)) = 0 := by
      split_ifs with hj
      · rfl
      · rw [ih _ _ (fun ⟨a, b, d, e⟩ =>
          h ⟨by omega, by omega, by omega, fun x => by omega⟩), mul_zero]
    rw [c, h1, h2, h3, h4]
    simp

/-- Coefficients vanish at the holes `2j = n + 2i + 1`, `4 ∣ n + i`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (i : ℤ) (j : ℕ), 2 * (j : ℤ) = n + 2 * i + 1 → 4 ∣ (n : ℤ) + i → c n i j = 0

/-- Coefficients are nonzero everywhere else in the box. -/
def H2 : Prop :=
  ∀ (n : ℕ) (i : ℤ) (j : ℕ), i ≤ n → Even ((n : ℤ) + i) → 2 * (j : ℤ) ≤ n + i →
    (2 * (j : ℤ) = n + i → 0 ≤ i) → ¬ (2 * (j : ℤ) = n + 2 * i + 1 ∧ 4 ∣ (n : ℤ) + i) →
      c n i j ≠ 0

theorem cnt_bij (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter (fun p : ℤ × ℕ =>
      p.1 ≤ n ∧ ((n : ℤ) + p.1) % 2 = 0 ∧ 2 * (p.2 : ℤ) ≤ n + p.1 ∧
      (2 * (p.2 : ℤ) = n + p.1 → 0 ≤ p.1) ∧
      ¬ (2 * (p.2 : ℤ) = n + 2 * p.1 + 1 ∧ 4 ∣ (n : ℤ) + p.1))).card =
    (((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => (x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0))).card := by
  apply Finset.card_nbij' (fun p : ℤ × ℕ => (⟨((p.1 + n) / 2).toNat, p.2⟩ : (_ : ℕ) × ℕ))
    (fun x : (_ : ℕ) × ℕ => (2 * (x.1 : ℤ) - n, x.2))
  · rintro ⟨i, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_sigma] at h ⊢
    omega
  · rintro ⟨t, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_sigma] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Set.mem_setOf_eq] at h
    simp only [Prod.mk.injEq, and_true]
    omega
  · rintro ⟨t, j⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega

theorem cnt_diag (n : ℕ) :
    ((((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => ¬ ((x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0)))).filter
      (fun x : (_ : ℕ) × ℕ => x.2 = x.1)).card = (n + 1) / 2 := by
  rw [← Finset.card_range ((n + 1) / 2)]
  apply Finset.card_nbij' (fun x : (_ : ℕ) × ℕ => x.1) (fun t => (⟨t, t⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨t, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h ⊢
    omega
  · rintro t h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h ⊢
    simp only [true_implies, and_true]
    omega
  · rintro ⟨t, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · intro t _
    rfl

theorem cnt_hole (n : ℕ) :
    ((((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => ¬ ((x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0)))).filter
      (fun x : (_ : ℕ) × ℕ => ¬ x.2 = x.1)).card =
    ((Finset.Ico ((n + 6) / 8) ((n + 1) / 4)).filter (fun _ => n % 2 = 1)).card := by
  apply Finset.card_nbij' (fun x : (_ : ℕ) × ℕ => x.1 / 2)
    (fun u => (⟨2 * u, (8 * u + 1 - n) / 2⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨t, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h ⊢
    omega
  · rintro u h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h ⊢
    omega
  · rintro ⟨t, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico] at h
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · intro u _
    simp only
    omega

theorem cnt_tri (n : ℕ) :
    (((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1))).card * 2 =
      (n + 2) * (n + 1) := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  have h := Finset.sum_range_id_mul_two (n + 2)
  rw [Finset.sum_range_succ'] at h
  simpa using h

/-- The count of the support, as a quasi-polynomial. -/
theorem count (h2 : H1) (h3 : H2) (n : ℕ) :
    16 * (a n : ℤ) = 8 * (n : ℤ) ^ 2 + 15 * n + 14 + ((n : ℤ) + 2) * (-1) ^ n +
      (if n % 8 = 1 then -2 else if n % 8 = 3 then 2 else if n % 8 = 5 then 6
        else if n % 8 = 7 then -6 else 0) := by
  have hS : a n = ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter (fun p : ℤ × ℕ =>
      p.1 ≤ n ∧ ((n : ℤ) + p.1) % 2 = 0 ∧ 2 * (p.2 : ℤ) ≤ n + p.1 ∧
      (2 * (p.2 : ℤ) = n + p.1 → 0 ≤ p.1) ∧
      ¬ (2 * (p.2 : ℤ) = n + 2 * p.1 + 1 ∧ 4 ∣ (n : ℤ) + p.1))).card := by
    unfold a
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · intro hc
      have hb : p.1 ≤ n ∧ Even ((n : ℤ) + p.1) ∧ 2 * (p.2 : ℤ) ≤ n + p.1 ∧
          (2 * (p.2 : ℤ) = n + p.1 → 0 ≤ p.1) := by
        by_contra hn
        exact hc (vanish_outside n p.1 p.2 hn)
      exact ⟨hb.1, Int.even_iff.mp hb.2.1, hb.2.2.1, hb.2.2.2,
        fun hh => hc (h2 n p.1 p.2 hh.1 hh.2)⟩
    · rintro ⟨q1, q2, q3, q4, q5⟩
      exact h3 n p.1 p.2 q1 (Int.even_iff.mpr q2) q3 q4 q5
  rw [hS, cnt_bij]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)))
    (fun x : (_ : ℕ) × ℕ => (x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0))
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := (((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => ¬ ((x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0)))))
    (fun x : (_ : ℕ) × ℕ => x.2 = x.1)
  rw [cnt_diag, cnt_hole, Finset.filter_const] at hsplit2
  have hT := cnt_tri n
  generalize (((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1))).card = T at hsplit hT
  generalize ((((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => (x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0)))).card = N at hsplit ⊢
  generalize ((((Finset.range (n + 1)).sigma fun t => Finset.range (t + 1)).filter
      (fun x : (_ : ℕ) × ℕ => ¬ ((x.2 = x.1 → n ≤ 2 * x.1) ∧
        ¬ (2 * x.2 + n = 4 * x.1 + 1 ∧ x.1 % 2 = 0))))).card = B at hsplit hsplit2
  have hT' : T * 2 = n * n + 3 * n + 2 := by rw [hT]; ring
  have hsq : (n : ℤ) ^ 2 = ((n * n : ℕ) : ℤ) := by push_cast; ring
  rw [hsq]
  generalize n * n = M at hT'
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    have := Nat.even_iff.mp he
    split_ifs at hsplit2 ⊢ <;> simp at hsplit2 <;> omega
  · rw [ho.neg_one_pow]
    have := Nat.odd_iff.mp ho
    split_ifs at hsplit2 ⊢ <;> simp at hsplit2 <;> omega

theorem gf_key (f : ℕ → ℕ) (hf : ∀ n : ℕ, 16 * (f n : ℤ) = 8 * (n : ℤ) ^ 2 + 15 * n + 14 +
      ((n : ℤ) + 2) * (-1) ^ n +
      (if n % 8 = 1 then -2 else if n % 8 = 3 then 2 else if n % 8 = 5 then 6
        else if n % 8 = 7 then -6 else 0)) (m : ℕ) :
    (f (m + 11) : ℤ) - f (m + 10) - f (m + 9) + f (m + 8) - f (m + 3) +
      f (m + 2) + f (m + 1) - f m = 0 := by
  have h0 := hf m
  have h1 := hf (m + 1)
  have h2 := hf (m + 2)
  have h3 := hf (m + 3)
  have h8 := hf (m + 8)
  have h9 := hf (m + 9)
  have h10 := hf (m + 10)
  have h11 := hf (m + 11)
  have hr : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have e1 : (m + 1) % 8 = (m % 8 + 1) % 8 := by omega
  have e2 : (m + 2) % 8 = (m % 8 + 2) % 8 := by omega
  have e3 : (m + 3) % 8 = (m % 8 + 3) % 8 := by omega
  have e8 : (m + 8) % 8 = m % 8 := by omega
  have e9 : (m + 9) % 8 = (m % 8 + 1) % 8 := by omega
  have e10 : (m + 10) % 8 = (m % 8 + 2) % 8 := by omega
  have e11 : (m + 11) % 8 = (m % 8 + 3) % 8 := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e8] at h8
  rw [e9] at h9
  rw [e10] at h10
  rw [e11] at h11
  push_cast at h0 h1 h2 h3 h8 h9 h10 h11
  have hp : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
  have q : 16 * ((f (m + 11) : ℤ) - f (m + 10) - f (m + 9) + f (m + 8) - f (m + 3) +
      f (m + 2) + f (m + 1) - f m) = 0 := by
    interval_cases hm : m % 8 <;> norm_num at h0 h1 h2 h3 h8 h9 h10 h11 <;>
      rcases hp with hp | hp <;> simp only [pow_succ, hp] at h0 h1 h2 h3 h8 h9 h10 h11 <;>
      linear_combination h11 - h10 - h9 + h8 - h3 + h2 + h1 - h0
  omega

theorem gf_val (f : ℕ → ℕ) (hf : ∀ n : ℕ, 16 * (f n : ℤ) = 8 * (n : ℤ) ^ 2 + 15 * n + 14 +
      ((n : ℤ) + 2) * (-1) ^ n +
      (if n % 8 = 1 then -2 else if n % 8 = 3 then 2 else if n % 8 = 5 then 6
        else if n % 8 = 7 then -6 else 0)) (n : ℕ) (hn : n ≤ 10) :
    (f n : ℤ) = [1, 2, 5, 8, 13, 18, 25, 31, 41, 49, 61].getD n 0 := by
  have h := hf n
  interval_cases n <;> norm_num at h ⊢ <;> omega

open PowerSeries in
theorem gf (f : ℕ → ℕ) (hf : ∀ n : ℕ, 16 * (f n : ℤ) = 8 * (n : ℤ) ^ 2 + 15 * n + 14 +
      ((n : ℤ) + 2) * (-1) ^ n +
      (if n % 8 = 1 then -2 else if n % 8 = 3 then 2 else if n % 8 = 5 then 6
        else if n % 8 = 7 then -6 else 0)) :
    (PowerSeries.mk fun n => (f n : ℚ)) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 8)) =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + 2 * X ^ 8 +
        X ^ 9 := by
  have e : ((1 : ℚ⟦X⟧) - X) * (1 - X ^ 2) * (1 - X ^ 8) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 8 + X ^ 9 + X ^ 10 - X ^ 11 := by ring
  have key := gf_key f hf
  have v := gf_val f hf
  have w : ∀ n, n ≤ 10 → (f n : ℚ) = (([1, 2, 5, 8, 13, 18, 25, 31, 41, 49, 61].getD n 0 : ℤ) : ℚ) := by
    intro n hn
    rw [← v n hn]
    norm_cast
  rw [e, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_one, coeff_X, coeff_X_pow, coeff_C]
  rcases lt_or_ge n 11 with hn | hn
  · interval_cases n <;> simp [w] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have k := key m
    simp only [show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega,
      show m + 11 - 3 = m + 8 by omega, show m + 11 - 8 = m + 3 by omega,
      show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega,
      show m + 11 - 11 = m by omega, show m + 11 - 4 = m + 7 by omega,
      show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega]
    simp only [show 1 ≤ m + 11 by omega, show 2 ≤ m + 11 by omega, show 3 ≤ m + 11 by omega,
      show 4 ≤ m + 11 by omega, show 5 ≤ m + 11 by omega, show 6 ≤ m + 11 by omega,
      show 8 ≤ m + 11 by omega, show 9 ≤ m + 11 by omega, show 10 ≤ m + 11 by omega,
      show 11 ≤ m + 11 by omega, if_true, show m + 11 ≠ 0 by omega, show m + 11 ≠ 1 by omega,
      show m + 11 ≠ 7 by omega, show m + 11 ≠ 9 by omega, show m + 9 ≠ 0 by omega,
      show m + 8 ≠ 0 by omega, show m + 7 ≠ 0 by omega, show m + 6 ≠ 0 by omega,
      show m + 5 ≠ 0 by omega, show m + 3 ≠ 0 by omega, if_false]
    have kq : ((f (m + 11) : ℤ) - f (m + 10) - f (m + 9) + f (m + 8) - f (m + 3) +
      f (m + 2) + f (m + 1) - f m : ℚ) = 0 := by exact_mod_cast k
    linear_combination kq

theorem closed (f : ℕ → ℕ) (hf : ∀ n : ℕ, 16 * (f n : ℤ) = 8 * (n : ℤ) ^ 2 + 15 * n + 14 +
      ((n : ℤ) + 2) * (-1) ^ n +
      (if n % 8 = 1 then -2 else if n % 8 = 3 then 2 else if n % 8 = 5 then 6
        else if n % 8 = 7 then -6 else 0)) (n : ℕ) :
    (f n : ℝ) =
      (8 * (n : ℝ) ^ 2 + 15 * n + 14 + ((n : ℝ) + 2) * (-1) ^ n +
        (2 - 4 * Real.sqrt 2 * Real.sin (Real.pi * n / 4)) * Real.sin (Real.pi * n / 2)) / 16 := by
  have h := hf n
  have hs : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hn : (n : ℝ) = 8 * ((n / 8 : ℕ) : ℝ) + ((n % 8 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 8).symm
  have h1 : Real.sin (Real.pi * n / 4) = Real.sin (Real.pi * ((n % 8 : ℕ) : ℝ) / 4) := by
    rw [hn, show Real.pi * (8 * ((n / 8 : ℕ) : ℝ) + ((n % 8 : ℕ) : ℝ)) / 4 =
      Real.pi * ((n % 8 : ℕ) : ℝ) / 4 + ((n / 8 : ℕ) : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ _
  have h2 : Real.sin (Real.pi * n / 2) = Real.sin (Real.pi * ((n % 8 : ℕ) : ℝ) / 2) := by
    rw [hn, show Real.pi * (8 * ((n / 8 : ℕ) : ℝ) + ((n % 8 : ℕ) : ℝ)) / 2 =
      Real.pi * ((n % 8 : ℕ) : ℝ) / 2 + ((2 * (n / 8) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring]
    exact Real.sin_add_nat_mul_two_pi _ _
  rw [h1, h2]
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  clear hn h1 h2 h
  push_cast at hc
  have q2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s4 := Real.sin_pi_div_four
  generalize n % 8 = s at hc hs ⊢
  interval_cases s
  · simp at hc ⊢; linarith
  · have e1 : Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 := by push_cast; ring
    rw [e1, e2, s4, Real.sin_pi_div_two]; simp at hc; nlinarith
  · have e2 : Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi := by push_cast; ring
    rw [e2, Real.sin_pi]; simp at hc; linarith
  · have e1 : Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [e1, e2, Real.sin_pi_sub, s4, Real.sin_add_pi, Real.sin_pi_div_two]; simp at hc; nlinarith
  · have e2 : Real.pi * ((4 : ℕ) : ℝ) / 2 = 2 * Real.pi := by push_cast; ring
    rw [e2, Real.sin_two_pi]; simp at hc; linarith
  · have e1 : Real.pi * ((5 : ℕ) : ℝ) / 4 = Real.pi / 4 + Real.pi := by push_cast; ring
    have e2 : Real.pi * ((5 : ℕ) : ℝ) / 2 = Real.pi / 2 + 2 * Real.pi := by push_cast; ring
    rw [e1, e2, Real.sin_add_pi, s4, Real.sin_add_two_pi, Real.sin_pi_div_two]; simp at hc
    nlinarith
  · have e2 : Real.pi * ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [e2, Real.sin_nat_mul_pi]; simp at hc; linarith
  · have e1 : Real.pi * ((7 : ℕ) : ℝ) / 4 = (Real.pi - Real.pi / 4) + Real.pi := by push_cast; ring
    have e2 : Real.pi * ((7 : ℕ) : ℝ) / 2 = (Real.pi / 2 + Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [e1, e2, Real.sin_add_pi, Real.sin_pi_sub, s4, Real.sin_add_two_pi, Real.sin_add_pi,
      Real.sin_pi_div_two]; simp at hc; nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290268.main := by
  intro h2 h3
  exact ⟨gf a (count h2 h3), closed a (count h2 h3)⟩

end OMA.R_oeis_a290268_R1
