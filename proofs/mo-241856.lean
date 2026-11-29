import OMAStatements.S_mo_241856
import Mathlib

/-!
Ramanujan's most beautiful identity: an elementary proof.

Elementary route: Ramanujan's manuscript argument in the form of Hirschhorn's proof, carried out
in the formal power series ring `ℂ⟦X⟧`. Inputs: Euler's pentagonal number theorem (Mathlib),
Jacobi's identity for `(X; X)_∞^3` (proved here from a finite Gaussian binomial form by
elementary polynomial algebra), the 5-dissection of `(X; X)_∞`, and the product of `E(w X)` over
the fifth roots of unity `w`. No modular forms and no theta-function analysis; the only analysis is
absolute convergence when the formal identity is evaluated at a complex `q` with `‖q‖ < 1`.

1. Pentagonal 5-dissection: `E = A(X^5) - X E(X^25) + X^2 B(X^5)` for `E = (X; X)_∞` (`pent_dis`).
2. Jacobi: `E^3 = ∑ (-1)^m (2m+1) X^(m(m+1)/2)` (`jacobi`), from homogeneous Rothe for Gaussian
   binomials, the finite triple product, its derivative at `z = 1` and the limit (the `hJ_`
   lemmas); the finite Gaussian binomial form `rothe`, `gb_closed`, `jacobi_finite`, `gb_stable`
   follows from the same lemmas. Its residue 2 part vanishes, which forces `A B = -C^2` for
   `C = E(X^25)` (`rel_AB`).
3. With `A B = -C^2`, `E` times an explicit `N` is `M = A^5 - 11 X^5 C^5 + X^10 B^5`, a series in
   `X^5`, and the residue 4 part of `N` is `5 X^4 C^4`.
4. `∏_{j<5} E(w^j X) * E(X^25) = E(X^5)^6` (`norm_prod`), and that product is `M` (`rescale_E`,
   `norm_alg`). Together: `∑ p(5n+4) X^n * E^6 = 5 E(X^5)^5` in `ℂ⟦X⟧` (`formal_main`).
5. Evaluate at `q` (`ev_mul`, `tsum_five`, `ev_E`, `summable_P`, `eval_identity`) and divide by
   `(q; q)_∞^6 ≠ 0` (`euler_ne_zero`).
-/

namespace OMA.P_mo_241856

open PowerSeries

/-- Euler's function `(X; X)_∞ = ∏ (1 - X^(n+1))`, as Mathlib's pentagonal series. -/
noncomputable abbrev E : ℂ⟦X⟧ := PowerSeries.pentagonalSeries ℂ

/-- The substitution `X ↦ X^5`, an algebra map. -/
noncomputable abbrev ex : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ := PowerSeries.expand 5 (by norm_num)

/-- The 5-dissection component of `f` with residue `r`: `∑ coeff (5n + r) f X^n`. -/
noncomputable def dis (r : ℕ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => PowerSeries.coeff (5 * n + r) f

/-- The partition generating function `∑ p(n) X^n`. -/
noncomputable def P : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)

/-- Jacobi's series `∑ (-1)^m (2m+1) X^(m(m+1)/2)` (at most one `m ≤ n` hits each `n`). -/
noncomputable def J : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
    if m * (m + 1) / 2 = n then (-1 : ℂ) ^ m * (2 * m + 1) else 0

/-- The finite Euler product `(X; X)_n = ∏_{j<n} (1 - X^(j+1))`. -/
noncomputable def qp (n : ℕ) : ℂ⟦X⟧ := ∏ j ∈ Finset.range n, (1 - X ^ (j + 1))

/-- Gaussian binomial coefficients `[m, i]` in `ℂ⟦X⟧`, by the q-Pascal rule
`[m+1, i+1] = [m, i] + X^(i+1) [m, i+1]`, with `[m, 0] = 1` and `[0, i+1] = 0`. -/
noncomputable def gb : ℕ → ℕ → ℂ⟦X⟧
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, i + 1 => gb m i + X ^ (i + 1) * gb m (i + 1)

/-- The partition series inverts Euler's function, `P * E = 1`. Math: `genFun_eq_tprod` with
weight `1` writes `P` as `∏' (1 + ∑' j, X^((i+1)(j+1)))`, `tprod_one_sub_X_pow` writes `E` as
`∏' (1 - X^(i+1))`, and each factor of the product of the two is a geometric series times
`1 - X^(i+1)`, which is `1`. Finished. -/
theorem partition_mul_E : P * E = 1 := by
  open scoped PowerSeries.WithPiTopology in
  have hP : P = Nat.Partition.genFun (fun _ _ => (1 : ℂ)) := by
    ext n
    simp [P, Nat.Partition.coeff_genFun, Finsupp.prod]
  have hE : E = ∏' n : ℕ, (1 - X ^ (n + 1) : ℂ⟦X⟧) :=
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℂ).symm
  have hfac : ∀ i : ℕ, ((1 : ℂ⟦X⟧) + ∑' j : ℕ, (fun _ _ => (1 : ℂ)) (i + 1) (j + 1) •
      (X : ℂ⟦X⟧) ^ ((i + 1) * (j + 1))) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have hc : constantCoeff ((X : ℂ⟦X⟧) ^ (i + 1)) = 0 := by simp
    have hs := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
    have h := PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
    rw [hs.tsum_eq_zero_add] at h
    simpa only [one_smul, pow_zero, ← pow_mul] using h
  rw [hP, hE, Nat.Partition.genFun_eq_tprod]
  rw [← Multipliable.tprod_mul (Nat.Partition.multipliable_genFun (fun _ _ => (1 : ℂ)))
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ)]
  exact (tprod_congr hfac).trans tprod_one

/-- Reading off a component: for `r < 5`, `dis r (∑_{s<5} X^s ex(u s)) = u r`. Math:
`coeff (5n + r) (X^s ex g)` vanishes unless `5 ∣ 5n + r - s`, which for `s, r < 5` happens only
at `s = r` (`coeff_X_pow_mul'`, `coeff_expand_mul`, `coeff_expand_of_not_dvd`). Finished. -/
theorem dis_sum (u : ℕ → ℂ⟦X⟧) {r : ℕ} (hr : r < 5) :
    dis r (∑ s ∈ Finset.range 5, X ^ s * ex (u s)) = u r := by
  ext n
  simp only [dis, coeff_mk, map_sum]
  rw [Finset.sum_eq_single r]
  · rw [coeff_X_pow_mul', if_pos (by omega), show 5 * n + r - r = 5 * n by omega,
      coeff_expand_mul]
  · intro s hs hsr
    rw [coeff_X_pow_mul']
    split_ifs with h
    · apply coeff_expand_of_not_dvd
      simp only [Finset.mem_range] at hs
      omega
    · rfl
  · intro h
    simp only [Finset.mem_range] at h
    omega

/-- Every series is the sum of its five components, `f = ∑_{r<5} X^r ex(dis r f)`. Math: compare
coefficients at `m = 5 (m / 5) + m % 5`, where only the term `r = m % 5` is nonzero. Finished. -/
theorem dissect (f : ℂ⟦X⟧) : f = ∑ r ∈ Finset.range 5, X ^ r * ex (dis r f) := by
  ext m
  rw [map_sum, Finset.sum_eq_single (m % 5)]
  · rw [coeff_X_pow_mul', if_pos (Nat.mod_le _ _), show m - m % 5 = 5 * (m / 5) by omega,
      coeff_expand_mul]
    simp only [dis, coeff_mk]
    rw [Nat.div_add_mod]
  · intro s hs hsm
    simp only [Finset.mem_range] at hs
    rw [coeff_X_pow_mul']
    split_ifs with h
    · apply coeff_expand_of_not_dvd
      omega
    · rfl
  · intro h
    simp only [Finset.mem_range] at h
    omega

/-- Pentagonal numbers read in `ZMod 5`, from `2 pentagonal k = k (3 k - 1)`. -/
theorem hP_zmod (k : ℤ) : 2 * (pentagonal k : ZMod 5) = (k : ZMod 5) * (3 * k - 1) := by
  have h := congrArg (Int.cast : ℤ → ZMod 5) (two_mul_natCast_pentagonal k)
  push_cast at h
  exact h

/-- No pentagonal number is `3` or `4` mod `5` (`k (3 k - 1)` mod `5` is `0, 2, 4`). -/
theorem hP_not34 (k : ℤ) (n : ℕ) : pentagonal k ≠ 5 * n + 3 ∧ pentagonal k ≠ 5 * n + 4 := by
  have h := hP_zmod k
  constructor
  · intro hk
    rw [hk] at h
    push_cast at h
    generalize (k : ZMod 5) = x at h
    generalize (n : ZMod 5) = y at h
    revert x y
    decide
  · intro hk
    rw [hk] at h
    push_cast at h
    generalize (k : ZMod 5) = x at h
    generalize (n : ZMod 5) = y at h
    revert x y
    decide

/-- A pentagonal number that is `1` mod `5` has index `1` mod `5`. -/
theorem hP_res1 {k : ℤ} {n : ℕ} (hk : pentagonal k = 5 * n + 1) : ∃ m : ℤ, k = 5 * m + 1 := by
  have h := hP_zmod k
  rw [hk] at h
  push_cast at h
  have hx : (k : ZMod 5) = ((1 : ℤ) : ZMod 5) := by
    generalize (k : ZMod 5) = x at h
    generalize (n : ZMod 5) = y at h
    revert x y
    decide
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 k 5).mp hx.symm
  exact ⟨m, by push_cast at hm; linarith⟩

/-- `pentagonal (5 m + 1) = 25 pentagonal (-m) + 1`. -/
theorem hP_pent_five (m : ℤ) : pentagonal (5 * m + 1) = 25 * pentagonal (-m) + 1 := by
  have h1 := two_mul_natCast_pentagonal (5 * m + 1)
  have h2 := two_mul_natCast_pentagonal_neg m
  have h3 : 2 * (pentagonal (5 * m + 1) : ℤ) = 2 * (25 * (pentagonal (-m) : ℤ) + 1) := by
    linear_combination h1 - 25 * h2
  omega

/-- The sign, `(-1)^(5m+1) = -(-1)^(-m)`. -/
theorem hP_sign (m : ℤ) : Int.negOnePow (5 * m + 1) = -Int.negOnePow (-m) := by
  rw [Int.negOnePow_succ, Int.negOnePow_neg]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨2 * m, by ring⟩

/-- The pentagonal 5-dissection: `dis 1 E = -ex E`, and `E` has no coefficients at residues `3`
and `4`. Math: `pentagonal k` mod `5` is `0, 1, 0, 2, 2` for `k ≡ 0, 1, 2, 3, 4`, so residues `3, 4`
never occur and residue `1` forces `k = 5m + 1`; then `pentagonal (5m + 1) = 25 pentagonal (-m) + 1`
with sign `(-1)^(5m+1) = -(-1)^(-m)`. With `coeff_pentagonalSeries_pentagonal`,
`coeff_pentagonalSeries_eq_zero`, `pentagonal_injective` and `two_mul_natCast_pentagonal` this
gives `coeff (5n + 1) E = -(if 5 ∣ n then coeff (n / 5) E else 0)`. Finished. -/
theorem pent_dis : dis 1 E = -ex E ∧ dis 3 E = 0 ∧ dis 4 E = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [dis, coeff_mk, map_neg]
    by_cases hn : 5 * n + 1 ∈ Set.range pentagonal
    · obtain ⟨k, hk⟩ := hn
      obtain ⟨m, rfl⟩ := hP_res1 hk
      have hn' : n = 5 * pentagonal (-m) := by
        rw [hP_pent_five] at hk
        omega
      rw [← hk, coeff_pentagonalSeries_pentagonal, hn', coeff_expand_mul,
        coeff_pentagonalSeries_pentagonal, hP_sign]
      push_cast
      rfl
    · rw [coeff_pentagonalSeries_eq_zero ℂ hn, coeff_expand]
      split_ifs with h5
      · obtain ⟨j, rfl⟩ := h5
        rw [Nat.mul_div_cancel_left j (by norm_num), coeff_pentagonalSeries_eq_zero ℂ, neg_zero]
        rintro ⟨k', hk'⟩
        apply hn
        refine ⟨5 * (-k') + 1, ?_⟩
        rw [hP_pent_five, neg_neg, hk']
        ring
      · rw [neg_zero]
  · ext n
    simp only [dis, coeff_mk, map_zero]
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨k, hk⟩
    exact (hP_not34 k n).1 hk
  · ext n
    simp only [dis, coeff_mk, map_zero]
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨k, hk⟩
    exact (hP_not34 k n).2 hk

/-- `hJ_c2 i = i (i - 1) / 2`, by recursion. -/
def hJ_c2 : ℕ → ℕ
  | 0 => 0
  | i + 1 => hJ_c2 i + i

theorem hJ_c2_zero : hJ_c2 0 = 0 := rfl

theorem hJ_c2_succ (i : ℕ) : hJ_c2 (i + 1) = hJ_c2 i + i := rfl

theorem hJ_c2_two_mul (i : ℕ) : 2 * hJ_c2 i + i = i * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [hJ_c2]; linarith

theorem hJ_c2_eq_sum (n : ℕ) : hJ_c2 n = ∑ j ∈ Finset.range n, j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Gaussian binomial coefficients, by the q-Pascal rule. -/
def hJ_gb {S : Type*} [CommRing S] (q : S) : ℕ → ℕ → S
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, i + 1 => hJ_gb q m i + q ^ (i + 1) * hJ_gb q m (i + 1)

theorem hJ_gb_zero_right {S : Type*} [CommRing S] (q : S) (m : ℕ) : hJ_gb q m 0 = 1 := by
  cases m <;> rfl

theorem hJ_gb_succ {S : Type*} [CommRing S] (q : S) (m i : ℕ) :
    hJ_gb q (m + 1) (i + 1) = hJ_gb q m i + q ^ (i + 1) * hJ_gb q m (i + 1) := rfl

theorem hJ_gb_eq_zero {S : Type*} [CommRing S] (q : S) : ∀ m i : ℕ, m < i → hJ_gb q m i = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i + 1, h => by
    rw [hJ_gb_succ, hJ_gb_eq_zero q m i (by omega), hJ_gb_eq_zero q m (i + 1) (by omega)]
    ring

theorem hJ_gb_self {S : Type*} [CommRing S] (q : S) : ∀ m : ℕ, hJ_gb q m m = 1
  | 0 => rfl
  | m + 1 => by rw [hJ_gb_succ, hJ_gb_self q m, hJ_gb_eq_zero q m (m + 1) (by omega)]; ring

theorem hJ_gb_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (q : S) :
    ∀ m i : ℕ, f (hJ_gb q m i) = hJ_gb (f q) m i
  | 0, 0 => map_one f
  | 0, _ + 1 => map_zero f
  | _ + 1, 0 => map_one f
  | m + 1, i + 1 => by
    rw [hJ_gb_succ, hJ_gb_succ, map_add, map_mul, map_pow, hJ_gb_map f q m i,
      hJ_gb_map f q m (i + 1)]

/-- Rothe's q-binomial theorem, homogeneous form. -/
theorem hJ_rothe {S : Type*} [CommRing S] (q : S) (m : ℕ) : ∀ x y : S,
    ∏ j ∈ Finset.range m, (y + x * q ^ j) =
      ∑ i ∈ Finset.range (m + 1), hJ_gb q m i * q ^ hJ_c2 i * x ^ i * y ^ (m - i) := by
  induction m with
  | zero => intro x y; simp [hJ_gb, hJ_c2]
  | succ m ih =>
    intro x y
    rw [Finset.prod_range_succ']
    have hp : ∏ k ∈ Finset.range m, (y + x * q ^ (k + 1)) =
        ∏ k ∈ Finset.range m, (y + x * q * q ^ k) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [hp, ih (x * q) y, Finset.sum_range_succ' _ (m + 1)]
    simp only [hJ_gb_succ, hJ_gb_zero_right, add_mul, Finset.sum_add_distrib, pow_zero,
      mul_one, one_mul, Nat.sub_zero]
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ i ∈ Finset.range (m + 1), hJ_gb q m i * q ^ hJ_c2 i * (x * q) ^ i *
        y ^ (m - i) * x = ∑ i ∈ Finset.range (m + 1), hJ_gb q m i * q ^ hJ_c2 (i + 1) *
        x ^ (i + 1) * y ^ (m + 1 - (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right, mul_pow, hJ_c2, pow_add, pow_succ]
      ring
    have h2 : ∑ i ∈ Finset.range (m + 1), hJ_gb q m i * q ^ hJ_c2 i * (x * q) ^ i *
        y ^ (m - i) * y = ∑ i ∈ Finset.range (m + 1), q ^ (i + 1) * hJ_gb q m (i + 1) *
        q ^ hJ_c2 (i + 1) * x ^ (i + 1) * y ^ (m + 1 - (i + 1)) + y ^ (m + 1) := by
      rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
        hJ_gb_eq_zero q m (m + 1) (by omega)]
      simp only [hJ_gb_zero_right, hJ_c2, pow_zero, mul_one, one_mul, Nat.sub_zero, mul_zero,
        zero_mul, add_zero]
      rw [← pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < m := Finset.mem_range.mp hi
      rw [show m + 1 - (i + 1) = m - (i + 1) + 1 by omega, pow_succ, mul_pow]
      ring
    rw [h1, h2]
    simp only [hJ_c2_zero, pow_zero, one_mul]
    ring

theorem hJ_neg_one_sq {S : Type*} [CommRing S] (m : ℕ) : ((-1 : S) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Splitting the Rothe product into the two halves of the finite triple product. -/
theorem hJ_ftp_prod {S : Type*} [CommRing S] (q z : S) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), (q ^ n * z + (-1) * q ^ j) =
      (-1) ^ n * q ^ (hJ_c2 n + n * n) * ((∏ j ∈ Finset.range n, (z - q ^ j)) *
        ∏ j ∈ Finset.range n, (1 - q ^ (j + 1) * z)) := by
  rw [two_mul, Finset.prod_range_add]
  have h1 : ∏ j ∈ Finset.range n, (q ^ n * z + (-1) * q ^ (n + j)) =
      (q ^ n) ^ n * ∏ j ∈ Finset.range n, (z - q ^ j) := by
    rw [show (q ^ n) ^ n = ∏ _j ∈ Finset.range n, q ^ n by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have h2 : ∏ j ∈ Finset.range n, (q ^ n * z + (-1) * q ^ j) =
      (-1) ^ n * q ^ hJ_c2 n * ∏ j ∈ Finset.range n, (1 - q ^ (j + 1) * z) := by
    rw [← Finset.prod_range_reflect (fun j => q ^ n * z + (-1) * q ^ j) n]
    have h3 : ∀ j ∈ Finset.range n, q ^ n * z + (-1) * q ^ (n - 1 - j) =
        (-1) * q ^ (n - 1 - j) * (1 - q ^ (j + 1) * z) := by
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      rw [show q ^ n = q ^ (n - 1 - j) * q ^ (j + 1) by rw [← pow_add]; congr 1; omega]
      ring
    rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_reflect (fun j => j) n, ← hJ_c2_eq_sum]
  rw [h1, h2, pow_add, ← pow_mul]
  ring

theorem hJ_exp1 (m a : ℕ) :
    hJ_c2 a + (m + a) * ((m + a) + m) = hJ_c2 (m + a) + (m + a) * (m + a) + hJ_c2 (m + 1) := by
  linarith [hJ_c2_two_mul a, hJ_c2_two_mul (m + a), hJ_c2_two_mul (m + 1)]

theorem hJ_exp2 (m a : ℕ) :
    hJ_c2 ((m + 1 + a) + 1 + m) + (m + 1 + a) * a =
      hJ_c2 (m + 1 + a) + (m + 1 + a) * (m + 1 + a) + hJ_c2 (m + 1) := by
  linarith [hJ_c2_two_mul ((m + 1 + a) + 1 + m), hJ_c2_two_mul (m + 1 + a),
    hJ_c2_two_mul (m + 1)]

/-- The Rothe sum, regrouped around its middle term. -/
theorem hJ_ftp_sum {S : Type*} [CommRing S] (q z : S) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), hJ_gb q (2 * n) i * q ^ hJ_c2 i * (-1) ^ i *
        (q ^ n * z) ^ (2 * n - i) =
      (-1) ^ n * q ^ (hJ_c2 n + n * n) *
        (∑ m ∈ Finset.range (n + 1), (-1) ^ m * hJ_gb q (2 * n) (n - m) * q ^ hJ_c2 (m + 1) *
            z ^ (n + m) +
          ∑ m ∈ Finset.range n, (-1) ^ (m + 1) * hJ_gb q (2 * n) (n + 1 + m) *
            q ^ hJ_c2 (m + 1) * z ^ (n - 1 - m)) := by
  rw [show 2 * n + 1 = (n + 1) + n by ring, Finset.sum_range_add,
    ← Finset.sum_range_reflect _ (n + 1)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    obtain ⟨a, rfl⟩ : ∃ a, n = m + a := ⟨n - m, by omega⟩
    rw [show m + a + 1 - 1 - m = a by omega, show 2 * (m + a) - a = (m + a) + m by omega,
      show m + a - m = a by omega]
    have hq : q ^ hJ_c2 a * q ^ ((m + a) * ((m + a) + m)) =
        q ^ (hJ_c2 (m + a) + (m + a) * (m + a)) * q ^ hJ_c2 (m + 1) := by
      rw [← pow_add, ← pow_add, hJ_exp1]
    have hs := hJ_neg_one_sq (S := S) m
    rw [mul_pow, ← pow_mul]
    linear_combination (hJ_gb q (2 * (m + a)) a * (-1) ^ a * z ^ ((m + a) + m)) * hq -
      (hJ_gb q (2 * (m + a)) a * (-1) ^ a * z ^ ((m + a) + m) *
        q ^ (hJ_c2 (m + a) + (m + a) * (m + a)) * q ^ hJ_c2 (m + 1)) * hs
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < n := Finset.mem_range.mp hm
    obtain ⟨a, rfl⟩ : ∃ a, n = m + 1 + a := ⟨n - m - 1, by omega⟩
    rw [show 2 * (m + 1 + a) - (m + 1 + a + 1 + m) = a by omega,
      show m + 1 + a - 1 - m = a by omega]
    have hq : q ^ hJ_c2 ((m + 1 + a) + 1 + m) * q ^ ((m + 1 + a) * a) =
        q ^ (hJ_c2 (m + 1 + a) + (m + 1 + a) * (m + 1 + a)) * q ^ hJ_c2 (m + 1) := by
      rw [← pow_add, ← pow_add, hJ_exp2]
    rw [mul_pow, ← pow_mul]
    linear_combination (hJ_gb q (2 * (m + 1 + a)) (m + 1 + a + 1 + m) *
      (-1) ^ (m + 1 + a + 1 + m) * z ^ a) * hq

/-- The finite triple product, in a domain. -/
theorem hJ_ftp {S : Type*} [CommRing S] [IsDomain S] (q z : S) (hq : q ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range n, (z - q ^ j)) * ∏ j ∈ Finset.range n, (1 - q ^ (j + 1) * z) =
      ∑ m ∈ Finset.range (n + 1), (-1) ^ m * hJ_gb q (2 * n) (n - m) * q ^ hJ_c2 (m + 1) *
          z ^ (n + m) +
        ∑ m ∈ Finset.range n, (-1) ^ (m + 1) * hJ_gb q (2 * n) (n + 1 + m) *
          q ^ hJ_c2 (m + 1) * z ^ (n - 1 - m) := by
  have h := hJ_rothe q (2 * n) (-1) (q ^ n * z)
  rw [hJ_ftp_prod, hJ_ftp_sum] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ hq)) h

/-- `(q;q)_m = ∏_{j<m} (1 - X^(j+1))` in `ℂ⟦X⟧`. -/
noncomputable def hJ_qp (m : ℕ) : ℂ⟦X⟧ := ∏ j ∈ Finset.range m, (1 - X ^ (j + 1))

theorem hJ_deval (a : ℂ⟦X⟧) (k : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ k)) = a * k := by
  rw [Polynomial.derivative_C_mul_X_pow]; simp

theorem hJ_fin_raw (N : ℕ) :
    hJ_qp N * hJ_qp (N + 1) =
      ∑ m ∈ Finset.range (N + 1 + 1), (-1 : ℂ⟦X⟧) ^ m * hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) *
          X ^ hJ_c2 (m + 1) * ((N + 1 + m : ℕ) : ℂ⟦X⟧) +
        ∑ m ∈ Finset.range (N + 1), (-1 : ℂ⟦X⟧) ^ (m + 1) *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) *
          X ^ hJ_c2 (m + 1) * ((N + 1 - 1 - m : ℕ) : ℂ⟦X⟧) ∧
      (0 : ℂ⟦X⟧) = ∑ m ∈ Finset.range (N + 1 + 1), (-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) * X ^ hJ_c2 (m + 1) +
        ∑ m ∈ Finset.range (N + 1), (-1 : ℂ⟦X⟧) ^ (m + 1) *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1) := by
  have hq : (Polynomial.C (X : ℂ⟦X⟧)) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]; exact PowerSeries.X_ne_zero
  have h := hJ_ftp (Polynomial.C (X : ℂ⟦X⟧)) Polynomial.X hq (N + 1)
  have hc : ∀ (k i : ℕ), hJ_gb (Polynomial.C (X : ℂ⟦X⟧)) k i = Polynomial.C (hJ_gb X k i) :=
    fun k i => (hJ_gb_map Polynomial.C X k i).symm
  have ht : ∀ (s : ℕ) (g : ℂ⟦X⟧) (e k : ℕ), (-1 : Polynomial ℂ⟦X⟧) ^ s * Polynomial.C g *
      Polynomial.C X ^ e * Polynomial.X ^ k =
        Polynomial.C ((-1) ^ s * g * X ^ e) * Polynomial.X ^ k := by
    intro s g e k; simp only [map_mul, map_pow, map_neg, map_one]
  simp only [hc, ht] at h
  rw [Finset.prod_range_succ'] at h
  constructor
  · have hd := congrArg (fun p => Polynomial.eval 1 (Polynomial.derivative p)) h
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_add,
      Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, pow_zero, sub_self, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
      Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_C, sub_zero,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, one_pow] at hd
    rw [hJ_qp, hJ_qp, hd]
  · have he := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, pow_zero, sub_self, mul_zero, zero_mul, mul_one,
      Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_C,
      one_pow] at he
    exact he

theorem hJ_fin (N : ℕ) :
    hJ_qp N * hJ_qp (N + 1) =
      ∑ m ∈ Finset.range (N + 1 + 1), (m : ℂ⟦X⟧) * ((-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) * X ^ hJ_c2 (m + 1)) +
        ∑ m ∈ Finset.range (N + 1), ((m : ℂ⟦X⟧) + 1) * ((-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1)) := by
  obtain ⟨hd, he⟩ := hJ_fin_raw N
  rw [hd]
  have e1 : ∑ m ∈ Finset.range (N + 1 + 1), (-1 : ℂ⟦X⟧) ^ m *
      hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) * X ^ hJ_c2 (m + 1) *
        ((N + 1 + m : ℕ) : ℂ⟦X⟧) =
      ∑ m ∈ Finset.range (N + 1 + 1), (m : ℂ⟦X⟧) * ((-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) * X ^ hJ_c2 (m + 1)) +
        ((N : ℂ⟦X⟧) + 1) * ∑ m ∈ Finset.range (N + 1 + 1), (-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) * X ^ hJ_c2 (m + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  have e2 : ∑ m ∈ Finset.range (N + 1), (-1 : ℂ⟦X⟧) ^ (m + 1) *
      hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1) *
        ((N + 1 - 1 - m : ℕ) : ℂ⟦X⟧) =
      ∑ m ∈ Finset.range (N + 1), ((m : ℂ⟦X⟧) + 1) * ((-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1)) +
        ((N : ℂ⟦X⟧) + 1) * ∑ m ∈ Finset.range (N + 1), (-1 : ℂ⟦X⟧) ^ (m + 1) *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < N + 1 := Finset.mem_range.mp hm
    rw [show N + 1 - 1 - m = N - m by omega, Nat.cast_sub (by omega)]
    ring
  rw [e1, e2]
  linear_combination (-((N : ℂ⟦X⟧) + 1)) * he

theorem hJ_qp_succ (m : ℕ) : hJ_qp (m + 1) = hJ_qp m * (1 - X ^ (m + 1)) := by
  rw [hJ_qp, hJ_qp, Finset.prod_range_succ]

theorem hJ_qp_zero : hJ_qp 0 = 1 := by
  rw [hJ_qp, Finset.prod_range_zero]

/-- `[i + j, i] (q;q)_i (q;q)_j = (q;q)_(i+j)`. -/
theorem hJ_gb_mul (i : ℕ) :
    ∀ j : ℕ, hJ_gb (X : ℂ⟦X⟧) (i + j) i * hJ_qp i * hJ_qp j = hJ_qp (i + j) := by
  induction i with
  | zero => intro j; rw [Nat.zero_add, hJ_gb_zero_right, hJ_qp_zero]; ring
  | succ i ih =>
    intro j
    induction j with
    | zero => rw [Nat.add_zero, hJ_gb_self, hJ_qp_zero]; ring
    | succ j ihj =>
      have h1 := ih (j + 1)
      rw [show i + (j + 1) = i + 1 + j by ring] at h1
      have hi := hJ_qp_succ i
      have hj := hJ_qp_succ j
      rw [show i + 1 + (j + 1) = (i + 1 + j) + 1 by ring, hJ_gb_succ, hJ_qp_succ (i + 1 + j)]
      linear_combination (1 - X ^ (i + 1)) * h1 + X ^ (i + 1) * (1 - X ^ (j + 1)) * ihj +
        (hJ_gb (X : ℂ⟦X⟧) (i + 1 + j) i * hJ_qp (j + 1)) * hi +
        (X ^ (i + 1) * hJ_gb (X : ℂ⟦X⟧) (i + 1 + j) (i + 1) * hJ_qp (i + 1)) * hj

theorem hJ_qp_coeff (m d : ℕ) (hd : d ≤ m) :
    ∀ K, m ≤ K → coeff d (hJ_qp K) = coeff d (hJ_qp m) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hmK ih =>
    rw [hJ_qp_succ, mul_sub, mul_one, map_sub, ih, mul_comm, coeff_X_pow_mul',
      if_neg (by omega), sub_zero]

theorem hJ_E_coeff (m d : ℕ) (hd : d ≤ m) : coeff d E = coeff d (hJ_qp m) := by
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℂ d)
  have hsub : s0 ≤ Finset.range (max m (s0.sup id + 1)) := by
    intro x hx
    rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hx
    simp only [id] at this
    omega
  rw [← hs0 _ hsub]
  exact hJ_qp_coeff m d hd _ (le_max_left _ _)

theorem hJ_E_dvd (m : ℕ) : (X : ℂ⟦X⟧) ^ (m + 1) ∣ E - hJ_qp m := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, hJ_E_coeff m d (by omega), sub_self]

theorem hJ_gb_cong (i j L : ℕ) (hi : L ≤ i) (hj : L ≤ j) :
    (X : ℂ⟦X⟧) ^ (L + 1) ∣ E * hJ_gb (X : ℂ⟦X⟧) (i + j) i - 1 := by
  have h1 := (pow_dvd_pow (X : ℂ⟦X⟧) (by omega : L + 1 ≤ i + 1)).trans (hJ_E_dvd i)
  have h2 := (pow_dvd_pow (X : ℂ⟦X⟧) (by omega : L + 1 ≤ j + 1)).trans (hJ_E_dvd j)
  have h3 := (pow_dvd_pow (X : ℂ⟦X⟧) (by omega : L + 1 ≤ i + j + 1)).trans (hJ_E_dvd (i + j))
  have hm := hJ_gb_mul i j
  have key : E * (E * hJ_gb (X : ℂ⟦X⟧) (i + j) i - 1) =
      (E - hJ_qp i) * (E * hJ_gb (X : ℂ⟦X⟧) (i + j) i) +
        (E - hJ_qp j) * (hJ_qp i * hJ_gb (X : ℂ⟦X⟧) (i + j) i) - (E - hJ_qp (i + j)) := by
    linear_combination hm
  have hd : (X : ℂ⟦X⟧) ^ (L + 1) ∣ E * (E * hJ_gb (X : ℂ⟦X⟧) (i + j) i - 1) := by
    rw [key]
    exact dvd_sub (dvd_add (h1.mul_right _) (h2.mul_right _)) h3
  have hP : E * hJ_gb (X : ℂ⟦X⟧) (i + j) i - 1 =
      P * (E * (E * hJ_gb (X : ℂ⟦X⟧) (i + j) i - 1)) := by
    rw [← mul_assoc, partition_mul_E, one_mul]
  rw [hP]
  exact hd.mul_left _

theorem hJ_c2_ge (m : ℕ) : m ≤ hJ_c2 (m + 1) := by
  rw [hJ_c2_succ]; omega

theorem hJ_c2_succ_eq (m : ℕ) : hJ_c2 (m + 1) = m * (m + 1) / 2 := by
  have h := hJ_c2_two_mul (m + 1)
  have h2 : m * (m + 1) = 2 * hJ_c2 (m + 1) := by nlinarith
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The truncation `J'` of Jacobi's series that the finite identity produces. -/
theorem hJ_coeff (N : ℕ) : coeff N (E ^ 3) = coeff N J := by
  have hfin := hJ_fin N
  have h1 : (X : ℂ⟦X⟧) ^ (N + 1) ∣ E ^ 3 - E * (hJ_qp N * hJ_qp (N + 1)) := by
    have hA := hJ_E_dvd N
    have hB := (pow_dvd_pow (X : ℂ⟦X⟧) (Nat.le_succ (N + 1))).trans (hJ_E_dvd (N + 1))
    have : E ^ 3 - E * (hJ_qp N * hJ_qp (N + 1)) =
        (E - hJ_qp N) * (E * E) + (E - hJ_qp (N + 1)) * (E * hJ_qp N) := by ring
    rw [this]
    exact dvd_add (hA.mul_right _) (hB.mul_right _)
  have h2 : (X : ℂ⟦X⟧) ^ (N + 1) ∣ E * (hJ_qp N * hJ_qp (N + 1)) -
      (∑ m ∈ Finset.range (N + 1 + 1), C ((m : ℂ) * (-1) ^ m) * X ^ hJ_c2 (m + 1) +
        ∑ m ∈ Finset.range (N + 1), C (((m : ℂ) + 1) * (-1) ^ m) * X ^ hJ_c2 (m + 1)) := by
    rw [hfin, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine dvd_add (Finset.dvd_sum fun m hm => ?_) (Finset.dvd_sum fun m hm => ?_)
    · have hm' : m < N + 1 + 1 := Finset.mem_range.mp hm
      have hg := hJ_gb_cong (N + 1 - m) (N + 1 + m) (N + 1 - m) le_rfl (by omega)
      rw [show N + 1 - m + (N + 1 + m) = 2 * (N + 1) by omega] at hg
      have hX : (X : ℂ⟦X⟧) ^ (N + 1) ∣ X ^ hJ_c2 (m + 1) * X ^ (N + 1 - m + 1) := by
        rw [← pow_add]
        exact pow_dvd_pow _ (by have := hJ_c2_ge m; omega)
      have hdv := hX.trans (mul_dvd_mul_left (X ^ hJ_c2 (m + 1) : ℂ⟦X⟧) hg)
      have : E * ((m : ℂ⟦X⟧) * ((-1 : ℂ⟦X⟧) ^ m * hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) *
          X ^ hJ_c2 (m + 1))) - C ((m : ℂ) * (-1) ^ m) * X ^ hJ_c2 (m + 1) =
          ((m : ℂ⟦X⟧) * (-1 : ℂ⟦X⟧) ^ m) * (X ^ hJ_c2 (m + 1) *
            (E * hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 - m) - 1)) := by
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
        ring
      rw [this]
      exact hdv.mul_left _
    · have hm' : m < N + 1 := Finset.mem_range.mp hm
      have hg := hJ_gb_cong (N + 1 + 1 + m) (N - m) (N - m) (by omega) le_rfl
      rw [show N + 1 + 1 + m + (N - m) = 2 * (N + 1) by omega] at hg
      have hX : (X : ℂ⟦X⟧) ^ (N + 1) ∣ X ^ hJ_c2 (m + 1) * X ^ (N - m + 1) := by
        rw [← pow_add]
        exact pow_dvd_pow _ (by have := hJ_c2_ge m; omega)
      have hdv := hX.trans (mul_dvd_mul_left (X ^ hJ_c2 (m + 1) : ℂ⟦X⟧) hg)
      have : E * (((m : ℂ⟦X⟧) + 1) * ((-1 : ℂ⟦X⟧) ^ m *
          hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) * X ^ hJ_c2 (m + 1))) -
          C (((m : ℂ) + 1) * (-1) ^ m) * X ^ hJ_c2 (m + 1) =
          (((m : ℂ⟦X⟧) + 1) * (-1 : ℂ⟦X⟧) ^ m) * (X ^ hJ_c2 (m + 1) *
            (E * hJ_gb (X : ℂ⟦X⟧) (2 * (N + 1)) (N + 1 + 1 + m) - 1)) := by
        simp only [map_mul, map_add, map_natCast, map_pow, map_neg, map_one]
        ring
      rw [this]
      exact hdv.mul_left _
  have c1 := (X_pow_dvd_iff.mp h1) N (Nat.lt_succ_self N)
  have c2 := (X_pow_dvd_iff.mp h2) N (Nat.lt_succ_self N)
  rw [map_sub, sub_eq_zero] at c1 c2
  rw [c1, c2, map_add, map_sum, map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_range_succ, if_neg (by have := hJ_c2_ge (N + 1); omega), add_zero,
    ← Finset.sum_add_distrib]
  simp only [J, coeff_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hJ_c2_succ_eq]
  by_cases h : m * (m + 1) / 2 = N
  · rw [if_pos h.symm, if_pos h.symm, if_pos h]
    ring
  · rw [if_neg (Ne.symm h), if_neg (Ne.symm h), if_neg h, add_zero]

theorem hJ_gb_eq_gb : ∀ m i : ℕ, hJ_gb (X : ℂ⟦X⟧) m i = gb m i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => by
    rw [hJ_gb_succ, hJ_gb_eq_gb m i, hJ_gb_eq_gb m (i + 1)]
    rfl

theorem hJ_c2_eq_div (k : ℕ) : hJ_c2 k = k * (k - 1) / 2 := by
  cases k with
  | zero => rfl
  | succ k => rw [hJ_c2_succ_eq, Nat.add_sub_cancel, mul_comm]

theorem hJ_qp_ne_zero (k : ℕ) : hJ_qp k ≠ 0 := by
  intro h
  have h0 := congrArg constantCoeff h
  simp [hJ_qp, map_prod] at h0

/-- Symmetry of the Gaussian binomials, from `hJ_gb_mul` in the domain `ℂ⟦X⟧`. -/
theorem hJ_gb_symm (i j : ℕ) :
    hJ_gb (X : ℂ⟦X⟧) (i + j) i = hJ_gb (X : ℂ⟦X⟧) (i + j) j := by
  have h1 := hJ_gb_mul i j
  have h2 := hJ_gb_mul j i
  rw [add_comm j i] at h2
  have hne : hJ_qp i * hJ_qp j ≠ 0 := mul_ne_zero (hJ_qp_ne_zero i) (hJ_qp_ne_zero j)
  apply mul_right_cancel₀ hne
  linear_combination h1 - h2

/-- The Rothe product with `y = q^a z`, `x = -1`, split at `j = a` (general lengths). -/
theorem hJ_gftp_prod {S : Type*} [CommRing S] (q z : S) (a b : ℕ) :
    ∏ j ∈ Finset.range (a + b), (q ^ a * z + (-1) * q ^ j) =
      (-1) ^ a * q ^ (hJ_c2 a + a * b) * ((∏ j ∈ Finset.range b, (z - q ^ j)) *
        ∏ j ∈ Finset.range a, (1 - q ^ (j + 1) * z)) := by
  rw [Finset.prod_range_add]
  have h1 : ∏ j ∈ Finset.range b, (q ^ a * z + (-1) * q ^ (a + j)) =
      (q ^ a) ^ b * ∏ j ∈ Finset.range b, (z - q ^ j) := by
    rw [show (q ^ a) ^ b = ∏ _j ∈ Finset.range b, q ^ a by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have h2 : ∏ j ∈ Finset.range a, (q ^ a * z + (-1) * q ^ j) =
      (-1) ^ a * q ^ hJ_c2 a * ∏ j ∈ Finset.range a, (1 - q ^ (j + 1) * z) := by
    rw [← Finset.prod_range_reflect (fun j => q ^ a * z + (-1) * q ^ j) a]
    have h3 : ∀ j ∈ Finset.range a, q ^ a * z + (-1) * q ^ (a - 1 - j) =
        (-1) * q ^ (a - 1 - j) * (1 - q ^ (j + 1) * z) := by
      intro j hj
      have hj' : j < a := Finset.mem_range.mp hj
      rw [show q ^ a = q ^ (a - 1 - j) * q ^ (j + 1) by rw [← pow_add]; congr 1; omega]
      ring
    rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_reflect (fun j => j) a, ← hJ_c2_eq_sum]
  rw [h1, h2, pow_add, ← pow_mul]
  ring

theorem hJ_gexp1 (k t b : ℕ) :
    hJ_c2 t + (k + t) * (b + k) = hJ_c2 (k + t) + (k + t) * b + hJ_c2 (k + 1) := by
  linarith [hJ_c2_two_mul t, hJ_c2_two_mul (k + t), hJ_c2_two_mul (k + 1)]

theorem hJ_gexp2 (a k t : ℕ) :
    hJ_c2 (a + 1 + k) + a * t = hJ_c2 a + a * (k + 1 + t) + hJ_c2 (k + 1) := by
  linarith [hJ_c2_two_mul (a + 1 + k), hJ_c2_two_mul a, hJ_c2_two_mul (k + 1)]

/-- The Rothe sum of length `a + b`, regrouped around `i = a`. -/
theorem hJ_gftp_sum {S : Type*} [CommRing S] (q z : S) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b + 1), hJ_gb q (a + b) i * q ^ hJ_c2 i * (-1) ^ i *
        (q ^ a * z) ^ (a + b - i) =
      (-1) ^ a * q ^ (hJ_c2 a + a * b) *
        (∑ k ∈ Finset.range (a + 1), (-1) ^ k * hJ_gb q (a + b) (a - k) * q ^ hJ_c2 (k + 1) *
            z ^ (b + k) +
          ∑ k ∈ Finset.range b, (-1) ^ (k + 1) * hJ_gb q (a + b) (a + 1 + k) *
            q ^ hJ_c2 (k + 1) * z ^ (b - 1 - k)) := by
  rw [show a + b + 1 = (a + 1) + b by ring, Finset.sum_range_add,
    ← Finset.sum_range_reflect _ (a + 1)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨t, rfl⟩ : ∃ t, a = k + t := ⟨a - k, by omega⟩
    rw [show k + t + 1 - 1 - k = t by omega, show k + t + b - t = b + k by omega,
      show k + t - k = t by omega]
    have hq : q ^ hJ_c2 t * q ^ ((k + t) * (b + k)) =
        q ^ (hJ_c2 (k + t) + (k + t) * b) * q ^ hJ_c2 (k + 1) := by
      rw [← pow_add, ← pow_add, hJ_gexp1]
    have hs := hJ_neg_one_sq (S := S) k
    rw [mul_pow, ← pow_mul]
    linear_combination (hJ_gb q (k + t + b) t * (-1) ^ t * z ^ (b + k)) * hq -
      (hJ_gb q (k + t + b) t * (-1) ^ t * z ^ (b + k) *
        q ^ (hJ_c2 (k + t) + (k + t) * b) * q ^ hJ_c2 (k + 1)) * hs
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < b := Finset.mem_range.mp hk
    obtain ⟨t, rfl⟩ : ∃ t, b = k + 1 + t := ⟨b - k - 1, by omega⟩
    rw [show a + (k + 1 + t) - (a + 1 + k) = t by omega, show k + 1 + t - 1 - k = t by omega]
    have hq : q ^ hJ_c2 (a + 1 + k) * q ^ (a * t) =
        q ^ (hJ_c2 a + a * (k + 1 + t)) * q ^ hJ_c2 (k + 1) := by
      rw [← pow_add, ← pow_add, hJ_gexp2]
    rw [mul_pow, ← pow_mul]
    linear_combination (hJ_gb q (a + (k + 1 + t)) (a + 1 + k) * (-1) ^ (a + 1 + k) * z ^ t) * hq

/-- The finite triple product of lengths `b` and `a`, in a domain. -/
theorem hJ_gftp {S : Type*} [CommRing S] [IsDomain S] (q z : S) (hq : q ≠ 0) (a b : ℕ) :
    (∏ j ∈ Finset.range b, (z - q ^ j)) * ∏ j ∈ Finset.range a, (1 - q ^ (j + 1) * z) =
      ∑ k ∈ Finset.range (a + 1), (-1) ^ k * hJ_gb q (a + b) (a - k) * q ^ hJ_c2 (k + 1) *
          z ^ (b + k) +
        ∑ k ∈ Finset.range b, (-1) ^ (k + 1) * hJ_gb q (a + b) (a + 1 + k) *
          q ^ hJ_c2 (k + 1) * z ^ (b - 1 - k) := by
  have h := hJ_rothe q (a + b) (-1) (q ^ a * z)
  rw [hJ_gftp_prod, hJ_gftp_sum] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ hq)) h

/-- The odd finite triple product, differentiated at `z = 1`. -/
theorem hJ_fin2_raw (n : ℕ) :
    hJ_qp n * hJ_qp n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ⟦X⟧) ^ k * hJ_gb (X : ℂ⟦X⟧) (n + (n + 1)) (n - k) *
          X ^ hJ_c2 (k + 1) * ((n + 1 + k : ℕ) : ℂ⟦X⟧) +
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ⟦X⟧) ^ (k + 1) *
          hJ_gb (X : ℂ⟦X⟧) (n + (n + 1)) (n + 1 + k) *
          X ^ hJ_c2 (k + 1) * ((n + 1 - 1 - k : ℕ) : ℂ⟦X⟧) := by
  have hq : (Polynomial.C (X : ℂ⟦X⟧)) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]; exact PowerSeries.X_ne_zero
  have h := hJ_gftp (Polynomial.C (X : ℂ⟦X⟧)) Polynomial.X hq n (n + 1)
  have hc : ∀ (k i : ℕ), hJ_gb (Polynomial.C (X : ℂ⟦X⟧)) k i = Polynomial.C (hJ_gb X k i) :=
    fun k i => (hJ_gb_map Polynomial.C X k i).symm
  have ht : ∀ (s : ℕ) (g : ℂ⟦X⟧) (e k : ℕ), (-1 : Polynomial ℂ⟦X⟧) ^ s * Polynomial.C g *
      Polynomial.C X ^ e * Polynomial.X ^ k =
        Polynomial.C ((-1) ^ s * g * X ^ e) * Polynomial.X ^ k := by
    intro s g e k; simp only [map_mul, map_pow, map_neg, map_one]
  simp only [hc, ht] at h
  rw [Finset.prod_range_succ'] at h
  have hd := congrArg (fun p => Polynomial.eval 1 (Polynomial.derivative p)) h
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, pow_zero,
    sub_self, mul_zero, zero_mul, add_zero, zero_add, mul_one, Polynomial.derivative_sum,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_C,
    sub_zero, Polynomial.derivative_C, Polynomial.derivative_X_pow, one_pow] at hd
  rw [hJ_qp, hd]

/-- The odd finite Jacobi identity in the hJ notation. -/
theorem hJ_jf (n : ℕ) :
    hJ_qp n * hJ_qp n = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℂ⟦X⟧) ^ k * (2 * (k : ℂ⟦X⟧) + 1)) * X ^ hJ_c2 (k + 1) *
        hJ_gb (X : ℂ⟦X⟧) (n + (n + 1)) (n - k) := by
  rw [hJ_fin2_raw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs := hJ_gb_symm (n - k) (n + 1 + k)
  rw [show n - k + (n + 1 + k) = n + (n + 1) by omega] at hs
  rw [← hs, show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hk']
  push_cast
  ring

/-- Homogeneous Rothe (q-binomial) theorem, valid for every `y` in `ℂ⟦X⟧[z]`:
`∏_{j<m} (y - X^(j+s)) = ∑_{i≤m} (-1)^(m-i) [m, m-i] X^((m-i) s + (m-i)(m-i-1)/2) y^i`
(checked exactly for `m ≤ 9`, `s ≤ 3`). Math: induction on `m` generalizing `s`: peel the factor
`y - X^s` off the front, use the hypothesis at `s + 1`, and match the coefficient of `y^i` with
the defining rule of `gb` at `[m+1, m+1-i]`; the two exponent identities are `omega`/`ring` facts.
Finished. -/
theorem rothe (m s : ℕ) (y : Polynomial (ℂ⟦X⟧)) :
    ∏ j ∈ Finset.range m, (y - Polynomial.C (X ^ (j + s))) =
      ∑ i ∈ Finset.range (m + 1), Polynomial.C ((-1) ^ (m - i) * gb m (m - i) *
        X ^ ((m - i) * s + (m - i) * (m - i - 1) / 2)) * y ^ i := by
  have h := hJ_rothe (Polynomial.C (X : ℂ⟦X⟧)) m (-(Polynomial.C (X ^ s))) y
  have hl : ∏ j ∈ Finset.range m, (y - Polynomial.C (X ^ (j + s))) =
      ∏ j ∈ Finset.range m, (y + -(Polynomial.C (X ^ s)) * Polynomial.C X ^ j) :=
    Finset.prod_congr rfl fun j _ => by simp only [map_pow]; ring
  rw [hl, h, ← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega, ← hJ_gb_eq_gb,
    ← hJ_gb_map Polynomial.C X, ← hJ_c2_eq_div]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- Closed form of the Gaussian binomials: `[m, i] (X;X)_i (X;X)_(m-i) = (X;X)_m` for `i ≤ m`.
Math: induction on `m`; expand `[m+1, i+1] = [m, i] + X^(i+1) [m, i+1]`, use both hypotheses and
`(1 - X^(i+1)) + X^(i+1) (1 - X^(m-i)) = 1 - X^(m+1)`; the case `i = m` uses `gb m (m+1) = 0`
(a separate induction: `gb` vanishes above the diagonal). Symmetry `[m, i] = [m, m-i]` follows by
cancelling the nonzero `qp` factors in the domain `ℂ⟦X⟧`. Finished. -/
theorem gb_closed {m i : ℕ} (h : i ≤ m) : gb m i * qp i * qp (m - i) = qp m := by
  have h1 := hJ_gb_mul i (m - i)
  rw [show i + (m - i) = m by omega, hJ_gb_eq_gb] at h1
  exact h1

/-- Finite Jacobi identity (checked exactly for `n ≤ 12`):
`(X;X)_n^2 = ∑_{k≤n} (-1)^k (2k+1) X^(k(k+1)/2) [2n+1, n-k]`. Math: `rothe` with `m = 2n+1`,
`s = 0`, `y = C (X^n) * z` turns the left side of Rothe into
`(-1)^n X^(n(3n+1)/2) (z - 1) ∏_{t=1}^{n} (1 - X^t z) (z - X^t)`. On the right, the terms
`i = n+1+k` and `i = n-k` carry the same power `X^(n(3n+1)/2 + k(k+1)/2)`, opposite signs and equal
binomials (symmetry from `gb_closed`), so each pair is `(z - 1)` times a polynomial worth `2k+1`
at `z = 1`. Cancel `z - 1` (`ℂ⟦X⟧[z]` is a domain), evaluate at `z = 1` and cancel
`(-1)^n X^(n(3n+1)/2)`. Finished. -/
theorem jacobi_finite (n : ℕ) :
    qp n ^ 2 = ∑ k ∈ Finset.range (n + 1),
      C ((-1 : ℂ) ^ k * (2 * k + 1)) * X ^ (k * (k + 1) / 2) * gb (2 * n + 1) (n - k) := by
  have h := hJ_jf n
  rw [show n + (n + 1) = 2 * n + 1 by ring] at h
  rw [pow_two]
  change hJ_qp n * hJ_qp n = _
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hJ_c2_succ_eq, hJ_gb_eq_gb]
  simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]

/-- Gaussian binomials approximate the partition series: if `i ≤ m`, `d ≤ i` and `d ≤ m - i`, then
`coeff d [m, i] = p(d)`. Math: by `gb_closed`, `[m, i] qp i qp (m-i) = qp m`, and `qp k` agrees with
`E` in degrees `≤ k` (`coeff_prod_one_sub_X_pow_eventually_eq`, or `E = qp k * ∏_{j ≥ k}`), so modulo
`X^(d+1)` this says `[m, i] E^2 = E`; multiply by `P^2` and use `partition_mul_E` (work with
`trunc (d + 1)` or `X_pow_dvd_iff`). Finished. -/
theorem gb_stable {m i d : ℕ} (him : i ≤ m) (hdi : d ≤ i) (hdm : d ≤ m - i) :
    coeff d (gb m i) = coeff d P := by
  have hg := hJ_gb_cong i (m - i) d hdi hdm
  rw [show i + (m - i) = m by omega, hJ_gb_eq_gb] at hg
  have h2 : (X : ℂ⟦X⟧) ^ (d + 1) ∣ gb m i - P := by
    have h3 : gb m i - P = P * (E * gb m i - 1) := by
      rw [mul_sub, ← mul_assoc, partition_mul_E, one_mul, mul_one]
    rw [h3]
    exact hg.mul_left _
  have h4 := (X_pow_dvd_iff.mp h2) d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h4

/-- Jacobi's identity `(X; X)_∞^3 = ∑ (-1)^m (2m+1) X^(m(m+1)/2)` in `ℂ⟦X⟧`. Math (the finite
Gaussian binomial route): homogeneous Rothe for `hJ_gb` (`hJ_rothe`); the finite triple product
`∏_{j<n} (z - X^j) (1 - X^(j+1) z)` in `ℂ⟦X⟧[z]` (`hJ_ftp`, after cancelling
`(-1)^n X^(n(n-1)/2 + n^2)` in the domain); its derivative at `z = 1` gives
`(X;X)_N (X;X)_(N+1) = ∑ m (-1)^m [2N+2, N+1-m] X^(m(m+1)/2) + ∑ (m+1) (-1)^m [2N+2, N+2+m] X^(m(m+1)/2)`
(`hJ_fin`); and `E [i+j, i] ≡ 1` modulo `X^(min(i,j)+1)` (`hJ_gb_cong`), so the coefficient `N` of
`E^3` is that of `J` (`hJ_coeff`). Finished. -/
theorem jacobi : E ^ 3 = J := by
  ext N
  exact hJ_coeff N

/-- The key relation `A B = -C^2`, at level `X^5`: `dis 0 E * dis 2 E = -(ex E)^2`. Math: cube
`E = ex α - X ex (ex E) + X^2 ex β` (`dissect`, `pent_dis`); by `dis_sum` its residue 2 part is
`3 α (α β + (ex E)^2)`, while `jacobi` makes it `dis 2 J = 0` since `m(m+1)/2` is never `2` mod
`5`; and `α = dis 0 E` has constant coefficient `1`. Finished (uses `pent_dis`, `jacobi`). -/
theorem rel_AB : dis 0 E * dis 2 E = -(ex E) ^ 2 := by
  obtain ⟨h1, h3, h4⟩ := pent_dis
  set α := dis 0 E with hα
  set β := dis 2 E with hβ
  set ε := ex E with hε
  have hE : E = ex α - X * ex ε + X ^ 2 * ex β := by
    conv_lhs => rw [dissect E]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h3, h4, map_neg, map_zero,
      zero_add, pow_zero, one_mul, pow_one, mul_zero, add_zero]
    ring
  have hX5 : (X : ℂ⟦X⟧) ^ 5 = ex X := by simp
  let u : ℕ → ℂ⟦X⟧ := fun s => if s = 0 then α ^ 3 - 3 * X * ε * β ^ 2
    else if s = 1 then -3 * α ^ 2 * ε + X * β ^ 3
    else if s = 2 then 3 * α * (α * β + ε ^ 2)
    else if s = 3 then -ε * (6 * α * β + ε ^ 2) else 3 * β * (α * β + ε ^ 2)
  have hcube : E ^ 3 = ∑ s ∈ Finset.range 5, X ^ s * ex (u s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, u]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (3 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, if_true, if_false,
      map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, zero_add, pow_zero, one_mul,
      pow_one, ← hX5]
    rw [hE]
    ring
  have hJ : dis 2 J = 0 := by
    ext n
    simp only [dis, J, coeff_mk, map_zero]
    refine Finset.sum_eq_zero fun m _ => if_neg fun h => ?_
    have h2 : m * (m + 1) = 2 * (5 * n + 2) := by
      rw [← h]
      exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd).symm
    have hm : m * (m + 1) % 5 = 4 := by omega
    have hlt : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mul_mod, Nat.add_mod] at hm
    interval_cases hr : m % 5 <;> norm_num at hm
  have h2 := dis_sum u (r := 2) (by norm_num)
  rw [← hcube, jacobi, hJ] at h2
  simp only [u, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_true,
    if_false] at h2
  have hE0 : coeff 0 E = 1 := by
    have h := PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℂ) 0
    have hp : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
    rw [hp, Int.negOnePow_zero] at h
    rw [h]
    simp
  have hα0 : α ≠ 0 := by
    intro h0
    have h00 : coeff 0 α = coeff 0 E := by simp [hα, dis]
    rw [h0, map_zero, hE0] at h00
    exact zero_ne_one h00
  have h3ne : (3 : ℂ⟦X⟧) * α ≠ 0 := by
    refine mul_ne_zero ?_ hα0
    intro h
    have := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at this
    norm_num at this
  have := (mul_eq_zero.mp h2.symm).resolve_left h3ne
  linear_combination this

/-- Norm algebra: if `A B = -C^2`, `A ≠ 0` in a domain and `w` is a primitive fifth root of unity,
then `∏_{j<5} (A - w^j Y C + w^(2j) Y^2 B) = A^5 - 11 Y^5 C^5 + Y^10 B^5`. Math: with
`φ = -(w^2 + w^3)`, `ψ = -(w + w^4)` we have `φ + ψ = 1`, `φ ψ = -1`, `φ^5 + ψ^5 = 11`, and
`A (A - z C + z^2 B) = (A - φ z C)(A - ψ z C)`; then `∏_j (x - w^j y) = x^5 - y^5` and cancel
`A^5`. Finished. -/
theorem norm_alg {R : Type*} [CommRing R] [IsDomain R] {w : R} (hw : IsPrimitiveRoot w 5)
    {A B C : R} (Y : R) (hA : A ≠ 0) (hrel : A * B = -C ^ 2) :
    ∏ j ∈ Finset.range 5, (A - w ^ j * Y * C + w ^ (2 * j) * Y ^ 2 * B) =
      A ^ 5 - 11 * Y ^ 5 * C ^ 5 + Y ^ 10 * B ^ 5 := by
  have h5 : w ^ 5 = 1 := hw.pow_eq_one
  have hs : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
    have := hw.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have hprod : ∀ x y : R, ∏ j ∈ Finset.range 5, (x - w ^ j * y) = x ^ 5 - y ^ 5 := by
    intro x y
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
    linear_combination ((y ^ 5 - x ^ 4 * y) + (x ^ 3 * y ^ 2 - y ^ 5) * w +
      (x ^ 3 * y ^ 2 - x ^ 2 * y ^ 3) * w ^ 3 + (y ^ 5 - x ^ 2 * y ^ 3) * w ^ 5 +
      (x * y ^ 4 - y ^ 5) * w ^ 6) * hs
  set φ : R := -(w ^ 2 + w ^ 3) with hφ
  set ψ : R := -(w + w ^ 4) with hψ
  have hsum : φ + ψ = 1 := by
    rw [hφ, hψ]
    linear_combination -hs
  have hpq : φ * ψ = -1 := by
    rw [hφ, hψ]
    linear_combination (w + w ^ 2) * h5 + hs
  have h11 : φ ^ 5 + ψ ^ 5 = 11 := by
    linear_combination ((φ + ψ) ^ 4 + (φ + ψ) ^ 3 + 6 * (φ + ψ) ^ 2 + 6 * (φ + ψ) + 11) * hsum +
      (-5 * (φ + ψ) ^ 3 - 10 * (φ + ψ) + 5 * (φ + ψ) * (φ * ψ + 1)) * hpq
  have hpow5 : (φ * ψ) ^ 5 = -1 := by rw [hpq]; norm_num
  have h5rel : (A * B) ^ 5 = (-C ^ 2) ^ 5 := by rw [hrel]
  have hfac : ∀ j : ℕ, A * (A - w ^ j * Y * C + w ^ (2 * j) * Y ^ 2 * B) =
      (A - w ^ j * (φ * Y * C)) * (A - w ^ j * (ψ * Y * C)) := by
    intro j
    have hz : w ^ (2 * j) = (w ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hz]
    linear_combination (A * w ^ j * Y * C) * hsum + ((w ^ j) ^ 2 * Y ^ 2) * hrel -
      ((w ^ j) ^ 2 * Y ^ 2 * C ^ 2) * hpq
  have key : A ^ 5 * ∏ j ∈ Finset.range 5, (A - w ^ j * Y * C + w ^ (2 * j) * Y ^ 2 * B) =
      A ^ 5 * (A ^ 5 - 11 * Y ^ 5 * C ^ 5 + Y ^ 10 * B ^ 5) := by
    have hA5 : A ^ 5 = ∏ _j ∈ Finset.range 5, A := by simp
    rw [hA5, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => hfac j),
      Finset.prod_mul_distrib, hprod, hprod, ← hA5]
    linear_combination (-(A ^ 5 * Y ^ 5 * C ^ 5)) * h11 + (Y ^ 10 * C ^ 10) * hpow5 -
      Y ^ 10 * h5rel
  exact mul_left_cancel₀ (pow_ne_zero 5 hA) key

/-- Conjugates of `E`: for `c^5 = 1`, `E(c X) = ex α - c X ex (ex E) + c^2 X^2 ex β`. Math:
`rescale c` is a ring map with `rescale c X = C c * X`, and it fixes every `ex g` because
`coeff n (ex g) = 0` unless `5 ∣ n`, where `c^n = 1`; apply it to `dissect E` with `pent_dis`.
Finished (uses `pent_dis`). -/
theorem rescale_E {c : ℂ} (hc : c ^ 5 = 1) :
    rescale c E = ex (dis 0 E) - C c * X * ex (ex E) + C (c ^ 2) * X ^ 2 * ex (dis 2 E) := by
  have hfix : ∀ g : ℂ⟦X⟧, rescale c (ex g) = ex g := by
    intro g
    ext n
    rw [coeff_rescale, coeff_expand]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [pow_mul, hc, one_pow, one_mul]
    · rw [mul_zero]
  obtain ⟨h1, h3, h4⟩ := pent_dis
  conv_lhs => rw [dissect E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_pow, rescale_X,
    hfix, h1, h3, h4, map_neg, map_zero, zero_add, pow_zero, one_mul, mul_zero, add_zero, pow_one]
  ring

open scoped PowerSeries.WithPiTopology in
/-- Coefficientwise continuous maps of `ℂ⟦X⟧` are continuous in the pi topology. -/
theorem hN_continuous {φ : ℂ⟦X⟧ → ℂ⟦X⟧} (h : ∀ d, Continuous fun f => coeff d (φ f)) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro f
  exact (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℂ φ _ (φ f)).2
    fun d => (h d).tendsto f

open scoped PowerSeries.WithPiTopology in
/-- `rescale c` is continuous in the pi topology. -/
theorem hN_cont_rescale (c : ℂ) : Continuous (rescale c : ℂ⟦X⟧ → ℂ⟦X⟧) :=
  hN_continuous fun d => by
    simp only [coeff_rescale]
    exact continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff ℂ d)

open scoped PowerSeries.WithPiTopology in
/-- `ex` is continuous in the pi topology. -/
theorem hN_cont_ex : Continuous (ex : ℂ⟦X⟧ → ℂ⟦X⟧) :=
  hN_continuous fun d => by
    by_cases h : 5 ∣ d
    · simp only [coeff_expand, h, if_true]
      exact PowerSeries.WithPiTopology.continuous_coeff ℂ _
    · simp only [coeff_expand, h, if_false]
      exact continuous_const

/-- `∏_{j<5} (x - z^j y) = x^5 - y^5` when `1 + z + z^2 + z^3 + z^4 = 0`. -/
theorem hN_prod_sub {R : Type*} [CommRing R] {z : R} (hs : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0)
    (x y : R) : ∏ j ∈ Finset.range 5, (x - z ^ j * y) = x ^ 5 - y ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
  linear_combination ((y ^ 5 - x ^ 4 * y) + (x ^ 3 * y ^ 2 - y ^ 5) * z +
    (x ^ 3 * y ^ 2 - x ^ 2 * y ^ 3) * z ^ 3 + (y ^ 5 - x ^ 2 * y ^ 3) * z ^ 5 +
    (x * y ^ 4 - y ^ 5) * z ^ 6) * hs

/-- The Euler factor over the fifth roots of unity:
`∏_{j<5} (1 - (w^j X)^m)` is `(1 - X^m)^5` when `5 ∣ m` and `1 - X^(5m)` otherwise. -/
theorem hN_factor {w : ℂ} (hw : IsPrimitiveRoot w 5) (m : ℕ) :
    ∏ j ∈ Finset.range 5, (1 - C (w ^ j) ^ m * X ^ m : ℂ⟦X⟧) =
      if 5 ∣ m then (1 - X ^ m) ^ 5 else 1 - X ^ (5 * m) := by
  have hC : ∀ j, (C (w ^ j) ^ m : ℂ⟦X⟧) = C (w ^ m) ^ j := by
    intro j
    rw [← map_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp only [hC]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have h1 : w ^ m = 1 := by rw [hk, pow_mul, hw.pow_eq_one, one_pow]
    simp [h1]
  · have hprim : IsPrimitiveRoot (w ^ m) 5 :=
      hw.pow_of_coprime m (Nat.coprime_comm.mp ((Nat.prime_five.coprime_iff_not_dvd).2 h))
    have hs := hprim.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one] at hs
    have hs' : (1 : ℂ⟦X⟧) + C (w ^ m) + C (w ^ m) ^ 2 + C (w ^ m) ^ 3 + C (w ^ m) ^ 4 = 0 := by
      have := congrArg (C : ℂ → ℂ⟦X⟧) hs
      simpa only [map_add, map_pow, map_one, map_zero] using this
    rw [hN_prod_sub hs' 1 (X ^ m), one_pow, ← pow_mul, mul_comm]

open scoped PowerSeries.WithPiTopology in
/-- The norm of `E` over the fifth roots of unity: `∏_{j<5} E(w^j X) * E(X^25) = E(X^5)^6`.
Math: for `m ≥ 1`, `∏_{j<5} (1 - w^(jm) X^m)` is `1 - X^(5m)` when `5 ∤ m` (`w^m` is again
primitive, `IsPrimitiveRoot.pow_of_coprime`, then `X_pow_sub_one_eq_prod` or
`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`) and `(1 - X^m)^5` when `5 ∣ m`. Push the product
`E = ∏' (1 - X^(n+1))` through each `rescale (w^j)` (continuous coefficientwise, `HasProd.map`), or
avoid tprod by proving the identity for the finite products `qp N` and passing to coefficients
with `coeff_prod_one_sub_X_pow_eventually_eq`. Then split the index set by `5 ∣ m` and reindex
`m = 5k`. Finished (`HasProd.map`, `hN_factor`, `Function.Injective.hasProd_iff`). -/
theorem norm_prod {w : ℂ} (hw : IsPrimitiveRoot w 5) :
    (∏ j ∈ Finset.range 5, rescale (w ^ j) E) * ex (ex E) = ex E ^ 6 := by
  have hE : HasProd (fun n => (1 - X ^ (n + 1) : ℂ⟦X⟧)) E :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℂ
  have hR : ∀ j : ℕ, HasProd (fun n => (1 - C (w ^ j) ^ (n + 1) * X ^ (n + 1) : ℂ⟦X⟧))
      (rescale (w ^ j) E) := by
    intro j
    have := hE.map (rescale (w ^ j)) (hN_cont_rescale _)
    convert this using 1
    funext n
    simp only [Function.comp_apply, map_sub, map_one, map_pow, rescale_X, mul_pow]
  have hL := hasProd_prod (f := fun j n => (1 - C (w ^ j) ^ (n + 1) * X ^ (n + 1) : ℂ⟦X⟧))
    (a := fun j => rescale (w ^ j) E) (s := Finset.range 5) (fun j _ => hR j)
  have hX : HasProd (fun n => (1 - X ^ (5 * (n + 1)) : ℂ⟦X⟧)) (ex E) := by
    have := hE.map ex hN_cont_ex
    convert this using 1
    funext n
    simp only [Function.comp_apply, map_sub, map_one, map_pow, expand_X, ← pow_mul]
  have hXX : HasProd (fun n => (1 - X ^ (25 * (n + 1)) : ℂ⟦X⟧)) (ex (ex E)) := by
    have := hX.map ex hN_cont_ex
    convert this using 1
    funext n
    simp only [Function.comp_apply, map_sub, map_one, map_pow, expand_X, ← pow_mul]
    ring_nf
  have hg : Function.Injective (fun k : ℕ => 5 * k + 4) := fun a b h => by
    simp only at h
    omega
  have hout : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 5 * k + 4) → ¬ 5 ∣ n + 1 := by
    intro n hn h
    obtain ⟨k, hk⟩ := h
    exact hn ⟨k - 1, by
      simp only
      have : 1 ≤ k := by omega
      omega⟩
  set G : ℕ → ℂ⟦X⟧ := fun n => if 5 ∣ n + 1 then 1 - X ^ (5 * (n + 1)) else 1 with hGdef
  set H : ℕ → ℂ⟦X⟧ := fun n => if 5 ∣ n + 1 then (1 - X ^ (n + 1)) ^ 5 else 1 with hHdef
  have hG : HasProd G (ex (ex E)) := by
    rw [← hg.hasProd_iff (fun n hn => by simp only [hGdef, if_neg (hout n hn)])]
    convert hXX using 1
    funext k
    simp only [Function.comp_apply, hGdef]
    rw [if_pos ⟨k + 1, by ring⟩]
    ring_nf
  have hH : HasProd H (ex E ^ 5) := by
    rw [← hg.hasProd_iff (fun n hn => by simp only [hHdef, if_neg (hout n hn)])]
    convert hX.pow 5 using 1
    funext k
    simp only [Function.comp_apply, hHdef]
    rw [if_pos ⟨k + 1, by ring⟩]
    ring_nf
  have hLHS := hL.mul hG
  have hRHS := hX.mul hH
  have hfun : (fun n => (∏ j ∈ Finset.range 5, (1 - C (w ^ j) ^ (n + 1) * X ^ (n + 1) : ℂ⟦X⟧)) *
      G n) = fun n => (1 - X ^ (5 * (n + 1))) * H n := by
    funext n
    rw [hN_factor hw (n + 1)]
    simp only [hGdef, hHdef]
    split_ifs <;> ring
  rw [hfun] at hLHS
  rw [hLHS.unique hRHS]
  ring

/-- `ex` is injective: `coeff (5 n) (ex f) = coeff n f`. -/
theorem hN_ex_inj : Function.Injective (ex : ℂ⟦X⟧ → ℂ⟦X⟧) := by
  intro f g h
  ext n
  have h1 := congrArg (coeff (5 * n)) h
  rwa [coeff_expand_mul, coeff_expand_mul] at h1

/-- Multiplying by a series in `X^5` commutes with taking components:
`dis r (ex g * f) = g * dis r f` for `r < 5` (from `dissect` and `dis_sum`). -/
theorem hN_dis_ex_mul (g f : ℂ⟦X⟧) {r : ℕ} (hr : r < 5) : dis r (ex g * f) = g * dis r f := by
  have h : ex g * f = ∑ s ∈ Finset.range 5, X ^ s * ex (g * dis s f) := by
    conv_lhs => rw [dissect f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]
    ring
  rw [h]
  exact dis_sum (fun s => g * dis s f) hr

/-- The conjugate polynomial: `(a - X c + X^2 b) N = a^5 - 11 X^5 c^5 + X^10 b^5` when
`a b = -c^2`, with `N` as in the docstring of `formal_main`. -/
theorem hN_EN {a b c : ℂ⟦X⟧} (hrel : a * b = -c ^ 2) :
    (a - X * c + X ^ 2 * b) * (a ^ 4 + X * a ^ 3 * c + 2 * X ^ 2 * a ^ 2 * c ^ 2 +
      3 * X ^ 3 * a * c ^ 3 + 5 * X ^ 4 * c ^ 4 + 3 * X ^ 5 * b * c ^ 3 +
      2 * X ^ 6 * b ^ 2 * c ^ 2 + X ^ 7 * b ^ 3 * c + X ^ 8 * b ^ 4) =
      a ^ 5 - 11 * X ^ 5 * c ^ 5 + X ^ 10 * b ^ 5 := by
  linear_combination (X ^ 2 * a ^ 3 + X ^ 3 * a ^ 2 * c + 2 * X ^ 4 * a * c ^ 2 +
    6 * X ^ 5 * c ^ 3 + 2 * X ^ 6 * b * c ^ 2 + X ^ 7 * b ^ 2 * c + X ^ 8 * b ^ 3) * hrel

/-- The formal identity `∑ p(5n+4) X^n * E^6 = 5 E(X^5)^5` in `ℂ⟦X⟧`. Math: with `A = ex α`,
`B = ex β`, `C = ex (ex E)`, `E = A - X C + X^2 B` and `A B = -C^2` (`ex` of `rel_AB`), the identity
`E N = M`, `N = A^4 + X A^3 C + 2 X^2 A^2 C^2 + 3 X^3 A C^3 + 5 X^4 C^4 + 3 X^5 B C^3 + 2 X^6 B^2 C^2
+ X^7 B^3 C + X^8 B^4`, `M = A^5 - 11 X^5 C^5 + X^10 B^5`, is `linear_combination K * hrel` with
`K = X^2 A^3 + X^3 A^2 C + 2 X^4 A C^2 + 6 X^5 C^3 + 2 X^6 B C^2 + X^7 B^2 C + X^8 B^3`. So
`P * M = N` (`partition_mul_E`), and `dis 4` of both sides gives `m * dis 4 P = 5 (ex E)^4` with
`M = ex m` (only `5 X^4 C^4` in `N` has residue `4`; `dis r (ex g * f) = g * dis r f` from
`dissect` and `dis_sum`). `norm_prod`, `rescale_E` and `norm_alg` (`w = C ζ`, `ζ = exp (2πi/5)`,
`Complex.isPrimitiveRoot_exp`) give `M * C = ex (E^6)`, so `m * ex E = E^6` (`ex` is injective
by `coeff_expand_mul`); multiply by `ex E`. Finished (uses `pent_dis`, `rel_AB`, `norm_prod`). -/
theorem formal_main : dis 4 P * E ^ 6 = 5 * ex E ^ 5 := by
  obtain ⟨h1, h3, h4⟩ := pent_dis
  have hrel := rel_AB
  have hE0 : coeff 0 E = 1 := by
    have h := PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℂ) 0
    have hp : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
    rw [hp, Int.negOnePow_zero] at h
    rw [h]
    simp
  set α := dis 0 E with hα
  set β := dis 2 E with hβ
  set ε := ex E with hε
  have hX5 : (X : ℂ⟦X⟧) ^ 5 = ex X := by simp
  have hE : E = ex α - X * ex ε + X ^ 2 * ex β := by
    conv_lhs => rw [dissect E]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h3, h4, map_neg, map_zero,
      zero_add, pow_zero, one_mul, pow_one, mul_zero, add_zero]
    ring
  have hrelX : ex α * ex β = -(ex ε) ^ 2 := by
    rw [← map_mul, hrel, map_neg, map_pow]
  set m : ℂ⟦X⟧ := α ^ 5 - 11 * X * ε ^ 5 + X ^ 2 * β ^ 5 with hm
  have hM : ex m = ex α ^ 5 - 11 * X ^ 5 * ex ε ^ 5 + X ^ 10 * ex β ^ 5 := by
    simp only [hm, map_add, map_sub, map_mul, map_pow, map_ofNat, ← hX5]
    ring
  let u : ℕ → ℂ⟦X⟧ := fun s => if s = 0 then α ^ 4 + 3 * X * β * ε ^ 3
    else if s = 1 then α ^ 3 * ε + 2 * X * β ^ 2 * ε ^ 2
    else if s = 2 then 2 * α ^ 2 * ε ^ 2 + X * β ^ 3 * ε
    else if s = 3 then 3 * α * ε ^ 3 + X * β ^ 4 else 5 * ε ^ 4
  have hNsum : ex α ^ 4 + X * ex α ^ 3 * ex ε + 2 * X ^ 2 * ex α ^ 2 * ex ε ^ 2 +
      3 * X ^ 3 * ex α * ex ε ^ 3 + 5 * X ^ 4 * ex ε ^ 4 + 3 * X ^ 5 * ex β * ex ε ^ 3 +
      2 * X ^ 6 * ex β ^ 2 * ex ε ^ 2 + X ^ 7 * ex β ^ 3 * ex ε + X ^ 8 * ex β ^ 4 =
      ∑ s ∈ Finset.range 5, X ^ s * ex (u s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, u]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (3 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, if_true, if_false,
      map_add, map_mul, map_pow, map_ofNat, zero_add, pow_zero, one_mul, pow_one, ← hX5]
    ring
  have key : dis 4 (P * ex m) = 5 * ε ^ 4 := by
    rw [hM, ← hN_EN hrelX, ← hE, ← mul_assoc, partition_mul_E, one_mul, hNsum,
      dis_sum u (by norm_num)]
    simp only [u, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, if_false]
  have hd4 : m * dis 4 P = 5 * ε ^ 4 := by
    rw [← hN_dis_ex_mul m P (by norm_num), mul_comm (ex m) P]
    exact key
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 :=
    ⟨_, Complex.isPrimitiveRoot_exp 5 (by norm_num)⟩
  have hCζ : IsPrimitiveRoot (C ζ : ℂ⟦X⟧) 5 := hζ.map_of_injective C_injective
  have hA : ex α ≠ 0 := by
    intro h0
    have h00 : coeff (5 * 0) (ex α) = coeff 0 α := by rw [coeff_expand_mul]
    rw [h0, map_zero] at h00
    have h0E : coeff 0 α = coeff 0 E := by simp [hα, dis]
    rw [h0E, hE0] at h00
    exact zero_ne_one h00
  have hprod : ∏ j ∈ Finset.range 5, rescale (ζ ^ j) E =
      ex α ^ 5 - 11 * X ^ 5 * ex ε ^ 5 + X ^ 10 * ex β ^ 5 := by
    rw [← norm_alg hCζ X hA hrelX]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hc : (ζ ^ j) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [rescale_E hc]
    simp only [map_pow]
    ring
  have hnp := norm_prod hζ
  rw [hprod, ← hM] at hnp
  have hmE : m * ε = E ^ 6 := by
    apply hN_ex_inj
    rw [map_mul, map_pow]
    exact hnp
  rw [← hmE]
  linear_combination ε * hd4

/-- Cauchy product for evaluations at `q`: absolutely convergent evaluations multiply, and the
product is again absolutely convergent. Math: `coeff_mul` writes each coefficient as an
antidiagonal sum, then `summable_norm_sum_mul_antidiagonal_of_summable_norm` and
`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`. Finished. -/
theorem ev_mul {f g : ℂ⟦X⟧} {q : ℂ} (hf : Summable fun n => ‖coeff n f * q ^ n‖)
    (hg : Summable fun n => ‖coeff n g * q ^ n‖) :
    (Summable fun n => ‖coeff n (f * g) * q ^ n‖) ∧
      ∑' n, coeff n (f * g) * q ^ n = (∑' n, coeff n f * q ^ n) * ∑' n, coeff n g * q ^ n := by
  have key : ∀ n, coeff n (f * g) * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (coeff kl.1 f * q ^ kl.1) * (coeff kl.2 g * q ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  simp_rw [key]
  exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n f * q ^ n)
      (g := fun n => coeff n g * q ^ n) hf hg,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => coeff n f * q ^ n)
      (g := fun n => coeff n g * q ^ n) hf hg).symm⟩

/-- A series supported on multiples of `5` is a series in `q^5`:
`∑' n, c n q^n = ∑' m, c (5m) (q^5)^m` when `c n = 0` for `5 ∤ n`. Math: reindex along the
injective map `m ↦ 5m` (`Function.Injective.tsum_eq`), then `pow_mul`. Finished. -/
theorem tsum_five {c : ℕ → ℂ} (q : ℂ) (hc : ∀ n, ¬ 5 ∣ n → c n = 0) :
    ∑' n, c n * q ^ n = ∑' m, c (5 * m) * (q ^ 5) ^ m := by
  have hinj : Function.Injective (fun m : ℕ => 5 * m) := fun a b h => by
    simp only at h
    omega
  have hsupp : Function.support (fun n => c n * q ^ n) ⊆ Set.range (fun m : ℕ => 5 * m) := by
    intro n hn
    by_contra h
    apply hn
    have h5 : ¬ 5 ∣ n := fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩
    simp [hc n h5]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  simp only [pow_mul]

theorem hE_norm_prod_le {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range n, (1 - q ^ (k + i + 1))‖ ≤ Real.exp (1 - ‖q‖)⁻¹ := by
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  rw [_root_.norm_prod]
  calc ∏ i ∈ Finset.range n, ‖1 - q ^ (k + i + 1)‖
      ≤ ∏ i ∈ Finset.range n, (1 + ‖q‖ ^ i) := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
        calc ‖1 - q ^ (k + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (k + i + 1)‖ := norm_sub_le _ _
          _ = 1 + ‖q‖ ^ (k + i + 1) := by rw [norm_one, norm_pow]
          _ ≤ 1 + ‖q‖ ^ i := by
            linarith [pow_le_pow_of_le_one hr0 hq.le (show i ≤ k + i + 1 by omega)]
    _ ≤ Real.exp (∑ i ∈ Finset.range n, ‖q‖ ^ i) :=
        Real.prod_one_add_le_exp_sum _ (fun i => pow_nonneg hr0 i)
    _ ≤ Real.exp (1 - ‖q‖)⁻¹ := by
        rw [Real.exp_le_exp, ← tsum_geometric_of_lt_one hr0 hq]
        exact (summable_geometric_of_lt_one hr0 hq).sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)

open Filter Topology in
/-- Euler's pentagonal theorem at a complex point `‖q‖ < 1`:
`∑ coeff n E q^n` converges to `∏' (1 - q^(n+1))`. Math: either `Pentagonal.tprod_one_sub_pow`
at `x = q` (its hypotheses from geometric bounds and `Finset.norm_prod_one_add_sub_one_le`), then
regroup along the injective `pentagonal` as in `hasSum_pow_pentagonal_sub_pentagonalSeries`; or
the partial products `qp N`, whose coefficients agree with `E` in degrees `≤ N`, with Tannery
(`tendsto_tsum_of_dominated_convergence`) against `Multipliable.tendsto_prod_tprod_nat`.
Finished. -/
theorem ev_E {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => coeff n E * q ^ n) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  set B := Real.exp (1 - ‖q‖)⁻¹ with hB
  have hgeo := summable_geometric_of_lt_one hr0 hq
  have hterm : ∀ k n : ℕ, ‖q ^ ((k + 1) * n) *
      ∏ i ∈ Finset.range (n + 1), (1 - q ^ (k + i + 1))‖ ≤ ‖q‖ ^ n * B := by
    intro k n
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_of_le_one hr0 hq.le (show n ≤ (k + 1) * n by nlinarith))
      (hE_norm_prod_le hq k (n + 1)) (norm_nonneg _) (pow_nonneg hr0 _)
  have hsum : ∀ k, Summable (fun n ↦ q ^ ((k + 1) * n) *
      ∏ i ∈ Finset.range (n + 1), (1 - q ^ (k + i + 1))) := fun k =>
    Summable.of_norm_bounded (hgeo.mul_right B) (hterm k)
  have hlhs : ∀ k, Multipliable (fun n ↦ 1 - q ^ (n + k + 1)) := by
    intro k
    have hs : Summable fun n : ℕ => ‖-q ^ (n + k + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeo
      rw [norm_neg, norm_pow]
      exact pow_le_pow_of_le_one hr0 hq.le (show n ≤ n + k + 1 by omega)
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hs
  set g : ℤ → ℂ := fun k => coeff (pentagonal k) E * q ^ pentagonal k with hg
  have hgn : ∀ k, ‖g k‖ = ‖q‖ ^ pentagonal k := by
    intro k
    simp [hg, E]
  have hgs : Summable g := by
    refine Summable.of_norm ?_
    simp_rw [hgn]
    exact hgeo.comp_injective pentagonal_injective
  have hrhs : HasSum (fun k : ℕ => (-1) ^ k * (q ^ pentagonal (-k) - q ^ pentagonal (k + 1)))
      (∑' k, g k) := by
    have h := hgs.hasSum
    rw [← neg_injective.hasSum_iff (fun x hx => by absurd hx; use -x; simp)] at h
    convert h.nat_add_neg_add_one using 1
    funext k
    simp only [Function.comp_apply, neg_neg, hg, E, coeff_pentagonalSeries_pentagonal,
      Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast]
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk, pow_succ]
    ring
  have htail : Tendsto (fun k ↦ (-1) ^ (k + 1) * q ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' (n : ℕ), q ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - q ^ (k + i + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖q‖ ^ k * (B * (1 - ‖q‖)⁻¹)) (fun k => ?_) ?_
    · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hk : k ≤ (k + 1) * (3 * k + 4) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith
      refine mul_le_mul (pow_le_pow_of_le_one hr0 hq.le hk) ?_ (norm_nonneg _) (pow_nonneg hr0 _)
      refine tsum_of_norm_bounded ?_ (fun n => (hterm k n).trans_eq (mul_comm _ _))
      exact (hasSum_geometric_of_lt_one hr0 hq).mul_left B
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hq).mul_const (B * (1 - ‖q‖)⁻¹)
  have hpent := Pentagonal.tprod_one_sub_pow (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
    hsum hlhs hrhs.summable htail
  rw [hpent, hrhs.tsum_eq]
  rw [← pentagonal_injective.hasSum_iff (fun n hn => by
    simp [E, coeff_pentagonalSeries_eq_zero ℂ hn])]
  exact hgs.hasSum

/-- The geometric series `∑_j X^((i+1) j)` in `ℝ⟦X⟧`, with explicit coefficients. -/
noncomputable def hE_geo (i : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m => if (i + 1) ∣ m then (1 : ℝ) else 0

theorem hE_geo_mul (i : ℕ) : hE_geo i * (1 - X ^ (i + 1)) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [hE_geo, coeff_mk]
  by_cases hn : i + 1 ≤ n
  · rw [if_pos hn, if_neg (show ¬ (n = 0) by omega)]
    have key : (i + 1) ∣ n ↔ (i + 1) ∣ n - (i + 1) := by
      conv_lhs => rw [show n = (n - (i + 1)) + (i + 1) by omega]
      exact Nat.dvd_add_self_right
    by_cases h : (i + 1) ∣ n
    · rw [if_pos h, if_pos (key.mp h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (key.mpr h')), sub_self]
  · rw [if_neg hn, sub_zero]
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [if_neg h0, if_neg]
      intro h
      exact hn (Nat.le_of_dvd (by omega) h)

theorem hE_one_sub_ne (i : ℕ) : (1 - X ^ (i + 1) : ℝ⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp at h0

open scoped PowerSeries.WithPiTopology in
/-- Mathlib's restricted-partition product with parts `≤ N` is the finite product of the
geometric series `hE_geo i`, `i < N`. -/
theorem hE_restricted_eq (N : ℕ) :
    (PowerSeries.mk fun n => ((Nat.Partition.restricted n (· ≤ N)).card : ℝ)) =
      ∏ i ∈ Finset.range N, hE_geo i := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (· ≤ N)
  rw [← h.tprod_eq, tprod_eq_prod (s := Finset.range N)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [show i + 1 ≤ N by omega, ↓reduceIte]
    apply mul_right_cancel₀ (hE_one_sub_ne i)
    rw [hE_geo_mul i]
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [show ¬ (i + 1 ≤ N) by omega, ↓reduceIte]

/-- Every partition of `n ≤ N` has all parts `≤ N`. -/
theorem hE_card_restricted {n N : ℕ} (h : n ≤ N) :
    (Nat.Partition.restricted n (· ≤ N)).card = Fintype.card (Nat.Partition n) := by
  rw [Nat.Partition.restricted, Finset.filter_true_of_mem, Finset.card_univ]
  intro x _ i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans h

/-- Cauchy product for evaluations of real power series at a real point (copy of `ev_mul`). -/
theorem hE_ev_mul_R {f g : ℝ⟦X⟧} {r : ℝ} (hf : Summable fun n => ‖coeff n f * r ^ n‖)
    (hg : Summable fun n => ‖coeff n g * r ^ n‖) :
    (Summable fun n => ‖coeff n (f * g) * r ^ n‖) ∧
      ∑' n, coeff n (f * g) * r ^ n = (∑' n, coeff n f * r ^ n) * ∑' n, coeff n g * r ^ n := by
  have key : ∀ n, coeff n (f * g) * r ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (coeff kl.1 f * r ^ kl.1) * (coeff kl.2 g * r ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  simp_rw [key]
  exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n f * r ^ n)
      (g := fun n => coeff n g * r ^ n) hf hg,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => coeff n f * r ^ n)
      (g := fun n => coeff n g * r ^ n) hf hg).symm⟩

theorem hE_ev_one_R (r : ℝ) :
    (Summable fun n => ‖coeff n (1 : ℝ⟦X⟧) * r ^ n‖) ∧ ∑' n, coeff n (1 : ℝ⟦X⟧) * r ^ n = 1 := by
  have h1 : ∀ n, coeff n (1 : ℝ⟦X⟧) * r ^ n = if n = 0 then 1 else 0 := by
    intro n
    rw [coeff_one]
    split_ifs with h <;> simp [h]
  simp_rw [h1]
  refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_), (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq⟩
  rw [Finset.mem_singleton] at hn
  simp [hn]

/-- `hE_geo i` evaluates absolutely at `0 ≤ r < 1`, to `(1 - r^(i+1))⁻¹`. -/
theorem hE_geo_ev {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (i : ℕ) :
    (Summable fun n => ‖coeff n (hE_geo i) * r ^ n‖) ∧
      ∑' n, coeff n (hE_geo i) * r ^ n = (1 - r ^ (i + 1))⁻¹ := by
  have hri : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr (Nat.succ_ne_zero i)
  have hcoef : ∀ n, coeff n (hE_geo i) = if (i + 1) ∣ n then 1 else 0 := fun n => coeff_mk _ _
  constructor
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one hr0 hr)
    rw [hcoef, norm_mul, norm_pow, Real.norm_of_nonneg hr0]
    split_ifs
    · rw [norm_one, one_mul]
    · rw [norm_zero, zero_mul]
      exact pow_nonneg hr0 n
  · have hinj : Function.Injective (fun j : ℕ => (i + 1) * j) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h
    refine HasSum.tsum_eq ((hinj.hasSum_iff fun n hn => ?_).mp ?_)
    · have h : ¬ (i + 1) ∣ n := fun ⟨c, hc⟩ => hn ⟨c, hc.symm⟩
      rw [hcoef, if_neg h, zero_mul]
    · convert hasSum_geometric_of_lt_one (pow_nonneg hr0 (i + 1)) hri using 1
      funext j
      rw [Function.comp_apply, hcoef, if_pos (dvd_mul_right _ _), one_mul, pow_mul]

/-- The finite products `∏_{i<N} hE_geo i` evaluate to `∏_{i<N} (1 - r^(i+1))⁻¹`. -/
theorem hE_prod_ev {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (N : ℕ) :
    (Summable fun n => ‖coeff n (∏ i ∈ Finset.range N, hE_geo i) * r ^ n‖) ∧
      ∑' n, coeff n (∏ i ∈ Finset.range N, hE_geo i) * r ^ n =
        ∏ i ∈ Finset.range N, (1 - r ^ (i + 1))⁻¹ := by
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero]
    exact hE_ev_one_R r
  | succ N ih =>
    obtain ⟨hs, he⟩ := hE_geo_ev hr0 hr N
    obtain ⟨h1, h2⟩ := hE_ev_mul_R ih.1 hs
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ⟨h1, by rw [h2, ih.2, he]⟩

/-- `(1 - r^(i+1))⁻¹ ≤ 1 + r^i / (1 - r)` for `0 ≤ r < 1`. -/
theorem hE_inv_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (i : ℕ) :
    (1 - r ^ (i + 1))⁻¹ ≤ 1 + r ^ i / (1 - r) := by
  have hr1 : 0 < 1 - r := by linarith
  have hx : r ^ (i + 1) ≤ r := by
    calc r ^ (i + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr.le (show 1 ≤ i + 1 by omega)
      _ = r := pow_one r
  have hx2 : r ^ (i + 1) ≤ r ^ i := pow_le_pow_of_le_one hr0 hr.le (show i ≤ i + 1 by omega)
  have hy : r ^ i / (1 - r) * (1 - r) = r ^ i := div_mul_cancel₀ _ hr1.ne'
  have hy0 : 0 ≤ r ^ i / (1 - r) := div_nonneg (pow_nonneg hr0 i) hr1.le
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx)]

/-- The partition numbers grow subexponentially: `∑ p(n) r^n` converges for `0 ≤ r < 1`. Math:
`∑_{n≤M} p(n) r^n ≤ ∏_{k≤M} (1 - r^k)⁻¹` because partitions of `n ≤ M` have parts `≤ M`
(`hasProd_powerSeriesMk_card_restricted` with `(· ≤ M)` is a finite product of geometric series),
and `∏_{k≤M} (1 - r^k)⁻¹ ≤ exp (∑ r^k / (1 - r))` (`Real.prod_one_add_le_exp_sum`); bounded
partial sums give `summable_of_sum_range_le`. Do not use `p(n) ≤ 2^(n-1)`, it only covers
`r < 1/2`. Finished. -/
theorem summable_P {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n => (Fintype.card (Nat.Partition n) : ℝ) * r ^ n := by
  have hr1 : 0 < 1 - r := by linarith
  refine summable_of_sum_range_le (c := Real.exp ((1 - r)⁻¹ / (1 - r)))
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) (fun M => ?_)
  obtain ⟨hs, he⟩ := hE_prod_ev hr0 hr M
  have hcoef : ∀ n, coeff n (∏ i ∈ Finset.range M, hE_geo i) =
      ((Nat.Partition.restricted n (· ≤ M)).card : ℝ) := by
    intro n
    rw [← hE_restricted_eq M, coeff_mk]
  calc ∑ n ∈ Finset.range M, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n
      = ∑ n ∈ Finset.range M, coeff n (∏ i ∈ Finset.range M, hE_geo i) * r ^ n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [hcoef, hE_card_restricted hn.le]
    _ ≤ ∑' n, coeff n (∏ i ∈ Finset.range M, hE_geo i) * r ^ n := by
        refine (Summable.of_norm hs).sum_le_tsum _ (fun n _ => ?_)
        rw [hcoef]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
    _ = ∏ i ∈ Finset.range M, (1 - r ^ (i + 1))⁻¹ := he
    _ ≤ ∏ i ∈ Finset.range M, (1 + r ^ i / (1 - r)) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => hE_inv_le hr0 hr i)
        have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr (Nat.succ_ne_zero i)
        exact inv_nonneg.mpr (by linarith)
    _ ≤ Real.exp (∑ i ∈ Finset.range M, r ^ i / (1 - r)) :=
        Real.prod_one_add_le_exp_sum _ (fun i => div_nonneg (pow_nonneg hr0 i) hr1.le)
    _ ≤ Real.exp ((1 - r)⁻¹ / (1 - r)) := by
        rw [Real.exp_le_exp, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ hr1.le
        rw [← tsum_geometric_of_lt_one hr0 hr]
        exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)

/-- Euler's product does not vanish in the unit disc. Math: `∑ ‖q^(n+1)‖` converges (geometric
series) and no factor `1 - q^(n+1)` is zero since `‖q^(n+1)‖ < 1`, so
`tprod_one_add_ne_zero_of_summable` applies to `f n = -q^(n+1)`. Finished. -/
theorem euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
  have hs : Summable fun n : ℕ => ‖-q ^ (n + 1)‖ := by
    simp only [norm_neg, norm_pow]
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hne : ∀ n : ℕ, 1 + -q ^ (n + 1) ≠ 0 := by
    intro n h
    have h1 : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
    have h2 : q ^ (n + 1) = 1 := by linear_combination -h
    rw [h2, norm_one] at h1
    exact lt_irrefl _ h1
  have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1)) hne hs
  simpa only [← sub_eq_add_neg] using h

/-- Evaluating `1`: the series `∑ coeff n 1 q^n` is absolutely summable with sum `1`. -/
theorem hE_ev_one_C (q : ℂ) :
    (Summable fun n => ‖coeff n (1 : ℂ⟦X⟧) * q ^ n‖) ∧ ∑' n, coeff n (1 : ℂ⟦X⟧) * q ^ n = 1 := by
  have h1 : ∀ n, coeff n (1 : ℂ⟦X⟧) * q ^ n = if n = 0 then 1 else 0 := by
    intro n
    rw [coeff_one]
    split_ifs with h <;> simp [h]
  simp_rw [h1]
  refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_), (hasSum_ite_eq 0 (1 : ℂ)).tsum_eq⟩
  rw [Finset.mem_singleton] at hn
  simp [hn]

/-- Powers of an absolutely convergent evaluation, from `ev_mul` by induction. -/
theorem hE_ev_pow {f : ℂ⟦X⟧} {q : ℂ} (hf : Summable fun n => ‖coeff n f * q ^ n‖) (k : ℕ) :
    (Summable fun n => ‖coeff n (f ^ k) * q ^ n‖) ∧
      ∑' n, coeff n (f ^ k) * q ^ n = (∑' n, coeff n f * q ^ n) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact hE_ev_one_C q
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ev_mul ih.1 hf
    rw [pow_succ, pow_succ]
    exact ⟨h1, by rw [h2, ih.2]⟩

/-- The coefficients of `E` have norm at most `1` (they are `0` or a sign). -/
theorem hE_coeff_E_norm_le (n : ℕ) : ‖coeff n E‖ ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    simp [E]
  · rw [coeff_pentagonalSeries_eq_zero ℂ h]
    simp

/-- `E` evaluates absolutely in the unit disc. -/
theorem hE_summable_E {q : ℂ} (hq : ‖q‖ < 1) : Summable fun n => ‖coeff n E * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  calc ‖coeff n E‖ * ‖q‖ ^ n ≤ 1 * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (hE_coeff_E_norm_le n) (pow_nonneg (norm_nonneg q) n)
    _ = ‖q‖ ^ n := one_mul _

/-- `ex E = E(X^5)` evaluates absolutely at `q`, to `∏' (1 - q^(5(n+1)))`: reindex along
`m ↦ 5 m` and apply `ev_E` at `q^5`. -/
theorem hE_ex_E {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n => ‖coeff n (ex E) * q ^ n‖) ∧
      HasSum (fun n => coeff n (ex E) * q ^ n) (∏' n : ℕ, (1 - q ^ (5 * (n + 1)))) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hinj : Function.Injective (fun m : ℕ => 5 * m) := fun a b h => by
    simp only at h
    omega
  have hvan : ∀ n, n ∉ Set.range (fun m : ℕ => 5 * m) → coeff n (ex E) * q ^ n = 0 := by
    intro n hn
    have h5 : ¬ 5 ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    rw [coeff_expand_of_not_dvd 5 (by norm_num) E h5, zero_mul]
  have hcomp : ∀ m, coeff (5 * m) (ex E) * q ^ (5 * m) = coeff m E * (q ^ 5) ^ m := by
    intro m
    rw [coeff_expand_mul, pow_mul]
  constructor
  · have hvan' : ∀ n, n ∉ Set.range (fun m : ℕ => 5 * m) → ‖coeff n (ex E) * q ^ n‖ = 0 := by
      intro n hn
      rw [hvan n hn, norm_zero]
    rw [← hinj.summable_iff hvan']
    convert hE_summable_E hq5 using 1
    funext m
    simp only [Function.comp_apply, hcomp]
  · rw [← hinj.hasSum_iff hvan]
    have h := ev_E hq5
    simp_rw [← pow_mul] at h
    convert h using 1
    funext m
    simp only [Function.comp_apply, hcomp, ← pow_mul]

/-- `dis 4 P = ∑ p(5n+4) X^n` evaluates absolutely in the unit disc: with `s = ‖q‖` and
`t = (4 + s)/5 < 1`, Bernoulli gives `s ≤ t^5`, so `p(5n+4) s^n ≤ t⁻⁴ p(5n+4) t^(5n+4)`, which is
summable by `summable_P` at `t` and `Summable.comp_injective`. -/
theorem hE_summable_dis4P {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n => ‖coeff n (dis 4 P) * q ^ n‖ := by
  set s := ‖q‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg q
  set t : ℝ := (4 + s) / 5 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by rw [ht]; linarith
  have ht5 : s ≤ t ^ 5 := by
    have h := one_add_mul_le_pow (a := (s - 1) / 5) (by linarith) 5
    have h' : t = 1 + (s - 1) / 5 := by rw [ht]; ring
    rw [h']
    push_cast at h
    linarith
  have hsum := (summable_P ht0.le ht1).comp_injective (i := fun n : ℕ => 5 * n + 4)
    (fun a b h => by simp only at h; omega)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hsum.mul_left (t ^ 4)⁻¹)
  simp only [Function.comp_apply, dis, P, coeff_mk, norm_mul, norm_pow, Complex.norm_natCast]
  have h4 : (t ^ 4)⁻¹ * t ^ (5 * n + 4) = (t ^ 5) ^ n := by
    rw [show 5 * n + 4 = 4 + 5 * n by ring, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 4 ht0.ne'),
      pow_mul]
  have hpow : s ^ n ≤ (t ^ 4)⁻¹ * t ^ (5 * n + 4) := by
    rw [h4]
    exact pow_le_pow_left₀ hs0 ht5 n
  calc (Fintype.card (Nat.Partition (5 * n + 4)) : ℝ) * s ^ n
      ≤ (Fintype.card (Nat.Partition (5 * n + 4)) : ℝ) * ((t ^ 4)⁻¹ * t ^ (5 * n + 4)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (t ^ 4)⁻¹ * ((Fintype.card (Nat.Partition (5 * n + 4)) : ℝ) * t ^ (5 * n + 4)) := by ring

/-- The evaluated identity at complex `‖q‖ < 1`. Math: evaluate `formal_main` with `ev_mul`; `E`
and `ex E` evaluate absolutely (coefficients of norm `≤ 1`, `hE_coeff_E_norm_le`), and `dis 4 P`
does by `summable_P` at an `r < 1` with
`‖q‖ ≤ r^5` (`p(5n+4) ‖q‖^n ≤ p(5n+4) r^(5n+4) / r^4`, `Summable.comp_injective`, treat `q = 0`
or pick `r ≥ 1/2`). `ev_E` evaluates `E`, `ev_E` at `q^5` with `tsum_five` and `pow_mul` evaluates
`ex E` to `∏' (1 - q^(5(n+1)))`, and `coeff n (dis 4 P) = p(5n+4)` by `coeff_mk`.
Finished. -/
theorem eval_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition (5 * n + 4)) : ℂ) * q ^ n) *
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 6 = 5 * (∏' n : ℕ, (1 - q ^ (5 * (n + 1)))) ^ 5 := by
  have hE := hE_summable_E hq
  obtain ⟨hXs, hX⟩ := hE_ex_E hq
  have hD := hE_summable_dis4P hq
  have hfm : ∑' n, coeff n (dis 4 P * E ^ 6) * q ^ n =
      ∑' n, coeff n (5 * ex E ^ 5) * q ^ n := by
    rw [formal_main]
  rw [(ev_mul hD (hE_ev_pow hE 6).1).2, (hE_ev_pow hE 6).2, (ev_E hq).tsum_eq] at hfm
  have h5 : ∀ n, coeff n (5 * ex E ^ 5) * q ^ n = 5 * (coeff n (ex E ^ 5) * q ^ n) := by
    intro n
    rw [show (5 : ℂ⟦X⟧) = C (5 : ℂ) from (map_ofNat C 5).symm, coeff_C_mul, mul_assoc]
  simp_rw [h5] at hfm
  rw [tsum_mul_left, (hE_ev_pow hXs 5).2, hX.tsum_eq] at hfm
  have hc : ∀ n, coeff n (dis 4 P) = (Fintype.card (Nat.Partition (5 * n + 4)) : ℂ) := by
    intro n
    simp only [dis, P, coeff_mk]
  simp_rw [hc] at hfm
  exact hfm

end OMA.P_mo_241856

/-- Ramanujan's most beautiful identity, `∑ p(5n+4) q^n = 5 (q^5; q^5)_∞^5 / (q; q)_∞^6` for
complex `‖q‖ < 1`, by the elementary route in the header: pentagonal theorem, Jacobi's identity,
5-dissection, conjugation by fifth roots of unity, then evaluation at `q`. -/
theorem OMA.solution : type_of% @OMA.S_mo_241856.main := by
  intro q hq
  rw [eq_div_iff (pow_ne_zero 6 (OMA.P_mo_241856.euler_ne_zero hq))]
  exact OMA.P_mo_241856.eval_identity hq
