import OMAStatements.S_oeis_a369653
import Mathlib

/-!
# Proof of OEIS A369653: Asymptotic density 4/9 for primorial-base arithmetic derivative mod 3

We prove that the asymptotic mean of the characteristic function testing whether 3 divides
the arithmetic derivative of the primorial-base encoded product is 4/9.

The proof proceeds in four steps:
1. For every prime index `i ≥ 2`, `primeAt i > 3`, so `(jet i m).1` is nonzero in `ZMod 3`,
   and the `ZMod 3` logarithmic derivative `logDeriv i m = (jet i m).2 * ((jet i m).1)⁻¹`
   satisfies the exact additive recurrence
   `logDeriv i m = (m % primeAt i) * (primeAt i)⁻¹ + logDeriv (i + 1) (m / primeAt i)`.
2. Unfolding the first two prime digits `2` and `3` reduces each block of 6 terms
   `∑ r < 6, characteristic (6 * m + r)` to `2 + 1_{logDeriv 2 m = 0} + 1_{logDeriv 2 m = 1}`.
3. Using the primitive cube root of unity `ω = -1/2 + (√3/2) i` and the additive character
   `χ z = ω ^ z.val`, every primorial block of length `P i k = ∏_{j < k} primeAt (i + j)`
   has character sum of exact modulus `1`. Dividing `range M` into blocks of size `P 2 k`
   gives `(1 / M) * ∑_{m < M} χ (logDeriv 2 m) → 0`, hence `logDeriv 2 m` is equidistributed
   in `ZMod 3` with density `1/3` for each residue.
4. Summing blocks of 6 and bounding the remainder yields `average characteristic N → 4/9`.
-/

namespace OMA.S_oeis_a369653

open Finset Filter Topology

noncomputable section

/-! ### Step 1: Primes and the `ZMod 3` logarithmic derivative -/

private lemma primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma primeAt_pos (i : ℕ) : 0 < primeAt i :=
  (primeAt_prime i).pos

private lemma primeAt_two_le (i : ℕ) : 2 ≤ primeAt i :=
  (primeAt_prime i).two_le

private lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma primeAt_zero : primeAt 0 = 2 :=
  Nat.nth_prime_zero_eq_two

private lemma primeAt_one : primeAt 1 = 3 :=
  Nat.nth_prime_one_eq_three

private lemma three_lt_primeAt {i : ℕ} (hi : 2 ≤ i) : 3 < primeAt i := by
  calc 3 = primeAt 1 := primeAt_one.symm
    _ < primeAt i := primeAt_strictMono (by omega)

private lemma primeAt_mod_three_ne_zero {i : ℕ} (hi : 2 ≤ i) : primeAt i % 3 ≠ 0 := by
  intro h
  have hdvd : 3 ∣ primeAt i := Nat.dvd_of_mod_eq_zero h
  have hgt : 3 < primeAt i := three_lt_primeAt hi
  rcases (primeAt_prime i).eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega

private lemma primeAt_zmod3_ne_zero {i : ℕ} (hi : 2 ≤ i) : (primeAt i : ZMod 3) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact primeAt_mod_three_ne_zero hi (Nat.mod_eq_zero_of_dvd h)

private lemma jet_zero (i : ℕ) : jet i 0 = (1, 0) := by
  rw [jet]
  simp

private lemma jet_eq (i n : ℕ) :
    jet i n = prepend (primeAt i) (n % primeAt i) (jet (i + 1) (n / primeAt i)) := by
  by_cases hn : n = 0
  · subst hn
    simp [jet_zero, prepend]
  · rw [jet]
    simp [hn]

private lemma jet_fst_zmod3_ne_zero : ∀ m i : ℕ, 2 ≤ i → ((jet i m).1 : ZMod 3) ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    by_cases hm : m = 0
    · subst hm
      simp [jet_zero]
    · rw [jet_eq, prepend]
      simp only [Nat.cast_mul, Nat.cast_pow]
      have hdiv : m / primeAt i < m :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hm) (primeAt_prime i).one_lt
      have hp : (primeAt i : ZMod 3) ≠ 0 := primeAt_zmod3_ne_zero hi
      have hv : ((jet (i + 1) (m / primeAt i)).1 : ZMod 3) ≠ 0 := ih _ hdiv (i + 1) (by omega)
      exact mul_ne_zero (pow_ne_zero _ hp) hv

private def logDeriv (i m : ℕ) : ZMod 3 :=
  ((jet i m).2 : ZMod 3) * ((jet i m).1 : ZMod 3)⁻¹

private lemma logDeriv_eq {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    logDeriv i m =
      ((m % primeAt i : ℕ) : ZMod 3) * (primeAt i : ZMod 3)⁻¹ +
        logDeriv (i + 1) (m / primeAt i) := by
  unfold logDeriv
  rw [jet_eq i m, prepend]
  set p := primeAt i
  set e := m % p
  set v := jet (i + 1) (m / p)
  have hp : (p : ZMod 3) ≠ 0 := primeAt_zmod3_ne_zero hi
  have hv : (v.1 : ZMod 3) ≠ 0 := jet_fst_zmod3_ne_zero (m / p) (i + 1) (by omega)
  rcases Nat.eq_zero_or_pos e with he | he
  · simp [he]
  · have hpow : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    have hpow' : (p : ZMod 3) ^ e = (p : ZMod 3) * (p : ZMod 3) ^ (e - 1) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod 3) hpow
    have hpe1 : ((p : ZMod 3) ^ (e - 1)) ≠ 0 := pow_ne_zero (e - 1) hp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [hpow']
    field_simp [hp, hv, hpe1]

/-! ### Step 2: Reduction of `characteristic (6 * m + r)` for `r < 6` -/

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  match z with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma jet_zero_six_mul_add (m r : ℕ) (hr : r < 6) :
    jet 0 (6 * m + r) = prepend 2 (r % 2) (prepend 3 (r / 2) (jet 2 m)) := by
  rw [jet_eq 0 (6 * m + r), jet_eq 1 ((6 * m + r) / primeAt 0)]
  rw [primeAt_zero, primeAt_one]
  have h1 : (6 * m + r) % 2 = r % 2 := by omega
  have h2 : (6 * m + r) / 2 % 3 = r / 2 := by omega
  have h3 : (6 * m + r) / 2 / 3 = m := by omega
  rw [h1, h2, h3]

private lemma characteristic_eq_iff (n : ℕ) :
    characteristic n = if ((jet 0 n).2 : ZMod 3) = 0 then 1 else 0 := by
  unfold characteristic
  simp [ZMod.natCast_eq_zero_iff]

private lemma block6_sum (m : ℕ) :
    ∑ r ∈ range 6, characteristic (6 * m + r) =
      2 + (if logDeriv 2 m = 0 then (1 : ℝ) else 0) +
        (if logDeriv 2 m = 1 then (1 : ℝ) else 0) := by
  have hv1 : ((jet 2 m).1 : ZMod 3) ≠ 0 := jet_fst_zmod3_ne_zero m 2 le_rfl
  have hv2 : ((jet 2 m).2 : ZMod 3) = logDeriv 2 m * ((jet 2 m).1 : ZMod 3) := by
    unfold logDeriv
    rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]
  have h0 : characteristic (6 * m + 0) = if logDeriv 2 m = 0 then 1 else 0 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 0 (by omega)]
    simp [prepend, hv2, hv1]
  have h1 : characteristic (6 * m + 1) = if logDeriv 2 m = 1 then 1 else 0 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 1 (by omega)]
    simp only [prepend, Nat.one_mod, Nat.reduceDiv, Nat.sub_self, pow_zero, one_mul, zero_mul,
      pow_one, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hv2]
    have heq :
        ((jet 2 m).1 : ZMod 3) + 2 * (logDeriv 2 m * ((jet 2 m).1 : ZMod 3)) =
          (1 + 2 * logDeriv 2 m) * ((jet 2 m).1 : ZMod 3) := by ring
    rw [heq]
    have hiff : 1 + 2 * logDeriv 2 m = 0 ↔ logDeriv 2 m = 1 := by
      rcases zmod3_cases (logDeriv 2 m) with h | h | h <;> rw [h] <;> decide
    simp [mul_eq_zero, hv1, hiff]
  have h2 : characteristic (6 * m + 2) = 0 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 2 (by omega)]
    simp only [prepend, Nat.reduceMod, Nat.reduceDiv, pow_zero, pow_one, one_mul, zero_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3, hv1]
  have h3 : characteristic (6 * m + 3) = 0 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 3 (by omega)]
    simp only [prepend, Nat.reduceMod, Nat.reduceDiv, pow_one, one_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h3z : (3 : ZMod 3) = 0 := by decide
    have h2z : (2 : ZMod 3) ≠ 0 := by decide
    simp [h3z, h2z, hv1]
  have h4 : characteristic (6 * m + 4) = 1 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 4 (by omega)]
    simp only [prepend, Nat.reduceMod, Nat.reduceDiv, pow_zero, one_mul, zero_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3z : (3 : ZMod 3) = 0 := by decide
    simp [h3z]
  have h5 : characteristic (6 * m + 5) = 1 := by
    rw [characteristic_eq_iff, jet_zero_six_mul_add m 5 (by omega)]
    simp only [prepend, Nat.reduceMod, Nat.reduceDiv, pow_one, one_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3z : (3 : ZMod 3) = 0 := by decide
    simp [h3z]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h0, h1, h2, h3, h4, h5]
  ring

/-! ### Step 3: Primitive cube root of unity and unit-modulus primorial blocks -/

private def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma ω_norm : ‖ω‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [ω]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by
    nlinarith [hsq]
  rw [h1, Real.sqrt_one]

private lemma ω_sq : ω ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, ω]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hsq]
  · simp only [sq, Complex.mul_im, ω]
    ring

private lemma ω_cube : ω ^ 3 = 1 := by
  have h : ω ^ 3 = ω ^ 2 * ω := by ring
  rw [h, ω_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, ω]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hsq]
  · simp only [Complex.mul_im, Complex.one_im, ω]
    ring

private lemma one_add_ω_add_ω_sq : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]
  apply Complex.ext
  · simp [ω]; norm_num
  · simp [ω]

private def χ (z : ZMod 3) : ℂ := ω ^ z.val

private lemma χ_zero : χ 0 = 1 := by
  simp [χ]

private lemma χ_one : χ 1 = ω := by
  change ω ^ (1 : ZMod 3).val = ω
  rw [show (1 : ZMod 3).val = 1 by decide, pow_one]

private lemma χ_two : χ 2 = ω ^ 2 := by
  change ω ^ (2 : ZMod 3).val = ω ^ 2
  rw [show (2 : ZMod 3).val = 2 by decide]

private lemma χ_add (a b : ZMod 3) : χ (a + b) = χ a * χ b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp [χ_zero]
  · simp [χ_zero]
  · simp [χ_zero]
  · simp [χ_zero]
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, χ_one, χ_two]; ring
  · rw [show (1 + 2 : ZMod 3) = 0 by decide, χ_zero, χ_one, χ_two]
    exact (show ω * ω ^ 2 = 1 by rw [← pow_succ', ω_cube]).symm
  · simp [χ_zero]
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, χ_zero, χ_one, χ_two]
    exact (show ω ^ 2 * ω = 1 by rw [← pow_succ, ω_cube]).symm
  · rw [show (2 + 2 : ZMod 3) = 1 by decide, χ_one, χ_two]
    have : ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
    rw [this, ω_cube, one_mul]

private lemma χ_norm (z : ZMod 3) : ‖χ z‖ = 1 := by
  rw [χ, norm_pow, ω_norm, one_pow]

private lemma indicator_eq_χ_re (z a : ZMod 3) :
    (if z = a then (1 : ℝ) else 0) = 1 / 3 + 2 / 3 * (χ (z - a)).re := by
  rcases zmod3_cases z with rfl | rfl | rfl <;> rcases zmod3_cases a with rfl | rfl | rfl
  · simp [χ_zero]; norm_num
  · rw [if_neg (by decide), show (0 - 1 : ZMod 3) = 2 by decide, χ_two, ω_sq]; norm_num
  · rw [if_neg (by decide), show (0 - 2 : ZMod 3) = 1 by decide, χ_one]; simp [ω]; norm_num
  · rw [if_neg (by decide), show (1 - 0 : ZMod 3) = 1 by decide, χ_one]; simp [ω]; norm_num
  · simp [χ_zero]; norm_num
  · rw [if_neg (by decide), show (1 - 2 : ZMod 3) = 2 by decide, χ_two, ω_sq]; norm_num
  · rw [if_neg (by decide), show (2 - 0 : ZMod 3) = 2 by decide, χ_two, ω_sq]; norm_num
  · rw [if_neg (by decide), show (2 - 1 : ZMod 3) = 1 by decide, χ_one]; simp [ω]; norm_num
  · simp [χ_zero]; norm_num

private lemma χ_sum_three_mul (u : ZMod 3) (hu : u ≠ 0) (q : ℕ) :
    ∑ e ∈ range (3 * q), χ ((e : ZMod 3) * u) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : 3 * (q + 1) = 3 * q + 3 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have h0 : ((3 * q : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      simp [h3]
    have h1 : ((3 * q + 1 : ℕ) : ZMod 3) = 1 := by
      rw [Nat.cast_add, h0, zero_add, Nat.cast_one]
    have h2 : ((3 * q + 2 : ℕ) : ZMod 3) = 2 := by
      rw [Nat.cast_add, h0, zero_add, Nat.cast_ofNat]
    rw [h0, h1, h2, zero_mul, one_mul, χ_zero]
    rcases zmod3_cases u with rfl | rfl | rfl
    · exact absurd rfl hu
    · rw [mul_one, χ_one, χ_two, one_add_ω_add_ω_sq]
    · have h22 : (2 * 2 : ZMod 3) = 1 := by decide
      rw [h22, χ_two, χ_one]
      linear_combination one_add_ω_add_ω_sq

private lemma norm_χ_sum_prime {i : ℕ} (hi : 2 ≤ i) :
    ‖∑ e ∈ range (primeAt i), χ ((e : ZMod 3) * (primeAt i : ZMod 3)⁻¹)‖ = 1 := by
  set p := primeAt i
  set u : ZMod 3 := (p : ZMod 3)⁻¹
  have hp : (p : ZMod 3) ≠ 0 := primeAt_zmod3_ne_zero hi
  have hu : u ≠ 0 := inv_ne_zero hp
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hne := primeAt_mod_three_ne_zero hi
    omega
  have hdiv : 3 * (p / 3) + p % 3 = p := Nat.div_add_mod p 3
  have hq0 : ((3 * (p / 3) : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_mul]
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3]
  rcases hmod with h1 | h2
  · rw [← hdiv, h1, Finset.sum_range_succ, χ_sum_three_mul u hu, zero_add, hq0, zero_mul,
      χ_zero, norm_one]
  · rw [← hdiv, h2, Finset.sum_range_succ, Finset.sum_range_succ, χ_sum_three_mul u hu, zero_add,
      hq0, zero_mul, χ_zero]
    have hq1 : ((3 * (p / 3) + 1 : ℕ) : ZMod 3) = 1 := by
      rw [Nat.cast_add, hq0, zero_add, Nat.cast_one]
    rw [hq1, one_mul]
    rcases zmod3_cases u with hu0 | hu1 | hu2
    · exact absurd hu0 hu
    · rw [hu1, χ_one]
      have hval : 1 + ω = -(ω ^ 2) := by linear_combination one_add_ω_add_ω_sq
      rw [hval, norm_neg, norm_pow, ω_norm, one_pow]
    · rw [hu2, χ_two]
      have hval : 1 + ω ^ 2 = -ω := by linear_combination one_add_ω_add_ω_sq
      rw [hval, norm_neg, ω_norm]

private def primorial (i k : ℕ) : ℕ :=
  ∏ j ∈ range k, primeAt (i + j)

private lemma primorial_zero (i : ℕ) : primorial i 0 = 1 := by
  simp [primorial]

private lemma primorial_succ (i k : ℕ) :
    primorial i (k + 1) = primeAt i * primorial (i + 1) k := by
  unfold primorial
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  omega

private lemma two_pow_le_primorial (i k : ℕ) : 2 ^ k ≤ primorial i k := by
  induction k generalizing i with
  | zero => simp [primorial_zero]
  | succ k ih =>
    rw [pow_succ', primorial_succ]
    exact Nat.mul_le_mul (primeAt_two_le i) (ih (i + 1))

private lemma primorial_pos (i k : ℕ) : 0 < primorial i k :=
  lt_of_lt_of_le (by positivity) (two_pow_le_primorial i k)

private lemma norm_block_sum :
    ∀ k i q : ℕ, 2 ≤ i →
      ‖∑ m ∈ Ico (q * primorial i k) ((q + 1) * primorial i k), χ (logDeriv i m)‖ = 1 := by
  intro k
  induction k with
  | zero =>
    intro i q _
    simp [primorial_zero, χ_norm]
  | succ k ih =>
    intro i q hi
    set p := primeAt i
    set P' := primorial (i + 1) k
    have hp_pos : 0 < p := primeAt_pos i
    rw [primorial_succ]
    have hbij :
        ∑ m ∈ Ico (q * (p * P')) ((q + 1) * (p * P')), χ (logDeriv i m) =
          ∑ x ∈ Ico (q * P') ((q + 1) * P') ×ˢ range p,
            χ (logDeriv i (p * x.1 + x.2)) := by
      symm
      refine Finset.sum_nbij' (fun x : ℕ × ℕ => p * x.1 + x.2) (fun m => (m / p, m % p))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        rcases hx with ⟨⟨h1, h2⟩, h3⟩
        constructor
        · calc q * (p * P') = p * (q * P') := by ring
            _ ≤ p * x.1 := Nat.mul_le_mul_left p h1
            _ ≤ p * x.1 + x.2 := Nat.le_add_right _ _
        · calc p * x.1 + x.2 < p * x.1 + p := Nat.add_lt_add_left h3 _
            _ = p * (x.1 + 1) := by ring
            _ ≤ p * ((q + 1) * P') := Nat.mul_le_mul_left p h2
            _ = (q + 1) * (p * P') := by ring
      · intro m hm
        simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hm ⊢
        rcases hm with ⟨h1, h2⟩
        refine ⟨⟨?_, ?_⟩, Nat.mod_lt m hp_pos⟩
        · rw [Nat.le_div_iff_mul_le hp_pos]
          linarith
        · rw [Nat.div_lt_iff_lt_mul hp_pos]
          linarith
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_range] at hx
        ext
        · dsimp only
          rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hx.2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx.2]
      · intro m _
        exact Nat.div_add_mod m p
      · intro _ _
        rfl
    rw [hbij]
    have hfactor :
        ∑ x ∈ Ico (q * P') ((q + 1) * P') ×ˢ range p, χ (logDeriv i (p * x.1 + x.2)) =
          (∑ m' ∈ Ico (q * P') ((q + 1) * P'), χ (logDeriv (i + 1) m')) *
            (∑ e ∈ range p, χ ((e : ZMod 3) * (p : ZMod 3)⁻¹)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mem_range] at he
      rw [logDeriv_eq hi (p * m' + e)]
      have hmod : (p * m' + e) % p = e := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have hdiv : (p * m' + e) / p = m' := by
        rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt he, add_zero]
      rw [hmod, hdiv, χ_add, mul_comm]
    rw [hfactor, norm_mul, ih (i + 1) q (by omega), norm_χ_sum_prime hi, one_mul]

private lemma sum_range_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ range b, f m = (∑ m ∈ range a, f m) + ∑ m ∈ Ico a b, f m := by
  simp only [← Nat.Ico_zero_eq_range]
  exact (Finset.sum_Ico_consecutive f (Nat.zero_le a) h).symm

private lemma norm_range_blocks_le (k q : ℕ) :
    ‖∑ m ∈ range (q * primorial 2 k), χ (logDeriv 2 m)‖ ≤ (q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    set P := primorial 2 k
    have hle : q * P ≤ (q + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ q)
    rw [sum_range_split (fun m => χ (logDeriv 2 m)) hle]
    calc ‖(∑ m ∈ range (q * P), χ (logDeriv 2 m)) +
            ∑ m ∈ Ico (q * P) ((q + 1) * P), χ (logDeriv 2 m)‖
        ≤ ‖∑ m ∈ range (q * P), χ (logDeriv 2 m)‖ +
            ‖∑ m ∈ Ico (q * P) ((q + 1) * P), χ (logDeriv 2 m)‖ := norm_add_le _ _
      _ ≤ (q : ℝ) + 1 := by
          rw [norm_block_sum k 2 q le_rfl]
          linarith
      _ = ((q + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma norm_range_sum_le (k M : ℕ) :
    ‖∑ m ∈ range M, χ (logDeriv 2 m)‖ ≤ (M : ℝ) / (primorial 2 k : ℝ) + (primorial 2 k : ℝ) := by
  set P := primorial 2 k
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (primorial_pos 2 k)
  set q := M / P
  have hqP_le : q * P ≤ M := by
    rw [mul_comm]
    exact Nat.mul_div_le M P
  rw [sum_range_split (fun m => χ (logDeriv 2 m)) hqP_le]
  have hrem : ‖∑ m ∈ Ico (q * P) M, χ (logDeriv 2 m)‖ ≤ (P : ℝ) := by
    calc ‖∑ m ∈ Ico (q * P) M, χ (logDeriv 2 m)‖
        ≤ ∑ m ∈ Ico (q * P) M, ‖χ (logDeriv 2 m)‖ := norm_sum_le _ _
      _ = ((M - q * P : ℕ) : ℝ) := by simp [χ_norm]
      _ ≤ (P : ℝ) := by
          have hlt : M - q * P < P := by
            have hmod : M % P < P := Nat.mod_lt M (primorial_pos 2 k)
            have hdm : q * P + M % P = M := by
              rw [mul_comm]
              exact Nat.div_add_mod M P
            omega
          exact_mod_cast le_of_lt hlt
  have hq_le : (q : ℝ) ≤ (M : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ hP_pos]
    exact_mod_cast hqP_le
  calc ‖(∑ m ∈ range (q * P), χ (logDeriv 2 m)) +
          ∑ m ∈ Ico (q * P) M, χ (logDeriv 2 m)‖
      ≤ ‖∑ m ∈ range (q * P), χ (logDeriv 2 m)‖ +
          ‖∑ m ∈ Ico (q * P) M, χ (logDeriv 2 m)‖ := norm_add_le _ _
    _ ≤ (q : ℝ) + (P : ℝ) := add_le_add (norm_range_blocks_le k q) hrem
    _ ≤ (M : ℝ) / (P : ℝ) + (P : ℝ) := by linarith

private lemma tendsto_χ_average :
    Tendsto (fun M : ℕ => (∑ m ∈ range M, χ (logDeriv 2 m)) / (M : ℂ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 / ε : ℝ) < (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    refine ⟨k, lt_of_lt_of_le hk ?_⟩
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := k))
  set P := primorial 2 k
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (primorial_pos 2 k)
  have hP_ge : (2 : ℝ) ^ k ≤ (P : ℝ) := by
    exact_mod_cast two_pow_le_primorial 2 k
  have h1 : 1 / (P : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hP_pos]
    have h2 : 2 < ε * (P : ℝ) := by
      have : 2 / ε < (P : ℝ) := lt_of_lt_of_le hk hP_ge
      rw [div_lt_iff₀ hε] at this
      linarith
    linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (P : ℝ) / ε)
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_trans (le_max_right _ _) hM
    exact_mod_cast this
  have hM_gt : 2 * (P : ℝ) / ε < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left _ _) hM)
  have h2 : (P : ℝ) / (M : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hM_pos]
    rw [div_lt_iff₀ hε] at hM_gt
    linarith
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  calc ‖∑ m ∈ range M, χ (logDeriv 2 m)‖ / (M : ℝ)
      ≤ ((M : ℝ) / (P : ℝ) + (P : ℝ)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (norm_range_sum_le k M) (le_of_lt hM_pos)
    _ = 1 / (P : ℝ) + (P : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hP_pos]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private def countRes (a : ZMod 3) (M : ℕ) : ℝ :=
  ∑ m ∈ range M, if logDeriv 2 m = a then (1 : ℝ) else 0

private lemma tendsto_countRes_div (a : ZMod 3) :
    Tendsto (fun M : ℕ => countRes a M / (M : ℝ)) atTop (nhds (1 / 3 : ℝ)) := by
  have hre :
      Tendsto
        (fun M : ℕ =>
          (1 / 3 : ℝ) +
            (2 / 3 : ℝ) *
              (χ (-a) * ((∑ m ∈ range M, χ (logDeriv 2 m)) / (M : ℂ))).re)
        atTop (nhds (1 / 3 : ℝ)) := by
    have hmul :
        Tendsto
          (fun M : ℕ => χ (-a) * ((∑ m ∈ range M, χ (logDeriv 2 m)) / (M : ℂ)))
          atTop (nhds 0) := by
      simpa using tendsto_χ_average.const_mul (χ (-a))
    have hre0 :
        Tendsto
          (fun M : ℕ =>
            (χ (-a) * ((∑ m ∈ range M, χ (logDeriv 2 m)) / (M : ℂ))).re)
          atTop (nhds 0) := by
      have hcomp := (Complex.continuous_re.tendsto 0).comp hmul
      rw [Complex.zero_re] at hcomp
      exact hcomp
    have hadd := tendsto_const_nhds (x := (1 / 3 : ℝ)).add (hre0.const_mul (2 / 3 : ℝ))
    simpa only [mul_zero, add_zero] using hadd
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hsum :
      countRes a M =
        (M : ℝ) / 3 +
          (2 / 3 : ℝ) * (χ (-a) * ∑ m ∈ range M, χ (logDeriv 2 m)).re := by
    unfold countRes
    have h1 :
        ∑ m ∈ range M, (if logDeriv 2 m = a then (1 : ℝ) else 0) =
          ∑ m ∈ range M, (1 / 3 + 2 / 3 * (χ (logDeriv 2 m - a)).re) := by
      apply Finset.sum_congr rfl
      intro m _
      exact indicator_eq_χ_re (logDeriv 2 m) a
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 :
        ∑ m ∈ range M, (χ (logDeriv 2 m - a)).re =
          (χ (-a) * ∑ m ∈ range M, χ (logDeriv 2 m)).re := by
      rw [← Complex.re_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [sub_eq_add_neg, χ_add, mul_comm]
    rw [h2]
    ring
  rw [hsum]
  have hdiv :
      (χ (-a) * ((∑ m ∈ range M, χ (logDeriv 2 m)) / (M : ℂ))).re =
        (χ (-a) * ∑ m ∈ range M, χ (logDeriv 2 m)).re / (M : ℝ) := by
    rw [← mul_div_assoc]
    change ((χ (-a) * ∑ m ∈ range M, χ (logDeriv 2 m)) / ((M : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re]
  rw [hdiv]
  field_simp [hM_ne]

/-! ### Step 4: Summing blocks of 6 and concluding `average characteristic N → 4 / 9` -/

private lemma characteristic_nonneg (n : ℕ) : 0 ≤ characteristic n := by
  unfold characteristic
  split_ifs <;> norm_num

private lemma characteristic_le_one (n : ℕ) : characteristic n ≤ 1 := by
  unfold characteristic
  split_ifs <;> norm_num

private lemma partialSum_six_mul (M : ℕ) :
    partialSum characteristic (6 * M) = 2 * (M : ℝ) + countRes 0 M + countRes 1 M := by
  unfold partialSum
  have hbij :
      ∑ j ∈ range (6 * M), characteristic j =
        ∑ x ∈ range M ×ˢ range 6, characteristic (6 * x.1 + x.2) := by
    symm
    refine Finset.sum_nbij' (fun x : ℕ × ℕ => 6 * x.1 + x.2) (fun j => (j / 6, j % 6))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
    · intro j hj
      simp only [Finset.mem_product, Finset.mem_range] at hj ⊢
      omega
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx
      ext <;> omega
    · intro j _
      omega
    · intro _ _
      rfl
  rw [hbij, Finset.sum_product]
  have hstep :
      ∑ m ∈ range M, ∑ r ∈ range 6, characteristic (6 * m + r) =
        ∑ m ∈ range M,
          (2 + (if logDeriv 2 m = 0 then (1 : ℝ) else 0) +
            (if logDeriv 2 m = 1 then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro m _
    exact block6_sum m
  rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  unfold countRes
  ring

private lemma tendsto_div_six_div :
    Tendsto (fun N : ℕ => ((N / 6 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / 6 : ℝ)) := by
  have hlim : Tendsto (fun N : ℕ => (1 / 6 : ℝ) - ((N % 6 : ℕ) : ℝ) / (6 * (N : ℝ)))
      atTop (nhds (1 / 6 : ℝ)) := by
    have hrem : Tendsto (fun N : ℕ => ((N % 6 : ℕ) : ℝ) / (6 * (N : ℝ))) atTop (nhds 0) := by
      refine squeeze_zero (g := fun N : ℕ => 1 / (N : ℝ)) (fun N => by positivity) (fun N => ?_) ?_
      · by_cases hN : N = 0
        · subst hN; simp
        · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          have hlt : ((N % 6 : ℕ) : ℝ) ≤ 6 := by
            exact_mod_cast le_of_lt (Nat.mod_lt N (by omega))
          rw [div_le_div_iff₀ (by positivity) hN_pos]
          nlinarith
      · exact tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.sub hrem
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hdm : 6 * ((N / 6 : ℕ) : ℝ) + ((N % 6 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N 6
  field_simp [hN_ne]
  linarith

private lemma tendsto_div_six_atTop : Tendsto (fun N : ℕ => N / 6) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨6 * b, fun N hN => ?_⟩
  omega

private lemma main_proof : Tendsto (average characteristic) atTop (nhds (4 / 9)) := by
  have h0 : Tendsto (fun N : ℕ => countRes 0 (N / 6) / ((N / 6 : ℕ) : ℝ))
      atTop (nhds (1 / 3 : ℝ)) :=
    (tendsto_countRes_div 0).comp tendsto_div_six_atTop
  have h1 : Tendsto (fun N : ℕ => countRes 1 (N / 6) / ((N / 6 : ℕ) : ℝ))
      atTop (nhds (1 / 3 : ℝ)) :=
    (tendsto_countRes_div 1).comp tendsto_div_six_atTop
  have herr :
      Tendsto (fun N : ℕ => (∑ j ∈ Ico (6 * (N / 6)) N, characteristic j) / (N : ℝ))
        atTop (nhds 0) := by
    refine squeeze_zero (g := fun N : ℕ => 6 / (N : ℝ)) (fun N => ?_) (fun N => ?_) ?_
    · exact div_nonneg (Finset.sum_nonneg fun j _ => characteristic_nonneg j) (Nat.cast_nonneg N)
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      calc ∑ j ∈ Ico (6 * (N / 6)) N, characteristic j
          ≤ ∑ _j ∈ Ico (6 * (N / 6)) N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => characteristic_le_one j
        _ = ((N - 6 * (N / 6) : ℕ) : ℝ) := by simp
        _ ≤ 6 := by
            have : N - 6 * (N / 6) < 6 := by omega
            exact_mod_cast le_of_lt this
    · have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 : ℝ)
      simpa only [mul_one_div, mul_zero] using h
  have hmain :
      Tendsto
        (fun N : ℕ =>
          (((N / 6 : ℕ) : ℝ) / (N : ℝ)) *
              (2 + countRes 0 (N / 6) / ((N / 6 : ℕ) : ℝ) +
                countRes 1 (N / 6) / ((N / 6 : ℕ) : ℝ)) +
            (∑ j ∈ Ico (6 * (N / 6)) N, characteristic j) / (N : ℝ))
        atTop (nhds ((1 / 6 : ℝ) * (2 + 1 / 3 + 1 / 3) + 0)) :=
    (tendsto_div_six_div.mul ((tendsto_const_nhds.add h0).add h1)).add herr
  have hval : (1 / 6 : ℝ) * (2 + 1 / 3 + 1 / 3) + 0 = 4 / 9 := by norm_num
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hM_ne : ((N / 6 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N / 6 ≠ 0 by omega)
  have hle : 6 * (N / 6) ≤ N := Nat.mul_div_le N 6
  have hsplit :
      partialSum characteristic N =
        partialSum characteristic (6 * (N / 6)) +
          ∑ j ∈ Ico (6 * (N / 6)) N, characteristic j :=
    sum_range_split characteristic hle
  unfold average
  rw [hsplit, partialSum_six_mul]
  field_simp [hN_ne, hM_ne]

end
end OMA.S_oeis_a369653

theorem OMA.solution : type_of% @OMA.S_oeis_a369653.main :=
  OMA.S_oeis_a369653.main_proof
