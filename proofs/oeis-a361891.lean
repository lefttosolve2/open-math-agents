import OMAStatements.S_oeis_a361891

-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Shorter proof of oeis-a361891. Original solution by @tchayen, statement by @azmiozgen.
-- SPDX-License-Identifier: Apache-2.0

/-!
The cyclotomic factorization and specialization are adapted from @tchayen's proof.
https://github.com/lefttosolve2/open-math-agents/blob/7b55b2c2b5b274c299c86dd1d67f404f76a90029/proofs/oeis-a361891.lean

Each block is palindromic up to a tail of zeros. We can prove this without
computing the block's scale factor. Subtracting a telescoping difference leaves
an antisymmetric expression that vanishes on the axes for every odd exponent.
-/

namespace OMA.P_oeis_a361891

open Polynomial Finset OMA.S_oeis_a361891

noncomputable section

private def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp [qBinom, qBinom_eq_zero_of_lt (by omega : n < k),
        qBinom_eq_zero_of_lt (by omega : n < k + 1)]

private lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

private lemma eval_one_qBinom : ∀ n k : ℕ, (qBinom n k).eval 1 = (n.choose k : ℤ)
  | _, 0 => by simp [qBinom]
  | 0, _ + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
      simp [qBinom, eval_one_qBinom n (k + 1), eval_one_qBinom n k, Nat.choose_succ_succ, add_comm]

private def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

private def qFact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qInt (i + 1)

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ h => by
    have := congr_arg (Polynomial.eval 1) h; simp [qInt] at this; omega

private lemma qFact_mul_qBinom :
    ∀ n k : ℕ, k ≤ n → qFact k * qFact (n - k) * qBinom n k = qFact n
  | n, 0, _ => by simp [qFact, qBinom]
  | 0, _ + 1, hk => by omega
  | n + 1, k + 1, hk => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq]; simp [qBinom_self, qFact]
      · have ih1 := qFact_mul_qBinom n (k + 1) (by omega)
        have ih2 := qFact_mul_qBinom n k (by omega)
        have hfk : qFact (k + 1) = qFact k * qInt (k + 1) := prod_range_succ _ k
        have hfnk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          rw [show n - k = n - (k + 1) + 1 by omega]; exact prod_range_succ _ _
        have hfn1 : qFact (n + 1) = qFact n * qInt (n + 1) := prod_range_succ _ n
        have hadd : qInt (n - k) + X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          have hq : ∀ a b, qInt (a + b) = qInt a + X ^ a * qInt b := fun a b => by
            simp only [qInt, sum_range_add, Finset.mul_sum, pow_add]
          rw [← hq, show n - k + (k + 1) = n + 1 by omega]
        rw [show n + 1 - (k + 1) = n - k by omega, qBinom]
        linear_combination qInt (n - k) * ih1 + X ^ (n - k) * qInt (k + 1) * ih2
          + qFact (k + 1) * qBinom n (k + 1) * hfnk
          + X ^ (n - k) * qFact (n - k) * qBinom n k * hfk
          + qFact n * hadd - hfn1

private lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qFact_mul_qBinom n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h1
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k)))
    (by linear_combination h1 - qFact_mul_qBinom n k hk)

private lemma qFact_eq_prod_cyclotomic :
    ∀ N : ℕ, qFact N = ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d)
  | 0 => by simp [qFact]
  | N + 1 => by
      rw [qFact, prod_range_succ, ← qFact, qFact_eq_prod_cyclotomic N,
        show qInt (N + 1) = ∏ d ∈ (N + 1).divisors.erase 1, cyclotomic d ℤ from
          (prod_cyclotomic_eq_geom_sum (Nat.succ_pos N) ℤ).symm]
      have hsub : (N + 1).divisors.erase 1 = (Icc 2 (N + 1)).filter (· ∣ N + 1) := by
        ext d; simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc]
        exact ⟨fun ⟨h1, hd, _⟩ => ⟨⟨by have := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos N); omega,
          Nat.le_of_dvd (Nat.succ_pos N) hd⟩, hd⟩, fun ⟨⟨h2, _⟩, hd⟩ => ⟨by omega, hd, by omega⟩⟩
      have hext : ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d) =
          ∏ d ∈ Icc 2 (N + 1), cyclotomic d ℤ ^ (N / d) :=
        Finset.prod_subset (Icc_subset_Icc_right (Nat.le_succ N)) fun d hd hnot => by
          simp only [mem_Icc] at hd hnot
          rw [show d = N + 1 by omega, Nat.div_eq_of_lt (Nat.lt_succ_self N), pow_zero]
      rw [hsub, hext, Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Nat.succ_div]
      split_ifs <;> simp [pow_succ]

private lemma qBinom_eq_prod_cyclotomic (n m : ℕ) (hm : m ≤ n) :
    qBinom n m = ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
  have hext : ∀ k ≤ n, qFact k = ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (k / d) := fun k hk => by
    rw [qFact_eq_prod_cyclotomic k]
    exact Finset.prod_subset (Icc_subset_Icc_right hk) fun d hd hnot => by
      simp only [mem_Icc] at hd hnot
      rw [Nat.div_eq_of_lt (by omega : k < d), pow_zero]
  have h1 : qFact m * qFact (n - m) *
      ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ = qFact n := by
    rw [hext m hm, hext (n - m) (Nat.sub_le n m), qFact_eq_prod_cyclotomic n,
      Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
    have hdiv := Nat.add_div hd0 (a := m) (b := n - m)
    rw [Nat.add_sub_cancel' hm] at hdiv
    have hiff : d ≤ m % d + (n - m) % d ↔ n % d < m % d := by
      have h1 := Nat.div_add_mod m d; have h2 := Nat.div_add_mod (n - m) d
      have h3 := Nat.div_add_mod n d; have hmn := Nat.add_sub_cancel' hm
      have := Nat.mod_lt m hd0; have := Nat.mod_lt (n - m) hd0; have := Nat.mod_lt n hd0
      rw [hdiv, mul_add, mul_add] at h3
      split_ifs at h3 with h
      · exact iff_of_true h (by omega)
      · exact iff_of_false h (by omega)
    rw [hdiv, if_congr hiff rfl rfl]
    split_ifs <;> simp [pow_add, pow_succ]
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero m) (qFact_ne_zero (n - m)))
    ((qFact_mul_qBinom n m hm).trans h1.symm)

private def row (ζ : ℂ) (n k : ℕ) := (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ

private lemma vanish {ζ : ℂ} {d n k : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d)
    (h : n % d < k % d) : row ζ n k = 0 := by
  unfold row
  rcases le_or_gt k n with hk | hk
  · have hn : d ≤ n := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (hk.trans_lt hlt)] at h
      omega
    obtain ⟨Q, hQ⟩ : cyclotomic d ℤ ∣ qBinom n k := by
      rw [qBinom_eq_prod_cyclotomic n k hk]
      exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hn⟩, h⟩)
    rw [hQ, eval₂_mul, ← eval_map, map_cyclotomic_int]
    exact mul_eq_zero_of_left (hζ.isRoot_cyclotomic (by omega)) _
  · rw [qBinom_eq_zero_of_lt hk, eval₂_zero]

/-- At a primitive root the first s + 1 entries of each block are a scalar
multiple of row s. The remaining entries vanish. Pascal's rule advances
through just s rows, and the zero at the end of the preceding block
keeps the first entry fixed. -/
private lemma block {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d)
    (q j s : ℕ) (hs : s < d) (i : ℕ) (hi : i < d) :
    row ζ (d * q + s) (d * j + i) = row ζ (d * q) (d * j) * row ζ s i := by
  by_cases hj : q < j
  · have h := Nat.mul_le_mul_left d hj
    rw [Nat.mul_succ] at h
    simp [row, qBinom_eq_zero_of_lt (show d * q + s < d * j + i by omega),
      qBinom_eq_zero_of_lt (show d * q < d * j by omega)]
  induction s generalizing i with
  | zero =>
    cases i with
    | zero => simp [row, qBinom]
    | succ i =>
      rw [vanish hd hζ (by rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]; simp)]
      simp [row, qBinom]
  | succ s ih =>
    cases i with
    | zero =>
      change row ζ (d * q + s + 1) (d * j) = _
      have h : row ζ (d * q + s + 1) (d * j) = row ζ (d * q + s) (d * j) := by
        cases j with
        | zero => simp [row, qBinom]
        | succ j =>
          have hv : row ζ (d * q + s) (d * j + (d - 1)) = 0 := by
            apply vanish hd hζ
            rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s < d),
              Nat.mod_eq_of_lt (by omega : d - 1 < d)]
            omega
          rw [show d * (j + 1) = d * j + (d - 1) + 1 by rw [Nat.mul_succ]; omega]
          simp only [row, qBinom, eval₂_add, eval₂_mul] at hv ⊢
          rw [hv, mul_zero, add_zero]
      rw [h]
      simpa [row, qBinom] using ih (by omega) 0 (by omega)
    | succ i =>
      by_cases h : s < i
      · rw [vanish hd hζ (by rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hs,
          Nat.mod_eq_of_lt hi]; omega)]
        simp [row, qBinom_eq_zero_of_lt (by omega : s + 1 < i + 1)]
      have he : d * q + s - (d * j + i) = d * (q - j) + (s - i) := by
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left d (show j ≤ q by omega)
        omega
      have step (n k : ℕ) :
          row ζ (n + 1) (k + 1) = row ζ n (k + 1) + ζ ^ (n - k) * row ζ n k := by
        simp only [row, qBinom, eval₂_add, eval₂_mul, eval₂_X_pow]
      change row ζ (d * q + s + 1) (d * j + i + 1) = _
      rw [step, step s i, Nat.add_assoc (d * j) i 1,
        ih (by omega) _ hi, ih (by omega) i (by omega), he, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, one_mul]
      ring

private def ballot (n m p : ℕ) : ℤ[X] :=
  (∑ k ∈ range m, (qBinom n (k + 1) - qBinom n k) ^ p) + 1

private lemma ballot_zero {ζ : ℂ} {d n m p : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d)
    (hmod : n % d < m % d) (hp : Odd p) :
    (ballot n m p).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  have hp0 : p ≠ 0 := by obtain ⟨k, hk⟩ := hp; omega
  have hd0 : 0 < d := by omega
  let c := row ζ n
  let s := n % d
  have hs : s + 1 < d := by have := Nat.mod_lt m hd0; unfold s; omega
  -- Subtract the telescoping part so that crossing a zero costs nothing.
  let g (x y : ℂ) := (x - y) ^ p - (x ^ p - y ^ p)
  have antisymm (x y : ℂ) : -g x y = g y x := by
    unfold g
    rw [show y - x = -(x - y) by ring, hp.neg_pow]
    ring
  have pal (j r : ℕ) (hr : r ≤ s) : c (d * j + (s - r)) = c (d * j + r) := by
    have hc (i : ℕ) (hi : i < d) :
        c (d * j + i) = row ζ (d * (n / d)) (d * j) * row ζ s i := by
      simpa only [s, c, Nat.div_add_mod] using block hd hζ (n / d) j s (by omega) i hi
    rw [hc _ (by omega), hc _ (by omega)]
    simp only [row, qBinom_symm s r hr]
  have zero (j i : ℕ) (hi : s < i) (hi' : i < d) : c (d * j + i) = 0 :=
    vanish hd hζ (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi']; exact hi)
  let f (k : ℕ) := g (c (k + 1)) (c k)
  -- The zero tail contributes nothing. Reflection cancels the other pairs.
  have cancel (j L : ℕ) (hL : s ≤ L) (hLd : L ≤ d) :
      ∑ i ∈ range L, f (d * j + i) = 0 := by
    have tail (i : ℕ) (hi : i ∈ range L) (hi' : i ∉ range s) : f (d * j + i) = 0 := by
      simp only [mem_range] at hi hi'
      unfold f
      rcases eq_or_lt_of_le (show s ≤ i by omega) with he | he
      · rw [Nat.add_assoc, zero j (i + 1) (by omega) (by omega)]
        simp [g, hp.neg_pow, zero_pow hp0]
      · simp [g, zero j i he (by omega), zero_pow hp0]
    rw [← sum_subset (range_mono hL) tail]
    apply neg_eq_self.mp
    rw [← sum_neg_distrib]
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [antisymm, Nat.add_assoc, Nat.add_assoc (d * j) (s - 1 - i),
      show s - 1 - i + 1 = s - i by omega, show s - 1 - i = s - (i + 1) by omega,
      pal j i (by omega), pal j (i + 1) (by omega)]
  -- The last, possibly incomplete, block already includes all s pairs.
  have full (q : ℕ) : ∑ k ∈ range (d * q), f k = 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, sum_range_add, ih, zero_add, cancel q d (by omega) le_rfl]
  have hf : ∑ k ∈ range m, f k = 0 := by
    rw [← Nat.div_add_mod m d, sum_range_add, full, zero_add]
    exact cancel _ _ hmod.le (Nat.mod_lt _ hd0).le
  -- The remaining telescope runs from 1 down to the zero at index m.
  have ht := sum_range_sub (fun k => c k ^ p) m
  have hc : c 0 = 1 := by simp [c, row, qBinom]
  rw [show c m = 0 from vanish hd hζ hmod, zero_pow hp0, hc, one_pow, zero_sub] at ht
  unfold f g at hf
  rw [sum_sub_distrib, ht, sub_neg_eq_add] at hf
  simpa only [ballot, eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_sub, eval₂_one, c, row] using hf

/-- Every odd power works, and the sum can end at any m ≤ n. -/
theorem odd_ballot (n m p : ℕ) (hm : m ≤ n) (hp : Odd p) :
    (n.choose m : ℤ) ∣ ∑ k ∈ range (m + 1),
      ((n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ)) ^ p := by
  have hmon : (qBinom n m).Monic := by
    rw [qBinom_eq_prod_cyclotomic n m hm]
    exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ
  have hrat : (qBinom n m).map (Int.castRingHom ℚ) ∣ (ballot n m p).map (Int.castRingHom ℚ) := by
    rw [qBinom_eq_prod_cyclotomic n m hm, Polynomial.map_prod]
    simp_rw [map_cyclotomic_int]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hne => cyclotomic.isCoprime_rat hne) fun d hd => ?_
    simp only [mem_filter, mem_Icc] at hd
    have hζ := Complex.isPrimitiveRoot_exp d (by omega)
    rw [cyclotomic_eq_minpoly_rat hζ (by omega)]
    apply minpoly.dvd ℚ
    rw [aeval_def, eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext; simp]
    exact ballot_zero hd.1.1 hζ hd.2 hp
  -- Divide over the integers using the monic divisor, then evaluate at 1.
  have hpoly : qBinom n m ∣ ballot n m p := by
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hmon,
      modByMonic_eq_zero_iff_dvd (hmon.map _)]
    exact hrat
  obtain ⟨Q, hQ⟩ := hpoly
  refine ⟨Q.eval 1, ?_⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  rw [sum_range_succ']
  simpa [ballot, eval_finsetSum, eval_one_qBinom] using hev

theorem odd_power (p : ℕ) (hp : Odd p) (n : ℕ) : S 1 n ∣ S p n := by
  have h : S 1 n = (n.choose (n / 2) : ℤ) := by
    rw [S, sum_range_succ']
    simpa using congrArg (fun z : ℤ => z + 1)
      (sum_range_sub (fun k => (n.choose k : ℤ)) (n / 2))
  rw [h]
  exact odd_ballot n (n / 2) p (Nat.div_le_self n 2) hp

end
end OMA.P_oeis_a361891

theorem OMA.solution : type_of% @OMA.S_oeis_a361891.main :=
  OMA.P_oeis_a361891.odd_power 7 ⟨3, rfl⟩
