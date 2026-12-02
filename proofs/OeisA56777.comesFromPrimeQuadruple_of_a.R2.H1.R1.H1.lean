import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1

/-!
Step `H1` of reduction `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1` (OEIS A56777).

The reduction shows that a counterexample `n` with `4 ∣ n` must have one of the three residual
shapes `n = 4 * 7 ^ e`, `n + 12 = 4 * 7 ^ e` or `n = 4 * 11 ^ e` (`e` odd, `5 ≤ e`), and this
step eliminates all three using the defining equations of `OeisA56777.A`:
`φ(n+12) = φ(n) + 12` and `σ 1 (n+12) = σ 1 n + 12`.

* `n = 4 * 7 ^ e`: with `s = (7^e+3)/2` (odd), `n+12 = 8*s`, so
  `15 σ(s) = 7 σ(7^e) + 12`; combined with `(7-1) σ(7^e) + 1 = 7^(e+1)` this gives
  `90 σ(s) = 7^(e+2) + 65`, hence `5 ∣ 7^(e+2)`, impossible.
* `n + 12 = 4 * 7 ^ e`: `n = 16*k` with `k = (7^e-3)/4` odd, so `31 σ(k) + 12 = 7 σ(7^e)`
  gives `7^(e+2) = 186 σ(k) + 79`, hence `7^(e+2) ≡ 17 (mod 31)`; but `17` is not a power of
  `7` modulo `31`.
* `n = 4 * 11 ^ e`: with `m = (11^e+3)/2` (odd), `n+12 = 8*m`, and the totient equation is
  exactly `11 φ(m) = 10*m + 18`. It forces `m` to be squarefree with all prime factors `≥ 13`;
  then `σ 1 m / m = ∏ (1 + 1/p) ≥ (14/13)^2 > 77/75`, while the sigma equation gives
  `σ 1 m / m = 77/75 - 59/(75*m) < 77/75`, a contradiction (the one-prime case gives `m = 29`,
  which fails the sigma equation directly).
-/

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sigma_pow_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  have h := geom_sum_mul_add (p - 1) (e + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp1, ← sigma_one_apply_prime_pow hp] at h
  simpa [mul_comm] using h

private lemma seven_pow_mod_eight {e : ℕ} (he : Odd e) : (7 : ℕ) ^ e % 8 = 7 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num

private lemma eleven_pow_mod_four {e : ℕ} (he : Odd e) : (11 : ℕ) ^ e % 4 = 3 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num

private def sevenPowers : Finset ℕ := {1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}

private lemma sevenPowers_step : ∀ x ∈ sevenPowers, x * 7 % 31 ∈ sevenPowers := by
  intro x hx
  fin_cases hx <;> decide

private lemma seven_pow_mem : ∀ k : ℕ, (7 : ℕ) ^ k % 31 ∈ sevenPowers := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, show (7 : ℕ) % 31 = 7 by norm_num]
      exact sevenPowers_step _ ih

private lemma seven_pow_mod_31_ne_seventeen {k : ℕ} : (7 : ℕ) ^ k % 31 ≠ 17 := by
  intro h
  have := seven_pow_mem k
  rw [h] at this
  simpa [sevenPowers] using this


private lemma prod_one_sub_ge {s : Finset ℕ} (hpos : ∀ x ∈ s, (0 : ℚ) < (x : ℚ)) :
    1 - ∑ x ∈ s, (1 : ℚ) / (x : ℚ) ≤ ∏ x ∈ s, (1 - 1 / (x : ℚ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hpos' : ∀ x ∈ s, (0 : ℚ) < (x : ℚ) := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
      have ihi := ih hpos'
      have ha0 : (0 : ℚ) ≤ 1 - 1 / (a : ℚ) := by
        have h1 : (0 : ℚ) < (a : ℚ) := hpos a (Finset.mem_insert_self a s)
        have ha1 : (1 : ℚ) ≤ (a : ℚ) := by
          have : (0 : ℕ) < a := by exact_mod_cast h1
          exact_mod_cast this
        have : (1 : ℚ) / (a : ℚ) ≤ 1 := by
          rw [div_le_one h1]; exact ha1
        linarith
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have step1 : (1 - 1 / (a : ℚ)) * (1 - ∑ x ∈ s, 1 / (x : ℚ))
          ≤ (1 - 1 / (a : ℚ)) * ∏ x ∈ s, (1 - 1 / (x : ℚ)) :=
        mul_le_mul_of_nonneg_left ihi ha0
      have step2 : 1 - (1 / (a : ℚ) + ∑ x ∈ s, 1 / (x : ℚ))
          ≤ (1 - 1 / (a : ℚ)) * (1 - ∑ x ∈ s, 1 / (x : ℚ)) := by
        have hx : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
        have hy : (0 : ℚ) ≤ ∑ x ∈ s, 1 / (x : ℚ) := by positivity
        nlinarith
      linarith

private lemma totient_ratio (m : ℕ) (hm : m ≠ 0) :
    (Nat.totient m : ℚ) / (m : ℚ) = ∏ q ∈ m.primeFactors, (1 - 1 / (q : ℚ)) := by
  have hq1 : ∀ q ∈ m.primeFactors, 1 ≤ q := fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le
  have hcast : (Nat.totient m : ℚ) * (∏ q ∈ m.primeFactors, (q : ℚ))
      = (m : ℚ) * (∏ q ∈ m.primeFactors, ((q : ℚ) - 1)) := by
    have h := Nat.totient_mul_prod_primeFactors m
    have h' := congrArg (fun x : ℕ => (x : ℚ)) h
    push_cast at h'
    have hsub : (∏ q ∈ m.primeFactors, (((q - 1 : ℕ) : ℚ)))
        = ∏ q ∈ m.primeFactors, ((q : ℚ) - 1) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [Nat.cast_sub (hq1 q hq)]
      norm_num
    rw [hsub] at h'
    simpa using h'
  have hqprod : (∏ q ∈ m.primeFactors, (q : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact_mod_cast (ne_of_gt (Nat.pos_of_mem_primeFactors hq))
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hdiv : (Nat.totient m : ℚ) / (m : ℚ)
      = (∏ q ∈ m.primeFactors, ((q : ℚ) - 1)) / (∏ q ∈ m.primeFactors, (q : ℚ)) := by
    rw [div_eq_div_iff hmQ hqprod]
    linarith [hcast]
  rw [hdiv, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_primeFactors hq).ne'
  field_simp

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1.H1 := by
  rintro n e ⟨hnp, hn1, hφ, hσ⟩ he ho (h1 | h2 | h3)
  · -- Case 1: n = 4 * 7 ^ e
    have h7mod : (7 : ℕ) ^ e % 8 = 7 := seven_pow_mod_eight he
    obtain ⟨a, ha⟩ : ∃ a, (7 : ℕ) ^ e = 8 * a + 7 := ⟨(7 : ℕ) ^ e / 8, by omega⟩
    set s : ℕ := 4 * a + 5 with hs
    have hs_odd : Odd s := ⟨2 * a + 2, by omega⟩
    have h7e : (7 : ℕ) ^ e + 3 = 2 * s := by omega
    have hn12 : n + 12 = 8 * s := by omega
    have hcop4 : Nat.Coprime 4 ((7 : ℕ) ^ e) := ((by decide : Nat.Coprime 4 7)).pow_right e
    have hcop8 : Nat.Coprime 8 s := by
      simpa using hs_odd.coprime_two_left.pow_left 3
    have hσn : σ 1 n = 7 * σ 1 ((7 : ℕ) ^ e) := by
      rw [h1, isMultiplicative_sigma.map_mul_of_coprime hcop4]
      exact congrArg (fun x => x * σ 1 ((7 : ℕ) ^ e)) (show σ 1 (4 : ℕ) = 7 by decide)
    have hσ12 : σ 1 (n + 12) = 15 * σ 1 s := by
      rw [hn12, isMultiplicative_sigma.map_mul_of_coprime hcop8]
      exact congrArg (fun x => x * σ 1 s) (show σ 1 (8 : ℕ) = 15 by decide)
    have hE1 : 15 * σ 1 s = 7 * σ 1 ((7 : ℕ) ^ e) + 12 := by
      rw [← hσ12, hσ, hσn]
    have hgeo : 6 * σ 1 ((7 : ℕ) ^ e) + 1 = (7 : ℕ) ^ (e + 1) := by
      have := sigma_pow_pred (p := 7) (by norm_num) e
      norm_num at this
      exact this
    have hlin : 90 * σ 1 s = (7 : ℕ) ^ (e + 2) + 65 := by
      have hpow : (7 : ℕ) ^ (e + 2) = (7 : ℕ) ^ (e + 1) * 7 := by
        rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]
      omega
    have h5dvd : 5 ∣ (7 : ℕ) ^ (e + 2) := by
      have hd : 5 ∣ (7 : ℕ) ^ (e + 2) + 65 := by
        rw [← hlin]
        exact dvd_mul_of_dvd_left (by norm_num : 5 ∣ 90) _
      obtain ⟨t, ht⟩ := hd
      exact ⟨t - 13, by omega⟩
    have h57 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5dvd
    norm_num at h57
  · -- Case 2: n + 12 = 4 * 7 ^ e
    have h7mod : (7 : ℕ) ^ e % 8 = 7 := seven_pow_mod_eight he
    obtain ⟨a, ha⟩ : ∃ a, (7 : ℕ) ^ e = 8 * a + 7 := ⟨(7 : ℕ) ^ e / 8, by omega⟩
    set k : ℕ := 2 * a + 1 with hk
    have hk_odd : Odd k := ⟨a, by omega⟩
    have hn16 : n = 16 * k := by omega
    have hcop4 : Nat.Coprime 4 ((7 : ℕ) ^ e) := ((by decide : Nat.Coprime 4 7)).pow_right e
    have hcop16 : Nat.Coprime 16 k := by
      simpa using hk_odd.coprime_two_left.pow_left 4
    have hσn : σ 1 n = 31 * σ 1 k := by
      rw [hn16, isMultiplicative_sigma.map_mul_of_coprime hcop16]
      exact congrArg (fun x => x * σ 1 k) (show σ 1 (16 : ℕ) = 31 by decide)
    have hσ12 : σ 1 (n + 12) = 7 * σ 1 ((7 : ℕ) ^ e) := by
      rw [h2, isMultiplicative_sigma.map_mul_of_coprime hcop4]
      exact congrArg (fun x => x * σ 1 ((7 : ℕ) ^ e)) (show σ 1 (4 : ℕ) = 7 by decide)
    have hE2 : 7 * σ 1 ((7 : ℕ) ^ e) = 31 * σ 1 k + 12 := by
      rw [← hσ12, hσ, hσn]
    have hgeo : 6 * σ 1 ((7 : ℕ) ^ e) + 1 = (7 : ℕ) ^ (e + 1) := by
      have := sigma_pow_pred (p := 7) (by norm_num) e
      norm_num at this
      exact this
    have hlin : (7 : ℕ) ^ (e + 2) = 186 * σ 1 k + 79 := by
      have hpow : (7 : ℕ) ^ (e + 2) = (7 : ℕ) ^ (e + 1) * 7 := by
        rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]
      omega
    have hmod : (7 : ℕ) ^ (e + 2) % 31 = 17 := by
      have h : (7 : ℕ) ^ (e + 2) = 17 + 31 * (6 * σ 1 k + 2) := by omega
      rw [h, Nat.add_mul_mod_self_left]
    exact seven_pow_mod_31_ne_seventeen hmod
  · -- Case 3: n = 4 * 11 ^ e
    have h11mod4 : (11 : ℕ) ^ e % 4 = 3 := eleven_pow_mod_four he
    obtain ⟨a, ha⟩ : ∃ a, (11 : ℕ) ^ e = 4 * a + 3 := ⟨(11 : ℕ) ^ e / 4, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, (11 : ℕ) ^ e + 3 = 2 * m := ⟨2 * a + 3, by omega⟩
    have hm_odd : Odd m := ⟨a + 1, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hm_large : 80527 ≤ m := by
      have h5 : (11 : ℕ) ^ 5 ≤ (11 : ℕ) ^ e := Nat.pow_le_pow_right (by norm_num) ho
      norm_num at h5
      omega
    have hn12 : n + 12 = 8 * m := by omega
    have hcop411 : Nat.Coprime 4 ((11 : ℕ) ^ e) := ((by decide : Nat.Coprime 4 11)).pow_right e
    have hφn : Nat.totient n = 20 * 11 ^ (e - 1) := by
      rw [h3, Nat.totient_mul hcop411, show Nat.totient 4 = 2 by decide,
        Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by omega : 0 < e)]
      ring
    have hcop8m : Nat.Coprime 8 m := by simpa using hm_odd.coprime_two_left.pow_left 3
    have hφm : Nat.totient (n + 12) = 4 * Nat.totient m := by
      rw [hn12, Nat.totient_mul hcop8m, show Nat.totient 8 = 4 by decide]
    have hE1 : 11 * Nat.totient m = 10 * m + 18 := by
      have hpow11 : (11 : ℕ) ^ e = 11 * 11 ^ (e - 1) := by
        rw [show (11 : ℕ) ^ e = (11 : ℕ) ^ (e - 1 + 1) by congr 1; omega, pow_succ]
        ring
      have hmain : 4 * Nat.totient m = 20 * 11 ^ (e - 1) + 12 := by
        rw [← hφm, hφ, hφn]
      have h44 : 4 * (11 * Nat.totient m) = 4 * (10 * m + 18) := by omega
      exact Nat.mul_left_cancel (by norm_num) h44
    have hσn : σ 1 n = 7 * σ 1 ((11 : ℕ) ^ e) := by
      rw [h3, isMultiplicative_sigma.map_mul_of_coprime hcop411]
      exact congrArg (fun x => x * σ 1 ((11 : ℕ) ^ e)) (show σ 1 4 = 7 by decide)
    have hσ12 : σ 1 (n + 12) = 15 * σ 1 m := by
      rw [hn12, isMultiplicative_sigma.map_mul_of_coprime hcop8m]
      exact congrArg (fun x => x * σ 1 m) (show σ 1 8 = 15 by decide)
    have hbase : 15 * σ 1 m = 7 * σ 1 ((11 : ℕ) ^ e) + 12 := by
      rw [← hσ12, hσ, hσn]
    have hgeo : 10 * σ 1 ((11 : ℕ) ^ e) + 1 = (11 : ℕ) ^ (e + 1) := by
      have := sigma_pow_pred (p := 11) (by norm_num) e
      norm_num at this
      exact this
    have hpow : (11 : ℕ) ^ (e + 1) = (11 : ℕ) ^ e * 11 := by rw [pow_succ]
    have hE2 : 77 * m = 75 * σ 1 m + 59 := by omega
    -- rational forms of the two equations
    have hE1Q : 11 * (Nat.totient m : ℚ) = 10 * (m : ℚ) + 18 := by exact_mod_cast hE1
    have hφeqQ : (Nat.totient m : ℚ) = (10 * (m : ℚ) + 18) / 11 := by
      field_simp
      linarith
    have hE2Q : 77 * (m : ℚ) = 75 * (σ 1 m : ℚ) + 59 := by exact_mod_cast hE2
    have hσeqQ : (σ 1 m : ℚ) = (77 * (m : ℚ) - 59) / 75 := by
      field_simp
      linarith
    -- the totient product formula
    have hratio : (Nat.totient m : ℚ) / (m : ℚ) = ∏ q ∈ m.primeFactors, (1 - 1 / (q : ℚ)) :=
      totient_ratio m hm0
    have hpos : ∀ q ∈ m.primeFactors, (0 : ℚ) < (q : ℚ) := by
      intro q hq
      exact_mod_cast Nat.pos_of_mem_primeFactors hq
    -- product/sum inequalities
    have hprodsub : 1 - ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) ≤
        ∏ q ∈ m.primeFactors, (1 - 1 / (q : ℚ)) := prod_one_sub_ge hpos
    have hsum_lb : (m : ℚ) - 18 ≤ 11 * (m : ℚ) * ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) := by
      have h1 : 1 - (Nat.totient m : ℚ) / (m : ℚ) = ((m : ℚ) - 18) / (11 * (m : ℚ)) := by
        rw [hφeqQ]; field_simp; ring
      have h2 : 1 - (Nat.totient m : ℚ) / (m : ℚ) ≤ ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) := by
        rw [hratio]
        linarith [hprodsub]
      have h3 : ((m : ℚ) - 18) / (11 * (m : ℚ)) ≤ ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) := h1 ▸ h2
      have := (div_le_iff₀ (by positivity : (0:ℚ) < 11 * (m:ℚ))).mp h3
      linarith
    -- sigma bound: σ(m) ≥ m + Σ m/q
    have hσ_lb : (σ 1 m : ℚ) ≥ (m : ℚ) * (1 + ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ)) := by
      have hdiv : ∀ q ∈ m.primeFactors, q ∣ m := fun q hq => Nat.dvd_of_mem_primeFactors hq
      have hTsub : (insert m (m.primeFactors.image (fun q => m / q))) ⊆ m.divisors := by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv q hq), hm0⟩
      have hle : ∑ d ∈ (insert m (m.primeFactors.image (fun q => m / q))), d
          ≤ ∑ d ∈ m.divisors, d :=
        Finset.sum_le_sum_of_subset_of_nonneg hTsub (by intro x _ _; omega)
      have hnotmem : m ∉ m.primeFactors.image (fun q => m / q) := by
        intro hmem
        obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
        have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
        have : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
        omega
      have hinj : ∀ q ∈ m.primeFactors, ∀ q' ∈ m.primeFactors, m / q = m / q' → q = q' := by
        intro q hq q' hq' heq
        have hqd : q ∣ m := hdiv q hq
        have hq'd : q' ∣ m := hdiv q' hq'
        have hqt : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqd) (by
          have := (Nat.prime_of_mem_primeFactors hq).two_le; omega)
        have e1 : q * (m / q) = m := Nat.mul_div_cancel' hqd
        have e2 : q' * (m / q) = m := by rw [heq]; exact Nat.mul_div_cancel' hq'd
        nlinarith [e1, e2, hqt]
      have hsumT : ∑ d ∈ (insert m (m.primeFactors.image (fun q => m / q))), d
          = m + ∑ q ∈ m.primeFactors, m / q := by
        rw [Finset.sum_insert hnotmem, Finset.sum_image (fun q hq q' hq' heq => hinj q hq q' hq' heq)]
      have hcast : ((m : ℚ) + ∑ q ∈ m.primeFactors, (m / q : ℕ)) ≤ (σ 1 m : ℚ) := by
        have hnat : (m + ∑ q ∈ m.primeFactors, m / q : ℕ) ≤ σ 1 m := by
          rw [sigma_one_apply]
          rw [← hsumT]
          exact hle
        exact_mod_cast hnat
      have hcast2 : ((m : ℚ) + ∑ q ∈ m.primeFactors, (m / q : ℕ))
          = (m : ℚ) + ∑ q ∈ m.primeFactors, (m : ℚ) / (q : ℚ) := by
        congr 1
        push_cast
        apply Finset.sum_congr rfl
        intro q hq
        exact Nat.cast_div (hdiv q hq) (by
          have := Nat.pos_of_mem_primeFactors hq
          positivity)
      rw [hcast2] at hcast
      have : (m : ℚ) + ∑ q ∈ m.primeFactors, (m : ℚ) / (q : ℚ)
          = (m : ℚ) * (1 + ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ)) := by
        rw [mul_add, mul_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        field_simp
      linarith [hcast, this]
    -- combine
    have hσeqQ' : (σ 1 m : ℚ) / (m : ℚ) = (77 * (m : ℚ) - 59) / (75 * (m : ℚ)) := by
      rw [hσeqQ]; field_simp
    have hσ_lb' : (1 : ℚ) + ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) ≤ (σ 1 m : ℚ) / (m : ℚ) := by
      have := hσ_lb
      rw [ge_iff_le] at this
      rw [le_div_iff₀ hmQ, mul_comm]
      linarith [this]
    have hmQ' : (0 : ℚ) < (m : ℚ) := hmQ
    have hml : (80527 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_large
    have hsumb : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) ≥ ((m:ℚ) - 18) / (11 * (m:ℚ)) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity : (0:ℚ) < 11 * (m:ℚ))]
      nlinarith [hsum_lb]
    nlinarith [hσ_lb', hσeqQ', hsumb, hmQ', hml]

