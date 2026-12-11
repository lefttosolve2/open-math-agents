import FormalConjectures.ErdosProblems.«1184»

open Finset MeasureTheory Real Filter

private lemma ivl_cnt_err (n k d : ℕ) (hd : 0 < d) :
    let c : ℝ := ∑ i ∈ Icc 1 k, if d ∣ n + i then 1 else 0
    (k : ℝ) * (d : ℝ)⁻¹ - 1 ≤ c ∧ c ≤ (k : ℝ) * (d : ℝ)⁻¹ + 1 := by
  have heq : ∀ j, n / d + ((Icc 1 j).filter (d ∣ n + ·)).card = (n + j) / d := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      have h1 : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by ext i; simp only [mem_Icc, mem_insert]; omega
      rw [h1, ← Nat.add_assoc n j 1, Nat.succ_div]
      by_cases h : d ∣ n + j + 1
      · simp [filter_insert, h, ← Nat.add_assoc]; omega
      · simp [filter_insert, ← Nat.add_assoc, h, ih]
  dsimp only; simp only [sum_boole]
  let c := ((Icc 1 k).filter (d ∣ n + ·)).card
  have he' : ((n % d : ℕ) : ℝ) + k = ((n + k) % d : ℕ) + (d : ℝ) * c := by
    have he : n / d + c = (n + k) / d := heq k
    exact_mod_cast (show n % d + k = (n + k) % d + d * c by
      have h := Nat.mod_add_div n d; have h' := Nat.mod_add_div (n + k) d
      rw [← he, Nat.mul_add] at h'; omega)
  have h1 : ((n + k) % d : ℕ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (n + k) hd
  have h2 : (n % d : ℕ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt n hd
  have hz : (0 : ℝ) < d := by exact_mod_cast hd
  change (k : ℝ) * (d : ℝ)⁻¹ - 1 ≤ c ∧ (c : ℝ) ≤ (k : ℝ) * (d : ℝ)⁻¹ + 1
  rw [← div_eq_mul_inv]
  exact ⟨(sub_le_iff_le_add.2 ((div_le_iff₀ hz).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) (n % d)]))),
    (sub_le_iff_le_add.1 ((le_div_iff₀ hz).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) ((n + k) % d)])))⟩

private lemma misses_sieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n k : ℕ) (hk : 1 ≤ k)
    (hb : ∀ p ∈ P, (p : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ)) (hA : 1 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) :
    (((Icc 1 k).filter fun i => ∀ p ∈ P, ¬ p ∣ n + i).card : ℝ) ≤ 4 * k / ∑ p ∈ P, (p : ℝ)⁻¹ := by
  classical
  let I := Icc 1 k; let z (p i : ℕ) : ℝ := if p ∣ n + i then 1 else 0; let a (p : ℕ) := (p : ℝ)⁻¹
  let A := ∑ p ∈ P, a p; let X (i : ℕ) := ∑ p ∈ P, z p i; let miss (i : ℕ) := ∀ p ∈ P, ¬ p ∣ n + i
  have hA1 : (1 : ℝ) ≤ A := hA; have hpos : 0 < A := by linarith
  have hAb : A ≤ P.card := (sum_le_sum fun p h => inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).one_le)).trans_eq (by simp)
  have h1 : (k : ℝ) * A - P.card ≤ ∑ i ∈ I, X i := by
    dsimp [X]; rw [sum_comm]
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, A, a, z, I] using
      sum_le_sum fun p h => (ivl_cnt_err n k p (hp p h).pos).1
  have hpair (p : ℕ) (h₁ : p ∈ P) (q : ℕ) (h₂ : q ∈ P) :
      ∑ i ∈ I, z p i * z q i ≤ (k : ℝ) * a p * a q + (if p = q then (k : ℝ) * a p else 0) + 1 := by
    by_cases h : p = q
    · subst q; have he (i : ℕ) : z p i * z p i = z p i := by dsimp [z]; split_ifs <;> norm_num
      simp only [he, if_true]
      have ht : ∑ i ∈ I, z p i ≤ (k : ℝ) * a p + 1 := (ivl_cnt_err n k p (hp p h₁).pos).2
      linarith [show (0 : ℝ) ≤ (k : ℝ) * a p * a p by dsimp [a]; positivity]
    · have hc := (Nat.coprime_primes (hp p h₁) (hp q h₂)).2 h
      have he (i : ℕ) : z p i * z q i = if p * q ∣ n + i then 1 else 0 := by
        have hh : p * q ∣ n + i ↔ p ∣ n + i ∧ q ∣ n + i :=
          ⟨fun hi => ⟨(dvd_mul_right p q).trans hi, (dvd_mul_left q p).trans hi⟩, fun ⟨h1, h2⟩ => hc.mul_dvd_of_dvd_of_dvd h1 h2⟩
        dsimp [z]; by_cases h1 : p ∣ n + i <;> by_cases h2 : q ∣ n + i <;> simp [hh, h1, h2]
      simp only [he, if_neg h, add_zero]
      simpa only [Nat.cast_mul, mul_inv_rev, I, a, mul_comm, mul_left_comm, mul_assoc] using
        (ivl_cnt_err n k (p * q) (Nat.mul_pos (hp p h₁).pos (hp q h₂).pos)).2
  have h2 : ∑ i ∈ I, X i ^ 2 ≤ (k : ℝ) * A * A + (k : ℝ) * A + (P.card : ℝ) ^ 2 := calc
    ∑ i ∈ I, X i ^ 2 = ∑ p ∈ P, ∑ q ∈ P, ∑ i ∈ I, z p i * z q i := by
      dsimp [X]; simp_rw [pow_two, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((k : ℝ) * a p * a q + (if p = q then (k : ℝ) * a p else 0) + 1) :=
      sum_le_sum fun p h₁ => sum_le_sum fun q h₂ => hpair p h₁ q h₂
    _ = ∑ p ∈ P, ((k : ℝ) * a p * A + (k : ℝ) * a p + P.card) :=
      sum_congr rfl fun p h => by simp [sum_add_distrib, ← mul_sum, A, h]
    _ = _ := by simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, pow_two, A]
  have hsum := sum_le_sum (s := I) fun i _ =>
    (by split_ifs with hi; simp [show X i = 0 from sum_eq_zero fun p hp' => by simp [z, hi p hp']]; positivity :
      (if miss i then A ^ 2 else 0) ≤ (X i - A) ^ 2)
  simp_rw [show ∀ i, (X i - A) ^ 2 = X i ^ 2 - (2 * A) * X i + A ^ 2 by intro; ring] at hsum
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    show I.card = k by simp [I]] at hsum
  have hsq : ((I.filter miss).card : ℝ) * A ^ 2 ≤ (k : ℝ) * A + 3 * (P.card : ℝ) ^ 2 := by
    nlinarith only [hsum, h2, mul_nonneg hpos.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hAb) (Nat.cast_nonneg (α := ℝ) P.card)]
  let b := ⌊(k : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hbk : b ^ 2 ≤ k := by
    have h₁ := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ b) (Nat.floor_le (by positivity : 0 ≤ (k : ℝ) ^ (1 / 4 : ℝ))) 2
    rw [← rpow_mul_natCast (by positivity)] at h₁; norm_num at h₁
    have h₃ : (k : ℝ) ^ (1 / 2 : ℝ) ≤ k := by simpa using rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact_mod_cast (h₁.trans h₃ : (b : ℝ) ^ 2 ≤ k)
  have hc : P.card ≤ b := (card_le_card (t := Icc 1 b) fun p h => mem_Icc.2 ⟨(hp p h).one_le, (Nat.le_floor_iff (by positivity)).2 (hb p h)⟩).trans (by simp)
  have hs : (P.card : ℝ) ^ 2 ≤ k := by exact_mod_cast (Nat.pow_le_pow_left hc 2).trans hbk
  change ((I.filter miss).card : ℝ) ≤ 4 * k / A
  rw [le_div_iff₀ hpos]; apply (mul_le_mul_iff_left₀ hpos).1
  nlinarith only [hsq, hs, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.2 hA1)]

private lemma annulus_mass {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ᶠ k : ℕ in atTop, ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (k : ℝ) ^ δ < p ∧ (p : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ)) ∧ M ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
  have ann (a b : ℝ) (ha : 64 ≤ a) (hab : a ≤ b) :
      (log (log b) - log (log a)) / 4 - 2 ≤ ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    let c (n : ℕ) : ℝ := if n.Prime then 1 else 0
    have cnt (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      simp [c, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.range_succ_eq_Icc_zero]
    have apos : 0 < a := by linarith
    have pos (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := by linarith [hx.1]
    have hn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := by linarith [pos x hx]
    have hsqr : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hn t ht)
    have hab' := sum_mul_eq_sub_sub_integral_mul c apos.le hab (f := fun x : ℝ => x⁻¹)
      (fun t ht => (hasDerivAt_inv (hn t ht)).differentiableAt)
      (hsqr.neg.congr fun t _ => by simp).integrableOn_Icc
    rw [show ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ)⁻¹ * c k = ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ by simp [sum_filter, c, mul_ite],
      cnt, cnt, ← intervalIntegral.integral_of_le hab] at hab'
    have ieq : (∫ t in a..b, deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
        -(∫ t in a..b, (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hab] at ht; simp [cnt, neg_mul]
    rw [ieq, sub_neg_eq_add] at hab'
    have hu : a⁻¹ * (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤ 2 := by
      have hx : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤ (⌊a⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.count_le _
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ apos]; linarith [Nat.floor_le apos.le]
    let g (x : ℝ) := (4 * x * log x)⁻¹
    have hgc : ContinuousOn g (Set.Icc a b) := ((continuousOn_const.mul continuousOn_id).mul (continuousOn_log.mono hn)).inv₀
      fun x hx => mul_ne_zero (mul_ne_zero (by norm_num) (hn x hx)) (log_pos (pos x hx)).ne'
    have hgint : IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hgc.integrableOn_Icc
    have htint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      simpa only [cnt] using integrableOn_mul_sum_Icc (m := 0) c apos.le hsqr.integrableOn_Icc
    have hcmp : ∫ t in a..b, g t ≤ ∫ t in a..b, (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ) :=
      intervalIntegral.integral_mono_on hab hgint htint fun t ht => by
        have h2 := one_sub_inv_le_log_of_pos (x := 2) (by norm_num); norm_num at h2
        have hlog := log_le_sub_one_of_pos (x := (t + 2) / 8) (by linarith [ht.1])
        rw [log_div (by linarith [ht.1]) (by norm_num)] at hlog
        have hpi : t / (4 * log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
          refine le_trans ?_ (Chebyshev.pi_ge' (pos t ht))
          rw [show t / (4 * log t) = (t / 4) / log t by ring]
          exact div_le_div_of_nonneg_right (by
            nlinarith [ha, ht.1, log_le_sub_one_of_pos (x := 8) (by norm_num),
              mul_nonneg (sub_nonneg.2 (pos t ht).le) (sub_nonneg.2 h2)]) (log_pos (pos t ht)).le
        exact (show g t = (t ^ 2)⁻¹ * (t / (4 * log t)) by dsimp [g]; field_simp [(by linarith [pos t ht] : (0 : ℝ) < t).ne', (log_pos (pos t ht)).ne']).symm ▸
          mul_le_mul_of_nonneg_left hpi (by positivity)
    have hf : ∫ t in a..b, g t = log (log b) / 4 - log (log a) / 4 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (log t) / 4) (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        simpa only [g, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_log (hn t ht)).log (log_pos (pos t ht)).ne').div_const 4) hgint
    rw [hf] at hcmp; linarith [mul_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ b)) (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting ⌊b⌋₊))]
  let δ := (1 / 4 : ℝ) * exp (-(4 * (M + 2)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : δ ≤ 1 / 4 := by dsimp [δ]; linarith [exp_le_one_iff.2 (show -(4 * (M + 2)) ≤ 0 by linarith)]
  refine ⟨δ, hδ, hd, ?_⟩
  filter_upwards [((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 64, eventually_ge_atTop 2] with k h₁ hk
  change 64 ≤ (k : ℝ) ^ δ at h₁
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hkl : 0 < log (k : ℝ) := log_pos hk'; have hkpos : 0 < (k : ℝ) := by linarith
  refine ⟨(Ioc ⌊(k : ℝ) ^ δ⌋₊ ⌊(k : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime, fun p hp => by
    obtain ⟨hi, hpr⟩ := mem_filter.1 hp; obtain ⟨hl, hu⟩ := mem_Ioc.1 hi
    exact ⟨hpr, (Nat.floor_lt (by positivity)).1 hl, (Nat.le_floor_iff (by positivity)).1 hu⟩, ?_⟩
  have he := ann _ _ h₁ (rpow_le_rpow_of_exponent_le hk'.le hd)
  rw [log_rpow hkpos, log_rpow hkpos, log_mul (by norm_num) hkl.ne', log_mul hδ.ne' hkl.ne',
    show log δ = log (1 / 4 : ℝ) - 4 * (M + 2) by dsimp [δ]; rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; ring] at he
  linarith

private lemma smooth_log {k m : ℕ} (hs : ∀ p ∈ m.primeFactors, p ≤ k) :
    ∑ p ∈ Nat.primesLE k, (m.factorization p : ℝ) * log p = log m := by
  rw [log_nat_eq_sum_factorization]
  change _ = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p
  exact (sum_subset (fun p hp => Nat.mem_primesLE.2 ⟨hs p hp, Nat.prime_of_mem_primeFactors hp⟩)
    fun p _ hp => by have h : m.factorization p = 0 := Finsupp.notMem_support_iff.1 hp; simp [h]).symm

private lemma weighted_ivl (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE k) {b : ℝ} (hb : 0 ≤ b)
    (hlog : ∀ p ∈ P, b ≤ log p) :
    ((k : ℝ) - Erdos1184.f n k) * (log (n + k : ℕ) - log 2) +
      ((Erdos1184.f n k : ℝ) - (((Icc 1 k).filter fun i => ∀ p ∈ P, ¬ p ∣ n + i).card : ℝ)) * b ≤
    (k : ℝ) * log k + (Nat.primeCounting k : ℝ) * log (n + k : ℕ) := by
  classical
  let I := Icc 1 k; let Q := Nat.primesLE k; let a := log (n + k : ℕ) - log 2
  let R (i : ℕ) := k < (n + i).maxPrimeFac; let B (i : ℕ) := ∀ p ∈ P, ¬ p ∣ n + i
  let w (i : ℕ) := ∑ p ∈ Q, ((n + i).factorization p : ℝ) * log p
  have hbud : ∑ i ∈ I, w i ≤ (k : ℝ) * log k + (Nat.primeCounting k : ℝ) * log (n + k : ℕ) := by
    have hprod : ∀ j, ∏ i ∈ Icc 1 j, (n + i) = (n + 1).ascFactorial j := by
      intro j; induction j with | zero => simp | succ j ih => rw [prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]; ring
    have fac (p : ℕ) : ∑ i ∈ I, (n + i).factorization p = k.factorial.factorization p + ((n + k).choose k).factorization p := by
      have aux := congrArg (fun a : ℕ →₀ ℕ => a p) (Nat.factorization_prod (fun i hi => by have := (mem_Icc.1 hi).1; omega : ∀ i ∈ I, n + i ≠ 0))
      change (∏ i ∈ Icc 1 k, (n + i)).factorization p = _ at aux
      rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne'] at aux
      simpa [Finsupp.finsetSum_apply] using aux.symm
    have hfb : log k.factorial ≤ k * log k := by
      simpa [log_pow] using log_le_log (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_le_pow k : (k.factorial : ℝ) ≤ (k : ℝ) ^ k)
    dsimp [w]; rw [sum_comm]
    calc _ = ∑ p ∈ Q, ((k.factorial.factorization p : ℝ) + ((n + k).choose k).factorization p) * log p :=
          sum_congr rfl fun p _ => by rw [← sum_mul, ← Nat.cast_sum, fac, Nat.cast_add]
      _ = (∑ p ∈ Q, (k.factorial.factorization p : ℝ) * log p) + ∑ p ∈ Q, (((n + k).choose k).factorization p : ℝ) * log p := by
          simp only [add_mul, sum_add_distrib]
      _ ≤ _ := by
          rw [smooth_log fun p hp => (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).1 (Nat.dvd_of_mem_primeFactors hp)]
          refine add_le_add hfb ((sum_le_sum (g := fun _ => log (n + k : ℕ)) fun p hp => ?_).trans_eq (by simp [Q, Nat.primesLE_card_eq_primeCounting]))
          have hpos : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
          simpa [log_pow] using log_le_log (pow_pos hpos _) (by exact_mod_cast Nat.pow_factorization_choose_le (p := p) (k := k) (by omega : 0 < n + k))
  have per (i : ℕ) (hi : i ∈ I) : a + (if R i then b - a else 0) - (if B i then b else 0) ≤ w i := by
    have hm : n + i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    have wnn : 0 ≤ w i := sum_nonneg fun p hp => mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    by_cases hR : R i
    · by_cases hB : B i
      · simpa [hR, hB] using wnn
      · obtain ⟨p, hp, hd⟩ : ∃ p ∈ P, p ∣ n + i := by simpa [B] using hB
        have hpr := Nat.prime_of_mem_primesLE (hP hp)
        have h1 : (1 : ℝ) ≤ (n + i).factorization p := by exact_mod_cast hpr.factorization_pos_of_dvd hm hd
        have hl : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
        have hwl : log p ≤ w i := (by nlinarith : log p ≤ ((n + i).factorization p : ℝ) * log p).trans
          (single_le_sum (f := fun q => ((n + i).factorization q : ℝ) * log q)
            (fun q hq => mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le))) (hP hp))
        simpa [hR, hB] using (hlog p hp).trans hwl
    · have hal : a ≤ w i := by
        dsimp [w]; rw [smooth_log fun p hp => (Nat.le_maxPrimeFac hm (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).trans (not_lt.1 hR)]
        have hl : log (n + k : ℕ) ≤ log (2 * (n + i : ℕ) : ℕ) := log_le_log (by positivity) (by exact_mod_cast (by omega : n + k ≤ 2 * (n + i)))
        push_cast at hl; rw [log_mul (by norm_num) (by exact_mod_cast hm)] at hl; dsimp [a]; push_cast; linarith
      by_cases hB : B i <;> simp [hR, hB] <;> linarith
  have tot := (sum_le_sum per).trans hbud
  simp only [sum_sub_distrib, sum_add_distrib] at tot
  rw [← sum_filter R (fun _ => b - a), ← sum_filter B (fun _ => b)] at tot
  simp only [sum_const, nsmul_eq_mul, show I.card = k by simp [I], show (I.filter R).card = Erdos1184.f n k from rfl] at tot
  change ((k : ℝ) - Erdos1184.f n k) * a + ((Erdos1184.f n k : ℝ) - ((I.filter B).card : ℝ)) * b ≤ _; linarith

private lemma frac_gap {α δ γ ε x z b e h : ℝ} (hα : 1 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hscale : α * (1 - γ) = 1) (hc : 16 * α * ε = δ * γ) (hx : 0 ≤ x) (he : 0 ≤ e) (hea : e ≤ α * ε) (hb : b ≤ ε)
    (hz : α ≤ z) (hh : h ≤ γ / 2) (hbud : (1 - x) * (z - e) + (x - h) * δ ≤ 1 + b * z) : γ + ε < x := by
  by_contra! hsm
  have hε : 0 ≤ ε := by by_contra! hc'; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 16 * α) hc', mul_pos hδ hγ]
  have hpos : 0 ≤ 1 - x - b := by
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < α) hn,
      mul_nonneg (by linarith : 0 ≤ α) (sub_nonneg.2 hsm), mul_nonneg (by linarith : 0 ≤ α) (sub_nonneg.2 hb),
      (mul_le_mul_of_nonneg_right hδ1 hγ.le).trans (by simpa using hγ1)]
  nlinarith [mul_nonneg hpos (sub_nonneg.2 hz), mul_nonneg (by linarith : 0 ≤ α - δ) (sub_nonneg.2 hsm),
    mul_nonneg hδ.le (sub_nonneg.2 hh), mul_nonneg hx he, mul_pos hδ hγ, mul_nonneg hδ.le hε,
    (mul_le_mul_of_nonneg_right hδ1 hγ.le).trans (by simpa using hγ1)]

theorem OMA.solution : type_of% @Erdos1184.erdos_1184.variants.lower := by
  intro α hα
  have hα0 : 0 < α := by linarith
  let γ := 1 - 1 / α
  have hγ : 0 < γ := by dsimp [γ]; rw [sub_pos, div_lt_one hα0]; exact hα
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith [one_div_pos.2 hα0]
  have hsc : α * (1 - γ) = 1 := by dsimp [γ]; field_simp; ring
  let M := max 1 (4 / (γ / 2))
  obtain ⟨δ, hδ, hδ1, hwin⟩ := annulus_mass (lt_of_lt_of_le zero_lt_one (le_max_left 1 (4 / (γ / 2))))
  let ε := δ * γ / (16 * α); have hε : 0 < ε := by dsimp [ε]; positivity
  have hc : 16 * α * ε = δ * γ := by dsimp [ε]; field_simp
  refine ⟨ε, hε, ?_⟩
  have hpi := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrow := (tendsto_rpow_atTop (sub_pos.2 hα)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hwin, hpi, ht.eventually_ge_atTop ((log 4 + 1) / ε), ht.eventually_ge_atTop (log 2 / ε),
    eventually_gt_atTop 1, hgrow.eventually_ge_atTop 2] with k hwin hpi h1 h2 hk hg
  simp only [Nat.floor_natCast] at hpi
  obtain ⟨P, hP, hA⟩ := hwin
  have hK : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL : 0 < log (k : ℝ) := log_pos (by exact_mod_cast hk)
  change (log 4 + 1) / ε ≤ log (k : ℝ) at h1; change log 2 / ε ≤ log (k : ℝ) at h2; change 2 ≤ (k : ℝ) ^ (α - 1) at hg
  have hπ : (Nat.primeCounting k : ℝ) ≤ ε * k :=
    hpi.trans ((div_le_iff₀ hL).2 (by nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 h1) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hlog2 : log 2 ≤ ε * log k := by linarith [(div_le_iff₀ hε).1 h2]
  intro n hn
  have hNk : (k : ℝ) ^ α ≤ (n + k : ℕ) := by push_cast; linarith
  have hkn : k ≤ n := by
    have hh := mul_le_mul_of_nonneg_right hg hK.le; rw [← rpow_add_one hK.ne', sub_add_cancel] at hh
    push_cast at hNk; exact_mod_cast (by linarith : (k : ℝ) ≤ n)
  have hN : α * log k ≤ log (n + k : ℕ) := by simpa [log_rpow hK] using log_le_log (rpow_pos_of_pos hK α) hNk
  have hkp : (k : ℝ) ^ (1 / 4 : ℝ) ≤ k := by simpa using rpow_le_rpow_of_exponent_le (by exact_mod_cast hk.le : (1 : ℝ) ≤ k) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hPsub : P ⊆ Nat.primesLE k := fun p hp => Nat.mem_primesLE.2 ⟨by exact_mod_cast (hP p hp).2.2.trans hkp, (hP p hp).1⟩
  have hPlog : ∀ p ∈ P, δ * log k ≤ log p := fun p hp => by simpa [log_rpow hK] using log_le_log (rpow_pos_of_pos hK δ) (hP p hp).2.1.le
  have hA1 : 1 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := (le_max_left _ _).trans hA
  have hm : (((Icc 1 k).filter fun i => ∀ p ∈ P, ¬ p ∣ n + i).card : ℝ) ≤ γ / 2 * k :=
    (misses_sieve P (fun p hp => (hP p hp).1) n k hk.le (fun p hp => (hP p hp).2.2) hA1).trans
      ((div_le_iff₀ (by linarith)).2 (by nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < γ / 2)).1 ((le_max_right _ _).trans hA)) hK.le]))
  let m := ((Icc 1 k).filter fun i => ∀ p ∈ P, ¬ p ∣ n + i).card
  let f := Erdos1184.f n k; let L := log (k : ℝ); let Z := log (n + k : ℕ)
  have hw := weighted_ivl n k hk hkn P hPsub (mul_nonneg hδ.le hL.le) hPlog
  have hLL : L ≠ 0 := hL.ne'
  have hbud : (1 - (f : ℝ) / k) * (Z / L - log 2 / L) + ((f : ℝ) / k - (m : ℝ) / k) * δ ≤ 1 + ((Nat.primeCounting k : ℝ) / k) * (Z / L) := calc
    _ = (((k : ℝ) - f) * (Z - log 2) + ((f : ℝ) - m) * (δ * L)) / ((k : ℝ) * L) := by field_simp [hK.ne', hLL]
    _ ≤ ((k : ℝ) * L + (Nat.primeCounting k : ℝ) * Z) / ((k : ℝ) * L) := div_le_div_of_nonneg_right hw (mul_nonneg hK.le hL.le)
    _ = _ := by field_simp [hK.ne', hLL]
  have he' : log 2 / L ≤ α * ε := (div_le_iff₀ hL).2 (by nlinarith [mul_nonneg (sub_nonneg.2 hα.le) (mul_nonneg hε.le hL.le)])
  have hgot := frac_gap hα hδ (by linarith) hγ hγ1 hsc hc (div_nonneg (Nat.cast_nonneg f) hK.le)
    (div_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hL.le) he' ((div_le_iff₀ hK).2 hπ) ((le_div_iff₀ hL).2 hN) ((div_le_iff₀ hK).2 hm) hbud
  change (k : ℝ) * (γ + ε) < f
  simpa [mul_comm] using (lt_div_iff₀ hK).1 hgot
