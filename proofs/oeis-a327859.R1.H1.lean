import OMAReductions.R_oeis_a327859_R1

/-!
# Proof of Step `oeis-a327859.R1.H1`

Finite verification of `¬ (a n ∣ n)` for all non-squarefree `n` with `0 < n ≤ 447`.
We prove the Leibniz rule for `arithDeriv`, verify a structurally recursive
arithmetic-derivative evaluator `arithDerivFuel 9 n` and closed formula for
`primExp m` when `m < 2310`, and check all `1 ≤ n ≤ 447` via kernel `decide`.
-/

namespace OMA.P_oeis_a327859_R1_H1

open OMA.S_oeis_a327859 OMA.R_oeis_a327859_R1

private lemma arithDeriv_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    arithDeriv (p * m) = m + p * arithDeriv m := by
  classical
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  have hpf : (p * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, Finset.singleton_union]
  have hfac : ∀ q, (p * m).factorization q = p.factorization q + m.factorization q := by
    intro q
    rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.coe_add, Pi.add_apply]
  have hterm : ∀ q ∈ m.primeFactors, q ≠ p →
      (p * m) / q * (p * m).factorization q = p * (m / q * m.factorization q) := by
    intro q hq hqp
    have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hqndvd : ¬ (q ∣ p) := by
      intro hdvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqe
      · exact hq_prime.ne_one hq1
      · exact hqp hqe
    have hpq0 : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqndvd
    rw [Nat.mul_div_assoc p hqdvd, hfac q, hpq0, zero_add]
    ring
  unfold arithDeriv
  rw [hpf]
  by_cases hp_mem : p ∈ m.primeFactors
  · rw [Finset.insert_eq_of_mem hp_mem]
    rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ _ hp_mem]
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hpterm : (p * m) / p * (p * m).factorization p =
        m + p * (m / p * m.factorization p) := by
      rw [Nat.mul_div_right m hp.pos, hfac p, hp.factorization_self]
      have hpmul : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
      calc
        m * (1 + m.factorization p) = m + m * m.factorization p := by ring
        _ = m + (p * (m / p)) * m.factorization p := by rw [hpmul]
        _ = m + p * (m / p * m.factorization p) := by ring
    have hrest : ∑ q ∈ m.primeFactors.erase p, (p * m) / q * (p * m).factorization q =
        p * ∑ q ∈ m.primeFactors.erase p, m / q * m.factorization q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q hq
      exact hterm q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    rw [hpterm, hrest]
    ring
  · rw [Finset.sum_insert hp_mem]
    have hpndvd : ¬ (p ∣ m) := by
      intro hdvd
      exact hp_mem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩)
    have hmp0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpndvd
    have hpterm : (p * m) / p * (p * m).factorization p = m := by
      rw [Nat.mul_div_right m hp.pos, hfac p, hp.factorization_self, hmp0, add_zero, mul_one]
    have hrest : ∑ q ∈ m.primeFactors, (p * m) / q * (p * m).factorization q =
        p * ∑ q ∈ m.primeFactors, m / q * m.factorization q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q hq
      refine hterm q hq ?_
      intro hqp
      subst hqp
      exact hp_mem hq
    rw [hpterm, hrest]

private def firstDiv (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n % d == 0 then d else firstDiv n (d + 1) fuel

private lemma firstDiv_spec (n d fuel : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hlt : n < (d + fuel) * (d + fuel)) (hno : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) :
    (firstDiv n d fuel).Prime ∧ firstDiv n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [firstDiv]
    refine ⟨?_, dvd_rfl⟩
    by_contra hnp
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hlt' : n < d * d := by simpa using hlt
    have hmin_lt : n.minFac < d := by nlinarith
    have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    exact hno n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
  | succ fuel ih =>
    simp only [firstDiv]
    by_cases hmod : n % d == 0
    · simp only [hmod, ↓reduceIte]
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      refine ⟨?_, hdvd⟩
      by_contra hdp
      have hmin_ne : d.minFac ≠ d := fun heq => hdp (heq ▸ Nat.minFac_prime (by omega))
      have hmin_le : d.minFac ≤ d := Nat.minFac_le (by omega)
      have hmin_lt : d.minFac < d := lt_of_le_of_ne hmin_le hmin_ne
      have hmin_ge : 2 ≤ d.minFac := (Nat.minFac_prime (by omega)).two_le
      exact hno d.minFac hmin_ge hmin_lt (dvd_trans (Nat.minFac_dvd d) hdvd)
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ (d ∣ n) := by
        intro hdvd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      refine ih (d + 1) (by omega) ?_ ?_
      · have heq : d + 1 + fuel = d + (fuel + 1) := by omega
        rw [heq]
        exact hlt
      · intro k hk2 hklt
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hklt' | rfl
        · exact hno k hk2 hklt'
        · exact hndvd

private def arithDerivFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 0
  | f + 1, n =>
    let p := firstDiv n 2 20
    let m := n / p
    m + p * arithDerivFuel f m

private lemma arithDerivFuel_eq (f n : ℕ) (hn : n ≤ 447) (hlt : n < 2 ^ f) :
    arithDerivFuel f n = arithDeriv n := by
  induction f generalizing n with
  | zero =>
    have hn0 : n = 0 := by
      simp only [pow_zero] at hlt
      omega
    subst hn0
    simp [arithDerivFuel, arithDeriv]
  | succ f ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [arithDerivFuel, arithDeriv]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [arithDerivFuel, arithDeriv]
    have hn2 : 2 ≤ n := by omega
    have hfd : (firstDiv n 2 20).Prime ∧ firstDiv n 2 20 ∣ n :=
      firstDiv_spec n 2 20 le_rfl hn2 (by omega) (fun k hk2 hklt => by omega)
    rcases hfd with ⟨hp, hdvd⟩
    set p := firstDiv n 2 20
    set m := n / p
    have hm_mul : p * m = n := Nat.mul_div_cancel' hdvd
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hm_mul
      exact hn0 hm_mul.symm
    have hp2 : 2 ≤ p := hp.two_le
    have hm_le : m ≤ n := Nat.div_le_self n p
    have hm_447 : m ≤ 447 := le_trans hm_le hn
    have hm_pow : m < 2 ^ f := by
      have h2m : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    have ih_m := ih m hm_447 hm_pow
    have heq_rec : arithDerivFuel (f + 1) n = m + p * arithDerivFuel f m := by
      cases n with
      | zero => contradiction
      | succ k =>
        cases k with
        | zero => contradiction
        | succ k' => rfl
    rw [heq_rec, ih_m, ← hm_mul, arithDeriv_mul_prime hp hm_ne]

private lemma nth_prime_eq {p k : ℕ} (hp : p.Prime)
    (hc : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc, ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hp

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_prime_eq (by decide) (by decide)

private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 :=
  nth_prime_eq (by decide) (by decide)

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_prime_eq (by decide) (by decide)

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_prime_eq (by decide) (by decide)

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_eq (by decide) (by decide)

private lemma expAux_zero (f k : ℕ) : expAux f k 0 = 1 := by
  cases f <;> simp [expAux]

private lemma expAux_step (f k x p : ℕ) (hp : Nat.nth Nat.Prime k = p) :
    expAux (f + 1) k x = p ^ (x % p) * expAux f (k + 1) (x / p) := by
  by_cases hx : x = 0
  · subst hx
    simp [expAux_zero]
  · simp [expAux, hx, hp]

private lemma primExp_eq (m : ℕ) (hm : m < 2310) :
    primExp m = 2 ^ (m % 2) * (3 ^ ((m / 2) % 3) * (5 ^ ((m / 6) % 5) *
      (7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11)))) := by
  by_cases hm5 : m < 5
  · interval_cases m
    · simp [primExp, expAux_zero]
    · simp [primExp, expAux_step _ _ _ _ nth_prime_0, expAux_zero]
    · simp [primExp, expAux_step _ _ _ _ nth_prime_0, expAux_step _ _ _ _ nth_prime_1, expAux_zero]
    · simp [primExp, expAux_step _ _ _ _ nth_prime_0, expAux_step _ _ _ _ nth_prime_1, expAux_zero]
    · simp [primExp, expAux_step _ _ _ _ nth_prime_0, expAux_step _ _ _ _ nth_prime_1, expAux_zero]
  · obtain ⟨f, hf⟩ : ∃ f, m = f + 5 := ⟨m - 5, by omega⟩
    unfold primExp
    rw [hf]
    rw [expAux_step (f + 4) 0 (f + 5) 2 nth_prime_0]
    rw [expAux_step (f + 3) 1 ((f + 5) / 2) 3 nth_prime_1]
    rw [expAux_step (f + 2) 2 (((f + 5) / 2) / 3) 5 nth_prime_2]
    rw [expAux_step (f + 1) 3 ((((f + 5) / 2) / 3) / 5) 7 nth_prime_3]
    rw [expAux_step f 4 (((((f + 5) / 2) / 3) / 5) / 7) 11 nth_prime_4]
    have hdiv1 : ((f + 5) / 2) / 3 = (f + 5) / 6 := by rw [Nat.div_div_eq_div_mul]
    have hdiv2 : (f + 5) / 6 / 5 = (f + 5) / 30 := by rw [Nat.div_div_eq_div_mul]
    have hdiv3 : (f + 5) / 30 / 7 = (f + 5) / 210 := by rw [Nat.div_div_eq_div_mul]
    have hdiv4 : (f + 5) / 210 / 11 = (f + 5) / 2310 := by rw [Nat.div_div_eq_div_mul]
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    have hq0 : (f + 5) / 2310 = 0 := Nat.div_eq_zero_iff.mpr (by omega)
    rw [hq0, expAux_zero, mul_one, ← hf]

private def dvdPow (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | d + 1, n => if n % p == 0 then dvdPow p d (n / p) else false

private lemma not_pow_dvd_of_dvdPow_false {p : ℕ} (hp : 0 < p) (d n : ℕ)
    (h : dvdPow p d n = false) : ¬ (p ^ d ∣ n) := by
  induction d generalizing n with
  | zero => simp [dvdPow] at h
  | succ d ih =>
    simp only [dvdPow] at h
    by_cases hmod : n % p == 0
    · simp only [hmod, ↓reduceIte] at h
      have hdp : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      intro hdvd
      have hpow : p * p ^ d ∣ p * (n / p) := by
        simpa [pow_succ', Nat.mul_div_cancel' hdp] using hdvd
      exact ih (n / p) h (Nat.dvd_of_mul_dvd_mul_left hp hpow)
    · intro hdvd
      have hpd : p ∣ n := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero d)) hdvd
      exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpd))

private def hasSqDiv (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if n % (d * d) == 0 then true else hasSqDiv n (d + 1) fuel

private lemma hasSqDiv_false_spec (n d fuel : ℕ) (h : hasSqDiv n d fuel = false) :
    ∀ x, d ≤ x → x < d + fuel → ¬ (x * x ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro x hdx hxlt
    omega
  | succ fuel ih =>
    simp only [hasSqDiv] at h
    by_cases hmod : n % (d * d) == 0
    · simp [hmod] at h
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
      intro x hdx hxlt
      rcases eq_or_lt_of_le hdx with rfl | hlt
      · intro hdvd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      · exact ih (d + 1) h x (by omega) (by omega)

private lemma squarefree_of_hasSqDiv_false {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 447)
    (h : hasSqDiv n 2 20 = false) : Squarefree n := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_mul, zero_dvd_iff] at hx
    omega
  rcases le_or_gt 2 x with hx2 | hx1
  · have hle : x * x ≤ n := Nat.le_of_dvd hn0 hx
    have hxlt : x < 2 + 20 := by nlinarith
    exact False.elim (hasSqDiv_false_spec n 2 20 h x hx2 hxlt hx)
  · have hx_eq : x = 1 := by omega
    subst hx_eq
    simp

private def checkN (n : ℕ) : Bool :=
  if !hasSqDiv n 2 20 then true
  else
    let m := arithDerivFuel 9 n
    decide (m < 2310) &&
      !(dvdPow 2 (m % 2) n && dvdPow 3 ((m / 2) % 3) n && dvdPow 5 ((m / 6) % 5) n &&
        dvdPow 7 ((m / 30) % 7) n && dvdPow 11 ((m / 210) % 11) n)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkN (lo + len) && checkRange lo len

private lemma chk_1 : checkRange 1 50 = true := by decide
private lemma chk_2 : checkRange 51 50 = true := by decide
private lemma chk_3 : checkRange 101 50 = true := by decide
private lemma chk_4 : checkRange 151 50 = true := by decide
private lemma chk_5 : checkRange 201 50 = true := by decide
private lemma chk_6 : checkRange 251 50 = true := by decide
private lemma chk_7 : checkRange 301 50 = true := by decide
private lemma chk_8 : checkRange 351 50 = true := by decide
private lemma chk_9 : checkRange 401 47 = true := by decide

private lemma checkN_of_checkRange (lo len : ℕ) (h : checkRange lo len = true) :
    ∀ n, lo ≤ n → n < lo + len → checkN n = true := by
  induction len with
  | zero =>
    intro n hlo hlt
    omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro n hlo hlt
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact h.1
    · exact ih h.2 n hlo hlt'

private lemma checkN_le_447 (n : ℕ) (hn0 : 0 < n) (hn447 : n ≤ 447) : checkN n = true := by
  by_cases h1 : n ≤ 50
  · exact checkN_of_checkRange 1 50 chk_1 n hn0 (by omega)
  by_cases h2 : n ≤ 100
  · exact checkN_of_checkRange 51 50 chk_2 n (by omega) (by omega)
  by_cases h3 : n ≤ 150
  · exact checkN_of_checkRange 101 50 chk_3 n (by omega) (by omega)
  by_cases h4 : n ≤ 200
  · exact checkN_of_checkRange 151 50 chk_4 n (by omega) (by omega)
  by_cases h5 : n ≤ 250
  · exact checkN_of_checkRange 201 50 chk_5 n (by omega) (by omega)
  by_cases h6 : n ≤ 300
  · exact checkN_of_checkRange 251 50 chk_6 n (by omega) (by omega)
  by_cases h7 : n ≤ 350
  · exact checkN_of_checkRange 301 50 chk_7 n (by omega) (by omega)
  by_cases h8 : n ≤ 400
  · exact checkN_of_checkRange 351 50 chk_8 n (by omega) (by omega)
  exact checkN_of_checkRange 401 47 chk_9 n (by omega) (by omega)

end OMA.P_oeis_a327859_R1_H1

open OMA.S_oeis_a327859 OMA.R_oeis_a327859_R1 OMA.P_oeis_a327859_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a327859_R1.H1 := by
  intro n hn0 hn447 hnsq hdvd
  have hsq_true : hasSqDiv n 2 20 = true := by
    by_contra hfalse
    have hbf : hasSqDiv n 2 20 = false := Bool.eq_false_iff.mpr hfalse
    exact hnsq (squarefree_of_hasSqDiv_false hn0 hn447 hbf)
  have hchk : checkN n = true := checkN_le_447 n hn0 hn447
  unfold checkN at hchk
  simp only [hsq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  generalize hm_def : arithDerivFuel 9 n = m at hchk
  rcases hchk with ⟨hm_lt, hfail⟩
  have hm_eq : m = arithDeriv n := by
    rw [← hm_def]
    exact arithDerivFuel_eq 9 n hn447 (by omega)
  have ha : a n = 2 ^ (m % 2) * (3 ^ ((m / 2) % 3) * (5 ^ ((m / 6) % 5) *
      (7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11)))) := by
    rw [a, ← hm_eq]
    exact primExp_eq m hm_lt
  rw [ha] at hdvd
  have hrem3 : 3 ^ ((m / 2) % 3) * (5 ^ ((m / 6) % 5) * (7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11))) ∣ n :=
    dvd_trans (dvd_mul_left _ _) hdvd
  have hrem5 : 5 ^ ((m / 6) % 5) * (7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11)) ∣ n :=
    dvd_trans (dvd_mul_left _ _) hrem3
  have hrem7 : 7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11) ∣ n :=
    dvd_trans (dvd_mul_left _ _) hrem5
  simp only [Bool.and_eq_false_iff] at hfail
  rcases hfail with (((h2 | h3) | h5) | h7) | h11
  · exact not_pow_dvd_of_dvdPow_false (by omega) (m % 2) n h2 (dvd_trans (dvd_mul_right _ _) hdvd)
  · exact not_pow_dvd_of_dvdPow_false (by omega) ((m / 2) % 3) n h3 (dvd_trans (dvd_mul_right _ _) hrem3)
  · exact not_pow_dvd_of_dvdPow_false (by omega) ((m / 6) % 5) n h5 (dvd_trans (dvd_mul_right _ _) hrem5)
  · exact not_pow_dvd_of_dvdPow_false (by omega) ((m / 30) % 7) n h7 (dvd_trans (dvd_mul_right _ _) hrem7)
  · exact not_pow_dvd_of_dvdPow_false (by omega) ((m / 210) % 11) n h11 (dvd_trans (dvd_mul_left _ _) hrem7)
