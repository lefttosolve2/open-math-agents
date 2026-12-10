import OMAReductions.R_mo_235576_R2

/-!
For a two-prime cofactor `p^a*q^b`, put `M = 3^(2*power+1)`, `T = M-1`,
`A = p^(2*a)`, `B = q^(2*b)` and `D = M*T - (p-M)*(q-M)`. The geometric
divisor sums give `D*A*B = T*p*A + T*q*B - (p-1)*(q-1) - T`.
Positivity bounds the primes by `p < 2*M`, `q < M^2`. These bounds force the
first exponent to be one. Factoring the equation then shows the second
exponent is also one. The two-prime case becomes a bounded search over primes.
-/

namespace OMA.R_mo_235576_R2_H1_R1

open ArithmeticFunction Finset OMA.S_mo_235576

private theorem sigma_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p : ℤ) - 1) * (sigma 1 ((p ^ a) ^ 2) : ℕ) =
      (p : ℤ) * ((p : ℤ) ^ a) ^ 2 - 1 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (OMA.R_mo_235576_R2.prime_geom hp a)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_sub hp.one_le] at h
  rw [OMA.R_mo_235576_R2.parts]
  push_cast
  linear_combination -h

private theorem balance {m p q a b : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (he : (p ^ a * q ^ b) ^ 2 - 1 = (m - 1) * properSigmaSq (p ^ a * q ^ b)) :
    let M : ℤ := m
    let P : ℤ := p
    let Q : ℤ := q
    let A := (P ^ a) ^ 2
    let B := (Q ^ b) ^ 2
    let T := M - 1
    let D := M * T - (P - M) * (Q - M)
    D * A * B = T * P * A + T * Q * B - (P - 1) * (Q - 1) - T := by
  dsimp only
  let A := ((p : ℤ) ^ a) ^ 2
  let B := ((q : ℤ) ^ b) ^ 2
  let L := (sigma 1 ((p ^ a) ^ 2) : ℤ)
  let R := (sigma 1 ((q ^ b) ^ 2) : ℤ)
  have hc := (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a).pow_right b
  have hn : 1 ≤ (p ^ a * q ^ b) ^ 2 := by
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact Nat.succ_le_of_lt (by positivity)
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  change (((p ^ a * q ^ b) ^ 2 - 1 : ℕ) : ℤ) =
    (((m - 1) * properSigmaSq (p ^ a * q ^ b) : ℕ) : ℤ) at hz
  rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_sub hm] at hz
  push_cast at hz
  rw [mul_pow] at hz
  change A * B - 1 = ((m : ℤ) - 1) * (properSigmaSq (p ^ a * q ^ b) : ℤ) at hz
  have hs := congrArg (fun n : ℕ => (n : ℤ)) (OMA.R_mo_235576_R2.parts (p ^ a * q ^ b))
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left 2).pow_right 2)] at hs
  push_cast at hs
  change L * R = A * B + (properSigmaSq (p ^ a * q ^ b) : ℤ) at hs
  have hh : (m : ℤ) * A * B - 1 = ((m : ℤ) - 1) * (L * R) := by
    linear_combination hz - ((m : ℤ) - 1) * hs
  have hLR : ((p : ℤ) - 1) * ((q : ℤ) - 1) * (L * R) =
      ((p : ℤ) * A - 1) * ((q : ℤ) * B - 1) := by
    convert congrArg₂ (· * ·) (sigma_prime_power hp a) (sigma_prime_power hq b) using 1
    change _ = ((p : ℤ) - 1) * L * (((q : ℤ) - 1) * R)
    ring
  change ((m : ℤ) * ((m : ℤ) - 1) - ((p : ℤ) - m) * ((q : ℤ) - m)) * A * B = _
  linear_combination -(((p : ℤ) - 1) * ((q : ℤ) - 1)) * hh - ((m : ℤ) - 1) * hLR

/-- In the two-prime case the primes lie in bounded intervals, and both exponents are one. -/
private theorem two_prime_shape {m p q a b : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hq : q.Prime)
    (hmp : m < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b)
    (he : (p ^ a * q ^ b) ^ 2 - 1 = (m - 1) * properSigmaSq (p ^ a * q ^ b)) :
    let M : ℤ := m
    let P : ℤ := p
    let Q : ℤ := q
    let T := M - 1
    let D := M * T - (P - M) * (Q - M)
    p < 2 * m ∧ q < m ^ 2 ∧ 0 < D ∧ a = 1 ∧ b = 1 ∧
      (D * P ^ 2 - T * Q) * (D * Q ^ 2 - T * P) =
        (P - 1) * (Q - 1) * ((P - M) * (Q - M)) := by
  dsimp only
  let M : ℤ := m
  let P : ℤ := p
  let Q : ℤ := q
  let T := M - 1
  let D := M * T - (P - M) * (Q - M)
  let A := (P ^ a) ^ 2
  let B := (Q ^ b) ^ 2
  change p < 2 * m ∧ q < m ^ 2 ∧ 0 < D ∧ a = 1 ∧ b = 1 ∧ _
  have hM : 2 ≤ M := by
    change 2 ≤ (m : ℤ)
    exact_mod_cast hm
  have hMP : M < P := by
    change (m : ℤ) < (p : ℤ)
    exact_mod_cast hmp
  have hPQ : P < Q := by
    change (p : ℤ) < (q : ℤ)
    exact_mod_cast hpq
  have hP : 0 < P := by omega
  have hQ : 0 < Q := by omega
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBB : Q ^ 2 ≤ B := by
    have h := pow_le_pow_right₀ (show 1 ≤ Q by omega) (show 1 ≤ b by omega)
    apply pow_le_pow_left₀ (show 0 ≤ Q by omega)
    simpa only [pow_one] using h
  have hbal : D * A * B = T * P * A + T * Q * B - (P - 1) * (Q - 1) - T :=
    balance (by omega) hp hq hpq he
  have hdom : (P - 1) * (Q - 1) < T * Q * B := by
    calc
      _ < P * Q := by nlinarith only [hP, hQ]
      _ ≤ B * Q := by
        apply mul_le_mul_of_nonneg_right _ (by omega)
        nlinarith only [hBB, hPQ, mul_nonneg (show 0 ≤ Q by omega) (show 0 ≤ Q - 1 by omega)]
      _ ≤ T * Q * B := by nlinarith only [mul_nonneg (show 0 ≤ T - 1 by omega) (mul_nonneg hQ.le hB.le)]
  have hpart : T ≤ T * P * A := by
    have hPA : 1 ≤ P * A := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    nlinarith only [mul_nonneg (show 0 ≤ T by omega) (show 0 ≤ P * A - 1 by omega)]
  have hD : 0 < D := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hA.le) hB.le
    linarith only [hbal, hneg, hdom, hpart]
  have hpBound : P < 2 * M := by
    by_contra! ht
    have hmul : M * M ≤ (P - M) * (Q - M) := by
      exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
    dsimp [D, T] at hD
    nlinarith only [hmul, hD, hM]
  have hqBound : Q < M ^ 2 := by
    have hmul : Q - M ≤ (P - M) * (Q - M) := by
      nlinarith only [mul_nonneg (show 0 ≤ P - M - 1 by omega) (show 0 ≤ Q - M by omega)]
    dsimp [D, T] at hD
    nlinarith only [hmul, hD]
  have hDp : 1 ≤ D := by omega
  have haOne : a = 1 := by
    by_contra h
    have hpow : P ^ 4 ≤ A := by
      have hh := pow_le_pow_right₀ (show 1 ≤ P by omega) (show 2 ≤ a by omega)
      simpa only [← pow_mul, A, show (2 : ℕ) * 2 = 4 by decide] using
        pow_le_pow_left₀ (show 0 ≤ P ^ 2 by positivity) hh 2
    have hQB : P ^ 2 ≤ B := by
      exact (pow_le_pow_left₀ hP.le hPQ.le 2).trans hBB
    have hQsmall : Q ≤ P ^ 2 := by
      exact hqBound.le.trans (pow_le_pow_left₀ (show 0 ≤ M by omega) hMP.le 2)
    have hsmall : P * T * Q ≤ A := by
      calc
        P * T * Q ≤ P * P * (P ^ 2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [T]; omega) hP.le)
            hQsmall hQ.le (by positivity)
        _ = P ^ 4 := by ring
        _ ≤ A := hpow
    have hLeft := mul_le_mul_of_nonneg_right hQB (mul_nonneg (show 0 ≤ T by omega) hA.le)
    have hRight := mul_le_mul_of_nonneg_right hsmall hB.le
    have hVal := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hDp (mul_nonneg hA.le hB.le)) hP.le
    have hGap := mul_pos (show 0 < P - T - 1 by dsimp [T]; omega) (mul_pos hA hB)
    have hDiscard : 0 ≤ P * ((P - 1) * (Q - 1) + T) := by
      apply mul_nonneg hP.le
      exact add_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hMul := congrArg (fun z : ℤ => P * z) hbal
    nlinarith only [hMul, hLeft, hRight, hVal, hGap, hDiscard]
  have hlast : 0 < D * B - T * P := by
    have hdB := mul_le_mul_of_nonneg_right hDp hB.le
    have hlt : T * P < Q ^ 2 := by
      rw [pow_two]
      exact (mul_lt_mul_of_pos_right (show T < Q by dsimp [T]; omega) hP).trans_le
        (mul_le_mul_of_nonneg_left hPQ.le hQ.le)
    linarith only [hdB, hBB, hlt]
  have hprod : (D * A - T * Q) * (D * B - T * P) =
      (P - 1) * (Q - 1) * ((P - M) * (Q - M)) := by
    have hh := congrArg (fun z : ℤ => D * z) hbal
    dsimp only [D, T] at hh ⊢
    linear_combination hh
  have hfirst : 1 ≤ D * A - T * Q := by
    have hh : 0 < (P - 1) * (Q - 1) * ((P - M) * (Q - M)) := by
      exact mul_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
    by_contra! hn
    have hn' : D * A - T * Q ≤ 0 := by omega
    have := mul_nonpos_of_nonpos_of_nonneg hn' hlast.le
    linarith only [hprod, hh, this]
  have haEq : A = P ^ 2 := by simp [A, haOne]
  have hbOne : b = 1 := by
    by_contra h
    have hpow : Q ^ 4 ≤ B := by
      have hh := pow_le_pow_right₀ (show 1 ≤ Q by omega) (show 2 ≤ b by omega)
      simpa only [← pow_mul, B, show (2 : ℕ) * 2 = 4 by decide] using
        pow_le_pow_left₀ (show 0 ≤ Q ^ 2 by positivity) hh 2
    have hBig := mul_le_mul_of_nonneg_right hfirst hB.le
    have hP4 := pow_le_pow_left₀ hP.le hPQ.le 4
    have hSmall := mul_pos (show 0 < P - T by dsimp [T]; omega) (show 0 < P ^ 3 by positivity)
    have hn : 0 ≤ (P - 1) * (Q - 1) := mul_nonneg (by omega) (by omega)
    rw [haEq] at hbal hBig
    nlinarith only [hbal, hBig, hpow, hP4, hSmall, hn, hT]
  have hbEq : B = Q ^ 2 := by simp [B, hbOne]
  change (p : ℤ) < 2 * (m : ℤ) at hpBound
  change (q : ℤ) < (m : ℤ) ^ 2 at hqBound
  exact ⟨by exact_mod_cast hpBound, by exact_mod_cast hqBound, hD, haOne, hbOne,
    by rw [haEq, hbEq] at hprod; exact hprod⟩

/-- Finite two-prime condition for each power beyond the certified first case. -/
def H1 : Prop := ∀ power p q : ℕ, 2 ≤ power → p.Prime → q.Prime →
  let m := 3 ^ (power * 2 + 1)
  m < p → p < q → p < 2 * m → q < m ^ 2 →
  let M : ℤ := m
  let P : ℤ := p
  let Q : ℤ := q
  let T := M - 1
  let D := M * T - (P - M) * (Q - M)
  0 < D →
  (D * P ^ 2 - T * Q) * (D * Q ^ 2 - T * P) ≠
    (P - 1) * (Q - 1) * ((P - M) * (Q - M))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem first_power : ∀ p : Fin 54, 27 < p.val → p.val.Prime →
    ∀ q : Fin 378, p.val < q.val → q.val.Prime →
      let P : ℤ := p.val
      let Q : ℤ := q.val
      let D := 702 - (P - 27) * (Q - 27)
      0 < D →
      (D * P ^ 2 - 26 * Q) * (D * Q ^ 2 - 26 * P) ≠
        (P - 1) * (Q - 1) * ((P - 27) * (Q - 27)) := by
  decide +kernel

/-- Cofactors having at least three distinct primes. -/
def H2 : Prop := ∀ power core : ℕ, 0 < power → 1 < core → Odd core →
  3 ≤ core.primeFactors.card → 3 ^ (power * 2 + 1) < core.minFac →
  core ^ 2 - 1 ≠ (3 ^ (power * 2 + 1) - 1) * properSigmaSq core

private theorem two_prime_factors {core : ℕ} (hc : 1 < core) (hcard : core.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < a ∧ 0 < b ∧
      p ∣ core ∧ core = p ^ a * q ^ b := by
  obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.mp hcard
  have hx : x ∈ core.primeFactors := by simp [hpair]
  have hy : y ∈ core.primeFactors := by simp [hpair]
  have xp := Nat.prime_of_mem_primeFactors hx
  have yp := Nat.prime_of_mem_primeFactors hy
  have xd := Nat.dvd_of_mem_primeFactors hx
  have yd := Nat.dvd_of_mem_primeFactors hy
  have hc0 : core ≠ 0 := by omega
  have xa := xp.factorization_pos_of_dvd hc0 xd
  have ya := yp.factorization_pos_of_dvd hc0 yd
  have hprod := Nat.prod_primeFactors_pow_factorization hc0
  rw [hpair, prod_insert (by simpa using hxy), prod_singleton] at hprod
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, _, _, xp, yp, h, xa, ya, xd, hprod⟩
  · exact ⟨y, x, _, _, yp, xp, h, ya, xa, yd, hprod.trans (mul_comm _ _)⟩

theorem main : H1 → H2 → OMA.R_mo_235576_R2.H1 := by
  intro two many power core hpower hcore hodd hnpp hleast he
  have hcard : 2 ≤ core.primeFactors.card :=
    (one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hcore).mp hnpp))
  by_cases h : 3 ≤ core.primeFactors.card
  · exact many power core hpower hcore hodd h hleast he
  obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, hpdiv, hshape⟩ := two_prime_factors hcore (by omega)
  let m : ℕ := 3 ^ (power * 2 + 1)
  have hm : 2 ≤ m := by
    exact (by decide : 2 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmp : m < p := hleast.trans_le (Nat.minFac_le_of_dvd hp.two_le hpdiv)
  rw [hshape] at he
  obtain ⟨hpBound, hqBound, hD, _, _, hpair⟩ := two_prime_shape hm hp hq hmp hpq ha hb he
  by_cases low : power = 1
  · subst power
    have hp54 : p < 54 := by simpa [m] using hpBound
    have h27 : 27 < p := by simpa [m] using hmp
    have hp29 : 29 ≤ p := by
      by_contra! h
      have hp28 : p = 28 := by omega
      exact (by decide : ¬ Nat.Prime 28) (hp28 ▸ hp)
    have hp29z : 29 ≤ (p : ℤ) := by exact_mod_cast hp29
    have hq27z : (27 : ℤ) ≤ q := by
      have hq27 : 27 ≤ q := by omega
      exact_mod_cast hq27
    have hD' : 0 < (702 : ℤ) - ((p : ℤ) - 27) * ((q : ℤ) - 27) := hD
    have hq378 : q < 378 := by
      have hmul := mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 29 by omega)
        (show 0 ≤ (q : ℤ) - 27 by omega)
      have hqz : (q : ℤ) < 378 := by nlinarith only [hmul, hD']
      exact_mod_cast hqz
    exact first_power ⟨p, hp54⟩ h27 hp ⟨q, hq378⟩ hpq hq hD' hpair
  · exact two power p q (by omega) hp hq hmp hpq hpBound hqBound hD hpair

end OMA.R_mo_235576_R2_H1_R1
