import OMAReductions.R_oeis_a395523_R1_H1_R1
import Mathlib

namespace OMA.A395523

/-- `k` is a period of the Fibonacci pair modulo `m`. -/
def Per (m k : ℕ) : Prop := Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m]

namespace perlift

/-- The Fibonacci matrix over a commutative ring. -/
def fibQ (R : Type) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 0]

/-- Powers of the Fibonacci matrix. -/
theorem fibQ_pow (R : Type) [CommRing R] (k : ℕ) :
    fibQ R ^ k = !![(Nat.fib (k + 1) : R), (Nat.fib k : R);
      (Nat.fib k : R), (Nat.fib (k + 1) : R) - (Nat.fib k : R)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, fibQ, Nat.fib_add_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- A period is the same as the Fibonacci matrix having that power equal to one. -/
theorem per_iff_fibQ (m k : ℕ) : Per m k ↔ fibQ (ZMod m) ^ k = 1 := by
  rw [fibQ_pow, Per, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_zero, Nat.cast_one]
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp at h00 h01
    exact ⟨h01, h00⟩

/-- Binomial expansion when the square of the perturbation vanishes. -/
theorem one_add_pow_of_mul_self_eq_zero {A : Type} [Ring A] (E : A) (hE : E * E = 0) (n : ℕ) :
    (1 + E) ^ n = 1 + n • E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hE, smul_zero, add_zero,
      succ_nsmul]
    abel

/-- Multiples of a period are periods. -/
theorem per_mul (m k c : ℕ) (h : Per m k) : Per m (k * c) := by
  rw [per_iff_fibQ] at h ⊢
  rw [pow_mul, h, one_pow]

/-- Lifting: a period modulo `m` times `p` is a period modulo `m * p`, when `p ∣ m`. -/
theorem per_lift (m k p : ℕ) (hm : 0 < m) (hpm : p ∣ m) (h : Per m k) : Per (m * p) (k * p) := by
  have _ := hm
  obtain ⟨h0, h1⟩ := h
  obtain ⟨u, hu⟩ := Nat.modEq_zero_iff_dvd.mp h0
  obtain ⟨w, hw⟩ := Nat.modEq_iff_dvd.mp h1
  rw [per_iff_fibQ, pow_mul]
  have hMM : (m : ZMod (m * p)) * (m : ZMod (m * p)) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_left m hpm)
  have hpM : (p : ZMod (m * p)) * (m : ZMod (m * p)) = 0 := by
    rw [← Nat.cast_mul, mul_comm]
    exact ZMod.natCast_self _
  have ha : (Nat.fib k : ZMod (m * p)) = (m : ZMod (m * p)) * (u : ZMod (m * p)) := by
    rw [hu, Nat.cast_mul]
  have hb : (Nat.fib (k + 1) : ZMod (m * p))
      = (m : ZMod (m * p)) * (-(w : ZMod (m * p))) + 1 := by
    have hc := congrArg (Int.cast : ℤ → ZMod (m * p)) hw
    push_cast at hc
    linear_combination -hc
  have hQ : fibQ (ZMod (m * p)) ^ k = 1 + (m : ZMod (m * p)) •
      !![-(w : ZMod (m * p)), (u : ZMod (m * p));
        (u : ZMod (m * p)), -(w : ZMod (m * p)) - (u : ZMod (m * p))] := by
    rw [fibQ_pow, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hEE : ((m : ZMod (m * p)) •
      !![-(w : ZMod (m * p)), (u : ZMod (m * p));
        (u : ZMod (m * p)), -(w : ZMod (m * p)) - (u : ZMod (m * p))]) *
      ((m : ZMod (m * p)) •
      !![-(w : ZMod (m * p)), (u : ZMod (m * p));
        (u : ZMod (m * p)), -(w : ZMod (m * p)) - (u : ZMod (m * p))]) = 0 := by
    rw [smul_mul_smul_comm, hMM, zero_smul]
  rw [hQ, one_add_pow_of_mul_self_eq_zero _ hEE, ← smul_assoc, nsmul_eq_mul, hpM, zero_smul,
    add_zero]

end perlift

namespace perprime

/-- Powers of the Fibonacci matrix. -/
theorem fibMat_pow {R : Type*} [CommRing R] (k : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ k
      = !![(Nat.fib (k + 1) : R), (Nat.fib k : R);
           (Nat.fib k : R), (Nat.fib (k + 1) : R) - (Nat.fib k : R)] := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_fin_two]
    simp
  | succ k ih =>
    have h2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [pow_succ, ih, h2]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A power of the Fibonacci matrix equal to one gives a period. -/
theorem per_of_fibMat_pow (p k : ℕ)
    (h : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k = 1) : Per p k := by
  rw [fibMat_pow] at h
  have h01 := congrFun (congrFun h 0) 1
  have h00 := congrFun (congrFun h 0) 0
  simp at h01 h00
  constructor
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h01)
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h00)

/-- The Fibonacci matrix modulo a prime `p` has order dividing `2 p (p - 1) (p + 1)`. -/
theorem fibMat_pow_eq_one (p : ℕ) (hp : p.Prime) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (2 * p * (p - 1) * (p + 1)) = 1 := by
  haveI := Fact.mk hp
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod p), Q = !![1, 1; 1, 0] := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ZMod p, a = (Nat.fib (p + 1) : ZMod p) - (Nat.fib p : ZMod p) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod p, b = (Nat.fib p : ZMod p) := ⟨_, rfl⟩
  have hQp : Q ^ p = !![a + b, b; b, a] := by
    rw [hQ, fibMat_pow, ha, hb]
    simp
  rw [← hQ]
  have hQQ : Q * Q = Q + 1 := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : Q * (Q - 1) = 1 := by
    rw [mul_sub, hQQ, mul_one]
    simp
  have hAA : Q ^ p * Q ^ p = Q ^ p + 1 := by
    rw [← (Commute.refl Q).mul_pow, hQQ, add_pow_char_of_commute p (Commute.one_right Q),
      one_pow]
  rw [hQp] at hAA
  have e1 : (a + b) * b + b * a = b := by
    have := congrFun (congrFun hAA 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e2 : b * b + a * a = a + 1 := by
    have := congrFun (congrFun hAA 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have key : Q ^ (p * (p - 1)) = 1 ∨ Q ^ (p - 1) = 1 ∨ Q ^ ((p + 1) * 2) = 1 := by
    by_cases hb0 : b = 0
    · left
      have e2' : a * a = a + 1 := by
        rw [hb0] at e2
        linear_combination e2
      have ha0 : a ≠ 0 := by
        intro h
        rw [h] at e2'
        simp at e2'
      have hsc : Q ^ p = a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [hQp, hb0]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [pow_mul, hsc, smul_pow, one_pow, ZMod.pow_card_sub_one_eq_one ha0, one_smul]
    · right
      have e3 : 2 * a + b = 1 := by
        have h0 : b * (2 * a + b - 1) = 0 := by linear_combination e1
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hb0
        · linear_combination h
      have e4 : (5 : ZMod p) * (a * (a - 1)) = 0 := by
        have hb' : b = 1 - 2 * a := by linear_combination e3
        rw [hb'] at e2
        linear_combination e2
      have h5 : (5 : ZMod p) ≠ 0 := by
        intro h5
        have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast h5)
        have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd
        apply hb0
        rw [hb, ZMod.natCast_eq_zero_iff, hp5]
        norm_num
      have ha01 : a = 0 ∨ a = 1 := by
        rcases mul_eq_zero.mp e4 with h | h
        · exact absurd h h5
        · rcases mul_eq_zero.mp h with h | h
          · left
            exact h
          · right
            linear_combination h
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      rcases ha01 with ha0 | ha1
      · left
        have hb1 : b = 1 := by
          rw [ha0] at e3
          linear_combination e3
        have hQpQ : Q ^ p = Q := by
          rw [hQp, ha0, hb1, hQ]
          simp
        have h1 : Q ^ (p - 1) * Q = Q := by
          rw [← pow_succ, hp1, hQpQ]
        calc Q ^ (p - 1) = Q ^ (p - 1) * (Q * (Q - 1)) := by rw [hinv, mul_one]
          _ = (Q ^ (p - 1) * Q) * (Q - 1) := by rw [mul_assoc]
          _ = 1 := by rw [h1, hinv]
      · right
        have hb1 : b = -1 := by
          rw [ha1] at e3
          linear_combination e3
        have hQpQ : Q ^ p = 1 - Q := by
          rw [hQp, ha1, hb1, hQ]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        have h1 : Q ^ (p + 1) = -1 := by
          rw [pow_succ, hQpQ, sub_mul, one_mul, hQQ]
          abel
        rw [pow_mul, h1]
        simp
  rcases key with h | h | h
  · have hexp : 2 * p * (p - 1) * (p + 1) = (p * (p - 1)) * (2 * (p + 1)) := by ring
    rw [hexp, pow_mul, h, one_pow]
  · have hexp : 2 * p * (p - 1) * (p + 1) = (p - 1) * (2 * p * (p + 1)) := by ring
    rw [hexp, pow_mul, h, one_pow]
  · have hexp : 2 * p * (p - 1) * (p + 1) = ((p + 1) * 2) * (p * (p - 1)) := by ring
    rw [hexp, pow_mul, h, one_pow]

theorem per_prime (p : ℕ) (hp : p.Prime) : Per p (2 * p * (p - 1) * (p + 1)) := by
  exact per_of_fibMat_pow p _ (fibMat_pow_eq_one p hp)

end perprime

namespace perfact

theorem per_of_dvd {m d k : ℕ} (h : Per m k) (hd : d ∣ m) : Per d k :=
  ⟨Nat.ModEq.of_dvd hd h.1, Nat.ModEq.of_dvd hd h.2⟩

theorem per_mul_coprime {a b k : ℕ} (hab : Nat.Coprime a b) (ha : Per a k) (hb : Per b k) :
    Per (a * b) k :=
  ⟨(Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ha.1, hb.1⟩,
   (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ha.2, hb.2⟩⟩

theorem per_one (k : ℕ) : Per 1 k := ⟨Nat.modEq_one, Nat.modEq_one⟩

theorem per_two_three : Per 2 3 := by
  unfold Per Nat.ModEq
  decide

/-- The period used for a prime `p`. -/
def cper (p : ℕ) : ℕ := if p = 2 then 3 else 2 * p * (p - 1) * (p + 1)

theorem per_prime_cper
    (hprime : ∀ p : ℕ, p.Prime → Per p (2 * p * (p - 1) * (p + 1)))
    (p : ℕ) (hp : p.Prime) : Per p (cper p) := by
  unfold cper
  split_ifs with h
  · subst h
    exact per_two_three
  · exact hprime p hp

theorem per_prime_pow
    (hprime : ∀ p : ℕ, p.Prime → Per p (2 * p * (p - 1) * (p + 1)))
    (hlift : ∀ m k p : ℕ, 0 < m → p ∣ m → Per m k → Per (m * p) (k * p))
    (p : ℕ) (hp : p.Prime) (j : ℕ) : Per (p ^ (j + 1)) (cper p * p ^ j) := by
  induction j with
  | zero => simpa using per_prime_cper hprime p hp
  | succ j ih =>
    have h := hlift (p ^ (j + 1)) (cper p * p ^ j) p (pow_pos hp.pos _)
      (dvd_pow_self p (Nat.succ_ne_zero j)) ih
    have e1 : p ^ (j + 1) * p = p ^ (j + 1 + 1) := (pow_succ p (j + 1)).symm
    have e2 : cper p * p ^ j * p = cper p * p ^ (j + 1) := by rw [mul_assoc, ← pow_succ]
    rw [e1, e2] at h
    exact h

theorem cper_mul_dvd (N : ℕ) (hN : 3 ≤ N) (p : ℕ) (hp : p.Prime) (j : ℕ)
    (h : p ^ (j + 1) ∣ N.factorial ^ 4) : cper p * p ^ j ∣ N.factorial ^ 4 := by
  have hpK : p ∣ N.factorial ^ 4 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) h
  have hpF : p ∣ N.factorial := hp.dvd_of_dvd_pow hpK
  have hpN : p ≤ N := hp.dvd_factorial.mp hpF
  by_cases h2 : p = 2
  · subst h2
    have h3 : 3 ∣ N.factorial ^ 4 :=
      dvd_trans (Nat.dvd_factorial (by norm_num) hN) (dvd_pow_self _ (by norm_num))
    have hc : Nat.Coprime (2 ^ (j + 1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
    have hm := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h h3
    refine dvd_trans ?_ hm
    have h23 : cper 2 = 3 := by simp [cper]
    rw [h23]
    exact ⟨2, by ring⟩
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hc : cper p = 2 * p * (p - 1) * (p + 1) := by simp [cper, h2]
    have he : cper p * p ^ j = p ^ (j + 1) * (2 * (p - 1) * (p + 1)) := by
      rw [hc]
      ring
    rw [he]
    have hd2 : 2 ∣ N.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have hd1 : p - 1 ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hd3 : p + 1 ∣ N.factorial * N.factorial := by
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h h2
        · exact h
      have e : p + 1 = 2 * ((p + 1) / 2) := by omega
      rw [e]
      exact mul_dvd_mul hd2 (Nat.dvd_factorial (by omega) (by omega))
    have hd : 2 * (p - 1) * (p + 1) ∣ N.factorial ^ 4 := by
      have hm := mul_dvd_mul (mul_dvd_mul hd2 hd1) hd3
      have e : N.factorial ^ 4 = N.factorial * N.factorial * (N.factorial * N.factorial) := by
        ring
      rw [e]
      exact hm
    have hcop : Nat.Coprime (p ^ (j + 1)) (2 * (p - 1) * (p + 1)) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.mul_right
        · exact (Nat.coprime_primes hp Nat.prime_two).mpr h2
        · rw [hp.coprime_iff_not_dvd]
          intro hdv
          have hle := Nat.le_of_dvd (by omega) hdv
          omega
      · rw [hp.coprime_iff_not_dvd]
        intro hdv
        have h1 := (Nat.dvd_add_right (dvd_refl p)).mp hdv
        have hle := Nat.le_of_dvd (by norm_num) h1
        omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h hd

theorem per_prime_pow_fact
    (hprime : ∀ p : ℕ, p.Prime → Per p (2 * p * (p - 1) * (p + 1)))
    (hmul : ∀ m k c : ℕ, Per m k → Per m (k * c))
    (hlift : ∀ m k p : ℕ, 0 < m → p ∣ m → Per m k → Per (m * p) (k * p))
    (N : ℕ) (hN : 3 ≤ N) (p : ℕ) (hp : p.Prime) (j : ℕ)
    (h : p ^ (j + 1) ∣ N.factorial ^ 4) : Per (p ^ (j + 1)) (N.factorial ^ 4) := by
  obtain ⟨q, hq⟩ := cper_mul_dvd N hN p hp j h
  have hm := hmul (p ^ (j + 1)) (cper p * p ^ j) q (per_prime_pow hprime hlift p hp j)
  rw [← hq] at hm
  exact hm

theorem per_factorial
    (hprime : ∀ p : ℕ, p.Prime → Per p (2 * p * (p - 1) * (p + 1)))
    (hmul : ∀ m k c : ℕ, Per m k → Per m (k * c))
    (hlift : ∀ m k p : ℕ, 0 < m → p ∣ m → Per m k → Per (m * p) (k * p))
    (N : ℕ) (hN : 3 ≤ N) : Per (N.factorial ^ 4) (N.factorial ^ 4) := by
  have hK : N.factorial ^ 4 ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero N)
  have key : ∀ a : ℕ, a ∣ N.factorial ^ 4 → Per a (N.factorial ^ 4) := by
    intro a
    induction a using Nat.recOnPosPrimePosCoprime with
    | prime_pow p n hp hn =>
      intro h
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      exact per_prime_pow_fact hprime hmul hlift N hN p hp j h
    | zero =>
      intro h
      exact absurd (zero_dvd_iff.mp h) hK
    | one =>
      intro _
      exact per_one _
    | coprime a b ha hb hab iha ihb =>
      intro h
      exact per_mul_coprime hab (iha (dvd_trans (dvd_mul_right a b) h))
        (ihb (dvd_trans (dvd_mul_left b a) h))
  exact key _ (dvd_refl _)

end perfact

namespace evper

theorem exists_eventualPeriod_of_per (K : ℕ) (hK : 0 < K) (h : Per K K) :
    ∃ t : ℕ, 0 < t ∧ OMA.S_oeis_a395523.eventualPeriod K t := by
  haveI : NeZero K := ⟨hK.ne'⟩
  obtain ⟨h0, h1⟩ := h
  have h0' : Nat.fib K % K = 0 := by
    have h0a : Nat.fib K % K = 0 % K := h0
    rwa [Nat.zero_mod] at h0a
  have h1' : Nat.fib (K + 1) % K = 1 % K := h1
  have hc : ∀ a b : ℤ, a ≡ b [ZMOD (K : ℤ)] → Int.fib a ≡ Int.fib b [ZMOD (K : ℤ)] :=
    fun a b hab => OMA.R_oeis_a395523_R1_H1_R1.fib_congr h0' h1' hab
  -- the induced map on residues
  obtain ⟨g, hg⟩ : ∃ g : ZMod K → ZMod K,
      ∀ y : ℤ, g (y : ZMod K) = ((Int.fib y : ℤ) : ZMod K) := by
    refine ⟨fun r => ((Int.fib ((r.val : ℕ) : ℤ) : ℤ) : ZMod K), ?_⟩
    intro y
    show ((Int.fib (((y : ZMod K).val : ℕ) : ℤ) : ℤ) : ZMod K) = ((Int.fib y : ℤ) : ZMod K)
    rw [ZMod.intCast_eq_intCast_iff]
    apply hc
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hit : ∀ m : ℕ, ∀ x : ℤ,
      (((Int.fib^[m]) x : ℤ) : ZMod K) = g^[m] (x : ZMod K) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x, hg]
  have key : ∀ a b : ℕ, a < b → g^[a] = g^[b] →
      ∃ t : ℕ, 0 < t ∧ OMA.S_oeis_a395523.eventualPeriod K t := by
    intro a b hlt hEq
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    unfold OMA.S_oeis_a395523.eventualPeriod
    refine ⟨a, ?_⟩
    intro m hm x
    rw [← ZMod.intCast_eq_intCast_iff, hit, hit]
    have e : m + (b - a) = (m - a) + b := by omega
    have e2 : g^[m] (x : ZMod K) = g^[(m - a) + a] (x : ZMod K) := by
      rw [Nat.sub_add_cancel hm]
    rw [e2, e, Function.iterate_add_apply, Function.iterate_add_apply, hEq]
  obtain ⟨a, b, hab, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => g^[m])
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt hEq
  · exact key b a hlt hEq.symm

end evper

end OMA.A395523

theorem OMA.solution : OMA.R_oeis_a395523_R1_H1_R1.H1 := by
  intro n hn
  have hper := OMA.A395523.perfact.per_factorial OMA.A395523.perprime.per_prime OMA.A395523.perlift.per_mul
    OMA.A395523.perlift.per_lift (max n 3) (le_max_right n 3)
  obtain ⟨t, ht, M, hM⟩ := OMA.A395523.evper.exists_eventualPeriod_of_per _
    (pow_pos (Nat.factorial_pos (max n 3)) 4) hper
  have hdvd : n ∣ (max n 3).factorial ^ 4 :=
    (Nat.dvd_factorial hn (le_max_left n 3)).trans (dvd_pow_self _ (by norm_num))
  have hdvdZ : (n : ℤ) ∣ (((max n 3).factorial ^ 4 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  exact ⟨t, ht, M, fun m hm x => (hM m hm x).of_dvd hdvdZ⟩
