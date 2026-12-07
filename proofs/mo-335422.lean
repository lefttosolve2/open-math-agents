import OMAStatements.S_mo_335422
import Mathlib

/-! Proof outline: k = 4mn - m - n exactly when 4k + 1 = (4m - 1)(4n - 1), which happens exactly
when 4k + 1 has a prime divisor congruent to 3 mod 4 (the characterisation in the MathOverflow
answer). Every prime divisor of 4k + 1 is congruent to 1 mod 4 exactly when -1 is a square modulo
4k + 1 (Hensel lifting at each prime power and the Chinese remainder theorem), i.e. when
x^2 + 1 = t (4k + 1) for some natural numbers x, t. The polynomial
k (1 - (x^2 + 1 - t (4k + 1))^2) then takes exactly the elements of B as its positive values. -/

namespace OMA.Helpers_mo_335422
open OMA.S_mo_335422

lemma odd_of_dvd {p k : ℕ} (h : p ∣ 4 * k + 1) : p % 2 = 1 := by
  by_contra h'
  have := (show 2 ∣ p by omega).trans h
  omega

private lemma prime_mod_four (n : ℕ) (hn : n % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.recOnMul with
  | zero => simp at hn
  | one => simp at hn
  | prime p hp => exact ⟨p, hp, dvd_rfl, hn⟩
  | mul a b ha hb =>
    have step : ∀ u v : Fin 4, (u.val * v.val) % 4 = 3 → u.val = 3 ∨ v.val = 3 := by decide
    rw [Nat.mul_mod] at hn
    rcases step ⟨_, Nat.mod_lt a (by decide)⟩ ⟨_, Nat.mod_lt b (by decide)⟩ hn with h | h
    · obtain ⟨p, hp, hd, h4⟩ := ha h
      exact ⟨p, hp, dvd_mul_of_dvd_left hd _, h4⟩
    · obtain ⟨p, hp, hd, h4⟩ := hb h
      exact ⟨p, hp, dvd_mul_of_dvd_right hd _, h4⟩

lemma A_iff (k : ℕ) : k ∈ A ↔ ∃ p : ℕ, p.Prime ∧ p ∣ 4 * k + 1 ∧ p % 4 = 3 := by
  constructor
  · rintro ⟨m, n, hm, hn, h⟩
    have e : 4 * k + 1 = (4 * m - 1) * (4 * n - 1) := by
      zify [show 1 ≤ 4 * m by omega, show 1 ≤ 4 * n by omega] at h ⊢
      linear_combination 4 * h
    obtain ⟨p, hp, hd, h4⟩ := prime_mod_four (4 * m - 1) (by omega)
    rw [e]
    exact ⟨p, hp, dvd_mul_of_dvd_left hd _, h4⟩
  · rintro ⟨p, hp, ⟨q, hq⟩, h3⟩
    have hq3 : q % 4 = 3 := by
      have hh := congrArg (· % 4) hq
      rw [Nat.mul_mod, h3] at hh
      omega
    refine ⟨p / 4 + 1, q / 4 + 1, by omega, by omega, ?_⟩
    nth_rw 1 [show p = 4 * (p / 4) + 3 by omega] at hq
    nth_rw 1 [show q = 4 * (q / 4) + 3 by omega] at hq
    qify at hq ⊢
    linear_combination (1 / 4 : ℚ) * hq

theorem B_iff (k : ℕ) : k ∈ B ↔ 0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ 4 * k + 1 → p % 4 = 1 := by
  unfold B
  simp only [Set.mem_ofPred_eq, A_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp hd
    have h2 := odd_of_dvd hd
    by_contra h1
    exact h ⟨p, hp, hd, by omega⟩
  · rintro h ⟨p, hp, hd, h3⟩
    have := h p hp hd
    omega

/-- Raising a root modulo p to the power p^e gives a root modulo p^(e+1). -/
lemma hensel (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (e : ℕ) :
    ∃ x : ℤ, (p : ℤ) ^ (e + 1) ∣ x ^ 2 + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
  let x : ℤ := y.val
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hbase : x ^ 2 ≡ -1 [SMOD I] := by
    rw [SModEq.sub_mem]
    dsimp only [I]
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (x : ZMod p) = y by simp [x, ZMod.natCast_zmod_val], sq, ← hy]
    ring
  have hpI : (p : ℤ) ∈ I := Ideal.subset_span (by simp)
  have hpow := SModEq.pow_pow_add_one hpI hbase e
  have ho : Odd (p ^ e) := (Nat.odd_iff.mpr (show p % 2 = 1 by omega)).pow
  rw [SModEq.sub_mem] at hpow
  dsimp only [I] at hpow
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← pow_mul, mul_comm 2 (p ^ e), pow_mul, ho.neg_one_pow, sub_neg_eq_add] at hpow
  exact ⟨x ^ p ^ e, hpow⟩

lemma isSquare_of_primes : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) →
    IsSquare (-1 : ZMod n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ h
    have h1 := h p hp (dvd_pow_self p (by omega))
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨x, hx⟩ := hensel p hp h1 e'
    refine ⟨(x : ZMod (p ^ (e' + 1))), ?_⟩
    have h0 : ((x ^ 2 + 1 : ℤ) : ZMod (p ^ (e' + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hx
    push_cast at h0
    linear_combination -h0
  | zero => intro h; omega
  | one => intro _ _; exact ⟨0, Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ h
    exact ZMod.isSquare_neg_one_mul hab (iha (by omega) fun p hp hd => h p hp (Dvd.dvd.mul_right hd b))
      (ihb (by omega) fun p hp hd => h p hp (Dvd.dvd.mul_left hd a))

lemma exists_dvd_of_primes (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    ∃ x : ℕ, n ∣ x ^ 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨y, hy⟩ := isSquare_of_primes n hn h
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

lemma primes_of_dvd (n x : ℕ) (h : n ∣ x ^ 2 + 1) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p % 4 ≠ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) p).mpr (hd.trans h)
  push_cast at h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by linear_combination h0)

open MvPolynomial in
/-- the polynomial k (1 - (x^2 + 1 - t (4k + 1))^2) -/
noncomputable def Q : MvPolynomial (Fin 3) ℤ :=
  X 0 * (1 - (X 1 ^ 2 + 1 - X 2 * (4 * X 0 + 1)) ^ 2)

lemma eval_Q (v : Fin 3 → ℕ) : MvPolynomial.eval (fun i => (v i : ℤ)) Q =
    (v 0 : ℤ) * (1 - ((v 1 : ℤ) ^ 2 + 1 - (v 2 : ℤ) * (4 * (v 0 : ℤ) + 1)) ^ 2) := by
  simp [Q]

theorem poly (k : ℕ) : k ∈ B ↔ 0 < k ∧ ∃ v : Fin 3 → ℕ, MvPolynomial.eval (fun i => (v i : ℤ)) Q = (k : ℤ) := by
  rw [B_iff]
  refine and_congr_right fun hk => ?_
  constructor
  · intro h
    obtain ⟨x, t, ht⟩ := exists_dvd_of_primes (4 * k + 1) (by omega) h
    refine ⟨![k, x, t], ?_⟩
    rw [eval_Q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have : ((x : ℤ) ^ 2 + 1 - (t : ℤ) * (4 * (k : ℤ) + 1)) = 0 := by
      have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((4 * k + 1) * t : ℕ) := by rw [ht]
      push_cast at this
      linarith
    rw [this]
    ring
  · rintro ⟨v, hv⟩ p hp hd
    rw [eval_Q] at hv
    set z : ℤ := (v 1 : ℤ) ^ 2 + 1 - (v 2 : ℤ) * (4 * (v 0 : ℤ) + 1) with hz
    have hz0 : z = 0 := by
      by_contra hne
      have h1 : 1 ≤ z ^ 2 := by
        have : 0 < z ^ 2 := by positivity
        omega
      have h2 : (v 0 : ℤ) * (1 - z ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : (0 : ℤ) < k := by exact_mod_cast hk
      linarith
    rw [hz0] at hv
    have hv0 : v 0 = k := by
      have : (v 0 : ℤ) = k := by linarith
      exact_mod_cast this
    have hdiv : 4 * k + 1 ∣ v 1 ^ 2 + 1 := by
      refine ⟨v 2, ?_⟩
      have : ((v 1 ^ 2 + 1 : ℕ) : ℤ) = ((4 * k + 1) * v 2 : ℕ) := by
        push_cast
        rw [← hv0]
        linarith
      exact_mod_cast this
    have h3 := primes_of_dvd (4 * k + 1) (v 1) hdiv p hp hd
    have h2 := odd_of_dvd hd
    omega

theorem result : type_of% @OMA.S_mo_335422.main := ⟨⟨3, Q, poly⟩, B_iff⟩

end OMA.Helpers_mo_335422

theorem OMA.solution : type_of% @OMA.S_mo_335422.main := OMA.Helpers_mo_335422.result
