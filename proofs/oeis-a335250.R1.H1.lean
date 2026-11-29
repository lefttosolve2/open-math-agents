import OMAReductions.R_oeis_a335250_R1
import Mathlib

/-!
`G(23498) = 174` and `G(46996) = 348`, so `2 * G(2 * 11749) = G(4 * 11749)`.

`G n` is rewritten as `Nat.count` of the defining predicate, which is evaluated by a boolean
counter (trial division for primality). The kernel checks the counter in blocks of 500 against a
table of cumulative counts.
-/

namespace A335250Member

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

/-- The predicate counted by `G n`. -/
private def P (n p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (n - p).Prime ∧ n - p ≠ 2 ∧ p ≤ n - p

private instance (n : ℕ) : DecidablePred (P n) := fun p => by unfold P; infer_instance

private def test (n p : ℕ) : Bool :=
  decide (p ≤ n - p) && decide (p ≠ 2) && decide (n - p ≠ 2) && sieve p && sieve (n - p)

private theorem test_spec (n p : ℕ) : test n p = true ↔ P n p := by
  simp only [test, P, Bool.and_eq_true, decide_eq_true_eq, sieve_spec]
  tauto

private def cnt (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if test n a then 1 else 0) + cnt n (a + 1) len

private theorem cnt_spec (n a len : ℕ) :
    Nat.count (P n) (a + len) = Nat.count (P n) a + cnt n a len := by
  induction len generalizing a with
  | zero => simp [cnt]
  | succ len ih =>
    rw [show a + (len + 1) = a + 1 + len by omega, ih, Nat.count_succ]
    by_cases h : P n a
    · have ht : test n a = true := (test_spec n a).2 h
      simp only [cnt, h, ht, if_true]; omega
    · have ht : test n a = false := by
        rw [Bool.eq_false_iff]; exact fun e => h ((test_spec n a).1 e)
      simp [cnt, h, ht]

private theorem blocks (n : ℕ) (cum : ℕ → ℕ) (h0 : cum 0 = 0) (B : ℕ)
    (h : ∀ b < B, cum b + cnt n (500 * b) 500 = cum (b + 1)) :
    Nat.count (P n) (500 * B) = cum B := by
  induction B with
  | zero => simp [h0]
  | succ B ih =>
    rw [show 500 * (B + 1) = 500 * B + 500 by omega, cnt_spec,
      ih (fun b hb => h b (by omega))]
    exact h B (by omega)

private theorem G_eq (n : ℕ) : OMA.S_oeis_a335250.G n = Nat.count (P n) (n + 1) := by
  rw [Nat.count_eq_card_filter_range]
  unfold OMA.S_oeis_a335250.G
  congr 1

private def cumA : ℕ → ℕ
  | 0 => 0
  | 1 => 9
  | 2 => 17
  | 3 => 24
  | 4 => 31
  | 5 => 42
  | 6 => 50
  | 7 => 56
  | 8 => 64
  | 9 => 73
  | 10 => 77
  | 11 => 85
  | 12 => 94
  | 13 => 103
  | 14 => 107
  | 15 => 111
  | 16 => 119
  | 17 => 128
  | 18 => 135
  | 19 => 144
  | 20 => 155
  | 21 => 159
  | 22 => 165
  | 23 => 171
  | 24 => 174
  | 25 => 174
  | 26 => 174
  | 27 => 174
  | 28 => 174
  | 29 => 174
  | 30 => 174
  | 31 => 174
  | 32 => 174
  | 33 => 174
  | 34 => 174
  | 35 => 174
  | 36 => 174
  | 37 => 174
  | 38 => 174
  | 39 => 174
  | 40 => 174
  | 41 => 174
  | 42 => 174
  | 43 => 174
  | 44 => 174
  | 45 => 174
  | 46 => 174
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedA (b : Fin 46) :
    cumA b.val + cnt 23498 (500 * b.val) 500 = cumA (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailA : cnt 23498 23000 499 = 0 := by decide +kernel

private theorem valueA : OMA.S_oeis_a335250.G 23498 = 174 := by
  rw [G_eq, show 23498 + 1 = 500 * 46 + 499 by norm_num, cnt_spec,
    blocks 23498 cumA rfl 46 (fun b hb => checkedA ⟨b, hb⟩), tailA]
  rfl

private def cumB : ℕ → ℕ
  | 0 => 0
  | 1 => 11
  | 2 => 18
  | 3 => 31
  | 4 => 38
  | 5 => 52
  | 6 => 60
  | 7 => 66
  | 8 => 72
  | 9 => 80
  | 10 => 88
  | 11 => 100
  | 12 => 106
  | 13 => 114
  | 14 => 124
  | 15 => 131
  | 16 => 139
  | 17 => 145
  | 18 => 153
  | 19 => 157
  | 20 => 163
  | 21 => 171
  | 22 => 178
  | 23 => 187
  | 24 => 195
  | 25 => 204
  | 26 => 209
  | 27 => 215
  | 28 => 224
  | 29 => 233
  | 30 => 244
  | 31 => 250
  | 32 => 255
  | 33 => 262
  | 34 => 270
  | 35 => 276
  | 36 => 283
  | 37 => 285
  | 38 => 291
  | 39 => 297
  | 40 => 304
  | 41 => 313
  | 42 => 319
  | 43 => 325
  | 44 => 329
  | 45 => 334
  | 46 => 339
  | 47 => 348
  | 48 => 348
  | 49 => 348
  | 50 => 348
  | 51 => 348
  | 52 => 348
  | 53 => 348
  | 54 => 348
  | 55 => 348
  | 56 => 348
  | 57 => 348
  | 58 => 348
  | 59 => 348
  | 60 => 348
  | 61 => 348
  | 62 => 348
  | 63 => 348
  | 64 => 348
  | 65 => 348
  | 66 => 348
  | 67 => 348
  | 68 => 348
  | 69 => 348
  | 70 => 348
  | 71 => 348
  | 72 => 348
  | 73 => 348
  | 74 => 348
  | 75 => 348
  | 76 => 348
  | 77 => 348
  | 78 => 348
  | 79 => 348
  | 80 => 348
  | 81 => 348
  | 82 => 348
  | 83 => 348
  | 84 => 348
  | 85 => 348
  | 86 => 348
  | 87 => 348
  | 88 => 348
  | 89 => 348
  | 90 => 348
  | 91 => 348
  | 92 => 348
  | 93 => 348
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedB (b : Fin 93) :
    cumB b.val + cnt 46996 (500 * b.val) 500 = cumB (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailB : cnt 46996 46500 497 = 0 := by decide +kernel

private theorem valueB : OMA.S_oeis_a335250.G 46996 = 348 := by
  rw [G_eq, show 46996 + 1 = 500 * 93 + 497 by norm_num, cnt_spec,
    blocks 46996 cumB rfl 93 (fun b hb => checkedB ⟨b, hb⟩), tailB]
  rfl

end A335250Member

open A335250Member in
theorem OMA.solution : OMA.R_oeis_a335250_R1.H1 := by
  change 1 ≤ 11749 ∧ 2 * OMA.S_oeis_a335250.G (2 * 11749) = OMA.S_oeis_a335250.G (4 * 11749)
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * 11749 = 23498 by norm_num, show 4 * 11749 = 46996 by norm_num, valueA, valueB]
