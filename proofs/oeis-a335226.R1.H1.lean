import OMAReductions.R_oeis_a335226_R1
import Mathlib

/-!
`G(45128) = 293` and `G(90256) = 588`.

`G n` is rewritten as `Nat.count` of the defining predicate, which is evaluated by a boolean
counter (trial division for primality). The kernel checks the counter in blocks of 500 against a
table of cumulative counts.
-/

namespace A335226Member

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

private theorem G_eq (n : ℕ) : OMA.S_oeis_a335226.G n = Nat.count (P n) (n + 1) := by
  rw [Nat.count_eq_card_filter_range]
  unfold OMA.S_oeis_a335226.G
  congr 1

private def cumA : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 15
  | 3 => 22
  | 4 => 26
  | 5 => 32
  | 6 => 43
  | 7 => 52
  | 8 => 60
  | 9 => 67
  | 10 => 73
  | 11 => 78
  | 12 => 81
  | 13 => 89
  | 14 => 94
  | 15 => 97
  | 16 => 108
  | 17 => 114
  | 18 => 120
  | 19 => 126
  | 20 => 136
  | 21 => 142
  | 22 => 149
  | 23 => 158
  | 24 => 165
  | 25 => 173
  | 26 => 178
  | 27 => 184
  | 28 => 187
  | 29 => 192
  | 30 => 198
  | 31 => 201
  | 32 => 213
  | 33 => 219
  | 34 => 224
  | 35 => 234
  | 36 => 238
  | 37 => 247
  | 38 => 251
  | 39 => 258
  | 40 => 264
  | 41 => 272
  | 42 => 278
  | 43 => 285
  | 44 => 292
  | 45 => 293
  | 46 => 293
  | 47 => 293
  | 48 => 293
  | 49 => 293
  | 50 => 293
  | 51 => 293
  | 52 => 293
  | 53 => 293
  | 54 => 293
  | 55 => 293
  | 56 => 293
  | 57 => 293
  | 58 => 293
  | 59 => 293
  | 60 => 293
  | 61 => 293
  | 62 => 293
  | 63 => 293
  | 64 => 293
  | 65 => 293
  | 66 => 293
  | 67 => 293
  | 68 => 293
  | 69 => 293
  | 70 => 293
  | 71 => 293
  | 72 => 293
  | 73 => 293
  | 74 => 293
  | 75 => 293
  | 76 => 293
  | 77 => 293
  | 78 => 293
  | 79 => 293
  | 80 => 293
  | 81 => 293
  | 82 => 293
  | 83 => 293
  | 84 => 293
  | 85 => 293
  | 86 => 293
  | 87 => 293
  | 88 => 293
  | 89 => 293
  | 90 => 293
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedA (b : Fin 90) :
    cumA b.val + cnt 45128 (500 * b.val) 500 = cumA (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailA : cnt 45128 45000 129 = 0 := by decide +kernel

private theorem valueA : OMA.S_oeis_a335226.G 45128 = 293 := by
  rw [G_eq, show 45128 + 1 = 500 * 90 + 129 by norm_num, cnt_spec,
    blocks 45128 cumA rfl 90 (fun b hb => checkedA ⟨b, hb⟩), tailA]
  rfl

private def cumB : ℕ → ℕ
  | 0 => 0
  | 1 => 16
  | 2 => 28
  | 3 => 35
  | 4 => 42
  | 5 => 48
  | 6 => 55
  | 7 => 58
  | 8 => 63
  | 9 => 70
  | 10 => 78
  | 11 => 85
  | 12 => 92
  | 13 => 100
  | 14 => 108
  | 15 => 115
  | 16 => 123
  | 17 => 129
  | 18 => 134
  | 19 => 145
  | 20 => 152
  | 21 => 161
  | 22 => 167
  | 23 => 175
  | 24 => 183
  | 25 => 188
  | 26 => 193
  | 27 => 201
  | 28 => 209
  | 29 => 214
  | 30 => 223
  | 31 => 231
  | 32 => 239
  | 33 => 244
  | 34 => 252
  | 35 => 256
  | 36 => 260
  | 37 => 264
  | 38 => 270
  | 39 => 276
  | 40 => 277
  | 41 => 284
  | 42 => 290
  | 43 => 297
  | 44 => 305
  | 45 => 309
  | 46 => 314
  | 47 => 323
  | 48 => 333
  | 49 => 338
  | 50 => 343
  | 51 => 349
  | 52 => 354
  | 53 => 361
  | 54 => 371
  | 55 => 378
  | 56 => 385
  | 57 => 389
  | 58 => 394
  | 59 => 400
  | 60 => 406
  | 61 => 408
  | 62 => 417
  | 63 => 424
  | 64 => 426
  | 65 => 433
  | 66 => 440
  | 67 => 449
  | 68 => 455
  | 69 => 464
  | 70 => 470
  | 71 => 475
  | 72 => 483
  | 73 => 488
  | 74 => 493
  | 75 => 497
  | 76 => 503
  | 77 => 508
  | 78 => 514
  | 79 => 517
  | 80 => 521
  | 81 => 526
  | 82 => 533
  | 83 => 538
  | 84 => 547
  | 85 => 553
  | 86 => 558
  | 87 => 566
  | 88 => 569
  | 89 => 573
  | 90 => 586
  | 91 => 588
  | 92 => 588
  | 93 => 588
  | 94 => 588
  | 95 => 588
  | 96 => 588
  | 97 => 588
  | 98 => 588
  | 99 => 588
  | 100 => 588
  | 101 => 588
  | 102 => 588
  | 103 => 588
  | 104 => 588
  | 105 => 588
  | 106 => 588
  | 107 => 588
  | 108 => 588
  | 109 => 588
  | 110 => 588
  | 111 => 588
  | 112 => 588
  | 113 => 588
  | 114 => 588
  | 115 => 588
  | 116 => 588
  | 117 => 588
  | 118 => 588
  | 119 => 588
  | 120 => 588
  | 121 => 588
  | 122 => 588
  | 123 => 588
  | 124 => 588
  | 125 => 588
  | 126 => 588
  | 127 => 588
  | 128 => 588
  | 129 => 588
  | 130 => 588
  | 131 => 588
  | 132 => 588
  | 133 => 588
  | 134 => 588
  | 135 => 588
  | 136 => 588
  | 137 => 588
  | 138 => 588
  | 139 => 588
  | 140 => 588
  | 141 => 588
  | 142 => 588
  | 143 => 588
  | 144 => 588
  | 145 => 588
  | 146 => 588
  | 147 => 588
  | 148 => 588
  | 149 => 588
  | 150 => 588
  | 151 => 588
  | 152 => 588
  | 153 => 588
  | 154 => 588
  | 155 => 588
  | 156 => 588
  | 157 => 588
  | 158 => 588
  | 159 => 588
  | 160 => 588
  | 161 => 588
  | 162 => 588
  | 163 => 588
  | 164 => 588
  | 165 => 588
  | 166 => 588
  | 167 => 588
  | 168 => 588
  | 169 => 588
  | 170 => 588
  | 171 => 588
  | 172 => 588
  | 173 => 588
  | 174 => 588
  | 175 => 588
  | 176 => 588
  | 177 => 588
  | 178 => 588
  | 179 => 588
  | 180 => 588
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedB (b : Fin 180) :
    cumB b.val + cnt 90256 (500 * b.val) 500 = cumB (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailB : cnt 90256 90000 257 = 0 := by decide +kernel

private theorem valueB : OMA.S_oeis_a335226.G 90256 = 588 := by
  rw [G_eq, show 90256 + 1 = 500 * 180 + 257 by norm_num, cnt_spec,
    blocks 90256 cumB rfl 180 (fun b hb => checkedB ⟨b, hb⟩), tailB]
  rfl

end A335226Member

open A335226Member in
theorem OMA.solution : OMA.R_oeis_a335226_R1.H1 := by
  change 1 ≤ 22564 ∧ 2 * OMA.S_oeis_a335226.G (2 * 22564) < OMA.S_oeis_a335226.G (4 * 22564)
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * 22564 = 45128 by norm_num, show 4 * 22564 = 90256 by norm_num, valueA, valueB]
  norm_num
