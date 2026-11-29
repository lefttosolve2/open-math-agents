import OMAReductions.R_oeis_a335360_R1
import Mathlib

/-!
`G(706) = 19` and `G(1412) = 18`.

`G n` is rewritten as `Nat.count` of the defining predicate, which is evaluated by a boolean
counter (trial division for primality). The kernel checks the counter in blocks of 500 against a
table of cumulative counts.
-/

namespace A335360Member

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

private theorem G_eq (n : ℕ) : OMA.S_oeis_a335360.G n = Nat.count (P n) (n + 1) := by
  rw [Nat.count_eq_card_filter_range]
  unfold OMA.S_oeis_a335360.G
  congr 1

private def cumA : ℕ → ℕ
  | 0 => 0
  | 1 => 19
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedA (b : Fin 1) :
    cumA b.val + cnt 706 (500 * b.val) 500 = cumA (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailA : cnt 706 500 207 = 0 := by decide +kernel

private theorem valueA : OMA.S_oeis_a335360.G 706 = 19 := by
  rw [G_eq, show 706 + 1 = 500 * 1 + 207 by norm_num, cnt_spec,
    blocks 706 cumA rfl 1 (fun b hb => checkedA ⟨b, hb⟩), tailA]
  rfl

private def cumB : ℕ → ℕ
  | 0 => 0
  | 1 => 14
  | 2 => 18
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedB (b : Fin 2) :
    cumB b.val + cnt 1412 (500 * b.val) 500 = cumB (b.val + 1) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tailB : cnt 1412 1000 413 = 0 := by decide +kernel

private theorem valueB : OMA.S_oeis_a335360.G 1412 = 18 := by
  rw [G_eq, show 1412 + 1 = 500 * 2 + 413 by norm_num, cnt_spec,
    blocks 1412 cumB rfl 2 (fun b hb => checkedB ⟨b, hb⟩), tailB]
  rfl

end A335360Member

open A335360Member in
theorem OMA.solution : OMA.R_oeis_a335360_R1.H1 := by
  change 1 ≤ 353 ∧ OMA.S_oeis_a335360.G (4 * 353) < OMA.S_oeis_a335360.G (2 * 353)
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * 353 = 706 by norm_num, show 4 * 353 = 1412 by norm_num, valueA, valueB]
  norm_num
