import OMAStatements.S_oeis_a390468
import Mathlib

/-!
Proof of both conjectures of OEIS A390468.

* With S(n) = sum_{m<n} 3^wt(m), S(2n) = 4 S(n) since wt(2q) = wt(q) and
  wt(2q+1) = wt(q) + 1; hence S(2^k) = 4^k.
* 3 * A147562(n) + 1 = 4 S(n) for n >= 1, so 3 * A147562(2^k) + 1 = 4^(k+1).
* The toothpick recurrence at n = 2^k (k >= 1) gives A139250(2^k) = (2*4^k + 1)/3.
  Together: A147562(2^k) + A139250(2^k) = 2*4^k, i.e. a(2^k) = 4^k.
* A323650(2m) = 3 * A147562(m), so 1 + A323650(2^k) = 1 + (4^k - 1) = 4^k for k >= 1.
-/

namespace OMA.A390468Proof

open OMA.S_oeis_a390468

def wt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem wt_bit (q b : ℕ) (hb : b < 2) : wt (b + 2 * q) = b + wt q := by
  unfold wt
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · interval_cases b <;> simp
  · rw [Nat.digits_add 2 (by norm_num) b q hb (Or.inr (by omega))]
    simp

def S (n : ℕ) : ℕ := ∑ m ∈ Finset.range n, 3 ^ wt m

theorem S_double (n : ℕ) : S (2 * n) = 4 * S n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    unfold S at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have h0 := wt_bit n 0 (by norm_num)
    have h1 := wt_bit n 1 (by norm_num)
    rw [show 0 + 2 * n = 2 * n by ring] at h0
    rw [show 1 + 2 * n = 2 * n + 1 by ring] at h1
    rw [h0, h1]
    simp only [zero_add]
    ring

theorem S_pow (k : ℕ) : S (2 ^ k) = 4 ^ k := by
  induction k with
  | zero => simp [S, wt]
  | succ k ih => rw [pow_succ, mul_comm, S_double, ih, pow_succ]; ring

theorem wt_pos (m : ℕ) (hm : m ≠ 0) : 1 ≤ wt m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have := wt_bit (m / 2) (m % 2) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_add_div] at this
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h] at this
      have := ih (m / 2) (by omega) (by omega)
      omega
    · omega

theorem uw_S (n : ℕ) (hn : 1 ≤ n) : 3 * uw n + 1 = 4 * S n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [uw, L, S, wt]
    · have ih := ih hpos
      have hw := wt_pos n (by omega)
      unfold S at *
      rw [uw, Finset.sum_range_succ, L, if_neg (by omega)]
      have : 3 * 3 ^ (wt n - 1) = 3 ^ wt n := by
        rw [← pow_succ']; congr 1; omega
      change 3 * (uw n + 4 * 3 ^ (wt n - 1)) + 1 = _
      linarith [this]

theorem uw_pow (k : ℕ) : 3 * uw (2 ^ k) + 1 = 4 * 4 ^ k := by
  rw [uw_S _ (Nat.one_le_two_pow), S_pow]

theorem tp_pow (k : ℕ) : 3 * tp (2 ^ k) = 2 * 4 ^ k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [tp]; simp
  · rw [tp, if_neg (by have := Nat.one_lt_two_pow (show k ≠ 0 by omega); omega)]
    rw [Nat.log_pow (by norm_num), Nat.sub_self, zero_add]
    have h0 : tp 0 = 0 := by rw [tp]; simp
    have h1 : tp 1 = 1 := by rw [tp]; simp
    rw [h0, h1]
    have hdvd : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
      have : (2 : ℕ) ^ (2 * k + 1) + 1 = 2 * 4 ^ k + 1 := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [this]
      have : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [this] at hdvd ⊢
    have := Nat.div_mul_cancel hdvd
    omega

theorem fg_double (m : ℕ) : fg (2 * m) = 3 * uw m := by
  induction m with
  | zero => simp [fg, uw]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, fg, fg, ih, uw]
    have e1 : (2 * m + 1) % 2 = 1 := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    have e3 : (2 * m) % 2 = 0 := by omega
    have e4 : (2 * m) / 2 = m := by omega
    rw [e1, e2, e3, e4]
    ring

end OMA.A390468Proof

open OMA.A390468Proof OMA.S_oeis_a390468 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390468.main := by
  have key : ∀ k : ℕ, uw (2 ^ k) + tp (2 ^ k) = 2 * 4 ^ k := by
    intro k
    have := uw_pow k
    have := tp_pow k
    omega
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · unfold a
    have := congrArg (fun x : ℕ => (x : ℚ)) (key k)
    push_cast at this
    rw [this]; ring
  · unfold a
    have := congrArg (fun x : ℕ => (x : ℚ)) (key k)
    push_cast at this
    rw [this]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hf : fg (2 ^ (j + 1)) = 3 * uw (2 ^ j) := by
      rw [pow_succ, mul_comm, fg_double]
    have hu := uw_pow j
    have : fg (2 ^ (j + 1)) + 1 = 4 ^ (j + 1) := by rw [hf, pow_succ]; omega
    have := congrArg (fun x : ℕ => (x : ℚ)) this
    push_cast at this
    rw [← this]; ring
