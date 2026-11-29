import OMAStatements.S_oeis_a238475
import Mathlib

/-!
Proof of the claim in OEIS A238475.

For odd `m`, write `3m+1 = 2^(2n) * o`. The pattern `ud^(2n)` is followed exactly when
`2^(2n)` divides `3m+1`, and then the end number is `o`; it is odd exactly when `o` is
odd. Since `4^n ≡ 1 (mod 3)` and `3m+1 ≡ 1 (mod 3)`, an odd `o` is `≡ 1 (mod 6)`, so
`o = 6k - 5` with `k ≥ 1`, and `m = (4^n (6k-5) - 1)/3 = Me n k`. Conversely
`3 Me n k + 1 = 4^n (6k-5)`.
-/

namespace OMA.A238475Proof

open OMA.S_oeis_a238475

theorem c_odd {m : ℕ} (h : m % 2 = 1) : collatz m = 3 * m + 1 := by
  unfold collatz; rw [if_neg (by omega)]

theorem c_even {m : ℕ} (h : m % 2 = 0) : collatz m = m / 2 := by
  unfold collatz; rw [if_pos h]

/-- If `3m+1 = 2^N * o` with `m` odd, the next `N` steps halve. -/
theorem back {m N o : ℕ} (hm : m % 2 = 1) (h : 3 * m + 1 = 2 ^ N * o) :
    ∀ j, j ≤ N → collatz^[j + 1] m = 2 ^ (N - j) * o := by
  intro j
  induction j with
  | zero => intro _; simp [c_odd hm, h]
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have e : N - j = (N - (j + 1)) + 1 := by omega
    rw [e, pow_succ, c_even (by rw [Nat.mul_mod]; simp [Nat.mul_mod_left])]
    rw [show 2 ^ (N - (j + 1)) * 2 * o = 2 * (2 ^ (N - (j + 1)) * o) by ring]
    simp

/-- If the iterates `1..N` are even, they are the successive halvings of `3m+1`. -/
theorem fwd {m N : ℕ} (hm : m % 2 = 1)
    (he : ∀ j ∈ Finset.Icc 1 N, collatz^[j] m % 2 = 0) :
    ∀ j, j ≤ N → 2 ^ j ∣ 3 * m + 1 ∧ collatz^[j + 1] m = (3 * m + 1) / 2 ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [c_odd hm]
  | succ j ih =>
    intro hj
    obtain ⟨hd, hx⟩ := ih (by omega)
    have hev := he (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)
    rw [hx] at hev
    obtain ⟨y, hy⟩ := hd
    rw [hy, Nat.mul_div_cancel_left _ (by positivity)] at hev hx
    refine ⟨⟨y / 2, ?_⟩, ?_⟩
    · rw [hy, pow_succ]; rw [mul_assoc]; congr 1; omega
    · rw [Function.iterate_succ_apply', hx, c_even hev, hy, pow_succ,
        Nat.mul_div_mul_left _ _ (by positivity)]

theorem pmod (n : ℕ) : 2 ^ (2 * n) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

/-- Shape of `Me`: with `2^(2n) = 3t+1`, `Me n k = 2(3t+1)k - (5t+2)`. -/
theorem me_eq (n k : ℕ) : Me n k = 2 * ((2 ^ (2 * n) : ℕ) : ℤ) * k - (5 * ((2 ^ (2 * n) / 3 : ℕ) : ℤ) + 2) := by
  have hp := pmod n
  have hP : 2 ^ (2 * n) = 3 * (2 ^ (2 * n) / 3) + 1 := by omega
  unfold Me
  set t := 2 ^ (2 * n) / 3
  have h1 : ((2 : ℤ) ^ (2 * n)) = 3 * (t : ℤ) + 1 := by exact_mod_cast hP
  rw [pow_succ, h1]
  push_cast [hP]
  have : (5 * (3 * (t : ℤ) + 1) + 1) / 3 = 5 * t + 2 := by omega
  rw [this]; ring

/-- `3 Me n k + 1 = 4^n (6k-5)` for `k ≥ 1`, as natural numbers. -/
theorem me_rel {n k m : ℕ} (hk : 1 ≤ k) (hm : (m : ℤ) = Me n k) :
    3 * m + 1 = 2 ^ (2 * n) * (6 * k - 5) := by
  have hp := pmod n
  have hP : 2 ^ (2 * n) = 3 * (2 ^ (2 * n) / 3) + 1 := by omega
  rw [me_eq] at hm
  set t := 2 ^ (2 * n) / 3
  have h1 : ((2 ^ (2 * n) : ℕ) : ℤ) = 3 * (t : ℤ) + 1 := by exact_mod_cast hP
  rw [h1] at hm
  have h1' : (2 : ℤ) ^ (2 * n) = 3 * (t : ℤ) + 1 := by exact_mod_cast hP
  zify [show 5 ≤ 6 * k by omega]
  rw [h1', hm]; ring

end OMA.A238475Proof

open OMA.S_oeis_a238475 OMA.A238475Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a238475.main := by
  intro n hn
  have hp := pmod n
  have hPe : 2 ^ (2 * n) % 2 = 0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (n' + 1) = (2 * n' + 1) + 1 by ring, pow_succ, Nat.mul_mod_left]
  -- converse direction: Me n k follows the pattern and ends at 6k-5
  have conv : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, (m : ℤ) = Me n k →
      Follows n m ∧ collatz^[2 * n + 1] m = 6 * k - 5 := by
    intro k hk m hm
    have hr := me_rel hk hm
    have hodd : m % 2 = 1 := by
      have : (3 * m + 1) % 2 = 0 := by rw [hr, Nat.mul_mod, hPe]; simp
      omega
    have hb := back hodd hr
    refine ⟨⟨hodd, ?_, ?_⟩, ?_⟩
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have := hb (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      rw [this, show 2 * n - (j - 1) = (2 * n - j) + 1 by omega, pow_succ]
      rw [Nat.mul_mod]; simp [Nat.mul_mod_left]
    · rw [hb (2 * n) le_rfl]; simp; omega
    · rw [hb (2 * n) le_rfl]; simp
  refine ⟨?_, ?_⟩
  · intro m _
    constructor
    · rintro ⟨hodd, he, hend⟩
      obtain ⟨⟨o, ho⟩, hx⟩ := fwd hodd he (2 * n) le_rfl
      rw [ho, Nat.mul_div_cancel_left _ (by positivity)] at hx
      rw [hx] at hend
      have h3 : o % 3 = 1 := by
        have : (3 * m + 1) % 3 = 1 := by omega
        rw [ho, Nat.mul_mod, hp] at this; simpa using this
      refine ⟨(o + 5) / 6, by omega, ?_⟩
      rw [me_eq]
      have hP : 2 ^ (2 * n) = 3 * (2 ^ (2 * n) / 3) + 1 := by omega
      set t := 2 ^ (2 * n) / 3
      have h1 : ((2 ^ (2 * n) : ℕ) : ℤ) = 3 * (t : ℤ) + 1 := by exact_mod_cast hP
      have hk : (((o + 5) / 6 : ℕ) : ℤ) * 6 = o + 5 := by
        have : (o + 5) / 6 * 6 = o + 5 := by omega
        exact_mod_cast this
      have hz : (3 * m + 1 : ℤ) = (3 * t + 1) * o := by
        rw [← h1]; exact_mod_cast ho
      rw [h1]
      have : 3 * ((m : ℤ) - (2 * (3 * (t : ℤ) + 1) * (((o + 5) / 6 : ℕ) : ℤ) - (5 * t + 2))) = 0 := by
        linear_combination hz - (3 * (t : ℤ) + 1) * hk
      omega
    · rintro ⟨k, hk, hm⟩
      exact (conv k hk m hm).1
  · intro k hk m hm
    rw [(conv k hk m hm).2]
    push_cast [show 5 ≤ 6 * k by omega]
    ring
