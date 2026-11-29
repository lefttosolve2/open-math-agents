import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import OMAStatements.S_oeis_a237275

-- Credit: @selius-lab

open OMA.S_oeis_a237275

namespace A237275

/-- Multiplier depending on `n % 4`: the least positive `m` with `2 ^ n * m ≡ 2 [MOD 10]`. -/
def m0 (n : ℕ) : ℕ :=
  if n % 4 = 1 then 1 else if n % 4 = 2 then 3 else if n % 4 = 3 then 4 else 2

/-- Candidate for the least element: `c n = 2 ^ n * m0 n ≤ 2 ^ (n + 2)`. -/
def c (n : ℕ) : ℕ := 2 ^ n * m0 n

lemma m0_bounds (n : ℕ) : 1 ≤ m0 n ∧ m0 n ≤ 4 := by
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold m0
  split_ifs <;> omega

lemma mul16_mod10 {x : ℕ} (hx : x % 10 = 2) : (16 * x) % 10 = 2 := by
  have h : (16 * x) % 10 = (16 % 10 * (x % 10)) % 10 := Nat.mul_mod 16 x 10
  rw [hx] at h
  exact h

/-- The candidate ends in the digit `2`. Proved by induction with step `4`:
multiplying by `16` preserves the last digit `2`, and `m0` has period `4`. -/
lemma c_mod10 (n : ℕ) : c n % 10 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n < 4 ∨ 4 ≤ n) with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hm0 : m0 (m + 4) = m0 m := by
        have hmod : (m + 4) % 4 = m % 4 := by omega
        unfold m0
        rw [hmod]
      have hcalc : c (m + 4) = 16 * (2 ^ m * m0 m) := by
        unfold c
        rw [hm0, pow_add]
        ring
      rw [hcalc]
      exact mul16_mod10 (ih m (by omega))

lemma three_pow_ge (n : ℕ) (hn : 4 ≤ n) : 2 ^ (n + 2) ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]; ring
    have h2 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    rw [h1, h2]
    calc 2 * 2 ^ (k + 2) ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 ih
    _ ≤ 3 * 3 ^ k := by omega

/-- The candidate belongs to the set. -/
lemma c_mem (n : ℕ) :
    c n ∈ {k : ℕ | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k} := by
  refine ⟨?_, ?_, ?_⟩
  · unfold c
    exact Nat.mul_pos (pow_pos (by norm_num) n) (m0_bounds n).1
  · have h := c_mod10 n
    omega
  · rw [c_mod10 n]
    exact dvd_mul_right _ _

/-- The candidate is a lower bound for the set. -/
lemma c_le (n : ℕ) {k : ℕ}
    (hk : k ∈ {k : ℕ | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k}) : c n ≤ k := by
  obtain ⟨hk0, hk1, hkdvd⟩ := hk
  have hkge : k % 10 ≤ k := by
    have h := Nat.div_add_mod k 10
    omega
  rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn1
  · have hc0 : c 0 = 2 := by decide
    omega
  rcases (by omega : k % 10 = 2 ∨ 3 ≤ k % 10) with hk10 | hd3
  · -- Last digit `2`: write `k = 2 ^ n * t`; comparing mod `5` gives `t ≡ m0 n [MOD 5]`,
    -- hence `t ≥ m0 n` and `k ≥ c n`.
    rw [hk10] at hkdvd
    obtain ⟨t, ht⟩ := hkdvd
    have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by
      rw [h] at ht
      simp at ht
      omega)
    have hk5 : k ≡ 2 [MOD 5] := by
      have h := Nat.mod_mod_of_dvd k (show 5 ∣ 10 by norm_num)
      rw [hk10] at h
      exact h.symm
    have hc5 : c n ≡ 2 [MOD 5] := by
      have h := Nat.mod_mod_of_dvd (c n) (show 5 ∣ 10 by norm_num)
      rw [c_mod10 n] at h
      exact h.symm
    have hcomb : 2 ^ n * t ≡ 2 ^ n * m0 n [MOD 5] := by
      rw [ht] at hk5
      have e2 : 2 ^ n * m0 n ≡ 2 [MOD 5] := hc5
      exact hk5.trans e2.symm
    have hcop : Nat.gcd 5 (2 ^ n) = 1 := (by decide : Nat.Coprime 5 2).pow_right n
    have htm : t ≡ m0 n [MOD 5] := Nat.ModEq.cancel_left_of_coprime hcop hcomb
    have ht5 : t % 5 = m0 n := by
      have h1 : t % 5 = m0 n % 5 := htm
      have h2 : m0 n % 5 = m0 n := Nat.mod_eq_of_lt (by have := (m0_bounds n).2; omega)
      rw [h1, h2]
    have htge : m0 n ≤ t := by
      have h := Nat.div_add_mod t 5
      omega
    calc c n = 2 ^ n * m0 n := rfl
    _ ≤ 2 ^ n * t := Nat.mul_le_mul_left _ htge
    _ = k := ht.symm
  · rcases (by omega : n ≤ 3 ∨ 4 ≤ n) with hn3 | hn4
    · -- Small `n`: finite check.
      interval_cases n
      · have hc1 : c 1 = 2 := by decide
        omega
      · by_contra hlt
        push Not at hlt
        have hc2 : c 2 = 12 := by decide
        rw [hc2] at hlt
        interval_cases k <;> revert hkdvd hk1 <;> decide
      · by_contra hlt
        push Not at hlt
        have hc3 : c 3 = 32 := by decide
        rw [hc3] at hlt
        interval_cases k <;> revert hkdvd hk1 <;> decide
    · -- `n ≥ 4`: any `k` with last digit `d ≥ 3` satisfies `k ≥ d ^ n ≥ 3 ^ n ≥ 2 ^ (n+2) ≥ c n`.
      have h2 : (k % 10) ^ n ≤ k := Nat.le_of_dvd hk0 hkdvd
      have h3 : 3 ^ n ≤ (k % 10) ^ n := Nat.pow_le_pow_left hd3 n
      have h4 : 2 ^ (n + 2) ≤ 3 ^ n := three_pow_ge n hn4
      have h5 : c n ≤ 2 ^ (n + 2) := by
        unfold c
        calc 2 ^ n * m0 n ≤ 2 ^ n * 4 := Nat.mul_le_mul_left _ (m0_bounds n).2
        _ = 2 ^ (n + 2) := by simp [pow_add]
      omega

/-- The candidate is the least element of the set, so it equals `a n`. -/
lemma isLeast_c (n : ℕ) :
    IsLeast {k : ℕ | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k} (c n) :=
  ⟨c_mem n, fun _k hk => c_le n hk⟩

theorem main_proof : ∀ n : ℕ, a n % 10 = 2 := by
  intro n
  have h : a n = c n := (isLeast_c n).csInf_eq
  rw [h]
  exact c_mod10 n

end A237275

theorem OMA.solution : type_of% @OMA.S_oeis_a237275.main := A237275.main_proof
