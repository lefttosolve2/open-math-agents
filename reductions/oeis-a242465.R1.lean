import OMAStatements.S_oeis_a242465

/-!
# Dyadic exponent density suffices for Knuth's one-4 conjecture

The two hypotheses ask only for reachable powers of two. Their exponents,
divided by powers of two, must hit every interval in the lower and upper
halves of `[1, 2)`, with arbitrarily large scaling powers. Witnesses are
finite words in natural square root and factorial, evaluated from 4.

For a target `n ≥ 2`, scale the interval from `log₂ n` to `log₂ (n + 1)`
so that its left endpoint lies in `[1, 2)`, and truncate to the appropriate
half. The two integer power bounds then put the reachable power of two in
the interval that yields `n` after iterated square roots and one floor.

Credit: @para1lel
-/

namespace OMA.R_oeis_a242465_R1

open OMA.S_oeis_a242465

private theorem word_reachable (ops : List Bool) {m : ℕ} (hm : Reachable (m : ℝ)) :
    Reachable ((ops.foldl (fun (u : ℕ) op => if op then u.factorial else u.sqrt) m : ℕ) : ℝ) := by
  induction ops generalizing m with
  | nil => exact hm
  | cons op ops ih =>
    rw [List.foldl_cons]
    apply ih
    cases op
    · simpa using hm.sqrt.floor
    · exact hm.factorial

private theorem reachable_of_power_interval {n j : ℕ} {x : ℝ} (hx : Reachable x)
    (hl : (n : ℝ) ^ (2 ^ j : ℕ) ≤ x) (hu : x < ((n : ℝ) + 1) ^ (2 ^ j : ℕ)) :
    Reachable (n : ℝ) := by
  induction j generalizing x with
  | zero =>
    have hf : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
      ⟨by simpa using hl, by simpa using hu⟩
    simpa [hf] using hx.floor
  | succ j ih =>
    have hx₀ : 0 ≤ x := (by positivity : 0 ≤ (n : ℝ) ^ (2 ^ (j + 1) : ℕ)).trans hl
    apply ih hx.sqrt
    · rw [Real.le_sqrt (by positivity) hx₀]
      simpa only [pow_succ (2 : ℕ) j, pow_mul] using hl
    · rw [Real.sqrt_lt hx₀ (by positivity)]
      simpa only [pow_succ (2 : ℕ) j, pow_mul] using hu

private theorem dyadic_bounds {y : ℝ} (hy : 1 ≤ y) :
    ∃ d : ℕ, (2 : ℝ) ^ d ≤ y ∧ y < (2 : ℝ) ^ (d + 1) := by
  let m := ⌊y⌋₊
  have hm : m ≠ 0 := by
    have : 1 ≤ m := (Nat.one_le_floor_iff y).mpr hy
    omega
  refine ⟨Nat.log 2 m, ?_, ?_⟩
  · have h : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm
    exact h.trans (Nat.floor_le (by linarith))
  · have h : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have h' := (Nat.floor_lt (by linarith : 0 ≤ y)).mp h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h'

/-- Normalized exponents in the lower half of the dyadic interval. -/
def H1 : Prop := ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 3 / 2 → ∀ d : ℕ,
  ∃ k e : ℕ, d ≤ k ∧ a * (2 : ℝ) ^ k ≤ e ∧ (e : ℝ) < b * (2 : ℝ) ^ k ∧
    ∃ ops : List Bool,
      ops.foldl (fun (m : ℕ) op => if op then m.factorial else m.sqrt) 4 = 2 ^ e

/-- Normalized exponents in the upper half of the dyadic interval. -/
def H2 : Prop := ∀ a b : ℝ, 3 / 2 ≤ a → a < b → b ≤ 2 → ∀ d : ℕ,
  ∃ k e : ℕ, d ≤ k ∧ a * (2 : ℝ) ^ k ≤ e ∧ (e : ℝ) < b * (2 : ℝ) ^ k ∧
    ∃ ops : List Bool,
      ops.foldl (fun (m : ℕ) op => if op then m.factorial else m.sqrt) 4 = 2 ^ e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242465.main := by
  intro h1 h2 n hn
  by_cases hn₁ : n = 1
  · subst n
    have h : Reachable (Nat.sqrt (Nat.sqrt 4) : ℝ) := by
      exact word_reachable [false, false] (m := 4) (by simpa using Reachable.four)
    norm_num at h ⊢
    exact h
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y := Real.log (n : ℝ) / Real.log 2
  let z := Real.log ((n : ℝ) + 1) / Real.log 2
  have hy : 1 ≤ y := (le_div_iff₀ hlog₂).mpr
    (by simpa using (Real.log_le_log_iff (by norm_num) (by linarith)).mpr hn₂)
  have hyz : y < z := (div_lt_div_iff_of_pos_right hlog₂).mpr
    (Real.log_lt_log (by linarith) (by linarith))
  obtain ⟨d, hd₁, hd₂⟩ := dyadic_bounds hy
  let a := y / (2 : ℝ) ^ d
  let b := z / (2 : ℝ) ^ d
  have hd : 0 < (2 : ℝ) ^ d := by positivity
  have ha : 1 ≤ a := (le_div_iff₀ hd).mpr (by simpa using hd₁)
  have hab : a < b := (div_lt_div_iff_of_pos_right hd).mpr hyz
  have ha₂ : a < 2 := (div_lt_iff₀ hd).mpr (by simpa [pow_succ, mul_comm] using hd₂)
  have hex : ∃ k e : ℕ, d ≤ k ∧ a * (2 : ℝ) ^ k ≤ e ∧ (e : ℝ) < b * (2 : ℝ) ^ k ∧
      Reachable ((2 : ℝ) ^ e) := by
    have finish : ∀ {c : ℝ}, c ≤ b →
        (∃ k e : ℕ, d ≤ k ∧ a * (2 : ℝ) ^ k ≤ e ∧ (e : ℝ) < c * (2 : ℝ) ^ k ∧
          ∃ ops : List Bool,
            ops.foldl (fun (m : ℕ) op => if op then m.factorial else m.sqrt) 4 = 2 ^ e) →
        ∃ k e : ℕ, d ≤ k ∧ a * (2 : ℝ) ^ k ≤ e ∧ (e : ℝ) < b * (2 : ℝ) ^ k ∧
          Reachable ((2 : ℝ) ^ e) := by
      rintro c hcb ⟨k, e, hk, hlo, hhi, ops, hops⟩
      refine ⟨k, e, hk, hlo, hhi.trans_le (mul_le_mul_of_nonneg_right hcb (by positivity)), ?_⟩
      have hw := word_reachable ops (m := 4) (by simpa using Reachable.four)
      simpa [hops] using hw
    by_cases h : a < 3 / 2
    · exact finish (min_le_left b _) (h1 a (min b _) ha (lt_min hab h) (min_le_right b _) d)
    · exact finish (min_le_left b _) (h2 a (min b _) (le_of_not_gt h)
        (lt_min hab ha₂) (min_le_right b _) d)
  obtain ⟨k, e, hdk, he₁, he₂, hr⟩ := hex
  have hs {v : ℝ} : v / (2 : ℝ) ^ d * (2 : ℝ) ^ k = v * (2 : ℝ) ^ (k - d) := by
    calc
      _ = v / (2 : ℝ) ^ d * (2 : ℝ) ^ (d + (k - d)) := by rw [Nat.add_sub_of_le hdk]
      _ = _ := by rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  change y / (2 : ℝ) ^ d * (2 : ℝ) ^ k ≤ e at he₁
  change (e : ℝ) < z / (2 : ℝ) ^ d * (2 : ℝ) ^ k at he₂
  rw [hs] at he₁ he₂
  refine reachable_of_power_interval (j := k - d) hr ?_ ?_
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    apply (div_le_iff₀ hlog₂).mp
    simpa only [y, div_mul_eq_mul_div₀, mul_comm (Real.log (n : ℝ))] using he₁
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    apply (lt_div_iff₀ hlog₂).mp
    simpa only [z, div_mul_eq_mul_div₀, mul_comm (Real.log ((n : ℝ) + 1))] using he₂

end OMA.R_oeis_a242465_R1
