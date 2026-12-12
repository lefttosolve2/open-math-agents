import OMAStatements.S_mo_281249
import Mathlib

/-!
An additive map into nonnegative sequences is monotone. With `a n = 4 ^ n` and
`b = Pi.single N (4 ^ N) ≤ a`, we get `E a 0 ≥ E b 0 = trace b = 2 ^ N / 2`, which is
unbounded in `N`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, -, hb⟩
  have mono : ∀ a b : ℕ → NNReal, b ≤ a → E b 0 ≤ E a 0 := by
    intro a b h
    have hab : b + (a - b) = a := by
      funext n
      exact add_tsub_cancel_of_le (h n)
    calc E b 0 ≤ E b 0 + E (a - b) 0 := le_self_add
      _ = E (b + (a - b)) 0 := (congrFun (hadd b (a - b)) 0).symm
      _ = E a 0 := by rw [hab]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * E (fun n : ℕ => (4 : NNReal) ^ n) 0)
    (one_lt_two : (1 : NNReal) < 2)
  have hle : Pi.single N ((4 : NNReal) ^ N) ≤ fun n : ℕ => (4 : NNReal) ^ n := by
    intro n
    rw [Pi.single_apply]
    split_ifs with h
    · subst h
      exact le_rfl
    · exact zero_le
  have hbnd : ∃ C : NNReal, ∀ n, (Pi.single N ((4 : NNReal) ^ N) : ℕ → NNReal) n ≤ C := by
    refine ⟨4 ^ N, fun n => ?_⟩
    rw [Pi.single_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le
  have htr : OMA.S_mo_281249.trace (Pi.single N ((4 : NNReal) ^ N)) =
      (2 : NNReal)⁻¹ ^ (N + 1) * 4 ^ N := by
    unfold OMA.S_mo_281249.trace
    rw [tsum_eq_single N]
    · simp
    · intro n hn
      simp [hn]
  have key : (2 : NNReal)⁻¹ ^ (N + 1) * 4 ^ N * 2 = 2 ^ N := by
    have h2 : (2 : NNReal)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
    have h3 : (2 : NNReal)⁻¹ ^ N * 2 ^ N = 1 := by rw [← mul_pow, h2, one_pow]
    rw [show (4 : NNReal) = 2 * 2 by norm_num, mul_pow, pow_succ,
      show (2 : NNReal)⁻¹ ^ N * 2⁻¹ * (2 ^ N * 2 ^ N) * 2 =
        ((2 : NNReal)⁻¹ ^ N * 2 ^ N) * ((2 : NNReal)⁻¹ * 2) * 2 ^ N by ring,
      h2, h3, one_mul, one_mul]
  have h1 := mono _ _ hle
  rw [hb _ hbnd] at h1
  have h1' : OMA.S_mo_281249.trace (Pi.single N ((4 : NNReal) ^ N)) ≤
      E (fun n : ℕ => (4 : NNReal) ^ n) 0 := h1
  rw [htr] at h1'
  have hfin : (2 : NNReal) ^ N ≤ 2 * E (fun n : ℕ => (4 : NNReal) ^ n) 0 := by
    rw [← key, mul_comm]
    gcongr
  exact absurd hN (not_lt.mpr hfin)
