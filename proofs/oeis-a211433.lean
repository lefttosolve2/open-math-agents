import OMAStatements.S_oeis_a211433
import Mathlib

/-!
Credit: @ivillar
Group the triples by s = x + 2y. For fixed s, the third coordinate y ranges over
an integer interval. Its cardinality differs from n + 1 by the parity of s + n.
-/

namespace OMAA211433Helpers
open PowerSeries OMA.S_oeis_a211433

/-- The number of integers s in [-m,m] with s + n odd. -/
def E (n m : ℕ) : ℤ :=
  if n % 2 = 0 then 2 * (((m + 1) / 2 : ℕ) : ℤ) else 2 * ((m / 2 : ℕ) : ℤ) + 1

theorem sum_mod (n m : ℕ) :
    ∑ s ∈ Finset.Icc (-(m : ℤ)) m, ((s + n) % 2) = E n m := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, E]
    split_ifs <;> omega
  | succ k ih =>
    have hI : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) k)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      push_cast
      omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    simp only [E]
    split_ifs <;> omega

theorem a_closed (n : ℕ) :
    (a n : ℤ) = (2 * ((n / 2 : ℕ) : ℤ) + 1) * ((n : ℤ) + 1) - E n (n / 2) := by
  let I (k : ℕ) := Finset.Icc (-(k : ℤ)) k
  let T := (I n ×ˢ I n ×ˢ I n).filter fun t => t.1 + 2 * t.2.1 + 4 * t.2.2 = 0
  let key (t : ℤ × ℤ × ℤ) := t.2.1 + 2 * t.2.2
  have hm : ∀ t ∈ T, key t ∈ I (n / 2) := by
    rintro ⟨w, x, y⟩ ht
    simp [T, I, key] at ht ⊢
    omega
  have fiber (s : ℤ) (hs : s ∈ I (n / 2)) :
      (((T.filter fun t => key t = s).card : ℕ) : ℤ) = n + 1 - (s + n) % 2 := by
    have hs' := Finset.mem_Icc.mp hs
    have h := Finset.card_bij' (s := T.filter fun t => key t = s)
      (t := Finset.Icc (-(((n : ℤ) - s) / 2)) ((s + n) / 2))
      (fun t _ => t.2.2) (fun y _ => (-2 * s, s - 2 * y, y))
      (by rintro ⟨w, x, y⟩ ht; simp [T, I, key] at ht ⊢; omega)
      (by intro y hy; simp [T, I, key] at hy ⊢; omega)
      (by rintro ⟨w, x, y⟩ ht; simp [T, I, key] at ht ⊢; omega)
      (fun _ _ => rfl)
    rw [h, Int.card_Icc]
    omega
  change (T.card : ℤ) = _
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum, Finset.sum_congr rfl fiber,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_mod, Int.card_Icc]
  congr 2
  omega

theorem d4 (k : ℕ) : (a (k + 4) : ℤ) = a k + 8 * k + 18 + 4 * (((k : ℤ) + 1) % 2) := by
  rw [a_closed, a_closed, show (k + 4) / 2 = k / 2 + 2 by omega]
  have hE : E (k + 4) (k / 2 + 2) = E k (k / 2) + 2 := by
    unfold E
    split_ifs <;> omega
  rw [hE]
  have hk : 2 * ((k / 2 : ℕ) : ℤ) = (k : ℤ) - (k : ℤ) % 2 := by omega
  have hp : ((k : ℤ) + 1) % 2 = 1 - (k : ℤ) % 2 := by omega
  push_cast at hk hp ⊢
  linear_combination 4 * hk - 4 * hp

theorem rec (n : ℕ) (hn : 6 < n) : (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) +
    a (n - 4) - a (n - 5) - a (n - 6) + a (n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h₀ := d4 m
  have h₁ := d4 (m + 1)
  have h₂ := d4 (m + 2)
  have h₃ := d4 (m + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
  push_cast at *
  omega

end OMAA211433Helpers

open PowerSeries OMA.S_oeis_a211433 OMAA211433Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a211433.main := by
  refine ⟨?_, rec⟩
  ext n
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) : PowerSeries ℤ) =
      X ^ 0 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 - X ^ 7 := by ring
  have hN : (1 + 5 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + X ^ 6 : PowerSeries ℤ) =
      X ^ 0 + C 5 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 + X ^ 6 := by
    rw [map_ofNat C 5, map_ofNat C 4]; ring
  rw [hD, hN]
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C,
    coeff_X_pow, Nat.sub_zero]
  by_cases h : 6 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [rec n h]
  · interval_cases n <;> norm_num [a_closed, E]
