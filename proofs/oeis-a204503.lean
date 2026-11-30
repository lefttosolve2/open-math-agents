import OMAStatements.S_oeis_a204503
import Mathlib

/-!
Proof: if m = k^2 and floor(k^2/9) = j^2 then 3j ≤ k < 3j + 3, and k = 3j + 1 forces j ≤ 1,
k = 3j + 2 forces j = 0; so the terms are 1, 4, 16 and the numbers 9t^2. Hence below 36 the terms
are 0, 1, 4, 9, 16, and between 9t^2 and 9(t+1)^2 (t ≥ 2) the only term is 9t^2, so the term of
index t + 3 (from 0) is 9t^2 (this is the argument referred to by Jianing Song via A204502).
The g.f. then follows from the third difference of a quadratic.
-/

namespace OMAA204503Helpers
open PowerSeries OMA.S_oeis_a204503

noncomputable instance decIsTerm : DecidablePred IsTerm := Classical.decPred _

theorem char (m : ℕ) : IsTerm m ↔ m = 1 ∨ m = 4 ∨ m = 16 ∨ ∃ t, m = 9 * t ^ 2 := by
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨j, hj⟩⟩
    have hdm := Nat.div_add_mod (k * k) 9
    have hml := Nat.mod_lt (k * k) (show 9 > 0 by norm_num)
    rw [hj] at hdm
    have h1 : 9 * (j * j) ≤ k * k := by omega
    have h2 : k * k < 9 * (j * j) + 9 := by omega
    have h3 : 3 * j ≤ k := by
      by_contra hc
      have hle := Nat.mul_self_le_mul_self (show k + 1 ≤ 3 * j by omega)
      nlinarith
    have h4 : k < 3 * j + 3 := by
      by_contra hc
      have hle := Nat.mul_self_le_mul_self (show 3 * j + 3 ≤ k by omega)
      nlinarith
    have hr : k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := by omega
    rcases hr with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨j, by ring⟩))
    · have hj1 : j ≤ 1 := by nlinarith
      interval_cases j <;> norm_num
    · have hj0 : j = 0 := by nlinarith
      subst hj0
      norm_num
  · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨⟨4, rfl⟩, ⟨1, rfl⟩⟩
    · refine ⟨⟨3 * t, by ring⟩, ⟨t, ?_⟩⟩
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      ring

private def term (i : ℕ) : ℕ := if i < 5 then i^2 else 9*(i-3)^2

private theorem term_mono : StrictMono term := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i < 5
  · interval_cases i <;> decide
  · obtain ⟨j, rfl⟩ : ∃ j, i=j+5 := ⟨i-5, by omega⟩
    simp only [term, if_neg (by omega : ¬ j+5<5), if_neg (by omega : ¬ j+5+1<5)]
    rw [show j+5-3=j+2 by omega, show j+5+1-3=j+3 by omega]
    nlinarith

private theorem term_range : Set.range term = Set.ofPred IsTerm := by
  ext m
  change (∃ i, term i=m) ↔ IsTerm m
  rw [char]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < 5
    · interval_cases i <;> norm_num [term]
    · exact Or.inr <| Or.inr <| Or.inr ⟨i-3, if_neg hi⟩
  · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨4,rfl⟩
    · rcases t with _ | _ | t
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨t+5, by simp [term, Nat.add_assoc]⟩

private theorem nth_term : Nat.nth IsTerm = term := by
  have hi : (Set.ofPred IsTerm).Infinite := term_range ▸ Set.infinite_range_of_injective term_mono.injective
  apply ((Nat.nth_strictMono hi).range_inj term_mono).mp
  rw [Nat.range_nth_of_infinite hi, term_range]

theorem a_large (n : ℕ) (hn : 5 < n) : a n = 9 * (n - 4) ^ 2 := by
  simp [a, nth_term, term, if_neg (by omega : ¬ n-1<5), Nat.sub_sub]

noncomputable def c (n : ℕ) : ℤ := if n = 0 then 0 else (a n : ℤ)

theorem c_large (k : ℕ) (hk : 6 ≤ k) : c k = 9 * ((k : ℤ) - 4) ^ 2 := by
  unfold c
  rw [if_neg (by omega), a_large k (by omega)]
  have h4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
  rw [Nat.cast_mul, Nat.cast_pow, h4]
  norm_num

theorem coeff_mk_mul_X_pow (n k : ℕ) :
    coeff n (PowerSeries.mk c * X ^ k) = if k ≤ n then c (n - k) else 0 := by
  rw [coeff_mul_X_pow', coeff_mk]

theorem coeff_mk_mul_C_X_pow (r : ℤ) (n k : ℕ) :
    coeff n (PowerSeries.mk c * (C r * X ^ k)) = r * (if k ≤ n then c (n - k) else 0) := by
  rw [mul_left_comm, coeff_C_mul, coeff_mk_mul_X_pow]

theorem coeff_at (n k j : ℕ) (h : n = j + k) : coeff n (PowerSeries.mk c * X ^ k) = c j := by
  rw [coeff_mk_mul_X_pow, if_pos (by omega), show n - k = j by omega]

theorem coeff_at_C (r : ℤ) (n k j : ℕ) (h : n = j + k) :
    coeff n (PowerSeries.mk c * (C r * X ^ k)) = r * c j := by
  rw [mul_left_comm, coeff_C_mul, coeff_at n k j h]

end OMAA204503Helpers

open PowerSeries OMAA204503Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a204503.main := by
  refine ⟨a_large, ?_⟩
  change PowerSeries.mk c * _ = _
  ext n
  have hD : ((X - 1) ^ 3 : PowerSeries ℤ) = X ^ 3 - C 3 * X ^ 2 + C 3 * X ^ 1 - X ^ 0 := by
    rw [map_ofNat C 3]; ring
  have hN : (X ^ 2 * (7 * X ^ 6 - 12 * X ^ 5 - 11 * X ^ 4 - X - 1) : PowerSeries ℤ) =
      C 7 * X ^ 8 - C 12 * X ^ 7 - C 11 * X ^ 6 - X ^ 3 - X ^ 2 := by
    rw [map_ofNat C 7, map_ofNat C 12, map_ofNat C 11]; ring
  rw [hD, hN]
  rcases Nat.lt_or_ge n 9 with h | h
  · simp only [mul_add, mul_sub, map_add, map_sub, coeff_mk_mul_C_X_pow, coeff_mk_mul_X_pow,
      coeff_C_mul, coeff_X_pow]
    interval_cases n <;> norm_num [c, OMA.S_oeis_a204503.a, nth_term, term]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [mul_add, mul_sub, map_add, map_sub]
    rw [coeff_at (m + 9) 3 (m + 6) (by omega), coeff_at_C 3 (m + 9) 2 (m + 7) (by omega),
      coeff_at_C 3 (m + 9) 1 (m + 8) (by omega), coeff_at (m + 9) 0 (m + 9) (by omega),
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow,
      coeff_X_pow, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), c_large (m + 6) (by omega), c_large (m + 7) (by omega),
      c_large (m + 8) (by omega), c_large (m + 9) (by omega)]
    push_cast
    ring
