import OMAStatements.S_mo_364413
import Mathlib

namespace P11j0X364413

theorem ord_dvd (a m d j : ℕ) (hm : 1 < m) (hd0 : 0 < d) (hd : a ^ d % m = 1)
    (hmin : ∀ r < d, 0 < r → a ^ r % m ≠ 1) (hj : a ^ j % m = 1) : d ∣ j := by
  have hdecomp : a ^ j = (a ^ d) ^ (j / d) * a ^ (j % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h1 : a ^ (j % d) % m = 1 := by
    have e : a ^ j % m = ((a ^ d % m) ^ (j / d) % m * (a ^ (j % d) % m)) % m := by
      rw [hdecomp, Nat.mul_mod, Nat.pow_mod]
    rw [hd, one_pow, Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod] at e
    rw [← e]; exact hj
  by_contra hnd
  have hpos : 0 < j % d := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  exact hmin _ (Nat.mod_lt _ hd0) hpos h1

theorem low7920 : ∀ j < 7920, 0 < j → 29 ^ j % 223092870 ≠ 1 % 223092870 := by
  intro j hj hj0 h
  rw [show 1 % 223092870 = 1 by norm_num] at h
  have red : ∀ q, q ∣ 223092870 → 1 < q → 29 ^ j % q = 1 := by
    intro q hq hq1
    rw [← Nat.mod_mod_of_dvd _ hq, h, Nat.mod_eq_of_lt hq1]
  have d17 := ord_dvd 29 17 16 j (by norm_num) (by norm_num) (by decide) (by decide) (red 17 (by norm_num) (by norm_num))
  have d19 := ord_dvd 29 19 18 j (by norm_num) (by norm_num) (by decide) (by decide) (red 19 (by norm_num) (by norm_num))
  have d11 := ord_dvd 29 11 10 j (by norm_num) (by norm_num) (by decide) (by decide) (red 11 (by norm_num) (by norm_num))
  have d23 := ord_dvd 29 23 11 j (by norm_num) (by norm_num) (by decide) (by decide) (red 23 (by norm_num) (by norm_num))
  omega

theorem case (q r k P : ℕ) (hP : primorial q = P) (hq : q.Prime) (hr : r.Prime)
    (hgap : ∀ p, q < p → p < r → ¬ p.Prime) (hk : 0 < k ∧ r ^ k % P = 1 % P)
    (hlow : ∀ j < k, 0 < j → r ^ j % P ≠ 1 % P) :
    q.Prime ∧ r.Prime ∧ (∀ p, q < p → p < r → ¬ p.Prime) ∧
      IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]} k := by
  refine ⟨hq, hr, hgap, ⟨hk.1, ?_⟩, ?_⟩
  · rw [hP]; exact hk.2
  · rintro j ⟨hj0, hj⟩
    rw [hP] at hj
    by_contra hlt
    push Not at hlt
    exact hlow j hlt hj0 hj
end P11j0X364413

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P11j0X364413.case 2 3 1 2 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 3 5 2 6 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 5 7 4 30 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 7 11 6 210 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 11 13 20 2310 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 13 17 60 30030 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 17 19 120 510510 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 19 23 144 9699690 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) (by decide +kernel)
  · exact P11j0X364413.case 23 29 7920 223092870 (by decide +kernel) (by norm_num) (by norm_num)
      (by intro p h1 h2; interval_cases p <;> norm_num) (by decide +kernel) P11j0X364413.low7920
