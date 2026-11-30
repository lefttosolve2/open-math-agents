import OMAStatements.S_oeis_a217620
import Mathlib

-- Reduction oeis-a217620.R1 of A217620: primes of the form 2*n^2 + 82*n + 39.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217620

The entry conjectures that for every prime value `p = q n` of `q n = 2*n^2 + 82*n + 39`
the Mersenne number `2^p - 1` is composite. Write `p = q n`. Since
`q n = 2*(n^2 + n) + 80*n + 39` and `n^2 + n` is even, `q n = 3 (mod 4)`.

The finite range `n <= 38` is checked inside this file: for each `n` either `q n` is composite or we
exhibit a proper divisor of `2^(q n) - 1` (e.g. `15193 | 2^211 - 1`, `20959 | 2^499 - 1`,
`1460915248436556406607 | 2^823 - 1`), so `2^(q n) - 1` is not prime by
`Nat.Prime.eq_one_or_self_of_dvd`. The tail `n > 38` is the remaining open statement `H`.

`H` does not mention the target or `main`; `main` is the finite/tail case split.
-/

namespace OMA.R_oeis_a217620_R1

open OMA.S_oeis_a217620

/-- The tail on even `n`: this is one of the two remaining infinite sub-families. -/
def H1 : Prop :=
  ∀ n : ℕ, 38 < n → n % 2 = 0 → (q n).Prime → ¬ (2 ^ q n - 1).Prime

/-- The tail on odd `n`: the other remaining infinite sub-family. -/
def H2 : Prop :=
  ∀ n : ℕ, 38 < n → n % 2 = 1 → (q n).Prime → ¬ (2 ^ q n - 1).Prime

lemma finite : ∀ n : ℕ, n ≤ 38 → (q n).Prime → ¬ (2 ^ q n - 1).Prime := by
  intro n hn hp
  interval_cases n
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 15193 ∣ 2 ^ (q 2) - 1 := by decide +kernel
    have h1 : 1 < 15193 := by norm_num
    have h2 : 15193 < 2 ^ (q 2) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 15193 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 20959 ∣ 2 ^ (q 5) - 1 := by decide +kernel
    have h1 : 1 < 20959 := by norm_num
    have h2 : 20959 < 2 ^ (q 5) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 20959 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 1460915248436556406607 ∣ 2 ^ (q 8) - 1 := by decide +kernel
    have h1 : 1 < 1460915248436556406607 := by norm_num
    have h2 : 1460915248436556406607 < 2 ^ (q 8) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 1460915248436556406607 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 132272831 ∣ 2 ^ (q 14) - 1 := by decide +kernel
    have h1 : 1 < 132272831 := by norm_num
    have h2 : 132272831 < 2 ^ (q 14) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 132272831 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 2171881 ∣ 2 ^ (q 17) - 1 := by decide +kernel
    have h1 : 1 < 2171881 := by norm_num
    have h2 : 2171881 < 2 ^ (q 17) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 2171881 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 73783 ∣ 2 ^ (q 29) - 1 := by decide +kernel
    have h1 : 1 < 73783 := by norm_num
    have h2 : 73783 < 2 ^ (q 29) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 73783 hd with h | h <;> omega
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · exact absurd hp (by norm_num [q])
  · intro hM
    have hd : 11155520642419038056369903183 ∣ 2 ^ (q 38) - 1 := by decide +kernel
    have h1 : 1 < 11155520642419038056369903183 := by norm_num
    have h2 : 11155520642419038056369903183 < 2 ^ (q 38) - 1 := by decide +kernel
    rcases hM.eq_one_or_self_of_dvd 11155520642419038056369903183 hd with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217620.main := by
  intro h1 h2 n hp
  by_cases hn : n ≤ 38
  · exact finite n hn hp
  · have hgt : 38 < n := by omega
    have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    by_cases h : n % 2 = 0
    · exact h1 n hgt h hp
    · exact h2 n hgt (by omega) hp

end OMA.R_oeis_a217620_R1
