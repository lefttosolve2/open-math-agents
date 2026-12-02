import Mathlib

/-!
# A291437: least m with (2n) * 3^m + 1 prime, or -1 if no such m exists

Source: https://oeis.org/A291437

## 源文与形式化的对应

| 源文片段（逐字） | Lean 构造 | 位置 |
|---|---|---|
| "a(n) is the least m such that (2n)*3^m+1 is prime, or -1 if no such m exists" | `Nat.find` 取最小指数，`else -1` 作哨兵 | `a:29` |
| "it is conjectured that the smallest one is 125050976086 = A123159(3)" | `IsLeast {n \| 0 < n ∧ a n = -1} 62525488043` | `main:37` |
| `%O 1`（OEIS 从 n = 1 起，a(1) = 0） | 前置假设 `0 < n` | `main:37` |

## 为什么 `0 < n` 守卫是本质的

Lean 定义在 `n = 0` 处给出 `a 0 = -1`（因为 `2*0*3^m + 1 = 1` 从不是素数），
而 OEIS 的 offset 是 1、没有 `n = 0` 这一项。若写成 `IsLeast {n | a n = -1} N`，
由于 `0` 在集合里且 `0 ≤ N`，该命题直接为假。守卫不可省。

## 这版修正了什么

上一版把源条目里开放的部分 "smallest" 删掉了，只写单点取值 `a 62525488043 = -1`。
那一半用模 144 的覆盖系统即可证完，并非开放问题。本版用 `IsLeast` 把最小性写进类型。
-/

namespace OMA.S_oeis_a291437

/-- A291437(n): the least `m >= 0` such that `(2 * n) * 3 ^ m + 1` is prime, and `-1` if no such
`m` exists. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℕ, (2 * n * 3 ^ m + 1).Prime then (Nat.find h : ℤ) else -1

/-- The entry's conjecture: the *smallest* even multiplier `2 * n` for which
`(2 * n) * 3 ^ m + 1` is composite for every `m >= 0` is `125050976086 = 2 * 62525488043`. -/
theorem main : IsLeast {n : ℕ | 0 < n ∧ a n = -1} 62525488043 := by
  sorry

end OMA.S_oeis_a291437
