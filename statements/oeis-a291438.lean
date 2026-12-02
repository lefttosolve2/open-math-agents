import Mathlib

/-!
# A291438: smallest prime of the form (2n) * 3^m + 1, or -1 if there is none

Source: https://oeis.org/A291438

## 源文与形式化的对应

| 源文片段（逐字） | Lean 构造 | 位置 |
|---|---|---|
| "smallest prime of the form (2n)*3^m+1, or -1 if there is none" | `Nat.find` 取最小指数，再取该处素数，`else -1` 作哨兵 | `a:33` |
| "it is conjectured that the smallest one is 125050976086 = A123159(3)" | `IsLeast {n \| 0 < n ∧ a n = -1} 62525488043` | `main:41` |
| `%O 1`（OEIS 从 n = 1 起，a(1) = 3） | 前置假设 `0 < n` | `main:41` |

## 为什么 `0 < n` 守卫是本质的

Lean 定义在 `n = 0` 处给出 `a 0 = -1`（`2*0*3^m + 1 = 1` 从不是素数），而 OEIS 的 offset 是 1：
`a(1) = 3`（`2*1*3^0 + 1 = 3`），b-file 从 `n = 1` 开始。上一版把这个 offset 写错了，
且同样漏掉了最小性。

## 与 A291437 的区别

A291437 记录**指数** `m`，A291438 记录**素数本身**。两者是伴生序列，不要混淆。
-/

namespace OMA.S_oeis_a291438

/-- A291438(n): the smallest prime of the form `(2 * n) * 3 ^ m + 1` with `m >= 0`, and `-1` if
there is no such prime. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℕ, (2 * n * 3 ^ m + 1).Prime then
    ((2 * n * 3 ^ Nat.find h + 1 : ℕ) : ℤ)
  else -1

/-- The entry's conjecture: the *smallest* even multiplier `2 * n` for which no
`(2 * n) * 3 ^ m + 1` is prime is `125050976086 = 2 * 62525488043`. -/
theorem main : IsLeast {n : ℕ | 0 < n ∧ a n = -1} 62525488043 := by
  sorry

end OMA.S_oeis_a291438
