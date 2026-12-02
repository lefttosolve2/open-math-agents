import Mathlib

/-!
# A240945: Powers of 9 without the digit '0' in their decimal expansion

Source: https://oeis.org/A240945

## 源文与形式化的对应

| 源文片段（逐字） | Lean 构造 | 位置 |
|---|---|---|
| "Powers of 9 without the digit '0' in their decimal expansion" | `9 ^ k` 且 `0 ∉ Nat.digits 10 (9 ^ k)` | `main:33` |
| "Conjectured to be finite" (`%C`) | `Set.Finite {k : ℕ \| 0 ∉ Nat.digits 10 (9 ^ k)}` | `main:33` |

## offset 说明

`%O` 是 1，即条目第一项 `a(1) = 1 = 9^0`，所以条目下标 `n` 与指数 `k` 差 1（`k = n - 1`）。
本文件的 `main` 直接按指数 `k ≥ 0` 陈述：序列有限 ⟺ 满足条件的指数集合有限。
`9^k` 随 `k` 严格递增，故"项集中有限"与"指数集有限"等价。

## 为什么是 `Set.Finite`

`%C` 的开放内容是"这样的幂只有有限多个"。由于 `9^k` 单调递增，这等价于满足
`0 ∉ Nat.digits 10 (9^k)` 的 `k` 只有有限多个，即该集合 `Set.Finite`。

反过来的写法 `∃ B, ∀ k, 0 ∉ Nat.digits 10 (9^k) → 9 ^ k ≤ B` 与它等价，
这里取 `Set.Finite` 是因为它直接对应源文的说法。

## 数据核对

条目给出的项为 `1, 9, 81, 729, 6561, 531441, 4782969, 282429536481, ...`。
按本定义：`9^0 = 1`、`9^1 = 9`、`9^2 = 81`、`9^3 = 729`、`9^4 = 6561` 均不含 0；
`9^5 = 59049` 含 0 被排除；`9^6 = 531441`、`9^7 = 4782969` 符合。
-/

namespace OMA.S_oeis_a240945

/-- A240945: the exponents `k` for which `9 ^ k` has no `0` in its decimal expansion.
The entry conjectures that this set is finite. -/
theorem main : Set.Finite {k : ℕ | 0 ∉ Nat.digits 10 (9 ^ k)} := by
  sorry

end OMA.S_oeis_a240945
