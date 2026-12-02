import Mathlib

/-!
# A218469: Number of partitions of n into at most three distinct primes, counting 1 as a prime

Source: https://oeis.org/A218469

## 源文与形式化的对应

| 源文片段（逐字） | Lean 构造 | 位置 |
|---|---|---|
| "partitions of n into at most three distinct parts taken from {1} ∪ primes" | `Finset` 子集天然去重，`card ≤ 3` 限制个数 | `a:40` |
| "at most three" | `s.card ≤ 3`（不是 `< 3`） | `a:40` |
| "including 1"（1 也算作加数） | `p = 1 ∨ p.Prime` | `partsUpTo:36` |
| "relies on the strong Goldbach's conjecture that any positive integer is the sum of at most three distinct terms" | `main : ∀ n ≥ 1, 0 < a n` | `main:44` |

## 目标是什么，不是什么

`main` 断言的是：**每个正整数都能写成至多三个相异"1 或素数"之和**。这是条目注释里
那句 strong Goldbach 的逐字形式化。

**注意不要把它说成"恰好等价于强哥德巴赫"**：向上的方向（偶 `n` 写成 `p + q`、奇 `n` 写成
`1 + p + q`）是直接的，但反向要把 `a n ≠ 0` 化归到两素数之和时，需要处理 `n - 1 = 2p`
这类 `1 + p + p` 不是相异三项的情形。这个归约没有被本文件证明，因此只主张条目注释的那句话。

## 关于与 b-file 的对拍

**本文件不声称**与 OEIS b-file 做过逐项对拍。按这里的 `powerset` 定义，计算 `a n` 需要枚举
`partsUpTo n` 的全部子集；`n = 1000` 时 `partsUpTo 1000` 有 169 个元素，即 2^169 个子集，
这个定义无法用于直接算出 `n` 很大时的值。上一版声称对拍到 `n = 1000`，那是做不到的，已删除。

若要对拍，需要一个基于枚举三元组的等价算法，并单独证明它与本定义一致。
-/

namespace OMA.S_oeis_a218469

/-- The allowed summands not exceeding `n`: `1` together with the primes up to `n`. -/
def partsUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun p => p = 1 ∨ p.Prime

/-- A218469(n): the number of partitions of `n` into at most three distinct parts, each of them
equal to `1` or to a prime. -/
def a (n : ℕ) : ℕ := ((partsUpTo n).powerset.filter fun s => s.card ≤ 3 ∧ s.sum id = n).card

/-- The entry's comment: every positive integer is a sum of at most three distinct terms taken
from `{1} ∪ primes`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a218469
