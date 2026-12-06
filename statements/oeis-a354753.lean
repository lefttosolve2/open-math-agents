import Mathlib

/-!
# A354753: greedy sequence with pairwise products of neighbouring terms all distinct

Source: https://oeis.org/A354753

## 重要：本文件的目标是一个重构（reformulation），不是条目的字面陈述

条目原文说这条序列是 "permutation of the positive integers"。按通常定义，permutation 包含
**单射**。但这个读法**已经被反驳**：OEIS 自己印出的前缀就是 `1, 2, 2, 4`，即 `a(2) = a(3) = 2`。
（初始积为 2，再取 2 是合法的，因为 `gcd(2,2) = 2` 且新积 4 尚未出现过。）

因此本文件**不主张**那些字面上的 permutation 断言。`main` 形式化的是这条序列真正开放的
那个问题：**每个正整数是否都会作为某一项出现**（即满射性）。

## 源文与形式化的对应

| 源文片段（逐字） | Lean 构造 | 位置 |
|---|---|---|
| "a(n) is the smallest positive number k which shares a factor with a(n-1) and such that k*a(n-1) has not appeared before" | `next` 用 `Nat.find` 取最小 `k` | `next:46` |
| "permutation of the positive integers"（字面读法已被 `a(2)=a(3)` 反驳） | **不形式化**；见下方说明 | — |
| "the smallest number not to have appeared is 1153" (after 500000 terms) | `main`：`∀ m ≥ 1, ∃ n, a n = m`（满射） | `main:72` |

## 为什么把目标定成满射

条目的注释用"前 500000 项中最小的未出现数是 1153"来做说明，这个数据只有当问题被读成
"每个数最终是否都会出现"时才有意义。单射部分已被反驳，所以剩下的开放内容是满射性。

**这需要被登记为重构**：如果项目希望以满射性为目标，应当在目录中标注它，或给出明确的
源条目勘误。本文件按重构提交。

## 定义的忠实性

`next` 用 `Nat.find` 取最小可行 `k`，`else 0` 分支不可达：末项至少是 2，取它的一个素因子 `p`，
则 `p * j * last`（`j >= 1`）两两不同，而 `|seen|` 个积不可能包含全部 `|seen| + 1` 个，
故总存在可行的 `k`。这个论证需要不变量 `2 <= last`，本文件不展开。
-/

namespace OMA.S_oeis_a354753

/-- The least `k >= 2` that shares a factor with `last` and whose product with `last` is not in
`seen`; `0` if there is no such `k` (unreachable, see the module notes). -/
noncomputable def next (seen : Finset ℕ) (last : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 2 ≤ k ∧ 1 < Nat.gcd k last ∧ k * last ∉ seen then Nat.find h else 0

/-- The state of the construction after `m` further terms: the current last term together with the
set of products `a(i) * a(i-1)` seen so far. -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (2, {2})
  | m + 1 =>
      let s := state m
      let k := next s.2 s.1
      (k, insert (k * s.1) s.2)

/-- A354753(n): the `n`-th term of the greedy sequence. -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else (state (n - 2)).1

/-- **重构后的目标**（不是条目的字面陈述）：每个正整数都作为某一项出现。
字面的 "permutation" 读法已被 `a(2) = a(3) = 2` 反驳，故此处只主张满射性。 -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a354753
