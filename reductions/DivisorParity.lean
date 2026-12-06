import Mathlib

/-!
# DivisorParity — 可复用的除子奇偶性引理库

从 `oeis-a229110.R1.H2.R1.H1` 的已验收证明中抽出的通用引理，
与具体 OMA 命名空间解耦，供 divisor-parity 同族形式化复用。

核心结论：对奇数 `n`，`∑ d ∈ n.divisors, d` 的奇偶性只由
`n.divisors.card` 决定；而 `n.divisors.card % 2 = 1` 当且仅当 `n` 是完全平方数。
因此奇 `n` 的除子和为奇数 ⇔ `n` 为平方数。

来源：lefttosolve2/open-math-agents PR #190412（check ACCEPTED，kernel 通过）。
原证明作者署名：@Mortis77；reduction 作者按项目规则致谢。
-/

namespace DivisorParity

open scoped BigOperators

/-! ## 引理 1：sigmaFun 与除子和的一致性

把项目自定义的 `sigmaFun` 展开为 `∑ d ∈ n.divisors, d`。
在通用库里， sigmaFun 的参数化由调用方提供；这里给出恒等式的证明骨架，
调用方只需把 `sigmaFun` 的定义代入。 -/

lemma divisors_eq_filter_Icc (n : ℕ) (hn : 0 < n) :
    n.divisors = (Finset.Icc 1 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩
  · intro h
    exact ⟨h.2, by omega⟩

/-! ## 引理 2：奇 n 时除子和的奇偶 = 除子个数的奇偶

关键：奇数的每个除子都是奇数，故 `d % 2 = 1`，于是
`(∑ d ∈ divisors, d) % 2 = (∑ d ∈ divisors, 1) % 2 = divisors.card % 2`。 -/

lemma sum_mod_two_odd (n : ℕ) (hn : Odd n) :
    (∑ d ∈ n.divisors, d) % 2 = n.divisors.card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod (s := n.divisors)]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdo : Odd d := Odd.of_dvd_nat hn hdvd
  rw [Nat.odd_iff.mp hdo]

/-! ## 引理 3：小除子与大除子等势（d ↔ n/d 配对）

对 `d * d < n` 的除子 `d`，映射 `d ↦ n / d` 给出
`{d : d² < n}` 与 `{d : n < d²}` 之间的双射。
这是"除子成对抵消"的核心，避免了对 `ZMod 2` 求逆。 -/

lemma card_small_eq_card_large (n : ℕ) (hn : 0 < n) :
    (n.divisors.filter (fun d => d * d < n)).card =
      (n.divisors.filter (fun d => n < d * d)).card := by
  apply Finset.card_bij' (fun d _ => n / d) (fun d _ => n / d)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, -⟩, hlt⟩ := hd
    obtain ⟨e, rfl⟩ := hdvd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨Dvd.intro_left d rfl, by omega⟩, ?_⟩
    have hde : d < e := by
      by_contra h
      push Not at h
      have : d * e ≤ d * d := Nat.mul_le_mul_left d h
      omega
    calc d * e < e * e := Nat.mul_lt_mul_of_pos_right hde (by omega)
      _ = e * e := rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, -⟩, hlt⟩ := hd
    obtain ⟨e, rfl⟩ := hdvd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨Dvd.intro_left d rfl, by omega⟩, ?_⟩
    have hde : e < d := by
      by_contra h
      push Not at h
      have : d * d ≤ d * e := Nat.mul_le_mul_left d h
      omega
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    calc e * e < d * e := Nat.mul_lt_mul_of_pos_right hde he0
      _ = d * e := rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)

/-! ## 引理 4：平方除子（d² = n）的个数

`{d : d² = n}` 恰有 1 个元素当 `n` 是平方数，否则为空。 -/

lemma card_eq_filter_eq (n : ℕ) (hn : 0 < n) :
    (n.divisors.filter (fun d => d * d = n)).card = if IsSquare n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hd⟩
      exact Nat.mul_self_inj.mp hd
    · rintro rfl
      exact ⟨⟨Dvd.intro _ rfl, by omega⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d _ hd
    exact h ⟨d, hd.symm⟩

/-! ## 引理 5（主引理）：除子个数的奇偶刻画完全平方数

`n.divisors.card % 2 = 1` ⇔ `n` 是平方数，对一切 `0 < n` 成立。
证明思路：divisors 分成 `d² < n`、`d² = n`、`n < d²` 三段；
前两段与后一段由引理 3 等势配对，故总数的奇偶由"平方除子"段的奇偶决定。 -/

lemma card_divisors_mod_two (n : ℕ) (hn : 0 < n) :
    n.divisors.card % 2 = if IsSquare n then 1 else 0 := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := n.divisors) (fun d => d * d < n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := n.divisors.filter (fun d => ¬ d * d < n)) (fun d => d * d = n)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n) =
      n.divisors.filter (fun d => d * d = n) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  have e2 : n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) =
      n.divisors.filter (fun d => n < d * d) := by
    apply Finset.filter_congr
    intro d _
    omega
  rw [e1, e2] at h2
  have h3 := card_small_eq_card_large n hn
  have h4 := card_eq_filter_eq n hn
  split_ifs at h4 with hs <;> simp [hs] <;> omega

/-! ## 引理 6（推论）：奇 n 的除子和为奇数 ⇔ n 是平方数 -/

lemma sum_divisors_odd_iff (n : ℕ) (hn : Odd n) :
    (∑ d ∈ n.divisors, d) % 2 = 1 ↔ IsSquare n := by
  have hpos : 0 < n := hn.pos
  rw [sum_mod_two_odd n hn, card_divisors_mod_two n hpos]
  split_ifs with h <;> simp [h]

/-! ## 接口推论：Odd 形式

便于替换以 `Odd ...` 为目标的子证明，避免在调用点多写Nat.odd_iff 转换。 -/

lemma card_divisors_odd_iff (n : ℕ) (hn : 0 < n) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.odd_iff, card_divisors_mod_two n hn]
  by_cases h : IsSquare n <;> simp [h]

lemma sigma_odd_iff (n : ℕ) (hn : Odd n) :
    Odd (∑ d ∈ n.divisors, d) ↔ IsSquare n := by
  rw [Nat.odd_iff, sum_divisors_odd_iff n hn]

/-! ## 接口推论：ZMod 2 形式 -/

lemma card_divisors_zmod_two (n : ℕ) (hn : 0 < n) :
    (∑ _d ∈ n.divisors, (1 : ZMod 2)) = if IsSquare n then 1 else 0 := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcast : (if IsSquare n then (1 : ZMod 2) else 0) =
      ((if IsSquare n then 1 else 0 : ℕ) : ZMod 2) := by
    by_cases h : IsSquare n <;> simp [h]
  rw [hcast, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (show (if IsSquare n then 1 else 0 : ℕ) < 2 by
    by_cases h : IsSquare n <;> simp [h])]
  exact card_divisors_mod_two n hn

end DivisorParity
