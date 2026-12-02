import OMAStatements.S_arxiv_2307_03144
import Mathlib

open HurwitzZeta Complex

/-! Proof. (1) `ζ = ζ_even + ζ_odd`, and `1 - a ≡ -a` in `ℝ/ℤ`, where `ζ_even(-a) = ζ_even(a)` and
`ζ_odd(-a) = -ζ_odd(a)`. At `s = -k` the even part vanishes for even `k` (trivial zeros, and at
`s = 0` because `a ∉ ℤ`) and the odd part vanishes for odd `k`. (2), (3) reindex `m ↦ -m` and use
`(-x)^(-κ) = (-1)^κ x^(-κ)`, `‖-x‖ = ‖x‖`. (4) follows from (1) with `e^{-πik} = (-1)^k`. -/

private theorem part1 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) =
      (-1) ^ (k + 1) * hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) := by
  have hneg : ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg]
    have : ((1 : ℝ) : UnitAddCircle) = 0 := by
      first | exact AddCircle.coe_period 1 | exact AddCircle.coe_period | simp
    rw [this, zero_add]
  have hne : (a : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    have h1 : (0 : ℝ) < n := by rw [hn]; exact ha0
    have h2 : (n : ℝ) < 1 := by rw [hn]; exact ha1
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hneg]
  simp only [hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hE : hurwitzZetaEven (a : UnitAddCircle) (-((2 * n : ℕ) : ℂ)) = 0 := by
      cases n with
      | zero => simp [hurwitzZetaEven_apply_zero, hne]
      | succ m =>
        have := hurwitzZetaEven_neg_two_mul_nat_add_one (a : UnitAddCircle) m
        rw [show (-((2 * (m + 1) : ℕ) : ℂ)) = -2 * ((m : ℂ) + 1) by push_cast; ring]
        exact this
    rw [hE, pow_succ, pow_mul]
    simp
  · have hO : hurwitzZetaOdd (a : UnitAddCircle) (-((2 * n + 1 : ℕ) : ℂ)) = 0 := by
      have := hurwitzZetaOdd_neg_two_mul_nat_sub_one (a : UnitAddCircle) n
      rw [show (-((2 * n + 1 : ℕ) : ℂ)) = -2 * (n : ℂ) - 1 by push_cast; ring]
      exact this
    rw [hO, pow_succ, pow_succ, pow_mul]
    simp

private theorem negz (x : ℂ) (j : ℕ) : (-x) ^ (-(j : ℤ)) = (-1) ^ (j : ℤ) * x ^ (-(j : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, neg_pow, mul_inv]
  congr 1
  rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03144.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro a _ κ hκ
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, κ = j := ⟨κ.toNat, by omega⟩
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    congr 1
    funext m
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show -(m : ℂ) + a = -((m : ℂ) - a) by ring, negz]
  · intro a _ κ hκ
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, κ = j := ⟨κ.toNat, by omega⟩
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    congr 1
    funext m
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show -(m : ℂ) + a = -((m : ℂ) - a) by ring, negz, norm_neg]
    ring
  · intro a ha0 ha1 k
    rw [part1 a ha0 ha1 k]
    rw [show (Real.pi : ℂ) * I * -(k : ℂ) = -(k * (Real.pi * I)) by ring, Complex.exp_neg,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [pow_succ, h] <;> ring
