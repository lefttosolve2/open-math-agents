import OMAStatements.S_mo_299939
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Problem: Why the hyperoctahedral group is a "reductive" group? (MathOverflow 299939)
-- Credit: @yhay81
-- Each row of A has square sum 1, so it has a single nonzero entry, equal to ±1, at column
-- σ i; two rows with the same σ i would have inner product ±1 ≠ 0, so σ is injective, hence a
-- permutation. Conversely a signed permutation matrix has orthonormal rows.

namespace OMA.P299939

theorem row (n : ℕ) (r : Fin n → ℤ) (h : ∑ j, r j * r j = 1) :
    ∃ j0, r j0 * r j0 = 1 ∧ ∀ j, j ≠ j0 → r j = 0 := by
  obtain ⟨j0, -, hj0⟩ : ∃ j0 ∈ Finset.univ, r j0 * r j0 ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hpos : 1 ≤ r j0 * r j0 := by
    have : r j0 ≠ 0 := fun h0 => hj0 (by rw [h0, mul_zero])
    have := Int.one_le_abs this
    nlinarith [abs_mul_abs_self (r j0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at h
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j0, r j * r j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg (r j)
  refine ⟨j0, by linarith, fun j hj => ?_⟩
  have h0 : ∑ j ∈ Finset.univ.erase j0, r j * r j = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (r j))] at h0
  have := h0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  exact mul_self_eq_zero.1 this

theorem sol :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A * A.transpose = 1 ↔
        ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ i j, A i j = if j = σ i then ε i else 0 := by
  intro n A
  constructor
  · intro h
    have hrow : ∀ i, ∃ j0, A i j0 * A i j0 = 1 ∧ ∀ j, j ≠ j0 → A i j = 0 := by
      intro i
      apply row
      have := congrFun (congrFun h i) i
      simpa [Matrix.mul_apply] using this
    choose s hs1 hs0 using hrow
    have hinj : Function.Injective s := by
      intro i k hik
      by_contra hne
      have e := congrFun (congrFun h i) k
      rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at e
      rw [Finset.sum_eq_single (s i)] at e
      · simp only [Matrix.transpose_apply] at e
        rw [hik] at e
        have h1 := hs1 i
        have h2 := hs1 k
        rw [← hik] at h2 e
        have : A i (s i) * A k (s i) * (A i (s i) * A k (s i)) = 1 := by
          linear_combination (A k (s i) * A k (s i)) * h1 + h2
        rw [e, zero_mul] at this
        exact zero_ne_one this
      · intro j _ hj
        rw [hs0 i j hj, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun i => A i (s i), ?_, ?_⟩
    · intro i
      have : (A i (s i) - 1) * (A i (s i) + 1) = 0 := by linear_combination hs1 i
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · intro i j
      simp only [Equiv.ofBijective_apply]
      split_ifs with hj
      · rw [hj]
      · exact hs0 i j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp only [Matrix.transpose_apply, hA]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, Matrix.one_apply_eq]
        rcases hε i with h | h <;> rw [h] <;> norm_num
      · have : σ i ≠ σ k := fun e => hik (σ.injective e)
        rw [if_neg this, mul_zero, Matrix.one_apply_ne hik]
    · intro j _ hj
      rw [hA i j, if_neg hj, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc

end OMA.P299939

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := OMA.P299939.sol
