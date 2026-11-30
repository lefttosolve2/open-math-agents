import OMAStatements.S_arxiv_2201_00410
import Mathlib

-- Problem: arXiv 2201.00410, Corollary basic_lemma (Chebyshev brackets)
-- Credit: @yhay81
-- Proof: 2 T_k U_a = U_(a+k) + U_(a-k) (induction on k), hence U_(mk-1) = U_(m-1)(T_k) U_(k-1).
-- So the bracket is U_(k-1)(x) U_(k-1)(y) [U_(a-1)(T_k x) U_(b-1)(T_k y) - (x <-> y)], which
-- vanishes under each alternative; alpha = 1, beta = 2 gives 2 U_(k-1)(x) U_(k-1)(y) (T_k y - T_k x).

namespace OMA.PArxiv2201_00410

open Polynomial Polynomial.Chebyshev

theorem TU (a k : ℤ) : 2 * T ℝ k * U ℝ a = U ℝ (a + k) + U ℝ (a - k) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp; ring
  | one =>
    rw [T_one]
    have h := U_add_one ℝ a
    linear_combination -h
  | add_two k ih1 ih2 =>
    have h₁ := U_add_one ℝ (a + (k + 1))
    have h₂ := U_sub_one ℝ (a - (k + 1))
    have h₃ := T_add_two ℝ (k : ℤ)
    rw [h₃]
    have e1 : a + (k + 2) = a + (k + 1) + 1 := by ring
    have e2 : a - (k + 2) = a - (k + 1) - 1 := by ring
    have e3 : a + (k + 1) - 1 = a + k := by ring
    have e4 : a - (k + 1) + 1 = a - k := by ring
    rw [e1, e2]
    rw [e3] at h₁
    rw [e4] at h₂
    linear_combination 2 * (X : ℝ[X]) * ih1 - ih2 - h₁ - h₂
  | neg k ih =>
    rw [T_neg, ih]; ring_nf

theorem comp (k : ℤ) (x : ℝ) : ∀ m : ℕ,
    (U ℝ ((m + 1 : ℤ) * k - 1)).eval x = (U ℝ m).eval ((T ℝ k).eval x) * (U ℝ (k - 1)).eval x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp
    | 1, _ =>
      have := congrArg (Polynomial.eval x) (TU (k - 1) k)
      simp only [eval_mul, eval_add, eval_ofNat] at this
      rw [show (k - 1 - k) = -1 by ring, U_neg_one, eval_zero, add_zero,
        show k - 1 + k = ((1 : ℕ) + 1 : ℤ) * k - 1 by push_cast; ring] at this
      rw [← this]; simp [U_one]
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have := congrArg (Polynomial.eval x) (TU (((m + 1 : ℕ) + 1 : ℤ) * k - 1) k)
      simp only [eval_mul, eval_add, eval_ofNat] at this
      rw [show (((m + 1 : ℕ) + 1 : ℤ) * k - 1 + k) = (((m + 2 : ℕ) : ℤ) + 1) * k - 1 by
          push_cast; ring,
        show (((m + 1 : ℕ) + 1 : ℤ) * k - 1 - k) = ((m : ℕ) + 1 : ℤ) * k - 1 by
          push_cast; ring] at this
      have hU := U_add_two ℝ m
      have hU' := congrArg (Polynomial.eval ((T ℝ k).eval x)) hU
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU'
      push_cast at this h1 h0 hU' ⊢
      rw [h1] at this
      rw [h0] at this
      linear_combination -this - (U ℝ (k - 1)).eval x * hU'

end OMA.PArxiv2201_00410

open Polynomial Polynomial.Chebyshev OMA.PArxiv2201_00410 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  have key : ∀ (α : ℕ) (z : ℝ), 1 ≤ α → (U ℝ ((α : ℤ) * κ - 1)).eval z =
      (U ℝ ((α - 1 : ℕ) : ℤ)).eval ((T ℝ κ).eval z) * (U ℝ ((κ : ℤ) - 1)).eval z := by
    intro α z hα
    have := comp (κ : ℤ) z (α - 1)
    rw [show (((α - 1 : ℕ) : ℤ) + 1) = α by omega] at this
    exact this
  constructor
  · intro h
    have h12 := h 1 2 le_rfl (by norm_num)
    rw [key 1 x le_rfl, key 2 y (by norm_num), key 1 y le_rfl, key 2 x (by norm_num)] at h12
    simp only [Nat.sub_self, Nat.cast_zero, U_zero, eval_one, show (2 - 1 : ℕ) = 1 from rfl,
      Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X] at h12
    have : (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by linear_combination h12 / 2
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  · intro h α β hα hβ
    rw [key α x hα, key β y hβ, key α y hα, key β x hβ]
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
