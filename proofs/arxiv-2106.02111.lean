import OMAStatements.S_arxiv_2106_02111
import Mathlib
open Matrix

theorem OMA.key (n : ℕ) (hn : 0 < n) (a b β γ : ℝ) (h1 : b - β ≠ 0)
    (h2 : a * (b + ((n:ℝ) - 1) * β) - (n:ℝ) * γ ^ 2 ≠ 0) :
    IsUnit (Matrix.fromBlocks (fun (_ : Unit) (_ : Unit) => a) (fun (_ : Unit) (_ : Fin n) => γ)
      (fun (_ : Fin n) (_ : Unit) => γ) (fun i j : Fin n => if i = j then b else β)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have hu : (Matrix.fromBlocks (fun (_ : Unit) (_ : Unit) => a) (fun (_ : Unit) (_ : Fin n) => γ)
      (fun (_ : Fin n) (_ : Unit) => γ) (fun i j : Fin n => if i = j then b else β)) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  set u := v - w with hudef
  set x := u (Sum.inl ())
  set S := ∑ j, u (Sum.inr j) with hS
  have e0 : a * x + γ * S = 0 := by
    have := congrFun hu (Sum.inl ())
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂] at this
    rw [Finset.mul_sum]; exact this
  have ei : ∀ i, γ * x + (b - β) * u (Sum.inr i) + β * S = 0 := by
    intro i
    have := congrFun hu (Sum.inr i)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] at this
    have hs : ∑ j, (if i = j then b else β) * u (Sum.inr j)
        = ∑ j, ((b - β) * (if i = j then u (Sum.inr j) else 0) + β * u (Sum.inr j)) := by
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq] at hs
    simp only [Finset.mem_univ, if_true] at hs
    rw [← hS] at hs
    have h' : γ * x + ∑ j, (if i = j then b else β) * u (Sum.inr j) = 0 := this
    linarith [h', hs]
  set Y := -(γ * x + β * S) / (b - β) with hY
  have hy : ∀ i, u (Sum.inr i) = Y := by
    intro i; rw [hY, eq_div_iff h1]; linarith [ei i]
  have hSY : S = n * Y := by
    rw [hS]; simp [hy]
  rw [hSY] at e0
  have hY0 : Y = 0 := by
    have : (a * (b + ((n:ℝ) - 1) * β) - (n:ℝ) * γ ^ 2) * Y = 0 := by
      have := ei ⟨0, hn⟩
      rw [hy, hSY] at this
      linear_combination a * this - γ * e0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  have hx0 : x = 0 := by
    have : (a * (b + ((n:ℝ) - 1) * β) - (n:ℝ) * γ ^ 2) * x = 0 := by
      have := ei ⟨0, hn⟩
      rw [hy, hSY] at this
      linear_combination (b + ((n:ℝ) - 1) * β) * e0 - n * γ * this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  have hu0 : u = 0 := by
    funext k
    rcases k with ⟨⟩ | i
    · exact hx0
    · rw [hy, hY0]; rfl
  exact sub_eq_zero.1 hu0

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα hc ht0 ht1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hα1 : 0 < 1 - α := by nlinarith
  have hcp : 0 < 1 - 2 * (d:ℝ) * α := by linarith
  have h1 : α * (1 - (1 - 2 * (d:ℝ) * α) * t) - α ^ 2 / (1 - α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t) ≠ 0 := by
    have e : α * (1 - (1 - 2 * (d:ℝ) * α) * t) - α ^ 2 / (1 - α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t)
        = α * (1 - 2 * (d:ℝ) * α) * (1 - t) / (1 - α) := by
      field_simp; ring
    rw [e]
    have : 0 < 1 - t := by linarith
    positivity
  have h2 : 2 * (d:ℝ) * (1 - 2 * (d:ℝ) * α) ^ 2 * (1 - α * t) / (1 - α) *
      (α * (1 - (1 - 2 * (d:ℝ) * α) * t) + (((2 * d : ℕ) : ℝ) - 1) * (α ^ 2 / (1 - α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t)))
      - ((2 * d : ℕ) : ℝ) * (α / (1 - α) * (1 - 2 * (d:ℝ) * α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t)) ^ 2 ≠ 0 := by
    have e : 2 * (d:ℝ) * (1 - 2 * (d:ℝ) * α) ^ 2 * (1 - α * t) / (1 - α) *
      (α * (1 - (1 - 2 * (d:ℝ) * α) * t) + (((2 * d : ℕ) : ℝ) - 1) * (α ^ 2 / (1 - α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t)))
      - ((2 * d : ℕ) : ℝ) * (α / (1 - α) * (1 - 2 * (d:ℝ) * α) * (2 * (d:ℝ) - 1 + (1 - 2 * (d:ℝ) * α) * t)) ^ 2
        = 2 * α * (d:ℝ) * (1 - 2 * (d:ℝ) * α) ^ 2 * (1 - t) / (1 - α) := by
      push_cast
      field_simp; ring
    rw [e]
    have : 0 < 1 - t := by linarith
    have : (0:ℝ) < d := by linarith
    positivity
  exact OMA.key (2 * d) (by omega) _ _ _ _ h1 h2
