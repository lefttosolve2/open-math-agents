import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217

namespace OMA.P_arxiv_2109_08217

/-- One step: `x_{n+2} + x_n = K(x_n, x_{n+1}) x_{n+1}`. -/
theorem step {F : Type*} [Field F] (x : ℤ → F) (hx : ∀ n, x n ≠ 0)
    (hrec : ∀ n, x (n + 2) * x n = x (n + 1) ^ 2 + 1) (n : ℤ) :
    x (n + 2) + x n = K (x n) (x (n + 1)) * x (n + 1) := by
  have a := hx n
  have b := hx (n + 1)
  unfold K
  field_simp
  linear_combination hrec n

/-- Invariance: `K(x_{n+1}, x_{n+2}) = K(x_n, x_{n+1})`. -/
theorem invariant {F : Type*} [Field F] (x : ℤ → F) (hx : ∀ n, x n ≠ 0)
    (hrec : ∀ n, x (n + 2) * x n = x (n + 1) ^ 2 + 1) (n : ℤ) :
    K (x (n + 1)) (x (n + 2)) = K (x n) (x (n + 1)) := by
  have a := hx n
  have b := hx (n + 1)
  have c := hx (n + 2)
  have e := step x hx hrec n
  have r := hrec n
  have key : K (x n) (x (n + 1)) * x (n + 1) * x (n + 2) =
      x (n + 2) ^ 2 + x (n + 1) ^ 2 + 1 := by
    rw [← e]; linear_combination r
  unfold K at key ⊢
  field_simp at key ⊢
  linear_combination -key

end OMA.P_arxiv_2109_08217

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx hrec
  have h1 := OMA.P_arxiv_2109_08217.step x hx hrec
  have h2 := OMA.P_arxiv_2109_08217.invariant x hx hrec
  have h3 : ∀ n, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    induction n using Int.inductionOn' (b := 1) with
    | zero => norm_num
    | succ k _ ih =>
      have := h2 k
      rw [show k + 1 + 1 = k + 2 by ring, this, ih]
    | pred k _ ih =>
      have := h2 (k - 1)
      rw [show k - 1 + 1 = k by ring, show k - 1 + 2 = k + 1 by ring] at this
      rw [show k - 1 + 1 = k by ring, ← this, ih]
  refine ⟨h3, fun n => ?_⟩
  rw [← h3 n]
  linear_combination h1 n
