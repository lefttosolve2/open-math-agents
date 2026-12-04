import OMAStatements.S_arxiv_2004_12605
import Mathlib

/-!
Since z commutes with y, every conjugate of z by a power of y is z, so the
product is z^p. Conjugation by x is a homomorphism and x⁻¹ y⁻¹ x = z y⁻¹, so
x⁻¹ (y^p)⁻¹ x = (z y⁻¹)^p = z^p (y^p)⁻¹, whence [x, y^p] = z^p.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p _ x y z t conjugates hc
  have hz : ∀ i : ℕ, (y ^ i)⁻¹ * z * y ^ i = z := fun i => by
    rw [mul_assoc, (hc.pow_right i).eq, inv_mul_cancel_left]
  have hconj : conjugates = z ^ p := by
    show ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ p
    simp only [hz, List.map_const', List.length_range, List.prod_replicate]
  have h1 : x⁻¹ * y⁻¹ * x = z * y⁻¹ := by
    show _ = OMA.S_arxiv_2004_12605.rightCommutator x y * y⁻¹
    rw [OMA.S_arxiv_2004_12605.rightCommutator, mul_inv_cancel_right]
  have h2 : ∀ n : ℕ, x⁻¹ * y⁻¹ ^ n * x = (x⁻¹ * y⁻¹ * x) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
  have h3 : OMA.S_arxiv_2004_12605.rightCommutator x t = z ^ p := by
    show x⁻¹ * (y ^ p)⁻¹ * x * y ^ p = z ^ p
    rw [← inv_pow, h2, h1, hc.inv_right.mul_pow, inv_pow, inv_mul_cancel_right]
  rw [hconj]
  exact ⟨h3, rfl⟩
