import OMAStatements.S_arxiv_2004_12605
import Mathlib

open OMA.S_arxiv_2004_12605

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p _ x y z t conj hzy
  have hz : z = x⁻¹ * y⁻¹ * x * y := rfl
  have key : ∀ n : ℕ, x⁻¹ * (y ^ n)⁻¹ * x * y ^ n = z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : Commute z (y ^ n) := hzy.pow_right n
      calc x⁻¹ * (y ^ (n + 1))⁻¹ * x * y ^ (n + 1)
          = x⁻¹ * (y ^ n)⁻¹ * x * (z * y ^ n) := by rw [hz]; group
        _ = x⁻¹ * (y ^ n)⁻¹ * x * (y ^ n * z) := by rw [hc.eq]
        _ = z ^ n * z := by rw [← ih]; group
        _ = z ^ (n + 1) := (pow_succ z n).symm
  have hconj : conj = z ^ p := by
    have : ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i) = (List.range p).map fun _ => z := by
      apply List.map_congr_left
      intro i _
      rw [mul_assoc, (hzy.pow_right i).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    show ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ p
    rw [this, List.map_const', List.prod_replicate, List.length_range]
  refine ⟨?_, hconj⟩
  rw [hconj]
  exact key p
