import OMAStatements.S_mo_448902
import Mathlib

/-!
From an approximation within 1 we get a bound B for f on D; a close enough approximation r
is then also bounded by B (ultrametric inequality), and f ^ n - r ^ n = S * (f - r) where the
geometric sum S has norm at most B ^ (n - 1) by the ultrametric bound for finite sums.
The approximant r ^ n is the rational function p ^ n / q ^ n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n _ hf ε hε
  obtain ⟨p₁, q₁, -, ⟨C₁, hC₁⟩, h₁⟩ := hf 1 one_pos
  have hB1 : 1 ≤ |C₁| + 1 := by have := abs_nonneg C₁; linarith
  have hB0 : 0 < |C₁| + 1 := by linarith
  have hfB : ∀ x ∈ D, ‖f x‖ ≤ |C₁| + 1 := by
    intro x hx
    have h1 : ‖f x - p₁.eval x / q₁.eval x‖ < 1 := h₁ x hx
    have h2 : ‖p₁.eval x / q₁.eval x‖ ≤ C₁ := hC₁ x hx
    have h3 := norm_add_le (f x - p₁.eval x / q₁.eval x) (p₁.eval x / q₁.eval x)
    rw [sub_add_cancel] at h3
    have := le_abs_self C₁
    linarith
  have hε'0 : 0 < min 1 (ε / (|C₁| + 1) ^ (n - 1)) :=
    lt_min one_pos (div_pos hε (pow_pos hB0 _))
  obtain ⟨p, q, hq, -, h⟩ := hf _ hε'0
  have hε'1 : min 1 (ε / (|C₁| + 1) ^ (n - 1)) ≤ 1 := min_le_left _ _
  have hε'2 : min 1 (ε / (|C₁| + 1) ^ (n - 1)) * (|C₁| + 1) ^ (n - 1) ≤ ε :=
    (le_div_iff₀ (pow_pos hB0 _)).mp (min_le_right _ _)
  have hrB : ∀ x ∈ D, ‖p.eval x / q.eval x‖ ≤ |C₁| + 1 := by
    intro x hx
    have h1 : ‖f x - p.eval x / q.eval x‖ < min 1 (ε / (|C₁| + 1) ^ (n - 1)) := h x hx
    have h3 := IsUltrametricDist.norm_add_le_max (p.eval x / q.eval x - f x) (f x)
    rw [sub_add_cancel, norm_sub_rev] at h3
    exact h3.trans (max_le (by linarith) (hfB x hx))
  refine ⟨p ^ n, q ^ n, ?_, ⟨(|C₁| + 1) ^ n, ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · intro x hx
    show ‖(p ^ n).eval x / (q ^ n).eval x‖ ≤ (|C₁| + 1) ^ n
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrB x hx) n
  · intro x hx
    show ‖f x ^ n - (p ^ n).eval x / (q ^ n).eval x‖ < ε
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow, ← geom_sum₂_mul, norm_mul]
    have hab : ‖f x - p.eval x / q.eval x‖ < min 1 (ε / (|C₁| + 1) ^ (n - 1)) := h x hx
    have ha := hfB x hx
    have hb := hrB x hx
    have hS : ‖∑ i ∈ Finset.range n, f x ^ i * (p.eval x / q.eval x) ^ (n - 1 - i)‖
        ≤ (|C₁| + 1) ^ (n - 1) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hB0.le _)
        fun i hi => ?_
      rw [norm_mul, norm_pow, norm_pow]
      have hi' : i + (n - 1 - i) = n - 1 := by rw [Finset.mem_range] at hi; omega
      calc ‖f x‖ ^ i * ‖p.eval x / q.eval x‖ ^ (n - 1 - i)
          ≤ (|C₁| + 1) ^ i * (|C₁| + 1) ^ (n - 1 - i) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha i)
              (pow_le_pow_left₀ (norm_nonneg _) hb _) (pow_nonneg (norm_nonneg _) _)
              (pow_nonneg hB0.le _)
        _ = (|C₁| + 1) ^ (n - 1) := by rw [← pow_add, hi']
    calc ‖∑ i ∈ Finset.range n, f x ^ i * (p.eval x / q.eval x) ^ (n - 1 - i)‖
          * ‖f x - p.eval x / q.eval x‖
        ≤ (|C₁| + 1) ^ (n - 1) * ‖f x - p.eval x / q.eval x‖ :=
          mul_le_mul_of_nonneg_right hS (norm_nonneg _)
      _ < (|C₁| + 1) ^ (n - 1) * min 1 (ε / (|C₁| + 1) ^ (n - 1)) :=
          mul_lt_mul_of_pos_left hab (pow_pos hB0 _)
      _ ≤ ε := by rw [mul_comm]; exact hε'2
