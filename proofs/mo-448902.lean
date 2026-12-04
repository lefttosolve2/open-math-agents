import OMAStatements.S_mo_448902

open Polynomial

namespace OMA.X_mo_448902

theorem powbound {K : Type*} [NormedField K] (a b : K) (N : ℝ) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N)
    (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * N ^ (n - 1) * ‖a - b‖ := by
  have hN : 0 ≤ N := (norm_nonneg _).trans ha
  rw [← (Commute.all a b).mul_geom_sum₂ n, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖
      ≤ ∑ i ∈ Finset.range n, ‖a ^ i * b ^ (n - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, N ^ (n - 1) := Finset.sum_le_sum fun i hi => by
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i + (n - 1 - i) = n - 1 := by have := Finset.mem_range.1 hi; omega
        calc ‖a‖ ^ i * ‖b‖ ^ (n - 1 - i) ≤ N ^ i * N ^ (n - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha i)
                (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
          _ = N ^ (n - 1) := by rw [← pow_add, hi']
    _ = n * N ^ (n - 1) := by simp

end OMA.X_mo_448902

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf ε hε
  obtain ⟨p0, q0, _, ⟨C0, hC0⟩, happ0⟩ := hf 1 one_pos
  have hfN : ∀ x ∈ D, ‖f x‖ ≤ |C0| + 1 := by
    intro x hx
    have h1 := happ0 x hx
    have h2 := (hC0 x hx).trans (le_abs_self C0)
    calc ‖f x‖ = ‖(f x - p0.eval x / q0.eval x) + p0.eval x / q0.eval x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - p0.eval x / q0.eval x‖ + ‖p0.eval x / q0.eval x‖ := norm_add_le _ _
      _ ≤ |C0| + 1 := by linarith
  set N : ℝ := |C0| + 2 with hNdef
  set L : ℝ := n * N ^ (n - 1) with hL
  have hL0 : 0 ≤ L := by positivity
  set δ : ℝ := min 1 (ε / (L + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨p, q, hq, ⟨C, hC⟩, happ⟩ := hf δ hδpos
  refine ⟨p ^ n, q ^ n, ?_, ?_, ?_⟩
  · intro x hx; rw [eval_pow]; exact pow_ne_zero _ (hq x hx)
  · refine ⟨|C| ^ n, fun x hx => ?_⟩
    simp only [eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC x hx).trans (le_abs_self C)) n
  · intro x hx
    simp only [eval_pow, ← div_pow]
    set R := p.eval x / q.eval x
    have h1 : ‖f x - R‖ < δ := happ x hx
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (L + 1) := min_le_right _ _
    have hfx : ‖f x‖ ≤ N := by have := hfN x hx; linarith
    have hR : ‖R‖ ≤ N := by
      calc ‖R‖ = ‖f x - (f x - R)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f x‖ + ‖f x - R‖ := norm_sub_le _ _
        _ ≤ N := by have := hfN x hx; linarith
    have hb := OMA.X_mo_448902.powbound (f x) R N hfx hR n
    have hlt : L * ‖f x - R‖ ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (h1.le.trans hδ2) hL0
    have hlt2 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
