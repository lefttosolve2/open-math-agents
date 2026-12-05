import OMAStatements.S_mo_53067
import Mathlib
open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53067.main) := by
  rintro ⟨m,r,P,c,hm,hmono,hr,hc,hs,hl⟩
  let a (i : ℕ) := r i / ((-(1:ℝ) - m i ^ 2 : ℝ) : ℂ)
  let S (n : ℕ) := ∑ i ∈ Finset.range n, a i
  have hS : Tendsto S atTop (𝓝 (P 1)) := hs 1 zero_lt_one
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hS 1 zero_lt_one
  let B := (∑ i ∈ Finset.range N, ‖S i‖) + ‖P 1‖ + 1
  have hB (n : ℕ) : ‖S n‖ ≤ B := by
    by_cases h : n < N
    · have hh := Finset.single_le_sum (f := fun i => ‖S i‖) (fun i _ => norm_nonneg _) (Finset.mem_range.mpr h)
      dsimp [B]; linarith [norm_nonneg (P 1)]
    · have hh := hN n (by omega)
      rw [dist_eq_norm] at hh
      have he := norm_add_le (S n - P 1) (P 1)
      rw [sub_add_cancel] at he
      dsimp [B]; linarith [Finset.sum_nonneg (s := Finset.range N) (fun i _ => norm_nonneg (S i))]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound (x : ℝ) (hx : 1 ≤ x) : ‖P x‖ ≤ 2*B := by
    let w (i : ℕ) := (1 + m i ^ 2) / (x + m i ^ 2)
    have hd (i : ℕ) : 0 < x + m i ^ 2 := by linarith [sq_nonneg (m i)]
    have hw (i : ℕ) : 0 ≤ w i := div_nonneg (by positivity) (hd i).le
    have hu (i : ℕ) : w i ≤ 1 := (div_le_one (hd i)).2 (by linarith)
    have hinc (i : ℕ) : w i ≤ w (i+1) := by
      apply (div_le_div_iff₀ (hd i) (hd (i+1))).2
      have he : m i ^ 2 ≤ m (i+1) ^ 2 := pow_le_pow_left₀ (hm i).le (hmono (Nat.lt_succ_self i)).le 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr he)]
    let T (n : ℕ) := ∑ i ∈ Finset.range n, a i * (w i : ℂ)
    have key (n : ℕ) : ‖T n - S n * (w n : ℂ)‖ ≤ B * w n := by
      induction n with
      | zero => simpa [T,S] using mul_nonneg hB0 (hw 0)
      | succ n ih =>
        have eqn : T (n+1) - S (n+1) * (w (n+1) : ℂ) = (T n - S n * (w n : ℂ)) + S (n+1) * ((w n : ℂ) - (w (n+1) : ℂ)) := by simp only [T,S,Finset.sum_range_succ]; ring
        rw [eqn]
        apply (norm_add_le _ _).trans
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hinc n))]
        nlinarith [mul_le_mul_of_nonneg_right (hB (n+1)) (sub_nonneg.mpr (hinc n))]
    have hT (n : ℕ) : ‖T n‖ ≤ 2 * B := by
      have he := norm_add_le (T n - S n * (w n : ℂ)) (S n * (w n : ℂ))
      rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n)] at he
      nlinarith [key n, mul_le_mul_of_nonneg_right (hB n) (hw n), mul_le_mul_of_nonneg_left (hu n) hB0]
    have heq (i : ℕ) : r i / ((-x - m i ^ 2 : ℝ) : ℂ) = a i * (w i : ℂ) := by
      dsimp [a,w]
      rw [show -x - m i ^2 = -(x + m i ^2) by ring, show -(1:ℝ) - m i ^2 = -(1 + m i ^2) by ring, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_neg]
      have h1 : ((1 + m i ^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have h2 : ((x + m i ^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
      field_simp
    apply le_of_tendsto ((hs x (by linarith)).norm)
    apply Eventually.of_forall
    intro n
    simpa only [heq] using (show ‖∑ i ∈ Finset.range n, a i * (w i : ℂ)‖ ≤ 2 * B from hT n)
  have hz : Tendsto (fun x : ℝ => P x / (Real.log x : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ((tendsto_const_nhds (x := 2*B)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by linarith))]
    exact div_le_div_of_nonneg_right (hbound x (by linarith)) (Real.log_nonneg (by linarith))
  exact hc (tendsto_nhds_unique hl hz)
