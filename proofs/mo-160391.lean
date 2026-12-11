import OMAStatements.S_mo_160391
import Mathlib

/-!
The entire functions F_n(z) = exp(-z^2 - n (z + 1)) all take the value exp(-1) at -1.
On the sector, re(z^2) is at least (7/25) |z|^2 and re z > 0, so
exp(eps |z|) |F_n(z)| is at most exp(eps^2 - n): the restrictions are sector tests
that vanish in decay. A functional L as in the statement would give
exp(-1) = L(f_n) -> 0, which is absurd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  rintro ⟨L, hL1, hL2⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ → ℂ,
      ∀ n z, F n z = Complex.exp (-(z ^ 2) - (n : ℂ) * (z + 1)) := ⟨_, fun _ _ => rfl⟩
  have hd : ∀ n, Differentiable ℂ (F n) := by
    intro n
    have h : F n = fun z => Complex.exp (-(z ^ 2) - (n : ℂ) * (z + 1)) := funext (hF n)
    rw [h]
    fun_prop
  have key : ∀ (n : ℕ) (ε : ℝ) (z : ℂ), z ∈ OMA.S_mo_160391.sector →
      Real.exp (ε * ‖z‖) * ‖F n z‖ ≤ Real.exp (ε ^ 2 - n) := by
    intro n ε z hz
    have h : ‖z‖ < (5 / 4 : ℝ) * z.re := hz
    have hre : (-(z ^ 2) - (n : ℂ) * (z + 1)).re =
        -(z.re * z.re - z.im * z.im) - (n : ℝ) * (z.re + 1) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.mul_re, sq, Complex.mul_re, Complex.add_re,
        Complex.one_re, Complex.natCast_re, Complex.natCast_im]
      ring
    rw [hF, Complex.norm_exp, hre, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    have ht2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : ‖z‖ * ‖z‖ ≤ (5 / 4 * z.re) * (5 / 4 * z.re) :=
      mul_self_le_mul_self h0 h.le
    have hx : 0 ≤ z.re := by linarith
    have hnx : 0 ≤ (n : ℝ) * z.re := mul_nonneg (Nat.cast_nonneg n) hx
    nlinarith [sq_nonneg (ε - ‖z‖ / 2), mul_self_nonneg z.re]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → OMA.S_mo_160391.SectorTest,
      ∀ (n : ℕ) (z : OMA.S_mo_160391.sector), (f n).value z = F n z :=
    ⟨fun n => ⟨fun z => F n z, ⟨F n, (hd n).differentiableOn, fun _ => rfl⟩,
      fun ε _ => ⟨Real.exp (ε ^ 2 - n), fun z => key n ε z z.2⟩⟩, fun _ _ => rfl⟩
  have hv : OMA.S_mo_160391.VanishesInDecay f := by
    intro ε _ δ hδ
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (ε ^ 2 - Real.log δ)] with n hn z
    rw [hf n z]
    exact lt_of_le_of_lt (key n ε z z.2)
      ((Real.exp_lt_exp.2 (by linarith)).trans_eq (Real.exp_log hδ))
  have h1 := hL1 f hv
  have h2 : ∀ n, L (f n) = Complex.exp (-1) := by
    intro n
    rw [hL2 (F n) (f n) (hd n) (hf n), hF]
    congr 1
    ring
  have h3 : Filter.Tendsto (fun n => L (f n)) Filter.atTop (nhds (Complex.exp (-1))) := by
    simp only [h2]
    exact tendsto_const_nhds
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique h3 h1)
