import OMAReductions.R_mo_383477_R1

/-!
MathOverflow 383477, discrete Green identity. Credit: @SimonkingCat.

The discrete Wronskian is constant on each side of the point source. Both tails
vanish because its two factors are square-summable. Its jump is therefore zero.
-/
open Filter OMA.S_mo_383477
open scoped Topology ENNReal
namespace DiscreteGreenIdentity

private theorem coord_vanishes (u : H) : Tendsto (fun n : ℤ => u n) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (lp.hasSum_single (p := 2) (by norm_num) u).summable.tendsto_cofinite_zero
  simpa only [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_zero] using h.norm

/-- A homogeneous square-summable solution vanishes at every site admitting a
square-summable Green column. The jump of the discrete Wronskian is its value there. -/
private theorem zero_at_source (v : ℤ → ℂ) (m : ℤ) (u g : H)
    (hu : ∀ n, shifted v 0 u n = 0)
    (hg : ∀ n, shifted v 0 g n = (lp.single 2 m (1 : ℂ) : H) n) :
    u m = 0 := by
  let W (n : ℤ) : ℂ := u n * g (n + 1) - u (n + 1) * g n
  have hdiff (n : ℤ) :
      W n - W (n - 1) = u n * shifted v 0 g n - g n * shifted v 0 u n := by
    simp only [W, shifted, sub_zero, sub_add_cancel]
    ring
  have step {n : ℤ} (hm : n ≠ m) : W n = W (n - 1) := by
    apply sub_eq_zero.mp
    rw [hdiff, hu, hg, lp.single_apply_ne 2 m 1 hm, mul_zero, mul_zero, sub_zero]
  have jump : W m - W (m - 1) = u m := by
    rw [hdiff, hu, hg, lp.single_apply_self, mul_one, mul_zero, sub_zero]
  have tr : Function.Injective (fun n : ℤ => n + 1) := by intro x y h; dsimp at h; omega
  have hW : Tendsto W cofinite (𝓝 0) := by
    have h := ((coord_vanishes u).mul ((coord_vanishes g).comp tr.tendsto_cofinite)).sub
      (((coord_vanishes u).comp tr.tendsto_cofinite).mul (coord_vanishes g))
    simpa [W, Function.comp_def] using h
  have pos (k : ℕ) : W (m + (k : ℤ)) = W m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (n := m + ((k + 1 : ℕ) : ℤ)) (by omega)
      exact h.trans ((congrArg W (show m + ((k + 1 : ℕ) : ℤ) - 1 = m + (k : ℤ) by omega)).trans ih)
  have neg (k : ℕ) : W (m - 1 - (k : ℤ)) = W (m - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (n := m - 1 - (k : ℤ)) (by omega)
      rw [show m - 1 - (k + 1 : ℕ) = m - 1 - (k : ℤ) - 1 by omega]
      exact h.symm.trans ih
  have vanish_of_constant_ray (a : ℤ) (f : ℕ → ℤ) (hf : Function.Injective f)
      (hc : ∀ k, W (f k) = W a) : W a = 0 := by
    have hlim : Tendsto (fun k => W (f k)) (atTop : Filter ℕ) (𝓝 0) :=
      (hW.comp hf.tendsto_cofinite).mono_left atTop_le_cofinite
    have he : (fun k => W (f k)) = fun _ : ℕ => W a := funext hc
    rw [he] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hr := vanish_of_constant_ray m (fun k => m + (k : ℤ))
    (by intro x y h; dsimp at h; omega) pos
  have hl := vanish_of_constant_ray (m - 1) (fun k => m - 1 - (k : ℤ))
    (by intro x y h; dsimp at h; omega) neg
  simpa [hr, hl] using jump.symm

end DiscreteGreenIdentity

theorem OMA.solution : OMA.R_mo_383477_R1.H2 :=
  DiscreteGreenIdentity.zero_at_source
