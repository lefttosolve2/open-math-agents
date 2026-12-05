import OMAStatements.S_mo_164284
import Mathlib

/-!
Take the rank-one kernels K n x y = e_n(x) e_{-n}(y): the operator projects onto the n-th Fourier
mode, so P n a keeps only the coefficient a n. Its Sobolev norm is one term of the series, which
tends to zero for a summable series, while K n 0 0 = 1 for every n.
-/

open Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  have hint : ∀ k : ℤ, ∫ t : OMA.S_mo_164284.Torus, fourier k t ∂AddCircle.haarAddCircle
      = if k = 0 then 1 else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      simp
    · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index hk (by norm_num))
  have hnn : ∀ s a k, 0 ≤ OMA.S_mo_164284.energy s a k := fun s a k =>
    mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _)
  have hen : ∀ (n : ℕ) s (a : ℤ → ℂ) k, OMA.S_mo_164284.energy s
      (fun k : ℤ => if k = (n:ℤ) then a (n:ℤ) else 0) k
      = if k = (n:ℤ) then OMA.S_mo_164284.energy s a (n:ℤ) else 0 := by
    intro n s a k
    unfold OMA.S_mo_164284.energy
    split_ifs with h
    · subst h
      simp
    · simp [h]
  have hval : ∀ (n : ℕ) s (a : ℤ → ℂ), OMA.S_mo_164284.normSq s
      (fun k : ℤ => if k = (n:ℤ) then a (n:ℤ) else 0) = OMA.S_mo_164284.energy s a (n:ℤ) := by
    intro n s a
    unfold OMA.S_mo_164284.normSq
    rw [tsum_eq_single (n:ℤ) (fun k hk => by rw [hen, if_neg hk]), hen, if_pos rfl]
  have hsum : ∀ (n : ℕ) s (a : ℤ → ℂ), OMA.S_mo_164284.Sobolev s
      (fun k : ℤ => if k = (n:ℤ) then a (n:ℤ) else 0) := by
    intro n s a
    unfold OMA.S_mo_164284.Sobolev
    exact summable_of_ne_finset_zero (s := {(n:ℤ)}) (fun k hk => by
      rw [hen, if_neg (by simpa using hk)])
  refine ⟨fun n x y => fourier (n:ℤ) x * fourier (-(n:ℤ)) y,
    fun n a k => if k = (n:ℤ) then a (n:ℤ) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hof : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    simp only [fourier_coe_apply]
    fun_prop
  · intro n u
    beta_reduce
    funext m
    have hk : OMA.S_mo_164284.kernelOp (fun x y => fourier (n:ℤ) x * fourier (-(n:ℤ)) y) u
        = fun x => fourier (n:ℤ) x * fourierCoeff u (n:ℤ) := by
      funext x
      unfold OMA.S_mo_164284.kernelOp
      simp only [mul_assoc, integral_const_mul, fourierCoeff, smul_eq_mul]
    rw [hk]
    show ∫ t, fourier (-m) t • (fourier (n:ℤ) t * fourierCoeff u (n:ℤ))
      ∂AddCircle.haarAddCircle = _
    simp_rw [smul_eq_mul, ← mul_assoc, ← fourier_add]
    rw [integral_mul_const, hint]
    by_cases h : m = (n:ℤ)
    · rw [if_pos (by omega), if_pos h, one_mul]
    · rw [if_neg (by omega), if_neg h, zero_mul]
  · intro n s a ha
    refine ⟨hsum n s a, ?_⟩
    rw [hval]
    exact ha.le_tsum (n:ℤ) (fun k _ => hnn s a k)
  · intro s a ha
    simp only [hval]
    rw [← Nat.cofinite_eq_atTop]
    exact ha.tendsto_cofinite_zero.comp Nat.cast_injective.tendsto_cofinite
  · intro h
    have h1 : (fun n : ℕ => fourier (n:ℤ) (0 : OMA.S_mo_164284.Torus) *
        fourier (-(n:ℤ)) (0 : OMA.S_mo_164284.Torus))
        = fun _ => 1 := by
      funext n
      rw [fourier_eval_zero, fourier_eval_zero, mul_one]
    beta_reduce at h
    rw [h1] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
