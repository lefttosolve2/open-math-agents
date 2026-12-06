import OMAStatements.S_mo_164284
import Mathlib

/-!
# Proof of MathOverflow 164284 (Convergence of Schwartz kernels)

We take the rank-one smooth kernel family `K n x y = fourier n x * fourier (-n) y` on the unit
circle `Torus = AddCircle (1 : ℝ)` and the corresponding spectral projection
`P n a k = if k = (n : ℤ) then a n else 0`:
1. The lift `(z.1, z.2) ↦ exp (2πi n z.1) * exp (-2πi n z.2)` is smooth (`ContDiff ℝ ⊤`).
2. `kernelOp (K n) u = fun x => fourierCoeff u n * fourier n x`, whose Fourier coefficients equal
   `P n (fourierCoeff u)`.
3. On each Fourier Sobolev space, `energy s (P n a)` is supported at the single mode `k = n`, so
   `normSq s (P n a) = energy s a n ≤ normSq s a`, and `energy s a n → 0` as `n → ∞` by
   summability.
4. Yet on the diagonal, `K n 0 0 = 1` for every `n`, so `K n 0 0` does not tend to `0`.
-/

namespace OMA.P_mo_164284

open OMA.S_mo_164284 Filter Topology MeasureTheory

private noncomputable def K_seq (n : ℕ) (x y : Torus) : ℂ :=
  (fourier (n : ℤ) x : ℂ) * fourier (-(n : ℤ)) y

private noncomputable def P_seq (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = (n : ℤ) then a (n : ℤ) else 0

private lemma energy_nonneg (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : 0 ≤ energy s a k :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

private lemma K_seq_contDiff (n : ℕ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => K_seq n (z.1 : Torus) (z.2 : Torus)) := by
  have heq : (fun z : ℝ × ℝ => K_seq n (z.1 : Torus) (z.2 : Torus)) =
      fun z : ℝ × ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * (z.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ)) * (z.2 : ℂ)) := by
    ext z
    unfold K_seq
    rw [fourier_coe_apply, fourier_coe_apply]
    simp
  rw [heq]
  refine ContDiff.mul ?_ ?_
  · refine Complex.contDiff_exp.comp ?_
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  · refine Complex.contDiff_exp.comp ?_
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)

private lemma fourier_ortho (n k : ℤ) :
    ∫ x : Torus, (fourier (-k) x : ℂ) * fourier n x ∂AddCircle.haarAddCircle =
      if k = n then 1 else 0 := by
  have hfourier : fourierCoeff (fun x : Torus => (fourier n x : ℂ)) k =
      if k = n then 1 else 0 := by
    rw [fourierCoeff_fourier]
    simp [Pi.single_apply, eq_comm]
  simpa [fourierCoeff, smul_eq_mul] using hfourier

private lemma fourierCoeff_kernelOp (n : ℕ) (u : Torus → ℂ) :
    fourierCoeff (kernelOp (K_seq n) u) = P_seq n (fourierCoeff u) := by
  have hkern : kernelOp (K_seq n) u =
      fun x : Torus => fourierCoeff u (n : ℤ) * fourier (n : ℤ) x := by
    ext x
    simp only [kernelOp, K_seq, mul_assoc]
    rw [MeasureTheory.integral_const_mul, mul_comm]
    simp only [fourierCoeff, smul_eq_mul]
  ext k
  rw [hkern]
  change ∫ x : Torus, (fourier (-k) x : ℂ) * (fourierCoeff u (n : ℤ) * fourier (n : ℤ) x)
      ∂AddCircle.haarAddCircle = P_seq n (fourierCoeff u) k
  have hrw : (fun x : Torus => (fourier (-k) x : ℂ) * (fourierCoeff u (n : ℤ) * fourier (n : ℤ) x)) =
      fun x : Torus => fourierCoeff u (n : ℤ) * (fourier (-k) x * fourier (n : ℤ) x) := by
    ext x; ring
  rw [hrw, MeasureTheory.integral_const_mul, fourier_ortho]
  simp only [P_seq]
  split_ifs <;> simp

private lemma normSq_P_seq (n : ℕ) (s : ℝ) (a : ℤ → ℂ) :
    Sobolev s (P_seq n a) ∧ normSq s (P_seq n a) = energy s a (n : ℤ) := by
  have heq : energy s (P_seq n a) = fun k => if k = (n : ℤ) then energy s a (n : ℤ) else 0 := by
    ext k
    by_cases hk : k = (n : ℤ)
    · simp [energy, P_seq, hk]
    · simp [energy, P_seq, hk]
  have hsum : Summable (energy s (P_seq n a)) := by
    rw [heq]
    refine summable_of_ne_finset_zero (s := {(n : ℤ)}) fun k hk => ?_
    simp [Finset.mem_singleton.not.mp hk]
  refine ⟨hsum, ?_⟩
  simp only [normSq, heq]
  rw [tsum_eq_single (n : ℤ)]
  · simp
  · intro k hk; simp [hk]

theorem proof_main :
    ∃ (K : ℕ → Torus → Torus → ℂ) (P : ℕ → (ℤ → ℂ) → (ℤ → ℂ)),
      (∀ n, ContDiff ℝ ⊤ (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus))) ∧
      (∀ n u, fourierCoeff (kernelOp (K n) u) = P n (fourierCoeff u)) ∧
      (∀ n s a, Sobolev s a → Sobolev s (P n a) ∧ normSq s (P n a) ≤ normSq s a) ∧
      (∀ s a, Sobolev s a → Tendsto (fun n => normSq s (P n a)) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n => K n 0 0) atTop (𝓝 0) := by
  refine ⟨K_seq, P_seq, K_seq_contDiff, fourierCoeff_kernelOp, ?_, ?_, ?_⟩
  · intro n s a hsa
    obtain ⟨hsP, hnorm⟩ := normSq_P_seq n s a
    refine ⟨hsP, ?_⟩
    rw [hnorm, normSq]
    exact hsa.le_tsum (n : ℤ) fun j _ => energy_nonneg s a j
  · intro s a hsa
    have hnorm : (fun n : ℕ => normSq s (P_seq n a)) = fun n : ℕ => energy s a (n : ℤ) := by
      ext n; exact (normSq_P_seq n s a).2
    rw [hnorm]
    exact (hsa.comp_injective Nat.cast_injective).tendsto_atTop_zero
  · have hzero : (fun n : ℕ => K_seq n 0 0) = fun _ => (1 : ℂ) := by
      ext n
      change K_seq n ((0 : ℝ) : Torus) ((0 : ℝ) : Torus) = 1
      simp [K_seq]
    rw [hzero, tendsto_const_nhds_iff]
    exact one_ne_zero

end OMA.P_mo_164284

theorem OMA.solution : type_of% @OMA.S_mo_164284.main := @OMA.P_mo_164284.proof_main
