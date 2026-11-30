import OMAStatements.S_mo_397485

open Matrix
open scoped ComplexOrder ComplexConjugate

-- Expand the exponential of the Gram kernel using the Schur product theorem.
-- This is the approach cited in https://mathoverflow.net/questions/397485/vacuum-state-generating-functional
private theorem exp_gram_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (z : Fin n → H) (b : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, conj (b i) * Complex.exp (inner ℂ (z i) (z j) / 2) * b j := by
  let G : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℝ) • Matrix.gram ℂ z
  have hG : ∀ i j, G i j = inner ℂ (z i) (z j) / 2 := by
    intro i j
    change (1 / 2 : ℝ) • inner ℂ (z i) (z j) = _
    rw [Complex.real_smul]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  have hpow (m : ℕ) : (Matrix.of fun i j => (G i j) ^ m).PosSemidef := by
    induction m with
    | zero =>
      have heq : (Matrix.of fun i j => (G i j) ^ 0) =
          Matrix.gram ℂ (fun _ : Fin n => (1 : ℂ)) := by
        ext i j
        simp
      rw [heq]
      exact Matrix.posSemidef_gram ℂ _
    | succ m ih =>
      have hp : G.PosSemidef := (Matrix.posSemidef_gram ℂ z).smul (by norm_num)
      have heq : (Matrix.of fun i j => (G i j) ^ (m + 1)) =
          (Matrix.of fun i j => (G i j) ^ m).hadamard G := by
        ext i j
        simp [Matrix.hadamard_apply, pow_succ]
      rw [heq]
      exact ih.hadamard hp
  let term := fun (i j : Fin n) (m : ℕ) => conj (b i) * (G i j ^ m / m.factorial) * b j
  have hs (i j : Fin n) :
      HasSum (term i j) (conj (b i) * Complex.exp (G i j) * b j) := by
    simpa only [term, Complex.exp_eq_exp_ℂ] using
      (((NormedSpace.expSeries_div_hasSum_exp (G i j)).mul_left (conj (b i))).mul_right (b j))
  simp_rw [← hG]
  rw [← (hasSum_sum fun i _ => hasSum_sum fun j _ => hs i j).tsum_eq]
  apply tsum_nonneg
  intro m
  have hp : (Matrix.of fun i j => G i j ^ m / (m.factorial : ℂ)).PosSemidef := by
    convert (hpow m).smul (show 0 ≤ (m.factorial : ℝ)⁻¹ by positivity) using 1
    ext i j
    simp [Algebra.smul_def, div_eq_mul_inv, mul_comm]
  have h := hp.dotProduct_mulVec_nonneg b
  simpa only [term, dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply,
    Pi.star_apply, Complex.star_def, mul_assoc] using h

open OMA.S_mo_397485

theorem OMA.solution : type_of% @OMA.S_mo_397485.main := by
  intro H _ _ _ n z a
  let r := fun j => -(‖z j‖ ^ 2) / 4
  let b := fun j => (Real.exp (r j) : ℂ) * a j
  have factor (j k : Fin n) :
      vacuum (z j - z k) * phase (z j) (z k) =
        (Real.exp (r j) : ℂ) * Real.exp (r k) * Complex.exp (inner ℂ (z k) (z j) / 2) := by
    simp only [vacuum, phase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hnorm : ‖z j - z k‖ ^ 2 = ‖z j‖ ^ 2 - 2 * (inner ℂ (z k) (z j)).re + ‖z k‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm]
      rfl
    apply Complex.ext
    · simp [r, Complex.mul_re, Complex.div_ofNat_re, hnorm]
      ring
    · simp [r, pow_two, Complex.mul_im, Complex.div_ofNat_im]
  rw [Finset.sum_comm]
  convert exp_gram_nonneg z b using 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [factor]
  simp only [b, map_mul, Complex.conj_ofReal]
  ring
