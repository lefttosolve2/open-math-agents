import OMAStatements.S_mo_151040

open OMA.S_mo_151040

private theorem weighted_sum_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (t : ℕ) (f : ℕ → E) :
    (∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • f i) =
      (1 - α) • (∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • f i) +
        α • f (t + 1) := by
  have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hfresh : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hfresh]
  simp only [Nat.sub_self, pow_zero, mul_one, Finset.smul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hit := (Finset.mem_Icc.mp hi).2
  have hsub : t + 1 - i = (t - i) + 1 := by omega
  rw [hsub, pow_succ, smul_smul]
  congr 1
  ring

private theorem step_mean {N : ℕ} (α : ℝ)
    (p : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    (step α p y).1 = (1 - α) • p.1 + α • y := by
  funext i
  simp only [step, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem step_second_moment {N : ℕ} (α : ℝ)
    (p : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    (step α p y).2 + Matrix.vecMulVec (step α p y).1 (step α p y).1 =
      (1 - α) • (p.2 + Matrix.vecMulVec p.1 p.1) + α • Matrix.vecMulVec y y := by
  ext i j
  simp only [step, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem weighted_scatter {N : ℕ} {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (q : ℝ) (x : ι → Fin N → ℝ) (m μ : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ)
    (hmass : q + ∑ k ∈ s, w k = 1)
    (hmean : μ = q • m + ∑ k ∈ s, w k • x k) :
    q • (C + Matrix.vecMulVec (m - μ) (m - μ)) +
      (∑ k ∈ s, w k • Matrix.vecMulVec (x k - μ) (x k - μ)) =
      q • (C + Matrix.vecMulVec m m) + (∑ k ∈ s, w k • Matrix.vecMulVec (x k) (x k)) -
        Matrix.vecMulVec μ μ := by
  have hweight : (∑ k ∈ s, w k) = 1 - q := by
    rw [← hmass, add_sub_cancel_left]
  have hcoordinate (i : Fin N) :
      (∑ k ∈ s, w k * x k i) = μ i - q * m i := by
    have hi := congrFun hmean i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hi
    rw [hi, add_sub_cancel_left]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.sum_apply, Pi.sub_apply, smul_eq_mul]
  have hexpand (k : ι) :
      w k * ((x k i - μ i) * (x k j - μ j)) =
        w k * (x k i * x k j) - (w k * x k i) * μ j -
          μ i * (w k * x k j) + w k * (μ i * μ j) := by
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hcoordinate i, hcoordinate j, hweight]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα hα₁ hC t
  have hβ : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  -- Adding the mean outer product gives the weighted raw second moment.
  have hinvariant : ∀ n : ℕ,
      let μ := (state α x m C n).1
      let S := (state α x m C n).2
      ((1 - α) ^ n + ∑ i ∈ Finset.Icc 1 n, α * (1 - α) ^ (n - i) = 1) ∧
      (μ = (1 - α) ^ n • m + ∑ i ∈ Finset.Icc 1 n, (α * (1 - α) ^ (n - i)) • x i) ∧
      (S + Matrix.vecMulVec μ μ =
        (1 - α) ^ n • (C + Matrix.vecMulVec m m) +
          ∑ i ∈ Finset.Icc 1 n, (α * (1 - α) ^ (n - i)) • Matrix.vecMulVec (x i) (x i)) ∧
      S.PosSemidef := by
    intro n
    induction n with
    | zero =>
      simpa [state] using hC
    | succ n ih =>
      obtain ⟨hmass, hmean, hraw, hpos⟩ := ih
      simp only [state]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hsum := weighted_sum_succ α n (fun _ : ℕ => (1 : ℝ))
        simp only [smul_eq_mul, mul_one] at hsum
        rw [pow_succ, hsum, mul_comm ((1 - α) ^ n), ← add_assoc, ← mul_add, hmass]
        ring
      · rw [step_mean, hmean, weighted_sum_succ, smul_add, pow_succ,
          mul_comm ((1 - α) ^ n), mul_smul, add_assoc]
      · rw [step_second_moment, hraw, weighted_sum_succ, smul_add, pow_succ,
          mul_comm ((1 - α) ^ n), mul_smul, add_assoc]
      · have hrank (v : Fin N → ℝ) : (Matrix.vecMulVec v v).PosSemidef := by
          simpa using Matrix.posSemidef_vecMulVec_self_star v
        exact (hpos.add ((hrank _).smul hα.le)).smul hβ
  obtain ⟨hmass, hmean, hraw, hpos⟩ := hinvariant t
  refine ⟨hmass, hmean, ?_, hpos⟩
  rw [weighted_scatter _ _ _ _ _ _ _ hmass hmean, ← hraw, add_sub_cancel_right]
