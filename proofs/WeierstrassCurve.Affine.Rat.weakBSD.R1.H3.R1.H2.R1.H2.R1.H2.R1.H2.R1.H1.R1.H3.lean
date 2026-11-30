import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3`:
When `0 ≤ s` and `|a| ≤ 2 * s`, the recurrence `x (k + 2) = a * x (k + 1) - s ^ 2 * x k`
with `x 0 = 1` and `x 1 = a` satisfies `|x k| ≤ (k + 1) * s ^ k` for every `k : ℕ`.
-/

private lemma recurrence_eq_sum (a q : ℝ) (x : ℕ → ℝ) (α β : ℂ)
    (hadd : α + β = (a : ℂ)) (hmul : α * β = (q : ℂ))
    (hx0 : x 0 = 1) (hx1 : x 1 = a)
    (hrec : ∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) :
    ∀ k : ℕ, (x k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hx0]
    | 1 =>
      simp [hx1, Finset.sum_range_succ, ← hadd, add_comm]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hrecC : (x (m + 2) : ℂ) = (a : ℂ) * (x (m + 1) : ℂ) - (q : ℂ) * (x m : ℂ) := by
        exact_mod_cast hrec m
      rw [hrecC, h1, h0, ← hadd, ← hmul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hterm1 :
          ∑ j ∈ Finset.range (m + 2), α * (α ^ j * β ^ (m + 1 - j)) =
            (∑ j ∈ Finset.range (m + 1), α * β * (α ^ j * β ^ (m - j))) + α ^ (m + 2) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · simp [pow_succ]; ring
      have hterm2 :
          ∑ j ∈ Finset.range (m + 2), β * (α ^ j * β ^ (m + 1 - j)) =
            ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 2 - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 2 - j = (m + 1 - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hterm1, hterm2]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro a s x hs ha hx0 hx1 hrec k
  have hdisc : a ^ 2 ≤ 4 * s ^ 2 := by
    have h1 : |a| ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [abs_nonneg a]
    rw [sq_abs] at h1
    linarith
  let d : ℝ := Real.sqrt (4 * s ^ 2 - a ^ 2)
  have hd2 : d ^ 2 = 4 * s ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  let α : ℂ := ⟨a / 2, d / 2⟩
  let β : ℂ := ⟨a / 2, -(d / 2)⟩
  have hadd : α + β = (a : ℂ) := by
    apply Complex.ext
    · simp [α, β]
    · simp [α, β]
  have hmul : α * β = ((s ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, α, β]
      nlinarith [hd2]
    · simp only [Complex.mul_im, Complex.ofReal_im, α, β]
      ring
  have hα : ‖α‖ = s := by
    have hn : ‖α‖ = Real.sqrt (Complex.normSq α) := rfl
    have hnsq : Complex.normSq α = s ^ 2 := by
      simp only [Complex.normSq_apply, α]
      nlinarith [hd2]
    rw [hn, hnsq, Real.sqrt_sq hs]
  have hβ : ‖β‖ = s := by
    have hn : ‖β‖ = Real.sqrt (Complex.normSq β) := rfl
    have hnsq : Complex.normSq β = s ^ 2 := by
      simp only [Complex.normSq_apply, β]
      nlinarith [hd2]
    rw [hn, hnsq, Real.sqrt_sq hs]
  have hsum := recurrence_eq_sum a (s ^ 2) x α β hadd hmul hx0 hx1 hrec k
  have hnorm : |x k| = ‖(x k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hsum]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range (k + 1), s ^ k := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow, hα, hβ, ← pow_add, Nat.add_sub_of_le hjk]
    _ = ((k + 1 : ℕ) : ℝ) * s ^ k := by simp
    _ = (k + 1) * s ^ k := by push_cast; rfl
