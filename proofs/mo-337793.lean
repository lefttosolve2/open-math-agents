import OMAStatements.S_mo_337793
import Mathlib

/-!
# Limit of cos(π / √5 * φ^(3n)) (MathOverflow 337793)

Uses `φ³ = 2 + √5` and `ψ³ = 2 - √5` (roots of `X² - 4 X - 1 = 0`) to prove by induction
that `(φ^(3n) - ψ^(3n)) / √5` is an even integer `2 * k`, reduces `cos(π/√5 * φ^(3n))` to
`cos(π/√5 * ψ^(3n))` by `2π`-periodicity, and passes to the limit via `|ψ| < 1`.
-/

open Filter Topology

private lemma exists_even_diff_pow (n : ℕ) :
    ∃ k : ℤ,
      (Real.goldenRatio ^ (3 * n) - ((1 - Real.sqrt 5) / 2) ^ (3 * n)) / Real.sqrt 5 =
        2 * (k : ℝ) := by
  let α : ℝ := Real.goldenRatio ^ 3
  let β : ℝ := ((1 - Real.sqrt 5) / 2) ^ 3
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcube5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  have hα_val : α = 2 + Real.sqrt 5 := by
    dsimp [α, Real.goldenRatio]
    ring_nf
    rw [hcube5, hsq5]
    ring
  have hβ_val : β = 2 - Real.sqrt 5 := by
    dsimp [β]
    ring_nf
    rw [hcube5, hsq5]
    ring
  have hα_sq : α ^ 2 = 4 * α + 1 := by
    rw [hα_val]; ring_nf; rw [hsq5]; ring
  have hβ_sq : β ^ 2 = 4 * β + 1 := by
    rw [hβ_val]; ring_nf; rw [hsq5]; ring
  have hstrong : ∀ m : ℕ,
      (∃ k : ℤ, (α ^ m - β ^ m) / Real.sqrt 5 = 2 * (k : ℝ)) ∧
      (∃ k : ℤ, (α ^ (m + 1) - β ^ (m + 1)) / Real.sqrt 5 = 2 * (k : ℝ)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨0, by simp⟩, ⟨1, ?_⟩⟩
      rw [pow_one, pow_one, hα_val, hβ_val]
      have hne : Real.sqrt 5 ≠ 0 := by positivity
      field_simp [hne]
      ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨k0, hk0⟩ := ih.1
      obtain ⟨k1, hk1⟩ := ih.2
      refine ⟨4 * k1 + k0, ?_⟩
      have hstep : α ^ (m + 2) - β ^ (m + 2) =
          4 * (α ^ (m + 1) - β ^ (m + 1)) + (α ^ m - β ^ m) := by
        calc α ^ (m + 2) - β ^ (m + 2)
            = α ^ m * α ^ 2 - β ^ m * β ^ 2 := by ring
          _ = α ^ m * (4 * α + 1) - β ^ m * (4 * β + 1) := by rw [hα_sq, hβ_sq]
          _ = 4 * (α ^ (m + 1) - β ^ (m + 1)) + (α ^ m - β ^ m) := by ring
      rw [hstep, add_div, mul_div_assoc, hk0, hk1]
      push_cast
      ring
  have hpow : ∀ r : ℝ, r ^ (3 * n) = (r ^ 3) ^ n := fun r => by rw [← pow_mul]
  rw [hpow, hpow]
  exact (hstrong n).1

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hcos_eq : ∀ n : ℕ,
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
        Real.cos (Real.pi / Real.sqrt 5 * ψ ^ (3 * n)) := by
    intro n
    obtain ⟨k, hk⟩ := exists_even_diff_pow n
    have hsplit : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * ψ ^ (3 * n) + (k : ℝ) * (2 * Real.pi) := by
      have hsub : Real.goldenRatio ^ (3 * n) - ψ ^ (3 * n) = 2 * (k : ℝ) * Real.sqrt 5 := by
        have hne : Real.sqrt 5 ≠ 0 := by positivity
        exact (div_eq_iff hne).mp hk
      calc Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)
          = Real.pi / Real.sqrt 5 * (ψ ^ (3 * n) + 2 * (k : ℝ) * Real.sqrt 5) := by
            congr 1; linarith
        _ = Real.pi / Real.sqrt 5 * ψ ^ (3 * n) + (k : ℝ) * (2 * Real.pi) := by
            have hne : Real.sqrt 5 ≠ 0 := by positivity
            field_simp [hne]
    rw [hsplit, Real.cos_add_int_mul_two_pi]
  simp_rw [hcos_eq]
  have hψ_abs : |ψ ^ 3| < 1 := by
    have hlo : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhi : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : |ψ| < 1 := by
      rw [abs_lt]
      constructor <;> dsimp [ψ] <;> linarith
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h1 (by decide)
  have htend_pow : Tendsto (fun n : ℕ => ψ ^ (3 * n)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => ψ ^ (3 * n)) = fun n : ℕ => (ψ ^ 3) ^ n := by
      ext n; rw [← pow_mul]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ_abs
  have htend_arg : Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * ψ ^ (3 * n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htend_pow
  change Tendsto (Real.cos ∘ fun n : ℕ => Real.pi / Real.sqrt 5 * ψ ^ (3 * n)) atTop (𝓝 1)
  simpa [Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp htend_arg
