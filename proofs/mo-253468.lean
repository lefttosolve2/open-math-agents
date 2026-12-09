import OMAStatements.S_mo_253468

open OMA.S_mo_253468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253468.main) := by
  intro h
  let γ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let x : ℕ → ℝ := Nat.rec 1 (fun n a => a - γ n * (4 * a ^ 3))
  have hp : ∀ n, 0 < γ n := by
    intro n
    dsimp [γ]
    positivity
  have hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ |x n| := by
    intro n
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn0 : 0 < (n : ℝ) + 1 := by positivity
      have hs : (n : ℝ) + 1 ≤ (x n)^2 := by
        rw [← sq_abs]
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (show 0 ≤ |x n| + ((n : ℝ) + 1) by positivity),
          mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ) + 1 by positivity)]
      have hf : 4 ≤ 4 * γ n * (x n)^2 := by
        dsimp [γ]
        have hd : 1 ≤ (x n)^2 / ((n : ℝ) + 1) := (le_div_iff₀ hn0).2 (by simpa using hs)
        nlinarith only [hd, show 4 * (1 / ((n : ℝ) + 1)) * (x n)^2 =
          4 * ((x n)^2 / ((n : ℝ) + 1)) by ring]
      have he : x (n+1) = x n * (1 - 4 * γ n * (x n)^2) := by
        change x n - γ n * (4 * (x n)^3) = _
        ring
      rw [Nat.cast_succ, he, abs_mul, abs_of_nonpos (show 1 - 4 * γ n * (x n)^2 ≤ 0 by linarith)]
      have ht : 2 ≤ -(1 - 4 * γ n * (x n)^2) := by linarith
      have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg (x n))
      linarith
  have hc : ConvexOn ℝ Set.univ (fun a : ℝ => a^4) :=
    Even.convexOn_pow (by decide : Even (4 : ℕ))
  have hmin : ∀ y : ℝ, (0 : ℝ)^4 ≤ y^4 := by
    intro y
    norm_num
    positivity
  have huniq : ∀ y : ℝ, y^4 = (0 : ℝ)^4 → y = 0 := by
    intro y hy
    simpa using hy
  have ha : Antitone γ := by
    intro m n hmn
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hb : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, γ n) Filter.atTop Filter.atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hsum : Summable (fun n => (γ n)^2) := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have ht := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).2 hs
    simpa [γ, div_pow] using ht
  have hstep : IsSubgradientDescent (fun a : ℝ => a^4) γ x := by
    intro n
    refine ⟨4 * (x n)^3, ?_, rfl⟩
    intro y
    change (x n)^4 + (4 * (x n)^3) * (y - x n) ≤ y^4
    have he := mul_nonneg (sq_nonneg (y - x n))
      (show 0 ≤ (y + x n)^2 + 2 * (x n)^2 by positivity)
    nlinarith only [he]
  have ht := h (fun a => a^4) γ x 0 hc hmin huniq hp ha hb hsum hstep
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [hx N, Nat.cast_nonneg (α := ℝ) N]
