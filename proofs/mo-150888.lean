import OMAStatements.S_mo_150888

open OMA.S_mo_150888

private noncomputable def adjust (p x : ℝ) : ℝ := x + p * x * (1 - x)

private theorem adjust_bounds {p x : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : adjust p x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlo : x ^ 2 ≤ adjust p x := by
    unfold adjust
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ p + 1 by linarith [hp.1]) hx.1.le)
      (sub_nonneg.mpr hx.2.le)]
  have hhi : adjust p x ≤ 1 - (1 - x) ^ 2 := by
    unfold adjust
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hx.1.le)
      (sub_nonneg.mpr hx.2.le)]
  exact ⟨(pow_pos hx.1 2).trans_le hlo, hhi.trans_lt (by nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2)])⟩

-- Each adjustment preserves the lower bound on the ratio of the two odds.
private theorem adjust_inequality {p x y : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : y * (1 - x) ≥ 9 * x * (1 - y)) :
    adjust p y * (1 - adjust p x) ≥ 9 * adjust p x * (1 - adjust p y) := by
  have hle : x ≤ y := by
    have hnonneg : 0 ≤ x * (1 - y) := mul_nonneg hx.1.le (sub_nonneg.mpr hy.2.le)
    nlinarith
  have hfactor :
      (1 + p * (1 - x)) * (1 - p * y) ≤ (1 + p * (1 - y)) * (1 - p * x) := by
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hle)]
  have hnonneg : 0 ≤ (1 + p * (1 - x)) * (1 - p * y) := by
    apply mul_nonneg
    · nlinarith [mul_nonneg (show 0 ≤ p + 1 by linarith [hp.1]) (sub_nonneg.mpr hx.2.le), hx.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) hy.1.le, hy.2]
  have hcomparison := mul_le_mul hxy hfactor
    hnonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hx.2.le))
  calc
    9 * adjust p x * (1 - adjust p y) =
        (9 * x * (1 - y)) * ((1 + p * (1 - x)) * (1 - p * y)) := by
      unfold adjust
      ring
    _ ≤ (y * (1 - x)) * ((1 + p * (1 - y)) * (1 - p * x)) := hcomparison
    _ = adjust p y * (1 - adjust p x) := by
      unfold adjust
      ring

private theorem fold_inequality (params : List (Set.Icc (-1 : ℝ) 1)) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : y * (1 - x) ≥ 9 * x * (1 - y)) :
    evalParams params y * (1 - evalParams params x) ≥
      9 * evalParams params x * (1 - evalParams params y) := by
  induction params generalizing x y with
  | nil => exact hxy
  | cons p params ih =>
      exact ih (adjust_bounds p.2 hx) (adjust_bounds p.2 hy) (adjust_inequality p.2 hx hy hxy)

theorem OMA.solution : type_of% @OMA.S_mo_150888.main := by
  intro dense
  let f : ℝ → ℝ := fun x => ((2 * x - 1) ^ 3 + 1) / 2
  have cont : ContinuousOn f (Set.Icc 0 1) := by
    unfold f
    fun_prop
  have mono : StrictMono f := by
    intro x y hxy
    have hc : (2 * x - 1) ^ 3 < (2 * y - 1) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd (3 : ℕ))) (by linarith)
    dsimp [f]
    linarith
  have hzero : f 0 = 0 := by norm_num [f]
  have hone : f 1 = 1 := by norm_num [f]
  have maps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    exact ⟨hzero ▸ mono.monotone hx.1, hone ▸ mono.monotone hx.2⟩
  obtain ⟨params, approx⟩ := dense f cont (mono.strictMonoOn _) maps hzero hone (1 / 16) (by norm_num)
  let x := evalParams params (1 / 4)
  let y := evalParams params (3 / 4)
  have hx := abs_lt.mp (approx (1 / 4) (by norm_num))
  have hy := abs_lt.mp (approx (3 / 4) (by norm_num))
  change -(1 / 16 : ℝ) < x - f (1 / 4) ∧ x - f (1 / 4) < 1 / 16 at hx
  change -(1 / 16 : ℝ) < y - f (3 / 4) ∧ y - f (3 / 4) < 1 / 16 at hy
  norm_num [f] at hx hy
  have hcross : y * (1 - x) ≥ 9 * x * (1 - y) :=
    fold_inequality params (by norm_num) (by norm_num) (by norm_num)
  have h₁ : y * (1 - x) ≤ (5 / 8 : ℝ) * (5 / 8) :=
    mul_le_mul (by linarith [hy.2]) (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
  have h₂ : (3 / 8 : ℝ) * (3 / 8) ≤ x * (1 - y) :=
    mul_le_mul (by linarith [hx.1]) (by linarith [hy.2]) (by norm_num) (by linarith [hx.1])
  linarith
