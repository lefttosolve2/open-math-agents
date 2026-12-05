import OMAStatements.S_arxiv_2309_07879

open OMA.S_arxiv_2309_07879

private lemma next_bounds (z : ℝ) (hz : 0 ≤ z) (h₁ : z ≤ 1) :
    0 ≤ nextSilver z ∧ nextSilver z ≤ 1 := by
  have hs := Real.sqrt_nonneg (1 + (1 - z)^2)
  have hs₂ := Real.sq_sqrt (by positivity : 0 ≤ 1 + (1 - z)^2)
  have h : Real.sqrt (1 + (1 - z)^2) ≤ 1 + (1 - z)^2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (1 - z), sq_nonneg ((1 - z)^2)]
  unfold nextSilver
  refine ⟨mul_nonneg hz (by linarith), ?_⟩
  calc
    z * (1 - z + Real.sqrt (1 + (1 - z)^2)) ≤
        z * (1 - z + (1 + (1 - z)^2)) := by gcongr
    _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (1 - z))]

private lemma next_lower (z : ℝ) (hz : 0 ≤ z) (h₁ : z ≤ 1) :
    2 * z ≤ nextSilver z * (1 + z^2) := by
  let s := Real.sqrt (1 + (1 - z)^2)
  have hs : s ^ 2 = 1 + (1 - z)^2 := Real.sq_sqrt (by positivity)
  have h : 1 + z^2 + z * (1 - z)^2 ≤ (1 + z^2) * s := by
    have hsq : ((1 + z^2) * s)^2 - (1 + z^2 + z * (1 - z)^2)^2 = (1 - z)^4 := by
      calc
        _ = (1 + z^2)^2 * s^2 - (1 + z^2 + z * (1 - z)^2)^2 := by ring
        _ = _ := by rw [hs]; ring
    refine le_of_sq_le_sq ?_ (by dsimp [s]; positivity)
    linarith [pow_nonneg (sub_nonneg.mpr h₁) 4]
  calc
    2 * z = z * ((1 + z^2) * (1 - z) + (1 + z^2 + z * (1 - z)^2)) := by ring
    _ ≤ z * ((1 + z^2) * (1 - z) + (1 + z^2) * s) := by gcongr
    _ = nextSilver z * (1 + z^2) := by unfold nextSilver; dsimp [s]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  have hb : ∀ j, 0 ≤ silver κ j ∧ silver κ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      exact ⟨by change 0 ≤ 1 / κ; positivity,
        by change 1 / κ ≤ 1; rw [div_le_iff₀ (by positivity)]; linarith⟩
    | succ j ih => exact next_bounds _ ih.1 ih.2
  let z := silver κ i
  let w := silver κ (i + 1)
  have hz : 0 ≤ z := (hb i).1
  have hw : 0 ≤ w := (hb (i + 1)).1
  have h : (1 - w) / (1 + w) ≤ ((1 - z) / (1 + z))^2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₀ : 2 * z ≤ w * (1 + z^2) := next_lower z hz (hb i).2
    nlinarith only [h₀]
  change ((1 - w) / (1 + w))^2 ≤ ((((1 - z) / (1 + z))^2)^2)
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (hb (i + 1)).2) (by positivity)) h 2
