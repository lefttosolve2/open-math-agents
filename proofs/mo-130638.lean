import OMAStatements.S_mo_130638

namespace OMA.S_mo_130638

private lemma agm_pos : ∀ (β : ℝ), 1 < β → ∀ n : ℕ,
    0 < (agm β n).1 ∧ 0 < (agm β n).2 := by
  intro β hβ n
  induction n with
  | zero => exact ⟨by simpa [agm] using (by linarith : (0:ℝ) < β), by simp [agm]⟩
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [agm]; linarith
    · simp only [agm]; exact Real.sqrt_pos.mpr (mul_pos hx hy)

private lemma agm_x_succ (β : ℝ) (n : ℕ) :
    (agm β (n+1)).1 = ((agm β n).1 + (agm β n).2) / 2 := by
  simp [agm]

private lemma agm_y_sq (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    (agm β (n+1)).2 ^ 2 = (agm β n).1 * (agm β n).2 := by
  simp only [agm]
  exact Real.sq_sqrt (le_of_lt (mul_pos (agm_pos β hβ n).1 (agm_pos β hβ n).2))

private lemma inv : ∀ (β : ℝ), 1 < β → ∀ n : ℕ,
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  intro β hβ n
  induction n with
  | zero => constructor <;> simp [magm, agm]
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    have hpx : 0 < (agm β n).1 := (agm_pos β hβ n).1
    have hpy : 0 < (agm β n).2 := (agm_pos β hβ n).2
    have hsq : Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2))
        = 2 ^ n * ((agm β n).1 * (agm β n).2) := by
      rw [hx, hy]
      rw [show (2:ℝ)^n * (agm β n).1^2 * (2^n * (agm β n).2^2)
            = (2^n * ((agm β n).1 * (agm β n).2))^2 by ring]
      exact Real.sqrt_sq (by positivity)
    constructor
    · show (magm β (n+1)).1 - (magm β (n+1)).2.2 = 2^(n+1) * (agm β (n+1)).1^2
      simp only [magm]
      rw [agm_x_succ, hsq]
      have e : (2:ℝ)^(n+1) * (((agm β n).1 + (agm β n).2)/2)^2
          = 2^n*(agm β n).1^2/2 + 2^n*(agm β n).2^2/2 + 2^n*((agm β n).1*(agm β n).2) := by ring
      rw [e]
      nlinarith [hx, hy]
    · show (magm β (n+1)).2.1 - (magm β (n+1)).2.2 = 2^(n+1) * (agm β (n+1)).2^2
      simp only [magm]
      rw [hsq, agm_y_sq β hβ n]
      ring

end OMA.S_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  have key : ∀ n : ℕ, (OMA.S_mo_130638.magm β (n+1)).1 - (OMA.S_mo_130638.magm β n).1
      = -(2 ^ n * (((OMA.S_mo_130638.agm β n).1 ^ 2 - (OMA.S_mo_130638.agm β n).2 ^ 2) / 2)) := by
    intro n
    have hx := (OMA.S_mo_130638.inv β hβ n).1
    have hy := (OMA.S_mo_130638.inv β hβ n).2
    show (OMA.S_mo_130638.magm β (n+1)).1 - (OMA.S_mo_130638.magm β n).1 = _
    simp only [OMA.S_mo_130638.magm]
    have hdiff : (OMA.S_mo_130638.magm β n).1 - (OMA.S_mo_130638.magm β n).2.1
        = 2^n*((OMA.S_mo_130638.agm β n).1^2) - 2^n*((OMA.S_mo_130638.agm β n).2^2) := by linarith
    linarith [hdiff]
  have tel : ∀ n : ℕ, (OMA.S_mo_130638.magm β n).1
      = β ^ 2 - ∑ m ∈ Finset.range n, 2 ^ m * (((OMA.S_mo_130638.agm β m).1 ^ 2 - (OMA.S_mo_130638.agm β m).2 ^ 2) / 2) := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_130638.magm]
    | succ n ih =>
      have hk := key n
      rw [Finset.sum_range_succ]
      linarith [ih, hk]
  exact tel n
