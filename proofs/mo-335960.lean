import OMAStatements.S_mo_335960

open OMA.S_mo_335960

private theorem fractionStep (m x : ℝ) (hm : 1 ≤ m) (hx : 2 ≤ x) :
    let y := m+3-(m+1)/x
    2 ≤ y ∧ (y-1)/(m*y+1-m) =
      (1+(x-1)/((m+1)*x+1-(m+1)))/(m+1) := by
  let y := m+3-(m+1)/x
  have hx' : 0 < x := by linarith
  have hy : 2 ≤ y := by
    dsimp [y]
    have h := (div_le_iff₀ hx').mpr (show m+1 ≤ (m+1)*x by
      nlinarith only [mul_nonneg (show 0 ≤ m+1 by linarith) (show 0 ≤ x-1 by linarith)])
    linarith
  refine ⟨hy, ?_⟩
  let D := (m+1)*x+1-(m+1)
  have hd : 0 < D := by
    dsimp [D]
    nlinarith only [mul_nonneg (show 0 ≤ m+1 by linarith) (show 0 ≤ x-1 by linarith)]
  have hnum : y-1 = (D+(x-1))/x := by
    dsimp [y,D]
    field_simp [hx'.ne']
    ring
  have hden : m*y+1-m = (m+1)*D/x := by
    dsimp [y,D]
    field_simp [hx'.ne']
    ring
  change (y-1)/(m*y+1-m) = (1+(x-1)/D)/(m+1)
  rw [hnum,hden]
  field_simp [hx'.ne',hd.ne',show m+1 ≠ 0 by linarith]

private theorem sumStep (m : ℕ) :
    partialSum (m+1) = partialSum m + 1/((m+1).factorial : ℝ) := by
  unfold partialSum
  rw [Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx' : 0 < x := by linarith
    norm_num [fraction,partialSum,Finset.sum_range_succ]
    field_simp [hx'.ne']
    ring
  | succ n ih =>
    intro x hx
    let m : ℕ := n+1
    have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
    let y : ℝ := (n : ℝ)+4-((n : ℝ)+2)/x
    have hy : y = (m : ℝ)+3-((m : ℝ)+1)/x := by
      dsimp [y,m]
      push_cast
      ring
    obtain ⟨hmin,hcor⟩ := fractionStep (m : ℝ) x hm hx
    rw [← hy] at hmin hcor
    change fraction n y =
      partialSum (m+1) + 1/((m+1).factorial : ℝ)*(x-1)/(((m+1 : ℕ) : ℝ)*x+1-((m+1 : ℕ) : ℝ))
    rw [ih y hmin, sumStep m]
    change partialSum m + 1/(m.factorial : ℝ)*(y-1)/((m : ℝ)*y+1-m) = _
    rw [mul_div_assoc, hcor, Nat.factorial_succ m]
    push_cast
    have hF : 0 < (m.factorial : ℝ) := by positivity
    have hd : 0 < ((m : ℝ)+1)*x+1-((m : ℝ)+1) := by
      nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ)+1 by linarith) (show 0 ≤ x-1 by linarith)]
    field_simp [hF.ne',hd.ne',show (m : ℝ)+1 ≠ 0 by linarith]
    ring