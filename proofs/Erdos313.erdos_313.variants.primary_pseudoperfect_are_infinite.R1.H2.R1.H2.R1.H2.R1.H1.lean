import OMAReductions.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R1_H2_R1_H2_R1

-- Gnomon / LocalSymmetry, Codex. The finite product expansion follows the
-- accepted realPoints proof on this path. The three-equal-coordinate witness is new here.
theorem OMA.solution :
    OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro R c p hR hp hc B
  have he : (c : ℝ) * p = R + 1 := by exact_mod_cast hc
  have hr : (4 : ℝ) < R := by exact_mod_cast hR
  have hp' : (3 : ℝ) < p := by exact_mod_cast hp
  let a := 3 * (p : ℝ)
  let r := (R : ℝ) * p
  let t := |B| + 1
  let z := (r^2 + 1/(3*a^2))/t
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hpr : (p : ℝ) < r := by dsimp [r]; nlinarith
  refine ⟨![a,a,a,r+z,r+t], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [a] <;> linarith
  · change B < r + t
    dsimp [t]
    linarith [le_abs_self B]
  · change (c : ℝ) * (∏ i, (![a,a,a,r+z,r+t] : Fin 5 → ℝ) i) =
      R * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (![a,a,a,r+z,r+t] : Fin 5 → ℝ) j) + 1
    simp [← Finset.filter_ne', Finset.prod_filter, Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h : (c : ℝ)*a = 3*R+3 := by dsimp [a]; nlinarith only [he]
    have e : (R : ℝ)*a = 3*r := by dsimp [a,r]; ring
    have k : 3*a^2*(z*t-r^2) = 1 := by dsimp [z]; field_simp [ne_of_gt ha, ne_of_gt ht] <;> ring
    linear_combination (a^2*(r+z)*(r+t))*h - (a^2*(r+z+r+t))*e + k
