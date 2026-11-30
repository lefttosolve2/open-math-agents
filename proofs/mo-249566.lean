import OMAStatements.S_mo_249566

-- Problem: concavity of an implicitly defined function (MathOverflow 249566)
-- Upstream: statements/mo-249566.lean (declaration OMA.S_mo_249566.main)
-- Solve the quadratic for F; the superlevel set {f ≥ 159/5} contains (3,7) and (4,1)
-- but not their midpoint (7/2,4).

namespace OMA.P249566

open OMA.S_mo_249566

theorem solve (x y F G : ℝ) (hx : 0 < x) (hy : 0 < y) (hF : 0 < F) (hG : 0 < G) :
    ((F ^ 2 = x ^ 2 * (2 * F + G) ∧ G ^ 2 = y ^ 2 * G) ↔
      (G = y ^ 2 ∧ F = fSol (x, y))) := by
  have hs0 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  have hs : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (x ^ 2 + y ^ 2) with hsdef
  simp only [fSol]
  rw [← hsdef]
  constructor
  · rintro ⟨h1, h2⟩
    have hGy : G = y ^ 2 := by
      have : G * (G - y ^ 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hG.ne'
      · linarith
    refine ⟨hGy, ?_⟩
    subst hGy
    have hfac : (F - x ^ 2 - x * s) * (F - x ^ 2 + x * s) = 0 := by
      linear_combination h1 - x ^ 2 * hs
    have hxs : x < s := by nlinarith
    rcases mul_eq_zero.1 hfac with h | h
    · linear_combination h
    · exfalso
      have : F = x ^ 2 - x * s := by linarith
      nlinarith
  · rintro ⟨hGy, hFx⟩
    subst hGy
    subst hFx
    constructor
    · linear_combination x ^ 2 * hs
    · ring

theorem sqrt58 : (38 / 5 : ℝ) < Real.sqrt 58 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt17 : (41 / 10 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrtm : Real.sqrt (113 / 4) < (133 / 25 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem not_qc : ¬ QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) fSol := by
  intro h
  have hc := h (159 / 5)
  have hp : ((3 : ℝ), (7 : ℝ)) ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | 159 / 5 ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [fSol]
    have := sqrt58
    have e : ((3 : ℝ) ^ 2 + 7 ^ 2) = 58 := by norm_num
    rw [e]
    nlinarith
  have hq : ((4 : ℝ), (1 : ℝ)) ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | 159 / 5 ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [fSol]
    have := sqrt17
    have e : ((4 : ℝ) ^ 2 + 1 ^ 2) = 17 := by norm_num
    rw [e]
    nlinarith
  have hm := hc hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e1 : (1 / 2 : ℝ) • ((3 : ℝ), (7 : ℝ)) + (1 / 2 : ℝ) • ((4 : ℝ), (1 : ℝ)) =
      ((7 / 2 : ℝ), (4 : ℝ)) := by
    ext <;> simp <;> norm_num
  rw [e1] at hm
  have hv := hm.2
  simp only [fSol] at hv
  have e : ((7 / 2 : ℝ) ^ 2 + 4 ^ 2) = 113 / 4 := by norm_num
  rw [e] at hv
  have := sqrtm
  nlinarith

end OMA.P249566

open OMA.P249566 in
theorem OMA.solution : type_of% @OMA.S_mo_249566.main :=
  ⟨fun x y F G hx hy hF hG => solve x y F G hx hy hF hG, not_qc⟩
