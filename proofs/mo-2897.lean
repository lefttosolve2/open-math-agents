import OMAStatements.S_mo_2897

open OMA.S_mo_2897


namespace OMA.S_mo_2897

private lemma sqrt3_real_identities (s x c : ℝ) (hs3 : s^2 = 3) (hs0 : 0 < s)
    (hx2 : x^2 = (s + 1) / (2 * s)) (hc2 : c^2 = (s - 1) / (4 * s)) :
    x^2 + 2*c^2 = 1 ∧ 4*x^2*c^2 = 1/3 ∧ (x^2 - 2*c^2)^2 = 1/3 := by
  have h1 : x^2 + 2*c^2 = 1 := by
    rw [hx2, hc2]
    field_simp [hs0.ne']
    nlinarith [hs3]
  have h2 : 4*x^2*c^2 = 1/3 := by
    rw [hx2, hc2]
    field_simp [hs0.ne']
    nlinarith [hs3]
  have h3 : (x^2 - 2*c^2)^2 = 1/3 := by
    rw [hx2, hc2]
    field_simp [hs0.ne']
    nlinarith [hs3]
  exact ⟨h1, h2, h3⟩

private lemma sqrt3_complex_identities (x c : ℝ)
    (h1 : x^2 + 2*c^2 = 1) (h2 : 4*x^2*c^2 = 1/3)
    (h3 : (x^2 - 2*c^2)^2 = 1/3) :
    Complex.normSq (x : ℂ) + Complex.normSq ((c : ℂ) * (1 + Complex.I)) = 1 ∧
      Complex.normSq (star (x : ℂ) * ((c : ℂ) * (1 + Complex.I)) +
          star ((c : ℂ) * (1 + Complex.I)) * (x : ℂ)) = 1/3 ∧
      Complex.normSq (star (x : ℂ) * (x : ℂ) -
          star ((c : ℂ) * (1 + Complex.I)) * ((c : ℂ) * (1 + Complex.I))) = 1/3 ∧
      Complex.normSq (star (x : ℂ) * ((c : ℂ) * (1 + Complex.I)) -
          star ((c : ℂ) * (1 + Complex.I)) * (x : ℂ)) = 1/3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Complex.normSq]
    ring_nf
    nlinarith [h1]
  · simp [Complex.normSq]
    ring_nf
    nlinarith [h2]
  · simp [Complex.normSq]
    ring_nf
    nlinarith [h3]
  · simp [Complex.normSq]
    ring_nf
    nlinarith [h2]

end OMA.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let s : ℝ := Real.sqrt 3
  let x : ℝ := Real.sqrt ((s + 1) / (2 * s))
  let c : ℝ := Real.sqrt ((s - 1) / (4 * s))
  have hs3 : s^2 = 3 := by
    dsimp [s]
    rw [Real.sq_sqrt]
    norm_num
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hx2 : x^2 = (s + 1) / (2 * s) := by
    dsimp [x]
    rw [Real.sq_sqrt]
    positivity
  have hc2 : c^2 = (s - 1) / (4 * s) := by
    dsimp [c]
    rw [Real.sq_sqrt]
    have h1 : 1 ≤ s := by nlinarith [Real.sqrt_nonneg 3]
    positivity
  obtain ⟨h1, h2, h3⟩ := sqrt3_real_identities s x c hs3 hs0 hx2 hc2
  refine ⟨x, (c : ℂ) * (1 + Complex.I), ?_⟩
  exact sqrt3_complex_identities x c h1 h2 h3
