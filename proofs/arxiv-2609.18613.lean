import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613 Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro b c hb hbc
  have hbig (p : ℝ) (hp : 0 < p) : ∀ᶠ N : ℝ in atTop, 100 ≤ N ^ p :=
    (tendsto_atTop.1 (tendsto_rpow_atTop hp)) 100
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hbig (b-1) (by linarith)).and (hbig (c-b) (by linarith)))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN' : 0 < N := by linarith [le_trans (le_max_left (1:ℝ) T) hN]
  obtain ⟨h₁,h₂⟩ := hT N ((le_max_right _ _).trans hN)
  let t := N^(b-1)
  let s := N^(c-1)
  have ht : 100 ≤ t := h₁
  have htpos : 0 < t := by linarith
  have hst : s = t * N^(c-b) := by
    dsimp [s,t]
    rw [← Real.rpow_add hN']
    congr 1
    ring
  have hts : 100*t ≤ s := by rw [hst]; nlinarith only [mul_nonneg htpos.le (sub_nonneg.mpr h₂)]
  have hs : 100 ≤ s := by linarith
  have H : ((99/100:ℝ)*t) * ((99/100)*s) * ((99/100)*s) ≤ (t-1)*(s-1)*(s-t) := by
    have hp : 0 ≤ (t-1)*(s-1) := mul_nonneg (by linarith) (by linarith)
    gcongr <;> linarith
  have hcore : (9/10:ℝ)*(t*s*s) ≤ (t-1)*(s-1)*(s-t) := by
    nlinarith only [H, mul_nonneg htpos.le (sq_nonneg s)]
  rw [linearization, Matrix.det_fin_three]
  change _ ≤ 1*(b*(N*a)^(b-1))*(c*(N*N*a)^(c-1)) - 1*(b*(N*N*a)^(b-1))*(c*(N*a)^(c-1)) - 1*(b*a^(b-1))*(c*(N*N*a)^(c-1)) + 1*(b*(N*N*a)^(b-1))*(c*a^(c-1)) + 1*(b*a^(b-1))*(c*(N*a)^(c-1)) - 1*(b*(N*a)^(b-1))*(c*a^(c-1))
  simp only [Real.mul_rpow hN'.le ha.le, Real.mul_rpow (mul_nonneg hN'.le hN'.le) ha.le,
    Real.mul_rpow hN'.le hN'.le]
  have hbpos : 0 < b := by linarith
  have hcpos : 0 < c := by linarith
  have hp : 0 ≤ b*c*(a^(b-1))*(a^(c-1)) := by positivity
  calc
    _ = (b*c*a^(b-1)*a^(c-1))*((9/10)*(t*s*s)) := by dsimp [t,s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcore hp
    _ = _ := by dsimp [t,s]; ring
