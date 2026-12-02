import OMAStatements.S_arxiv_2112_04275

/-!
Proof by the fundamental theorem of calculus: `y ↦ y / (N + x y)` is an antiderivative of the planar
density in `y`, and `x ↦ log (N + (a + 1) x) − log (N + a x)` one of the marginal density; the
logarithms combine since `(N + (a₁+1)(a₂+1)) (N + a₁ a₂) = (N + a₁(a₂+1)) (N + a₂(a₁+1)) + N`.
-/

namespace OMA.P_arxiv_2112_04275

open OMA.S_arxiv_2112_04275

lemma fibre (N a : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 ≤ x) :
    ∫ y in (a : ℝ)..(a : ℝ) + 1, planarDensity N x y = marginal N a x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ y ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1), (0 : ℝ) < N + x * y := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [hy.1]
  have hderiv : ∀ y ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1),
      HasDerivAt (fun y : ℝ => y / ((N : ℝ) + x * y)) (planarDensity N x y) y := by
    intro y hy
    have hne : (N : ℝ) + x * y ≠ 0 := (hpos y hy).ne'
    have h1 : HasDerivAt (fun y : ℝ => (N : ℝ) + x * y) x y := by
      simpa using ((hasDerivAt_id y).const_mul x).const_add (N : ℝ)
    have h2 := HasDerivAt.div (hasDerivAt_id' y) h1 hne
    refine HasDerivAt.congr_deriv h2 ?_
    unfold planarDensity
    field_simp
    ring
  have hcont : ContinuousOn (fun y => planarDensity N x y) (Set.uIcc (a : ℝ) ((a : ℝ) + 1)) := by
    unfold planarDensity
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro y hy
    exact pow_ne_zero _ (hpos y hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  unfold marginal
  push_cast
  ring_nf

lemma total (N a₁ a₂ : ℕ) (hN : 0 < N) :
    ∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, marginal N a₂ x = logConst N a₁ a₂ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
  have h0' : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
  have hpos1 : ∀ x ∈ Set.uIcc (a₁ : ℝ) ((a₁ : ℝ) + 1), (0 : ℝ) < N + ((a₂ : ℝ) + 1) * x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    nlinarith [hx.1]
  have hpos2 : ∀ x ∈ Set.uIcc (a₁ : ℝ) ((a₁ : ℝ) + 1), (0 : ℝ) < N + (a₂ : ℝ) * x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    nlinarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (a₁ : ℝ) ((a₁ : ℝ) + 1),
      HasDerivAt (fun x : ℝ => Real.log ((N : ℝ) + ((a₂ : ℝ) + 1) * x) -
        Real.log ((N : ℝ) + (a₂ : ℝ) * x)) (marginal N a₂ x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (N : ℝ) + ((a₂ : ℝ) + 1) * x) ((a₂ : ℝ) + 1) x := by
      simpa using ((hasDerivAt_id x).const_mul ((a₂ : ℝ) + 1)).const_add (N : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (N : ℝ) + (a₂ : ℝ) * x) (a₂ : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a₂ : ℝ)).const_add (N : ℝ)
    have := HasDerivAt.sub (HasDerivAt.log h1 (hpos1 x hx).ne') (HasDerivAt.log h2 (hpos2 x hx).ne')
    exact this
  have hcont : ContinuousOn (fun x => marginal N a₂ x) (Set.uIcc (a₁ : ℝ) ((a₁ : ℝ) + 1)) := by
    unfold marginal
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (hpos1 x hx).ne'
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (hpos2 x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  unfold logConst
  have hA : (0 : ℝ) < N + ((a₂ : ℝ) + 1) * ((a₁ : ℝ) + 1) := by positivity
  have hB : (0 : ℝ) < N + (a₂ : ℝ) * ((a₁ : ℝ) + 1) := by positivity
  have hC : (0 : ℝ) < N + ((a₂ : ℝ) + 1) * (a₁ : ℝ) := by positivity
  have hD : (0 : ℝ) < N + (a₂ : ℝ) * (a₁ : ℝ) := by positivity
  have hP : (0 : ℝ) < N + (a₁ : ℝ) * ((a₂ : ℝ) + 1) := by positivity
  have key : 1 + (N : ℝ) / (((N : ℝ) + (a₁ : ℝ) * ((a₂ : ℝ) + 1)) *
      ((N : ℝ) + (a₂ : ℝ) * ((a₁ : ℝ) + 1))) =
      ((N + ((a₂ : ℝ) + 1) * ((a₁ : ℝ) + 1)) * (N + (a₂ : ℝ) * (a₁ : ℝ))) /
        ((N + (a₂ : ℝ) * ((a₁ : ℝ) + 1)) * (N + ((a₂ : ℝ) + 1) * (a₁ : ℝ))) := by
    field_simp
    ring
  rw [key, Real.log_div (by positivity) (by positivity), Real.log_mul hA.ne' hD.ne',
    Real.log_mul hB.ne' hC.ne']
  ring

lemma logConst_comm (N a₁ a₂ : ℕ) : logConst N a₂ a₁ = logConst N a₁ a₂ := by
  unfold logConst
  rw [mul_comm ((N : ℝ) + (a₂ : ℝ) * ((a₁ : ℝ) + 1))]

lemma rect (N a₁ a₂ : ℕ) (hN : 0 < N) :
    (∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, ∫ y in (a₂ : ℝ)..(a₂ : ℝ) + 1, planarDensity N x y) =
      ∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, marginal N a₂ x := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact fibre N a₂ hN x (le_trans (Nat.cast_nonneg a₁) hx.1)

end OMA.P_arxiv_2112_04275

open OMA.S_arxiv_2112_04275 OMA.P_arxiv_2112_04275 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04275.main := by
  intro a₁ a₂ N hN
  refine ⟨fun x hx => fibre N a₂ hN x hx, ?_, ?_, ?_⟩
  · rw [rect N a₁ a₂ hN, total N a₁ a₂ hN]
  · rw [rect N a₁ a₂ hN, rect N a₂ a₁ hN, total N a₁ a₂ hN, total N a₂ a₁ hN, logConst_comm]
    ring
  · rw [total N a₁ a₂ hN, total N a₂ a₁ hN, logConst_comm]
    ring
