import OMAStatements.S_mo_394533

-- Problem: Higher Airy functions: an exponentially decreasing solution of $f^{(n)}(x) = (-1)^n \, x^a \, f(x)$
-- Upstream: formal-conjectures statements/mo-394533.lean:0 (declaration OMA.S_mo_394533.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
--
-- DISPROOF.  The statement fails at n = 3, a = 9.  There the claimed profile is
-- x^(-3/2) * exp(-x^4/4), whereas the recessive solution of f''' = -x^9 f decays like
-- x^(-3) * exp(-x^4/4) (the WKB prefactor is x^(-a(n-1)/(2n)), not x^(-a/(2n))).
-- Elementary argument: psi = exp(-x^4/4)/x^2 satisfies psi''' + x^9 psi > 0 for x >= 2.
-- If f ~ profile then f/psi tends to infinity, so f/psi attains a minimum lam at some y.
-- Then g = f - lam*psi is nonnegative beyond y, vanishes at y, is bounded, and g''' < 0.
-- This forces g'' > 0, g' < 0, so g(y+1) < g(y) = 0, a contradiction.

open Filter Topology Set

namespace OMA.D394533

/-- Mean value theorem: positive derivative on a ray gives strict increase. -/
theorem strict_of_pos {u v : ℝ → ℝ} {x0 : ℝ}
    (hd : ∀ x, x0 ≤ x → HasDerivAt u (v x) x)
    (hv : ∀ x, x0 ≤ x → 0 < v x) {a b : ℝ} (ha : x0 ≤ a) (hab : a < b) : u a < u b := by
  have hc : ContinuousOn u (Icc a b) := fun x hx =>
    (hd x (le_trans ha hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope u v hab hc
    (fun x hx => hd x (le_trans ha hx.1.le))
  have h1 : 0 < v c := hv c (le_trans ha hc1.1.le)
  have h2 : 0 < b - a := sub_pos.mpr hab
  have h2' : b - a ≠ 0 := h2.ne'
  have h3 : u b - u a = v c * (b - a) := by
    rw [hc2, div_mul_cancel₀ _ h2']
  have h4 := mul_pos h1 h2
  linarith

/-- Derivative bounded below by a positive constant on a ray forces divergence to infinity. -/
theorem tendsto_of_ge {u v : ℝ → ℝ} {x0 δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, x0 ≤ x → HasDerivAt u (v x) x)
    (hv : ∀ x, x0 ≤ x → δ ≤ v x) : Tendsto u atTop atTop := by
  have key : ∀ x, x0 < x → u x0 + δ * (x - x0) ≤ u x := by
    intro x hx
    have hc : ContinuousOn u (Icc x0 x) := fun z hz =>
      (hd z hz.1).continuousAt.continuousWithinAt
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope u v hx hc
      (fun z hz => hd z hz.1.le)
    have h2 : 0 < x - x0 := sub_pos.mpr hx
    have h2' : x - x0 ≠ 0 := h2.ne'
    have h3 : u x - u x0 = v c * (x - x0) := by
      rw [hc2, div_mul_cancel₀ _ h2']
    have h4 : δ * (x - x0) ≤ v c * (x - x0) :=
      mul_le_mul_of_nonneg_right (hv c hc1.1.le) h2.le
    linarith
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_gt_atTop x0, eventually_ge_atTop (x0 + (b - u x0) / δ)] with x hx hx2
  have h5 : (b - u x0) / δ ≤ x - x0 := by linarith
  have h6 : b - u x0 ≤ (x - x0) * δ := (div_le_iff₀ hδ).mp h5
  have h7 := key x hx
  nlinarith [h6, h7]

/-- A bounded nonnegative function with negative third derivative on a ray cannot vanish at
the left endpoint of that ray. -/
theorem no_touch {g g1 g2 g3 : ℝ → ℝ} {y C : ℝ}
    (h0 : ∀ x, y ≤ x → HasDerivAt g (g1 x) x)
    (h1 : ∀ x, y ≤ x → HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x, y ≤ x → HasDerivAt g2 (g3 x) x)
    (hneg : ∀ x, y ≤ x → g3 x < 0)
    (hpos : ∀ x, y ≤ x → 0 ≤ g x)
    (hbd : ∀ x, y ≤ x → g x ≤ C)
    (hy : g y = 0) : False := by
  -- the second derivative is strictly decreasing
  have hs2 : ∀ a b, y ≤ a → a < b → g2 b < g2 a := by
    intro a b ha hab
    have h : -g2 a < -g2 b :=
      strict_of_pos (u := fun x => -g2 x) (v := fun x => -g3 x) (x0 := y)
        (fun x hx => (h2 x hx).neg) (fun x hx => neg_pos.mpr (hneg x hx)) ha hab
    linarith
  -- step a: the second derivative is positive
  have ha : ∀ x, y ≤ x → 0 < g2 x := by
    intro x1 hx1
    by_contra hcon
    push_neg at hcon
    have hδ : 0 < -g2 (x1 + 1) := by
      have := hs2 x1 (x1 + 1) hx1 (by linarith)
      linarith
    have hT1 : Tendsto (fun x => -g1 x) atTop atTop := by
      refine tendsto_of_ge (v := fun x => -g2 x) (x0 := x1 + 1) hδ
        (fun x hx => (h1 x (by linarith)).neg) ?_
      intro x hx
      show -g2 (x1 + 1) ≤ -g2 x
      rcases eq_or_lt_of_le hx with h | h
      · rw [h]
      · have := hs2 (x1 + 1) x (by linarith) h
        linarith
    obtain ⟨x2, hx2⟩ := eventually_atTop.1 (hT1.eventually_ge_atTop 1)
    have hT0 : Tendsto (fun x => -g x) atTop atTop := by
      refine tendsto_of_ge (v := fun x => -g1 x) (x0 := max x2 y) one_pos
        (fun x hx => (h0 x (le_trans (le_max_right _ _) hx)).neg) ?_
      intro x hx
      exact hx2 x (le_trans (le_max_left _ _) hx)
    obtain ⟨x3, hx3⟩ := eventually_atTop.1 (hT0.eventually_ge_atTop 1)
    have h5 : 1 ≤ -g (max x3 y) := hx3 (max x3 y) (le_max_left _ _)
    have h6 := hpos (max x3 y) (le_max_right _ _)
    linarith
  -- the first derivative is strictly increasing
  have hs1 : ∀ a b, y ≤ a → a < b → g1 a < g1 b := fun a b hya hab =>
    strict_of_pos h1 ha hya hab
  -- step b: the first derivative is negative
  have hb : ∀ x, y ≤ x → g1 x < 0 := by
    intro x1 hx1
    by_contra hcon
    push_neg at hcon
    have hδ : 0 < g1 (x1 + 1) := by
      have := hs1 x1 (x1 + 1) hx1 (by linarith)
      linarith
    have hT : Tendsto g atTop atTop := by
      refine tendsto_of_ge (v := g1) (x0 := x1 + 1) hδ (fun x hx => h0 x (by linarith)) ?_
      intro x hx
      rcases eq_or_lt_of_le hx with h | h
      · rw [h]
      · exact (hs1 (x1 + 1) x (by linarith) h).le
    obtain ⟨x3, hx3⟩ := eventually_atTop.1 (hT.eventually_ge_atTop (C + 1))
    have h5 := hx3 (max x3 y) (le_max_left _ _)
    have h6 := hbd (max x3 y) (le_max_right _ _)
    linarith
  -- step c: the function strictly decreases from its zero
  have hc : -g y < -g (y + 1) :=
    strict_of_pos (u := fun x => -g x) (v := fun x => -g1 x) (x0 := y)
      (fun x hx => (h0 x hx).neg) (fun x hx => neg_pos.mpr (hb x hx)) le_rfl
      (show y < y + 1 by linarith)
  have h7 := hpos (y + 1) (by linarith)
  linarith

/-- The comparison function `exp(-x^4/4) / x^2` and its first three derivatives. -/
noncomputable def psi (x : ℝ) : ℝ := 1 / x ^ 2 * Real.exp (-(x ^ 4) / 4)

noncomputable def psi1 (x : ℝ) : ℝ := (-x - 2 * (1 / x ^ 3)) * Real.exp (-(x ^ 4) / 4)

noncomputable def psi2 (x : ℝ) : ℝ := (x ^ 4 + 1 + 6 * (1 / x ^ 4)) * Real.exp (-(x ^ 4) / 4)

noncomputable def psi3 (x : ℝ) : ℝ :=
  (-(x ^ 7) + 3 * x ^ 3 - 6 * (1 / x) - 24 * (1 / x ^ 5)) * Real.exp (-(x ^ 4) / 4)

theorem hpw (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
  simpa using hasDerivAt_pow (k + 1) x

theorem hinv (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / y ^ (k + 1)) (-((k : ℝ) + 1) / x ^ (k + 2)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div (hpw k x) (pow_ne_zero (k + 1) hx)
  refine h.congr_deriv ?_
  show (0 * x ^ (k + 1) - 1 * (((k : ℝ) + 1) * x ^ k)) / (x ^ (k + 1)) ^ 2
    = -((k : ℝ) + 1) / x ^ (k + 2)
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | (rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (k + 1) hx)) (pow_ne_zero (k + 2) hx)]; ring1)

theorem hexp (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 4) / 4))
    (-(x ^ 3) * Real.exp (-(x ^ 4) / 4)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 4) / 4) (-(x ^ 3)) x := by
    have h := ((hpw 3 x).neg).div_const 4
    refine h.congr_deriv ?_
    show -((((3 : ℕ) : ℝ) + 1) * x ^ 3) / 4 = -(x ^ 3)
    push_cast
    ring1
  refine h1.exp.congr_deriv ?_
  show Real.exp (-(x ^ 4) / 4) * -(x ^ 3) = -(x ^ 3) * Real.exp (-(x ^ 4) / 4)
  ring

theorem hpsi0 {x : ℝ} (hx : x ≠ 0) : HasDerivAt psi (psi1 x) x := by
  have i2 : HasDerivAt (fun y : ℝ => 1 / y ^ 2) (-2 / x ^ 3) x :=
    (hinv 1 hx).congr_deriv (by norm_num)
  have h := i2.mul (hexp x)
  have e : psi = fun y : ℝ => 1 / y ^ 2 * Real.exp (-(y ^ 4) / 4) := rfl
  rw [e]
  refine h.congr_deriv ?_
  show -2 / x ^ 3 * Real.exp (-(x ^ 4) / 4) + 1 / x ^ 2 * (-(x ^ 3) * Real.exp (-(x ^ 4) / 4))
    = psi1 x
  unfold psi1
  field_simp
  ring

theorem hpsi1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt psi1 (psi2 x) x := by
  have i3 : HasDerivAt (fun y : ℝ => 1 / y ^ 3) (-3 / x ^ 4) x :=
    (hinv 2 hx).congr_deriv (by norm_num)
  have q : HasDerivAt (fun y : ℝ => -y - 2 * (1 / y ^ 3)) (-1 - 2 * (-3 / x ^ 4)) x :=
    ((hasDerivAt_id' x).neg).sub (i3.const_mul 2)
  have h := q.mul (hexp x)
  have e : psi1 = fun y : ℝ => (-y - 2 * (1 / y ^ 3)) * Real.exp (-(y ^ 4) / 4) := rfl
  rw [e]
  refine h.congr_deriv ?_
  show (-1 - 2 * (-3 / x ^ 4)) * Real.exp (-(x ^ 4) / 4)
      + (-x - 2 * (1 / x ^ 3)) * (-(x ^ 3) * Real.exp (-(x ^ 4) / 4))
    = psi2 x
  unfold psi2
  field_simp
  ring

theorem hpsi2 {x : ℝ} (hx : x ≠ 0) : HasDerivAt psi2 (psi3 x) x := by
  have i4 : HasDerivAt (fun y : ℝ => 1 / y ^ 4) (-4 / x ^ 5) x :=
    (hinv 3 hx).congr_deriv (by norm_num)
  have q : HasDerivAt (fun y : ℝ => y ^ 4 + 1 + 6 * (1 / y ^ 4))
      (4 * x ^ 3 + 6 * (-4 / x ^ 5)) x :=
    (((hpw 3 x).add_const 1).add (i4.const_mul 6)).congr_deriv (by norm_num)
  have h := q.mul (hexp x)
  have e : psi2 = fun y : ℝ => (y ^ 4 + 1 + 6 * (1 / y ^ 4)) * Real.exp (-(y ^ 4) / 4) := rfl
  rw [e]
  refine h.congr_deriv ?_
  show (4 * x ^ 3 + 6 * (-4 / x ^ 5)) * Real.exp (-(x ^ 4) / 4)
      + (x ^ 4 + 1 + 6 * (1 / x ^ 4)) * (-(x ^ 3) * Real.exp (-(x ^ 4) / 4))
    = psi3 x
  unfold psi3
  field_simp
  ring

theorem psi_pos {x : ℝ} (hx : 0 < x) : 0 < psi x := by
  unfold psi
  exact mul_pos (one_div_pos.mpr (pow_pos hx 2)) (Real.exp_pos _)

/-- The comparison function is a strict subsolution of `f''' = -x^9 f` for `x ≥ 2`. -/
theorem psi_key {x : ℝ} (hx : 2 ≤ x) : 0 < psi3 x + x ^ 9 * psi x := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have e : psi3 x + x ^ 9 * psi x
      = (3 * x ^ 3 - 6 * (1 / x) - 24 * (1 / x ^ 5)) * Real.exp (-(x ^ 4) / 4) := by
    unfold psi3 psi
    field_simp
    ring
  rw [e]
  have h1 : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
  have h3 : (8 : ℝ) ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
    norm_num at this
    exact this
  have h5 : (32 : ℝ) ≤ x ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 5
    norm_num at this
    exact this
  have h6 : 1 / x ^ 5 ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) h5
  have h7 : 0 < 3 * x ^ 3 - 6 * (1 / x) - 24 * (1 / x ^ 5) := by linarith
  exact mul_pos h7 (Real.exp_pos _)

/-- Core contradiction: no solution of `f''' = -x^9 f` on `(0, ∞)` that is eventually bounded
can dominate every multiple of `psi`. -/
theorem core (f f1 f2 : ℝ → ℝ)
    (hf0 : ∀ x, 0 < x → HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, 0 < x → HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, 0 < x → HasDerivAt f2 (-(x ^ 9) * f x) x)
    (hlow : ∀ M : ℝ, ∃ B : ℝ, ∀ x, B ≤ x → M * psi x ≤ f x)
    (hup : ∃ B C : ℝ, ∀ x, B ≤ x → f x ≤ C) : False := by
  obtain ⟨B1, hB1⟩ := hlow 1
  obtain ⟨B2, C, hB2⟩ := hup
  obtain ⟨X, hX2, hXB1, hXB2⟩ : ∃ X : ℝ, 2 ≤ X ∧ B1 ≤ X ∧ B2 ≤ X :=
    ⟨max 2 (max B1 B2), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨B3, hB3⟩ := hlow (f X / psi X)
  obtain ⟨B, hXB, hB3B⟩ : ∃ B : ℝ, X ≤ B ∧ B3 ≤ B :=
    ⟨max X B3, le_max_left _ _, le_max_right _ _⟩
  have hcont : ContinuousOn (fun x => f x / psi x) (Icc X B) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact ((hf0 x hx0).continuousAt.div (hpsi0 hx0.ne').continuousAt
      (psi_pos hx0).ne').continuousWithinAt
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hXB) hcont
  have hmin' : ∀ x, x ∈ Icc X B → f y / psi y ≤ f x / psi x :=
    fun x hx => isMinOn_iff.mp hmin x hx
  have hy0 : 0 < y := by linarith [hy.1]
  have hpy : 0 < psi y := psi_pos hy0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = f y / psi y := ⟨_, rfl⟩
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hpy]
    exact hB1 y (le_trans hXB1 hy.1)
  have hlam0 : 0 < lam := by linarith
  have hlamX : lam ≤ f X / psi X := by
    rw [hlam]
    exact hmin' X ⟨le_refl _, hXB⟩
  have hge : ∀ x, X ≤ x → lam * psi x ≤ f x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hpx : 0 < psi x := psi_pos hx0
    by_cases hxB : x ≤ B
    · have h1 := hmin' x ⟨hx, hxB⟩
      rw [← hlam] at h1
      exact (le_div_iff₀ hpx).mp h1
    · have h1 := hB3 x (by linarith)
      have h2 : lam * psi x ≤ f X / psi X * psi x :=
        mul_le_mul_of_nonneg_right hlamX hpx.le
      linarith
  refine no_touch (g := fun x => f x - lam * psi x) (g1 := fun x => f1 x - lam * psi1 x)
    (g2 := fun x => f2 x - lam * psi2 x) (g3 := fun x => -(x ^ 9) * f x - lam * psi3 x)
    (y := y) (C := C) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith
    exact (hf0 x hx0).sub ((hpsi0 hx0.ne').const_mul lam)
  · intro x hx
    have hx0 : 0 < x := by linarith
    exact (hf1 x hx0).sub ((hpsi1 hx0.ne').const_mul lam)
  · intro x hx
    have hx0 : 0 < x := by linarith
    exact (hf2 x hx0).sub ((hpsi2 hx0.ne').const_mul lam)
  · intro x hx
    have hxX : X ≤ x := le_trans hy.1 hx
    have hx0 : 0 < x := by linarith
    have a0 := hge x hxX
    have a1 : x ^ 9 * (lam * psi x) ≤ x ^ 9 * f x :=
      mul_le_mul_of_nonneg_left a0 (pow_nonneg hx0.le 9)
    have a2 : 0 < lam * (psi3 x + x ^ 9 * psi x) :=
      mul_pos hlam0 (psi_key (by linarith))
    show -(x ^ 9) * f x - lam * psi3 x < 0
    nlinarith [a1, a2]
  · intro x hx
    have a0 := hge x (le_trans hy.1 hx)
    show 0 ≤ f x - lam * psi x
    linarith
  · intro x hx
    have hxX : X ≤ x := le_trans hy.1 hx
    have h1 := hB2 x (le_trans hXB2 hxX)
    have h2 : 0 ≤ lam * psi x := mul_nonneg hlam0.le (psi_pos (by linarith)).le
    show f x - lam * psi x ≤ C
    linarith
  · show f y - lam * psi y = 0
    rw [hlam, div_mul_cancel₀ _ hpy.ne']
    ring

end OMA.D394533

open OMA.D394533 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro hmain
  obtain ⟨f, ⟨hC, hE, hA⟩, -⟩ := hmain 3 (by norm_num) 9 (by norm_num)
  -- the iterated derivatives form a chain of genuine derivatives on the open half-line
  have hstep : ∀ k : ℕ, k < 3 → ∀ x : ℝ, 0 < x →
      HasDerivAt (iteratedDerivWithin k f (Ioi 0))
        (iteratedDerivWithin (k + 1) f (Ioi 0) x) x := by
    intro k hk x hx
    have hd : DifferentiableOn ℝ (iteratedDerivWithin k f (Ioi 0)) (Ioi 0) :=
      hC.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Ioi 0)
    have h1 := ((hd x hx).hasDerivWithinAt).hasDerivAt (Ioi_mem_nhds hx)
    rw [iteratedDerivWithin_succ]
    exact h1
  have e0 : iteratedDerivWithin 0 f (Ioi 0) = f := iteratedDerivWithin_zero
  have hf0 : ∀ x : ℝ, 0 < x → HasDerivAt f (iteratedDerivWithin 1 f (Ioi 0) x) x := by
    intro x hx
    have h := hstep 0 (by norm_num) x hx
    rw [e0] at h
    exact h
  have hf1 : ∀ x : ℝ, 0 < x → HasDerivAt (iteratedDerivWithin 1 f (Ioi 0))
      (iteratedDerivWithin 2 f (Ioi 0) x) x :=
    fun x hx => hstep 1 (by norm_num) x hx
  have hf2 : ∀ x : ℝ, 0 < x → HasDerivAt (iteratedDerivWithin 2 f (Ioi 0))
      (-(x ^ 9) * f x) x := by
    intro x hx
    refine (hstep 2 (by norm_num) x hx).congr_deriv ?_
    show iteratedDerivWithin 3 f (Ioi 0) x = -(x ^ 9) * f x
    rw [hE x hx]
    norm_num
  -- the profile in closed form
  have hp : ∀ x : ℝ, OMA.S_mo_394533.profile 3 9 x
      = x ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 4) / 4) := by
    intro x
    unfold OMA.S_mo_394533.profile
    norm_num
  have hev := (hA.isLittleO).def (show (0 : ℝ) < 1 / 2 by norm_num)
  -- two-sided control of f by the profile
  have hpt : ∀ᶠ x : ℝ in atTop,
      x ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 4) / 4) / 2 ≤ f x ∧ f x ≤ 2 := by
    filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hx
    rw [hp x] at hx
    have hA0 : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hA1 : x ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hE0 : 0 < Real.exp (-(x ^ 4) / 4) := Real.exp_pos _
    have hE1 : Real.exp (-(x ^ 4) / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := pow_nonneg hx0.le 4
      linarith
    have hP0 : 0 < x ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 4) / 4) := mul_pos hA0 hE0
    have hP1 : x ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 4) / 4) ≤ 1 := by
      have := mul_le_mul hA1 hE1 hE0.le (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    rw [abs_of_pos hP0] at hx
    have h8 := abs_le.mp hx
    constructor
    · linarith [h8.1]
    · linarith [h8.2]
  have hlow : ∀ M : ℝ, ∃ B : ℝ, ∀ x, B ≤ x → M * psi x ≤ f x := by
    intro M
    have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop
      (2 * M)
    have hall : ∀ᶠ x : ℝ in atTop, M * psi x ≤ f x := by
      filter_upwards [hpt, hr, eventually_ge_atTop (1 : ℝ)] with x hx hrx hx1
      have hrx' : 2 * M ≤ x ^ (1 / 2 : ℝ) := hrx
      have hx0 : 0 < x := by linarith
      have hA0 : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      have hE0 : 0 < Real.exp (-(x ^ 4) / 4) := Real.exp_pos _
      have e1 : x ^ (1 / 2 : ℝ) = x ^ (-(3 / 2 : ℝ)) * x ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hx0]
        norm_num
      have h2 : M * (1 / x ^ 2) ≤ x ^ (-(3 / 2 : ℝ)) / 2 := by
        rw [mul_one_div, div_le_iff₀ (pow_pos hx0 2)]
        linarith
      have h3 : M * (1 / x ^ 2) * Real.exp (-(x ^ 4) / 4)
          ≤ x ^ (-(3 / 2 : ℝ)) / 2 * Real.exp (-(x ^ 4) / 4) :=
        mul_le_mul_of_nonneg_right h2 hE0.le
      have h4 : M * psi x = M * (1 / x ^ 2) * Real.exp (-(x ^ 4) / 4) := by
        unfold psi
        ring
      rw [h4]
      linarith [hx.1]
    exact eventually_atTop.1 hall
  have hup : ∃ B C : ℝ, ∀ x, B ≤ x → f x ≤ C := by
    obtain ⟨B, hB⟩ := eventually_atTop.1 hpt
    exact ⟨B, 2, fun x hx => (hB x hx).2⟩
  exact core f (iteratedDerivWithin 1 f (Ioi 0)) (iteratedDerivWithin 2 f (Ioi 0))
    hf0 hf1 hf2 hlow hup
