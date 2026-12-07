import OMAStatements.S_mo_495534

noncomputable section


namespace OMA.S_mo_495534
open Real Set
open scoped ContDiff

/-- The lift of a height function on the three-torus, in angular coordinates.
The last angle is the base of the product torus bundle. -/
def height (x y t : ℝ) : ℝ := cos x + (2 + cos y) * sin t

theorem dx_height (x y t : ℝ) : dx height x y t = -sin x := by
  exact ((Real.hasDerivAt_cos x).add_const _).deriv

theorem dy_height (x y t : ℝ) : dy height x y t = -sin y * sin t := by
  exact ((Real.hasDerivAt_cos y).const_add 2 |>.mul_const (sin t) |>.const_add (cos x)).deriv

theorem dt_height (x y t : ℝ) : dt height x y t = (2 + cos y) * cos t := by
  exact (((Real.hasDerivAt_sin t).const_mul (2 + cos y)).const_add (cos x)).deriv

theorem mcrit (x y t : ℝ) (hc : Critical height x y t) :
    sin x = 0 ∧ sin y = 0 ∧ cos t = 0 := by
  rcases hc with ⟨hx, hy, ht⟩
  rw [dx_height, neg_eq_zero] at hx
  rw [dt_height] at ht
  have hpos : 0 < 2 + cos y := by linarith [Real.neg_one_le_cos y]
  have ht := (mul_eq_zero.mp ht).resolve_left (ne_of_gt hpos)
  have hn : sin t ≠ 0 := by
    rcases Real.cos_eq_zero_iff_sin_eq.mp ht with h | h <;> rw [h] <;> norm_num
  rw [dy_height] at hy
  exact ⟨hx, neg_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hn), ht⟩

theorem hessianCritical (x y t : ℝ) (hc : Critical height x y t) :
    (Hessian height x y t).det ≠ 0 := by
  obtain ⟨hx, hy, ht⟩ := mcrit x y t hc
  have hpos : 0 < 2 + cos y := by linarith [Real.neg_one_le_cos y]
  have hx' : cos x ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hx with h | h <;> rw [h] <;> norm_num
  have hy' : cos y ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hy with h | h <;> rw [h] <;> norm_num
  have ht' : sin t ≠ 0 := by
    rcases Real.cos_eq_zero_iff_sin_eq.mp ht with h | h <;> rw [h] <;> norm_num
  simp only [Hessian]
  unfold dx dy dt
  change (Matrix.det !![
    deriv (fun a => dx height a y t) x, deriv (fun a => dx height x a t) y,
      deriv (fun a => dx height x y a) t;
    deriv (fun a => dy height a y t) x, deriv (fun a => dy height x a t) y,
      deriv (fun a => dy height x y a) t;
    deriv (fun a => dt height a y t) x, deriv (fun a => dt height x a t) y,
      deriv (fun a => dt height x y a) t]) ≠ 0
  simp_rw [dx_height, dy_height, dt_height]
  have d₁ : deriv (fun a => -sin a) x = -cos x := (Real.hasDerivAt_sin x).neg.deriv
  have d₃ : deriv (fun a => (2 + cos y) * cos a) t = (2 + cos y) * -sin t :=
    ((Real.hasDerivAt_cos t).const_mul _).deriv
  simp [hx, hy, ht, d₁, d₃, Matrix.det_fin_three, hx', hy', ht', hpos.ne']

theorem degenerate (x y : ℝ) :
    dy height x y 0 = 0 ∧ dy (dy height) x y 0 = 0 ∧ dx (dy height) x y 0 = 0 := by
  have h (a b : ℝ) : dy height a b 0 = 0 := by simp [dy_height]
  refine ⟨h _ _, ?_, ?_⟩
  · change deriv (fun b => dy height x b 0) y = 0
    simp [h]
  · change deriv (fun a => dy height a y 0) x = 0
    simp [h]

theorem sinFinite (v : ℝ) :
    {t ∈ Icc (-(π / 2)) (3 * π / 2) | sin t = v}.Finite := by
  let A := {t ∈ Icc (-(π / 2)) (π / 2) | sin t = v}
  let B := {t ∈ Icc (π / 2) (3 * π / 2) | sin t = v}
  have hA : A.Finite := by
    apply Set.Finite.of_finite_image (f := sin)
    · exact (Set.finite_singleton v).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
    · intro x hx y hy h
      exact Real.strictMonoOn_sin.injOn hx.1 hy.1 h
  have hB : B.Finite := by
    apply Set.Finite.of_finite_image (f := fun t => π - t)
    · apply hA.subset
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, by simpa using ht.2⟩
    · intro x hx y hy h
      linarith
  apply (hA.union hB).subset
  intro t ht
  by_cases hle : t ≤ π / 2
  · exact Or.inl ⟨⟨ht.1.1, hle⟩, ht.2⟩
  · exact Or.inr ⟨⟨le_of_not_ge hle, ht.1.2⟩, ht.2⟩

theorem finiteBadSlices (s : ℝ) :
    {t ∈ Icc (-(π / 2)) (3 * π / 2) | ¬ IsRegularSlice height s t}.Finite := by
  let V : Finset ℝ := {0, s - 1, (s - 1) / 3, s + 1, (s + 1) / 3}
  apply (Set.Finite.biUnion V.finite_toSet (fun v _ => sinFinite v)).subset
  intro t ht
  rcases ht with ⟨htI, htbad⟩
  unfold IsRegularSlice at htbad
  push Not at htbad
  obtain ⟨x, y, hxy, hx, hy⟩ := htbad
  rw [dx_height, neg_eq_zero] at hx
  rw [dy_height] at hy
  have hs : sin t ∈ V := by
    by_cases hzero : sin t = 0
    · simp [V, hzero]
    have hy0 : sin y = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hzero)
    rcases Real.sin_eq_zero_iff_cos_eq.mp hx with h₁ | h₁ <;>
      rcases Real.sin_eq_zero_iff_cos_eq.mp hy0 with h₂ | h₂ <;>
      simp only [height, h₁, h₂] at hxy
    all_goals
      simp only [V, Finset.mem_insert, Finset.mem_singleton]
      rcases (show sin t = s - 1 ∨ sin t = (s - 1) / 3 ∨
          sin t = s + 1 ∨ sin t = (s + 1) / 3 by
        first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
          exact Or.inr (Or.inr (Or.inl (by linarith))) |
          exact Or.inr (Or.inr (Or.inr (by linarith)))) with h | h | h | h
      all_goals simp [h]
  exact mem_iUnion₂.mpr ⟨sin t, hs, htI, rfl⟩

theorem heightSmooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => height p.1 p.2.1 p.2.2) := by
  unfold height
  fun_prop

theorem heightPeriodic :
    (∀ y t, Function.Periodic (fun x => height x y t) (2 * π)) ∧
    (∀ x t, Function.Periodic (fun y => height x y t) (2 * π)) ∧
    (∀ x y, Function.Periodic (height x y) (2 * π)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y t x
    simp only [height, Real.cos_periodic x]
  · intro x t y
    simp only [height, Real.cos_periodic y]
  · intro x y t
    simp only [height, Real.sin_periodic t]

end OMA.S_mo_495534

open OMA.S_mo_495534

theorem OMA.solution : type_of% @OMA.S_mo_495534.main := by
  obtain ⟨hx, hy, ht⟩ := heightPeriodic
  refine ⟨height, heightSmooth, hx, hy, ht, hessianCritical, finiteBadSlices, ?_⟩
  intro y
  exact ⟨by rw [dx_height, Real.sin_zero, neg_zero], degenerate 0 y⟩
