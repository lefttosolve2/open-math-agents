import OMAStatements.S_mo_300604

namespace OMA.P300604

/-- An additive map with `T (√2 * x) = -√2 * T x`, built from a rational functional. -/
noncomputable def T (ψ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) : ℝ :=
  (ψ x : ℝ) - (ψ (Real.sqrt 2 * x) : ℝ) / Real.sqrt 2

theorem T_add (ψ : ℝ →ₗ[ℚ] ℚ) (x y : ℝ) : T ψ (x + y) = T ψ x + T ψ y := by
  simp only [T, mul_add, map_add, Rat.cast_add]
  ring

theorem T_zero (ψ : ℝ →ₗ[ℚ] ℚ) : T ψ 0 = 0 := by
  simp [T]

theorem T_neg (ψ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) : T ψ (-x) = - T ψ x := by
  have h := T_add ψ x (-x)
  rw [add_neg_cancel, T_zero] at h
  linarith

theorem T_sqrt (ψ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) :
    T ψ (Real.sqrt 2 * x) = - Real.sqrt 2 * T ψ x := by
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * (Real.sqrt 2 * x) = x + x := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  simp only [T, h2, map_add, Rat.cast_add]
  field_simp
  have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination ((ψ x : ℝ)) * this

theorem key (ψ : ℝ →ₗ[ℚ] ℚ) (β α : ℝ) :
    T ψ (β + (-1 - Real.sqrt 2) * α) =
      (2 - Real.sqrt 2) * T ψ β + (Real.sqrt 2 - 1) * T ψ (β + α) := by
  have e : β + (-1 - Real.sqrt 2) * α = β + ((-α) + -(Real.sqrt 2 * α)) := by ring
  rw [e, T_add, T_add, T_neg, T_neg, T_sqrt, T_add]
  ring

theorem T_one (ψ : ℝ →ₗ[ℚ] ℚ) (h : ψ 1 = 1) : T ψ 1 ≠ 0 := by
  intro h0
  simp only [T, mul_one, h, Rat.cast_one] at h0
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have : ((ψ (Real.sqrt 2) : ℚ) : ℝ) = Real.sqrt 2 := by
    field_simp at h0
    linarith
  exact irrational_sqrt_two.ne_rat (ψ (Real.sqrt 2)) this.symm

/-- The two-coloring of the reals by the sign of `T`. -/
noncomputable def g (ψ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) : Fin 2 := if 0 ≤ T ψ x then 0 else 1

theorem g_copy (ψ : ℝ →ₗ[ℚ] ℚ) (β α : ℝ) (h : g ψ β = g ψ (β + α)) :
    g ψ (β + (-1 - Real.sqrt 2) * α) = g ψ β := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold g at h ⊢
  rw [key]
  by_cases hb : 0 ≤ T ψ β <;> by_cases hc : 0 ≤ T ψ (β + α) <;>
    simp only [hb, hc, if_true, if_false] at h ⊢
  · rw [if_pos]
    have := mul_nonneg (show (0 : ℝ) ≤ 2 - Real.sqrt 2 by linarith) hb
    have := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 2 - 1 by linarith) hc
    linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rw [if_neg]
    rw [not_le] at hb hc
    have := mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 - Real.sqrt 2 by linarith) hb
    have := mul_neg_of_pos_of_neg (show (0 : ℝ) < Real.sqrt 2 - 1 by linarith) hc
    linarith

end OMA.P300604

open OMA.S_mo_300604 OMA.P300604 in
theorem OMA.solution : type_of% @OMA.S_mo_300604.main := by
  intro d hd H
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hT1 := T_one ψ hψ
  let i0 : Fin d := ⟨0, hd⟩
  let c : EuclideanSpace ℝ (Fin d) → Fin 2 := fun x => g ψ (x i0)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have hne : ∃ x y, c x ≠ c y := by
    refine ⟨e, -e, ?_⟩
    simp only [c, e, PiLp.neg_apply, PiLp.single_apply, if_true, g, T_neg]
    rcases lt_or_gt_of_ne hT1 with h | h
    · rw [if_neg (by linarith), if_pos (by linarith)]
      decide
    · rw [if_pos (by linarith), if_neg (by linarith)]
      decide
  have hs0 : ((-1 - Real.sqrt 2) • e) ∉
      convexHull ℝ (({0, e} : Finset (EuclideanSpace ℝ (Fin d))) : Set _) := by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    rintro ⟨a, b, ha, hb, hab, h⟩
    have h' := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i0) h
    simp only [e, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply,
      if_true, smul_eq_mul, mul_zero, zero_add, mul_one] at h'
    have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  obtain ⟨f, hf, hS, hS0⟩ := H 2 c hne {0, e} _ hs0
  have hc1 := hS 0 (by simp) e (by simp)
  have hc2 := hS0 0 (by simp)
  apply hc2
  obtain ⟨β, α, h0, h1, h2⟩ : ∃ β α : ℝ, (f 0) i0 = β ∧ (f e) i0 = β + α ∧
      (f ((-1 - Real.sqrt 2) • e)) i0 = β + (-1 - Real.sqrt 2) * α := by
    rcases hf with ⟨a, _, b, hab⟩ | hi
    · refine ⟨b i0, a, ?_, ?_, ?_⟩
      · rw [hab]
        simp
      · rw [hab]
        simp [e]
        ring
      · rw [hab]
        simp [e]
        ring
    · let A := hi.affineIsometryOfStrictConvexSpace
      have hA : ∀ v, f v = A.linearIsometry v + f 0 := by
        intro v
        have := A.map_vadd 0 v
        rw [vadd_eq_add, vadd_eq_add, add_zero] at this
        exact this
      refine ⟨(f 0) i0, (A.linearIsometry e) i0, rfl, ?_, ?_⟩
      · rw [hA e]
        simp only [PiLp.add_apply]
        ring
      · rw [hA, map_smul]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  have hc1' : g ψ β = g ψ (β + α) := by
    simpa [c, h0, h1] using hc1
  show g ψ _ = g ψ _
  rw [h0, h2]
  exact g_copy ψ β α hc1'
