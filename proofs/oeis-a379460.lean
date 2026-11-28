import OMAStatements.S_oeis_a379460

/-! Proof of OMA.S_oeis_a379460.main: row g.f.s give (1+t)f_n = D^n((1+t)/(1-t)) with D = ((1+t)/(1-t)) d/dt, and by the chain rule B^(n+1) = (D^n phi)(B). -/

namespace OMA.S_oeis_a379460

open PowerSeries Nat

open Finset

/-- row generating function -/
noncomputable def fA (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k => (A n k : ℚ)

theorem coeff_one_sub_X_mul (f : PowerSeries ℚ) (k : ℕ) :
    coeff (k + 1) ((1 - X) * f) = coeff (k + 1) f - coeff k f := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

theorem coeff_one_sub_X_mul_zero (f : PowerSeries ℚ) :
    coeff 0 ((1 - X) * f) = coeff 0 f := by
  rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero]

theorem f0 : (1 - X) * fA 0 = 1 := by
  ext k
  rcases k with _ | k
  · rw [coeff_one_sub_X_mul_zero]; simp [fA, A]
  · rw [coeff_one_sub_X_mul]; simp [fA, A, coeff_one]

theorem fsucc (n : ℕ) : (1 - X) * fA (n + 1) = d⁄dX ℚ ((1 + X) * fA n) := by
  ext k
  rw [coeff_derivative, add_mul, one_mul, map_add, coeff_succ_X_mul]
  rcases k with _ | k
  · rw [coeff_one_sub_X_mul_zero]; simp only [fA, coeff_mk, A]; push_cast; ring
  · rw [coeff_one_sub_X_mul]; simp only [fA, coeff_mk, A]; push_cast; ring

/-- `phiS = (1 + X) / (1 - X)` -/
noncomputable def phiS : PowerSeries ℚ := (1 + X) * (1 - X)⁻¹

theorem inv_mul_one_sub : (1 - X : PowerSeries ℚ)⁻¹ * (1 - X) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

noncomputable def gA (n : ℕ) : PowerSeries ℚ := (1 + X) * fA n

theorem g0 : gA 0 = phiS := by
  have : fA 0 = (1 - X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), mul_comm, f0]
  rw [gA, this, phiS]

theorem gsucc (n : ℕ) : gA (n + 1) = phiS * d⁄dX ℚ (gA n) := by
  rw [gA, gA, phiS, ← fsucc, show (1 + X) * (1 - X : PowerSeries ℚ)⁻¹ * ((1 - X) * fA (n + 1)) =
    (1 + X) * ((1 - X : PowerSeries ℚ)⁻¹ * (1 - X)) * fA (n + 1) by ring, inv_mul_one_sub, mul_one]

theorem A_eq_cc (n : ℕ) : (A n 0 : ℚ) = constantCoeff (gA n) := by
  have : constantCoeff (fA n) = (A n 0 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff_apply, fA, coeff_mk]
  rw [gA, map_mul, this]; simp

/-! ### Substitution -/

section subst
variable (B : PowerSeries ℚ) (h0 : constantCoeff B = 0) (hB : (1 - B) * d⁄dX ℚ B = 1 + B)
include h0

theorem cc_subst (g : PowerSeries ℚ) :
    constantCoeff (g.subst B : PowerSeries ℚ) = constantCoeff g := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  have := constantCoeff_subst (R := ℚ) hs g
  have h0' : MvPowerSeries.constantCoeff B = 0 := h0
  rw [show constantCoeff (g.subst B : PowerSeries ℚ) = MvPowerSeries.constantCoeff (g.subst B) from rfl,
    this, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_pow, h0', zero_pow hd, smul_zero]

include hB in
theorem phi_subst : (phiS.subst B : PowerSeries ℚ) = d⁄dX ℚ B := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hne : (1 - B) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [h0] at this
  apply mul_left_cancel₀ hne
  have h1s : (subst B (1 : PowerSeries ℚ) : PowerSeries ℚ) = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  have h1 : (1 - B) * (((1 - X : PowerSeries ℚ)⁻¹).subst B : PowerSeries ℚ) = 1 := by
    have := congrArg (fun f : PowerSeries ℚ => (f.subst B : PowerSeries ℚ)) inv_mul_one_sub
    simp only [subst_mul hs, subst_sub hs, subst_X hs] at this
    rw [h1s] at this
    linear_combination this
  rw [hB, phiS, subst_mul hs, subst_add hs, subst_X hs, h1s]
  linear_combination (1 + B) * h1

include hB in
theorem iter (n : ℕ) : (d⁄dX ℚ)^[n] (d⁄dX ℚ B) = ((gA n).subst B : PowerSeries ℚ) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n with
  | zero => rw [Function.iterate_zero_apply, g0, phi_subst B h0 hB]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_subst hs, ← phi_subst B h0 hB, gsucc,
      subst_mul hs, mul_comm]

include hB in
theorem key (n : ℕ) : (A n 0 : ℚ) = ((n + 1) ! : ℚ) * coeff (n + 1) B := by
  have h := coeff_iterate_derivative B (n + 1) 0
  rw [Function.iterate_succ_apply, iter B h0 hB, coeff_zero_eq_constantCoeff_apply, cc_subst B h0,
    ← A_eq_cc, zero_add] at h
  rw [h]
  simp [Nat.one_ascFactorial]
end subst

/-! ### Existence -/

/-- coefficients of the solution -/
noncomputable def bb : ℕ → ℚ
  | 0 => 0
  | n + 1 => ((if n = 0 then 1 else 0) + bb n +
      ∑ i : Fin n, bb (i.val + 1) * ((n - i.val : ℕ) : ℚ) * bb (n - i.val)) / (n + 1)
decreasing_by
  all_goals omega

theorem bb_succ (n : ℕ) : bb (n + 1) * (n + 1) = (if n = 0 then 1 else 0) + bb n +
    ∑ i ∈ range n, bb (i + 1) * ((n - i : ℕ) : ℚ) * bb (n - i) := by
  rw [bb, ← Fin.sum_univ_eq_sum_range (fun i => bb (i + 1) * ((n - i : ℕ) : ℚ) * bb (n - i))]
  field_simp

theorem exists_B : ∃ B : PowerSeries ℚ, constantCoeff B = 0 ∧ (1 - B) * d⁄dX ℚ B = 1 + B := by
  refine ⟨PowerSeries.mk bb, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, bb]
  · ext n
    rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', map_add, coeff_one]
    simp only [coeff_derivative, coeff_mk]
    rw [bb_succ]
    have hb0 : bb 0 = 0 := by rw [bb]
    rw [hb0, zero_mul, add_zero]
    have : ∀ i ∈ range n, bb (i + 1) * (bb (n - (i + 1) + 1) * ((n - (i + 1) : ℕ) + 1 : ℚ)) =
        bb (i + 1) * ((n - i : ℕ) : ℚ) * bb (n - i) := by
      intro i hi
      have hi' : i < n := mem_range.mp hi
      rw [show n - (i + 1) + 1 = n - i by omega]
      have : ((n - (i + 1) : ℕ) : ℚ) + 1 = ((n - i : ℕ) : ℚ) := by
        rw [show n - i = (n - (i + 1)) + 1 by omega]; push_cast; ring
      rw [this]; ring
    rw [sum_congr rfl this]
    split_ifs <;> ring

theorem solution_main :
    (∃ B : PowerSeries ℚ, constantCoeff B = 0 ∧ (1 - B) * d⁄dX ℚ B = 1 + B) ∧
    ∀ B : PowerSeries ℚ, constantCoeff B = 0 → (1 - B) * d⁄dX ℚ B = 1 + B →
      ∀ n : ℕ, (A n 0 : ℚ) = ((n + 1) ! : ℚ) * coeff (n + 1) B :=
  ⟨exists_B, fun B h0 hB n => key B h0 hB n⟩

end OMA.S_oeis_a379460

theorem OMA.solution : type_of% @OMA.S_oeis_a379460.main := OMA.S_oeis_a379460.solution_main
