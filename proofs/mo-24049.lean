import OMAStatements.S_mo_24049

namespace OMA.P_mo_24049

open OMA.S_mo_24049 MeasureTheory

theorem solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hswap hneg hXY_swap hXY_neg hβ
  dsimp only
  intro hInt a
  let u : ℝ → ℝ := fun z => if 0 < z then z ^ 2 else -β * z ^ 2
  let Z : ℝ → Ω → ℝ := fun c w => c * X w + (1 - c) * Y w
  have hu_symm : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
    intro z
    dsimp only [u]
    rcases lt_trichotomy 0 z with hz | rfl | hz
    · rw [if_pos hz, if_neg (by linarith)]; ring
    · simp
    · rw [if_neg (by linarith), if_pos (by linarith)]; ring
  have hneg_eq : ∀ c : ℝ, (∫ w, u (-(Z c w)) ∂μ) = ∫ w, u (Z c w) ∂μ := by
    intro c
    have hcomp : (fun w => u (-(Z c w))) = (fun w => u (Z c w)) ∘ neg := by
      ext w
      simp only [Function.comp_apply, Z, (hXY_neg w).1, (hXY_neg w).2]
      congr 1; ring
    rw [hcomp]
    exact hneg.integral_comp neg.measurableEmbedding (fun w => u (Z c w))
  have hswap_eq : (∫ w, u (Z (1 - a) w) ∂μ) = ∫ w, u (Z a w) ∂μ := by
    have hcomp : (fun w => u (Z (1 - a) w)) = (fun w => u (Z a w)) ∘ swap := by
      ext w
      simp only [Function.comp_apply, Z, (hXY_swap w).1, (hXY_swap w).2]
      congr 1; ring
    rw [hcomp]
    exact hswap.integral_comp swap.measurableEmbedding (fun w => u (Z a w))
  have hInt_neg : ∀ c : ℝ, Integrable (fun w => u (-(Z c w))) μ := by
    intro c
    have hcomp : (fun w => u (-(Z c w))) = (fun w => u (Z c w)) ∘ neg := by
      ext w
      simp only [Function.comp_apply, Z, (hXY_neg w).1, (hXY_neg w).2]
      congr 1; ring
    rw [hcomp]
    exact hneg.integrable_comp_emb neg.measurableEmbedding |>.mpr (hInt c)
  have hInt_pair : ∀ c : ℝ, Integrable (fun w => u (Z c w) + u (-(Z c w))) μ :=
    fun c => (hInt c).add (hInt_neg c)
  have hpt : ∀ w : Ω,
      (u (Z a w) + u (-(Z a w))) + (u (Z (1 - a) w) + u (-(Z (1 - a) w))) ≤
        2 * (u (Z (1 / 2) w) + u (-(Z (1 / 2) w))) := by
    intro w
    rw [hu_symm, hu_symm, hu_symm]
    have hsq : 2 * Z (1 / 2) w ^ 2 ≤ Z a w ^ 2 + Z (1 - a) w ^ 2 := by
      dsimp only [Z]
      nlinarith [sq_nonneg ((2 * a - 1) * (X w - Y w))]
    have h1β : 1 - β ≤ 0 := by linarith
    nlinarith
  have hint_le : (∫ w, (u (Z a w) + u (-(Z a w))) +
      (u (Z (1 - a) w) + u (-(Z (1 - a) w))) ∂μ) ≤
      ∫ w, 2 * (u (Z (1 / 2) w) + u (-(Z (1 / 2) w))) ∂μ :=
    integral_mono ((hInt_pair a).add (hInt_pair (1 - a))) ((hInt_pair (1 / 2)).const_mul 2) hpt
  rw [integral_add (hInt_pair a) (hInt_pair (1 - a)),
    integral_add (hInt a) (hInt_neg a),
    integral_add (hInt (1 - a)) (hInt_neg (1 - a)),
    integral_const_mul, integral_add (hInt (1 / 2)) (hInt_neg (1 / 2)),
    hneg_eq a, hneg_eq (1 - a), hneg_eq (1 / 2), hswap_eq] at hint_le
  dsimp only [u, Z] at hint_le
  linarith

end OMA.P_mo_24049

theorem OMA.solution : type_of% @OMA.S_mo_24049.main :=
  OMA.P_mo_24049.solution
