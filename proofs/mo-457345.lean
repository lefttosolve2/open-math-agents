import OMAStatements.S_mo_457345
import Mathlib

open Set OMA.S_mo_457345
open scoped NNReal

private noncomputable def flow (M a : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (M * z.1) * (z.2 + a) - a

private theorem flow_deriv (M a t x : ℝ) :
    HasDerivAt (fun r => flow M a (r, x)) (Real.exp (M * t) * M * (x + a)) t := by
  unfold flow
  simpa using (((hasDerivAt_id t).const_mul M).exp.mul_const (x + a)).sub_const a

private theorem regular (M a : ℝ) : RegularFlow (flow M a) := by
  refine ⟨?_, ?_, fun y => M * (y + a), by fun_prop, ?_⟩
  · simp [flow]
  · intro s t x
    simp [flow, mul_add, Real.exp_add, mul_assoc]
  · intro t x
    change HasDerivAt (fun r => flow M a (r, x)) (M * (flow M a (t, x) + a)) t
    convert flow_deriv M a t x using 1
    simp [flow]
    ring

private theorem observation_lip (M : ℝ) (hM : 0 < M) :
    LipschitzOnWith 1 (flow M (1 / (M * Real.exp M))) (Icc 0 1 ×ˢ ({0} : Set ℝ)) := by
  let a := 1 / (M * Real.exp M)
  have ht : LipschitzOnWith 1 (fun r => flow M a (r, 0)) (Icc 0 1) := by
    apply (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun t => Real.exp (M * t) * M * (0 + a))
      (fun t _ => (flow_deriv M a t 0).hasDerivWithinAt)
    intro t ht
    have ha : 0 < a := by dsimp [a]; positivity
    change ‖Real.exp (M * t) * M * (0 + a)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (M * t) ≤ Real.exp M :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    calc
      Real.exp (M * t) * M * (0 + a) ≤ Real.exp M * M * (0 + a) := by gcongr
      _ = 1 := by
        simp only [zero_add, a]
        field_simp
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  obtain ⟨t, x⟩ := z
  obtain ⟨s, y⟩ := w
  have hx : x = 0 := hz.2
  have hy : y = 0 := hw.2
  subst x
  subst y
  simpa [Prod.dist_eq, a] using ht.dist_le_mul t hz.1 s hw.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, hC⟩
  let M : ℝ := 2 * ((C : ℝ) + 1)
  have hM : 0 < M := by dsimp [M]; linarith [C.property]
  let a : ℝ := 1 / (M * Real.exp M)
  have ha : 0 < a := by dsimp [a]; positivity
  let F := flow M a
  obtain ⟨G, hagree, hsemi, hlip⟩ :=
    hC ℝ 1 ({0} : Set ℝ) 1 F (by norm_num) (regular M a) (observation_lip M hM)
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hfull : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
  have hGhalf : G (1 / 2, 0) = F (1 / 2, 0) := hagree ⟨hhalf, h0⟩
  have hGfull : G (1, 0) = F (1, 0) := hagree ⟨hfull, h0⟩
  have hs := hsemi.2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) 0
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hGhalf, hGfull] at hs
  have hle := hlip.dist_le_mul (1 / 2, F (1 / 2, 0))
    (show ((1 / 2 : ℝ), F (1 / 2, 0)) ∈ Icc 0 1 ×ˢ (univ : Set ℝ) from ⟨hhalf, trivial⟩)
    (1 / 2, 0) (show ((1 / 2 : ℝ), (0 : ℝ)) ∈ Icc 0 1 ×ˢ (univ : Set ℝ) from ⟨hhalf, trivial⟩)
  rw [← hs, hGhalf] at hle
  have hdelta : 0 < F (1 / 2, 0) := by
    have hh : 1 < Real.exp (M * (1 / 2)) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by positivity)
    simp only [F, flow, zero_add]
    nlinarith
  have hfactor : F (1, 0) - F (1 / 2, 0) =
      Real.exp (M * (1 / 2)) * F (1 / 2, 0) := by
    simp only [F, flow, zero_add]
    rw [show M * 1 = M * (1 / 2) + M * (1 / 2) by ring, Real.exp_add]
    ring
  simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
    mul_one, abs_of_pos hdelta, hfactor, abs_of_pos (mul_pos (Real.exp_pos _) hdelta)] at hle
  rw [max_eq_right hdelta.le] at hle
  have hb : Real.exp (M * (1 / 2)) ≤ (C : ℝ) :=
    (mul_le_mul_iff_left₀ hdelta).mp (by simpa [mul_comm] using hle)
  have hexp := Real.add_one_le_exp (M * (1 / 2))
  dsimp [M] at hexp
  linarith
