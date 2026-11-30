import OMAStatements.S_mo_422941

-- Problem: mo-422941 (statement written in this run, statements/mo-422941.lean)
-- Credit: @julianibarz

namespace OMA.Mo422941

open OMA.S_mo_422941 Matrix

def genA : SL2 :=
  ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

def genB (w : ℂ) : SL2 :=
  ⟨!![1, 0; -w, 1], by simp [det_fin_two_of]⟩

def step (w : ℂ) : SL2 := genA * (genB w)⁻¹

def alpha (w : ℂ) : SL2 := genA * step w * step w * (genB w)⁻¹ * step w

def beta (w : ℂ) : SL2 := genA * step w * (genB w)⁻¹

theorem word_mem (w : ℂ) : alpha w ∈ groupLift w ∧ beta w ∈ groupLift w := by
  have hA : genA ∈ groupLift w := Subgroup.subset_closure (Or.inl rfl)
  have hB : genB w ∈ groupLift w := Subgroup.subset_closure (Or.inr rfl)
  have hBinv := (groupLift w).inv_mem hB
  have hstep : step w ∈ groupLift w := (groupLift w).mul_mem hA hBinv
  constructor
  all_goals
    simp only [alpha, beta]
    repeat' first | exact hstep | exact hA | exact hBinv | apply Subgroup.mul_mem

theorem genB_inv_matrix (w : ℂ) : ((genB w)⁻¹).1 = !![1, 0; w, 1] := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  simp [genB]
  rfl

theorem step_matrix (w : ℂ) : (step w).1 = !![1 + w, 1; w, 1] := by
  change genA.1 * ((genB w)⁻¹).1 = _
  rw [genB_inv_matrix]
  simp [genA]

theorem alpha_matrix (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    (alpha w).1 = !![-9 - 2 * w, 6 * w; -4 - 2 * w, -1 + 2 * w] := by
  change genA.1 * (step w).1 * (step w).1 * ((genB w)⁻¹).1 * (step w).1 = _
  simp only [step_matrix, genB_inv_matrix, genA, mul_fin_two]
  apply Matrix.ext
  simp only [Fin.forall_fin_two, of_apply, cons_val_zero, cons_val_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linear_combination (10 + 4 * w) * hw
  · linear_combination 4 * hw
  · linear_combination (4 + 2 * w) * hw
  · linear_combination 2 * hw

theorem beta_matrix (w : ℂ) : (beta w).1 = !![1 + 4 * w, 2; 2 * w, 1] := by
  change genA.1 * (step w).1 * ((genB w)⁻¹).1 = _
  simp only [step_matrix, genB_inv_matrix, genA, mul_fin_two]
  apply Matrix.ext
  simp only [Fin.forall_fin_two, of_apply, cons_val_zero, cons_val_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

theorem alpha_fix (w : ℂ) (hw : w ^ 2 + w + 1 = 0) (t : ℝ)
    (ht : t ^ 2 = 2 / 3) : fixesFinite (alpha w) (1 + (t : ℂ) * (1 - w)) := by
  have htc : (t : ℂ) ^ 2 = 2 / 3 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal ht
  have hscale : (-4 - 2 * w) * (1 - w) ^ 2 = -6 * (1 - w) := by
    linear_combination (2 - 2 * w) * hw
  unfold fixesFinite
  rw [alpha_matrix w hw]
  simp only [of_apply, cons_val_zero, cons_val_one]
  linear_combination 6 * (1 - w) * htc - (t : ℂ) ^ 2 * hscale

theorem beta_fix (w : ℂ) (hw : w ^ 2 + w + 1 = 0) (t : ℝ)
    (ht : t ^ 2 = 1 / 3) : fixesFinite (beta w) (1 + (t : ℂ) * (1 - w)) := by
  have htc : (t : ℂ) ^ 2 = 1 / 3 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      using congrArg Complex.ofReal ht
  have hscale : 2 * w * (1 - w) ^ 2 = 6 * (1 + w) := by
    linear_combination (2 * w - 6) * hw
  unfold fixesFinite
  rw [beta_matrix]
  simp only [of_apply, cons_val_zero, cons_val_one]
  linear_combination -6 * (1 + w) * htc - (t : ℂ) ^ 2 * hscale

theorem axis_centered (g : SL2) (d : ℂ) (r : ℝ) (hr : 0 < r)
    (hfix : ∀ t : ℝ, t ^ 2 = r → fixesFinite g (1 + (t : ℂ) * d)) :
    axisOn g 1 d {q | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = r} := by
  have hr_sq := Real.sq_sqrt hr.le
  have hr_pos := Real.sqrt_pos.2 hr
  refine Or.inl ⟨-Real.sqrt r, Real.sqrt r, by linarith, hfix _ ?_, hfix _ hr_sq, ?_⟩
  · simpa only [neg_sq] using hr_sq
  · ext q
    change (0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = r) ↔
      (0 < q.2 ∧ (q.1 - -Real.sqrt r) * (q.1 - Real.sqrt r) + q.2 ^ 2 = 0)
    constructor <;> rintro ⟨hpos, hq⟩ <;> exact ⟨hpos, by nlinarith only [hq, hr_sq]⟩

end OMA.Mo422941

open OMA.Mo422941 OMA.S_mo_422941 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_422941.main := by
  intro w hw3 hw1
  have hw : w ^ 2 + w + 1 = 0 := by
    have hprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      linear_combination hw3
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hw1)
  obtain ⟨ha, hb⟩ := word_mem w
  refine ⟨alpha w, ha, beta w, hb, ?_, ?_, 1, 1 - w,
    {q | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 2 / 3},
    {q | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1 / 3}, ?_, ?_, ?_, ?_⟩
  · refine ⟨100, by norm_num, ?_⟩
    rw [alpha_matrix w hw, trace_fin_two_of]
    push_cast
    ring
  · rintro ⟨r, hr, htrace⟩
    have hneg : (trace (beta w).1) ^ 2 = (-12 : ℂ) := by
      rw [beta_matrix, trace_fin_two_of]
      linear_combination 16 * hw
    rw [hneg] at htrace
    have hre := congrArg Complex.re htrace
    norm_num at hre
    linarith
  · exact sub_ne_zero.mpr hw1.symm
  · exact axis_centered _ _ (2 / 3) (by norm_num) (alpha_fix w hw)
  · exact axis_centered _ _ (1 / 3) (by norm_num) (beta_fix w hw)
  · apply Set.disjoint_left.2
    rintro q ⟨_, hL⟩ ⟨_, hK⟩
    linarith only [hL, hK]
