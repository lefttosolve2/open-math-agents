import OMAStatements.S_oeis_a072907
import Mathlib.Tactic

-- Reduction oeis-a072907.R1 of A072907: the Dubois random-3-SAT threshold conjecture.
-- Credit: @hafidh561
--
-- Splits the target by the numerically located larger root C of log(2) - X/8 - exp(-3X/7).
-- The file proves `C` lies strictly between 7/2 and 22/5 (IVT for a root in that interval,
-- strict monotonicity beyond 43/10 for the upper bound), and derives the target from:
--   H1: the full two-sided behaviour for ratios r in [7/2, 22/5]  (the transition window),
--   H2: satisfiability probability tends to 1 for r <= 7/2   (small-density regime),
--   H3: satisfiability probability tends to 0 for r >= 22/5  (high-density regime).


namespace OMA.R_oeis_a072907_R1
open OMA.S_oeis_a072907

/-- exp(-3/2) <= 16/67 -/
lemma exp_neg_three_halves_le : Real.exp (-(3/2)) ≤ (16/67 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 4
  have hsum : ∑ i ∈ Finset.range 4, ((3/2:ℝ))^i / (i.factorial : ℝ) = (67/16 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  rw [Real.exp_neg, inv_eq_one_div]
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- exp 2 < 7.39 -/
lemma exp_two_lt : Real.exp 2 < (7.39 : ℝ) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  nlinarith [h, hp, mul_pos (sub_pos.mpr h) hp]

/-- exp(1/14) >= 15/14 -/
lemma exp_one_fourteenth_ge : (15/14 : ℝ) ≤ Real.exp (1/14) := by
  have h := Real.add_one_le_exp (x := (1/14 : ℝ))
  norm_num at h ⊢
  linarith

lemma exp_129_70_lt : Real.exp (129/70) < (5173/810 : ℝ) := by
  have h := Real.exp_sub (x := (2:ℝ)) (y := (11/70:ℝ))
  rw [show (2:ℝ) - 11/70 = 129/70 by norm_num] at h
  rw [h]
  have h2 := exp_two_lt
  have hq : (81/70 : ℝ) ≤ Real.exp (11/70) := by
    have hh := Real.add_one_le_exp (x := (11/70 : ℝ))
    norm_num at hh ⊢
    linarith
  calc Real.exp 2 / Real.exp (11/70) < 7.39 / (81/70) := by gcongr
    _ = 5173/810 := by norm_num

lemma exp_27_14_lt : Real.exp (27/14) < (10346/1500 : ℝ) := by
  have h := Real.exp_sub (x := (2:ℝ)) (y := (1/14:ℝ))
  rw [show (2:ℝ) - 1/14 = 27/14 by norm_num] at h
  rw [h]
  have h2 := exp_two_lt
  have hq := exp_one_fourteenth_ge
  calc Real.exp 2 / Real.exp (1/14) < 7.39 / (15/14) := by gcongr
    _ = 10346/1500 := by norm_num

lemma exp_one_seventh_le : Real.exp (1/7) ≤ (7/6 : ℝ) := by
  have h := Real.add_one_lt_exp (x := -(1/7 : ℝ)) (by norm_num)
  rw [Real.exp_neg] at h
  have h' : (6/7 : ℝ) * Real.exp (1/7) < 1 := by
    rw [inv_eq_one_div] at h
    rw [lt_div_iff₀ (Real.exp_pos (1/7))] at h
    linarith
  nlinarith [Real.exp_pos (1/7)]

lemma exp_fifteen_sevenths_lt : Real.exp (15/7) < (9 : ℝ) := by
  have h := Real.exp_add (2:ℝ) (1/7)
  rw [show (2:ℝ) + 1/7 = 15/7 by norm_num] at h
  rw [h]
  have h2 := exp_two_lt
  have hq := exp_one_seventh_le
  nlinarith [mul_pos (sub_pos.mpr h2) (Real.exp_pos (1/7)),
    mul_nonneg (by norm_num : (0:ℝ) ≤ 7.39) (sub_nonneg.mpr hq)]

lemma exp_neg_66_35_gt : (39/(7.39*35) : ℝ) < Real.exp (-(66/35)) := by
  have h := Real.exp_sub (x := (2:ℝ)) (y := (4/35:ℝ))
  rw [show (2:ℝ) - 4/35 = 66/35 by norm_num] at h
  have h2 := exp_two_lt
  have hq : (39/35 : ℝ) ≤ Real.exp (4/35) := by
    have hh := Real.add_one_le_exp (x := (4/35 : ℝ))
    norm_num at hh ⊢
    linarith
  have hquot : Real.exp (66/35) < (7.39*35/39 : ℝ) := by
    rw [h]
    calc Real.exp 2 / Real.exp (4/35) < 7.39 / (39/35) := by gcongr
      _ = 7.39 * 35 / 39 := by norm_num
  have hone := one_div_lt_one_div_of_lt (Real.exp_pos (66/35)) hquot
  rw [Real.exp_neg, inv_eq_one_div]
  have hL : (39/(7.39*35) : ℝ) = 1/(7.39*35/39) := by norm_num
  rw [hL]
  exact hone

lemma f_seven_halves_pos : f (7/2) > 0 := by
  unfold f
  rw [show -3 * ((7:ℝ)/2) / 7 = -(3/2) by norm_num]
  rw [show ((7:ℝ)/2)/8 = (7/16 : ℝ) by norm_num]
  have h := exp_neg_three_halves_le
  nlinarith [Real.log_two_gt_d9]

lemma f_43_10_neg : f (43/10) < 0 := by
  unfold f
  rw [show -3 * ((43:ℝ)/10) / 7 = -(129/70) by norm_num]
  rw [show ((43:ℝ)/10)/8 = (43/80 : ℝ) by norm_num]
  have h := exp_129_70_lt
  have hneg : (810/5173 : ℝ) < Real.exp (-(129/70)) := by
    have hone := one_div_lt_one_div_of_lt (Real.exp_pos (129/70)) h
    rw [Real.exp_neg, inv_eq_one_div]
    have hL : (810/5173 : ℝ) = 1/(5173/810) := by norm_num
    rw [hL]
    exact hone
  nlinarith [Real.log_two_lt_d9]

lemma exp_neg_129_70_lt : Real.exp (-(129/70)) < (7/24 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 129/70) 3
  have hsum : ∑ i ∈ Finset.range 3, ((129/70:ℝ))^i / (i.factorial : ℝ) = (44501/9800 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  nlinarith

lemma hasDerivAt_f (x : ℝ) :
    HasDerivAt f (-1/8 + 3/7 * Real.exp (-3*x/7)) x := by
  have hinner : HasDerivAt (fun y : ℝ => Real.exp (-3*y/7)) (Real.exp (-3*x/7) * (-3/7)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -3*y/7) (-3/7) x := by
      have := (hasDerivAt_id x).const_mul (-3:ℝ)
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this.const_mul (1/7:ℝ)
    exact h1.exp
  have hbase : HasDerivAt (fun y : ℝ => Real.log 2 - y/8 - Real.exp (-3*y/7))
      (0 - 1/8 - Real.exp (-3*x/7) * (-3/7)) x :=
    ((hasDerivAt_const x (Real.log 2)).sub ((hasDerivAt_id x).div_const 8)).sub hinner
  have hval : 0 - 1/8 - Real.exp (-3*x/7) * (-3/7) = -1/8 + 3/7 * Real.exp (-3*x/7) := by ring
  rw [hval] at hbase
  exact hbase

lemma f_strictAnti : StrictAntiOn f (Set.Ici (43/10)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro x _
    exact (hasDerivAt_f x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_f x).deriv]
    have hx' : (43/10:ℝ) < x := hx
    have hexp : Real.exp (-3*x/7) ≤ Real.exp (-(129/70)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have := lt_of_le_of_lt hexp exp_neg_129_70_lt
    nlinarith

lemma exists_root : ∃ x, 7/2 < x ∧ x < 43/10 ∧ f x = 0 := by
  have hcont : ContinuousOn f (Set.Icc (7/2) (43/10)) := by
    unfold f; fun_prop
  have hmem : (0:ℝ) ∈ Set.Icc (f (43/10)) (f (7/2)) :=
    ⟨le_of_lt f_43_10_neg, le_of_lt f_seven_halves_pos⟩
  obtain ⟨x, hxmem, hx0⟩ := intermediate_value_Icc' (by norm_num : (7/2:ℝ) ≤ 43/10) hcont hmem
  have hx1 : 7/2 < x := by
    rcases lt_or_eq_of_le hxmem.1 with h | h
    · exact h
    · have hp := f_seven_halves_pos
      rw [← h] at hx0
      linarith
  have hx2 : x < 43/10 := by
    rcases lt_or_eq_of_le hxmem.2 with h | h
    · exact h
    · have hp := f_43_10_neg
      rw [h] at hx0
      linarith
  exact ⟨x, hx1, hx2, hx0⟩

lemma root_le {x : ℝ} (hx : f x = 0) : x ≤ 43/10 := by
  by_contra h
  push_neg at h
  have hlt := f_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
  linarith [f_43_10_neg]

lemma C_gt : 7/2 < C := by
  obtain ⟨x, hx1, -, hx0⟩ := exists_root
  have hbdd : BddAbove {y : ℝ | f y = 0} := ⟨43/10, fun y hy => root_le hy⟩
  exact hx1.trans_le (le_csSup hbdd hx0)

lemma C_le : C ≤ 43/10 := by
  unfold C
  have hne : ({y : ℝ | f y = 0}).Nonempty := by
    obtain ⟨x, -, -, hx0⟩ := exists_root; exact ⟨x, hx0⟩
  exact csSup_le hne (fun y hy => root_le hy)

lemma C_lt : C < 22/5 := by
  have := C_le
  linarith

def H1 : Prop := ∀ r : ℝ, 7/2 ≤ r → r ≤ 22/5 →
  (Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 1) ∧
   Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 0))

def H2 : Prop := ∀ r : ℝ, r ≤ 7/2 →
  Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 1)

def H3 : Prop := ∀ r : ℝ, 22/5 ≤ r →
  Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a072907.main := by
  intro h1 h2 h3
  constructor
  · intro r hr
    by_cases h : r ≤ 7/2
    · exact h2 r h
    · push_neg at h
      exact (h1 r h.le (le_of_lt (lt_trans hr C_lt))).1
  · intro r hr
    by_cases h : 22/5 ≤ r
    · exact h3 r h
    · push_neg at h
      exact (h1 r (le_of_lt (lt_trans C_gt hr)) h.le).2

end OMA.R_oeis_a072907_R1
