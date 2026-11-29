import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- Left endpoint of the transformed output cell for count `y`. -/
noncomputable def dualCellStart (y : ℕ) : ℝ := 2 * Real.sqrt (y : ℝ)

/-- Length of the transformed output cell for count `y`. -/
noncomputable def dualCellWidth (y : ℕ) : ℝ := dualCellStart (y + 1) - dualCellStart y

theorem dualCellStart_nonneg (y : ℕ) : 0 ≤ dualCellStart y := by
  unfold dualCellStart
  positivity

theorem dualCellStart_mono : Monotone dualCellStart := by
  intro j k h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr h)) (by norm_num)

theorem dualCellWidth_pos (y : ℕ) : 0 < dualCellWidth y := by
  unfold dualCellWidth dualCellStart
  have h := Real.sqrt_lt_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))
    (by exact_mod_cast Nat.lt_succ_self y : (y : ℝ) < ((y + 1 : ℕ) : ℝ))
  linarith

theorem dualCellWidth_le_two (y : ℕ) : dualCellWidth y ≤ 2 := by
  have h : Real.sqrt ((y + 1 : ℕ) : ℝ) ≤ Real.sqrt (y : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (y : ℝ) + 1)]
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)), Real.sqrt_nonneg (y : ℝ)]
  unfold dualCellWidth dualCellStart
  linarith

@[simp]
theorem sum_dualCellWidth (n : ℕ) :
    ∑ y ∈ Finset.range n, dualCellWidth y = dualCellStart n := by
  induction n with
  | zero => simp [dualCellStart]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [dualCellWidth]

@[simp]
theorem dualCellStart_sq (m : ℕ) : dualCellStart (m ^ 2) = 2 * (m : ℝ) := by
  simp [dualCellStart, Nat.cast_pow, Real.sqrt_sq, Nat.cast_nonneg]

/-- Discrete exponential envelope starting at the cutoff count `a`. -/
noncomputable def dualTail (a : ℕ) (b : ℝ) (y : ℕ) : ℝ :=
  Real.exp (-(max (dualCellStart y - dualCellStart a) 0) / b)

theorem dualTail_pos (a : ℕ) (b : ℝ) (y : ℕ) : 0 < dualTail a b y :=
  Real.exp_pos _

theorem dualTail_le_one (a : ℕ) {b : ℝ} (hb : 0 < b) (y : ℕ) :
    dualTail a b y ≤ 1 := by
  unfold dualTail
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) hb.le

theorem dualTail_eq_one {a y : ℕ} (h : y ≤ a) (b : ℝ) : dualTail a b y = 1 := by
  simp [dualTail, max_eq_right (sub_nonpos.mpr (dualCellStart_mono h))]

theorem dualTail_eq_exp {a y : ℕ} (h : a ≤ y) (b : ℝ) :
    dualTail a b y = Real.exp ((dualCellStart a - dualCellStart y) / b) := by
  unfold dualTail
  rw [max_eq_left (sub_nonneg.mpr (dualCellStart_mono h)), neg_sub]

/-- Unnormalized flat reference with controlled exponential tail. -/
noncomputable def dualBase (a : ℕ) (b : ℝ) (y : ℕ) : ℝ :=
  dualCellWidth y * dualTail a b y

theorem dualBase_pos (a : ℕ) (b : ℝ) (y : ℕ) : 0 < dualBase a b y :=
  mul_pos (dualCellWidth_pos y) (dualTail_pos a b y)

private theorem dualBase_telescoping {a y : ℕ} (hay : a ≤ y) {b : ℝ} (hb : 0 < b) :
    dualBase a b y ≤
      b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1)) := by
  let w := dualCellWidth y
  let z := dualTail a b (y + 1)
  have hw : 0 ≤ w := (dualCellWidth_pos y).le
  have hz : 0 < z := dualTail_pos a b (y + 1)
  have hstep : dualTail a b y = Real.exp (w / b) * z := by
    rw [dualTail_eq_exp hay, show z = _ from dualTail_eq_exp (by omega : a ≤ y + 1) b,
      ← Real.exp_add]
    congr 1
    unfold w dualCellWidth
    ring
  have h₁ : w ≤ b * (Real.exp (w / b) - 1) := by
    have h : w / b ≤ Real.exp (w / b) - 1 := by linarith [Real.add_one_le_exp (w / b)]
    simpa [mul_comm] using (div_le_iff₀ hb).mp h
  have h₂ : Real.exp (w / b) ≤ Real.exp (2 / b) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (dualCellWidth_le_two y) hb.le)
  change w * dualTail a b y ≤ _
  rw [hstep]
  calc
    w * (Real.exp (w / b) * z) ≤ w * (Real.exp (2 / b) * z) := by gcongr
    _ ≤ (b * (Real.exp (w / b) - 1)) * (Real.exp (2 / b) * z) := by gcongr
    _ = _ := by ring

private theorem dualBase_le_prefix_add_telescoping (a y : ℕ) {b : ℝ} (hb : 0 < b) :
    dualBase a b y ≤ (if y < a then dualCellWidth y else 0) +
      b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1)) := by
  by_cases hy : y < a
  · simp [hy, dualBase, dualTail_eq_one hy.le, dualTail_eq_one (by omega : y + 1 ≤ a)]
  · simpa [hy] using dualBase_telescoping (Nat.le_of_not_gt hy) hb

theorem dualBase_partial_sum_le (a n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ y ∈ Finset.range n, dualBase a b y ≤ dualCellStart a + b * Real.exp (2 / b) := by
  classical
  have hp : (∑ y ∈ Finset.range n, if y < a then dualCellWidth y else 0) ≤ dualCellStart a := by
    rw [← Finset.sum_filter, ← sum_dualCellWidth]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simpa using (Finset.mem_filter.mp hk).2
    · intro k _ _
      exact (dualCellWidth_pos k).le
  have ht : (∑ y ∈ Finset.range n, (dualTail a b y - dualTail a b (y + 1))) ≤ 1 := by
    calc
      _ = dualTail a b 0 - dualTail a b n := by
        clear hp
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          simp
      _ ≤ 1 := by
        rw [dualTail_eq_one (Nat.zero_le a)]
        linarith [dualTail_pos a b n]
  calc
    _ ≤ ∑ y ∈ Finset.range n, ((if y < a then dualCellWidth y else 0) +
        b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1))) :=
      Finset.sum_le_sum (fun y _ => dualBase_le_prefix_add_telescoping a y hb)
    _ = (∑ y ∈ Finset.range n, if y < a then dualCellWidth y else 0) +
        b * Real.exp (2 / b) *
          (∑ y ∈ Finset.range n, (dualTail a b y - dualTail a b (y + 1))) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ b * Real.exp (2 / b))]

theorem dualBase_summable (a : ℕ) {b : ℝ} (hb : 0 < b) : Summable (dualBase a b) :=
  summable_of_sum_range_le (fun y => (dualBase_pos a b y).le)
    (fun n => dualBase_partial_sum_le a n hb)

theorem dualBase_total_le (a : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑' y, dualBase a b y ≤ dualCellStart a + b * Real.exp (2 / b) :=
  (dualBase_summable a hb).tsum_le_of_sum_range_le (fun n => dualBase_partial_sum_le a n hb)

theorem dualBase_total_ge (a : ℕ) {b : ℝ} (hb : 0 < b) :
    dualCellStart a ≤ ∑' y, dualBase a b y := by
  rw [← sum_dualCellWidth a]
  calc
    _ = ∑ y ∈ Finset.range a, dualBase a b y := by
      apply Finset.sum_congr rfl
      intro y hy
      simp [dualBase, dualTail_eq_one (Nat.le_of_lt (Finset.mem_range.mp hy))]
    _ ≤ _ := (dualBase_summable a hb).sum_le_tsum _ (fun y _ => (dualBase_pos a b y).le)

/-- Reference weights with a fixed boost on the lowest counts. -/
noncomputable def dualWeight (a : ℕ) (b c : ℝ) (B y : ℕ) : ℝ :=
  dualBase a b y * Real.exp (if y ≤ B then c else 0)

theorem dualWeight_pos (a : ℕ) (b c : ℝ) (B y : ℕ) : 0 < dualWeight a b c B y :=
  mul_pos (dualBase_pos a b y) (Real.exp_pos _)

theorem dualBase_le_dualWeight (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualBase a b y ≤ dualWeight a b c B y := by
  unfold dualWeight
  have h : 1 ≤ Real.exp (if y ≤ B then c else 0) := by
    rw [Real.one_le_exp_iff]
    split <;> positivity
  simpa using mul_le_mul_of_nonneg_left h (dualBase_pos a b y).le

theorem dualWeight_le_exp_mul_base (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualWeight a b c B y ≤ Real.exp c * dualBase a b y := by
  unfold dualWeight
  rw [mul_comm (Real.exp c)]
  apply mul_le_mul_of_nonneg_left _ (dualBase_pos a b y).le
  rw [Real.exp_le_exp]
  split <;> linarith

theorem dualWeight_summable (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (dualWeight a b c B) :=
  (dualBase_summable a hb).mul_left (Real.exp c) |>.of_nonneg_of_le
    (fun y => (dualWeight_pos a b c B y).le) (dualWeight_le_exp_mul_base a b hc B)

/-- Normalizing constant for the flat-root reference count law. -/
noncomputable def dualZ (a : ℕ) (b c : ℝ) (B : ℕ) : ℝ :=
  ∑' y, dualWeight a b c B y

theorem dualZ_pos (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    0 < dualZ a b c B :=
  (dualWeight_pos a b c B 0).trans_le
    ((dualWeight_summable a hb hc B).le_tsum 0 (fun y _ => (dualWeight_pos a b c B y).le))

theorem dualZ_ge (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    dualCellStart a ≤ dualZ a b c B :=
  (dualBase_total_ge a hb).trans ((dualBase_summable a hb).tsum_le_tsum
    (dualBase_le_dualWeight a b hc B) (dualWeight_summable a hb hc B))

noncomputable def dualPrefix (a y : ℕ) : ℝ :=
  if y < a then dualCellWidth y else 0

theorem dualPrefix_nonneg (a y : ℕ) : 0 ≤ dualPrefix a y := by
  unfold dualPrefix
  split
  · exact (dualCellWidth_pos y).le
  · exact le_rfl

theorem dualPrefix_le_dualWeight (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualPrefix a y ≤ dualWeight a b c B y := by
  apply le_trans _ (dualBase_le_dualWeight a b hc B y)
  unfold dualPrefix
  split
  · rename_i hy
    simp [dualBase, dualTail_eq_one hy.le]
  · exact (dualBase_pos a b y).le

theorem dualPrefix_summable (a : ℕ) : Summable (dualPrefix a) :=
  summable_of_ne_finset_zero (s := Finset.range a) (fun y hy => by
    simp [dualPrefix, show ¬ y < a by simpa using hy])

theorem dualPrefix_tsum (a : ℕ) : ∑' y, dualPrefix a y = dualCellStart a := by
  rw [tsum_eq_sum (s := Finset.range a) (by
      intro y hy
      simp [dualPrefix, show ¬ y < a by simpa using hy])]
  rw [← sum_dualCellWidth a]
  exact Finset.sum_congr rfl (fun y hy => by simp [dualPrefix, Finset.mem_range.mp hy])

theorem dualZ_le (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    dualZ a b c B ≤ dualCellStart a + b * Real.exp (2 / b) +
      Real.exp c * dualCellStart (B + 1) := by
  have hh (y : ℕ) :
      dualWeight a b c B y ≤ dualBase a b y + Real.exp c * dualPrefix (B + 1) y := by
    by_cases hy : y ≤ B
    · rw [dualWeight, ite_eq_left hy, dualPrefix, ite_eq_left (Nat.lt_succ_of_le hy)]
      have h₂ : dualBase a b y ≤ dualCellWidth y := by
        simpa [dualBase] using mul_le_mul_of_nonneg_left
          (dualTail_le_one a hb y) (dualCellWidth_pos y).le
      nlinarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos c).le, dualBase_pos a b y]
    · simp [dualWeight, hy, dualPrefix, show ¬ y < B + 1 by omega]
  have hs := dualBase_summable a hb
  have hp := (dualPrefix_summable (B + 1)).mul_left (Real.exp c)
  calc
    _ ≤ ∑' y, (dualBase a b y + Real.exp c * dualPrefix (B + 1) y) :=
      (dualWeight_summable a hb hc B).tsum_le_tsum hh (hs.add hp)
    _ = (∑' y, dualBase a b y) + Real.exp c * dualCellStart (B + 1) := by
      rw [hs.tsum_add hp, tsum_mul_left, dualPrefix_tsum]
    _ ≤ _ := add_le_add_left (dualBase_total_le a hb) _

/-- Normalized reference count law with a strictly positive tail. -/
noncomputable def dualPmf (a : ℕ) (b c : ℝ) (B y : ℕ) : ℝ :=
  dualWeight a b c B y / dualZ a b c B

theorem dualPmf_pos (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    0 < dualPmf a b c B y :=
  div_pos (dualWeight_pos a b c B y) (dualZ_pos a hb hc B)

theorem dualPmf_hasSum_one (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    HasSum (dualPmf a b c B) 1 := by
  have hs := (dualWeight_summable a hb hc B).hasSum.div_const (dualZ a b c B)
  change HasSum (dualPmf a b c B) (dualZ a b c B / dualZ a b c B) at hs
  rwa [div_self (dualZ_pos a hb hc B).ne'] at hs

/-- Count law induced by a uniform draw in the square-root coordinate. -/
noncomputable def dualFlatPmf (a y : ℕ) : ℝ := dualPrefix a y / dualCellStart a

theorem dualPmf_log (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    Real.log (dualPmf a b c B y) = Real.log (dualCellWidth y) -
      max (dualCellStart y - dualCellStart a) 0 / b +
      (if y ≤ B then c else 0) - Real.log (dualZ a b c B) := by
  rw [dualPmf, Real.log_div (dualWeight_pos a b c B y).ne' (dualZ_pos a hb hc B).ne',
    dualWeight, Real.log_mul (dualBase_pos a b y).ne' (Real.exp_pos _).ne', Real.log_exp,
    dualBase, Real.log_mul (dualCellWidth_pos y).ne' (dualTail_pos a b y).ne', dualTail,
    Real.log_exp, neg_div]
  ring

/-- The reference weights have a finite first count moment. -/
theorem dualWeight_firstMoment (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (fun y : ℕ => (y : ℝ) * dualWeight a b c B y) := by
  have hb' : 0 < 2 * b := by positivity
  let C := Real.exp c * (2 * b ^ 2 * Real.exp (dualCellStart a / (2 * b)))
  have hC : 0 ≤ C := by unfold C; positivity
  apply ((dualBase_summable a hb').mul_left C).of_nonneg_of_le
  · intro y
    exact mul_nonneg (Nat.cast_nonneg y) (dualWeight_pos a b c B y).le
  · intro y
    have ht := Real.pow_div_factorial_le_exp (dualCellStart y / (2 * b))
      (div_nonneg (dualCellStart_nonneg y) hb'.le) 2
    have hs : (dualCellStart y / (2 * b)) ^ 2 / ((2 : ℕ).factorial : ℝ) =
        (y : ℝ) / (2 * b ^ 2) := by
      rw [div_pow]
      simp only [dualCellStart, mul_pow, Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))]
      norm_num
      ring
    rw [hs] at ht
    have hpoly : (y : ℝ) ≤ 2 * b ^ 2 * Real.exp (dualCellStart y / (2 * b)) := by
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 2 * b ^ 2)).mp ht
    have htail : dualTail a b y ≤ Real.exp (-dualCellStart y / (2 * b)) *
        Real.exp (dualCellStart a / (2 * b)) * dualTail a (2 * b) y := by
      simp only [dualTail, ← Real.exp_add, Real.exp_le_exp]
      have hh : dualCellStart y - dualCellStart a ≤ max (dualCellStart y - dualCellStart a) 0 :=
        le_max_left _ _
      let d := max (dualCellStart y - dualCellStart a) 0
      change -d / b ≤ -dualCellStart y / (2 * b) + dualCellStart a / (2 * b) + -d / (2 * b)
      calc
        -d / b = (-2 * d) / (2 * b) := by ring
        _ ≤ (-dualCellStart y + dualCellStart a - d) / (2 * b) :=
          div_le_div_of_nonneg_right (by linarith [show dualCellStart y - dualCellStart a ≤ d from hh]) hb'.le
        _ = _ := by ring
    calc
      (y : ℝ) * dualWeight a b c B y ≤ (y : ℝ) * (Real.exp c * dualBase a b y) :=
        mul_le_mul_of_nonneg_left (dualWeight_le_exp_mul_base a b hc B y) (Nat.cast_nonneg y)
      _ ≤ (2 * b ^ 2 * Real.exp (dualCellStart y / (2 * b))) *
          (Real.exp c * (dualCellWidth y * (Real.exp (-dualCellStart y / (2 * b)) *
            Real.exp (dualCellStart a / (2 * b)) * dualTail a (2 * b) y))) := by
        unfold dualBase
        apply mul_le_mul hpoly _ (mul_pos (Real.exp_pos c) (dualBase_pos a b y)).le
          (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail (dualCellWidth_pos y).le) (Real.exp_pos c).le
      _ = _ := by
        unfold C dualBase
        rw [neg_div, Real.exp_neg]
        field_simp [Real.exp_ne_zero]

theorem dualPmf_firstMoment (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (fun y : ℕ => (y : ℝ) * dualPmf a b c B y) := by
  simpa only [dualPmf, mul_div_assoc] using
    (dualWeight_firstMoment a hb hc B).div_const (dualZ a b c B)

theorem tendsto_dualZ_normalized {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ => dualZ (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B / (2 * (m : ℝ)))
      atTop (𝓝 1) := by
  let L : ℕ → ℝ := fun m => 2 * (m : ℝ)
  let b : ℕ → ℝ := fun m => Real.sqrt (L m)
  have hL : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hx := (tendsto_const_div_atTop_nhds_zero_nat (Real.exp c * dualCellStart (B + 1) / 2))
  have hx' : Tendsto (fun m => Real.exp c * dualCellStart (B + 1) / L m) atTop (𝓝 0) :=
    hx.congr (fun m => by unfold L; ring)
  have hb' : Tendsto (fun m => 2 / b m) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop hb
  have hb'' : Tendsto (fun m => b m / L m) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb).congr (fun m => ?_)
    symm
    exact (Real.sqrt_div_self' (x := L m))
  have he : Tendsto (fun m => Real.exp (2 / b m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hb'
  have hupper : Tendsto (fun m => 1 + (b m / L m) * Real.exp (2 / b m) +
      Real.exp c * dualCellStart (B + 1) / L m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hb''.mul he) |>.add hx'
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < L m := hL.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 : ℝ))
    (h := fun m => 1 + (b m / L m) * Real.exp (2 / b m) +
      Real.exp c * dualCellStart (B + 1) / L m) tendsto_const_nhds hupper
  · filter_upwards [hpos] with m hm
    have hbase := dualZ_ge (m ^ 2) (Real.sqrt_pos.2 hm) hc B
    rw [dualCellStart_sq] at hbase
    exact (le_div_iff₀ hm).2 (by simpa [L] using hbase)
  · filter_upwards [hpos] with m hm
    have hbase := dualZ_le (m ^ 2) (Real.sqrt_pos.2 hm) hc B
    rw [dualCellStart_sq] at hbase
    apply (div_le_iff₀ hm).2
    have hd : L m ≠ 0 := hm.ne'
    simpa only [L] using (show dualZ (m ^ 2) (b m) c B ≤
      (1 + (b m / L m) * Real.exp (2 / b m) +
        Real.exp c * dualCellStart (B + 1) / L m) * L m from by
      field_simp
      simpa [L, b, mul_comm, add_assoc] using hbase)

theorem dualFlatPmf_hasSum_one {a : ℕ} (ha : 0 < a) :
    HasSum (dualFlatPmf a) 1 := by
  have hpos : 0 < dualCellStart a := by
    unfold dualCellStart
    positivity
  have hs := (dualPrefix_summable a).hasSum.div_const (dualCellStart a)
  rw [dualPrefix_tsum, div_self hpos.ne'] at hs
  exact hs

/-- Distance from the normalized reference shape to the flat cell law. -/
theorem dualPmf_l1_le (a : ℕ) (ha : 0 < a) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    (∑' y, |dualPmf a b c B y - dualFlatPmf a y|) ≤
      2 * (dualZ a b c B - dualCellStart a) / dualZ a b c B := by
  let Z := dualZ a b c B
  let L := dualCellStart a
  have hZ : 0 < Z := dualZ_pos a hb hc B
  have hL : 0 < L := by unfold L dualCellStart; positivity
  have hLZ : L ≤ Z := dualZ_ge a hb hc B
  have hs := (dualWeight_summable a hb hc B).sub (dualPrefix_summable a)
  have ht := ((dualPrefix_summable a).div_const L).sub ((dualPrefix_summable a).div_const Z)
  have hu := (hs.div_const Z).add ht
  have hp (y : ℕ) : dualPmf a b c B y - dualFlatPmf a y =
      (dualWeight a b c B y - dualPrefix a y) / Z -
        (dualPrefix a y / L - dualPrefix a y / Z) := by
    unfold dualPmf dualFlatPmf Z L
    ring
  have hl (y : ℕ) : (dualWeight a b c B y - dualPrefix a y) / Z ≥ 0 :=
    div_nonneg (sub_nonneg.mpr (dualPrefix_le_dualWeight a b hc B y)) hZ.le
  have hr (y : ℕ) : dualPrefix a y / L - dualPrefix a y / Z ≥ 0 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (dualPrefix_nonneg a y) hL hLZ)
  have hnorm := ((dualPmf_hasSum_one a hb hc B).summable.sub
    (dualFlatPmf_hasSum_one ha).summable).norm
  have hn : Summable (fun y => |dualPmf a b c B y - dualFlatPmf a y|) := by
    simpa only [Real.norm_eq_abs] using hnorm
  calc
    _ ≤ ∑' y, ((dualWeight a b c B y - dualPrefix a y) / Z +
          (dualPrefix a y / L - dualPrefix a y / Z)) := hn.tsum_le_tsum (fun y => by
      rw [hp]
      have h := abs_add_le ((dualWeight a b c B y - dualPrefix a y) / Z)
        (-(dualPrefix a y / L - dualPrefix a y / Z))
      simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg (hl y), abs_of_nonneg (hr y)] using h) hu
    _ = _ := by
      rw [(hs.div_const Z).tsum_add ht, tsum_div_const,
        (dualWeight_summable a hb hc B).tsum_sub (dualPrefix_summable a),
        ((dualPrefix_summable a).div_const L).tsum_sub ((dualPrefix_summable a).div_const Z),
        tsum_div_const, tsum_div_const, dualPrefix_tsum]
      change (Z - L) / Z + (L / L - L / Z) = 2 * (Z - L) / Z
      rw [div_self hL.ne']
      field_simp
      ring

theorem tendsto_dualPmf_l1 {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ => ∑' y, |dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B y -
      dualFlatPmf (m ^ 2) y|) atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun m => dualZ (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B / (2 * (m : ℝ))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_dualZ_normalized hc B
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).div hr one_ne_zero)
  have h₂ : Tendsto (fun m => 2 * ((r m - 1) / r m)) atTop (𝓝 0) := by
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ)) tendsto_const_nhds h₂
  · exact Filter.Eventually.of_forall (fun _ => tsum_nonneg (fun _ => abs_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : 0 < 2 * (m : ℝ) := by positivity
    have hb := Real.sqrt_pos.2 hm'
    have hZ := dualZ_pos (m ^ 2) hb hc B
    refine (dualPmf_l1_le (m ^ 2) (by positivity) hb hc B).trans_eq ?_
    rw [dualCellStart_sq]
    unfold r
    field_simp

theorem dualCellStart_le_add_one (y : ℕ) : dualCellStart y ≤ (y : ℝ) + 1 := by
  unfold dualCellStart
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)), sq_nonneg (Real.sqrt y - 1)]

theorem dualCellWidth_eq_div (y : ℕ) :
    dualCellWidth y = 2 / (Real.sqrt ((y : ℝ) + 1) + Real.sqrt y) := by
  have hp : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt y := by positivity
  apply (eq_div_iff hp.ne').2
  unfold dualCellWidth dualCellStart
  push_cast
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)),
    Real.sq_sqrt (show (0 : ℝ) ≤ (y : ℝ) + 1 by positivity)]

theorem dualCellWidth_log_ge (y : ℕ) : -(y : ℝ) / 2 ≤ Real.log (dualCellWidth y) := by
  have hy : 0 < (y : ℝ) + 1 := by positivity
  have hz : 0 < Real.sqrt ((y : ℝ) + 1) := Real.sqrt_pos.2 hy
  have h₁ : 1 / Real.sqrt ((y : ℝ) + 1) ≤ dualCellWidth y := by
    rw [dualCellWidth_eq_div, div_le_div_iff₀ hz (by positivity)]
    have h := Real.sqrt_le_sqrt (show (y : ℝ) ≤ (y : ℝ) + 1 by linarith)
    linarith
  have hl := Real.log_le_log (by positivity : 0 < 1 / Real.sqrt ((y : ℝ) + 1)) h₁
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hz.ne', Real.log_one,
    zero_sub, Real.log_sqrt hy.le] at hl
  linarith [Real.log_le_sub_one_of_pos hy]

theorem abs_log_dualCellWidth_le (y : ℕ) :
    |Real.log (dualCellWidth y)| ≤ Real.log 2 + (y : ℝ) / 2 := by
  have hy : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have h₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [dualCellWidth_log_ge y]
  · linarith [Real.log_le_log (dualCellWidth_pos y) (dualCellWidth_le_two y)]

theorem abs_log_dualPmf_le (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    |Real.log (dualPmf a b c B y)| ≤ Real.log 2 + (y : ℝ) / 2 +
      ((y : ℝ) + 1) / b + c + |Real.log (dualZ a b c B)| := by
  have ht : 0 ≤ max (dualCellStart y - dualCellStart a) 0 / b :=
    div_nonneg (le_max_right _ _) hb.le
  have h₁ : max (dualCellStart y - dualCellStart a) 0 / b ≤ ((y : ℝ) + 1) / b := by
    apply div_le_div_of_nonneg_right _ hb.le
    refine max_le ?_ (by positivity)
    linarith [dualCellStart_le_add_one y, dualCellStart_nonneg a]
  have h₂ : |if y ≤ B then c else 0| ≤ c := by
    split <;> simp_all [abs_of_nonneg]
  rw [dualPmf_log a hb hc B y]
  calc
    _ ≤ |Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b +
        (if y ≤ B then c else 0)| + |Real.log (dualZ a b c B)| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le
        (Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b +
          (if y ≤ B then c else 0)) (-Real.log (dualZ a b c B))
    _ ≤ |Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b| +
      |if y ≤ B then c else 0| + |Real.log (dualZ a b c B)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ |Real.log (dualCellWidth y)| + max (dualCellStart y - dualCellStart a) 0 / b +
      |if y ≤ B then c else 0| + |Real.log (dualZ a b c B)| := by
      gcongr
      simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg ht] using
        abs_add_le (Real.log (dualCellWidth y)) (-(max (dualCellStart y - dualCellStart a) 0 / b))
    _ ≤ _ := by linarith [abs_log_dualCellWidth_le y]

/-- A count law with finite mean has finite cross entropy against the reference. -/
theorem dualPmf_log_summable (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ)
    (p : ℕ → ℝ) (hp : ∀ y, 0 ≤ p y) (hs : Summable p)
    (hm : Summable (fun y : ℕ => (y : ℝ) * p y)) :
    Summable (fun y => p y * Real.log (dualPmf a b c B y)) := by
  let C := Real.log 2 + 1 / b + c + |Real.log (dualZ a b c B)|
  let D : ℝ := 1 / 2 + 1 / b
  apply ((hs.mul_left C).add (hm.mul_left D)).of_norm_bounded
  intro y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp y)]
  calc
    _ ≤ p y * (Real.log 2 + (y : ℝ) / 2 + ((y : ℝ) + 1) / b +
          c + |Real.log (dualZ a b c B)|) := mul_le_mul_of_nonneg_left (abs_log_dualPmf_le a hb hc B y) (hp y)
    _ = _ := by unfold C D; ring

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
