import OMAStatements.S_oeis_a229597

/-!
Source: https://oeis.org/A229597
Credit: Sudharsan Rajendiran

The reciprocal tail maps contract uniformly for inputs in (2,3). A shared
ordinary-convergent prefix therefore controls output distance, even when the
unexamined ordinary digits differ. The same method of tail bounds is used
for the starting interval (3,4) in https://isitsolved.com/journal/2612.01236/oeis-a228993-under-kimberlings-continued-fraction-transform.
-/

namespace OMA.R_oeis_a229597_R1

open OMA.S_oeis_a229597 Filter Set
open scoped Topology

private theorem conv_zero_index (x : ℝ) : conv x 0 = (⌊x⌋ : ℝ) := by
  rw [conv, GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]

private theorem conv_zero_input (n : ℕ) : conv 0 n = 0 := by
  simpa only [conv, GenContFract.of_convs_eq_convs', Int.cast_zero] using
    (GenContFract.convs'_of_int (K := ℝ) (0 : ℤ) (n := n))

private theorem conv_ge_one (n : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ conv x n := by
  have floor_bound (y : ℝ) (hy : 1 ≤ y) : (1 : ℝ) ≤ (⌊y⌋ : ℝ) := by
    have h : (1 : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy)
    exact_mod_cast h
  induction n generalizing x with
  | zero =>
    rw [conv_zero_index]
    exact floor_bound x hx
  | succ n ih =>
    have hfloor := floor_bound x hx
    rw [conv, GenContFract.convs_succ]
    change 1 ≤ (⌊x⌋ : ℝ) + 1 / conv (Int.fract x)⁻¹ n
    by_cases hzero : Int.fract x = 0
    · simpa only [hzero, inv_zero, conv_zero_input, div_zero, add_zero] using hfloor
    · have hpos := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hzero)
      have htail : 1 ≤ (Int.fract x)⁻¹ := by
        rw [← one_div]
        exact one_le_one_div hpos (Int.fract_lt_one x).le
      have hconv : 0 ≤ conv (Int.fract x)⁻¹ n := zero_le_one.trans (ih _ htail)
      exact hfloor.trans (le_add_of_nonneg_right (div_nonneg zero_le_one hconv))

private theorem conv_bounds {x : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) (n : ℕ) :
    2 ≤ conv x n ∧ conv x n ≤ 3 := by
  have hfloor : ⌊x⌋ = (2 : ℤ) := Int.floor_eq_iff.mpr (by
    constructor <;> norm_num
    · exact hx.1.le
    · exact hx.2)
  have hfloor' : (⌊x⌋ : ℝ) = 2 := by exact_mod_cast hfloor
  cases n with
  | zero => simp only [conv_zero_index, hfloor']; norm_num
  | succ n =>
    rw [conv, GenContFract.convs_succ, hfloor']
    change 2 ≤ 2 + 1 / conv (Int.fract x)⁻¹ n ∧ 2 + 1 / conv (Int.fract x)⁻¹ n ≤ 3
    have hpos : 0 < Int.fract x := by rw [Int.fract, hfloor']; exact sub_pos.mpr hx.1
    have htail : 1 ≤ (Int.fract x)⁻¹ := by
      rw [← one_div]
      exact one_le_one_div hpos (Int.fract_lt_one x).le
    have hlo := conv_ge_one n _ htail
    have hhi : 1 / conv (Int.fract x)⁻¹ n ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hlo
    constructor
    · exact le_add_of_nonneg_right (div_nonneg zero_le_one (zero_le_one.trans hlo))
    · linarith

private theorem tail_bounds {t : ℕ → ℝ} (ht : ∀ j, 2 ≤ t j ∧ t j ≤ 3) (n j : ℕ) :
    2 ≤ cfv t n j ∧ cfv t n j ≤ 7 / 2 := by
  induction n generalizing j with
  | zero =>
    exact ⟨(ht j).1, (ht j).2.trans (by norm_num)⟩
  | succ n ih =>
    rw [cfv]
    have htail := (ih (j + 1)).1
    have hp : 0 < cfv t n (j + 1) := by linarith
    have hhi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) htail
    exact ⟨(ht j).1.trans (le_add_of_nonneg_right (by positivity)), by linarith [(ht j).2]⟩

private theorem reciprocal_distance {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    |1 / a - 1 / b| ≤ |a - b| * (1 / 4) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h4 : (4 : ℝ) ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [mul_one_div, one_div, one_div, inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_sub_comm b a,
    abs_of_pos (mul_pos ha' hb')]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h4

private theorem truncations_close {t u : ℕ → ℝ}
    (ht : ∀ j, 2 ≤ t j ∧ t j ≤ 3) (hu : ∀ j, 2 ≤ u j ∧ u j ≤ 3)
    (k j m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) (hpre : ∀ i < k, t (j + i) = u (j + i)) :
    |cfv t m j - cfv u n j| ≤ 2 * (1 / 4 : ℝ) ^ k := by
  induction k generalizing j m n with
  | zero =>
    have ht' := tail_bounds ht m j
    have hu' := tail_bounds hu n j
    rw [pow_zero, mul_one, abs_le]
    exact ⟨by linarith only [ht'.1, hu'.2], by linarith only [ht'.2, hu'.1]⟩
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        have hhead : t j = u j := by simpa only [Nat.add_zero] using hpre 0 (by omega)
        have hrest (i : ℕ) (hi : i < k) : t (j + 1 + i) = u (j + 1 + i) := by
          simpa only [show j + 1 + i = j + (i + 1) by omega] using hpre (i + 1) (by omega)
        rw [cfv, cfv, hhead, add_sub_add_left_eq_sub, pow_succ, ← mul_assoc]
        exact (reciprocal_distance (tail_bounds ht m (j + 1)).1 (tail_bounds hu n (j + 1)).1).trans
          (mul_le_mul_of_nonneg_right (ih (j + 1) m n (by omega) (by omega) hrest) (by norm_num))

private theorem geometric_error : Tendsto (fun n : ℕ => 2 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)).const_mul (2 : ℝ)

private theorem transform_limit {x : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) :
    Tendsto (fun n => cfv (conv x) n 0) atTop (𝓝 (f x)) := by
  have hc : CauchySeq (fun n => cfv (conv x) n 0) := by
    refine Metric.cauchySeq_iff.2 (fun ε hε => ?_)
    obtain ⟨k, hk⟩ := (geometric_error.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (truncations_close (conv_bounds hx) (conv_bounds hx) k 0 m n hm hn (fun _ _ => rfl)).trans_lt hk
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto _ atTop (𝓝 (limUnder atTop (fun n => cfv (conv x) n 0)))
  rw [hc.limUnder_eq]
  exact hc

private theorem transforms_close {x y : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) (hy : y ∈ Ioo (2 : ℝ) 3)
    (k : ℕ) (hpre : ∀ i < k, conv x i = conv y i) :
    dist (f x) (f y) ≤ 2 * (1 / 4 : ℝ) ^ k := by
  rw [Real.dist_eq]
  apply le_of_tendsto ((transform_limit hx).sub (transform_limit hy)).abs
  filter_upwards [eventually_ge_atTop k] with n hn
  exact truncations_close (conv_bounds hx) (conv_bounds hy) k 0 n n hn hn (by simpa only [Nat.zero_add])

private theorem common_trap_limit {J : Set ℝ} (hJ : J ⊆ Ioo (2 : ℝ) 3) (hmap : MapsTo f J J)
    (hpre : ∀ k : ℕ, ∃ N : ℕ, ∀ x ∈ J, ∀ y ∈ J,
      ∀ i < k, conv (f^[N] x) i = conv (f^[N] y) i)
    {z : ℝ} (hz : z ∈ J) : ∃ c : ℝ, ∀ x ∈ J, Tendsto (fun n => f^[n] x) atTop (𝓝 c) := by
  have hclose (k : ℕ) : ∃ N : ℕ, ∀ x ∈ J, ∀ y ∈ J, ∀ m ≥ N, ∀ n ≥ N,
      dist (f^[m] x) (f^[n] y) ≤ 2 * (1 / 4 : ℝ) ^ k := by
    obtain ⟨N, hN⟩ := hpre k
    refine ⟨N + 1, fun x hx y hy m hm n hn => ?_⟩
    have hiter (p : ℕ) (hp : N + 1 ≤ p) (v : ℝ) :
        f^[p] v = f (f^[N] (f^[p - (N + 1)] v)) := by
      conv_lhs => rw [show p = (N + 1) + (p - (N + 1)) by omega, Function.iterate_add_apply]
      rw [Function.iterate_succ_apply']
    rw [hiter m hm x, hiter n hn y]
    have hx' := hmap.iterate (m - (N + 1)) hx
    have hy' := hmap.iterate (n - (N + 1)) hy
    exact transforms_close (hJ (hmap.iterate N hx')) (hJ (hmap.iterate N hy')) k (hN _ hx' _ hy')
  have hc : CauchySeq (fun n => f^[n] z) := by
    refine Metric.cauchySeq_iff.2 (fun ε hε => ?_)
    obtain ⟨k, hk⟩ := (geometric_error.eventually (gt_mem_nhds hε)).exists
    obtain ⟨N, hN⟩ := hclose k
    exact ⟨N, fun m hm n hn => (hN z hz z hz m hm n hn).trans_lt hk⟩
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, fun x hx => Metric.tendsto_nhds.2 (fun ε hε => ?_)⟩
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨k, hk⟩ := (geometric_error.eventually (gt_mem_nhds hhalf)).exists
  obtain ⟨N, hN⟩ := hclose k
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.1 hc (ε / 2) hhalf] with n hn hzn
  exact (dist_triangle (f^[n] x) (f^[n] z) c).trans_lt
    (by linarith only [(hN x hx z hz n hn n hn).trans_lt hk, hzn])

/-- The closed interval from 7/3 to 12/5 traps the transform and receives
all starts in (2,3) after a common finite number of iterations. -/
def H1 : Prop :=
  let J := Icc (7 / 3 : ℝ) (12 / 5)
  MapsTo f J J ∧ ∃ M : ℕ, MapsTo (f^[M]) (Ioo (2 : ℝ) 3) J

/-- For each prefix length, at some iteration all starts in the trapping
interval have the same ordinary convergents through that prefix. -/
def H2 : Prop :=
  let J := Icc (7 / 3 : ℝ) (12 / 5)
  ∀ k : ℕ, ∃ N : ℕ, ∀ x ∈ J, ∀ y ∈ J,
    ∀ i < k, conv (f^[N] x) i = conv (f^[N] y) i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229597.main := by
  intro h₁ h₂
  obtain ⟨hmap, M, hM⟩ := h₁
  let J := Icc (7 / 3 : ℝ) (12 / 5)
  have hJ : J ⊆ Ioo (2 : ℝ) 3 := by
    intro x hx
    exact ⟨(by norm_num : (2 : ℝ) < 7 / 3).trans_le hx.1,
      hx.2.trans_lt (by norm_num : (12 / 5 : ℝ) < 3)⟩
  have hz : (47 / 20 : ℝ) ∈ J := by norm_num [J]
  obtain ⟨c, hc⟩ := common_trap_limit hJ hmap h₂ hz
  have hall (x : ℝ) (hx : x ∈ Ioo (2 : ℝ) 3) : Tendsto (fun n => f^[n] x) atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat M).1
    simpa only [Function.iterate_add_apply] using hc (f^[M] x) (hM hx)
  exact ⟨c, hall (Real.exp 1) ⟨Real.exp_one_gt_two, Real.exp_one_lt_three⟩,
    fun x _ hx hx' => hall x ⟨hx, hx'⟩⟩

end OMA.R_oeis_a229597_R1
