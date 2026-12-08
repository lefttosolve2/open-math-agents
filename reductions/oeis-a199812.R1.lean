import OMAStatements.S_oeis_a199812
import Mathlib

-- Reduction oeis-a199812.R1 of A199812: Number of distinct values taken by w^w^...^w (with n w's and parentheses inserted in all possible ways) where w is the first trans
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The count `a n` of ordinal tower values is a partial sum of the rooted-tree numbers
(OEIS A000081), and the conjectured asymptotic is Otter's rooted-tree asymptotic carried
through those partial sums.

* `H1` (combinatorics): some `r` satisfies `r 1 = 1` and the Euler-transform recurrence
  `n r(n+1) = ∑_{k=1}^{n} (∑_{d ∣ k} d r(d)) r(n+1-k)` of A000081, and
  `a n + (n - 1) = r 1 + ⋯ + r n` for `n ≥ 1`. The identity is Reshetnikov's A255170
  formula (`a n + (n-1)` counts unordered rooted trees with at most `n` vertices, already
  proved in this repository as oeis-a255170); what remains is that the rooted-tree counts
  obey the recurrence.
* `H2` (analysis, Otter 1948): every solution of that recurrence satisfies
  `r n ~ C αⁿ n^(-3/2)` with `C = 0.4399240125…` and `α = 2.9557652856…` (OEIS A187770,
  A051491).
* `main`: for `α > 1`, Tannery's theorem gives `∑_{k ≤ n} αᵏ k^(-3/2) ~ α/(α-1) · αⁿ n^(-3/2)`
  (`sum_ratio`), `IsLittleO.sum_range` moves the equivalence through partial sums,
  `n - 1 = o(αⁿ n^(-3/2))` (`nat_isLittleO`), and `c = C α/(α-1)` lands in
  `[0.664861, 0.664862)` (it is `0.66486103…`).
-/

namespace OMA.R_oeis_a199812_R1

open Filter Asymptotics Finset Topology OMA.S_oeis_a199812

def H1 : Prop :=
  ∃ r : ℕ → ℝ, r 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * r (n + 1) =
      ∑ k ∈ Finset.Icc 1 n, (∑ d ∈ k.divisors, (d : ℝ) * r d) * r (n + 1 - k)) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) + ((n : ℝ) - 1) = ∑ i ∈ Finset.range n, r (i + 1)

def H2 : Prop :=
  ∀ r : ℕ → ℝ, r 1 = 1 →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * r (n + 1) =
      ∑ k ∈ Finset.Icc 1 n, (∑ d ∈ k.divisors, (d : ℝ) * r d) * r (n + 1 - k)) →
    ∃ C α : ℝ, 0.43992401 ≤ C ∧ C ≤ 0.43992402 ∧ 2.95576528 ≤ α ∧ α ≤ 2.95576529 ∧
      IsEquivalent atTop r (fun n : ℕ => C * α ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2))

/-- One term of the reflected sum, divided by the last term. -/
theorem term_eq (α : ℝ) (hα : 0 < α) (n j : ℕ) (hj : j < n) :
    α ^ (n - j) * ((n - j : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) =
      (α ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) *
        (α⁻¹ ^ j * (((n : ℝ) - j) / n) ^ (-(3 : ℝ) / 2)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj)
  have hjn : (j : ℝ) < n := by exact_mod_cast hj
  have hnj : (0 : ℝ) ≤ (n : ℝ) - j := by linarith
  rw [Nat.cast_sub hj.le, Real.div_rpow hnj hn.le]
  have hnp : (0 : ℝ) < (n : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hn _
  have hα' : α ^ n = α ^ (n - j) * α ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  rw [hα', inv_pow]
  have hαj : (0 : ℝ) < α ^ j := pow_pos hα j
  field_simp

/-- Tannery: the partial sums of `αⁱ i^(-3/2)` are `α/(α-1)` times the last term. -/
theorem sum_ratio (α : ℝ) (hα : 1 < α) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, α ^ (i + 1) * ((i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) /
      (α ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2))) atTop (𝓝 (α / (α - 1))) := by
  set p : ℝ := -(3 : ℝ) / 2 with hp
  have hα0 : 0 < α := by linarith
  set q : ℝ := α⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hα0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hα
  let F : ℕ → ℕ → ℝ := fun n j => if j < n then q ^ j * (((n : ℝ) - j) / n) ^ p else 0
  -- the sum is the tsum of `F n`
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ range n, α ^ (i + 1) * ((i + 1 : ℕ) : ℝ) ^ p) / (α ^ n * (n : ℝ) ^ p) =
        ∑' j, F n j := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : 0 < α ^ n * (n : ℝ) ^ p := mul_pos (pow_pos hα0 n) (Real.rpow_pos_of_pos hn0 _)
    rw [tsum_eq_sum (s := range n) (fun j hj => by
      simp only [F, mem_range] at hj ⊢; simp [hj])]
    rw [div_eq_iff ht.ne', Finset.sum_mul]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    simp only [F, hjn, if_true]
    have e : n - 1 - j + 1 = n - j := by omega
    rw [e, term_eq α hα0 n j hjn]
    ring
  -- pointwise limits
  have hlim : ∀ j : ℕ, Tendsto (fun n => F n j) atTop (𝓝 (q ^ j)) := by
    intro j
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (j : ℝ) / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) - (j : ℝ) / n) ^ p) atTop (𝓝 1) := by
      simpa using h1.rpow_const (Or.inl one_ne_zero)
    have h3 := h2.const_mul (q ^ j)
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn)
      exact this.ne'
    simp only [F, hn, if_true]
    congr 2
    field_simp
  -- domination
  have hbound : ∀ n j : ℕ, ‖F n j‖ ≤ q ^ j * ((j : ℝ) + 1) ^ 2 := by
    intro n j
    by_cases hj : j < n
    · simp only [F, hj, if_true]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj)
      have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      set x : ℝ := ((n : ℝ) - j) / n with hx
      have hx0 : 0 < x := div_pos (by linarith) hn0
      have hx1 : x ≤ 1 := by
        rw [hx, div_le_one hn0]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
      have hxj : 1 / ((j : ℝ) + 1) ≤ x := by
        rw [hx, div_le_div_iff₀ (by positivity) hn0]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have hxp : 0 ≤ x ^ p := (Real.rpow_pos_of_pos hx0 _).le
      have h1 : x ^ p ≤ x ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by rw [hp]; norm_num)
      have h2 : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
        rw [Real.rpow_neg hx0.le, Real.rpow_two]
      have h3 : (x ^ 2)⁻¹ ≤ ((j : ℝ) + 1) ^ 2 := by
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [inv_le_comm₀ (by positivity) (by positivity), ← one_div, ← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hxj 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le j) hxp)]
      exact mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) (pow_nonneg hq0.le j)
    · simp only [F, hj, if_false, norm_zero]
      positivity
  have hq' : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hsummable : Summable (fun j : ℕ => q ^ j * ((j : ℝ) + 1) ^ 2) := by
    have := ((summable_pow_mul_geometric_of_norm_lt_one 2 hq').add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hq').mul_left 2)).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 hq')
    refine this.congr fun j => ?_
    ring
  have hT := tendsto_tsum_of_dominated_convergence hsummable hlim
    (Eventually.of_forall fun n j => hbound n j)
  rw [tsum_geometric_of_lt_one hq0.le hq1] at hT
  have hval : (1 - q)⁻¹ = α / (α - 1) := by
    rw [hq]; field_simp
  rw [hval] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hsum n hn).symm

/-- Exponential growth beats `n^(5/2)`. -/
theorem nat_isLittleO (α : ℝ) (hα : 1 < α) :
    (fun n : ℕ => (n : ℝ)) =o[atTop] (fun n : ℕ => α ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hα0 : 0 < α := by linarith
  rw [isLittleO_iff_tendsto']
  · have h3 := tendsto_pow_const_div_const_pow_of_one_lt 3 hα
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact div_nonneg hn0.le (mul_pos (pow_pos hα0 n) (Real.rpow_pos_of_pos hn0 _)).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hr : (n : ℝ) ^ (-(3 : ℝ) / 2) = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [neg_div, Real.rpow_neg hn0.le]
      have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hn1 (show (3 : ℝ) / 2 ≤ 2 by norm_num)
        simpa [Real.rpow_two] using this
      have hpos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn0 _
      rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
      have hαn : 0 < α ^ n := pow_pos hα0 n
      have : (n : ℝ) * α ^ n ≤ (n : ℝ) ^ 3 * (α ^ n * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
        rw [show (n : ℝ) ^ 3 * (α ^ n * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) =
          (n : ℝ) * α ^ n * ((n : ℝ) ^ 2 / (n : ℝ) ^ ((3 : ℝ) / 2)) by field_simp]
        have : 1 ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [le_div_iff₀ hpos]; linarith
        nlinarith [mul_pos hn0 hαn]
      linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h (mul_pos (pow_pos hα0 n) (Real.rpow_pos_of_pos hn0 _)).ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199812.main := by
  rintro ⟨r, hr1, hrec, hsum⟩ hO
  obtain ⟨C, α, hC1, hC2, hα1, hα2, hequiv⟩ := hO r hr1 hrec
  have hα : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hC0 : 0 < C := by linarith
  set t : ℕ → ℝ := fun n => α ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2) with ht
  have ht0 : ∀ n, 0 ≤ t n := fun n =>
    mul_nonneg (pow_nonneg hα0.le n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set c : ℝ := C * α / (α - 1) with hc
  have hα1' : 0 < α - 1 := by linarith
  have hc0 : 0 < c := by positivity
  refine ⟨c, α, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [hc, le_div_iff₀ hα1']
    nlinarith
  · rw [hc, div_lt_iff₀ hα1']
    nlinarith
  -- `n = o(t)` and its consequences
  have hno := nat_isLittleO α hα
  have hge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ t n := by
    filter_upwards [hno.bound one_pos] with n hn
    have h1 : ‖(n : ℝ)‖ = n := Real.norm_of_nonneg (Nat.cast_nonneg n)
    have h2 : ‖t n‖ = t n := Real.norm_of_nonneg (ht0 n)
    have h3 : ‖(n : ℝ)‖ ≤ 1 * ‖t n‖ := hn
    rw [h1, h2, one_mul] at h3
    exact h3
  -- Step A: partial sums of `r` against partial sums of `C t`
  set u : ℕ → ℝ := fun n => C * t n with hu
  have hequiv' : r ~[atTop] u := by
    refine hequiv.congr_right ?_
    exact Eventually.of_forall fun n => by simp only [hu, ht]; ring
  have hg : 0 ≤ fun i : ℕ => u (i + 1) := fun i => mul_nonneg hC0.le (ht0 _)
  have hgsum : Tendsto (fun n => ∑ i ∈ range n, u (i + 1)) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => C * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).const_mul_atTop hC0
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hge, eventually_ge_atTop 1] with n hn hn1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have : 0 ≤ ∑ i ∈ range m, u (i + 1) := Finset.sum_nonneg fun i _ => hg i
    have h2 : C * ((m + 1 : ℕ) : ℝ) ≤ u (m + 1) := mul_le_mul_of_nonneg_left hn hC0.le
    linarith
  have hA : (fun n => ∑ i ∈ range n, r (i + 1)) ~[atTop] (fun n => ∑ i ∈ range n, u (i + 1)) := by
    have h1 : (fun i => r (i + 1) - u (i + 1)) =o[atTop] (fun i => u (i + 1)) :=
      (hequiv'.isLittleO).comp_tendsto (tendsto_add_atTop_nat 1)
    have h2 := h1.sum_range hg hgsum
    refine (h2.congr_left fun n => ?_)
    simp [Finset.sum_sub_distrib]
  -- Step B: partial sums of `C t` against `c t`
  have hB : (fun n => ∑ i ∈ range n, u (i + 1)) ~[atTop] (fun n => c * t n) := by
    apply isEquivalent_of_tendsto_one
    have hS := (sum_ratio α hα).div_const (α / (α - 1))
    have hne : α / (α - 1) ≠ 0 := (div_pos hα0 hα1').ne'
    rw [div_self hne] at hS
    refine hS.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have htn : 0 < t n := mul_pos (pow_pos hα0 n) (Real.rpow_pos_of_pos hn0 _)
    simp only [Pi.div_apply, hu, ht, hc]
    rw [← Finset.mul_sum]
    field_simp
  -- Step C: subtract `n - 1`
  have hlin : (fun n : ℕ => (n : ℝ) - 1) =o[atTop] (fun n => c * t n) := by
    have h1 : (fun n : ℕ => (n : ℝ) - 1) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    exact h1.trans_isLittleO (hno.const_mul_right hc0.ne')
  have hfin := (hA.trans hB).sub_isLittleO hlin
  have heq : (fun n : ℕ => (a n : ℝ)) =ᶠ[atTop]
      ((fun n => ∑ i ∈ range n, r (i + 1)) - fun n : ℕ => (n : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.sub_apply]
    have := hsum n hn
    linarith
  refine (hfin.congr_left heq.symm).congr_right ?_
  exact Eventually.of_forall fun n => by simp only [ht]; ring

end OMA.R_oeis_a199812_R1
