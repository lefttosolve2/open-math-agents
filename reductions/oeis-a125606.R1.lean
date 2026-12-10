import OMAStatements.S_oeis_a125606

open Filter Asymptotics OMA.S_oeis_a125606

namespace OMA.R_oeis_a125606_R1

/-- The ratios of consecutive row sums tend to the proposed constant. -/
def H1 : Prop := Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (nhds u)

/-- The row sums have a first-order exponential asymptotic. -/
def H2 : Prop :=
  ∃ c : ℝ, (fun n : ℕ => (a n : ℝ) - c * u ^ n) =o[atTop] fun n : ℕ => u ^ n

theorem u_pos : 0 < u := by
  unfold u
  exact div_pos (mul_pos (by norm_num) (riemannZeta_re_pos_of_one_lt (by norm_num)))
    (riemannZeta_re_pos_of_one_lt (by norm_num))

theorem a_pos (n : ℕ) : 0 < (a n : ℝ) := by
  have edge : triangle n 0 = 1 := by cases n <;> simp [triangle]
  have lower : triangle n 0 ≤ a n :=
    Finset.single_le_sum (f := triangle n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  rw [edge] at lower
  exact_mod_cast (show 0 < a n from lower)

/-- The logarithms of the ratios telescope, so their Cesàro limit gives the root limit. -/
theorem root_limit (ratio : H1) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (nhds u) := by
  have log_ratio : Tendsto (fun n : ℕ => Real.log ((a (n + 1) : ℝ) / a n)) atTop
      (nhds (Real.log u)) :=
    (Real.continuousAt_log u_pos.ne').tendsto.comp ratio
  have telescope (n : ℕ) :
      (∑ i ∈ Finset.range n, Real.log ((a (i + 1) : ℝ) / a i)) = Real.log (a n) := by
    induction n with
    | zero => simp [a, triangle]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Real.log_div (a_pos (n + 1)).ne' (a_pos n).ne']
      ring
  have mean := log_ratio.cesaro
  simp only [telescope] at mean
  have exponentiated := Real.continuous_exp.continuousAt.tendsto.comp mean
  change Tendsto (fun n : ℕ => Real.exp ((n : ℝ)⁻¹ * Real.log (a n))) atTop
    (nhds (Real.exp (Real.log u))) at exponentiated
  rw [Real.exp_log u_pos] at exponentiated
  convert exponentiated using 1
  funext n
  rw [Real.rpow_def_of_pos (a_pos n), mul_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a125606.main :=
  fun ratio asymptotic => ⟨root_limit ratio, ratio, asymptotic⟩

end OMA.R_oeis_a125606_R1
