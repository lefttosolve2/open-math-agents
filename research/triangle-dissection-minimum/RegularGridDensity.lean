import RegularGridSixfold

/-! The fraction of marked sixfold vertices per unit tile in the regular grids tends to one half. -/

open Filter Topology
namespace TriLower.RegularGrid

private theorem count_bounds {m : ℕ} (hm : 2 ≤ m) :
    let q := ((m-1)*(m-2)/2 : ℕ)
    2*(q:ℝ) ≤ ((m:ℝ)-1)*(m-2) ∧ ((m:ℝ)-1)*(m-2) ≤ 2*q+1 := by
  let A := (m-1)*(m-2)
  have remainder := Nat.mod_add_div A 2
  have small := Nat.mod_lt A (by decide : 0<2)
  have low : 2*(A/2)≤A := by omega
  have high : A ≤ 2*(A/2)+1 := by omega
  have castA : (A:ℝ) = ((m:ℝ)-1)*(m-2) := by
    simp [A,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub hm]
  change 2*((A/2:ℕ):ℝ) ≤ _ ∧ _ ≤ 2*((A/2:ℕ):ℝ)+1
  rw [←castA]
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

/-- The finite error between this grid's ratio and one half is at most two over the outer side. -/
theorem sixfold_density_error {m : ℕ} (hm : 2 ≤ m) :
    dist ((((m-1)*(m-2)/2:ℕ):ℝ)/(m:ℝ)^2) (1/2) ≤ 2/(m:ℝ) := by
  let q := ((m-1)*(m-2)/2 : ℕ)
  change dist ((q:ℝ)/(m:ℝ)^2) (1/2) ≤ 2/(m:ℝ)
  have pos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have lo : 2≤(m:ℝ) := by exact_mod_cast hm
  obtain ⟨below,above⟩ := count_bounds hm
  change 2*(q:ℝ) ≤ _ at below
  change _ ≤ 2*(q:ℝ)+1 at above
  have side : (q:ℝ)/(m:ℝ)^2 ≤ 1/2 := (div_le_iff₀ (sq_pos_of_pos pos)).mpr (by nlinarith)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr side),neg_sub]
  have h : ((m:ℝ)^2/2-q)/(m:ℝ)^2 ≤ (2*m)/(m:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  convert h using 1 <;> field_simp

/-- The actual counts of distinct marked vertices in the m²-tile constructions have asymptotic density 1/2. -/
theorem sixfold_density_tendsto :
    Tendsto (fun m : ℕ => (((m-1)*(m-2)/2:ℕ):ℝ)/(m:ℝ)^2) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  refine ⟨max N 2,?_⟩
  intro m hm
  have big := le_trans (le_max_left N 2) hm
  have m2 := le_trans (le_max_right N 2) hm
  have pos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have bound : 2/ε < (m:ℝ) := hN.trans_le (by exact_mod_cast big)
  have e := (div_lt_iff₀ hε).mp bound
  exact (sixfold_density_error m2).trans_lt ((div_lt_iff₀ pos).mpr (by linarith [mul_comm (m:ℝ) ε]))

end TriLower.RegularGrid
