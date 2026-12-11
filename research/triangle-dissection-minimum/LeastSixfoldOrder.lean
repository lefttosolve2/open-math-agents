import SixfoldDensityLimit

open Set Filter Topology
namespace TriLower

theorem HasManySixfoldVertices.mono {n h k : ℕ} (w : HasManySixfoldVertices n h)
    (le : k ≤ h) : HasManySixfoldVertices n k := by
  obtain ⟨D,S,s,T,outer,shape,cover,apart,per,p,hit⟩ := w
  exact ⟨D,S,s,T,outer,shape,cover,apart,per,(Fin.castLEEmb le).trans p,
    fun i => hit (Fin.castLE le i)⟩

theorem sixfold_iff_le_max {n k : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n k ↔ k ≤ maxSixfold n :=
  ⟨le_maxSixfold (by omega),fun h => (maxSixfold_attained hn).mono h⟩

private theorem exists_order (k : ℕ) : ∃ n : ℕ, 15 ≤ n ∧ k ≤ maxSixfold n := by
  use 16*k+15
  exact ⟨by omega,le_maxSixfold (by omega) (paired_sixfold_by_parity (by omega) (by omega))⟩

/-- Least order at or above 15 with room for k distinct sixfold vertices.
For k>0 the geometric upper bound already requires at least 18 tiles. -/
noncomputable def minSixfoldOrder (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_order k)

theorem min_order_attained (k : ℕ) :
    15 ≤ minSixfoldOrder k ∧ k ≤ maxSixfold (minSixfoldOrder k) := by
  classical
  exact Nat.find_spec (exists_order k)

theorem min_order_le {n k : ℕ} (hn : 15 ≤ n) (room : k ≤ maxSixfold n) :
    minSixfoldOrder k ≤ n := by
  classical
  exact Nat.find_min' (exists_order k) ⟨hn,room⟩

theorem min_order_bounds (k : ℕ) :
    6*k+12 ≤ minSixfoldOrder k ∧ minSixfoldOrder k ≤ 16*k+15-k%2 := by
  obtain ⟨hn,hk⟩ := min_order_attained k
  have cap := (maxSixfold_bounds hn).2
  have parity := Nat.mod_le k 2
  refine ⟨by omega,min_order_le (by omega) ?_⟩
  exact le_maxSixfold (by omega) (paired_sixfold_by_parity (by omega) (by omega))

private theorem orders_escape : Tendsto minSixfoldOrder atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  have cap := (min_order_bounds k).1
  omega

/-- The two adjacent orders around the first realization squeeze the inverse
ratio, even though the maximum mark count need not be monotone in the order. -/
theorem min_order_limit_of_density
    (lim : Tendsto (fun n : ℕ => (maxSixfold n:ℝ)/n) atTop (𝓝 sixfoldDensity)) :
    Tendsto (fun k : ℕ => (minSixfoldOrder k:ℝ)/k) atTop (𝓝 sixfoldDensity⁻¹) := by
  let N := minSixfoldOrder
  have grows : Tendsto N atTop atTop := orders_escape
  have prev : Tendsto (fun k => N k-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [grows.eventually_ge_atTop (n+1)] with k hk
    omega
  have upper : Tendsto (fun k => (maxSixfold (N k):ℝ)/N k) atTop (𝓝 sixfoldDensity) :=
    lim.comp grows
  have ratio : Tendsto (fun k => ((N k-1:ℕ):ℝ)/(N k:ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun k => (1:ℝ)-1/(N k:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
        ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp grows))
    apply h.congr'
    filter_upwards [grows.eventually_ge_atTop 1] with k hk
    rw [Nat.cast_sub hk]
    have pos : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
    push_cast
    field_simp
  have low : Tendsto (fun k => (maxSixfold (N k-1):ℝ)/N k) atTop (𝓝 sixfoldDensity) := by
    have h := (lim.comp prev).mul ratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [grows.eventually_ge_atTop 2] with k hk
    change _ / ((N k-1:ℕ):ℝ) * (((N k-1:ℕ):ℝ)/(N k:ℝ)) = _
    have pos : (0:ℝ)<((N k-1:ℕ):ℝ) := by exact_mod_cast (show 0<N k-1 by omega)
    field_simp
  have squeezed : Tendsto (fun k : ℕ => (k:ℝ)/N k) atTop (𝓝 sixfoldDensity) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low upper
    · filter_upwards [grows.eventually_ge_atTop 16] with k hk
      have fewer : maxSixfold (N k-1)<k := by
        by_contra! enough
        have before := min_order_le (n:=N k-1) (by omega) enough
        change N k ≤ N k-1 at before
        omega
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast fewer.le
    · filter_upwards with k
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (min_order_attained k).2
  have positive : 0<sixfoldDensity := lt_of_lt_of_le (by norm_num) sixfold_density_bounds.1
  simpa only [inv_div] using squeezed.inv₀ positive.ne'

end TriLower
#print axioms TriLower.sixfold_iff_le_max
#print axioms TriLower.min_order_bounds
#print axioms TriLower.min_order_limit_of_density
