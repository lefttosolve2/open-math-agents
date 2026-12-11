import AsymptoticSixfoldDensity

open Set Filter Topology
namespace TriLower

/-- A construction need only cover one arithmetic progression to certify
a lower bound for the density over all tile counts. -/
theorem sixfold_density_of_progression {n s c d : ℕ} (hc : 0<c) (hn : 15 ≤ n)
    (boards : ∀ j : ℕ, HasManySixfoldVertices (n+c*j) (s+d*j)) :
    (d:ℝ)/c ≤ sixfoldDensity := by
  have grows : Tendsto (fun j : ℕ => n+c*j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    have h := Nat.mul_le_mul_right j (show 1 ≤ c by omega)
    omega
  have top := max_sixfold_density_limit.comp grows
  have slope : Tendsto (fun j : ℕ => ((s+d*j:ℕ):ℝ)/((n+c*j:ℕ):ℝ)) atTop (𝓝 ((d:ℝ)/c)) := by
    have cv : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
    have num : Tendsto (fun j : ℕ => (s:ℝ)/(j:ℝ)+d) atTop (𝓝 (d:ℝ)) := by
      simpa using ((tendsto_const_nhds (x:=(s:ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x:=(d:ℝ)))
    have den : Tendsto (fun j : ℕ => (n:ℝ)/(j:ℝ)+c) atTop (𝓝 (c:ℝ)) := by
      simpa using ((tendsto_const_nhds (x:=(n:ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x:=(c:ℝ)))
    apply (num.div den cv).congr'
    filter_upwards [eventually_ge_atTop 1] with j hj
    have nz : (j:ℝ)≠0 := by exact_mod_cast (show j≠0 by omega)
    push_cast
    change (_ / (j:ℝ) + (d:ℝ)) / (_ / (j:ℝ) + (c:ℝ)) = _
    rw [div_add' _ _ _ nz,div_add' _ _ _ nz,div_div_div_cancel_right₀ nz]
  apply le_of_tendsto_of_tendsto' slope top
  intro j
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast le_maxSixfold (by omega : 2 ≤ n+c*j) (boards j)

end TriLower
#print axioms TriLower.sixfold_density_of_progression
