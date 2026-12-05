import OMAStatements.S_mo_212518
import Mathlib
open Filter Polynomial
 theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P h0 h1 hr
  have d1 : (1 + X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree
  have d3 : (X ^ 3 - X : Polynomial ℝ).natDegree ≤ 3 := by compute_degree
  have hd : ∀ n, (P n).natDegree ≤ 2 * n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => rw [h1]; compute_degree
    | more n ih ih' =>
      rw [hr]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · exact le_trans natDegree_mul_le (by omega)
      · exact le_trans natDegree_mul_le (by omega)
  rintro ⟨f, hf⟩
  have ht : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hp := hf.comp (tendsto_id.prodMk ht)
  have hz : (fun n : ℕ => (P n).coeff (2 * n + 1) / f (n, 2 * n + 1)) = fun _ => 0 := by
    funext n
    rw [coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), zero_div]
  change Tendsto (fun n : ℕ => (P n).coeff (2 * n + 1) / f (n, 2 * n + 1)) atTop (nhds 1) at hp
  rw [hz] at hp
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hp
  norm_num at he
