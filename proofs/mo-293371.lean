import OMAStatements.S_mo_293371
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.P_mo_293371

open Filter Topology OMA.S_mo_293371

private lemma f_maps_Ici_sqrt2 {y : ℝ} (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  unfold f
  split_ifs with h2
  · exact Real.sqrt_le_sqrt h2
  · push_neg at h2
    have hpos : 0 < 2 - y := by linarith
    rw [le_div_iff₀ hpos]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      simpa using this
    nlinarith [Real.sqrt_nonneg 2]

private lemma x_one_ge_sqrt2 : Real.sqrt 2 ≤ x 1 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5_lt_3 : Real.sqrt 5 < 3 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 9)
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have h2_lt_5 : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  have hx0_ge : Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
  change Real.sqrt 2 ≤ f ((1 + Real.sqrt 5) / 2)
  exact f_maps_Ici_sqrt2 hx0_ge

theorem solution :
    (∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n) ∧ ¬ x 11 < 0 ∧ ¬ Tendsto x atTop (𝓝 0) := by
  have hge : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simpa using x_one_ge_sqrt2
    | succ m ih =>
      have hstep : x (m + 1 + 1) = f (x (m + 1)) := by
        unfold x
        rw [Function.iterate_succ_apply']
      rw [hstep]
      exact f_maps_Ici_sqrt2 (ih (Nat.succ_pos m))
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨hge, ?_, ?_⟩
  · have h11 := hge 11 (by omega)
    linarith
  · intro htend
    have hev : ∀ᶠ n in atTop, x n < Real.sqrt 2 :=
      htend.eventually (gt_mem_nhds hsqrt2_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hlt := hN (max N 1) (le_max_left _ _)
    have hge' := hge (max N 1) (le_max_right _ _)
    linarith

end OMA.P_mo_293371

theorem OMA.solution : type_of% @OMA.S_mo_293371.main :=
  OMA.P_mo_293371.solution
