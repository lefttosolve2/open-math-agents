import OMAStatements.S_mo_304936

open Set MeasureTheory Real
open OMA.S_mo_304936

namespace Mo304936

theorem constant_bound (σ T k : ℝ) (Ω : Set ℝ) :
    Bound σ Ω T (fun _ _ => k) |k| := by
  refine ⟨abs_nonneg k, fun _ _ _ _ => le_rfl, ?_⟩
  intro t ht s hs x hx y hy
  simp only [sub_self, abs_zero]
  positivity

theorem op_at_one (x : ℝ) :
    op 2 {0} (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1)
      (fun _ _ => 0) 1 x = exp (-({0} : Set ℝ).indicator (fun _ => 1) x) := by
  have ht : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  simp [op, kernel, ht, intervalIntegral.integral_const, smul_eq_mul]

end Mo304936

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304936.main) := by
  intro h
  have hω : ({0} : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    simp only [mem_singleton_iff] at hx
    subst x
    norm_num
  have hc : ∃ m > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 2,
      ∀ x ∈ closure (Ioo (-1 : ℝ) 1), m ≤ (1 : ℝ) :=
    ⟨1, by norm_num, fun _ _ _ _ => le_rfl⟩
  obtain ⟨M, hM, _, hHolder⟩ := (h (1 / 2) 2 (Ioo (-1) 1) {0}
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1)
    (by norm_num) (by norm_num) isOpen_Ioo (Metric.isBounded_Ioo _ _) hω
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h0 | h1 | h0 | h0 | h1 <;> subst v
      all_goals exact ⟨_, Mo304936.constant_bound ..⟩)
    hc ⟨_, Mo304936.constant_bound ..⟩).1 (fun _ _ => 0)
    ⟨_, Mo304936.constant_bound ..⟩
  have hexp : exp (-1 : ℝ) < 1 := exp_lt_one_iff.mpr (by norm_num)
  -- Choose a nonzero point whose Hölder allowance is smaller than the jump.
  let ε := (1 - exp (-1 : ℝ)) / (M + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hexp) (by linarith)
  obtain ⟨y, hy0, hy⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1)
    (pow_pos hε 2))
  have hy1 : y < 1 := hy.trans_le (min_le_left ..)
  have hyΩ : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hy1⟩
  have htime : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  specialize hHolder 1 htime 1 htime y hyΩ 0 hzero
  rw [Mo304936.op_at_one, Mo304936.op_at_one] at hHolder
  have hyω : y ∉ ({0} : Set ℝ) := by simpa using hy0.ne'
  simp [hyω, abs_of_pos hy0, abs_of_pos (sub_pos.mpr hexp)] at hHolder
  rw [show y ^ (2 : ℝ)⁻¹ = √y by rw [Real.sqrt_eq_rpow, one_div]] at hHolder
  have hsqrt : √y < ε := (Real.sqrt_lt' hε).mpr (hy.trans_le (min_le_right ..))
  have hmul : (M + 1) * ε = 1 - exp (-1 : ℝ) := by
    dsimp [ε]
    field_simp
  have hstrict := mul_lt_mul_of_pos_left hsqrt (show 0 < M + 1 by linarith)
  nlinarith only [hHolder, hmul, hstrict, Real.sqrt_nonneg y]
