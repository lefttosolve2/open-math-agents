import OMAStatements.S_mo_404424

namespace OMA.S_mo_404424

open Filter
open scoped Topology

theorem complete : type_of% @OMA.S_mo_404424.main := by
  intro s hs
  let w : ℕ → ℝ := fun l => Real.sqrt (Real.rpow (eigenvalue l) s)
  have wpos (l : ℕ) : 0 < w l := by
    exact Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by unfold eigenvalue; positivity) _)
  have wsq (l : ℕ) : (w l)^2 = Real.rpow (eigenvalue l) s :=
    Real.sq_sqrt (Real.rpow_nonneg (by unfold eigenvalue; positivity) _)
  let a : ℕ → ℝ := fun l => ((1/2 : ℝ)^l) / w l
  let f : ℕ → ℝ → ℝ := fun l r => ((2 : ℝ)^l * w l) / r^2
  refine ⟨a, f, ?_, ?_, ?_⟩
  · have he : (fun l : ℕ => Real.rpow (eigenvalue l) s * (a l)^2) =
        fun l : ℕ => (1/4 : ℝ)^l := by
      funext l
      rw [← wsq]
      dsimp [a]
      rw [div_pow]
      have h : ((1/2 : ℝ)^l)^2 = (1/4 : ℝ)^l := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [← h]
      field_simp [(wpos l).ne']
      <;> ring
    rw [he]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro l
    constructor
    · intro r hr
      have hr0 : r ≠ 0 := by
        change 1 ≤ r at hr
        linarith
      exact analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hr0)
    · have hc : 0 < (2 : ℝ)^l * w l := mul_pos (by positivity) (wpos l)
      refine ⟨(2 : ℝ)^l * w l, hc, fun r hr => ?_⟩
      have hf : 0 ≤ f l r := div_nonneg hc.le (sq_nonneg r)
      rw [abs_of_nonneg hf]
  · intro r hr
    have hr0 : r ≠ 0 := by linarith
    have he (l : ℕ) : f l r * a l = (r^2)⁻¹ := by
      dsimp [f, a]
      have hg : (2 : ℝ)^l * (1/2 : ℝ)^l = 1 := by rw [← mul_pow]; norm_num
      calc
        _ = ((2 : ℝ)^l * (1/2 : ℝ)^l) / r^2 := by
          field_simp [(wpos l).ne', hr0] <;> ring
        _ = (r^2)⁻¹ := by rw [hg, one_div]
    refine ⟨he, ?_⟩
    intro h
    have hf : (fun l => (f l r * a l)^2) = fun _ => ((r^2)⁻¹)^2 :=
      funext fun l => congrArg (fun x : ℝ => x^2) (he l)
    rw [hf] at h
    have hz : ((r^2)⁻¹)^2 = 0 :=
      (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds).symm
    exact (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 2 hr0))) hz

end OMA.S_mo_404424

theorem OMA.solution : type_of% @OMA.S_mo_404424.main :=
  OMA.S_mo_404424.complete
