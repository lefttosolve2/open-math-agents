import OMAStatements.S_mo_339591

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t ht0 ht
  have hpos : 0 < a₀ - 4 * t := by linarith
  have hQ : ∀ x : ℝ, OMA.S_mo_339591.Q x x x = 0 := by
    intro x; unfold OMA.S_mo_339591.Q; ring
  have hda : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-2 * 2) t := by
    have h : (-2*2:ℝ) = -(4*1) := by norm_num
    rw [h]; exact ((hasDerivAt_id t).const_mul 4).const_sub a₀
  refine ⟨hpos, hda, ?_, ?_, ?_⟩
  · rw [hQ]; simpa using hasDerivAt_const t (2 / a₀)
  · rw [hQ]
    have h1 := (hda.inv hpos.ne').const_mul 2
    have e1 : (fun y => 2 * (fun s : ℝ => a₀ - 4 * s)⁻¹ y) = fun s => 2 / (a₀ - 4 * s) := by
      funext s; simp only [Pi.inv_apply, div_eq_mul_inv]
    have e2 : 2 * (-(-2 * 2) / (a₀ - 4 * t) ^ 2) = -0 + 2 * (2 / (a₀ - 4 * t)) ^ 2 := by
      rw [neg_zero, zero_add, div_pow]; field_simp
    rw [e1, e2] at h1
    exact h1
  · intro htp
    apply div_lt_div_of_pos_left (by norm_num) hpos (by linarith)
