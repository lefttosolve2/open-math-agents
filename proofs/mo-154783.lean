import OMAStatements.S_mo_154783

private noncomputable def g (x : ℝ) : ℝ := x ^ 2 + 1

private lemma g_pos (x : ℝ) : 0 < g x := by
  unfold g
  positivity

private lemma first_deriv : deriv g = fun x => 2 * x := by
  funext x
  have h := ((hasDerivAt_id x).pow 2).add_const 1
  change HasDerivAt g _ x at h
  exact h.deriv.trans (by simp)

private lemma second_deriv (x : ℝ) : iteratedDeriv 2 g x = 2 := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ]
  rw [iteratedDeriv_one, first_deriv]
  simpa using ((hasDerivAt_id x).const_mul 2).deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154783.main) := by
  intro h
  have hc : ContDiff ℝ 2 g := (contDiff_id.pow 2).add contDiff_const
  have hroots : {x | g x = 0} = ∅ := by
    ext x
    simp [(g_pos x).ne']
  obtain ⟨zs, C, hC, hcenters, hb⟩ :=
    h 2 g (1 / 4) (by decide) (by norm_num) hc
      (fun x => by rw [second_deriv x]; norm_num) (by simp [hroots])
  have hz (z : ℝ) (hm : z ∈ zs) : z = 0 := by
    obtain ⟨j, hj, h0⟩ := hcenters z hm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact False.elim ((g_pos z).ne' h0)
    · rw [iteratedDeriv_one, first_deriv] at h0
      linarith
  have hprod (x : ℝ) (hx : 0 ≤ x) :
      (zs.map (fun z => |x - z|)).prod = x ^ zs.length := by
    have he : zs.map (fun z => |x - z|) = zs.map (fun _ => x) := by
      apply List.map_congr_left
      intro z hm
      simp [hz z hm, abs_of_nonneg hx]
    rw [he]
    change (zs.map (Function.const ℝ x)).prod = _
    rw [List.map_const, List.prod_replicate]
  by_cases hn : zs = []
  · subst zs
    let x := C⁻¹ + 1
    have hh := (hb x (by simp)).2
    rw [abs_of_pos (g_pos x)] at hh
    simp [g, x] at hh
    nlinarith [sq_nonneg C⁻¹, inv_pos.mpr hC]
  · let x := min 1 (C / 2)
    have hx : 0 < x := lt_min (by norm_num) (by positivity)
    have hx1 : x ≤ 1 := min_le_left _ _
    have hxC : x ≤ C / 2 := min_le_right _ _
    have hlen : 1 ≤ zs.length := by
      cases zs <;> simp_all
    have hh := (hb x (fun hm => hx.ne' (hz x hm))).2
    rw [hprod x hx.le, abs_of_pos (g_pos x)] at hh
    have hpow : x ^ zs.length ≤ x := by
      simpa using pow_le_pow_of_le_one hx.le hx1 hlen
    have hm := mul_le_mul_of_nonneg_left (hpow.trans hxC) (inv_nonneg.mpr hC.le)
    have hhalf : C⁻¹ * (C / 2) = 1 / 2 := by field_simp
    rw [hhalf] at hm
    unfold g at hh
    nlinarith [sq_nonneg x]
