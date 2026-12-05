import OMAStatements.S_mo_130149

-- Credit: @menelikbaye-digitalmethod

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y hconv hne q r hr hclear
  let _ : SeminormedAddCommGroup X := q.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ X := { norm_smul_le := fun a b => (map_smul_eq_mul q a b).le }
  have hd : Disjoint (Metric.ball (0 : X) r) Y := by
    apply Set.disjoint_left.mpr
    intro y hb hy
    have hsmall : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hb
    change q y < r at hsmall
    exact (not_lt_of_ge (hclear y hy)) hsmall
  obtain ⟨f, c, hball, hY⟩ := geometric_hahn_banach_open
    (convex_ball (0 : X) r) Metric.isOpen_ball hconv hd
  have hc : 0 < c := by simpa using hball 0 (Metric.mem_ball_self hr)
  refine ⟨f.toLinearMap, ?_, fun y hy => hc.le.trans (hY y hy)⟩
  intro hz
  obtain ⟨y, hy⟩ := hne
  have hfy : f y = 0 := DFunLike.congr_fun hz y
  exact (hc.trans_le (hY y hy)).ne' hfy
