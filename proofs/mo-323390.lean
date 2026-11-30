import OMAStatements.S_mo_323390

-- Problem: double points of continuous maps from the circle to the reals (MathOverflow 323390)
-- Upstream: formal-conjectures statements/mo-323390.lean (declaration OMA.S_mo_323390.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Lift M to the 2π-periodic g(t) = M(exp(it)), pick s < r < s + 2π with g s ≠ g r, and apply
-- the intermediate value theorem on [s, r] and on [r, s + 2π]: every value strictly between
-- g s and g r is taken on both open arcs, at two different points of the circle.

namespace OMA.P323390

open OMA.S_mo_323390 Set

theorem arc_hit (g : ℝ → ℝ) (hg : Continuous g) (x y c : ℝ) (hxy : x ≤ y)
    (hc : c ∈ Ioo (min (g x) (g y)) (max (g x) (g y))) :
    ∃ t, x < t ∧ t < y ∧ g t = c := by
  have h1 : c ∈ uIcc (g x) (g y) := by
    rw [uIcc]; exact ⟨hc.1.le, hc.2.le⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hg.continuousOn h1
  rw [uIcc_of_le hxy] at ht
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, htc⟩
  · rintro rfl
    rcases hc with ⟨h2, h3⟩
    rw [htc] at h2 h3
    simp only [min_lt_iff, lt_max_iff, lt_self_iff_false, or_false, false_or] at h2 h3
    linarith
  · rintro rfl
    rcases hc with ⟨h2, h3⟩
    rw [htc] at h2 h3
    simp only [min_lt_iff, lt_max_iff, lt_self_iff_false, or_false, false_or] at h2 h3
    linarith

end OMA.P323390

open OMA.S_mo_323390 OMA.P323390 Set in
theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM ⟨u, v, huv⟩
  set g : ℝ → ℝ := fun t => M (Circle.exp t) with hgdef
  have hg : Continuous g := hM.comp Circle.exp.continuous
  have hper : Function.Periodic g (2 * Real.pi) := fun t => by
    simp only [hgdef, Circle.exp_add_two_pi]
  obtain ⟨s, hs⟩ := Circle.exp_surjective u
  obtain ⟨r, hr⟩ := Circle.exp_surjective v
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set r' := toIcoMod hp s r with hr'
  have hr'mem : r' ∈ Ico s (s + 2 * Real.pi) := toIcoMod_mem_Ico hp s r
  have hgr' : g r' = g r := by
    rw [hr', toIcoMod]; exact hper.sub_zsmul_eq _
  have hne : g s ≠ g r' := by
    rw [hgr']; simp only [hgdef, hs, hr]; exact huv
  have hsr : s < r' := lt_of_le_of_ne hr'mem.1 (fun h => hne (by rw [h]))
  have hend : g (s + 2 * Real.pi) = g s := hper s
  have hmin : min (g s) (g r') < max (g s) (g r') := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  refine (Ioo_infinite hmin).mono ?_
  intro c hc
  obtain ⟨t1, h1a, h1b, h1c⟩ := arc_hit g hg s r' c hsr.le hc
  have hc2 : c ∈ Ioo (min (g r') (g (s + 2 * Real.pi))) (max (g r') (g (s + 2 * Real.pi))) := by
    rw [hend, min_comm, max_comm]; exact hc
  obtain ⟨t2, h2a, h2b, h2c⟩ := arc_hit g hg r' (s + 2 * Real.pi) c hr'mem.2.le hc2
  refine ⟨Circle.exp t1, Circle.exp t2, ?_, h1c, h2c⟩
  intro h
  have hinj := Circle.exp_injOn_Ico (a := s) (b := s + 2 * Real.pi) (by linarith)
  have := hinj ⟨h1a.le, by linarith⟩ ⟨by linarith, h2b⟩ h
  linarith
