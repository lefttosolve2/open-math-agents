import OMAStatements.S_mo_431664

/-!
Apply the second clause of the `DDbar` hypothesis to `a` with `(m, p, q) = (1, 0, 1)`: it gives a
smooth `(1,1)`-form `u` with `d u = -d a` on every chart target. Then `b = u` and `c = 0` work,
because the exterior derivative is additive at points of differentiability.
-/

open OMA.S_mo_431664 in
theorem OMA.solution : type_of% @OMA.S_mo_431664.main := by
  intro n M _ _ _ _ _ hdd a ha _ hda
  obtain ⟨_, (u : Form n M 2), _, _, _, hu, hupure, _, _, _, hdu⟩ := hdd.2 1 0 1 rfl a ha hda
  refine ⟨u, 0, hu, hupure, ⟨fun x => contDiffOn_const, fun x y t _ _ w => rfl⟩, ?_, ?_⟩
  · intro x t _ z w
    simp
  · intro x t ht
    have hopen : IsOpen (chartAt (Model n) x).target := (chartAt (Model n) x).open_target
    have hda' : DifferentiableAt ℝ (a x) t :=
      ((ha.1 x).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ht)
    have hdu' : DifferentiableAt ℝ (u x) t :=
      ((hu.1 x).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ht)
    have e : (a + u + 0) x = a x + u x := by simp
    have h1 : extDeriv (u x) t = -extDeriv (a x) t := hdu x ht
    show extDeriv ((a + u + 0) x) t = 0
    rw [e, extDeriv_add hda' hdu', h1, add_neg_cancel]
