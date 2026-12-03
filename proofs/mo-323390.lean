import OMAStatements.S_mo_323390

open Set OMA.S_mo_323390

namespace OMA.X_mo_323390

lemma ivt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    Ioo (min (f a) (f b)) (max (f a) (f b)) ⊆ f '' Ioo a b := by
  by_cases h : f a ≤ f b
  · simpa [min_eq_left h, max_eq_right h] using intermediate_value_Ioo hab hf.continuousOn
  · have h' : f b ≤ f a := le_of_not_ge h
    simpa [min_eq_right h', max_eq_left h'] using intermediate_value_Ioo' hab hf.continuousOn

end OMA.X_mo_323390

open OMA.X_mo_323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM
  rintro ⟨u, v, huv⟩
  let a := min u.val.arg v.val.arg
  let b := max u.val.arg v.val.arg
  let f := M ∘ Circle.exp
  have hf : Continuous f := hM.comp Circle.exp.continuous
  have ha : -Real.pi < a := lt_min (Complex.neg_pi_lt_arg _) (Complex.neg_pi_lt_arg _)
  have hb : b ≤ Real.pi := max_le (Complex.arg_le_pi _) (Complex.arg_le_pi _)
  have hab : a ≤ b := min_le_max
  have hba : b ≤ a + 2 * Real.pi := by linarith
  have hne : f a ≠ f b := by
    by_cases h : u.val.arg ≤ v.val.arg
    · simpa [a, b, f, min_eq_left h, max_eq_right h, Circle.exp_arg] using huv
    · have h' : v.val.arg ≤ u.val.arg := le_of_not_ge h
      simpa [a, b, f, min_eq_right h', max_eq_left h', Circle.exp_arg] using huv.symm
  have hperiod : f (a + 2 * Real.pi) = f a := by simp [f, Circle.exp_add_two_pi]
  apply (Set.Ioo_infinite (lt_of_le_of_ne min_le_max (by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h.ne
    · simpa [min_eq_right h.le, max_eq_left h.le] using h.ne))).mono
  intro p hp
  obtain ⟨x, hx, hfx⟩ := ivt hab hf hp
  have hp' : p ∈ Ioo (min (f b) (f (a + 2 * Real.pi))) (max (f b) (f (a + 2 * Real.pi))) := by
    simpa [hperiod, min_comm, max_comm] using hp
  obtain ⟨y, hy, hfy⟩ := ivt hba hf hp'
  refine ⟨Circle.exp x, Circle.exp y, ?_, hfx, hfy⟩
  intro heq
  have hinj : Set.InjOn Circle.exp (Ioo a (a + 2 * Real.pi)) :=
    Circle.exp_injOn_of_forall_sub_mem_Ioo fun s hs t ht =>
      ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hxy := hinj ⟨hx.1, hx.2.trans_le hba⟩ ⟨hab.trans_lt hy.1, hy.2⟩ heq
  exact (hx.2.trans hy.1).ne hxy
