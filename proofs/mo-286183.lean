import OMAStatements.S_mo_286183

open OMA.S_mo_286183

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u (x : Plane) := -x.1^2-x.2^2
  have hc : ContDiff ℝ 1 u := by unfold u; fun_prop
  have hstrict : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab => ?_⟩
    have he : 0 < (x.1-y.1)^2+(x.2-y.2)^2 := by
      by_contra hn
      apply hne
      apply Prod.ext <;> nlinarith [sq_nonneg (x.1-y.1), sq_nonneg (x.2-y.2)]
    change a*u x+b*u y < u (a • x + b • y)
    have e : u (a • x + b • y) - (a*u x+b*u y) =
        a*b*((x.1-y.1)^2+(x.2-y.2)^2) := by
      simp [u]
      linear_combination
        (-a*x.1^2-a*x.2^2-b*y.1^2-b*y.2^2)*hab
    exact sub_pos.mp (e.symm ▸ mul_pos (mul_pos ha hb) he)
  refine ⟨u,u,{0},0,hc,hstrict,hc,hstrict,?_,rfl⟩
  intro x
  change x = 0 ↔ ∀ y ∈ ({0} : Set Plane), ¬ better u u x y ∧ ¬ better u u y x
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro rfl
    simp [better]
  · rintro ⟨h,_⟩
    apply Prod.ext <;> simp
    · by_contra hn
      apply h
      have hneg : u x < u 0 := by
        unfold u
        simp
        have := sq_pos_of_ne_zero hn
        linarith [sq_nonneg x.2]
      exact ⟨hneg,hneg⟩
    · by_contra hn
      apply h
      have hneg : u x < u 0 := by
        unfold u
        simp
        have := sq_pos_of_ne_zero hn
        linarith [sq_nonneg x.1]
      exact ⟨hneg,hneg⟩
