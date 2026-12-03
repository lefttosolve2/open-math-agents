import OMAStatements.S_mo_445912

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have hbzero (a b : ℝ) (x y : V) (hx : T x = a • x-b • y)
      (hy : T y = a • y+b • x) (hn : (x,y) ≠ (0,0)) : b=0 := by
    have he := hT x y
    rw [hx,hy,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right] at he
    have hp : 0 < (inner ℝ x x) + (inner ℝ y y) := by
      by_cases hx0 : x=0
      · have hy0 : y ≠ 0 := fun h => hn (by simp [hx0,h])
        rw [hx0,inner_zero_left,zero_add]
        exact real_inner_self_pos.mpr hy0
      · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hx0) real_inner_self_nonneg
    have hh : b*((inner ℝ x x) + (inner ℝ y y))=0 := by linarith [he]
    exact (mul_eq_zero.mp hh).resolve_right hp.ne'
  refine ⟨hbzero,fun a b => ?_⟩
  constructor
  · rintro ⟨x,y,hn,hx,hy⟩
    have hb := hbzero a b x y hx hy hn
    subst b
    refine ⟨rfl,?_⟩
    by_cases h : x=0
    · exact ⟨y,fun hy0 => hn (by simp [h,hy0]),by simpa using hy⟩
    · exact ⟨x,h,by simpa using hx⟩
  · rintro ⟨rfl,v,hv,he⟩
    exact ⟨v,0,by simpa using hv,by simpa using he,by simp⟩
