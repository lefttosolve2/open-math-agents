import OMAStatements.S_mo_66924
open OMA.S_mo_66924

theorem OMA.solution : type_of% @OMA.S_mo_66924.main := by
  intro K _ D sep left right nc
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    have move (p : K × K) : (twist (a * p)).1 = a.1 * ((twist p).1 * a.2⁻¹) := by
      change a.1 * p.1 * (a.2 * p.2)⁻¹ = a.1 * (p.1 * p.2⁻¹ * a.2⁻¹)
      simp only [mul_inv_rev, mul_assoc]
    unfold OMA.S_mo_66924.sq
    rw [move, move, left, right]
    exact congrArg (_ + ·) (left a.2 x.2 y.2)
  · obtain ⟨u, v, huv⟩ := nc
    refine ⟨(v,1), (1,1), (u,u), ?_⟩
    change D (1 * v * (1 * 1)⁻¹) (u * v * (u * 1)⁻¹) + D (1 * 1) (u * 1) ≠
      D (1 * 1⁻¹) (u * u⁻¹) + D 1 u
    simp only [one_mul, mul_one, inv_one, mul_inv_cancel]
    intro h
    have he := (sep _ _).mp ((add_right_cancel h).trans ((sep 1 1).mpr rfl))
    exact huv ((mul_inv_eq_iff_eq_mul).mp he.symm)
  · intro geod mult roots count γ hg h0 t ht
    have e : (twist ∘ γ) 0 = 1 := by
      rw [Function.comp_apply, h0]
      exact Prod.ext (mul_inv_cancel (1 : K)) rfl
    rw [count _ hg e _ ht, two_mul]
    exact ⟨_, rfl⟩
