import OMAStatements.S_arxiv_2604_04556

open OMA.S_arxiv_2604_04556 Matrix AddChar Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  let ψ := ZMod.stdAddChar (N := k)
  let s : ℂ := (Real.sqrt k : ℝ)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs : s*s = (k : ℂ) := by
    dsimp [s]
    exact_mod_cast Real.mul_self_sqrt hk
  have hstar (a : ZMod k) : star (ψ a) = ψ (-a) := by
    change star ((ZMod.toCircle a : Circle) : ℂ) = (ZMod.toCircle (-a) : Circle)
    rw [map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  have hsum (t : ZMod k) : ∑ i, ψ (t*i) = if t = 0 then (k : ℂ) else 0 := by
    split_ifs with h
    · simp [h,ψ,ZMod.card]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k h)
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply,Matrix.one_apply]
  have hterm (j : ZMod k) :
      modularS k a j * (modularS k)ᴴ j b = ψ ((a-b)*j)/(s*s) := by
    change (ψ (a*j)/s)*star (ψ (b*j)/s) = _
    rw [star_div₀,hstar,show star s = s by simp [s],div_mul_div_comm,
      ← map_add_eq_mul,sub_mul,sub_eq_add_neg]
  simp_rw [hterm]
  rw [← sum_div,hsum,hs]
  simp only [sub_eq_zero]
  split_ifs with h
  · exact div_self (by exact_mod_cast NeZero.ne k)
  · simp
