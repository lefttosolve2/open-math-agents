import OMAStatements.S_mo_431657

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], 0, 0]
  let b : Fin 5 → ℝ := ![0,1,1,0,0]
  let q (x y : Fin 2 → ℝ) := (x 0 * y 0)^2 + (1-x 0*y 1)^2 + (1-x 1*y 0)^2
  have hq (x y : Fin 2 → ℝ) : (∑ i, (b i - x ⬝ᵥ (A i *ᵥ y))^2) = q x y := by
    simp [q, b, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.isValue]
    ring
  refine ⟨2,2,5,A,b,by decide,?_⟩
  rintro ⟨x,y,h⟩
  have hpos : 0 < q x y := by
    by_contra hn
    have hp : q x y ≤ 0 := le_of_not_gt hn
    unfold q at hp
    have h0 : x 0 * y 0 = 0 := by nlinarith [sq_nonneg (1-x 0*y 1), sq_nonneg (1-x 1*y 0)]
    have h1 : 1-x 0*y 1 = 0 := by nlinarith [sq_nonneg (x 0*y 0), sq_nonneg (1-x 1*y 0)]
    have h2 : 1-x 1*y 0 = 0 := by nlinarith [sq_nonneg (x 0*y 0), sq_nonneg (1-x 0*y 1)]
    rcases mul_eq_zero.mp h0 with h0|h0 <;> simp [h0] at h1 h2
  let t := min (q x y) 1 / 2
  have ht : 0 < t := div_pos (lt_min hpos zero_lt_one) (by norm_num)
  have htx : t ≤ 1 := by dsimp [t]; linarith [min_le_right (q x y) (1 : ℝ)]
  have htq : t < q x y := by dsimp [t]; linarith [min_le_left (q x y) (1 : ℝ)]
  have hlt : t^2 < q x y := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htx)]
  have hm := h ![1,t⁻¹] ![t,1]
  rw [hq,hq] at hm
  have e : q ![1,t⁻¹] ![t,1] = t^2 := by simp [q, inv_mul_cancel₀ ht.ne']
  exact hlt.not_ge (e ▸ hm)
