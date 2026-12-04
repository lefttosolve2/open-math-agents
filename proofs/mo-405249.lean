import OMAStatements.S_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  have ht : HasDerivAt (fun s : ℝ => x - c * s) (-c) t :=
    (hasDerivAt_const_mul c).const_sub x
  have hx : HasDerivAt (fun y : ℝ => y - c * t) 1 x :=
    (hasDerivAt_id' x).sub_const (c * t)
  refine ⟨?_, ?_, by ring, by simp⟩
  · have hcoeff : 2 * (x - c * t) * (-c) = -2 * c * (x - c * t) := by ring
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hcoeff] using ht.fun_pow 2
  · simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hx.fun_pow 2
