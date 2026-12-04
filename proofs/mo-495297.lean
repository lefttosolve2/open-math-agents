import OMAStatements.S_mo_495297

open Polynomial OMA.S_mo_495297

namespace OMA.X_mo_495297

private noncomputable def p : ℚ[X] := X ^ 2 - 1

private theorem hp (z : ℂ) : (pc p).eval z = z ^ 2 - 1 := by simp [pc, p]

private theorem hp' (z : ℂ) : (derivative (pc p)).eval z = 2 * z := by
  simp [pc, p, derivative_pow]

private noncomputable def flip : Equiv.Perm (Fiber p 0) where
  toFun z := ⟨-z.1, by rw [hp, neg_sq, ← hp]; exact z.2⟩
  invFun z := ⟨-z.1, by rw [hp, neg_sq, ← hp]; exact z.2⟩
  left_inv z := Subtype.ext (neg_neg z.1)
  right_inv z := Subtype.ext (neg_neg z.1)

private noncomputable def half (t : unitInterval) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℝ))

private theorem half_cont : Continuous half := by unfold half; fun_prop

private theorem half_zero : half 0 = 1 := by simp [half]

private theorem half_one : half 1 = -1 := by simp [half, Complex.exp_pi_mul_I]

private noncomputable def turn : Path (0 : ℂ) 0 where
  toFun t := half t ^ 2 - 1
  continuous_toFun := (half_cont.pow 2).sub continuous_const
  source' := by simp [half_zero]
  target' := by simp [half_one]

private noncomputable def liftTurn (z : Fiber p 0) : Path z.1 (flip z).1 where
  toFun t := z.1 * half t
  continuous_toFun := continuous_const.mul half_cont
  source' := by simp [half_zero]
  target' := by simp [half_one, flip]

private theorem mon_flip : IsMonodromy p 0 flip := by
  refine ⟨turn, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, he⟩ := ht
    rw [hp'] at hz
    have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have hexp : half t ≠ 0 := Complex.exp_ne_zero _
    rw [hp, hz0] at he
    change (0 : ℂ) ^ 2 - 1 = half t ^ 2 - 1 at he
    have hzsq : half t ^ 2 = 0 := by linear_combination -he
    exact (pow_ne_zero 2 hexp) hzsq
  · intro z
    refine ⟨liftTurn z, ?_⟩
    intro t
    have hz : z.1 ^ 2 = 1 := sub_eq_zero.mp ((hp z.1).symm.trans z.2)
    change (pc p).eval (z.1 * half t) = half t ^ 2 - 1
    rw [hp, mul_pow, hz, one_mul]

end OMA.X_mo_495297

open OMA.X_mo_495297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro h
  have hsplit : p.Splits := by
    rw [show p = (X - C 1) * (X - C (-1)) by simp [p]; ring]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  letI := Polynomial.Gal.uniqueGalOfSplits p hsplit
  have hdeg : 1 ≤ p.natDegree := by
    change 1 ≤ (X ^ 2 - C (1 : ℚ)).natDegree
    rw [natDegree_X_pow_sub_C]
    decide
  have hreg : (0 : ℂ) ∉ critVal p := by
    rintro ⟨z, hz, he⟩
    rw [hp'] at hz
    have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    norm_num [hp, hz0] at he
  obtain ⟨e⟩ := h p hdeg 0 hreg
  let σ : monodromyGroup p 0 := ⟨flip, Subgroup.subset_closure mon_flip⟩
  have he : σ = 1 := e.injective (Subsingleton.elim _ _)
  let a : Fiber p 0 := ⟨1, by rw [hp]; norm_num⟩
  have ha := congrArg (fun g : monodromyGroup p 0 => (g.1 a).1) he
  change (-1 : ℂ) = 1 at ha
  norm_num at ha
