import OMAStatements.S_mo_35387

open ZMod

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι f a b k
  have hstar (x : ZMod N) : star (stdAddChar (-x)) = stdAddChar x := by
    change (starRingEnd ℂ) (↑(toCircle (-x)) : ℂ) = ↑(toCircle x)
    rw [← Circle.coe_inv_eq_conj (toCircle (-x)), AddChar.map_neg_eq_inv, inv_inv]
  have happ (a : ι) :
      dft f k a = ∑ j : ZMod N, stdAddChar (-(j * k)) * f j a := by
    rw [dft_apply, Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ t : ZMod N, ∑ l : ZMod N,
        stdAddChar (-(l * k)) * (f (t + l) a * star (f t b)) := by
      rw [dft_apply]
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ t : ZMod N, ∑ j : ZMod N,
        (stdAddChar (t * k) * star (f t b)) * (stdAddChar (-(j * k)) * f j a) := by
      apply Finset.sum_congr rfl
      intro t _
      refine Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun l => ?_)
      have hchar :
          stdAddChar (t * k) * stdAddChar (-((t + l) * k)) = stdAddChar (-(l * k)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      change stdAddChar (-(l * k)) * (f (t + l) a * star (f t b)) =
        (stdAddChar (t * k) * star (f t b)) * (stdAddChar (-((t + l) * k)) * f (t + l) a)
      linear_combination (star (f t b) * f (t + l) a) * hchar.symm
    _ = _ := by
      rw [happ a, happ b]
      simp only [star_sum, star_mul, hstar, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
