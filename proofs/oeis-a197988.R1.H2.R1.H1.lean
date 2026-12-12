import OMAReductions.R_oeis_a197988_R1_H2_R1

-- Credit: @NathanNT
open Equiv

-- A moved point and its image account for two of the three letters.
-- Injectivity forces the last letter to be fixed.
private lemma moved_pair (g : Perm (Fin 3)) (hne : g ≠ 1) (h : g*g = 1) :
    ∃ x y : Fin 3, x ≠ y ∧ g = swap x y := by
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ x := by
    by_contra! hfix
    exact hne (Perm.ext hfix)
  have hxx : g (g x) = x := congrArg (fun e : Perm (Fin 3) => e x) h
  refine ⟨x,g x,hx.symm,?_⟩
  ext z
  by_cases hzx : z = x
  · simp [hzx]
  by_cases hzy : z = g x
  · rw [hzy,swap_apply_right,hxx]
  rw [swap_apply_of_ne_of_ne hzx hzy]
  have h1 : g z ≠ g x := g.injective.ne hzx
  have h2 : g z ≠ x := by
    intro he
    exact hzy (g.injective (he.trans hxx.symm))
  omega

theorem OMA.solution : OMA.R_oeis_a197988_R1_H2_R1.H1 := by
  intro g hne h
  obtain ⟨x,y,hxy,rfl⟩ := moved_pair g hne h
  let k := swap 0 x * swap 1 (swap 0 x y)
  have hy : (0 : Fin 3) ≠ swap 0 x y := by
    intro he
    have := congrArg (swap 0 x) he
    exact hxy (by simpa using this)
  have h0 : k 0 = x := by
    unfold k
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) hy,
      swap_apply_left]
  have h1 : k 1 = y := by simp [k,Perm.mul_apply]
  exact ⟨k,by rw [mul_swap_eq_swap_mul, mul_inv_cancel_right, h0, h1]⟩
