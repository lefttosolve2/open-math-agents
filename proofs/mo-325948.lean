import OMAStatements.S_mo_325948

open OMA.S_mo_325948 in
theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E hg hC hD hE hδD hδE A
  have eA : ∀ x y, A x y = E x y - D x y := fun x y => by simp [A]
  have symA : ∀ x y, A x y = A y x := by
    intro x y
    rw [eA, eA]
    rw [← sub_eq_zero]
    have h3 : E x y - E y x = D x y - D y x := by rw [hD, hE]
    rw [← sub_eq_zero] at h3
    rw [← h3]; abel
  have key : ∀ x y z, g (C (A x y)) z + g (C (A x z)) y
      = g (D x (C z)) y - g (C (D x z)) y := by
    intro x y z
    have h1 := hδE x y z
    have h2 := hδD x y (C z)
    have a1 : g (C (A x y)) z = g (E x y) (C z) - g (D x y) (C z) := by
      rw [hC, eA, map_sub, AddMonoidHom.sub_apply]
    have a2 : g (C (A x z)) y = g y (C (E x z)) - g y (C (D x z)) := by
      rw [hg, eA, map_sub, map_sub]
    have a3 : g (D x (C z)) y = g y (D x (C z)) := hg _ _
    have a4 : g (C (D x z)) y = g y (C (D x z)) := hg _ _
    rw [a1, a2, a3, a4]
    linear_combination h2 - h1
  have Tsym : ∀ x y z, g (D x (C z)) y - g (C (D x z)) y
      = g (D x (C y)) z - g (C (D x y)) z := by
    intro x y z
    rw [← key, ← key]; ring
  refine ⟨?_, ?_⟩
  · intro x y z
    simp only [endDeriv, map_sub, AddMonoidHom.sub_apply]
    have k1 := key x y z
    have k2 := key y x z
    have k3 := key z x y
    have t1 := Tsym x y z
    have t2 := Tsym y x z
    have t3 := Tsym z x y
    rw [symA y x] at k2
    rw [symA z x, symA z y] at k3
    linear_combination k1 + k2 - k3 + t1 + t2 - t3
  · intro x y z w
    have hR : curvature E br x y z = curvature D br x y z +
        (D x (A y z) - A y (D x z) - A (D x y) z -
          (D y (A x z) - A x (D y z) - A (D y x) z) +
          (A x (A y z) - A y (A x z))) := by
      simp only [curvature, ← hD x y, eA, map_sub, AddMonoidHom.sub_apply]
      abel
    rw [hR]
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
    abel
