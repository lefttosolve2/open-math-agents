import OMAStatements.S_arxiv_1801_06334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (inferInstance : AddCommGroup V) with
      bracket := fun x y => p x y - p y x
      add_lie := by
        intro x y z
        show p (x + y) z - p z (x + y) = (p x z - p z x) + (p y z - p z y)
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_add := by
        intro x y z
        show p x (y + z) - p (y + z) x = (p x y - p y x) + (p x z - p z x)
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_self := by
        intro x
        show p x x - p x x = 0
        exact sub_self _
      leibniz_lie := by
        intro x y z
        show p x (p y z - p z y) - p (p y z - p z y) x =
          (p (p x y - p y x) z - p z (p x y - p y x)) + (p y (p x z - p z x) - p (p x z - p z x) y)
        have h1 := preLie x y z
        have h2 := preLie y z x
        have h3 := preLie x z y
        simp only [map_sub, LinearMap.sub_apply]
        rw [← sub_eq_zero]
        have e : p x (p y z) - p x (p z y) - (p (p y z) x - p (p z y) x) -
            (p (p x y) z - p (p y x) z - (p z (p x y) - p z (p y x)) +
              (p y (p x z) - p y (p z x) - (p (p x z) y - p (p z x) y))) =
            ((p x (p y z) - p (p x y) z) - (p y (p x z) - p (p y x) z)) +
            ((p y (p z x) - p (p y z) x) - (p z (p y x) - p (p z y) x)) -
            ((p x (p z y) - p (p x z) y) - (p z (p x y) - p (p z x) y)) := by abel
        rw [e, h1, h2, h3, sub_self, sub_self, sub_self, add_zero, sub_zero] }
  let M : @LieAlgebra K V _ L :=
    @LieAlgebra.mk K V _ L inferInstance (by
      intro t x y
      show p x (t • y) - p (t • y) x = t • (p x y - p y x)
      simp only [map_smul, LinearMap.smul_apply, smul_sub])
  exact ⟨L, M, rfl, fun x y => rfl, fun a x => rfl⟩
