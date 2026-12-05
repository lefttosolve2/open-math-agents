import OMAStatements.S_arxiv_1801_06334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ instV instM p preLie
  let L : LieRing V :=
    { toAddCommGroup := instV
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
        show p x (p y z - p z y) - p (p y z - p z y) x
            = (p (p x y - p y x) z - p z (p x y - p y x))
              + (p y (p x z - p z x) - p (p x z - p z x) y)
        simp only [map_sub, LinearMap.sub_apply]
        have h1 := preLie x y z
        have h2 := preLie x z y
        have h3 := preLie y z x
        rw [← sub_eq_zero] at h1 h2 h3 ⊢
        have key : p x (p y z) - p x (p z y) - (p (p y z) x - p (p z y) x)
            - (p (p x y) z - p (p y x) z - (p z (p x y) - p z (p y x))
              + (p y (p x z) - p y (p z x) - (p (p x z) y - p (p z x) y)))
            = (p x (p y z) - p (p x y) z - (p y (p x z) - p (p y x) z))
              - (p x (p z y) - p (p x z) y - (p z (p x y) - p (p z x) y))
              + (p y (p z x) - p (p y z) x - (p z (p y x) - p (p z y) x)) := by
          abel
        rw [key, h1, h2, h3]
        simp }
  refine ⟨L, @LieAlgebra.mk K V _ L instM ?_, rfl, fun x y => rfl, fun a x => rfl⟩
  intro t x y
  show p x (t • y) - p (t • y) x = t • (p x y - p y x)
  simp [smul_sub]
