import OMAStatements.S_arxiv_1801_06334
import Mathlib

theorem pl_main : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : V →ₗ[K] V →ₗ[K] V)
    (preLie : ∀ x y z, p x (p y z) - p (p x y) z = p y (p x z) - p (p y x) z),
    ∃ (L : LieRing V) (M : @LieAlgebra K V _ L),
      L.toAddCommGroup = ‹AddCommGroup V› ∧
      (∀ x y, @Bracket.bracket V V L.toBracket x y = p x y - p y x) ∧
      (∀ (a : K) (x : V), @SMul.smul K V M.toModule.toSMul a x = a • x) := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (inferInstance : AddCommGroup V) with
      bracket := fun x y => p x y - p y x
      add_lie := fun x y z => by simp only [map_add, LinearMap.add_apply]; abel
      lie_add := fun x y z => by simp only [map_add, LinearMap.add_apply]; abel
      lie_self := fun x => sub_self _
      leibniz_lie := fun x y z => by
        simp only [map_sub, LinearMap.sub_apply]
        have h1 := preLie x y z
        have h2 := preLie y z x
        have h3 := preLie z x y
        have h4 := preLie y x z
        have h5 := preLie z y x
        have h6 := preLie x z y
        linear_combination (norm := abel) h1 + h2 + h3 } 
  let M : @LieAlgebra K V _ L :=
    { (inferInstance : Module K V) with
      lie_smul := fun a x y => by
        show p x (a • y) - p (a • y) x = a • (p x y - p y x)
        simp [smul_sub] }
  exact ⟨L, M, rfl, fun x y => rfl, fun a x => rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  exact pl_main
