import Mathlib

/-!
# Crossed modules quasi-isomorphic to a quasi-abelian crossed module (MathOverflow #106436)

Assume that a crossed module `∂ : F → G` can be related by a chain of quasi-isomorphisms to a
quasi-abelian crossed module (one whose center `∂_Z ↪ ∂` is a quasi-isomorphism).
Then `π₁(∂) := coker ∂` is abelian and acts trivially on `π₂(∂) := ker ∂`.
-/

namespace OMA.S_mo_106436

/-- A crossed module `bd : F →* G` with a `G`-action on `F` by group automorphisms. -/
structure CrossedModule where
  F : Type
  G : Type
  instF : Group F
  instG : Group G
  bd : F →* G
  act : G →* MulAut F
  equivariance : ∀ g f, bd (act g f) = g * bd f * g⁻¹
  peiffer : ∀ f₁ f₂, act (bd f₁) f₂ = f₁ * f₂ * f₁⁻¹

instance (M : CrossedModule) : Group M.F := M.instF
instance (M : CrossedModule) : Group M.G := M.instG

instance (M : CrossedModule) : M.bd.range.Normal where
  conj_mem _ := by rintro ⟨x, hx⟩ g; rw [← hx]; exact ⟨M.act g x, M.equivariance g x⟩

/-- `π₁(M) := coker(bd) = G ⧸ range(bd)`. -/
abbrev CrossedModule.pi1 (M : CrossedModule) : Type := M.G ⧸ M.bd.range

/-- `π₂(M) := ker(bd)`. -/
abbrev CrossedModule.pi2 (M : CrossedModule) : Type := M.bd.ker

/-- Action of `G` on `π₂(M)` restricted from `M.act`. -/
def CrossedModule.kerAct (M : CrossedModule) : M.G →* MulAut M.pi2 where
  toFun g :=
    { toFun := fun x => ⟨M.act g x.1, by
        have hx : M.bd x.1 = 1 := x.2
        rw [MonoidHom.mem_ker, M.equivariance, hx]; group⟩
      invFun := fun x => ⟨M.act g⁻¹ x.1, by
        have hx : M.bd x.1 = 1 := x.2
        rw [MonoidHom.mem_ker, M.equivariance, hx]; group⟩
      left_inv := fun x => by
        ext; change (M.act g⁻¹ * M.act g) x.1 = x.1; rw [← map_mul]; simp
      right_inv := fun x => by
        ext; change (M.act g * M.act g⁻¹) x.1 = x.1; rw [← map_mul]; simp
      map_mul' := fun _ _ => by ext; simp }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Induced action of `π₁(M)` on `π₂(M)`. -/
def CrossedModule.pi1Act (M : CrossedModule) : M.pi1 →* MulAut M.pi2 :=
  QuotientGroup.lift M.bd.range M.kerAct (by
    rintro _ ⟨y, hy⟩; rw [← hy]; ext x
    have hx : M.bd x.1 = 1 := x.2
    have h1 : x.1 * y * x.1⁻¹ = y := by simpa [hx] using (M.peiffer x.1 y).symm
    have h2 : y * x.1 = x.1 * y := (mul_inv_eq_iff_eq_mul.mp h1).symm
    change M.act (M.bd y) x.1 = x.1
    rw [M.peiffer, h2]; group)

/-- A morphism of crossed modules. -/
structure Hom (M N : CrossedModule) where
  f : M.F →* N.F
  g : M.G →* N.G
  comm : ∀ x, g (M.bd x) = N.bd (f x)
  act_comm : ∀ a x, f (M.act a x) = N.act (g a) (f x)

def Hom.pi2Map {M N : CrossedModule} (φ : Hom M N) : M.pi2 →* N.pi2 where
  toFun x := ⟨φ.f x.1, by simp [MonoidHom.mem_ker, ← φ.comm, MonoidHom.mem_ker.mp x.2]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

def Hom.pi1Map {M N : CrossedModule} (φ : Hom M N) : M.pi1 →* N.pi1 :=
  QuotientGroup.map M.bd.range N.bd.range φ.g (by
    rintro _ ⟨x, hx⟩; rw [← hx]; exact ⟨φ.f x, (φ.comm x).symm⟩)

/-- A morphism is a quasi-isomorphism if it induces bijections on `π₂` and `π₁`. -/
def IsQuasiIso {M N : CrossedModule} (φ : Hom M N) : Prop :=
  Function.Bijective φ.pi2Map ∧ Function.Bijective φ.pi1Map

/-- The `G`-fixed subgroup `F^G` of `M.F`. -/
def CrossedModule.fixedF (M : CrossedModule) : Subgroup M.F where
  carrier := {x | ∀ g, M.act g x = x}
  mul_mem' hx hy g := by simp [hx g, hy g]
  one_mem' _ := map_one _
  inv_mem' hx g := by simp [hx g]

/-- The subgroup `Z(G) ∩ C_G(F)` of `M.G`. -/
def CrossedModule.centerG (M : CrossedModule) : Subgroup M.G where
  carrier := {g | g ∈ Subgroup.center M.G ∧ ∀ x, M.act g x = x}
  mul_mem' ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, fun x => by simp [ha.2, hb.2]⟩
  one_mem' := ⟨Subgroup.one_mem _, fun _ => by simp⟩
  inv_mem' {a} ha := ⟨Subgroup.inv_mem _ ha.1, fun x => by
    have h := ha.2 (M.act a⁻¹ x)
    have h1 : (M.act a * M.act a⁻¹) x = x := by rw [← map_mul]; simp
    exact (h1.symm.trans h).symm⟩

/-- The center crossed module `∂_Z : F^G → Z(G) ∩ C_G(F)`. -/
def CrossedModule.center (M : CrossedModule) : CrossedModule where
  F := M.fixedF
  G := M.centerG
  instF := inferInstance
  instG := inferInstance
  bd :=
    { toFun := fun x => ⟨M.bd x.1,
        Subgroup.mem_center_iff.mpr fun g => by
          have h : g * M.bd x.1 * g⁻¹ = M.bd x.1 := by rw [← M.equivariance, x.2 g]
          exact mul_inv_eq_iff_eq_mul.mp h,
        fun y => by
          have h1 : y * x.1 * y⁻¹ = x.1 := by simpa [M.peiffer] using x.2 (M.bd y)
          have h2 : x.1 * y = y * x.1 := (mul_inv_eq_iff_eq_mul.mp h1).symm
          rw [M.peiffer, h2]; group⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp }
  act := 1
  equivariance := fun g x => by
    have hg := Subgroup.mem_center_iff.mp g.2.1 (M.bd x.1)
    ext; change M.bd x.1 = g.1 * M.bd x.1 * g.1⁻¹
    rw [← hg]; group
  peiffer := fun x₁ x₂ => by
    have h1 : x₂.1 * x₁.1 * x₂.1⁻¹ = x₁.1 := by simpa [M.peiffer] using x₁.2 (M.bd x₂.1)
    have h2 : x₁.1 * x₂.1 = x₂.1 * x₁.1 := (mul_inv_eq_iff_eq_mul.mp h1).symm
    ext; change x₂.1 = x₁.1 * x₂.1 * x₁.1⁻¹
    rw [h2]; group

/-- The canonical inclusion `∂_Z ↪ ∂`. -/
def CrossedModule.centerIncl (M : CrossedModule) : Hom M.center M where
  f := M.fixedF.subtype
  g := M.centerG.subtype
  comm _ := Eq.refl _
  act_comm a x := (a.2.2 x.1).symm

/-- A crossed module is quasi-abelian if `∂_Z ↪ ∂` is a quasi-isomorphism. -/
def IsQuasiAbelian (M : CrossedModule) : Prop :=
  IsQuasiIso M.centerIncl

/-- Existence of a quasi-isomorphism `M → N`. -/
def QuasiIso (M N : CrossedModule) : Prop :=
  ∃ φ : Hom M N, IsQuasiIso φ

/-- If `M` is related by a chain of quasi-isomorphisms to a quasi-abelian crossed module `Q`,
then `π₁(M)` is abelian and acts trivially on `π₂(M)`. -/
theorem main :
    ∀ M Q : CrossedModule,
      Relation.EqvGen QuasiIso M Q →
      IsQuasiAbelian Q →
      (∀ a b : M.pi1, a * b = b * a) ∧ (∀ (q : M.pi1) (x : M.pi2), M.pi1Act q x = x) := by
  sorry

end OMA.S_mo_106436
