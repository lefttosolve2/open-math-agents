import OMAStatements.S_mo_511022

/-!
# Disproof of the stated lift for mo-511022

Take `B = ℤ[i]` (`GaussianInt`) and `A = ℤ × ℤ`. As abelian groups both are `ℤ²`, so
`φ : B ≃ ℤ × ℤ`, `z ↦ (re z, im z)` gives the natural isomorphism `e X = φ ⊗ id_X`, which
commutes with `id ⊗ f` for every additive map `f`. Hence the hypothesis holds.

Suppose `G : Mod A ⥤ Mod B` comes with `η : G ⋙ forget ≅ forget`. Put `M = A` (regular
module), `g = η_M`, and let `T x = g (i • g⁻¹ x)` on `A`. Naturality of `η` against the
`A`-linear maps `x ↦ a * x`, and `B`-linearity of `G.map`, give `T (a * x) = a * T x`, so
`T a = a * c` with `c = T 1`. Also `T (T 1) = g (i • i • g⁻¹ 1) = -1`. Hence `c * c = -1` in
`ℤ × ℤ`, so `c.1 ^ 2 = -1` in `ℤ`, which is impossible.
-/

namespace OMA.mo511022

/-- `ℤ[i] ≃ ℤ × ℤ` as abelian groups. -/
def gaussEquiv : GaussianInt ≃+ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl
  map_add' x y := by cases x; cases y; rfl

end OMA.mo511022

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511022.main) := by
  intro h
  let φ : GaussianInt ≃ₗ[ℤ] ℤ × ℤ := OMA.mo511022.gaussEquiv.toIntLinearEquiv
  obtain ⟨G, ⟨η⟩⟩ := h (ℤ × ℤ) GaussianInt ⟨fun X _ => LinearEquiv.rTensor X φ, by
    intro X Y _ _ f t
    change (LinearMap.rTensor Y φ.toLinearMap) (LinearMap.lTensor GaussianInt f t) =
      LinearMap.lTensor (ℤ × ℤ) f (LinearMap.rTensor X φ.toLinearMap t)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]⟩
  let M : ModuleCat (ℤ × ℤ) := ModuleCat.of (ℤ × ℤ) (ℤ × ℤ)
  let N := G.obj M
  let g : N → ℤ × ℤ := fun y => (η.hom.app M).hom y
  let gi : ℤ × ℤ → N := fun x => (η.inv.app M).hom x
  have hgi : ∀ x, g (gi x) = x := fun x => by
    have := congrArg (fun k => k.hom x) (η.inv_hom_id_app M)
    exact this
  have hig : ∀ y, gi (g y) = y := fun y => by
    have := congrArg (fun k => k.hom y) (η.hom_inv_id_app M)
    exact this
  have nat : ∀ (f : M ⟶ M) (y : N), g ((G.map f).hom y) = f.hom (g y) := fun f y => by
    have := congrArg (fun k => k.hom y) (η.hom.naturality f)
    exact this
  have natinv : ∀ (f : M ⟶ M) (x : ℤ × ℤ), gi (f.hom x) = (G.map f).hom (gi x) := fun f x => by
    have := congrArg (fun k => k.hom x) (η.inv.naturality f)
    exact this
  have gneg : ∀ y : N, g (-y) = -g y := fun y => map_neg (η.hom.app M).hom y
  let i : GaussianInt := ⟨0, 1⟩
  have hii : ∀ y : N, i • i • y = -y := fun y => by
    rw [smul_smul]
    have : i * i = -1 := by ext <;> rfl
    rw [this, neg_one_smul]
  let rmul : (ℤ × ℤ) → (M ⟶ M) := fun a => ModuleCat.ofHom (a • LinearMap.id)
  have key : ∀ a x : ℤ × ℤ, g (i • gi (a * x)) = a * g (i • gi x) := fun a x => by
    have h1 : gi (a * x) = (G.map (rmul a)).hom (gi x) := natinv (rmul a) x
    rw [h1, ← map_smul, nat]
    rfl
  let c := g (i • gi 1)
  have h2 : g (i • gi c) = c * c := by
    have := key c 1
    rw [mul_one] at this
    exact this
  have h3 : g (i • gi c) = -1 := by
    change g (i • gi (g (i • gi 1))) = -1
    rw [hig, hii, gneg, hgi]
  have h4 : c * c = -1 := h2.symm.trans h3
  have h5 : c.1 * c.1 = -1 := congrArg Prod.fst h4
  nlinarith [mul_self_nonneg c.1]
