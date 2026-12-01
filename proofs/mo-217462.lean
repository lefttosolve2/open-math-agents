import OMAStatements.S_mo_217462

/-!
If `Aut(H) ≃ ℤ`, then `H / Z(H)` embeds in the cyclic group `ℤ`, so `H` is abelian.
Inversion is an automorphism of order at most two, and `ℤ` is torsion free, so
inversion is trivial and `H` is a vector space over `ZMod 2`. A swap of two
basis vectors would be a nontrivial involution, so a basis has at most one
vector; then `H` has at most two elements and only the trivial automorphism,
but `ℤ` is not trivial.
-/

namespace MO217462Proof

theorem no_aut (H : Type) [Group H] (e : MulAut H ≃* Multiplicative ℤ) : False := by
  classical
  have tf : ∀ τ : MulAut H, τ * τ = 1 → τ = 1 := by
    intro τ hτ
    have h1 : e τ * e τ = 1 := by rw [← map_mul, hτ, map_one]
    have h2 : Multiplicative.toAdd (e τ) + Multiplicative.toAdd (e τ) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      simpa [toAdd_mul] using this
    have h3 : Multiplicative.toAdd (e τ) = 0 := by omega
    have h4 : e τ = 1 := by
      rw [← ofAdd_toAdd (e τ), h3]
      rfl
    exact e.injective (h4.trans (map_one e).symm)
  let f : H →* Multiplicative ℤ := e.toMonoidHom.comp MulAut.conj
  have hker : f.ker ≤ Subgroup.center H := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hc : MulAut.conj x = 1 := e.injective (by simpa [f] using hx)
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg (fun σ : MulAut H => σ g) hc
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc g * x = x * g * x⁻¹ * x := by rw [this]
      _ = x * g := by group
  letI hcomm : CommGroup H := commGroupOfCyclicCenterQuotient f hker
  let ι : MulAut H :=
    { toFun := fun h => h⁻¹
      invFun := fun h => h⁻¹
      left_inv := fun h => inv_inv h
      right_inv := fun h => inv_inv h
      map_mul' := fun a c => by rw [mul_inv_rev, mul_comm] }
  have hinv : ∀ h : H, h⁻¹ = h := by
    have hι : ι = 1 := tf ι (by ext h; simp [ι])
    intro h
    have := congrArg (fun σ : MulAut H => σ h) hι
    simpa [ι] using this
  have hsq : ∀ h : H, h * h = 1 := by
    intro h
    calc h * h = h⁻¹ * h := by rw [hinv h]
      _ = 1 := inv_mul_cancel h
  letI : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule (n := 2) (fun v => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (hsq (Additive.toMul v)))
  let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive H)
  let φ : MulAut H := e.symm (Multiplicative.ofAdd 1)
  have hφ : φ ≠ 1 := by
    intro h
    have := congrArg e h
    simp only [φ, MulEquiv.apply_symm_apply, map_one] at this
    exact absurd (congrArg Multiplicative.toAdd this) (by simp)
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hφ (MulEquiv.ext hcon)
  by_cases hι : ∃ i j : Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive H), i ≠ j
  · obtain ⟨i, j, hij⟩ := hι
    let s := b.equiv b (Equiv.swap i j)
    have hs : ∀ v, s (s v) = v := by
      have hcomp : s.toLinearMap ∘ₗ s.toLinearMap = LinearMap.id :=
        b.ext (fun k => by simp [s, Module.Basis.equiv_apply])
      intro v
      exact congrArg (fun F : Additive H →ₗ[ZMod 2] Additive H => F v) hcomp
    let σ : MulAut H :=
      { toFun := fun h => Additive.toMul (s (Additive.ofMul h))
        invFun := fun h => Additive.toMul (s (Additive.ofMul h))
        left_inv := fun h => by simp [hs]
        right_inv := fun h => by simp [hs]
        map_mul' := fun a c => by simp [ofMul_mul, map_add, toMul_add] }
    have hσ : σ = 1 := tf σ (by ext h; simp [σ, hs])
    have hbi : s (b i) = b j := by simp [s, Module.Basis.equiv_apply]
    have := congrArg (fun τ : MulAut H => τ (Additive.toMul (b i))) hσ
    simp only [σ, MulEquiv.coe_mk, Equiv.coe_fn_mk, ofMul_toMul, hbi, MulAut.one_apply] at this
    exact hij (b.injective (congrArg Additive.ofMul this).symm)
  · push_neg at hι
    have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have nz : ∀ v : Additive H, v ≠ 0 → ∃ i, b.repr v i ≠ 0 := by
      intro v hv
      by_contra hc
      push_neg at hc
      apply hv
      apply b.repr.injective
      ext k
      simp [hc k]
    have key : ∀ v w : Additive H, v ≠ 0 → w ≠ 0 → v = w := by
      intro v w hv hw
      obtain ⟨i, hi⟩ := nz v hv
      obtain ⟨k, hk⟩ := nz w hw
      apply b.repr.injective
      ext m
      rw [hι m i, two _ hi, hι i k, two _ hk]
    have hx1 : Additive.ofMul x ≠ 0 := by
      intro h
      apply hx
      have hx' : x = 1 := h
      rw [hx', map_one]
    have hx2 : Additive.ofMul (φ x) ≠ 0 := by
      intro h
      apply hx1
      have hx' : φ x = 1 := h
      have : x = 1 := (map_eq_one_iff φ φ.injective).mp hx'
      rw [this]
      rfl
    exact hx (congrArg Additive.toMul (key _ _ hx2 hx1))

end MO217462Proof

theorem OMA.solution : type_of% @OMA.S_mo_217462.main := by
  refine ⟨Multiplicative ℤ, inferInstance, fun H _ => ⟨fun e => MO217462Proof.no_aut H e⟩⟩
