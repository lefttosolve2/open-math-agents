import OMAStatements.S_mo_80134
import Mathlib

theorem OMA.mo80134_two {G : Type} [Group G] (hsq : ∀ x : G, x * x = 1)
    (a b : G) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    ∃ φ : G ≃* G, φ ≠ MulEquiv.refl G := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x => (eq_inv_of_mul_eq_one_left (hsq x)).symm
  have hc : ∀ x y : G, x * y = y * x := by
    intro x y
    rw [← hinv (x * y), mul_inv_rev, hinv, hinv]
  let CG : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (by
    intro x
    rw [two_nsmul]
    exact hsq (Additive.toMul x))
  set A : Additive G := Additive.ofMul a
  set B : Additive G := Additive.ofMul b
  have hA0 : A ≠ 0 := ha
  have hB0 : B ≠ 0 := hb
  have hAB : A ≠ B := hab
  have hnot : A ∉ Submodule.span (ZMod 2) {B} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hcB⟩
    fin_cases c
    · exact hA0 (by rw [← hcB]; exact zero_smul _ _)
    · exact hAB (by rw [← hcB]; exact one_smul _ _)
  obtain ⟨f, hfA, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hfB' : f B = 0 := by
    have : f B ∈ (Submodule.span (ZMod 2) {B}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self B)
    rw [hfB] at this
    simpa using this
  have hfA' : f A = 1 := by
    generalize f A = t at hfA
    fin_cases t
    · exact absurd rfl hfA
    · rfl
  let L : Additive G →ₗ[ZMod 2] Additive G := LinearMap.id + LinearMap.smulRight f B
  have hL : ∀ x, L x = x + f x • B := fun x => rfl
  have hinvol : Function.Involutive L := by
    intro x
    rw [hL, hL, map_add, map_smul, hfB', smul_zero, add_zero, add_assoc, ← add_smul]
    have : f x + f x = 0 := by
      generalize f x = t
      fin_cases t <;> rfl
    rw [this, zero_smul, add_zero]
  let T := LinearEquiv.ofInvolutive L hinvol
  let φ : G ≃* G :=
    { toFun := fun x => Additive.toMul (T (Additive.ofMul x))
      invFun := fun x => Additive.toMul (T.symm (Additive.ofMul x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by
        change Additive.toMul (T (Additive.ofMul x + Additive.ofMul y)) = _
        rw [map_add]
        rfl }
  refine ⟨φ, ?_⟩
  intro h
  have := congrArg (fun φ : G ≃* G => φ a) h
  simp only [MulEquiv.refl_apply] at this
  have h2 : T A = A := this
  have h3 : T A = A + B := by
    change L A = A + B
    rw [hL, hfA', one_smul]
  rw [h3] at h2
  exact hB0 (by simpa using h2)

theorem OMA.solution : type_of% @OMA.S_mo_80134.main := by
  intro G _ ⟨x, y, z, hxy, hxz, hyz⟩
  by_cases hcomm : ∀ g h : G, g * h = h * g
  · by_cases hsq : ∀ g : G, g * g = 1
    · -- pick two distinct non-identity elements
      by_cases hx1 : x = 1
      · subst hx1
        exact OMA.mo80134_two hsq y z (Ne.symm hxy) (Ne.symm hxz) hyz
      · by_cases hy1 : y = 1
        · subst hy1
          exact OMA.mo80134_two hsq x z hx1 (Ne.symm hyz) hxz
        · exact OMA.mo80134_two hsq x y hx1 hy1 hxy
    · push Not at hsq
      obtain ⟨g, hg⟩ := hsq
      refine ⟨{ toFun := fun t => t⁻¹
                invFun := fun t => t⁻¹
                left_inv := fun t => inv_inv t
                right_inv := fun t => inv_inv t
                map_mul' := fun s t => by rw [mul_inv_rev, hcomm] }, ?_⟩
      intro h
      have := congrArg (fun φ : G ≃* G => φ g) h
      simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.refl_apply] at this
      apply hg
      calc g * g = g * g⁻¹ := by rw [this]
        _ = 1 := mul_inv_cancel g
  · push Not at hcomm
    obtain ⟨g, h, hgh⟩ := hcomm
    refine ⟨MulAut.conj g, ?_⟩
    intro hc
    have := congrArg (fun φ : G ≃* G => φ h) hc
    simp only [MulAut.conj_apply, MulEquiv.refl_apply] at this
    apply hgh
    calc g * h = g * h * g⁻¹ * g := by group
      _ = h * g := by rw [this]

