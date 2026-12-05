import OMAStatements.S_mo_72928
import Mathlib

/-!
The additive map L : Z[G] -> Gab with L (n g) = n [g] satisfies
L (a b) = aug a L b + aug b L a, so it kills I * I and induces phi : I / I^2 -> Gab.
Conversely g |-> class of (g - 1) is a homomorphism to I / I^2 (since
gh - 1 = (g - 1) + (h - 1) + (g - 1)(h - 1)), which factors through the abelianization: psi.
Both composites are the identity: on generators for phi (psi ...), and for psi (phi ...) through
the linear map U x = x - aug x * 1 (which is the identity on I) with psi (L x) = class of U x.
-/

open OMA.S_mo_72928 in
theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  have hmem : ∀ x : MonoidAlgebra ℤ G, x ∈ AugIdeal G ↔ augmentation G x = 0 :=
    fun _ => LinearMap.mem_ker
  have haug : ∀ (g : G) (n : ℤ), augmentation G (MonoidAlgebra.single g n) = n := by
    intro g n
    show MonoidAlgebra.lift ℤ ℤ G 1 (MonoidAlgebra.single g n) = n
    rw [MonoidAlgebra.lift_single]
    simp
  obtain ⟨L, hL⟩ : ∃ L : MonoidAlgebra ℤ G →ₗ[ℤ] Additive (Abelianization G),
      ∀ (g : G) (n : ℤ), L (MonoidAlgebra.single g n) = n • Additive.ofMul (Abelianization.of g) :=
    ⟨(Finsupp.linearCombination ℤ (fun g : G => Additive.ofMul (Abelianization.of g))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap, fun g n => by simp⟩
  have hprod : ∀ a b : MonoidAlgebra ℤ G,
      L (a * b) = augmentation G a • L b + augmentation G b • L a := by
    intro a b
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [add_mul, map_add, add_smul, smul_add, hx, hy]
      abel
    | single g m =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [mul_add, map_add, add_smul, smul_add, hx, hy]
        abel
      | single h n =>
        simp only [MonoidAlgebra.single_mul_single, hL, haug, map_mul, ofMul_mul]
        module
  have hdc : ∀ g : G, ((OMA.S_mo_72928.delta G g : AugIdeal G) : MonoidAlgebra ℤ G) =
      MonoidAlgebra.single g 1 - 1 := fun _ => rfl
  have hLd : ∀ g : G, L (OMA.S_mo_72928.delta G g : MonoidAlgebra ℤ G) =
      Additive.ofMul (Abelianization.of g) := by
    intro g
    rw [hdc, MonoidAlgebra.one_def, map_sub, hL, hL, map_one, ofMul_one, smul_zero, one_smul,
      sub_zero]
  have hspan : augSquare G ≤ LinearMap.ker (L ∘ₗ (AugIdeal G).subtype) := by
    unfold augSquare
    refine Submodule.span_le.mpr ?_
    rintro z ⟨a, b, hz⟩
    have ha : augmentation G (a : MonoidAlgebra ℤ G) = 0 := (hmem _).mp a.2
    have hb : augmentation G (b : MonoidAlgebra ℤ G) = 0 := (hmem _).mp b.2
    show L (z : MonoidAlgebra ℤ G) = 0
    rw [hz, hprod, ha, hb, zero_smul, zero_smul, add_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : (AugIdeal G ⧸ augSquare G) →ₗ[ℤ] Additive (Abelianization G),
      ∀ a : AugIdeal G, φ ((augSquare G).mkQ a) = L a :=
    ⟨(augSquare G).liftQ (L ∘ₗ (AugIdeal G).subtype) hspan, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Additive (Abelianization G) →+ (AugIdeal G ⧸ augSquare G),
      ∀ g : G, ψ (Additive.ofMul (Abelianization.of g)) =
        (augSquare G).mkQ (OMA.S_mo_72928.delta G g) := by
    have hd1 : OMA.S_mo_72928.delta G 1 = 0 := Subtype.ext (by
      show MonoidAlgebra.of ℤ G 1 - 1 = 0
      rw [map_one, sub_self])
    have h1 : (augSquare G).mkQ (OMA.S_mo_72928.delta G 1) = 0 := by rw [hd1, map_zero]
    have hmul : ∀ g h : G, (augSquare G).mkQ (OMA.S_mo_72928.delta G (g * h)) =
        (augSquare G).mkQ (OMA.S_mo_72928.delta G g) +
          (augSquare G).mkQ (OMA.S_mo_72928.delta G h) := by
      intro g h
      have hw : ((OMA.S_mo_72928.delta G g : MonoidAlgebra ℤ G) *
          (OMA.S_mo_72928.delta G h : MonoidAlgebra ℤ G)) ∈ AugIdeal G := by
        rw [hmem, map_mul, (hmem _).mp (OMA.S_mo_72928.delta G g).2, zero_mul]
      have hwsq : (⟨_, hw⟩ : AugIdeal G) ∈ augSquare G :=
        Submodule.subset_span ⟨OMA.S_mo_72928.delta G g, OMA.S_mo_72928.delta G h, rfl⟩
      have hz : (augSquare G).mkQ ⟨_, hw⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero (p := augSquare G)).mpr hwsq
      have he : OMA.S_mo_72928.delta G (g * h) =
          OMA.S_mo_72928.delta G g + OMA.S_mo_72928.delta G h + ⟨_, hw⟩ := by
        apply Subtype.ext
        show MonoidAlgebra.of ℤ G (g * h) - 1 = (MonoidAlgebra.of ℤ G g - 1) +
          (MonoidAlgebra.of ℤ G h - 1) + (MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G h - 1)
        rw [map_mul]
        noncomm_ring
      rw [he, map_add, map_add, hz, add_zero]
    let Ψ₀ : G →* Multiplicative (AugIdeal G ⧸ augSquare G) :=
      { toFun := fun g => Multiplicative.ofAdd ((augSquare G).mkQ (OMA.S_mo_72928.delta G g))
        map_one' := (congrArg Multiplicative.ofAdd h1).trans ofAdd_zero
        map_mul' := fun g h => (congrArg Multiplicative.ofAdd (hmul g h)).trans (ofAdd_add _ _) }
    exact ⟨MonoidHom.toAdditiveLeft (Abelianization.lift Ψ₀), fun _ => rfl⟩
  have hUmem : ∀ x : MonoidAlgebra ℤ G,
      (LinearMap.id - (augmentation G).toLinearMap.smulRight (1 : MonoidAlgebra ℤ G) :
        MonoidAlgebra ℤ G →ₗ[ℤ] MonoidAlgebra ℤ G) x ∈
        AugIdeal G := by
    intro x
    show x - augmentation G x • (1 : MonoidAlgebra ℤ G) ∈ AugIdeal G
    rw [hmem, map_sub, map_zsmul, map_one, smul_eq_mul, mul_one, sub_self]
  obtain ⟨U, hU1, hU2⟩ : ∃ U : MonoidAlgebra ℤ G →ₗ[ℤ] AugIdeal G,
      (∀ a : AugIdeal G, U a = a) ∧
        ∀ (g : G) (n : ℤ), U (MonoidAlgebra.single g n) = n • OMA.S_mo_72928.delta G g := by
    refine ⟨LinearMap.codRestrict (AugIdeal G) _ hUmem, ?_, ?_⟩
    · intro a
      apply Subtype.ext
      show (a : MonoidAlgebra ℤ G) - augmentation G a • (1 : MonoidAlgebra ℤ G) = a
      rw [(hmem _).mp a.2, zero_smul, sub_zero]
    · intro g n
      apply Subtype.ext
      show MonoidAlgebra.single g n - augmentation G (MonoidAlgebra.single g n) •
        (1 : MonoidAlgebra ℤ G) = ((n • OMA.S_mo_72928.delta G g : AugIdeal G) : MonoidAlgebra ℤ G)
      rw [haug, Submodule.coe_smul, hdc, smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hU : ∀ x : MonoidAlgebra ℤ G, ψ (L x) = (augSquare G).mkQ (U x) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g n => rw [hL, hU2, map_zsmul, map_zsmul, hψ]
  have hleft : ∀ z, ψ (φ z) = z := by
    intro z
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (p := augSquare G) z
    rw [hφ, hU, hU1]
  have hright : ∀ y, φ (ψ y) = y := by
    intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    have hy : y = Additive.ofMul (Abelianization.of g) := congrArg Additive.ofMul hg.symm
    rw [hy, hψ, hφ, hLd]
  exact ⟨AddEquiv.mk (Equiv.mk (⇑φ) ψ hleft hright) (fun x y => map_add φ x y),
    fun g => (hφ _).trans (hLd g)⟩
