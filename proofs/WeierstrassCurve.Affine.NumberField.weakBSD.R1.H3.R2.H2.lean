import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2
import Mathlib

/-!
Finiteness of `Sha(E/K)[2]` for all elliptic curves over any number field `K`.

Self-contained 2-descent proof over the 2-torsion splitting field `L = K(e₁, e₂, e₃)`:
1. Admissible `VariableChange` invariance of `Sha[2]` and short `𝓞 K`-integral models.
2. Short Weierstrass 2-descent algebra (`surj_two`, `chi1`, `r1_identities`) over any `CharZero` field.
3. Continuous 1-cocycles via `homologyIsCokernel` and quadratic Kummer theory.
4. Local completions, Galois lifts, and even valuations outside bad primes.
5. Finiteness of `L(S, 2)` via Dirichlet units and class group finiteness.
-/

namespace OMA_Sha2

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open Field.absoluteGaloisGroup (mul_toAlgHom)
open FractionalIdeal (spanSingleton spanSingleton_inv spanSingleton_pow spanSingleton_mul_spanSingleton
  spanSingleton_ne_zero_iff mem_spanSingleton_self coeIdeal_ne_zero canonicalEquiv canonicalEquiv_spanSingleton mem_one_iff)
open HeightOneSpectrum (valuation_of_algebraMap valuedAdicCompletion_eq_valuation' valuation_lt_one_iff_dvd)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen adjoin_le_iff le_normalClosure
  finiteDimensional_adjoin fixingSubgroupEquiv normalClosure fixedField mem_bot)
open IsScalarTower (algebraMap_apply)
open QuotientGroup (mk_surjective map_mk mk_mul)
open Units (val_inv_eq_inv_val val_mul val_pow_eq_pow_val)
open scoped Classical Pointwise nonZeroDivisors

abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev Gal (F : Type) [Field F] := Field.absoluteGaloisGroup F
noncomputable abbrev gMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f
abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev FId (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

/- Section 1: `VariableChange` invariance of `Sha[2]` and short integral models -/

section VariableChange

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_eq_iff (W : Affine F) (C : VariableChange F) (x y : F) :
    W.Equation (tx C x) (ty C x y) ↔ (C • W).Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  have hrel : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_ns_iff (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular]; exact vc_eq_iff W C x y

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_slope (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    subst hy12
    have hden : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    set D := 2 * (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * (W.a₁ + 2 * C.s) * x₁ + (W.a₃ + C.r * W.a₁ + 2 * C.t)
    have h2 : y₁ - (C • W).negY x₁ y₁ = D / (C.u : F) ^ 3 := by
      simp only [D, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have hd : D ≠ 0 := fun h0 => hden (by rw [h2, h0, zero_div])
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := fun heq => hden <| by
      rw [vc_negY] at heq
      exact (mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) = 0 by
        simp only [ty] at heq; linear_combination heq)).resolve_left (pow_ne_zero 3 hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, vc_negY, h2]
    have h1 : ty C x₁ y₁ - ty C x₁ ((C • W).negY x₁ y₁) = D := by
      simp only [D, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have h3 : 3 * tx C x₁ ^ 2 + 2 * W.a₂ * tx C x₁ + W.a₄ - W.a₁ * ty C x₁ y₁ =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) + C.s * D := by
      simp only [D, tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1, h3]; field_simp [hu, hd]
  · have hx' : tx C x₁ ≠ tx C x₂ := fun heq => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at heq; linear_combination heq)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcPointHom (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (tx C x) (ty C x y) ((vc_ns_iff W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            subst hx'; rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by
                simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

noncomputable def vcPointMap (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂) :
    W₂.Point →+ W₁.Point := hW ▸ vcPointHom W₁ C

lemma vcPointMap_some (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    vcPointMap W₁ W₂ C hW (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns_iff W₁ C x y).mpr (hW ▸ h)) := by
  subst hW; rfl

noncomputable def vcTopRepHom {K : Type} [Field K] (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange K) (hC : C • E₁ = E₂) :
    E₂.galoisRepresentation ⟶ E₁.galoisRepresentation := by
  have : (E₁⁄(AlgebraicClosure K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  let CK := C.baseChange (AlgebraicClosure K)
  have hsmul : CK • (E₁⁄(AlgebraicClosure K)) = E₂⁄(AlgebraicClosure K) :=
    (WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure K)) hC)
  let A := E₂.galoisRepresentation; let B := E₁.galoisRepresentation
  let e0 := vcPointMap (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) CK hsmul
  let e : A →+ B := ⟨⟨e0, e0.map_zero⟩, e0.map_add⟩
  have : DiscreteTopology A := ⟨rfl⟩
  let fCLM : A →L[ℤ] B := ⟨e.toIntLinearMap, continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Gal K)) (X := A) (Y := B) ⟨fCLM, fun σ => ?_⟩
  ext P; cases P with
  | zero => change e0 (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (e0 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K := σ.toAlgHom
    change e0 (Point.map φ (.some x y h)) = Point.map φ (e0 (.some x y h))
    have h1 := vcPointMap_some (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) CK hsmul x y h
    dsimp only [e0]; rw [Point.map_some, vcPointMap_some, h1, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow, show φ (CK.u : AlgebraicClosure K) = (CK.u : AlgebraicClosure K) from φ.commutes (C.u : K),
      show φ CK.r = CK.r from φ.commutes C.r, show φ CK.s = CK.s from φ.commutes C.s,
      show φ CK.t = CK.t from φ.commutes C.t, and_self]

lemma vcTopRepHom_some {K : Type} [Field K] (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange K) (hC : C • E₁ = E₂)
    (x y : AlgebraicClosure K) (h : (E₂⁄(AlgebraicClosure K)).Nonsingular x y) :
    ∃ h', (vcTopRepHom E₁ E₂ C hC).hom (Point.some x y h : E₂.galoisRepresentation) =
      Point.some (tx (C.baseChange (AlgebraicClosure K)) x) (ty (C.baseChange (AlgebraicClosure K)) x y) h' := by
  have : (E₁⁄(AlgebraicClosure K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  exact ⟨_, vcPointMap_some (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) (C.baseChange (AlgebraicClosure K))
    ((WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure K)) hC)) x y h⟩

def resIdHom {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := TopRep.res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

lemma finite_sha2_of_vc {K : Type} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic] (C : VariableChange K)
    (h : Finite {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0}) :
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  have : (C • E).IsElliptic := inferInstance
  let f := vcTopRepHom (C • E) E C⁻¹ (inv_smul_smul C E)
  let g := vcTopRepHom E (C • E) C rfl
  have hgf : ∀ P : E.galoisRepresentation, g.hom (f.hom P) = P := fun P => by
    cases P with
    | zero => change g.hom (f.hom 0) = 0; simp
    | some x y h =>
      obtain ⟨h1, hh1⟩ := vcTopRepHom_some (C • E) E C⁻¹ (inv_smul_smul C E) x y h
      obtain ⟨h2, hh2⟩ := vcTopRepHom_some E (C • E) C rfl _ _ h1
      rw [hh1, hh2]; refine (Point.some.injEq _ _ _ _ _ _).mpr ?_
      let CK := C.baseChange (AlgebraicClosure K)
      have hinv : C⁻¹.baseChange (AlgebraicClosure K) = CK⁻¹ := (VariableChange.mapHom _).map_inv C
      change tx CK (tx (C⁻¹.baseChange (AlgebraicClosure K)) x) = x ∧
        ty CK (tx (C⁻¹.baseChange (AlgebraicClosure K)) x) (ty (C⁻¹.baseChange (AlgebraicClosure K)) x y) = y
      rw [hinv, VariableChange.inv_def]; simp only [tx, ty, val_inv_eq_inv_val]
      constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom f) 1
  let G1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom g) 1
  have hGF : CategoryStruct.comp F1 G1 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_id]; congr 1; ext P; exact hgf P
  have hsha : ∀ x : E.tateShafarevich, F1.hom x.1 ∈ (C • E).tateShafarevich := fun x => by
    have hnat : ∀ (L : Type) [Field L] [Algebra K L],
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom x.1 = 0 →
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom (F1.hom x.1) = 0 := fun L _ _ hx0 => by
      let φ := gMap (algebraMap K L)
      have hcomm : CategoryStruct.comp F1 (ContinuousCohomology.map φ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resIdHom ((resFunctor (φ : Gal L →* Gal K)).map f)) 1) := by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1
      have hc := congr_hom hcomm x.1; simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp x.2.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion K) ((mem_tateShafarevich _ _ _ _).mp x.2.2 v)⟩
  refine Finite.of_injective (fun x : {x : E.tateShafarevich // (2 : ℕ) • x = 0} =>
      (⟨⟨F1.hom x.1.1, hsha x.1⟩, Subtype.ext (by
        change (2 : ℕ) • F1.hom x.1.1 = 0
        rw [← map_nsmul, show (2 : ℕ) • x.1.1 = 0 from congrArg Subtype.val x.2, map_zero])⟩ :
      {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0})) fun x₁ x₂ h12 => Subtype.ext (Subtype.ext ?_)
  have h1 := congr_hom hGF x₁.1.1; have h2 := congr_hom hGF x₂.1.1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  exact h1.symm.trans ((congrArg G1.hom (congrArg (fun z => z.1.1) h12)).trans h2)

lemma exists_short_integral_model (K : Type) [Field K] [NumberField K] (E : Affine K) [E.IsElliptic] :
    ∃ (C : VariableChange K) (A B : 𝓞 K), 4 * (A : K) ^ 3 + 27 * (B : K) ^ 2 ≠ 0 ∧
      C • E = (⟨0, 0, 0, (A : K), (B : K)⟩ : Affine K) := by
  let C₁ : VariableChange K := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩; let E₁ := C₁ • E
  have h1a1 : E₁.a₁ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  have h1a3 : E₁.a₃ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  let C₂ : VariableChange K := ⟨1, -E₁.a₂ / 3, 0, 0⟩; let E₂ := C₂ • E₁
  have h2a1 : E₂.a₁ = 0 := by simp [E₂, C₂, variableChange_def, h1a1]
  have h2a2 : E₂.a₂ = 0 := by simp [E₂, C₂, variableChange_def, h1a1]; ring
  have h2a3 : E₂.a₃ = 0 := by simp [E₂, C₂, variableChange_def, h1a1, h1a3]
  obtain ⟨⟨n₄, d₄⟩, hn₄⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ E₂.a₄; dsimp only at hn₄
  obtain ⟨⟨n₆, d₆⟩, hn₆⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ E₂.a₆; dsimp only at hn₆
  have hm₄ : E₂.a₄ * ((d₄ : 𝓞 K) : K) = (n₄ : K) := by rw [← hn₄]; exact IsLocalization.mk'_spec K n₄ d₄
  have hm₆ : E₂.a₆ * ((d₆ : 𝓞 K) : K) = (n₆ : K) := by rw [← hn₆]; exact IsLocalization.mk'_spec K n₆ d₆
  let d : 𝓞 K := (d₄ : 𝓞 K) * (d₆ : 𝓞 K)
  have hd_ne : (d : K) ≠ 0 := fun h0 =>
    mul_ne_zero (nonZeroDivisors.ne_zero d₄.2) (nonZeroDivisors.ne_zero d₆.2)
      (IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm))
  let u : Kˣ := Units.mk0 (d : K)⁻¹ (inv_ne_zero hd_ne)
  let C₃ : VariableChange K := ⟨u, 0, 0, 0⟩
  let A : 𝓞 K := n₄ * (d₄ : 𝓞 K) ^ 3 * (d₆ : 𝓞 K) ^ 4
  let B : 𝓞 K := n₆ * (d₄ : 𝓞 K) ^ 6 * (d₆ : 𝓞 K) ^ 5
  have hA : (d : K) ^ 4 * E₂.a₄ = (A : K) := by
    simp only [d, A, map_mul, map_pow]; linear_combination ((d₄ : 𝓞 K) : K) ^ 3 * ((d₆ : 𝓞 K) : K) ^ 4 * hm₄
  have hB : (d : K) ^ 6 * E₂.a₆ = (B : K) := by
    simp only [d, B, map_mul, map_pow]; linear_combination ((d₄ : 𝓞 K) : K) ^ 6 * ((d₆ : 𝓞 K) : K) ^ 5 * hm₆
  let C := C₃ * C₂ * C₁
  have hCE : C • E = (⟨0, 0, 0, (A : K), (B : K)⟩ : Affine K) := by
    rw [show C • E = C₃ • E₂ by simp [C, E₂, E₁, mul_smul]]
    ext <;> simp [C₃, variableChange_def, h2a1, h2a2, h2a3, u, hA, hB]
  refine ⟨C, A, B, fun h0 => ?_, hCE⟩
  have hne : (C • E).Δ ≠ 0 := ((C • E).isElliptic_iff.mp inferInstance).ne_zero
  rw [hCE] at hne; apply hne
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; linear_combination -16 * h0

end VariableChange

/- Section 2: Short Weierstrass 2-descent algebra -/

section ShortWeierstrass

lemma exists_root_deg {E : Type*} [Field E] [IsAlgClosed E] {p : Polynomial E} {n : ℕ}
    (hp : p.natDegree = n) (hn : n ≠ 0 := by decide) : ∃ x, p.eval x = 0 :=
  IsAlgClosed.exists_root p <| by
    rw [degree_eq_natDegree (fun h => hn (by rw [h, natDegree_zero] at hp; exact hp.symm)), hp]; exact_mod_cast hn

variable (F : Type) [Field F] (A B : F)

abbrev curve : Affine F := ⟨0, 0, 0, A, B⟩
noncomputable abbrev toAC {F : Type} [Field F] (x : F) : AC F := algebraMap F (AC F) x

structure RootTriple where
  e₁ : AC F
  e₂ : AC F
  e₃ : AC F
  h12 : e₁ ≠ e₂
  h13 : e₁ ≠ e₃
  h23 : e₂ ≠ e₃
  hsum : e₁ + e₂ + e₃ = 0
  hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = toAC A
  hB : e₁ * e₂ * e₃ = -toAC B

lemma curve_bc : (curve F A B)⁄(AC F) = (⟨0, 0, 0, toAC A, toAC B⟩ : Affine (AC F)) := by
  ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma eq_short (x y : AC F) :
    ((curve F A B)⁄(AC F)).Equation x y ↔ y ^ 2 = x ^ 3 + toAC A * x + toAC B := by
  rw [equation_iff, curve_bc]; simp

lemma negY_short (x y : AC F) : ((curve F A B)⁄(AC F)).negY x y = -y := by rw [negY, curve_bc]; simp

lemma cubic_factored (R : RootTriple F A B) (x : AC F) :
    x ^ 3 + toAC A * x + toAC B = (x - R.e₁) * (x - R.e₂) * (x - R.e₃) := by
  linear_combination x ^ 2 * R.hsum - x * R.hA + R.hB

noncomputable def chi1 (e₁ : AC F) (T : ((curve F A B)⁄(AC F)).Point) : ℤˣ :=
  match T with | .zero => 1 | .some x _ _ => if x = e₁ then 1 else -1

noncomputable abbrev chi1K (e₁ : AC F) (T : ((curve F A B)⁄(AC F)).Point) : AC F := ((chi1 F A B e₁ T : ℤ) : AC F)

lemma chi1K_ne_zero (e₁ : AC F) (T : ((curve F A B)⁄(AC F)).Point) : chi1K F A B e₁ T ≠ 0 := by
  cases T with
  | zero => simp [chi1K, chi1]
  | some x _ _ => simp only [chi1K, chi1]; split_ifs <;> norm_num

variable [CharZero F]

lemma curve_Δ_ne (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : ((curve F A B)⁄(AC F)).Δ ≠ 0 := by
  rw [curve_bc]; simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  have hcast : toAC (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := fun h0 => hΔ ((algebraMap F (AC F)).injective (by simpa using h0))
  convert mul_ne_zero (by norm_num : (-16 : AC F) ≠ 0) hcast using 1
  simp only [toAC, map_add, map_mul, map_pow, map_ofNat]; ring

lemma ns_short (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (x y : AC F) :
    ((curve F A B)⁄(AC F)).Nonsingular x y ↔ y ^ 2 = x ^ 3 + toAC A * x + toAC B := by
  rw [← eq_short]; exact (equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne F A B hΔ)).symm

lemma exists_cubic_roots (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : Nonempty (RootTriple F A B) := by
  obtain ⟨e₁, he₁⟩ := exists_root_deg (p := X ^ 3 + C (toAC A) * X + C (toAC B)) (n := 3) (by compute_degree!)
  have hpe₁ : e₁ ^ 3 + toAC A * e₁ + toAC B = 0 := by simpa using he₁
  obtain ⟨e₂, he₂⟩ := exists_root_deg (p := X ^ 2 + C e₁ * X + C (e₁ ^ 2 + toAC A)) (n := 2) (by compute_degree!)
  have hqe₂ : e₂ ^ 2 + e₁ * e₂ + e₁ ^ 2 + toAC A = 0 := by
    have : e₂ ^ 2 + e₁ * e₂ + (e₁ ^ 2 + toAC A) = 0 := by simpa using he₂
    linear_combination this
  let e₃ : AC F := -(e₁ + e₂)
  have hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = toAC A := by dsimp [e₃]; linear_combination -hqe₂
  have hB : e₁ * e₂ * e₃ = -toAC B := by dsimp [e₃]; linear_combination hpe₁ - e₁ * hqe₂
  have hcast : 4 * toAC A ^ 3 + 27 * toAC B ^ 2 ≠ 0 := fun h0 => hΔ <|
    (algebraMap F (AC F)).injective (by simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h0)
  have hdisc : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -(4 * toAC A ^ 3 + 27 * toAC B ^ 2) := by
    rw [← hA, show toAC B = -(e₁ * e₂ * e₃) by linear_combination hB]; dsimp [e₃]; ring
  have hne : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hcast <| by
    rw [h0, zero_pow two_ne_zero] at hdisc; linear_combination hdisc
  exact ⟨⟨e₁, e₂, e₃, sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    sub_ne_zero.mp (right_ne_zero_of_mul hne), by ring, hA, hB⟩⟩

lemma surj_two (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Function.Surjective (fun P : ((curve F A B)⁄(AC F)).Point => (2 : ℕ) • P) := by
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, by change (2 : ℕ) • (0 : ((curve F A B)⁄(AC F)).Point) = 0; rw [two_nsmul, zero_add]⟩
  · let f : Polynomial (AC F) := X ^ 4 - C (4 * x₀) * X ^ 3 - C (2 * toAC A) * X ^ 2 -
      C (8 * toAC B + 4 * toAC A * x₀) * X + C (toAC A ^ 2 - 4 * toAC B * x₀)
    obtain ⟨x, hx⟩ := exists_root_deg (p := f) (n := 4) (by dsimp [f]; compute_degree!)
    have hfx : x ^ 4 - 4 * x₀ * x ^ 3 - 2 * toAC A * x ^ 2 -
        (8 * toAC B + 4 * toAC A * x₀) * x + (toAC A ^ 2 - 4 * toAC B * x₀) = 0 := by
      simpa [f] using hx
    obtain ⟨y, hy⟩ := exists_root_deg (p := X ^ 2 - C (x ^ 3 + toAC A * x + toAC B)) (n := 2) (by compute_degree!)
    have hy2 : y ^ 2 = x ^ 3 + toAC A * x + toAC B := by
      have : y ^ 2 - (x ^ 3 + toAC A * x + toAC B) = 0 := by simpa using hy
      linear_combination this
    have hns : ((curve F A B)⁄(AC F)).Nonsingular x y := (ns_short F A B hΔ x y).mpr hy2
    have hcast : 4 * toAC A ^ 3 + 27 * toAC B ^ 2 ≠ 0 := fun h0 => hΔ <|
      (algebraMap F (AC F)).injective (by simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h0)
    have hy0 : y ≠ 0 := fun h0 => hcast <| by
      have hx3 : x ^ 3 + toAC A * x + toAC B = 0 := by rw [← hy2, h0]; ring
      have h3x2 : 3 * x ^ 2 + toAC A = 0 := sq_eq_zero_iff.mp <| by
        linear_combination hfx + (8 * x + 4 * x₀) * hx3
      linear_combination (27 * toAC B - 27 * x ^ 3 - 27 * toAC A * x) * hx3 +
        (9 * x ^ 4 + 15 * toAC A * x ^ 2 + 4 * toAC A ^ 2) * h3x2
    have hy_ne : y ≠ ((curve F A B)⁄(AC F)).negY x y := fun e => hy0 <| by
      rw [negY_short] at e; exact (mul_eq_zero.mp (show (2 : AC F) * y = 0 by linear_combination e)).resolve_left (by norm_num)
    let P : ((curve F A B)⁄(AC F)).Point := .some x y hns
    have h2P : (2 : ℕ) • P = .some _ _ (nonsingular_add hns hns fun h => hy_ne h.2) := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
    have haddX : ((curve F A B)⁄(AC F)).addX x x (((curve F A B)⁄(AC F)).slope x x y y) = x₀ := by
      rw [addX, slope_of_Y_ne rfl hy_ne, negY_short, curve_bc]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
      rw [show y + y = 2 * y by ring]; field_simp [mul_ne_zero (by norm_num : (2 : AC F) ≠ 0) hy0]
      linear_combination hfx - (8 * x + 4 * x₀) * hy2
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := (2 : ℕ) • P) (Q := .some x₀ y₀ h₀) (by
        rw [h2P, Point.xRep_some, Point.xRep_some, haddX]) with e | e
    · exact ⟨P, e⟩
    · exact ⟨-P, by dsimp; rw [two_nsmul, ← neg_add, ← two_nsmul, e, neg_neg]⟩

lemma two_torsion_cases (R : RootTriple F A B) (T : ((curve F A B)⁄(AC F)).Point) (hT : (2 : ℕ) • T = 0) :
    T = 0 ∨ (∃ h, T = .some R.e₁ 0 h) ∨ (∃ h, T = .some R.e₂ 0 h) ∨ (∃ h, T = .some R.e₃ 0 h) := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hneg : Point.some x y h = -(Point.some x y h) :=
      eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hT)
    rw [Point.neg_some, Point.some.injEq, negY_short] at hneg
    have hy0 : y = 0 := (mul_eq_zero.mp (show (2 : AC F) * y = 0 by linear_combination hneg.2)).resolve_left (by norm_num)
    have hcub : (x - R.e₁) * (x - R.e₂) * (x - R.e₃) = 0 := by
      have heq := (eq_short F A B x y).mp h.1
      rw [hy0, zero_pow two_ne_zero, cubic_factored F A B R] at heq; exact heq.symm
    rcases mul_eq_zero.mp hcub with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hx := sub_eq_zero.mp h1; subst hx hy0; exact Or.inr (Or.inl ⟨h, rfl⟩)
      · have hx := sub_eq_zero.mp h2; subst hx hy0; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · have hx := sub_eq_zero.mp h3; subst hx hy0; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))

lemma fix_two_torsion (R : RootTriple F A B) (σ : Gal F)
    (hσ : σ.toAlgHom R.e₁ = R.e₁ ∧ σ.toAlgHom R.e₂ = R.e₂ ∧ σ.toAlgHom R.e₃ = R.e₃)
    (T : (curve F A B).galoisRepresentation) (hT : (2 : ℕ) • T = 0) :
    (curve F A B).galoisRepresentation.ρ σ T = T := by
  rcases two_torsion_cases F A B R T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rfl
  · change Point.map σ.toAlgHom (.some R.e₁ 0 h) = .some R.e₁ 0 h; rw [Point.map_some]; simp [hσ.1]
  · change Point.map σ.toAlgHom (.some R.e₂ 0 h) = .some R.e₂ 0 h; rw [Point.map_some]; simp [hσ.2.1]
  · change Point.map σ.toAlgHom (.some R.e₃ 0 h) = .some R.e₃ 0 h; rw [Point.map_some]; simp [hσ.2.2]

lemma chi1_add (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (R : RootTriple F A B)
    {T₁ T₂ : ((curve F A B)⁄(AC F)).Point} (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0) :
    chi1 F A B R.e₁ (T₁ + T₂) = chi1 F A B R.e₁ T₁ * chi1 F A B R.e₁ T₂ := by
  have hadd : ∀ {a b c : AC F} (hab : a ≠ b) (_ : a + b + c = 0)
      (ha : ((curve F A B)⁄(AC F)).Nonsingular a 0) (hb : ((curve F A B)⁄(AC F)).Nonsingular b 0)
      (hc : ((curve F A B)⁄(AC F)).Nonsingular c 0),
      Point.some a 0 ha + Point.some b 0 hb = Point.some c 0 hc := fun {a b c} hab hsum' ha hb hc => by
    rw [Point.add_some (fun h => hab h.1), Point.some.injEq]
    have hsl : ((curve F A B)⁄(AC F)).slope a b 0 0 = 0 := by rw [slope_of_X_ne hab]; simp
    exact ⟨by rw [addX, hsl, curve_bc]; simp; linear_combination -hsum', by rw [addY, negAddY, hsl, negY_short]; simp⟩
  have hns : ∀ e : AC F, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → ((curve F A B)⁄(AC F)).Nonsingular e 0 := fun e he => by
    rw [ns_short F A B hΔ, cubic_factored F A B R]; rcases he with rfl | rfl | rfl <;> ring
  have h1 := hns R.e₁ (Or.inl rfl); have h2 := hns R.e₂ (Or.inr (Or.inl rfl)); have h3 := hns R.e₃ (Or.inr (Or.inr rfl))
  have hself : ∀ T : ((curve F A B)⁄(AC F)).Point, (2 : ℕ) • T = 0 → T + T = 0 := fun T hT => by simpa [two_nsmul] using hT
  rcases two_torsion_cases F A B R T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_cases F A B R T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals
    try first
      | rw [hself _ hT₁]
      | rw [hadd R.h12 R.hsum _ _ h3]
      | rw [hadd R.h13 (by linear_combination R.hsum) _ _ h2]
      | rw [hadd R.h12.symm (by linear_combination R.hsum) _ _ h3]
      | rw [hadd R.h23 (by linear_combination R.hsum) _ _ h1]
      | rw [hadd R.h13.symm (by linear_combination R.hsum) _ _ h2]
      | rw [hadd R.h23.symm (by linear_combination R.hsum) _ _ h1]
    simp [chi1, R.h12.symm, R.h13.symm]

lemma eq_of_chi1_eq (R : RootTriple F A B) {T₁ T₂ : ((curve F A B)⁄(AC F)).Point}
    (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0)
    (h1 : chi1 F A B R.e₁ T₁ = chi1 F A B R.e₁ T₂) (h2 : chi1 F A B R.e₂ T₁ = chi1 F A B R.e₂ T₂) : T₁ = T₂ := by
  rcases two_torsion_cases F A B R T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_cases F A B R T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals first | rfl | (simp [chi1, R.h12, R.h12.symm, R.h13.symm, R.h23.symm] at h1 h2)

lemma r1_identities (R : RootTriple F A B) {xQ yQ xP yP : AC F}
    (hQ : ((curve F A B)⁄(AC F)).Nonsingular xQ yQ) (hP : ((curve F A B)⁄(AC F)).Nonsingular xP yP)
    (h2Q : (2 : ℕ) • (Point.some xQ yQ hQ) = .some xP yP hP) :
    let r1 (x y : AC F) := ((x - R.e₁) ^ 2 - (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) / (2 * y)
    r1 xQ yQ ^ 2 = xP - R.e₁ ∧
    (xP = R.e₁ → (xQ - R.e₁) ^ 2 = (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) ∧
    (∀ T : ((curve F A B)⁄(AC F)).Point, (2 : ℕ) • T = 0 →
      ∃ x' y' h', Point.some xQ yQ hQ + T = .some x' y' h' ∧
        r1 x' y' = chi1K F A B R.e₁ T * r1 xQ yQ ∧
        (xP = R.e₁ → x' - R.e₁ = chi1K F A B R.e₁ T * (xQ - R.e₁))) := by
  intro r1
  have hyQ : yQ ≠ 0 := fun h0 => Point.some_ne_zero _ <|
    h2Q.symm.trans (by rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [negY_short, h0, neg_zero]))
  have h2yQ : (2 : AC F) * yQ ≠ 0 := mul_ne_zero (by norm_num) hyQ
  have hyQ2 : yQ ^ 2 = (xQ - R.e₁) * (xQ - R.e₂) * (xQ - R.e₃) := by
    rw [← cubic_factored F A B R]; exact (eq_short F A B xQ yQ).mp hQ.1
  have hxQ1 : xQ ≠ R.e₁ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxQ2 : xQ ≠ R.e₂ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxQ3 : xQ ≠ R.e₃ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxP_eq : xP = ((3 * xQ ^ 2 + toAC A) / (2 * yQ)) ^ 2 - 2 * xQ := by
    have hne : ¬(xQ = xQ ∧ yQ = ((curve F A B)⁄(AC F)).negY xQ yQ) := by
      rw [negY_short]; rintro ⟨_, h⟩
      exact hyQ ((mul_eq_zero.mp (show (2 : AC F) * yQ = 0 by linear_combination h)).resolve_left (by norm_num))
    rw [two_nsmul, Point.add_some hne, Point.some.injEq] at h2Q
    rw [← h2Q.1, addX, slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), negY_short, curve_bc]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
    rw [show yQ + yQ = 2 * yQ by ring]; ring
  have hr1_sq : r1 xQ yQ ^ 2 = xP - R.e₁ := by
    rw [hxP_eq]; dsimp [r1]; field_simp [h2yQ]
    have he3 : R.e₃ = -(R.e₁ + R.e₂) := by linear_combination R.hsum
    rw [← R.hA]; rw [he3] at hyQ2 ⊢; linear_combination 4 * (2 * xQ + R.e₁) * hyQ2
  have hu1 : xP = R.e₁ → (xQ - R.e₁) ^ 2 = (R.e₁ - R.e₂) * (R.e₁ - R.e₃) := fun hxPe1 =>
    sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp (by rw [hr1_sq, hxPe1, sub_self]))).resolve_right h2yQ)
  have haddT : ∀ {a b c : AC F} (ha : ((curve F A B)⁄(AC F)).Nonsingular a 0) (hxa : xQ ≠ a),
      a + b + c = 0 → yQ ^ 2 = (xQ - a) * (xQ - b) * (xQ - c) →
      ∃ h', Point.some xQ yQ hQ + .some a 0 ha =
        .some (a + (a - b) * (a - c) / (xQ - a)) (-((a - b) * (a - c) * yQ) / (xQ - a) ^ 2) h' := fun {a b c} ha hxa hsum' hy' => by
    have hne : ¬(xQ = a ∧ yQ = ((curve F A B)⁄(AC F)).negY a 0) := fun h => hxa h.1
    have hxa0 : xQ - a ≠ 0 := sub_ne_zero.mpr hxa
    have hsl : ((curve F A B)⁄(AC F)).slope xQ a yQ 0 = yQ / (xQ - a) := by rw [slope_of_X_ne hxa, sub_zero]
    have hx' : ((curve F A B)⁄(AC F)).addX xQ a (((curve F A B)⁄(AC F)).slope xQ a yQ 0) = a + (a - b) * (a - c) / (xQ - a) := by
      rw [addX, hsl, curve_bc]; simp only [zero_mul, add_zero, sub_zero]; field_simp [hxa0]
      have hc : c = -(a + b) := by linear_combination hsum'
      rw [hc] at hy' ⊢; linear_combination hy'
    have hy'' : ((curve F A B)⁄(AC F)).addY xQ a yQ (((curve F A B)⁄(AC F)).slope xQ a yQ 0) =
        -((a - b) * (a - c) * yQ) / (xQ - a) ^ 2 := by
      rw [addY, negAddY, negY_short, hx', hsl]; field_simp [hxa0]; ring
    exact ⟨by rw [← hx', ← hy'']; exact nonsingular_add hQ ha hne,
      by rw [Point.add_some hne, Point.some.injEq]; exact ⟨hx', hy''⟩⟩
  have hother : ∀ {b c : AC F} (hb : ((curve F A B)⁄(AC F)).Nonsingular b 0),
      xQ ≠ b → b ≠ R.e₁ → b ≠ c → (R.e₁ - R.e₂) * (R.e₁ - R.e₃) = (R.e₁ - b) * (R.e₁ - c) →
      b + R.e₁ + c = 0 → yQ ^ 2 = (xQ - b) * (xQ - R.e₁) * (xQ - c) →
      ∃ x' y' h', Point.some xQ yQ hQ + .some b 0 hb = .some x' y' h' ∧
        r1 x' y' = chi1K F A B R.e₁ (.some b 0 hb) * r1 xQ yQ ∧
        (xP = R.e₁ → x' - R.e₁ = chi1K F A B R.e₁ (.some b 0 hb) * (xQ - R.e₁)) := fun hb hxb hb1 hbc hprod hs' hy' => by
    obtain ⟨h', hEq⟩ := haddT hb hxb hs' hy'
    refine ⟨_, _, h', hEq, ?_, fun hxPe1 => ?_⟩
    · simp only [r1, hprod, chi1K, chi1, hb1, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      field_simp [h2yQ, sub_ne_zero.mpr hxb, sub_ne_zero.mpr hb1, sub_ne_zero.mpr hbc]; ring
    · simp only [chi1K, chi1, hb1, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      field_simp [sub_ne_zero.mpr hxb]; linear_combination hu1 hxPe1 + hprod
  refine ⟨hr1_sq, hu1, fun T hT => ?_⟩
  rcases two_torsion_cases F A B R T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨xQ, yQ, hQ, by simp, by simp [chi1K, chi1], fun _ => by simp [chi1K, chi1]⟩
  · obtain ⟨h', hEq⟩ := haddT h hxQ1 R.hsum hyQ2
    refine ⟨_, _, h', hEq, ?_, fun hxPe1 => ?_⟩
    · simp only [r1, chi1K, chi1, if_true, Units.val_one, Int.cast_one, one_mul]
      field_simp [h2yQ, sub_ne_zero.mpr hxQ1, sub_ne_zero.mpr R.h12, sub_ne_zero.mpr R.h13]; ring
    · simp only [chi1K, chi1, if_true, Units.val_one, Int.cast_one, one_mul]
      field_simp [sub_ne_zero.mpr hxQ1]; linear_combination -hu1 hxPe1
  · exact hother h hxQ2 R.h12.symm R.h23 rfl (by linear_combination R.hsum) (by linear_combination hyQ2)
  · exact hother (b := R.e₃) (c := R.e₂) h hxQ3 R.h13.symm R.h23.symm (by ring) (by linear_combination R.hsum) (by linear_combination hyQ2)

end ShortWeierstrass

/- Section 3: Continuous `H¹`, Kummer cocycles, and quadratic Kummer theory -/

section Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma homology1_api (A : TopRep.{0} ℤ G) :
    (∀ x : continuousCohomology 1 A, ∃ z : cocycles A 1, (π A 1).hom z = x) ∧
    (∀ z : cocycles A 1, (π A 1).hom z = 0 ↔
      ∃ f : (homogeneousCochains A).X 0, ((homogeneousCochains A).toCycles 0 1).hom f = z) ∧
    Function.Injective ((homogeneousCochains A).iCycles 1).hom := by
  let K := homogeneousCochains A; let φ := K.toCycles 0 1
  let h₁ := K.homologyIsCokernel 0 1 (by simp); let h₂ := TopModuleCat.isColimitCoker φ
  let iso := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have hπ : CategoryStruct.comp (K.homologyπ 1) iso.hom = TopModuleCat.cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  let isoK := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 1 2 (by simp)) (TopModuleCat.isLimitKer (K.d 1 2))
  have hiK : CategoryStruct.comp isoK.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨fun x => ?_, fun z => ?_, fun z₁ z₂ h => ?_⟩
  · obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective φ (iso.hom x)
    exact ⟨z, (bijective_of_isIso iso.hom).1 <| (congr_hom hπ z).trans hz⟩
  · refine ⟨fun h0 => (Submodule.Quotient.mk_eq_zero (LinearMap.range φ.hom.toLinearMap)).mp ?_,
      fun ⟨f, hf⟩ => hf ▸ congr_hom (K.toCycles_comp_homologyπ 0 1) f⟩
    change TopModuleCat.cokerπ φ z = 0
    rw [← congr_hom hπ, ConcreteCategory.comp_apply]; change iso.hom ((π A 1).hom z) = 0; rw [h0, map_zero]
  · apply (bijective_of_isIso isoK.hom).1; apply Subtype.ext
    have h1 := congr_hom hiK z₁; have h2 := congr_hom hiK z₂; simp only [ConcreteCategory.comp_apply] at h1 h2
    exact h1.trans (h.trans h2.symm)

lemma cocycle1_apply_mul (A : TopRep.{0} ℤ G) (z : cocycles A 1) (σ τ : G) :
    let c := ((homogeneousCochains A).iCycles 1).hom z
    c.1 1 (σ * τ) = c.1 1 σ + A.ρ σ (c.1 1 τ) := by
  intro c
  have hc : ((homogeneousCochains A).d 1 2).hom c = 0 := by
    have := congr_hom ((homogeneousCochains A).iCycles_d 1 2) z; simp only [ConcreteCategory.comp_apply] at this; exact this
  have hd : ((d A 2).hom c.1) 1 σ (σ * τ) = 0 := by
    have h0 := congrArg Subtype.val hc; rw [homogeneousCochains.d_apply] at h0
    exact DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (DFunLike.ext_iff.1 h0 1) σ) (σ * τ)
  simp only [d_succ, d_zero, hom_sub, hom_ofHom, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.sub_apply] at hd
  have hinv : A.ρ σ (c.1 1 τ) = c.1 σ (σ * τ) := by
    simpa [mul_inv_cancel_left] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 σ) σ) (σ * τ)
  rw [hinv]; exact eq_add_of_sub_eq' (sub_eq_zero.mp hd).symm

lemma coboundary1_apply (A : TopRep.{0} ℤ G) (f : (homogeneousCochains A).X 0) (σ : G) :
    (((homogeneousCochains A).iCycles 1).hom (((homogeneousCochains A).toCycles 0 1).hom f)).1 1 σ =
      A.ρ σ (f.1 1) - f.1 1 := by
  have hd := congr_hom ((homogeneousCochains A).toCycles_i 0 1) f; simp only [ConcreteCategory.comp_apply] at hd
  rw [hd, homogeneousCochains.d_apply]
  have hinv : A.ρ σ (f.1 1) = f.1 σ := by simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (f.2 σ) σ
  rw [hinv]; simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun]

lemma cont_orbit {F : Type} [Field F] (E : Affine F) (Q : E.galoisRepresentation) :
    Continuous (fun σ : Gal F => E.galoisRepresentation.ρ σ Q) := by
  let X := E.galoisRepresentation
  let : DiscreteTopology X := ⟨X.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  rw [continuous_discrete_rng]; intro R; rw [isOpen_iff_mem_nhds]; intro σ hσ
  cases Q with
  | zero =>
    filter_upwards with τ
    have h0 (g : Gal F) : X.ρ g (0 : X) = 0 := map_zero _
    change X.ρ τ (0 : X) ∈ ({R} : Set _); rw [h0 τ]; exact h0 σ ▸ hσ
  | some x y h =>
    let L : IntermediateField F (AC F) := adjoin F ({x, y} : Set _)
    have : FiniteDimensional F L := finiteDimensional_adjoin fun z _ => ((isAlgebraic F).isAlgebraic z).isIntegral
    let σ' : Gal(AC F/F) := σ
    refine Filter.mem_of_superset (((fixingSubgroup_isOpen L).leftCoset σ').mem_nhds
      ⟨1, L.fixingSubgroup.one_mem, mul_one σ'⟩) ?_
    rintro τ ⟨g, hg, rfl⟩; let g' : Gal F := g
    have hgx : g x = x := hg ⟨x, subset_adjoin _ _ (Set.mem_insert _ _)⟩
    have hgy : g y = y := hg ⟨y, subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
    have hs : X.ρ g' (Point.some x y h) = Point.some x y h := by change Point.some (g x) (g y) _ = _; congr 1
    change X.ρ (σ * g') (Point.some x y h) ∈ ({R} : Set _)
    rw [map_mul]; change X.ρ σ (X.ρ g' (Point.some x y h)) ∈ ({R} : Set _); rw [hs]; exact hσ

structure CocycleData (F : Type) [Field F] [NumberField F] (A B : F) where
  z : Gal F → (curve F A B).galoisRepresentation
  mul : ∀ σ τ, z (σ * τ) = z σ + (curve F A B).galoisRepresentation.ρ σ (z τ)
  two : ∀ σ, (2 : ℕ) • z σ = 0
  loc : ∀ v : Spec F, ∃ Qv : (curve F A B).galoisRepresentation,
    ∀ τ : Gal (v.adicCompletion F),
      let σ := gMap (algebraMap F (v.adicCompletion F)) τ
      z σ = (curve F A B).galoisRepresentation.ρ σ Qv - Qv

lemma sha_two_torsion_to_cocycle (F : Type) [Field F] [NumberField F] (A B : F) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let E := curve F A B
    ∃ Z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → CocycleData F A B,
      Function.Injective (fun x => (Z x).z) ∧ ∀ x, Continuous (Z x).z := by
  intro E
  let X := E.galoisRepresentation; let K := homogeneousCochains X; let φ := K.toCycles 0 1
  obtain ⟨hsurj, hker, hinj⟩ := homology1_api X
  have hlift : ∀ x : {x : E.tateShafarevich // (2 : ℕ) • x = 0},
      ∃ z : cocycles X 1, (π X 1).hom z = x.1.1 ∧ (2 : ℕ) • z = 0 := fun x => by
    obtain ⟨z₀, hz₀⟩ := hsurj x.1.1
    obtain ⟨b, hb⟩ := (hker ((2 : ℕ) • z₀)).mp (by rw [map_nsmul, hz₀]; exact congrArg Subtype.val x.2)
    obtain ⟨Q, hQ⟩ := surj_two F A B hΔ (b.1 1)
    let Q' : X := Q; have hQ' : (2 : ℕ) • Q' = b.1 1 := hQ
    let bQ : K.X 0 := ⟨⟨fun σ => X.ρ σ Q', cont_orbit E Q'⟩, fun g => by
      ext σ; change X.ρ g (X.ρ (g⁻¹ * σ) Q') = X.ρ σ Q'
      rw [← show X.ρ (g * (g⁻¹ * σ)) Q' = X.ρ g (X.ρ (g⁻¹ * σ) Q') by rw [map_mul]; rfl, mul_inv_cancel_left]⟩
    have hbQ : (2 : ℕ) • bQ = b := by
      apply Subtype.ext; ext σ
      have hbσ : X.ρ σ (b.1 (σ⁻¹ * σ)) = b.1 σ := DFunLike.congr_fun (b.2 σ) σ
      rw [inv_mul_cancel] at hbσ; change (2 : ℕ) • X.ρ σ Q' = b.1 σ; rw [← map_nsmul, hQ', hbσ]
    have hc : (π X 1).hom (φ.hom bQ) = 0 := congr_hom (K.toCycles_comp_homologyπ 0 1) bQ
    exact ⟨z₀ - φ.hom bQ, by rw [map_sub, hz₀, hc, sub_zero], by rw [smul_sub, ← map_nsmul, hbQ, hb, sub_self]⟩
  let zOf := fun x => choose (hlift x)
  have hzπ : ∀ x, (π X 1).hom (zOf x) = x.1.1 := fun x => (choose_spec (hlift x)).1
  have hz2 : ∀ x, (2 : ℕ) • zOf x = 0 := fun x => (choose_spec (hlift x)).2
  let Z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → CocycleData F A B := fun x =>
    { z := fun σ => ((K.iCycles 1).hom (zOf x)).1 1 σ
      mul := cocycle1_apply_mul X (zOf x)
      two := fun σ => by have h := congrArg (fun z => ((K.iCycles 1).hom z).1 1 σ) (hz2 x); rw [map_nsmul, map_zero] at h; exact h
      loc := fun v => by
        let φv := gMap (algebraMap F (v.adicCompletion F))
        let Xv := TopRep.res (φv : Gal (v.adicCompletion F) →* Gal F) X
        have hresπ : (π Xv 1).hom ((cocyclesMap φv (𝟙 Xv) 1).hom (zOf x)) = 0 := by
          have hnat := congr_hom (π_map φv (𝟙 Xv) 1) (zOf x); simp only [ConcreteCategory.comp_apply] at hnat
          rw [← hnat, hzπ x]; exact (mem_tateShafarevich _ _ _ _).mp x.1.2.2 v
        obtain ⟨fv, hfv⟩ := (homology1_api Xv).2.1 _ |>.mp hresπ
        refine ⟨fv.1 1, fun τ => ?_⟩
        have hpt := congrArg (fun z : cocycles Xv 1 => (((homogeneousCochains Xv).iCycles 1).hom z).1 1 τ) hfv
        rw [coboundary1_apply Xv fv τ] at hpt
        have hcomm := congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φv (𝟙 Xv)) 1) (zOf x)
        simp only [ConcreteCategory.comp_apply] at hcomm
        have hres := congrArg (fun c : (homogeneousCochains Xv).X 1 => c.1 1 τ) hcomm
        have hres2 : (((cochainsMap φv (𝟙 Xv)).f 1).hom ((K.iCycles 1).hom (zOf x))).1 1 τ =
            ((K.iCycles 1).hom (zOf x)).1 1 (φv τ) := by change ((K.iCycles 1).hom (zOf x)).1 (φv 1) (φv τ) = _; rw [map_one]
        exact (hpt.trans (hres.trans hres2)).symm }
  refine ⟨Z, fun x₁ x₂ heq => Subtype.ext (Subtype.ext ?_), fun x => (((K.iCycles 1).hom (zOf x)).1 1).continuous⟩
  have hci : (K.iCycles 1).hom (zOf x₁) = (K.iCycles 1).hom (zOf x₂) := by
    apply Subtype.ext; ext g₁ g₂
    have heq' : ∀ c : K.X 1, X.ρ g₁ (c.1 1 (g₁⁻¹ * g₂)) = c.1 g₁ g₂ := fun c => by
      simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g₁) g₁) g₂
    rw [← heq', ← heq']; exact congrArg (X.ρ g₁) (congrFun heq (g₁⁻¹ * g₂))
  rw [← hzπ x₁, ← hzπ x₂, hinj hci]

lemma quadratic_kummer (F : Type) [Field F] [CharZero F] (K : IntermediateField F (AC F)) [FiniteDimensional F K]
    (ψ : K.fixingSubgroup →* ℤˣ) (hψ_open : IsOpen {τ : K.fixingSubgroup | ψ τ = 1}) :
    ∃ (α : Kˣ) (s : (AC F)ˣ), (s : AC F) ^ 2 = (α : AC F) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : AC F) = ((ψ τ : ℤ) : AC F) * (s : AC F) := by
  let H := K.fixingSubgroup
  have hmem : {τ : H | ψ τ = 1} ∈ nhds (1 : H) := hψ_open.mem_nhds (by simp)
  rw [nhds_induced] at hmem; obtain ⟨U, hU, hUsub⟩ := hmem
  rw [OneMemClass.coe_one, (galGroupBasis F (AC F)).nhds_one_hasBasis.mem_iff] at hU
  obtain ⟨_, ⟨_, ⟨F', hF' : FiniteDimensional F F', rfl⟩, rfl⟩, hFsub⟩ := hU
  let L := K ⊔ F'; have : FiniteDimensional F L := IntermediateField.finiteDimensional_sup K F'
  let M := normalClosure F L (AC F); have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AC F)
  have hMker : ∀ τ : H, τ.1 ∈ M.fixingSubgroup → ψ τ = 1 := fun τ hτ =>
    hUsub (hFsub (IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_normalClosure L)) hτ))
  let : Algebra K M := (IntermediateField.inclusion (le_sup_left.trans (le_normalClosure L))).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M (AC F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have : IsAlgClosure F (AC F) := ⟨isAlgClosed F, isAlgebraic F⟩
  have : Normal F (AC F) := IsAlgClosure.normal F (AC F)
  have : Normal K (AC F) := Normal.tower_top_of_normal F K (AC F)
  have : Normal F M := normalClosure.normal F L (AC F)
  have : Normal K M := Normal.tower_top_of_normal F K M
  have : IsGalois K M := {}
  let G := M ≃ₐ[K] M
  let resM : H →* G := (AlgEquiv.restrictNormalHom M).comp (fixingSubgroupEquiv K).toMonoidHom
  have hresM : ∀ (τ : H) (x : M), (resM τ x : AC F) = τ.1 (x : AC F) := fun τ x =>
    AlgEquiv.restrictNormal_commutes (fixingSubgroupEquiv K τ) M x
  have hsurj : Function.Surjective resM := fun σ =>
    ⟨(fixingSubgroupEquiv K).symm (σ.liftNormal (AC F)),
      AlgEquiv.ext fun x => Subtype.ext <| (hresM _ x).trans (σ.liftNormal_commutes (AC F) x)⟩
  let liftM := fun σ => choose (hsurj σ); have hliftM : ∀ σ, resM (liftM σ) = σ := fun σ => choose_spec (hsurj σ)
  let ψbar : G → ℤˣ := fun σ => ψ (liftM σ)
  have hψbar : ∀ τ : H, ψ τ = ψbar (resM τ) := fun τ => by
    have h1 := hMker (τ⁻¹ * liftM (resM τ)) fun x => by
      change τ.1⁻¹ ((liftM (resM τ)).1 x.1) = x.1; rw [← hresM, hliftM, hresM]; exact τ.1.symm_apply_apply x.1
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  have hψbar_one : ψbar 1 = 1 := by have := hψbar 1; rw [map_one, map_one] at this; exact this.symm
  have hψbar_mul : ∀ σ₁ σ₂ : G, ψbar (σ₁ * σ₂) = ψbar σ₁ * ψbar σ₂ := fun σ₁ σ₂ => by
    have h := hψbar (liftM σ₁ * liftM σ₂); rw [map_mul, map_mul, hliftM, hliftM] at h; exact h.symm
  let c : G → M := fun σ => ((ψbar σ : ℤ) : M)
  have hlin : LinearIndependent M (fun σ : G => (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) :=
    (linearIndependent_algHom_toLinearMap K M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hne : (∑ σ : G, c σ • (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) ≠ 0 := fun h0 => by
    have h1 := linearIndependent_iff'.mp hlin Finset.univ c h0 1 (Finset.mem_univ 1)
    dsimp [c] at h1; rw [hψbar_one] at h1; simp at h1
  obtain ⟨a, ha⟩ : ∃ a : M, (∑ σ : G, c σ * σ a) ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext fun a => by simpa [LinearMap.sum_apply] using hall a)
  let s₀ : M := ∑ σ : G, c σ * σ a
  have hs₀_act : ∀ ρ : G, ρ s₀ = c ρ * s₀ := fun ρ => by
    have h1 : ρ s₀ = ∑ σ : G, c σ * (ρ * σ) a := by simp only [s₀, c, map_sum, map_mul, map_intCast]; rfl
    rw [h1, Fintype.sum_equiv (Equiv.mulLeft ρ) _ (fun σ => c (ρ⁻¹ * σ) * σ a) (fun σ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : ψbar ρ⁻¹ = ψbar ρ := mul_right_cancel <| by rw [← hψbar_mul, inv_mul_cancel, hψbar_one, Int.units_mul_self]
    dsimp [c]; rw [hψbar_mul, hinv]; push_cast; ring
  have hs₀_sq : s₀ ^ 2 ∈ fixedField (⊤ : Subgroup G) := fun ⟨ρ, _⟩ => by
    change ρ (s₀ ^ 2) = s₀ ^ 2; rw [map_pow, hs₀_act ρ, mul_pow]
    have hsq : c ρ ^ 2 = 1 := by dsimp [c]; exact_mod_cast (show ((ψbar ρ : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
    rw [hsq, one_mul]
  rw [IsGalois.fixedField_top, mem_bot] at hs₀_sq
  obtain ⟨α₀, hα₀⟩ := hs₀_sq
  refine ⟨Units.mk0 α₀ fun h0 => ha (sq_eq_zero_iff.mp (by rw [h0, map_zero] at hα₀; exact hα₀.symm)),
    Units.mk0 (s₀ : AC F) (by exact_mod_cast ha), (congrArg (fun x : M => (x : AC F)) hα₀).symm, fun τ => ?_⟩
  change τ.1 (s₀ : AC F) = ((ψ τ : ℤ) : AC F) * (s₀ : AC F)
  rw [← hresM τ s₀, hs₀_act (resM τ)]; dsimp [c]; rw [hψbar τ]

end Cohomology

/- Section 4: Local completions, Galois lifts, and even valuations outside bad primes -/

section LocalAnalysis

lemma fixed_by_galois_mem_base (F : Type) [Field F] [CharZero F] (x : AC F)
    (hx : ∀ τ : AC F ≃ₐ[F] AC F, τ x = x) : ∃ a : F, algebraMap F (AC F) a = x := by
  let L : IntermediateField F (AC F) := adjoin F ({x} : Set _)
  have : FiniteDimensional F L := finiteDimensional_adjoin fun z _ => (isAlgebraic F).isIntegral.isIntegral z
  let M := normalClosure F L (AC F); have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AC F)
  have : IsAlgClosure F (AC F) := ⟨isAlgClosed F, isAlgebraic F⟩
  have : Normal F (AC F) := IsAlgClosure.normal F (AC F); have : Normal F M := normalClosure.normal F L (AC F)
  have : IsGalois F M := {}
  have hxM : x ∈ M := le_normalClosure L (subset_adjoin F _ (by simp))
  have hfix : (⟨x, hxM⟩ : M) ∈ fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := fun ⟨σ, _⟩ => Subtype.ext <| by
    change (σ ⟨x, hxM⟩ : AC F) = x
    rw [← show (σ.liftNormal (AC F)) x = (σ ⟨x, hxM⟩ : AC F) from σ.liftNormal_commutes (AC F) ⟨x, hxM⟩]; exact hx _
  rw [IsGalois.fixedField_top, mem_bot] at hfix
  obtain ⟨a, ha⟩ := hfix; exact ⟨a, congrArg (fun y : M => (y : AC F)) ha⟩

lemma intValuation_algebraMap_le (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : Spec L) (r : 𝓞 F) :
    w.intValuation (algebraMap (𝓞 F) (𝓞 L) r) ≤ (w.under (𝓞 F)).intValuation r := by
  let v := w.under (𝓞 F)
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hrL : algebraMap (𝓞 F) (𝓞 L) r ≠ 0 := fun h0 => hr <|
    IsFractionRing.injective (𝓞 F) F <| (algebraMap F L).injective <| by
      rw [map_zero, map_zero, ← algebraMap_apply (𝓞 F) F L, algebraMap_apply (𝓞 F) (𝓞 L) L, h0, map_zero]
  rw [w.intValuation_if_neg hrL, v.intValuation_if_neg hr, WithZero.exp_le_exp, neg_le_neg_iff]; norm_cast
  set m := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 F))).factors
  have hdvd : v.asIdeal ^ m ∣ Ideal.span {r} := by
    rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hr])) v.associates_irreducible).mpr le_rfl
  have hmap_le : Ideal.map (algebraMap (𝓞 F) (𝓞 L)) (v.asIdeal ^ m) ≤ w.asIdeal ^ m := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le m
  have hdvd_w := Ideal.dvd_span_singleton.mpr (hmap_le (Ideal.mem_map_of_mem _ (Ideal.dvd_span_singleton.mp hdvd)))
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow] at hdvd_w
  exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hrL])) w.associates_irreducible).mp hdvd_w

lemma valuation_algebraMap_le_of_le_one (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : Spec L) (x : F) (hx : (w.under (𝓞 F)).valuation F x ≤ 1) :
    w.valuation L (algebraMap F L x) ≤ (w.under (𝓞 F)).valuation F x := by
  let v := w.under (𝓞 F)
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  have hd_not_mem : (d : 𝓞 F) ∉ v.asIdeal := d.2
  have hd_ne : algebraMap (𝓞 F) F d ≠ 0 := fun h0 =>
    hd_not_mem (by rw [IsFractionRing.injective (𝓞 F) F (h0.trans (map_zero _).symm)]; exact v.asIdeal.zero_mem)
  have hx_div : x = algebraMap (𝓞 F) F n / algebraMap (𝓞 F) F d := eq_div_of_mul_eq hd_ne hnd
  have hxL : algebraMap F L x =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n) / algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) d) := by
    rw [hx_div, map_div₀, ← algebraMap_apply (𝓞 F) F L, ← algebraMap_apply (𝓞 F) F L,
      algebraMap_apply (𝓞 F) (𝓞 L) L, algebraMap_apply (𝓞 F) (𝓞 L) L]
  rw [hxL, hx_div, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, w.intValuation_eq_one_iff.mpr hd_not_mem, v.intValuation_eq_one_iff.mpr hd_not_mem, div_one, div_one]
  exact intValuation_algebraMap_le F L w n

lemma exists_adicCompletion_embedding (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : Spec L) :
    let v := w.under (𝓞 F)
    ∃ ι : v.adicCompletion F →+* w.adicCompletion L,
      ∀ x : F, ι (algebraMap F (v.adicCompletion F) x) = algebraMap L (w.adicCompletion L) (algebraMap F L x) := by
  intro v; let Fv := WithVal (v.valuation F); let Lv := w.adicCompletion L; let ev := WithVal.equiv (v.valuation F)
  let f : WithVal (v.valuation F) →+* w.adicCompletion L := (algebraMap L Lv).comp ((algebraMap F L).comp ev.toRingHom)
  have hf_cont : Continuous f := by
    refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
    simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
      (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
    intro γ
    let u : WithZero (Multiplicative ℤ) := min (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) 1
    have hu_ne : u ≠ 0 := ne_of_gt (lt_min (zero_lt_iff.mpr (by simp)) zero_lt_one)
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
    let m : ℤ := Multiplicative.toAdd a
    have hm : WithZero.exp m = u := by simpa [WithZero.exp, m] using ha
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    let x₀ : Fv := ev.symm ((algebraMap (𝓞 F) F π) ^ (-m))
    have hx₀_val : v.valuation F (ev x₀) = u := by
      simp only [x₀, RingEquiv.apply_symm_apply, map_zpow₀, valuation_of_algebraMap, hπ, ← WithZero.exp_zsmul,
        smul_eq_mul, mul_neg_one, neg_neg, hm]
    have hx₀_ne : (Valued.v (R := Fv)).restrict x₀ ≠ 0 := by
      rw [Valuation.restrict_def, ne_eq, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
      change v.valuation F (ev x₀) ≠ 0; rwa [hx₀_val]
    refine ⟨Units.mk0 _ hx₀_ne, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx ⊢
    have hx_lt : v.valuation F (ev x) < u := hx₀_val ▸ hx
    change (Valued.v (R := Lv)).restrict (f x) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding,
      show Valued.v (f x) = w.valuation L (algebraMap F L (ev x)) from valuedAdicCompletion_eq_valuation' w _]
    exact lt_of_le_of_lt (valuation_algebraMap_le_of_le_one F L w _ (hx_lt.le.trans (min_le_right _ _))) (hx_lt.trans_le (min_le_left _ _))
  refine ⟨(UniformSpace.Completion.extensionHom f hf_cont).comp (HeightOneSpectrum.adicCompletion.equiv F v).toRingHom, fun x => ?_⟩
  have hcoe : (HeightOneSpectrum.adicCompletion.equiv F v) (algebraMap F (v.adicCompletion F) x) =
      ((ev.symm x : Fv) : (v.valuation F).Completion) := rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hcoe,
    UniformSpace.Completion.extensionHom_coe, f, RingEquiv.apply_symm_apply]; rfl

lemma isSquare_valued_sub_of_cubic {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))]
    {e₁ e₂ e₃ X Y : F} (he₁ : Valued.v e₁ ≤ 1) (he₂ : Valued.v e₂ ≤ 1) (he₃ : Valued.v e₃ ≤ 1)
    (h12 : Valued.v (e₁ - e₂) = 1) (h13 : Valued.v (e₁ - e₃) = 1)
    (heq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃)) : IsSquare (Valued.v (X - e₁)) := by
  by_cases hX : 1 < Valued.v X
  · have hXe : ∀ e : F, Valued.v e ≤ 1 → Valued.v (X - e) = Valued.v X := fun e he => by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact lt_of_le_of_lt he hX)]
    have hval := congrArg Valued.v heq
    rw [map_pow, map_mul, map_mul, hXe e₁ he₁, hXe e₂ he₂, hXe e₃ he₃] at hval
    have hXne : Valued.v X ≠ 0 := fun h0 => not_lt_of_ge zero_le (h0 ▸ hX)
    refine ⟨Valued.v Y / Valued.v X, ?_⟩
    rw [hXe e₁ he₁, div_mul_div_comm, ← sq, ← sq, hval, sq, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hXne hXne)]
  · push Not at hX
    rcases eq_or_lt_of_le ((Valuation.map_sub _ X e₁).trans (max_le hX he₁)) with h1 | hlt1
    · rw [h1]; exact ⟨1, by simp⟩
    · have hX2 : Valued.v (X - e₂) = 1 := by
        rw [show X - e₂ = (X - e₁) + (e₁ - e₂) by ring, Valuation.map_add_eq_of_lt_right _ (h12 ▸ hlt1), h12]
      have hX3 : Valued.v (X - e₃) = 1 := by
        rw [show X - e₃ = (X - e₁) + (e₁ - e₃) by ring, Valuation.map_add_eq_of_lt_right _ (h13 ▸ hlt1), h13]
      have hval := congrArg Valued.v heq; rw [map_pow, map_mul, map_mul, hX2, hX3, mul_one, mul_one, sq] at hval
      exact ⟨Valued.v Y, hval.symm⟩

lemma exists_ringHom_comm_galMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) :
    ∃ g : AC F₁ →+* AC F₂,
      (∀ a : F₁, g (algebraMap F₁ (AC F₁) a) = algebraMap F₂ (AC F₂) (f a)) ∧
      (∀ (τ : Gal F₂) (y : AC F₁), g ((gMap f τ).toAlgHom y) = τ.toAlgHom (g y)) := by
  let : Algebra F₁ F₂ := f.toAlgebra; let g : AC F₁ →ₐ[F₁] AC F₂ := IsAlgClosed.lift
  let : Algebra (AC F₁) (AC F₂) := g.toAlgebra
  have : IsScalarTower F₁ (AC F₁) (AC F₂) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  exact ⟨g.toRingHom, fun a => g.commutes a, fun τ y => (τ.restrictScalarsHom F₁).restrictNormal_commutes (AC F₁) y⟩

lemma local_galois_lift (F : Type) [Field F] [NumberField F] {A B : F} (R : RootTriple F A B)
    (K : IntermediateField F (AC F)) [FiniteDimensional F K] [NumberField K]
    (hK : K = adjoin F ({R.e₁, R.e₂, R.e₃} : Set (AC F))) (Z : CocycleData F A B) (w : Spec K) :
    let Kw := w.adicCompletion K
    ∃ (h' : AC F →+* AC Kw) (μOf : Gal Kw → Gal F) (Qw : (curve F A B).galoisRepresentation),
      (∀ x : K, h' (x : AC F) = algebraMap K (AC Kw) x) ∧
      (∀ (τ : Gal Kw) (y : AC F), h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y)) ∧
      (∀ (τ : Gal Kw) (x : K), (μOf τ).toAlgHom (x : AC F) = (x : AC F)) ∧
      (∀ τ : Gal Kw, Z.z (μOf τ) = (curve F A B).galoisRepresentation.ρ (μOf τ) Qw - Qw) := by
  intro Kw; let gR := (curve F A B).galoisRepresentation
  let : Algebra F Kw := ((algebraMap K Kw).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K Kw := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he1K : R.e₁ ∈ K := by rw [hK]; exact subset_adjoin F _ (by simp)
  have he2K : R.e₂ ∈ K := by rw [hK]; exact subset_adjoin F _ (by simp)
  have he3K : R.e₃ ∈ K := by rw [hK]; exact subset_adjoin F _ (by simp)
  let v := w.under (𝓞 F); let Fv := v.adicCompletion F
  obtain ⟨ι, hι⟩ := exists_adicCompletion_embedding F K w
  obtain ⟨gv, hgv_alg, hgv_comm⟩ := exists_ringHom_comm_galMap (algebraMap F Fv)
  obtain ⟨ιt, hιt_alg, hιt_comm⟩ := exists_ringHom_comm_galMap ι
  let h : AC F →ₐ[F] AC Kw :=
    { toRingHom := ιt.comp gv
      commutes' := fun q => (congrArg ιt (hgv_alg q)).trans <| (hιt_alg _).trans <|
        (congrArg (algebraMap Kw (AC Kw)) (hι q)) }
  let algK : K →ₐ[F] AC Kw := (IsScalarTower.toAlgHom F Kw (AC Kw)).comp (IsScalarTower.toAlgHom F K Kw)
  have hcubic : ∀ e : AC F, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → e ^ 3 + toAC A * e + toAC B = 0 := fun e he => by
    rw [cubic_factored F A B R]; rcases he with rfl | rfl | rfl <;> ring
  have hmem_range : ∀ x : K, algK x ∈ h.fieldRange := by
    have hroot : ∀ e : K, (e : AC F) ^ 3 + toAC A * (e : AC F) + toAC B = 0 → algK e ∈ h.fieldRange := fun e he => by
      have hpolyKw : (algK e) ^ 3 + algebraMap F (AC Kw) A * (algK e) + algebraMap F (AC Kw) B = 0 := by
        have heK : e ^ 3 + algebraMap F K A * e + algebraMap F K B = 0 := Subtype.ext <| by simpa [toAC] using he
        simpa [map_add, map_mul, map_pow, AlgHom.commutes] using congrArg algK heK
      have hsum_h : h R.e₁ + h R.e₂ + h R.e₃ = 0 := by simpa using congrArg h R.hsum
      have hA_h : h R.e₁ * h R.e₂ + h R.e₁ * h R.e₃ + h R.e₂ * h R.e₃ = algebraMap F (AC Kw) A := by
        simpa [toAC, AlgHom.commutes] using congrArg h R.hA
      have hB_h : h R.e₁ * h R.e₂ * h R.e₃ = -algebraMap F (AC Kw) B := by
        simpa [toAC, AlgHom.commutes] using congrArg h R.hB
      have hfact : (algK e - h R.e₁) * (algK e - h R.e₂) * (algK e - h R.e₃) = 0 := by
        linear_combination hpolyKw - (algK e) ^ 2 * hsum_h + algK e * hA_h - hB_h
      rcases mul_eq_zero.mp hfact with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · exact ⟨R.e₁, (sub_eq_zero.mp h1').symm⟩
        · exact ⟨R.e₂, (sub_eq_zero.mp h2').symm⟩
      · exact ⟨R.e₃, (sub_eq_zero.mp h3').symm⟩
    let L1 : IntermediateField F (AC F) :=
      { carrier := {y | ∃ hy : y ∈ K, algK ⟨y, hy⟩ ∈ h.fieldRange}
        one_mem' := ⟨K.one_mem, by have h1 : (⟨1, K.one_mem⟩ : K) = 1 := rfl; rw [h1, map_one]; exact h.fieldRange.one_mem⟩
        zero_mem' := ⟨K.zero_mem, by have h0 : (⟨0, K.zero_mem⟩ : K) = 0 := rfl; rw [h0, map_zero]; exact h.fieldRange.zero_mem⟩
        algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by
          have hq : (⟨algebraMap F (AC F) q, K.algebraMap_mem q⟩ : K) = algebraMap F K q := rfl
          rw [hq, AlgHom.commutes]; exact h.fieldRange.algebraMap_mem q⟩
        add_mem' := fun {a b} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨K.add_mem hx hy, by
          have hm : (⟨a + b, K.add_mem hx hy⟩ : K) = ⟨a, hx⟩ + ⟨b, hy⟩ := rfl
          rw [hm, map_add]; exact h.fieldRange.add_mem hx' hy'⟩
        mul_mem' := fun {a b} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨K.mul_mem hx hy, by
          have hm : (⟨a * b, K.mul_mem hx hy⟩ : K) = ⟨a, hx⟩ * ⟨b, hy⟩ := rfl
          rw [hm, map_mul]; exact h.fieldRange.mul_mem hx' hy'⟩
        inv_mem' := fun {a} ⟨hx, hx'⟩ => ⟨K.inv_mem hx, by
          have hi : (⟨a⁻¹, K.inv_mem hx⟩ : K) = (⟨a, hx⟩ : K)⁻¹ := rfl
          rw [hi, map_inv₀]; exact h.fieldRange.inv_mem hx'⟩ }
    have hK_le : K ≤ L1 := by
      rw [hK, adjoin_le_iff]; intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨he1K, hroot ⟨R.e₁, he1K⟩ (hcubic R.e₁ (Or.inl rfl))⟩
      · exact ⟨he2K, hroot ⟨R.e₂, he2K⟩ (hcubic R.e₂ (Or.inr (Or.inl rfl)))⟩
      · exact ⟨he3K, hroot ⟨R.e₃, he3K⟩ (hcubic R.e₃ (Or.inr (Or.inr rfl)))⟩
    exact fun x => (hK_le x.2).2
  let fK : K →ₐ[F] AC F :=
    (AlgEquiv.ofInjectiveField h).symm.toAlgHom.comp (algK.codRestrict h.fieldRange.toSubalgebra hmem_range)
  have hfK : ∀ x : K, h (fK x) = algK x := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField h).apply_symm_apply ⟨algK x, hmem_range x⟩)
  have : IsAlgClosure F (AC F) := ⟨isAlgClosed F, isAlgebraic F⟩; have : Normal F (AC F) := IsAlgClosure.normal F (AC F)
  let γ0 : Gal(AC F/F) := Normal.algHomEquivAut F (AC F) (AC F) (fK.liftNormal (AC F))
  let γ : Gal F := γ0; let h' : AC F →ₐ[F] AC Kw := h.comp γ0.toAlgHom
  have hh'_K : ∀ x : K, h' (x : AC F) = algebraMap K (AC Kw) x := fun x => by
    have hγeq : γ0 (x : AC F) = (fK.liftNormal (AC F)) (x : AC F) := by
      simpa [γ0, Normal.algHomEquivAut, AlgHom.restrictNormal'] using (fK.liftNormal (AC F)).restrictNormal_commutes (AC F) (x : AC F)
    change h (γ0 (x : AC F)) = algK x
    rw [hγeq, show (fK.liftNormal (AC F)) (x : AC F) = fK x by simpa using fK.liftNormal_commutes (AC F) x, hfK x]
  let σOf : Gal Kw → Gal F := fun τ => gMap (algebraMap F Fv) (gMap ι τ)
  let μOf : Gal Kw → Gal F := fun τ => γ⁻¹ * σOf τ * γ
  have hconj : ∀ τ, γ * μOf τ = σOf τ * γ := fun τ => by dsimp [μOf]; group
  have hμ_comm : ∀ (τ : Gal Kw) (y : AC F), h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y) := fun τ y => by
    have h1 : γ0 ((μOf τ).toAlgHom y) = (σOf τ).toAlgHom (γ0 y) := by
      have := congrArg (fun g : Gal F => g.toAlgHom y) (hconj τ); simp only [mul_toAlgHom, AlgHom.comp_apply] at this; exact this
    change ιt (gv (γ0 ((μOf τ).toAlgHom y))) = τ.toAlgHom (ιt (gv (γ0 y)))
    rw [h1, hgv_comm (gMap ι τ) (γ0 y), hιt_comm τ (gv (γ0 y))]
  have hμ_fix : ∀ (τ : Gal Kw) (x : K), (μOf τ).toAlgHom (x : AC F) = (x : AC F) := fun τ x =>
    h'.injective <| by
      change h' ((μOf τ).toAlgHom (x : AC F)) = h' (x : AC F)
      rw [hμ_comm τ (x : AC F), hh'_K x, algebraMap_apply K Kw (AC Kw) x]; exact τ.toAlgHom.commutes _
  have hγinv_roots : ∀ e : AC F, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → γ0.symm e ∈ K := fun e he => by
    have hroot : (γ0.symm e) ^ 3 + toAC A * (γ0.symm e) + toAC B = 0 := by
      simpa [toAC, map_add, map_mul, map_pow, AlgEquiv.commutes] using congrArg γ0.symm (hcubic e he)
    rw [cubic_factored F A B R] at hroot
    rcases mul_eq_zero.mp hroot with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact he1K
      · rw [sub_eq_zero.mp h2']; exact he2K
    · rw [sub_eq_zero.mp h3']; exact he3K
  obtain ⟨Qv, hQv⟩ := Z.loc v; let Qw : gR := gR.ρ γ⁻¹ Qv
  refine ⟨h'.toRingHom, μOf, Qw, hh'_K, hμ_comm, hμ_fix, fun τ => ?_⟩
  have hone : ∀ e : AC F, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → (σOf τ).toAlgHom e = e := fun e he => by
    have hrel := congrArg (fun g : Gal F => g.toAlgHom (γ0.symm e)) (hconj τ)
    simp only [mul_toAlgHom, AlgHom.comp_apply, hμ_fix τ ⟨γ0.symm e, hγinv_roots e he⟩] at hrel
    have hc : γ.toAlgHom (γ0.symm e) = e := γ0.apply_symm_apply e; rw [hc] at hrel; exact hrel.symm
  have h1 := Z.mul γ (μOf τ); have h2 := Z.mul (σOf τ) γ; rw [hconj τ] at h1
  rw [fix_two_torsion F A B R (σOf τ) ⟨hone R.e₁ (Or.inl rfl), hone R.e₂ (Or.inr (Or.inl rfl)),
    hone R.e₃ (Or.inr (Or.inr rfl))⟩ (Z.z γ) (Z.two γ), add_comm] at h2
  have happ := congrArg (gR.ρ γ⁻¹) ((add_left_cancel (h1.symm.trans h2)).trans (hQv (gMap ι τ)))
  have hρ_mul : ∀ (g₁ g₂ : Gal F) (P : gR), gR.ρ g₁ (gR.ρ g₂ P) = gR.ρ (g₁ * g₂) P := fun g₁ g₂ P =>
    (congrArg (fun m => m P) (map_mul gR.ρ g₁ g₂)).symm
  rw [hρ_mul, inv_mul_cancel, map_one, map_sub] at happ; change Z.z (μOf τ) = _ at happ
  change Z.z (μOf τ) = gR.ρ (μOf τ) (gR.ρ γ⁻¹ Qv) - Qw
  rw [happ, hρ_mul, hρ_mul]; congr 2; dsimp [μOf, σOf, Fv]; group

lemma eq_one_of_le_one_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  ha.eq_or_lt.resolve_right fun hlt => lt_irrefl 1 <| h ▸
    ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq (mul_one a)).trans_lt hlt

lemma local_even_valuation_step (F : Type) [Field F] [NumberField F] {A B : 𝓞 F}
    (R : RootTriple F (A : F) (B : F))
    (K : IntermediateField F (AC F)) [FiniteDimensional F K] [NumberField K]
    (hK : K = adjoin F ({R.e₁, R.e₂, R.e₃} : Set (AC F)))
    (Z : CocycleData F (A : F) (B : F)) (α : Kˣ) (s : (AC F)ˣ) (hs_sq : (s : AC F) ^ 2 = (α : AC F))
    (hs_act : ∀ τ : K.fixingSubgroup, τ.1 (s : AC F) = chi1K F (A : F) (B : F) R.e₁ (Z.z τ.1) * (s : AC F))
    (w : Spec K) (hw_good : w.valuation K (algebraMap F K (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2)) = 1) :
    IsSquare (w.valuation K (α : K)) := by
  let gR := (curve F (A : F) (B : F)).galoisRepresentation
  let e1K : K := ⟨R.e₁, by rw [hK]; exact subset_adjoin F _ (by simp)⟩
  let e2K : K := ⟨R.e₂, by rw [hK]; exact subset_adjoin F _ (by simp)⟩
  let e3K : K := ⟨R.e₃, by rw [hK]; exact subset_adjoin F _ (by simp)⟩
  let Kw := w.adicCompletion K; let ιK := algebraMap K Kw; let val := Valued.v (R := Kw)
  let E1 := ιK e1K; let E2 := ιK e2K; let E3 := ιK e3K
  have : CharZero Kw := charZero_of_injective_algebraMap ιK.injective
  obtain ⟨h', μOf, Qw, hh'_K, hμ_comm, hμ_fix, hQw_cob⟩ := local_galois_lift F R K hK Z w
  have hval_coe : ∀ k : K, val (ιK k) = w.valuation K k := valuedAdicCompletion_eq_valuation' w
  have hK_ac : ∀ k : K, algebraMap Kw (AC Kw) (ιK k) = h' (k : AC F) := fun k =>
    (algebraMap_apply K Kw (AC Kw) k).symm.trans (hh'_K k).symm
  have he_le1 : ∀ e : K, ((e : AC F) = R.e₁ ∨ (e : AC F) = R.e₂ ∨ (e : AC F) = R.e₃) → val (ιK e) ≤ 1 := fun e he => by
    rw [hval_coe e]
    have he_intF : IsIntegral (𝓞 F) e := ⟨X ^ 3 + C A * X + C B, by
      rw [show (X ^ 3 + C A * X + C B : Polynomial (𝓞 F)) = X ^ 3 + (C A * X + C B) by ring]
      exact (monic_X_pow 3).add_of_left (by compute_degree!), Subtype.ext <| by
        simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, ZeroMemClass.coe_zero,
          AddMemClass.coe_add, SubmonoidClass.coe_pow, MulMemClass.coe_mul]
        have hAB : ∀ x : 𝓞 F, ((algebraMap (𝓞 F) K x : K) : AC F) = toAC (x : F) := fun x => by
          rw [algebraMap_apply (𝓞 F) F K]; rfl
        rw [hAB A, hAB B, cubic_factored F (A : F) (B : F) R]
        rcases he with h | h | h <;> rw [h] <;> ring⟩
    have : IsScalarTower ℤ (𝓞 F) K := IsScalarTower.of_algebraMap_eq fun n => by simp
    exact w.valuation_le_one (⟨e, isIntegral_trans (R := ℤ) (A := 𝓞 F) e he_intF⟩ : 𝓞 K)
  have he1_le1 := he_le1 e1K (Or.inl rfl); have he2_le1 := he_le1 e2K (Or.inr (Or.inl rfl))
  have he3_le1 := he_le1 e3K (Or.inr (Or.inr rfl))
  let v12 := val (E1 - E2); let v13 := val (E1 - E3); let v23 := val (E2 - E3)
  have hle12 : v12 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he1_le1 he2_le1)
  have hle13 : v13 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he1_le1 he3_le1)
  have hle23 : v23 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he2_le1 he3_le1)
  have hprod_sq : (v12 * v13 * v23) ^ 2 = 1 := by
    have hdiscK : ((e1K - e2K) * (e1K - e3K) * (e2K - e3K)) ^ 2 =
        -algebraMap F K (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2) := Subtype.ext <| by
      change ((R.e₁ - R.e₂) * (R.e₁ - R.e₃) * (R.e₂ - R.e₃)) ^ 2 =
        -toAC (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2)
      simp only [toAC, map_add, map_mul, map_pow, map_ofNat]
      rw [← show R.e₁ * R.e₂ + R.e₁ * R.e₃ + R.e₂ * R.e₃ = algebraMap F (AC F) (A : F) from R.hA,
        show algebraMap F (AC F) (B : F) = -(R.e₁ * R.e₂ * R.e₃) by linear_combination R.hB,
        show R.e₃ = -(R.e₁ + R.e₂) by linear_combination R.hsum]; ring
    have hv := congrArg (w.valuation K) hdiscK
    rw [Valuation.map_neg, hw_good, map_pow, map_mul, map_mul,
      show w.valuation K (e1K - e2K) = v12 by rw [← hval_coe, map_sub],
      show w.valuation K (e1K - e3K) = v13 by rw [← hval_coe, map_sub],
      show w.valuation K (e2K - e3K) = v23 by rw [← hval_coe, map_sub]] at hv
    exact hv
  have hprod_le : v12 * v13 * v23 ≤ 1 := by simpa using mul_le_mul' (mul_le_mul' hle12 hle13) hle23
  have hprod_eq : v12 * v13 * v23 = 1 := eq_one_of_le_one_mul_eq_one hprod_le hprod_le (by rwa [← sq])
  have hv12 : val (E1 - E2) = 1 :=
    eq_one_of_le_one_mul_eq_one hle12 (by simpa using mul_le_mul' hle13 hle23) (by rw [← mul_assoc]; exact hprod_eq)
  have hv13 : val (E1 - E3) = 1 :=
    eq_one_of_le_one_mul_eq_one hle13 (by simpa using mul_le_mul' hle12 hle23) (by rw [mul_comm, ← mul_right_comm]; exact hprod_eq)
  rw [← hval_coe (α : K)]
  let Pw : gR := (2 : ℕ) • Qw
  have hPw_fix : ∀ τ : Gal Kw, gR.ρ (μOf τ) Pw = Pw := fun τ => by
    dsimp [Pw]; rw [map_nsmul, eq_add_of_sub_eq' (hQw_cob τ).symm, smul_add, Z.two, add_zero]
  have hbase : ∀ y : AC F, (∀ τ : Gal Kw, (μOf τ).toAlgHom y = y) →
      ∃ c : Kw, algebraMap Kw (AC Kw) c = h' y := fun y hy =>
    fixed_by_galois_mem_base Kw (h' y) fun τ0 => by
      let τ : Gal Kw := τ0; change τ.toAlgHom (h' y) = h' y; rw [← hμ_comm τ y, hy τ]
  have hratio : ∀ u : AC F, (∀ τ : Gal Kw, (μOf τ).toAlgHom u = chi1K F (A : F) (B : F) R.e₁ (Z.z (μOf τ)) * u) →
      ∃ c : Kw, algebraMap Kw (AC Kw) c = h' ((s : AC F) / u) := fun u hu =>
    hbase _ fun τ => by
      have hμs : (μOf τ).toAlgHom (s : AC F) = chi1K F (A : F) (B : F) R.e₁ (Z.z (μOf τ)) * (s : AC F) := hs_act ⟨μOf τ, hμ_fix τ⟩
      rw [map_div₀, hμs, hu τ]; exact mul_div_mul_left _ _ (chi1K_ne_zero F (A : F) (B : F) R.e₁ (Z.z (μOf τ)))
  cases hPw : (Pw : ((curve F (A : F) (B : F))⁄(AC F)).Point) with
  | zero =>
    obtain ⟨c, hc⟩ := hratio 1 fun τ => by
      have hz0 : Z.z (μOf τ) = 0 := by
        rw [hQw_cob τ, fix_two_torsion F (A : F) (B : F) R (μOf τ) ⟨hμ_fix τ e1K, hμ_fix τ e2K, hμ_fix τ e3K⟩ Qw hPw, sub_self]
      rw [hz0, map_one]; change (1 : AC F) = ((1 : ℤ) : AC F) * 1; simp
    rw [div_one] at hc
    have hα_eq : ιK (α : K) = c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by rw [hK_ac, map_pow, hc, ← map_pow, hs_sq]
    rw [hα_eq, map_pow, sq]; exact ⟨val c, rfl⟩
  | some xP yP hP =>
    cases hQw : (Qw : ((curve F (A : F) (B : F))⁄(AC F)).Point) with
    | zero => exfalso; have h0 : (Pw : ((curve F (A : F) (B : F))⁄(AC F)).Point) = 0 := by change (2 : ℕ) • Qw = 0; rw [hQw]; exact smul_zero 2
              rw [hPw] at h0; cases h0
    | some xQ yQ hQ =>
      have h2Q : (2 : ℕ) • (Point.some xQ yQ hQ) = .some xP yP hP := by rw [← hQw]; exact hPw
      obtain ⟨hr1_sq, hu1, htrans⟩ := r1_identities F (A : F) (B : F) R hQ hP h2Q
      let r1 (x y : AC F) := ((x - R.e₁) ^ 2 - (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) / (2 * y)
      have hμQ_xy : ∀ (τ : Gal Kw) {x' y' : AC F} {h' : ((curve F (A : F) (B : F))⁄(AC F)).Nonsingular x' y'},
          (Qw : gR) + Z.z (μOf τ) = (.some x' y' h' : ((curve F (A : F) (B : F))⁄(AC F)).Point) →
          (μOf τ).toAlgHom xQ = x' ∧ (μOf τ).toAlgHom yQ = y' := fun τ {x' y' h'} hadd => by
        have hμQ := (eq_add_of_sub_eq' (hQw_cob τ).symm).trans hadd
        change Point.map (μOf τ).toAlgHom (Qw : ((curve F (A : F) (B : F))⁄(AC F)).Point) = .some x' y' h' at hμQ
        rw [hQw, Point.map_some] at hμQ; exact Point.some.inj hμQ
      by_cases hxP : xP = R.e₁
      · obtain ⟨c, hc⟩ := hratio (xQ - R.e₁) fun τ => by
          obtain ⟨x', y', h', hadd, _, hx'⟩ := htrans (Z.z (μOf τ)) (Z.two (μOf τ))
          rw [map_sub, hμ_fix τ e1K, (hμQ_xy τ (by rw [hQw]; exact hadd)).1, hx' hxP]
        have hα_eq : ιK (α : K) = (E1 - E2) * (E1 - E3) * c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_mul, map_mul, map_sub, map_sub, map_pow, hc, hK_ac, hK_ac, hK_ac, hK_ac]
          simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          change (α : AC F) = (R.e₁ - R.e₂) * (R.e₁ - R.e₃) * ((s : AC F) / (xQ - R.e₁)) ^ 2
          rw [div_pow, hs_sq, hu1 hxP, mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr R.h12) (sub_ne_zero.mpr R.h13))]
        rw [hα_eq, map_mul, map_mul, hv12, hv13, one_mul, one_mul, map_pow, sq]; exact ⟨val c, rfl⟩
      · have hPxy : ∀ τ : Gal Kw, (μOf τ).toAlgHom xP = xP ∧ (μOf τ).toAlgHom yP = yP := fun τ => by
          have h := hPw_fix τ; change Point.map (μOf τ).toAlgHom (Pw : ((curve F (A : F) (B : F))⁄(AC F)).Point) = Pw at h
          rw [hPw, Point.map_some] at h; exact Point.some.inj h
        obtain ⟨X, hX⟩ := hbase xP fun τ => (hPxy τ).1
        obtain ⟨Y, hY⟩ := hbase yP fun τ => (hPxy τ).2
        obtain ⟨c, hc⟩ := hratio (r1 xQ yQ) fun τ => by
          obtain ⟨x', y', h', hadd, hr', _⟩ := htrans (Z.z (μOf τ)) (Z.two (μOf τ))
          obtain ⟨hμx, hμy⟩ := hμQ_xy τ (by rw [hQw]; exact hadd)
          dsimp only [r1]
          rw [map_div₀, map_sub, map_pow, map_sub, map_mul, map_sub, map_sub, map_mul, map_ofNat,
            hμ_fix τ e1K, hμ_fix τ e2K, hμ_fix τ e3K, hμx, hμy]; exact hr'
        have hα_eq : ιK (α : K) = (X - E1) * c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_mul, map_sub, map_pow, hX, hc, hK_ac, hK_ac]; simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          change (α : AC F) = (xP - R.e₁) * ((s : AC F) / r1 xQ yQ) ^ 2
          rw [div_pow, hs_sq, hr1_sq]; field_simp [sub_ne_zero.mpr hxP]
        have hcubKw : Y ^ 2 = (X - E1) * (X - E2) * (X - E3) := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_sub, hX, hY, hK_ac, hK_ac, hK_ac]
          simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          rw [← cubic_factored F (A : F) (B : F) R]; exact (eq_short F (A : F) (B : F) xP yP).mp hP.1
        obtain ⟨u, hu⟩ := isSquare_valued_sub_of_cubic he1_le1 he2_le1 he3_le1 hv12 hv13 hcubKw
        rw [hα_eq, map_mul, map_pow, sq, hu]; exact ⟨u * val c, by rw [mul_mul_mul_comm]⟩

end LocalAnalysis

/- Section 5: Finiteness of `K(S, 2)` and main theorem -/

section KS2AndMain

lemma finite_units_mod_squares (K : Type) [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  let sq : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  obtain ⟨n, bgen, hbgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f : (Fin n → ℤ) →ₗ[ℤ] Additive (𝓞 K)ˣ := Fintype.linearCombination ℤ bgen
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hbgen]
  refine Finite.of_surjective (fun b : Fin n → Bool =>
      QuotientGroup.mk (s := sq) (Additive.toMul (f fun i => if b i then 1 else 0))) fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q; obtain ⟨v, hv⟩ := hf (Additive.ofMul u)
  let qv : Fin n → ℤ := fun i => v i / 2; let rv : Fin n → ℤ := fun i => v i % 2
  have hv_eq : v = (2 : ℤ) • qv + rv := funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qv, rv]; omega
  have hu : u = Additive.toMul (f qv) ^ 2 * Additive.toMul (f rv) := by
    have h1 := congrArg Additive.toMul hv.symm
    rwa [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add, toMul_zsmul] at h1
  refine ⟨fun i => (rv i == 1), ?_⟩
  have hrv : (fun i => if (rv i == 1) then (1 : ℤ) else 0) = rv := funext fun i => by
    have h0 : 0 ≤ rv i := Int.emod_nonneg (v i) (by norm_num); have h2 : rv i < 2 := Int.emod_lt_of_pos (v i) (by norm_num)
    by_cases h1 : rv i = 1
    · simp [h1]
    · have h0' : rv i = 0 := by omega
      simp [h0']
  dsimp only; rw [hrv, hu, QuotientGroup.eq]
  exact ⟨Additive.toMul (f qv), by change Additive.toMul (f qv) ^ 2 = _; rw [mul_comm (Additive.toMul (f qv) ^ 2), ← mul_assoc, inv_mul_cancel, one_mul]⟩

lemma finite_count_support (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Function.support fun w : Spec K => (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
  have hmk_inj : Function.Injective (fun w : Spec K => Associates.mk w.asIdeal) := fun _ _ h => by
    rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
    rw [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu; exact HeightOneSpectrum.ext hu
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI))
  refine ((s.map Subtype.val).toFinset.finite_toSet.preimage hmk_inj.injOn).subset fun w hw => ?_
  simp only [Function.mem_support, ne_eq, ← hs] at hw
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨_, Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible]), rfl⟩

lemma isSquare_exp_iff (m : ℤ) : IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) ↔ Even m := by
  constructor
  · rintro ⟨u, hu⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp at hu
    · obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hu0
      exact ⟨Multiplicative.toAdd a, by simpa [toAdd_mul] using congrArg Multiplicative.toAdd (WithZero.coe_injective hu)⟩
  · rintro ⟨k, rfl⟩; exact ⟨WithZero.exp k, (WithZero.exp_add k k).symm⟩

lemma finite_KS2 (K : Type) [Field K] [NumberField K] (S : Finset (Spec K)) :
    Finite {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
      ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))} := by
  let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))}
  let p : Spec K → FId K := fun w => w.asIdeal
  have hp0 : ∀ w : Spec K, p w ≠ 0 := fun w => coeIdeal_ne_zero.mpr w.ne_bot
  have hrep : ∀ α : Kˣ, ∃ (I : (FId K)ˣ) (r : S → Fin 2),
      (∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))) →
      spanSingleton (𝓞 K)⁰ (α : K) = (I : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((r w : ℕ) : ℤ) := fun α => by
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K); dsimp only at hnd
    have hn : n ≠ 0 := fun h0 => α.ne_zero (hnd.symm.trans (by rw [h0, IsLocalization.mk'_zero]))
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let e : Spec K → ℤ := fun w =>
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors : ℤ) -
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ)
    have hfin_e : (Function.mulSupport fun w : Spec K => p w ^ e w).Finite :=
      ((finite_count_support K (Ideal.span {n}) (by simp [hn])).union
        (finite_count_support K (Ideal.span {(d : 𝓞 K)}) (by simp [hd]))).subset fun w hw => by
          by_contra hnot; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
          have he0 : e w = 0 := by dsimp [e]; rw [hnot.1, hnot.2, sub_self]
          exact hw (by dsimp only; rw [he0]; simp)
    let T : Finset (Spec K) := hfin_e.toFinset ∪ S
    let I0 : FId K := ∏ w ∈ T, p w ^ (e w / 2)
    have hI0_ne : I0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w)
    let r : S → Fin 2 := fun w => ⟨(e w.1 % 2).toNat, by
      have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (e w.1) (by norm_num : (0 : ℤ) < 2); omega⟩
    refine ⟨Units.mk0 I0 hI0_ne, r, fun heven => ?_⟩
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hfac; rw [← hfac]
    have hrem : ∀ w : Spec K, w ∉ S → e w % 2 = 0 := fun w hw => by
      have hsq := heven w hw
      rw [← hnd, HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
        div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add, isSquare_exp_iff] at hsq
      obtain ⟨k, hk⟩ := hsq; dsimp [e]; omega
    change (∏ᶠ w : Spec K, p w ^ e w) = I0 ^ 2 * _
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_left S (hfin_e.mem_toFinset.mpr hw))),
      show (∏ w ∈ T, p w ^ e w) = (∏ w ∈ T, (p w ^ (e w / 2)) ^ (2 : ℕ)) * ∏ w ∈ T, p w ^ (e w % 2) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ => by rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hp0 w)]; congr 1; omega,
      Finset.prod_pow]
    congr 1
    rw [← Finset.prod_subset Finset.subset_union_right (fun w _ hw => by simp [hrem w hw]), ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun w _ => by
      congr 1; have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0); change e w.1 % 2 = ((e w.1 % 2).toNat : ℤ); omega
  let pick := fun q : KS2 => choose (mk_surjective q.1)
  have hpick : ∀ q : KS2, QuotientGroup.mk (pick q) = q.1 := fun q => choose_spec (mk_surjective q.1)
  let Iof := fun q : KS2 => choose (hrep (pick q))
  let rof := fun q : KS2 => choose (choose_spec (hrep (pick q)))
  have hfac_of : ∀ q : KS2, spanSingleton (𝓞 K)⁰ ((pick q : Kˣ) : K) = (Iof q : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((rof q w : ℕ) : ℤ) :=
    fun q => choose_spec (choose_spec (hrep (pick q))) (q.2 (pick q) (hpick q))
  let Φ : KS2 → (S → Fin 2) × ClassGroup (𝓞 K) := fun q => (rof q, ClassGroup.mk K (Iof q))
  have hfib : ∀ y, Finite {q : KS2 // Φ q = y} := fun y => by
    by_cases hne : Nonempty {q : KS2 // Φ q = y}
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hne
      let sqO : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
      have : Finite ((𝓞 K)ˣ ⧸ sqO) := finite_units_mod_squares K
      let mapO : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK :=
        QuotientGroup.map sqO sqK (Units.map (algebraMap (𝓞 K) K).toMonoidHom) fun _ ⟨u, hu⟩ =>
          ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u, by rw [← hu]; simp [powMonoidHom]⟩
      let ψ : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK := fun u => q₀.1 * mapO u
      have hsub : ∀ q : {q : KS2 // Φ q = y}, q.1.1 ∈ Set.range ψ := fun ⟨q, hq⟩ => by
        have hreq : rof q = rof q₀ := congrArg Prod.fst (hq.trans hq₀.symm)
        have hceq : ClassGroup.mk K (Iof q) = ClassGroup.mk K (Iof q₀) := congrArg Prod.snd (hq.trans hq₀.symm)
        have hquot_one : ClassGroup.mk K (Iof q * (Iof q₀)⁻¹) = 1 := by rw [map_mul, map_inv, hceq, mul_inv_cancel]
        rw [ClassGroup.mk_def] at hquot_one
        change QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K))).range _ = 1 at hquot_one
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, MonoidHom.mem_range] at hquot_one
        obtain ⟨β', hβ'⟩ := hquot_one
        let eK : K ≃+* FractionRing (𝓞 K) := (IsLocalization.algEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))).toRingEquiv
        let β : Kˣ := Units.map eK.symm.toMonoidHom β'
        have hβ : ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) = spanSingleton (𝓞 K)⁰ (β : K) := by
          let cEq := canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K)); apply cEq.injective
          rw [canonicalEquiv_spanSingleton]
          have h1 : spanSingleton (𝓞 K)⁰ (β' : FractionRing (𝓞 K)) = cEq ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) := by
            simpa [coe_toPrincipalIdeal] using congrArg Units.val hβ'
          rw [← h1]; congr 1; exact (eK.apply_symm_apply _).symm
        let uK : Kˣ := pick q * (pick q₀)⁻¹ * (β ^ 2)⁻¹
        have hspan1 : spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
          have hJ_ne : (∏ w : S, p w.1 ^ ((rof q₀ w : ℕ) : ℤ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w.1)
          have hdiv : spanSingleton (𝓞 K)⁰ ((pick q * (pick q₀)⁻¹ : Kˣ) : K) = spanSingleton (𝓞 K)⁰ ((β : K) ^ 2) := by
            rw [← spanSingleton_pow, ← hβ, val_mul, val_inv_eq_inv_val, ← spanSingleton_mul_spanSingleton,
              ← spanSingleton_inv, hfac_of q, hreq, hfac_of q₀, mul_inv, mul_assoc, mul_left_comm (∏ w : S, _),
              ← mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one, val_mul, val_inv_eq_inv_val, mul_pow, inv_pow]
          rw [show (uK : K) = ((pick q * (pick q₀)⁻¹ : Kˣ) : K) * (((β : K) ^ 2)⁻¹) by simp [uK],
            ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv, hdiv,
            mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero))]
        have hmem1 : ∀ x : Kˣ, spanSingleton (𝓞 K)⁰ (x : K) = 1 → ∃ u : 𝓞 K, algebraMap (𝓞 K) K u = (x : K) := fun x hx =>
          (mem_one_iff (𝓞 K)⁰).mp (hx ▸ mem_spanSingleton_self (𝓞 K)⁰ (x : K))
        obtain ⟨uO, huO⟩ := hmem1 uK hspan1
        obtain ⟨vO, hvO⟩ := hmem1 uK⁻¹ (by rw [val_inv_eq_inv_val, ← spanSingleton_inv, hspan1, inv_one])
        have huv : uO * vO = 1 := IsFractionRing.injective (𝓞 K) K <| by
          rw [map_mul, map_one, huO, hvO, val_inv_eq_inv_val, mul_inv_cancel₀ uK.ne_zero]
        refine ⟨QuotientGroup.mk ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩, ?_⟩
        dsimp only [ψ, mapO]; rw [← hpick q₀, ← hpick q, map_mk, ← mk_mul, QuotientGroup.eq]
        refine ⟨β, Units.ext ?_⟩; change (β : K) ^ 2 = _
        have hu_eq : (Units.map (algebraMap (𝓞 K) K).toMonoidHom ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩ : K) = (uK : K) := huO
        simp only [val_mul, val_inv_eq_inv_val, hu_eq, uK, val_pow_eq_pow_val]; field_simp [β.ne_zero, (pick q₀).ne_zero]
      have : Finite (Set.range ψ) := Set.finite_range ψ
      exact Finite.of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hsub q⟩ : Set.range ψ))
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Set.range ψ => x.1) h))
    · rw [not_nonempty_iff] at hne; exact inferInstance
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv Φ)

lemma finite_sha2_short (F : Type) [Field F] [NumberField F] (A B : 𝓞 F)
    (hΔ : 4 * (A : F) ^ 3 + 27 * (B : F) ^ 2 ≠ 0) :
    Finite {x : (curve F (A : F) (B : F)).tateShafarevich // (2 : ℕ) • x = 0} := by
  let E := curve F (A : F) (B : F); let gR := E.galoisRepresentation
  let Sha2 := {x : E.tateShafarevich // (2 : ℕ) • x = 0}
  obtain ⟨R⟩ := exists_cubic_roots F (A : F) (B : F) hΔ
  let K : IntermediateField F (AC F) := adjoin F ({R.e₁, R.e₂, R.e₃} : Set (AC F))
  have : FiniteDimensional F K := finiteDimensional_adjoin fun y _ => (isAlgebraic F).isIntegral.isIntegral y
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have : NumberField K := ⟨⟩
  have he1K : R.e₁ ∈ K := subset_adjoin F _ (by simp)
  have he2K : R.e₂ ∈ K := subset_adjoin F _ (by simp)
  have he3K : R.e₃ ∈ K := subset_adjoin F _ (by simp)
  obtain ⟨Z, hZ_inj, hZ_cont⟩ := sha_two_torsion_to_cocycle F (A : F) (B : F) hΔ
  let GalF := Gal(AC F/F); let H := K.fixingSubgroup
  let Z' : Sha2 → GalF → gR := fun x σ => (Z x).z σ
  have hZ'_mul : ∀ x (σ τ : GalF), Z' x (σ * τ) = Z' x σ + gR.ρ σ (Z' x τ) := fun x => (Z x).mul
  have hZ_one : ∀ x, Z' x 1 = 0 := fun x => by have h1 := (Z x).mul 1 1; rw [mul_one, map_one] at h1; exact left_eq_add.mp h1
  have hquot_fin : Finite (GalF ⧸ H) := by
    let desc : (GalF ⧸ H) → (K →ₐ[F] AC F) :=
      Quotient.lift (fun σ : GalF => σ.toAlgHom.comp K.val) fun σ₁ σ₂ hrel => by
        ext x; have h1 : (σ₁⁻¹ * σ₂) (x : AC F) = (x : AC F) := (QuotientGroup.leftRel_apply.mp hrel) x
        change σ₁ (x : AC F) = σ₂ (x : AC F); simpa [AlgEquiv.mul_apply] using (congrArg σ₁ h1).symm
    refine Finite.of_injective desc fun q₁ q₂ hq => ?_
    obtain ⟨σ₁, rfl⟩ := mk_surjective q₁; obtain ⟨σ₂, rfl⟩ := mk_surjective q₂
    rw [QuotientGroup.eq]; intro x
    have hx : σ₁ (x : AC F) = σ₂ (x : AC F) := AlgHom.congr_fun hq x
    change σ₁⁻¹ (σ₂ (x : AC F)) = (x : AC F); rw [← hx]; exact σ₁.symm_apply_apply _
  let E2 := {T : gR // (2 : ℕ) • T = 0}
  have hE2_fin : Finite E2 := by
    let fE2 : E2 → Fin 4 := fun T => match (T.1 : (E⁄(AC F)).Point) with
      | .zero => 0 | .some x _ _ => if x = R.e₁ then 1 else if x = R.e₂ then 2 else 3
    refine Finite.of_injective fE2 fun T₁ T₂ h => Subtype.ext ?_
    rcases two_torsion_cases F (A : F) (B : F) R T₁.1 T₁.2 with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases two_torsion_cases F (A : F) (B : F) R T₂.1 T₂.2 with h2 | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    all_goals dsimp [fE2] at h; rw [h1, h2] at h; first
      | exact h1.trans h2.symm
      | (simp only [R.h12.symm, R.h13.symm, R.h23.symm, ↓reduceIte] at h; contradiction)
  let dK : K := algebraMap F K (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2)
  let dO : 𝓞 K := algebraMap (𝓞 F) (𝓞 K) (4 * A ^ 3 + 27 * B ^ 2)
  have hdO_cast : algebraMap (𝓞 K) K dO = dK := by
    change algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) _) = _
    rw [← algebraMap_apply (𝓞 F) (𝓞 K) K, algebraMap_apply (𝓞 F) F K]
    simp [dK, map_add, map_mul, map_pow, map_ofNat]
  have hdO_ne : dO ≠ 0 := fun h0 => hΔ <|
    (algebraMap F K).injective <| by change dK = algebraMap F K 0; rw [← hdO_cast, h0, map_zero, map_zero]
  have hS_fin : {w : Spec K | w.valuation K dK < 1}.Finite :=
    (finite_count_support K (Ideal.span {dO}) (by simp [hdO_ne])).subset fun w hw => by
      simp only [Set.mem_ofPred_eq] at hw; rw [← hdO_cast, valuation_lt_one_iff_dvd] at hw
      exact (Associates.count_ne_zero_iff_dvd (by simp [hdO_ne]) (Associates.irreducible_mk.mp w.associates_irreducible)).mpr hw
  let S := hS_fin.toFinset; let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))}
  have : Finite KS2 := finite_KS2 K S
  have hgood : ∀ w : Spec K, w ∉ S → w.valuation K dK = 1 := fun w hw =>
    le_antisymm (hdO_cast ▸ w.valuation_le_one dO) (not_lt.mp fun hlt => hw (hS_fin.mem_toFinset.mpr hlt))
  have hK_fix_E2 : ∀ (τ : H) (T : gR), (2 : ℕ) • T = 0 → gR.ρ τ.1 T = T :=
    fun τ => fix_two_torsion F (A : F) (B : F) R τ.1 ⟨τ.2 ⟨R.e₁, he1K⟩, τ.2 ⟨R.e₂, he2K⟩, τ.2 ⟨R.e₃, he3K⟩⟩
  have hkummer : ∀ (R' : RootTriple F (A : F) (B : F)), K = adjoin F ({R'.e₁, R'.e₂, R'.e₃} : Set (AC F)) →
      ∃ qOf : Sha2 → KS2, ∀ x₁ x₂, qOf x₁ = qOf x₂ → ∀ τ : H, chi1 F (A : F) (B : F) R'.e₁ (Z' x₁ τ.1) = chi1 F (A : F) (B : F) R'.e₁ (Z' x₂ τ.1) := by
    intro R' hK'
    let ψ : Sha2 → (H →* ℤˣ) := fun x =>
      { toFun := fun τ => chi1 F (A : F) (B : F) R'.e₁ (Z' x τ.1)
        map_one' := by change chi1 F (A : F) (B : F) R'.e₁ (Z' x 1) = 1; rw [hZ_one x]; rfl
        map_mul' := fun τ₁ τ₂ => by
          change chi1 F (A : F) (B : F) R'.e₁ (Z' x (τ₁.1 * τ₂.1)) =
            chi1 F (A : F) (B : F) R'.e₁ (Z' x τ₁.1) * chi1 F (A : F) (B : F) R'.e₁ (Z' x τ₂.1)
          rw [hZ'_mul x τ₁.1 τ₂.1, hK_fix_E2 τ₁ _ ((Z x).two τ₂.1)]
          exact chi1_add F (A : F) (B : F) hΔ R' ((Z x).two τ₁.1) ((Z x).two τ₂.1) }
    have hkum : ∀ x, ∃ (α : Kˣ) (s : (AC F)ˣ), (s : AC F) ^ 2 = (α : AC F) ∧
        ∀ τ : H, τ.1 (s : AC F) = ((ψ x τ : ℤ) : AC F) * (s : AC F) := fun x => by
      have : DiscreteTopology gR := ⟨rfl⟩
      exact quadratic_kummer F K (ψ x) <|
        (isOpen_discrete {T : gR | chi1 F (A : F) (B : F) R'.e₁ T = 1}).preimage ((hZ_cont x).comp continuous_subtype_val)
    let αOf := fun x => choose (hkum x); let sOf := fun x => choose (choose_spec (hkum x))
    have hs_sq : ∀ x, (sOf x : AC F) ^ 2 = (αOf x : AC F) := fun x => (choose_spec (choose_spec (hkum x))).1
    have hs_act : ∀ x (τ : H), τ.1 (sOf x : AC F) = chi1K F (A : F) (B : F) R'.e₁ ((Z x).z τ.1) * (sOf x : AC F) :=
      fun x τ => (choose_spec (choose_spec (hkum x))).2 τ
    refine ⟨fun x => ⟨QuotientGroup.mk (αOf x), fun α' hα' w hw => ?_⟩, fun x₁ x₂ hq τ => ?_⟩
    · obtain ⟨u, hu⟩ := local_even_valuation_step F R' K hK' (Z x) (αOf x) (sOf x) (hs_sq x) (hs_act x) w (hgood w hw)
      obtain ⟨β, hβ⟩ := QuotientGroup.eq.mp hα'.symm
      have heq : (α' : K) = (αOf x : K) * (β : K) ^ 2 := by
        simpa using congrArg Units.val (eq_mul_of_inv_mul_eq hβ.symm)
      rw [heq, map_mul, map_pow, hu, sq]; exact ⟨u * w.valuation K (β : K), (mul_mul_mul_comm _ _ _ _).symm⟩
    · obtain ⟨β, hβ⟩ := QuotientGroup.eq.mp (congrArg Subtype.val hq)
      have hα2 : (αOf x₂ : AC F) = (αOf x₁ : AC F) * (β : AC F) ^ 2 := by
        simpa using congrArg (fun u : Kˣ => ((u : K) : AC F)) (eq_mul_of_inv_mul_eq hβ.symm)
      have hsq : (sOf x₂ : AC F) ^ 2 = ((sOf x₁ : AC F) * (β : AC F)) ^ 2 := by rw [mul_pow, hs_sq, hs_sq, hα2]
      have hβ_fix : τ.1 (β : AC F) = (β : AC F) := τ.2 (β : K)
      have hne : (sOf x₁ : AC F) * (β : AC F) ≠ 0 := mul_ne_zero (sOf x₁).ne_zero (by exact_mod_cast β.ne_zero)
      apply Units.ext; exact_mod_cast (show chi1K F (A : F) (B : F) R'.e₁ (Z' x₁ τ.1) = chi1K F (A : F) (B : F) R'.e₁ (Z' x₂ τ.1) by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
          (have h1 := hs_act x₂ τ; rw [h] at h1; simp only [map_neg, map_mul, hs_act x₁ τ, hβ_fix] at h1)
        · exact mul_right_cancel₀ hne (by linear_combination h1)
        · exact mul_right_cancel₀ hne (by linear_combination -h1))
  let R2 : RootTriple F (A : F) (B : F) := ⟨R.e₂, R.e₁, R.e₃, R.h12.symm, R.h23, R.h13,
    by linear_combination R.hsum, by linear_combination R.hA, by linear_combination R.hB⟩
  obtain ⟨q1Of, hq1_inj⟩ := hkummer R rfl
  obtain ⟨q2Of, hq2_inj⟩ := hkummer R2
    (by dsimp [K, R2]; congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  let rep := fun c : GalF ⧸ H => choose (mk_surjective c)
  have hrep : ∀ c, QuotientGroup.mk (s := H) (rep c) = c := fun c => choose_spec (mk_surjective c)
  let Φ : Sha2 → ((GalF ⧸ H) → E2) × KS2 × KS2 := fun x => (fun c => ⟨Z' x (rep c), (Z x).two (rep c)⟩, q1Of x, q2Of x)
  refine Finite.of_injective Φ fun x₁ x₂ hΦ => hZ_inj <| funext fun σ => ?_
  let σ' : GalF := σ; let c := QuotientGroup.mk (s := H) σ'
  let τ : H := ⟨(rep c)⁻¹ * σ', by rw [← QuotientGroup.eq, hrep c]⟩
  have hσ_eq : σ' = rep c * τ.1 := by change σ' = rep c * ((rep c)⁻¹ * σ'); group
  have h1 : Z' x₁ (rep c) = Z' x₂ (rep c) := congrArg Subtype.val (congrFun (congrArg Prod.fst hΦ) c)
  have h2 : Z' x₁ τ.1 = Z' x₂ τ.1 := eq_of_chi1_eq F (A : F) (B : F) R ((Z x₁).two τ.1) ((Z x₂).two τ.1)
    (hq1_inj x₁ x₂ (congrArg (fun p => p.2.1) hΦ) τ) (hq2_inj x₁ x₂ (congrArg (fun p => p.2.2) hΦ) τ)
  change Z' x₁ σ' = Z' x₂ σ'; rw [hσ_eq, hZ'_mul x₁, hZ'_mul x₂, h1, h2]

theorem finite_sha2_nf
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  obtain ⟨C, A, B, hΔ, hCE⟩ := exists_short_integral_model K E
  exact finite_sha2_of_vc E C (hCE ▸ finite_sha2_short K A B hΔ)

end KS2AndMain

end OMA_Sha2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H2 :=
  OMA_Sha2.finite_sha2_nf
