import OMAStatements.S_mo_479597
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace Mo479597Proof

universe w v u

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open OMA.S_mo_479597

/-! ### Part 1: Up-to-refinements subobject and subquotient calculus in any abelian category -/

section SubobjectRefinements

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

private lemma factors_of_epi_comp {X W W' : 𝒜} (P : Subobject X) (π : W' ⟶ W) [Epi π]
    (x : W ⟶ X) (h : P.Factors (π ≫ x)) : P.Factors x := by
  have hzero : π ≫ (x ≫ cokernel.π P.arrow) = 0 := by
    rw [← assoc, ← P.factorThru_arrow (π ≫ x) h, assoc, cokernel.condition, comp_zero]
  rw [← comp_zero (f := π), cancel_epi π] at hzero
  obtain ⟨u, hu⟩ :=
    (ShortComplex.exact_cokernel P.arrow).lift' x hzero
  rw [← hu]
  exact Subobject.factors_comp_arrow u

private lemma pullback_factors_iff {X Y : 𝒜} (f : X ⟶ Y) (Q : Subobject Y)
    {W : 𝒜} (x : W ⟶ X) :
    ((Subobject.pullback f).obj Q).Factors x ↔ Q.Factors (x ≫ f) := by
  have hpb := Subobject.isPullback f Q
  constructor
  · intro hx
    rw [← ((Subobject.pullback f).obj Q).factorThru_arrow x hx, assoc, ← hpb.w, ← assoc]
    exact Subobject.factors_comp_arrow _
  · intro hx
    rw [← hpb.lift_snd (Q.factorThru (x ≫ f) hx) x (Q.factorThru_arrow (x ≫ f) hx)]
    exact Subobject.factors_comp_arrow _

private lemma inf_factors_iff {X : 𝒜} (P Q : Subobject X) {W : 𝒜} (x : W ⟶ X) :
    (P ⊓ Q).Factors x ↔ P.Factors x ∧ Q.Factors x :=
  Subobject.inf_factors x

private lemma factors_neg {X W : 𝒜} {P : Subobject X} {x : W ⟶ X} (hx : P.Factors x) :
    P.Factors (-x) := by
  rw [← P.factorThru_arrow x hx, ← neg_comp]
  exact Subobject.factors_comp_arrow (-(P.factorThru x hx))

private lemma factors_sub {X W : 𝒜} {P : Subobject X} {x y : W ⟶ X}
    (hx : P.Factors x) (hy : P.Factors y) : P.Factors (x - y) := by
  rw [sub_eq_add_neg]
  exact Subobject.factors_add x (-y) hx (factors_neg hy)

private lemma factors_sup_left {X W : 𝒜} {P Q : Subobject X} {x : W ⟶ X} (hx : P.Factors x) :
    (P ⊔ Q).Factors x :=
  Subobject.factors_of_le x le_sup_left hx

private lemma factors_sup_right {X W : 𝒜} {P Q : Subobject X} {x : W ⟶ X} (hx : Q.Factors x) :
    (P ⊔ Q).Factors x :=
  Subobject.factors_of_le x le_sup_right hx

private lemma factors_sup_add {X W : 𝒜} {P Q : Subobject X} {x y : W ⟶ X}
    (hx : P.Factors x) (hy : Q.Factors y) : (P ⊔ Q).Factors (x + y) :=
  Subobject.factors_add x y (factors_sup_left hx) (factors_sup_right hy)

private lemma sup_factors_up_to_refinements {X W : 𝒜} (P Q : Subobject X) (x : W ⟶ X)
    (hx : (P ⊔ Q).Factors x) :
    ∃ (W' : 𝒜) (π : W' ⟶ W) (_ : Epi π) (a b : W' ⟶ X),
      P.Factors a ∧ Q.Factors b ∧ π ≫ x = a + b := by
  have hle : P ⊔ Q ≤ imageSubobject (biprod.desc P.arrow Q.arrow) := by
    refine sup_le ?_ ?_
    · apply Subobject.le_of_factors
      have hf := imageSubobject_factors_comp_self (biprod.desc P.arrow Q.arrow) biprod.inl
      rwa [biprod.inl_desc] at hf
    · apply Subobject.le_of_factors
      have hf := imageSubobject_factors_comp_self (biprod.desc P.arrow Q.arrow) biprod.inr
      rwa [biprod.inr_desc] at hf
  have hx' := Subobject.factors_of_le x hle hx
  let u := (imageSubobject (biprod.desc P.arrow Q.arrow)).factorThru x hx'
  have hu : u ≫ (imageSubobject (biprod.desc P.arrow Q.arrow)).arrow = x :=
    Subobject.factorThru_arrow _ _ _
  obtain ⟨W', π, hπ, s, hs⟩ :=
    surjective_up_to_refinements_of_epi (factorThruImageSubobject (biprod.desc P.arrow Q.arrow)) u
  refine ⟨W', π, hπ, (s ≫ biprod.fst) ≫ P.arrow, (s ≫ biprod.snd) ≫ Q.arrow,
    Subobject.factors_comp_arrow _, Subobject.factors_comp_arrow _, ?_⟩
  rw [← hu, ← assoc, hs, assoc, imageSubobject_arrow_comp]
  have hid : s = s ≫ biprod.fst ≫ biprod.inl + s ≫ biprod.snd ≫ biprod.inr := by
    rw [← comp_add, biprod.total, comp_id]
  conv_lhs => rw [hid]
  simp only [add_comp, assoc, biprod.inl_desc, biprod.inr_desc]

private lemma imageSubobject_factors_of {X Y W : 𝒜} (P : Subobject X) (f : X ⟶ Y)
    (p : W ⟶ X) (hp : P.Factors p) : (imageSubobject (P.arrow ≫ f)).Factors (p ≫ f) := by
  rw [← P.factorThru_arrow p hp, assoc]
  exact imageSubobject_factors_comp_self (P.arrow ≫ f) (P.factorThru p hp)

private lemma imageSubobject_factors_up_to_refinements {X Y W : 𝒜} (P : Subobject X) (f : X ⟶ Y)
    (y : W ⟶ Y) (hy : (imageSubobject (P.arrow ≫ f)).Factors y) :
    ∃ (W' : 𝒜) (π : W' ⟶ W) (_ : Epi π) (p : W' ⟶ X), P.Factors p ∧ p ≫ f = π ≫ y := by
  let u := (imageSubobject (P.arrow ≫ f)).factorThru y hy
  have hu : u ≫ (imageSubobject (P.arrow ≫ f)).arrow = y := Subobject.factorThru_arrow _ _ _
  obtain ⟨W', π, hπ, v, hv⟩ :=
    surjective_up_to_refinements_of_epi (factorThruImageSubobject (P.arrow ≫ f)) u
  refine ⟨W', π, hπ, v ≫ P.arrow, Subobject.factors_comp_arrow v, ?_⟩
  rw [assoc, ← imageSubobject_arrow_comp (P.arrow ≫ f), ← assoc, ← hv, assoc, hu]

/-- Subquotient `V / (V ∩ U)` of an object `X : 𝒜`. -/
private noncomputable def subq {X : 𝒜} (V U : Subobject X) : 𝒜 :=
  cokernel (Subobject.ofLE (V ⊓ U) V inf_le_left)

/-- Canonical projection `V ⟶ V / (V ∩ U)`. -/
private noncomputable def subqπ {X : 𝒜} (V U : Subobject X) : (V : 𝒜) ⟶ subq V U :=
  cokernel.π (Subobject.ofLE (V ⊓ U) V inf_le_left)

private instance subqπ_epi {X : 𝒜} (V U : Subobject X) : Epi (subqπ V U) :=
  coequalizer.π_epi

private lemma subqπ_eq_zero_iff {X W : 𝒜} (V U : Subobject X) (v : W ⟶ (V : 𝒜)) :
    v ≫ subqπ V U = 0 ↔ U.Factors (v ≫ V.arrow) := by
  constructor
  · intro hv
    have hex : (ShortComplex.mk (Subobject.ofLE (V ⊓ U) V inf_le_left) (subqπ V U)
        (cokernel.condition _)).Exact := ShortComplex.exact_cokernel _
    rw [ShortComplex.exact_iff_exact_up_to_refinements] at hex
    obtain ⟨W', π, hπ, a, ha⟩ := hex v hv
    dsimp at a ha
    have hfac : U.Factors (π ≫ v ≫ V.arrow) := by
      rw [← assoc, ha, assoc, Subobject.ofLE_arrow]
      exact ((inf_factors_iff V U _).1 (Subobject.factors_comp_arrow a)).2
    exact factors_of_epi_comp U π (v ≫ V.arrow) hfac
  · intro hU
    have hVU : (V ⊓ U).Factors (v ≫ V.arrow) :=
      (inf_factors_iff V U _).2 ⟨Subobject.factors_comp_arrow v, hU⟩
    have heq : v = (V ⊓ U).factorThru (v ≫ V.arrow) hVU ≫
        Subobject.ofLE (V ⊓ U) V inf_le_left := by
      rw [← cancel_mono V.arrow, assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    have h0 : v ≫ cokernel.π (Subobject.ofLE (V ⊓ U) V inf_le_left) = 0 := by
      rw [heq, assoc, cokernel.condition, comp_zero]
    exact h0

/-- Induced morphism `V / (V ∩ U) ⟶ V' / (V' ∩ U')` from `f : X ⟶ Y`. -/
private noncomputable def subqMap {X Y : 𝒜} {V U : Subobject X} {V' U' : Subobject Y}
    (f : X ⟶ Y) (hV : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V.Factors x → V'.Factors (x ≫ f))
    (hU : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V.Factors x → U.Factors x → U'.Factors (x ≫ f)) :
    subq V U ⟶ subq V' U' :=
  cokernel.desc (Subobject.ofLE (V ⊓ U) V inf_le_left)
    (V'.factorThru (V.arrow ≫ f) (hV V.arrow V.factors_self) ≫ subqπ V' U')
    (by
      rw [← assoc, subqπ_eq_zero_iff, assoc, Subobject.factorThru_arrow, ← assoc,
        Subobject.ofLE_arrow]
      have hself := (inf_factors_iff V U _).1 (V ⊓ U).factors_self
      exact hU _ hself.1 hself.2)

private lemma subqπ_subqMap {X Y : 𝒜} {V U : Subobject X} {V' U' : Subobject Y}
    (f : X ⟶ Y) (hV : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V.Factors x → V'.Factors (x ≫ f))
    (hU : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V.Factors x → U.Factors x → U'.Factors (x ≫ f))
    {W : 𝒜} (v : W ⟶ (V : 𝒜)) (v' : W ⟶ (V' : 𝒜))
    (hvv' : v ≫ V.arrow ≫ f = v' ≫ V'.arrow) :
    v ≫ subqπ V U ≫ subqMap f hV hU = v' ≫ subqπ V' U' := by
  have hdesc : subqπ V U ≫ subqMap f hV hU =
      V'.factorThru (V.arrow ≫ f) (hV V.arrow V.factors_self) ≫ subqπ V' U' :=
    cokernel.π_desc _ _ _
  rw [hdesc, ← assoc]
  congr 1
  rw [← cancel_mono V'.arrow, assoc, Subobject.factorThru_arrow, hvv']

private lemma subqMap_comm {X₁ X₂ Y₁ Y₂ : 𝒜}
    {V₁ U₁ : Subobject X₁} {V₂ U₂ : Subobject X₂}
    {W₁ T₁ : Subobject Y₁} {W₂ T₂ : Subobject Y₂}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ Y₂) (c : X₁ ⟶ Y₁) (d : Y₁ ⟶ Y₂) (hcomm : a ≫ b = c ≫ d)
    (hVa : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₁), V₁.Factors x → V₂.Factors (x ≫ a))
    (hUa : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₁), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ a))
    (hVb : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₂), V₂.Factors x → W₂.Factors (x ≫ b))
    (hUb : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₂), V₂.Factors x → U₂.Factors x → T₂.Factors (x ≫ b))
    (hVc : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₁), V₁.Factors x → W₁.Factors (x ≫ c))
    (hUc : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ X₁), V₁.Factors x → U₁.Factors x → T₁.Factors (x ≫ c))
    (hVd : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ Y₁), W₁.Factors x → W₂.Factors (x ≫ d))
    (hUd : ∀ ⦃Z : 𝒜⦄ (x : Z ⟶ Y₁), W₁.Factors x → T₁.Factors x → T₂.Factors (x ≫ d)) :
    subqMap (V := V₁) (U := U₁) (V' := V₂) (U' := U₂) a hVa hUa ≫
        subqMap (V := V₂) (U := U₂) (V' := W₂) (U' := T₂) b hVb hUb =
      subqMap (V := V₁) (U := U₁) (V' := W₁) (U' := T₁) c hVc hUc ≫
        subqMap (V := W₁) (U := T₁) (V' := W₂) (U' := T₂) d hVd hUd := by
  rw [← cancel_epi (subqπ V₁ U₁)]
  let v₂ := V₂.factorThru (V₁.arrow ≫ a) (hVa V₁.arrow V₁.factors_self)
  let w₁ := W₁.factorThru (V₁.arrow ≫ c) (hVc V₁.arrow V₁.factors_self)
  let w₂ := W₂.factorThru ((v₂ ≫ V₂.arrow) ≫ b) (hVb _ (Subobject.factors_comp_arrow v₂))
  have h₁ := subqπ_subqMap a hVa hUa (𝟙 (V₁ : 𝒜)) v₂
    (by rw [id_comp, Subobject.factorThru_arrow])
  have h₂ := subqπ_subqMap b hVb hUb v₂ w₂ (by rw [Subobject.factorThru_arrow, assoc])
  have h₃ := subqπ_subqMap c hVc hUc (𝟙 (V₁ : 𝒜)) w₁
    (by rw [id_comp, Subobject.factorThru_arrow])
  have h₄ := subqπ_subqMap d hVd hUd w₁ w₂ (by
    rw [Subobject.factorThru_arrow, Subobject.factorThru_arrow_assoc,
      Subobject.factorThru_arrow, assoc, assoc, hcomm])
  rw [id_comp] at h₁ h₃
  rw [← assoc, h₁, assoc, h₂, ← assoc, h₃, assoc, h₄]

private lemma subqMap_comp_eq_zero {X Y Z : 𝒜}
    {V₁ U₁ : Subobject X} {V₂ U₂ : Subobject Y} {V₃ U₃ : Subobject Z}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hVf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ f))
    (hUf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ f))
    (hVg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → V₃.Factors (y ≫ g))
    (hUg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₂.Factors y → U₃.Factors (y ≫ g))
    (h0 : U₃.Factors (V₁.arrow ≫ f ≫ g)) :
    subqMap (V := V₁) (U := U₁) (V' := V₂) (U' := U₂) f hVf hUf ≫
      subqMap (V := V₂) (U := U₂) (V' := V₃) (U' := U₃) g hVg hUg = 0 := by
  rw [← cancel_epi (subqπ V₁ U₁), comp_zero]
  let v₂ := V₂.factorThru (V₁.arrow ≫ f) (hVf V₁.arrow V₁.factors_self)
  let v₃ := V₃.factorThru ((v₂ ≫ V₂.arrow) ≫ g) (hVg _ (Subobject.factors_comp_arrow v₂))
  have h₁ := subqπ_subqMap f hVf hUf (𝟙 (V₁ : 𝒜)) v₂
    (by rw [id_comp, Subobject.factorThru_arrow])
  have h₂ := subqπ_subqMap g hVg hUg v₂ v₃ (by rw [Subobject.factorThru_arrow, assoc])
  rw [id_comp] at h₁
  rw [← assoc, h₁, assoc, h₂, subqπ_eq_zero_iff, Subobject.factorThru_arrow,
    Subobject.factorThru_arrow, assoc]
  exact h0

private lemma subqMap_mono {X : 𝒜} {V₁ U₁ V₂ U₂ : Subobject X}
    (hV : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ 𝟙 X))
    (hU : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ 𝟙 X))
    (hback : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₂.Factors x → U₁.Factors x) :
    Mono (subqMap (𝟙 X) hV hU) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro W a ha
  obtain ⟨W', π, hπ, v, hv⟩ := surjective_up_to_refinements_of_epi (subqπ V₁ U₁) a
  rw [← cancel_epi π, comp_zero, hv]
  have hv' : V₂.Factors (v ≫ V₁.arrow) := by simpa using hV _ (Subobject.factors_comp_arrow v)
  have hcomm := subqπ_subqMap (𝟙 X) hV hU v (V₂.factorThru _ hv')
    (by simp [Subobject.factorThru_arrow])
  have hz : V₂.factorThru (v ≫ V₁.arrow) hv' ≫ subqπ V₂ U₂ = 0 := by
    rw [← hcomm, ← assoc, ← hv, assoc, ha, comp_zero]
  rw [subqπ_eq_zero_iff, Subobject.factorThru_arrow] at hz
  rw [subqπ_eq_zero_iff]
  exact hback _ (Subobject.factors_comp_arrow v) hz

private lemma subqMap_epi {X : 𝒜} {V₁ U₁ V₂ U₂ : Subobject X}
    (hV : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ 𝟙 X))
    (hU : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ 𝟙 X))
    (hsurj : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₂.Factors x →
      ∃ (W' : 𝒜) (π : W' ⟶ W) (_ : Epi π) (x₁ u₂ : W' ⟶ X),
        V₁.Factors x₁ ∧ U₂.Factors u₂ ∧ π ≫ x = x₁ + u₂) :
    Epi (subqMap (𝟙 X) hV hU) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro W y
  obtain ⟨W₁, π₁, hπ₁, v₂, hv₂⟩ := surjective_up_to_refinements_of_epi (subqπ V₂ U₂) y
  obtain ⟨W₂, π₂, hπ₂, x₁, u₂, hx₁, hu₂, hsum⟩ :=
    hsurj (v₂ ≫ V₂.arrow) (Subobject.factors_comp_arrow v₂)
  refine ⟨W₂, π₂ ≫ π₁, epi_comp π₂ π₁, V₁.factorThru x₁ hx₁ ≫ subqπ V₁ U₁, ?_⟩
  have hx₁₂ : V₂.Factors x₁ := by simpa using hV x₁ hx₁
  rw [assoc, hv₂, ← assoc, assoc (V₁.factorThru x₁ hx₁),
    subqπ_subqMap (𝟙 X) hV hU (V₁.factorThru x₁ hx₁) (V₂.factorThru x₁ hx₁₂)
      (by simp [Subobject.factorThru_arrow])]
  rw [← sub_eq_zero, ← sub_comp, subqπ_eq_zero_iff, sub_comp, Subobject.factorThru_arrow,
    assoc, hsum, add_sub_cancel_left]
  exact hu₂

private lemma subqMap_comp_eq {X Y Z : 𝒜}
    {V₁ U₁ : Subobject X} {V₂ U₂ : Subobject Y} {V₃ U₃ : Subobject Z}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hVf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ f))
    (hUf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ f))
    (hVg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → V₃.Factors (y ≫ g))
    (hUg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₂.Factors y → U₃.Factors (y ≫ g))
    (hVfg : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₃.Factors (x ≫ (f ≫ g)))
    (hUfg : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₃.Factors (x ≫ (f ≫ g))) :
    subqMap f hVf hUf ≫ subqMap g hVg hUg = subqMap (f ≫ g) hVfg hUfg := by
  rw [← cancel_epi (subqπ V₁ U₁)]
  let v₂ := V₂.factorThru (V₁.arrow ≫ f) (hVf V₁.arrow V₁.factors_self)
  let v₃ := V₃.factorThru (V₁.arrow ≫ (f ≫ g)) (hVfg V₁.arrow V₁.factors_self)
  have h₁ : 𝟙 (V₁ : 𝒜) ≫ subqπ V₁ U₁ ≫ subqMap f hVf hUf = v₂ ≫ subqπ V₂ U₂ :=
    subqπ_subqMap f hVf hUf (𝟙 _) v₂ (by simp [v₂, Subobject.factorThru_arrow])
  have h₂ : v₂ ≫ subqπ V₂ U₂ ≫ subqMap g hVg hUg = v₃ ≫ subqπ V₃ U₃ :=
    subqπ_subqMap g hVg hUg v₂ v₃ (by simp [v₂, v₃, Subobject.factorThru_arrow])
  have h₃ : 𝟙 (V₁ : 𝒜) ≫ subqπ V₁ U₁ ≫ subqMap (f ≫ g) hVfg hUfg = v₃ ≫ subqπ V₃ U₃ :=
    subqπ_subqMap (f ≫ g) hVfg hUfg (𝟙 _) v₃ (by simp [v₃, Subobject.factorThru_arrow])
  rw [id_comp] at h₁ h₃
  rw [← assoc, h₁, assoc, h₂, h₃]

private lemma subqMap_eq_zero {X Y : 𝒜} {V₁ U₁ : Subobject X} {V₂ U₂ : Subobject Y}
    (f : X ⟶ Y) (hVf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ f))
    (hUf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ f))
    (hz : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₂.Factors (x ≫ f)) :
    subqMap f hVf hUf = 0 := by
  rw [← cancel_epi (subqπ V₁ U₁), comp_zero]
  let v₂ := V₂.factorThru (V₁.arrow ≫ f) (hVf V₁.arrow V₁.factors_self)
  have h₁ := subqπ_subqMap f hVf hUf (𝟙 _) v₂ (by simp [v₂, Subobject.factorThru_arrow])
  rw [id_comp] at h₁
  rw [h₁, subqπ_eq_zero_iff, Subobject.factorThru_arrow]
  exact hz V₁.arrow V₁.factors_self

private lemma subqMap_exact {X Y Z : 𝒜}
    {V₁ U₁ : Subobject X} {V₂ U₂ : Subobject Y} {V₃ U₃ : Subobject Z}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hVf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ f))
    (hUf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ f))
    (hVg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → V₃.Factors (y ≫ g))
    (hUg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₂.Factors y → U₃.Factors (y ≫ g))
    (hw : subqMap f hVf hUf ≫ subqMap g hVg hUg = 0)
    (hex : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₃.Factors (y ≫ g) →
      ∃ (W' : 𝒜) (π : W' ⟶ W) (_ : Epi π) (x : W' ⟶ X) (u₂ : W' ⟶ Y),
        V₁.Factors x ∧ U₂.Factors u₂ ∧ π ≫ y = x ≫ f + u₂) :
    (ShortComplex.mk (subqMap f hVf hUf) (subqMap g hVg hUg) hw).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro W b hb
  obtain ⟨W₁, π₁, hπ₁, v₂, hv₂⟩ := surjective_up_to_refinements_of_epi (subqπ V₂ U₂) b
  have hvg : V₃.Factors (v₂ ≫ V₂.arrow ≫ g) :=
    by simpa [assoc] using hVg _ (Subobject.factors_comp_arrow v₂)
  have hg0 : V₃.factorThru (v₂ ≫ V₂.arrow ≫ g) hvg ≫ subqπ V₃ U₃ = 0 := by
    rw [← subqπ_subqMap g hVg hUg v₂ _ (by simp [Subobject.factorThru_arrow]),
      ← assoc, ← hv₂, assoc, hb, comp_zero]
  rw [subqπ_eq_zero_iff, Subobject.factorThru_arrow] at hg0
  obtain ⟨W₂, π₂, hπ₂, x, u₂, hx, hu₂, hsum⟩ :=
    hex (v₂ ≫ V₂.arrow) (Subobject.factors_comp_arrow v₂) (by simpa [assoc] using hg0)
  refine ⟨W₂, π₂ ≫ π₁, epi_comp π₂ π₁, V₁.factorThru x hx ≫ subqπ V₁ U₁, ?_⟩
  have hxf : V₂.Factors (x ≫ f) := hVf x hx
  rw [assoc, hv₂, ← assoc, assoc (V₁.factorThru x hx),
    subqπ_subqMap f hVf hUf (V₁.factorThru x hx) (V₂.factorThru (x ≫ f) hxf)
      (by simp [Subobject.factorThru_arrow])]
  rw [← sub_eq_zero, ← sub_comp, subqπ_eq_zero_iff, sub_comp, assoc, hsum,
    Subobject.factorThru_arrow, add_sub_cancel_left]
  exact hu₂

end SubobjectRefinements

/-! ### Part 2: Column filtration properties and spectral sequence subobject identities -/

section ColumnFiltration

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
variable (C : HomologicalComplex₂ 𝒜 (ComplexShape.up ℤ) (ComplexShape.up ℤ))
variable [C.HasTotal (ComplexShape.up ℤ)]
variable [∀ p n : ℤ, HasCoproduct fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))]

private instance specEπ_epi (r p q : ℤ) : Epi (specEπ C r p q) :=
  coequalizer.π_epi

private lemma specEπ_eq_zero_iff (r p q : ℤ) {W : 𝒜} (v : W ⟶ (specZ C r p q : 𝒜)) :
    v ≫ specEπ C r p q = 0 ↔ (specD C r p q).Factors (v ≫ (specZ C r p q).arrow) :=
  subqπ_eq_zero_iff (specZ C r p q) (specD C r p q) v

private lemma subqMap_comp_zero {X Y Z : 𝒜}
    {V₁ U₁ : Subobject X} {V₂ U₂ : Subobject Y} {V₃ U₃ : Subobject Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (hVf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ f))
    (hUf : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ f))
    (hVg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → V₃.Factors (y ≫ g))
    (hUg : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₂.Factors y → U₃.Factors (y ≫ g)) :
    subqMap f hVf hUf ≫ subqMap g hVg hUg = 0 := by
  rw [← cancel_epi (subqπ V₁ U₁), comp_zero]
  let v₂ := V₂.factorThru (V₁.arrow ≫ f) (hVf V₁.arrow V₁.factors_self)
  have h₁ := subqπ_subqMap f hVf hUf (𝟙 (V₁ : 𝒜)) v₂ (by simp [v₂, Subobject.factorThru_arrow])
  have h₂ := subqπ_subqMap g hVg hUg v₂ 0 (by simp [v₂, assoc, hfg])
  rw [id_comp] at h₁
  rw [← assoc, h₁, assoc, h₂, zero_comp]

private lemma colFilt_le {p p' : ℤ} (hp : p ≤ p') (n : ℤ) :
    colFilt C p' n ≤ colFilt C p n := by
  let s : ℕ := (p' - p).toNat
  have hs : p + (s : ℤ) = p' := by omega
  have hidx : ∀ k : ℕ, p' + (k : ℤ) = p + (Nat.cast (s + k) : ℤ) := by
    intro k; rw [Nat.cast_add]; omega
  let lift :
      (∐ fun k : ℕ => (C.X (p' + (k : ℤ))).X (n - (p' + (k : ℤ)))) ⟶
        (∐ fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))) :=
    Sigma.desc fun k =>
      (C.XXIsoOfEq _ _ _ (hidx k) (congrArg (fun t => n - t) (hidx k))).hom ≫
        Sigma.ι (fun j : ℕ => (C.X (p + (j : ℤ))).X (n - (p + (j : ℤ)))) (s + k)
  have hfac : lift ≫ colFiltMap C p n = colFiltMap C p' n := by
    ext k
    dsimp only [lift, colFiltMap]
    rw [Sigma.ι_desc_assoc, assoc, Sigma.ι_desc, Sigma.ι_desc]
    exact C.XXIsoOfEq_hom_ιTotal (ComplexShape.up ℤ) (hidx k)
      (congrArg (fun t => n - t) (hidx k)) n (add_sub_cancel _ n)
  apply Subobject.le_of_factors
  refine factors_of_epi_comp (colFilt C p n) (factorThruImageSubobject (colFiltMap C p' n)) _ ?_
  dsimp [colFilt]
  rw [imageSubobject_arrow_comp, ← hfac]
  exact imageSubobject_factors_comp_self (colFiltMap C p n) lift

private lemma colFilt_d {p n n' : ℤ} {W : 𝒜} (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n)
    (hx : (colFilt C p n).Factors x) :
    (colFilt C p n').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d n n') := by
  by_cases hnn' : n + 1 = n'
  · have hmap :
        ∃ lift :
          (∐ fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))) ⟶
            (∐ fun k : ℕ => (C.X (p + (k : ℤ))).X (n' - (p + (k : ℤ)))),
          colFiltMap C p n ≫ (C.total (ComplexShape.up ℤ)).d n n' =
            lift ≫ colFiltMap C p n' := by
      let f₁ : ∀ k : ℕ,
          (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ))) ⟶
            (∐ fun j : ℕ => (C.X (p + (j : ℤ))).X (n' - (p + (j : ℤ)))) := fun k =>
        ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (p + (k : ℤ), n - (p + (k : ℤ))) •
          ((C.d (p + (k : ℤ)) (p + ((k + 1 : ℕ) : ℤ))).f (n - (p + (k : ℤ))) ≫
            (C.XXIsoOfEq _ _ _ rfl
              (show n - (p + (k : ℤ)) = n' - (p + (Nat.cast (k + 1) : ℤ)) by
                rw [Nat.cast_add]; push_cast; omega)).hom ≫
            Sigma.ι (fun j : ℕ => (C.X (p + (j : ℤ))).X (n' - (p + (j : ℤ)))) (k + 1))
      let f₂ : ∀ k : ℕ,
          (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ))) ⟶
            (∐ fun j : ℕ => (C.X (p + (j : ℤ))).X (n' - (p + (j : ℤ)))) := fun k =>
        ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (p + (k : ℤ), n - (p + (k : ℤ))) •
          ((C.X (p + (k : ℤ))).d (n - (p + (k : ℤ))) (n' - (p + (k : ℤ))) ≫
            Sigma.ι (fun j : ℕ => (C.X (p + (j : ℤ))).X (n' - (p + (j : ℤ)))) k)
      refine ⟨Sigma.desc fun k => f₁ k + f₂ k, ?_⟩
      ext k
      simp only [colFiltMap, Sigma.ι_desc_assoc, Sigma.ι_desc, add_comp,
        Linear.units_smul_comp, assoc, f₁, f₂]
      change C.ιTotal (ComplexShape.up ℤ) (p + (k : ℤ)) (n - (p + (k : ℤ))) n _ ≫
          (C.D₁ (ComplexShape.up ℤ) n n' + C.D₂ (ComplexShape.up ℤ) n n') = _
      rw [comp_add, C.ι_D₁, C.ι_D₂,
        C.d₁_eq (ComplexShape.up ℤ)
          (show (p + (k : ℤ)) + 1 = p + ((k + 1 : ℕ) : ℤ) by push_cast; ring)
          (n - (p + (k : ℤ))) n'
          (by change (p + ((k + 1 : ℕ) : ℤ)) + (n - (p + (k : ℤ))) = n'; push_cast; omega),
        C.d₂_eq (ComplexShape.up ℤ) (p + (k : ℤ))
          (show (n - (p + (k : ℤ))) + 1 = n' - (p + (k : ℤ)) by omega)
          n' (by change (p + (k : ℤ)) + (n' - (p + (k : ℤ))) = n'; omega)]
      congr 1
      · congr 2
        exact (C.XXIsoOfEq_hom_ιTotal (ComplexShape.up ℤ) rfl _ n'
          (add_sub_cancel _ n')).symm
    obtain ⟨lift, hlift⟩ := hmap
    let u := (colFilt C p n).factorThru x hx
    have hu : u ≫ (colFilt C p n).arrow = x := Subobject.factorThru_arrow _ _ _
    obtain ⟨W', π, hπ, s, hs⟩ :=
      surjective_up_to_refinements_of_epi (factorThruImageSubobject (colFiltMap C p n)) u
    refine factors_of_epi_comp (colFilt C p n') π _ ?_
    have hrew : π ≫ x ≫ (C.total (ComplexShape.up ℤ)).d n n' =
        (s ≫ lift) ≫ colFiltMap C p n' := by
      calc π ≫ x ≫ (C.total (ComplexShape.up ℤ)).d n n'
          = (π ≫ u) ≫ (colFilt C p n).arrow ≫ (C.total (ComplexShape.up ℤ)).d n n' := by
            rw [← hu]; simp only [assoc]
        _ = s ≫ (factorThruImageSubobject (colFiltMap C p n) ≫
              (imageSubobject (colFiltMap C p n)).arrow) ≫
              (C.total (ComplexShape.up ℤ)).d n n' := by
            dsimp [colFilt] at u hs ⊢
            rw [hs]; simp only [assoc]
        _ = (s ≫ lift) ≫ colFiltMap C p n' := by
            rw [imageSubobject_arrow_comp, hlift, assoc]
    rw [hrew]
    exact imageSubobject_factors_comp_self (colFiltMap C p n') (s ≫ lift)
  · rw [(C.total (ComplexShape.up ℤ)).shape n n' hnn', comp_zero]
    exact Subobject.factors_zero

private lemma colFilt_mono {p p' n : ℤ} (hp : p ≤ p') {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (colFilt C p' n).Factors x) :
    (colFilt C p n).Factors x :=
  Subobject.factors_of_le x (colFilt_le C hp n) hx

private lemma specZN_factors_iff (r p n : ℤ) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) :
    (specZN C r p n).Factors x ↔
      (colFilt C p n).Factors x ∧
        (colFilt C (p + r) (n + 1)).Factors (x ≫ (C.total (ComplexShape.up ℤ)).d n (n + 1)) := by
  dsimp [specZN]
  rw [inf_factors_iff, pullback_factors_iff]

private lemma specZN_factors_d (r p n n' : ℤ) (hn : n + 1 = n') {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specZN C r p n).Factors x) :
    (colFilt C (p + r) n').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d n n') := by
  subst hn
  exact ((specZN_factors_iff C r p n x).1 hx).2

private lemma specZN_factors_of (r p n n' : ℤ) (hn : n + 1 = n') {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n)
    (h₁ : (colFilt C p n).Factors x)
    (h₂ : (colFilt C (p + r) n').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d n n')) :
    (specZN C r p n).Factors x := by
  subst hn
  exact (specZN_factors_iff C r p n x).2 ⟨h₁, h₂⟩

private lemma specZN_mono {r r' p p' n : ℤ} (hp : p ≤ p') (hpr : p + r ≤ p' + r') {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specZN C r' p' n).Factors x) :
    (specZN C r p n).Factors x := by
  rw [specZN_factors_iff] at hx ⊢
  exact ⟨colFilt_mono C hp x hx.1, colFilt_mono C hpr _ hx.2⟩

private lemma specBN_factors_of (r p n m : ℤ) (hm : m = n - 1) {W : 𝒜}
    (y : W ⟶ (C.total (ComplexShape.up ℤ)).X m)
    (hy : (colFilt C (p - r + 1) m).Factors y)
    (hdy : (colFilt C p n).Factors (y ≫ (C.total (ComplexShape.up ℤ)).d m n)) :
    (specBN C r p n).Factors (y ≫ (C.total (ComplexShape.up ℤ)).d m n) := by
  subst hm
  dsimp [specBN]
  exact (inf_factors_iff _ _ _).2 ⟨hdy, imageSubobject_factors_of _ _ y hy⟩

private lemma specBN_factors_elim (r p n m : ℤ) (hm : m = n - 1) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specBN C r p n).Factors x) :
    ∃ (W' : 𝒜) (π : W' ⟶ W) (_ : Epi π) (y : W' ⟶ (C.total (ComplexShape.up ℤ)).X m),
      (specZN C (r - 1) (p - r + 1) m).Factors y ∧
        y ≫ (C.total (ComplexShape.up ℤ)).d m n = π ≫ x := by
  subst hm
  dsimp [specBN] at hx
  obtain ⟨hfp, him⟩ := (inf_factors_iff _ _ _).1 hx
  obtain ⟨W', π, hπ, y, hy, hdy⟩ := imageSubobject_factors_up_to_refinements _ _ x him
  refine ⟨W', π, hπ, y, ?_, hdy⟩
  refine specZN_factors_of C (r - 1) (p - r + 1) (n - 1) n (by omega) y hy ?_
  have heq : p - r + 1 + (r - 1) = p := by omega
  rw [heq, hdy]
  exact Subobject.factors_of_factors_right π hfp

private lemma specBN_d_eq_zero (r p n n' : ℤ) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specBN C r p n).Factors x) :
    x ≫ (C.total (ComplexShape.up ℤ)).d n n' = 0 := by
  obtain ⟨W', π, hπ, y, _, hdy⟩ := specBN_factors_elim C r p n (n - 1) rfl x hx
  rw [← cancel_epi π, comp_zero, ← assoc, ← hdy, assoc, HomologicalComplex.d_comp_d, comp_zero]

private lemma specBN_to_specZN (r s p n : ℤ) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specBN C r p n).Factors x) :
    (specZN C s p n).Factors x := by
  rw [specZN_factors_iff]
  refine ⟨((inf_factors_iff _ _ _).1 hx).1, ?_⟩
  rw [specBN_d_eq_zero C r p n (n + 1) x hx]
  exact Subobject.factors_zero

private lemma specBN_mono {r r' p p' n : ℤ} (hp : p ≤ p') (hpr : p - r ≤ p' - r') {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n) (hx : (specBN C r' p' n).Factors x) :
    (specBN C r p n).Factors x := by
  obtain ⟨W', π, hπ, y, hy, hdy⟩ := specBN_factors_elim C r' p' n (n - 1) rfl x hx
  refine factors_of_epi_comp (specBN C r p n) π x ?_
  rw [← hdy]
  refine specBN_factors_of C r p n (n - 1) rfl y
    (colFilt_mono C (by omega) y ((specZN_factors_iff C _ _ _ y).1 hy).1) ?_
  rw [hdy]
  exact Subobject.factors_of_factors_right π
    (colFilt_mono C hp x ((inf_factors_iff _ _ _).1 hx).1)

private lemma specZ_d_to_specZ {r p q p' q' : ℤ} (hp : p' = p + r) (hn : p + q + 1 = p' + q')
    {W : 𝒜} (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q))
    (hx : (specZ C r p q).Factors x) :
    (specZ C r p' q').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) := by
  rw [specZN_factors_iff]
  refine ⟨hp ▸ specZN_factors_d C r p (p + q) (p' + q') hn x hx, ?_⟩
  rw [assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact Subobject.factors_zero

private lemma specD_d_to_specD {r p q p' q' : ℤ} (hp : p' = p + r) (hn : p + q + 1 = p' + q')
    {W : 𝒜} (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q))
    (_ : (specZ C r p q).Factors x) (hD : (specD C r p q).Factors x) :
    (specD C r p' q').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) := by
  obtain ⟨W', π, hπ, a, b, ha, hb, hsum⟩ :=
    sup_factors_up_to_refinements (specZN C (r - 1) (p + 1) (p + q)) (specBN C r p (p + q)) x hD
  refine factors_of_epi_comp (specD C r p' q') π _ ?_
  rw [← assoc, hsum, add_comp, specBN_d_eq_zero C r p (p + q) (p' + q') b hb, add_zero]
  apply factors_sup_right
  refine specBN_factors_of C r p' (p' + q') (p + q) (by omega) a ?_ ?_
  · have heq : p' - r + 1 = p + 1 := by omega
    rw [heq]
    exact ((specZN_factors_iff C _ _ _ a).1 ha).1
  · have heq : p + 1 + (r - 1) = p' := by omega
    exact heq ▸ specZN_factors_d C (r - 1) (p + 1) (p + q) (p' + q') hn a ha

/-- Explicit differential `d_r : E_r^{p, q} ⟶ E_r^{p', q'}` (`p' = p + r`, `q' = q - r + 1`). -/
private noncomputable def mkSpecDiff {r p q p' q' : ℤ}
    (hp : p' = p + r) (hn : p + q + 1 = p' + q') :
    specE C r p q ⟶ specE C r p' q' :=
  subqMap ((C.total (ComplexShape.up ℤ)).d (p + q) (p' + q'))
    (fun _ x hx => specZ_d_to_specZ C hp hn x hx)
    (fun _ x hx hD => specD_d_to_specD C hp hn x hx hD)

private lemma mkSpecDiff_isSpecDiff {r p q p' q' : ℤ}
    (hp : p' = p + r) (hn : p + q + 1 = p' + q') :
    IsSpecDiff C r p q p' q' (mkSpecDiff C hp hn) := by
  intro W z z' hzz'
  exact subqπ_subqMap ((C.total (ComplexShape.up ℤ)).d (p + q) (p' + q'))
    (fun _ x hx => specZ_d_to_specZ C hp hn x hx)
    (fun _ x hx hD => specD_d_to_specD C hp hn x hx hD) z z' hzz'

private lemma isSpecDiff_unique {r p q p' q' : ℤ}
    (hp : p' = p + r) (hn : p + q + 1 = p' + q')
    {δ : specE C r p q ⟶ specE C r p' q'} (hδ : IsSpecDiff C r p q p' q' δ) :
    δ = mkSpecDiff C hp hn := by
  rw [← cancel_epi (specEπ C r p q)]
  have hz' : (specZ C r p' q').Factors
      ((specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) :=
    specZ_d_to_specZ C hp hn _ (specZ C r p q).factors_self
  let z' := (specZ C r p' q').factorThru _ hz'
  have h₁ := hδ (specZ C r p q : 𝒜) (𝟙 _) z' (by simp [z', Subobject.factorThru_arrow])
  have h₂ := mkSpecDiff_isSpecDiff C hp hn (specZ C r p q : 𝒜) (𝟙 _) z'
    (by simp [z', Subobject.factorThru_arrow])
  simpa using h₁.trans h₂.symm

/-! ### Part 3: Canonical `r`-th page complex and `(r + 1)`-th page cohomology isomorphism -/

private lemma pAt_succ (r p₀ m : ℤ) : pAt r p₀ (m + 1) = pAt r p₀ m + r := by
  dsimp [pAt]; ring

private lemma pqAt_succ (r p₀ q₀ m : ℤ) :
    pAt r p₀ m + qAt r q₀ m + 1 = pAt r p₀ (m + 1) + qAt r q₀ (m + 1) := by
  dsimp [pAt, qAt]; ring

private lemma pAt_adj (r p₀ m : ℤ) :
    pAt r (p₀ + 1) (m + 1) = pAt r p₀ m + (r + 1) := by
  dsimp [pAt]; ring

private lemma pqAt_adj (r p₀ q₀ m : ℤ) :
    pAt r p₀ m + qAt r q₀ m + 1 = pAt r (p₀ + 1) (m + 1) + qAt r (q₀ - 1) (m + 1) := by
  dsimp [pAt, qAt]; ring

/-- General cochain complex constructor from objects `X m` and differentials `δ m : X m ⟶ X (m+1)`
satisfying `δ m ≫ δ (m + 1) = 0`. -/
private noncomputable def mkCochain (X : ℤ → 𝒜) (δ : ∀ m : ℤ, X m ⟶ X (m + 1))
    (hδ : ∀ m : ℤ, δ m ≫ δ (m + 1) = 0) : CochainComplex 𝒜 ℤ where
  X := X
  d i j := if h : i + 1 = j then δ i ≫ eqToHom (congrArg X h) else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    subst hij hjk
    simp [hδ i]

private lemma mkCochain_d (X : ℤ → 𝒜) (δ : ∀ m : ℤ, X m ⟶ X (m + 1))
    (hδ : ∀ m : ℤ, δ m ≫ δ (m + 1) = 0) (m : ℤ) :
    (mkCochain X δ hδ).d m (m + 1) = δ m := by
  simp [mkCochain]

/-- Canonical `r`-th page cochain complex through `(p₀, q₀)`. -/
private noncomputable def stdPageComplex (r p₀ q₀ : ℤ) : CochainComplex 𝒜 ℤ :=
  mkCochain (fun m => specE C r (pAt r p₀ m) (qAt r q₀ m))
    (fun m => mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m))
    (fun _ => subqMap_comp_zero _ _ (HomologicalComplex.d_comp_d _ _ _ _) _ _ _ _)

private lemma stdPageComplex_d (r p₀ q₀ m : ℤ) :
    (stdPageComplex C r p₀ q₀).d m (m + 1) =
      mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) := by
  simp [stdPageComplex, mkCochain]

private lemma specD_of_eqToHom {r p₁ p₂ n₁ n₂ : ℤ} (hp : p₁ = p₂) (hn : n₁ = n₂) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n₁)
    (hx : (specZN C (r - 1) (p₂ + 1) n₂ ⊔ specBN C r p₂ n₂).Factors
      (x ≫ eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X hn))) :
    (specZN C (r - 1) (p₁ + 1) n₁ ⊔ specBN C r p₁ n₁).Factors x := by
  subst hp hn; simpa using hx

private lemma specZN_eqToHom {r p₁ p₂ n₁ n₂ : ℤ} (hp : p₁ = p₂) (hn : n₁ = n₂) {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X n₁) (hx : (specZN C r p₁ n₁).Factors x) :
    (specZN C r p₂ n₂).Factors
      (x ≫ eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X hn)) := by
  subst hp hn; simpa using hx

private lemma d_eqToHom_comm (T : CochainComplex 𝒜 ℤ) {a₁ a₂ b₁ b₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    eqToHom (congrArg T.X ha) ≫ T.d a₂ b₂ = T.d a₁ b₁ ≫ eqToHom (congrArg T.X hb) := by
  subst ha hb; simp

private noncomputable def stdPageIso (r p₀ q₀ m : ℤ) :
    specE C r (pAt r p₀ m) (qAt r q₀ m) ≅ (stdPageComplex C r p₀ q₀).X m :=
  Iso.refl _

private lemma stdPageComplex_isPageComplex (r p₀ q₀ : ℤ) :
    IsPageComplex C r p₀ q₀ (stdPageComplex C r p₀ q₀) (stdPageIso C r p₀ q₀) := by
  intro m W z z' hz
  have hid :
      (stdPageIso C r p₀ q₀ m).hom ≫ (stdPageComplex C r p₀ q₀).d m (m + 1) ≫
        (stdPageIso C r p₀ q₀ (m + 1)).inv =
      mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) := by
    rw [stdPageComplex_d]
    exact (id_comp _).trans (comp_id _)
  rw [hid]
  exact mkSpecDiff_isSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) W z z' hz

/-- Cochain isomorphism from `stdPageComplex` to any complex satisfying `IsPageComplex`. -/
private noncomputable def isoOfIsPageComplex {r p₀ q₀ : ℤ} {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ m : ℤ, specE C r (pAt r p₀ m) (qAt r q₀ m) ≅ K.X m}
    (hK : IsPageComplex C r p₀ q₀ K eK) : stdPageComplex C r p₀ q₀ ≅ K :=
  HomologicalComplex.Hom.isoOfComponents eK (by
    rintro i j (rfl : i + 1 = j)
    have heq := isSpecDiff_unique C (pAt_succ r p₀ i) (pqAt_succ r p₀ q₀ i) (hK i)
    change (eK i).hom ≫ K.d i (i + 1) =
      (stdPageComplex C r p₀ q₀).d i (i + 1) ≫ (eK (i + 1)).hom
    rw [stdPageComplex_d]
    change (eK i).hom ≫ K.d i (i + 1) =
      mkSpecDiff C (pAt_succ r p₀ i) (pqAt_succ r p₀ q₀ i) ≫ (eK (i + 1)).hom
    rw [← heq, assoc, assoc, Iso.inv_hom_id, comp_id])

private noncomputable def mkNextPageCycles {r p₀ q₀ : ℤ} (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK) :
    (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) : 𝒜) ⟶ K.cycles m :=
  K.liftCycles
    (Subobject.ofLE (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m))
        (specZ C r (pAt r p₀ m) (qAt r q₀ m))
        (Subobject.le_of_factors
          (specZN_mono C le_rfl (by omega) _
            (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m)).factors_self)) ≫
      specEπ C r (pAt r p₀ m) (qAt r q₀ m) ≫ (eK m).hom)
    (m + 1) (by simp)
    (by
      let p := pAt r p₀ m
      let q := qAt r q₀ m
      let p₁ := pAt r p₀ (m + 1)
      let q₁ := qAt r q₀ (m + 1)
      have h := isSpecDiff_unique C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) (hK m)
      have hd_eq : (eK m).hom ≫ K.d m (m + 1) =
          mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) ≫ (eK (m + 1)).hom := by
        rw [← h, assoc, assoc, Iso.inv_hom_id, comp_id]
      rw [assoc, assoc, hd_eq, ← cancel_mono (eK (m + 1)).inv]
      simp only [assoc, Iso.hom_inv_id, comp_id, zero_comp]
      have hz' : (specZ C r p₁ q₁).Factors
          ((specZ C (r + 1) p q).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) :=
        specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _
          (specZN_mono C le_rfl (by omega) _ (specZ C (r + 1) p q).factors_self)
      rw [mkSpecDiff_isSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _ _
        ((specZ C r p₁ q₁).factorThru _ hz')
        (by rw [Subobject.factorThru_arrow, ← assoc, Subobject.ofLE_arrow])]
      rw [specEπ_eq_zero_iff, Subobject.factorThru_arrow]
      apply factors_sup_left
      refine specZN_factors_of C (r - 1) (p₁ + 1) (p₁ + q₁) (p₁ + q₁ + 1) rfl _ ?_ ?_
      · have hp₁ : p₁ + 1 = p + (r + 1) := by dsimp [p₁, p, pAt]; ring
        rw [hp₁]
        exact specZN_factors_d C (r + 1) p (p + q) (p₁ + q₁) (pqAt_succ r p₀ q₀ m) _
          (specZ C (r + 1) p q).factors_self
      · rw [assoc, HomologicalComplex.d_comp_d, comp_zero]
        exact Subobject.factors_zero)

private lemma mkNextPageCycles_cond {r p₀ q₀ : ℤ} (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK) :
    Subobject.ofLE
        (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ⊓ specD C (r + 1) (pAt r p₀ m) (qAt r q₀ m))
        (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m)) inf_le_left ≫
      (mkNextPageCycles C m hK ≫ K.homologyπ m) = 0 := by
  let p := pAt r p₀ m
  let q := qAt r q₀ m
  let pm := pAt r p₀ (m - 1)
  let qm := qAt r q₀ (m - 1)
  have hself := (inf_factors_iff _ _ _).1
    (specZ C (r + 1) p q ⊓ specD C (r + 1) p q).factors_self
  have hselfD : (specZN C r (p + 1) (p + q) ⊔ specBN C (r + 1) p (p + q)).Factors
      (specZ C (r + 1) p q ⊓ specD C (r + 1) p q).arrow := by
    simpa [specD] using hself.2
  obtain ⟨W', π, hπ, a, b, ha, hb, hsum⟩ :=
    sup_factors_up_to_refinements (specZN C r (p + 1) (p + q)) (specBN C (r + 1) p (p + q)) _
      hselfD
  have hpm_tot : pm + qm = p + q - 1 := by dsimp [p, q, pm, qm, pAt, qAt]; ring
  obtain ⟨W'', π', hπ', y, hy, hdy⟩ :=
    specBN_factors_elim C (r + 1) p (p + q) (pm + qm) hpm_tot b hb
  have : Epi (π' ≫ π) := epi_comp π' π
  rw [← cancel_epi (π' ≫ π), comp_zero]
  have hyZ : (specZ C r pm qm).Factors y :=
    specZN_mono C (by dsimp [pm, p, pAt]; ring_nf; omega)
      (by dsimp [pm, p, pAt]; ring_nf; omega) y hy
  let vy : W'' ⟶ K.X (m - 1) :=
    (specZ C r pm qm).factorThru y hyZ ≫ specEπ C r pm qm ≫ (eK (m - 1)).hom
  have hsp : pAt r p₀ m = pAt r p₀ (m - 1) + r := by dsimp [pAt]; ring
  have hsn : pAt r p₀ (m - 1) + qAt r q₀ (m - 1) + 1 = pAt r p₀ m + qAt r q₀ m := by
    dsimp [pAt, qAt]; ring
  have hd_prev : (eK (m - 1)).hom ≫ K.d (m - 1) m =
      mkSpecDiff C hsp hsn ≫ (eK m).hom := by
    have hm1 : m - 1 + 1 = m := by omega
    have hprev : IsSpecDiff C r pm qm p q ((eK (m - 1)).hom ≫ K.d (m - 1) m ≫ (eK m).inv) := by
      have h0 := hK (m - 1)
      have hgen : ∀ (k : ℤ), (m - 1) + 1 = k →
          IsSpecDiff C r (pAt r p₀ (m - 1)) (qAt r q₀ (m - 1)) (pAt r p₀ k) (qAt r q₀ k)
            ((eK (m - 1)).hom ≫ K.d (m - 1) k ≫ (eK k).inv) := by
        rintro _ rfl; exact h0
      exact hgen m hm1
    have huniq := isSpecDiff_unique C hsp hsn hprev
    rw [← huniq, assoc, assoc, Iso.inv_hom_id, comp_id]
  have hlift : (π' ≫ π) ≫
      Subobject.ofLE (specZ C (r + 1) p q ⊓ specD C (r + 1) p q) (specZ C (r + 1) p q)
        inf_le_left ≫ mkNextPageCycles C m hK =
      vy ≫ K.toCycles (m - 1) m := by
    rw [← cancel_mono (K.iCycles m), assoc, assoc, assoc, mkNextPageCycles,
      HomologicalComplex.liftCycles_i, assoc, HomologicalComplex.toCycles_i]
    dsimp [vy]
    rw [assoc, assoc, hd_prev]
    have hby : (specZ C r p q).Factors (π' ≫ b) := by
      rw [← hdy]
      exact specZ_d_to_specZ C (show p = pm + r by dsimp [p, pm, pAt]; ring)
        (show pm + qm + 1 = p + q by dsimp [p, q, pm, qm, pAt, qAt]; ring) y hyZ
    rw [← assoc (specEπ C r pm qm), ← assoc ((specZ C r pm qm).factorThru y hyZ),
      mkSpecDiff_isSpecDiff C _ _ _ _ ((specZ C r p q).factorThru (π' ≫ b) hby)
        (by rw [Subobject.factorThru_arrow, ← assoc, Subobject.factorThru_arrow, hdy])]
    simp only [← assoc]
    congr 1
    rw [← sub_eq_zero, ← sub_comp]
    apply (subqπ_eq_zero_iff (specZ C r p q) (specD C r p q) _).2
    rw [sub_comp, Subobject.factorThru_arrow, assoc, assoc, assoc,
      Subobject.ofLE_arrow, Subobject.ofLE_arrow, hsum, comp_add,
      add_sub_cancel_right]
    exact factors_sup_left
      (Subobject.factors_of_factors_right π' (specZN_mono C le_rfl (by omega) a ha))
  have h1 : (π' ≫ π) ≫ Subobject.ofLE (specZ C (r + 1) p q ⊓ specD C (r + 1) p q)
        (specZ C (r + 1) p q) inf_le_left ≫ mkNextPageCycles C m hK ≫ K.homologyπ m =
      (vy ≫ K.toCycles (m - 1) m) ≫ K.homologyπ m := by
    simpa only [assoc] using congrArg (· ≫ K.homologyπ m) hlift
  rw [assoc vy, HomologicalComplex.toCycles_comp_homologyπ, comp_zero] at h1
  exact h1

/-- Canonical comparison map `E_{r + 1}^{p_m, q_m} ⟶ H^m(K)` for an `r`-th page complex `K`. -/
private noncomputable def mkNextPageHom {r p₀ q₀ : ℤ} (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK) :
    specE C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ⟶ K.homology m :=
  cokernel.desc _ (mkNextPageCycles C m hK ≫ K.homologyπ m) (mkNextPageCycles_cond C m hK)

private lemma mkNextPageHom_spec {r p₀ q₀ : ℤ} (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK)
    (W : 𝒜)
    (z₁ : W ⟶ (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) : 𝒜))
    (z₀ : W ⟶ (specZ C r (pAt r p₀ m) (qAt r q₀ m) : 𝒜))
    (c : W ⟶ K.cycles m)
    (hz : z₁ ≫ (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m)).arrow =
      z₀ ≫ (specZ C r (pAt r p₀ m) (qAt r q₀ m)).arrow)
    (hc : c ≫ K.iCycles m = z₀ ≫ specEπ C r (pAt r p₀ m) (qAt r q₀ m) ≫ (eK m).hom) :
    z₁ ≫ specEπ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ≫ mkNextPageHom C m hK =
      c ≫ K.homologyπ m := by
  change z₁ ≫ cokernel.π _ ≫ cokernel.desc _ _ _ = c ≫ K.homologyπ m
  rw [cokernel.π_desc, ← assoc]
  congr 1
  have hle : specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ≤
      specZ C r (pAt r p₀ m) (qAt r q₀ m) :=
    Subobject.le_of_factors (specZN_mono C le_rfl (by omega) _
      (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m)).factors_self)
  have hsub : z₁ ≫ Subobject.ofLE (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m))
      (specZ C r (pAt r p₀ m) (qAt r q₀ m)) hle = z₀ := by
    rw [← cancel_mono (specZ C r (pAt r p₀ m) (qAt r q₀ m)).arrow, assoc, Subobject.ofLE_arrow, hz]
  rw [← cancel_mono (K.iCycles m), assoc, mkNextPageCycles, HomologicalComplex.liftCycles_i, hc]
  simp only [← assoc, hsub]

private lemma mkNextPageHom_isIso {r p₀ q₀ : ℤ} (hr : 0 ≤ r) (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK) : IsIso (mkNextPageHom C m hK) := by
  let p := pAt r p₀ m
  let q := qAt r q₀ m
  let p₁ := pAt r p₀ (m + 1)
  let q₁ := qAt r q₀ (m + 1)
  let pm := pAt r p₀ (m - 1)
  let qm := qAt r q₀ (m - 1)
  have hd_eq : (eK m).hom ≫ K.d m (m + 1) =
      mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) ≫ (eK (m + 1)).hom := by
    have h := isSpecDiff_unique C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) (hK m)
    rw [← h, assoc, assoc, Iso.inv_hom_id, comp_id]
  have hd_prev : (eK (m - 1)).hom ≫ K.d (m - 1) m =
      mkSpecDiff C (show p = pm + r by dsimp [p, pm, pAt]; ring)
        (show pm + qm + 1 = p + q by dsimp [p, q, pm, qm, pAt, qAt]; ring) ≫ (eK m).hom := by
    have hm1 : m - 1 + 1 = m := by omega
    have hprev : IsSpecDiff C r pm qm p q ((eK (m - 1)).hom ≫ K.d (m - 1) m ≫ (eK m).inv) := by
      have h0 := hK (m - 1)
      have hgen : ∀ (k : ℤ), (m - 1) + 1 = k →
          IsSpecDiff C r (pAt r p₀ (m - 1)) (qAt r q₀ (m - 1)) (pAt r p₀ k) (qAt r q₀ k)
            ((eK (m - 1)).hom ≫ K.d (m - 1) k ≫ (eK k).inv) := by
        rintro _ rfl; exact h0
      exact hgen m hm1
    have hu := isSpecDiff_unique C (show p = pm + r by dsimp [p, pm, pAt]; ring)
      (show pm + qm + 1 = p + q by dsimp [p, q, pm, qm, pAt, qAt]; ring) hprev
    rw [← hu, assoc, assoc, Iso.inv_hom_id, comp_id]
  have hmono : Mono (mkNextPageHom C m hK) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W a ha
    obtain ⟨W₁, π₁, hπ₁, z₁, hz₁⟩ :=
      surjective_up_to_refinements_of_epi (specEπ C (r + 1) p q) a
    have hz₀ : (specZ C r p q).Factors (z₁ ≫ (specZ C (r + 1) p q).arrow) :=
      specZN_mono C le_rfl (by omega) _ (Subobject.factors_comp_arrow z₁)
    let z₀ := (specZ C r p q).factorThru _ hz₀
    have hcoc : (z₀ ≫ specEπ C r p q ≫ (eK m).hom) ≫ K.d m (m + 1) = 0 := by
      rw [assoc, assoc, hd_eq, ← cancel_mono (eK (m + 1)).inv]
      simp only [assoc, Iso.hom_inv_id, comp_id, zero_comp]
      have hz' : (specZ C r p₁ q₁).Factors
          (z₀ ≫ (specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
        rw [← assoc]
        exact specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _
          (Subobject.factors_comp_arrow z₀)
      rw [mkSpecDiff_isSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _ z₀
        ((specZ C r p₁ q₁).factorThru _ hz') (by rw [Subobject.factorThru_arrow])]
      rw [specEπ_eq_zero_iff, Subobject.factorThru_arrow, ← assoc, Subobject.factorThru_arrow]
      apply factors_sup_left
      refine specZN_factors_of C (r - 1) (p₁ + 1) (p₁ + q₁) (p₁ + q₁ + 1) rfl _ ?_ ?_
      · have hp₁ : p₁ + 1 = p + (r + 1) := by dsimp [p₁, p, pAt]; ring
        rw [hp₁]
        exact specZN_factors_d C (r + 1) p (p + q) (p₁ + q₁) (pqAt_succ r p₀ q₀ m) _
          (Subobject.factors_comp_arrow z₁)
      · rw [assoc, HomologicalComplex.d_comp_d, comp_zero]; exact Subobject.factors_zero
    let c := K.liftCycles _ (m + 1) (by simp) hcoc
    have hc0 : c ≫ K.homologyπ m = 0 := by
      rw [← mkNextPageHom_spec C m hK W₁ z₁ z₀ c
        (by rw [Subobject.factorThru_arrow]) (HomologicalComplex.liftCycles_i _ _ _ _ _),
        ← assoc, ← hz₁, assoc, ha, comp_zero]
    obtain ⟨W₂, π₂, hπ₂, xprev, hxprev⟩ :=
      (K.comp_homologyπ_eq_zero_iff_up_to_refinements (m - 1) m (by simp) c).1 hc0
    obtain ⟨W₃, π₃, hπ₃, zprev, hzprev⟩ :=
      surjective_up_to_refinements_of_epi (specEπ C r pm qm) (xprev ≫ (eK (m - 1)).inv)
    have hdiff : (π₃ ≫ π₂) ≫ z₀ ≫ specEπ C r p q =
        zprev ≫ specEπ C r pm qm ≫
          mkSpecDiff C (show p = pm + r by dsimp [p, pm, pAt]; ring)
            (show pm + qm + 1 = p + q by dsimp [p, q, pm, qm, pAt, qAt]; ring) := by
      rw [← cancel_mono (eK m).hom]
      calc ((π₃ ≫ π₂) ≫ z₀ ≫ specEπ C r p q) ≫ (eK m).hom
          = π₃ ≫ (π₂ ≫ c) ≫ K.iCycles m := by simp [c, assoc]
        _ = π₃ ≫ xprev ≫ K.d (m - 1) m := by
            rw [hxprev, assoc, HomologicalComplex.toCycles_i]
        _ = (π₃ ≫ xprev ≫ (eK (m - 1)).inv) ≫ (eK (m - 1)).hom ≫ K.d (m - 1) m := by
            simp [assoc]
        _ = _ := by rw [hzprev, hd_prev]; simp [assoc]
    have hdzp : (specZ C r p q).Factors
        (zprev ≫ (specZ C r pm qm).arrow ≫
          (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) := by
      rw [← assoc]
      exact specZ_d_to_specZ C (show p = pm + r by dsimp [p, pm, pAt]; ring)
        (show pm + qm + 1 = p + q by dsimp [p, q, pm, qm, pAt, qAt]; ring) _
        (Subobject.factors_comp_arrow zprev)
    rw [mkSpecDiff_isSpecDiff C _ _ _ _ ((specZ C r p q).factorThru _ hdzp)
      (by simp [Subobject.factorThru_arrow])] at hdiff
    have hsub : (specD C r p q).Factors
        ((π₃ ≫ π₂) ≫ z₁ ≫ (specZ C (r + 1) p q).arrow -
          zprev ≫ (specZ C r pm qm).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) := by
      have h0 : ((π₃ ≫ π₂) ≫ z₀ - (specZ C r p q).factorThru _ hdzp) ≫
          subqπ (specZ C r p q) (specD C r p q) = 0 := by
        rw [sub_comp, assoc]
        exact sub_eq_zero.2 hdiff
      rw [subqπ_eq_zero_iff, sub_comp, assoc, Subobject.factorThru_arrow,
        Subobject.factorThru_arrow] at h0
      exact h0
    obtain ⟨W₄, π₄, hπ₄, v, b, hv, hb, hvbsum⟩ :=
      sup_factors_up_to_refinements (specZN C (r - 1) (p + 1) (p + q)) (specBN C r p (p + q)) _
        hsub
    have hD1 : (specD C (r + 1) p q).Factors
        ((π₄ ≫ π₃ ≫ π₂) ≫ z₁ ≫ (specZ C (r + 1) p q).arrow) := by
      have hdecomp : (π₄ ≫ π₃ ≫ π₂) ≫ z₁ ≫ (specZ C (r + 1) p q).arrow =
          v + (b + π₄ ≫ zprev ≫ (specZ C r pm qm).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) := by
        have := congrArg (· + π₄ ≫ zprev ≫ (specZ C r pm qm).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) hvbsum
        simp only [comp_sub, sub_add_cancel, assoc] at this
        simpa [add_assoc, assoc] using this
      have hb1 : (specBN C (r + 1) p (p + q)).Factors b :=
        specBN_mono C le_rfl (by omega) b hb
      have hdy1 : (specBN C (r + 1) p (p + q)).Factors
          (π₄ ≫ zprev ≫ (specZ C r pm qm).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) := by
        have h1 := specBN_factors_of C (r + 1) p (p + q) (pm + qm)
          (by dsimp [p, q, pm, qm, pAt, qAt]; ring)
          ((π₄ ≫ zprev) ≫ (specZ C r pm qm).arrow)
          (by
            have heq : p - (r + 1) + 1 = pm := by dsimp [p, pm, pAt]; ring
            rw [heq]
            exact Subobject.factors_of_factors_right (π₄ ≫ zprev)
              ((specZN_factors_iff C _ _ _ _).1 (specZ C r pm qm).factors_self).1)
          (by
            have h2 := Subobject.factors_of_factors_right π₄
              (specZN_factors_d C r pm (pm + qm) (p + q)
                (by dsimp [p, q, pm, qm, pAt, qAt]; ring) _
                (Subobject.factors_comp_arrow zprev))
            have heq : pm + r = p := by dsimp [p, pm, pAt]; ring
            rw [heq] at h2
            simpa only [assoc] using h2)
        simpa only [assoc] using h1
      have hbtot : (specBN C (r + 1) p (p + q)).Factors
          (b + π₄ ≫ zprev ≫ (specZ C r pm qm).arrow ≫
            (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) :=
        Subobject.factors_add _ _ hb1 hdy1
      have hv1 : (specZN C r (p + 1) (p + q)).Factors v := by
        refine specZN_factors_of C r (p + 1) (p + q) (p + q + 1) rfl v
          ((specZN_factors_iff C _ _ _ v).1 hv).1 ?_
        have hveq : v = (π₄ ≫ π₃ ≫ π₂) ≫ z₁ ≫ (specZ C (r + 1) p q).arrow -
            (b + π₄ ≫ zprev ≫ (specZ C r pm qm).arrow ≫
              (C.total (ComplexShape.up ℤ)).d (pm + qm) (p + q)) := by
          rw [hdecomp, add_sub_cancel_right]
        rw [hveq, sub_comp, specBN_d_eq_zero C (r + 1) p (p + q) (p + q + 1) _ hbtot, sub_zero,
          assoc, assoc]
        have heq : p + 1 + r = p + (r + 1) := by omega
        rw [heq]
        simpa only [assoc] using Subobject.factors_of_factors_right ((π₄ ≫ π₃ ≫ π₂) ≫ z₁)
          ((specZN_factors_iff C _ _ _ _).1 (specZ C (r + 1) p q).factors_self).2
      have hv1' : (specZN C (r + 1 - 1) (p + 1) (p + q)).Factors v := by simpa using hv1
      rw [hdecomp]
      exact factors_sup_add hv1' hbtot
    rw [← cancel_epi π₁, comp_zero, hz₁]
    change z₁ ≫ subqπ _ _ = 0
    rw [subqπ_eq_zero_iff]
    have : Epi (π₃ ≫ π₂) := epi_comp π₃ π₂
    have : Epi (π₄ ≫ π₃ ≫ π₂) := epi_comp π₄ (π₃ ≫ π₂)
    exact factors_of_epi_comp (specD C (r + 1) p q) (π₄ ≫ π₃ ≫ π₂) _ hD1
  have hepi : Epi (mkNextPageHom C m hK) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro W y
    obtain ⟨W₁, π₁, hπ₁, x, hxd, hxy⟩ :=
      K.eq_liftCycles_homologyπ_up_to_refinements y (m + 1) (by simp)
    obtain ⟨W₂, π₂, hπ₂, z₀, hz₀⟩ :=
      surjective_up_to_refinements_of_epi (specEπ C r p q) (x ≫ (eK m).inv)
    have hdz₀ : (specZ C r p₁ q₁).Factors
        (z₀ ≫ (specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
      rw [← assoc]
      exact specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _
        (Subobject.factors_comp_arrow z₀)
    have hdzD : (specD C r p₁ q₁).Factors
        (z₀ ≫ (specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
      have h0 : (specZ C r p₁ q₁).factorThru _ hdz₀ ≫
          subqπ (specZ C r p₁ q₁) (specD C r p₁ q₁) = 0 := by
        change _ ≫ specEπ C r p₁ q₁ = 0
        rw [← mkSpecDiff_isSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _ z₀ _
          (by rw [Subobject.factorThru_arrow]), ← cancel_mono (eK (m + 1)).hom, zero_comp,
          assoc, assoc, ← hd_eq, ← assoc, ← assoc, ← hz₀]
        simp [assoc, hxd]
      rwa [subqπ_eq_zero_iff, Subobject.factorThru_arrow] at h0
    obtain ⟨W₃, π₃, hπ₃, u, b, hu, hb, hubsum⟩ :=
      sup_factors_up_to_refinements (specZN C (r - 1) (p₁ + 1) (p₁ + q₁)) (specBN C r p₁ (p₁ + q₁))
        _ hdzD
    obtain ⟨W₄, π₄, hπ₄, w, hw, hdw⟩ :=
      specBN_factors_elim C r p₁ (p₁ + q₁) (p + q)
        (by have := pqAt_succ r p₀ q₀ m; omega) b hb
    have hwp : p₁ - r + 1 = p + 1 := by dsimp [p₁, p, pAt]; ring
    rw [hwp] at hw
    let cand : W₄ ⟶ (C.total (ComplexShape.up ℤ)).X (p + q) :=
      (π₄ ≫ π₃) ≫ z₀ ≫ (specZ C r p q).arrow - w
    have hcand : (specZ C (r + 1) p q).Factors cand := by
      refine specZN_factors_of C (r + 1) p (p + q) (p₁ + q₁) (pqAt_succ r p₀ q₀ m) cand ?_ ?_
      · exact factors_sub
          (by
            rw [← assoc]
            exact Subobject.factors_of_factors_right ((π₄ ≫ π₃) ≫ z₀)
              ((specZN_factors_iff C _ _ _ _).1 (specZ C r p q).factors_self).1)
          (colFilt_mono C (by omega) w ((specZN_factors_iff C _ _ _ w).1 hw).1)
      · dsimp [cand]
        rw [sub_comp, hdw]
        have hcalc2 : ((π₄ ≫ π₃) ≫ z₀ ≫ (specZ C r p q).arrow) ≫
              (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) - π₄ ≫ b = π₄ ≫ u := by
          calc ((π₄ ≫ π₃) ≫ z₀ ≫ (specZ C r p q).arrow) ≫
                (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) - π₄ ≫ b
              = π₄ ≫ (π₃ ≫ z₀ ≫ (specZ C r p q).arrow ≫
                  (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) - π₄ ≫ b := by
                simp only [assoc]
            _ = π₄ ≫ u := by rw [hubsum, comp_add, add_sub_cancel_right]
        rw [hcalc2]
        have hp₁ : p + (r + 1) = p₁ + 1 := by dsimp [p₁, p, pAt]; ring
        rw [hp₁]
        exact Subobject.factors_of_factors_right π₄
          ((specZN_factors_iff C _ _ _ u).1 hu).1
    have hcand₀ : (specZ C r p q).Factors cand := specZN_mono C le_rfl (by omega) cand hcand
    let z₁ := (specZ C (r + 1) p q).factorThru cand hcand
    let z₀' := (specZ C r p q).factorThru cand hcand₀
    have heqπ : z₀' ≫ specEπ C r p q ≫ (eK m).hom = (π₄ ≫ π₃ ≫ π₂) ≫ x := by
      have hw0 : z₀' ≫ specEπ C r p q = (π₄ ≫ π₃) ≫ z₀ ≫ specEπ C r p q := by
        rw [← sub_eq_zero, ← assoc ((π₄ ≫ π₃) : W₄ ⟶ W₂), ← sub_comp,
          specEπ_eq_zero_iff C r p q, sub_comp, Subobject.factorThru_arrow, assoc]
        dsimp [cand]
        have : (π₄ ≫ π₃) ≫ z₀ ≫ (specZ C r p q).arrow - w -
            (π₄ ≫ π₃) ≫ z₀ ≫ (specZ C r p q).arrow = -w := by abel
        rw [this]
        exact factors_neg (factors_sup_left hw)
      calc z₀' ≫ specEπ C r p q ≫ (eK m).hom
          = ((π₄ ≫ π₃) ≫ z₀ ≫ specEπ C r p q) ≫ (eK m).hom := by rw [← assoc, hw0]
        _ = (π₄ ≫ π₃) ≫ (π₂ ≫ x ≫ (eK m).inv) ≫ (eK m).hom := by rw [← hz₀]; simp only [assoc]
        _ = (π₄ ≫ π₃ ≫ π₂) ≫ x := by simp [assoc]
    have hcx : ((π₄ ≫ π₃ ≫ π₂) ≫ x) ≫ K.d m (m + 1) = 0 := by simp [assoc, hxd]
    let c := K.liftCycles ((π₄ ≫ π₃ ≫ π₂) ≫ x) (m + 1) (by simp) hcx
    refine ⟨W₄, (π₄ ≫ π₃ ≫ π₂) ≫ π₁, inferInstance, z₁ ≫ specEπ C (r + 1) p q, ?_⟩
    rw [assoc z₁, mkNextPageHom_spec C m hK W₄ z₁ z₀' c
      (by rw [Subobject.factorThru_arrow, Subobject.factorThru_arrow])
      (by exact (K.liftCycles_i _ _ _ _).trans heqπ.symm),
      assoc, hxy, ← assoc]
    congr 1
    rw [← cancel_mono (K.iCycles m)]
    simp [c, assoc]
  have _ := hr
  exact isIso_of_mono_of_epi (mkNextPageHom C m hK)

private lemma isNextPageIso_eq {r p₀ q₀ : ℤ} (m : ℤ) {K : CochainComplex 𝒜 ℤ}
    {eK : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k}
    (hK : IsPageComplex C r p₀ q₀ K eK)
    {α : specE C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ≅ K.homology m}
    (hα : IsNextPageIso C r p₀ q₀ m K eK α) :
    α.hom = mkNextPageHom C m hK := by
  let p := pAt r p₀ m
  let q := qAt r q₀ m
  let p₁ := pAt r p₀ (m + 1)
  let q₁ := qAt r q₀ (m + 1)
  rw [← cancel_epi (specEπ C (r + 1) p q)]
  have hz₀ : (specZ C r p q).Factors (specZ C (r + 1) p q).arrow :=
    specZN_mono C le_rfl (by omega) _ (specZ C (r + 1) p q).factors_self
  let z₀ := (specZ C r p q).factorThru _ hz₀
  have hcoc : (z₀ ≫ specEπ C r p q ≫ (eK m).hom) ≫ K.d m (m + 1) = 0 := by
    have h := isSpecDiff_unique C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) (hK m)
    have hd_eq : (eK m).hom ≫ K.d m (m + 1) =
        mkSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) ≫ (eK (m + 1)).hom := by
      rw [← h, assoc, assoc, Iso.inv_hom_id, comp_id]
    rw [assoc, assoc, hd_eq, ← cancel_mono (eK (m + 1)).inv]
    simp only [assoc, Iso.hom_inv_id, comp_id, zero_comp]
    have hz' : (specZ C r p₁ q₁).Factors
        (z₀ ≫ (specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
      rw [← assoc]
      exact specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _
        (Subobject.factors_comp_arrow z₀)
    rw [mkSpecDiff_isSpecDiff C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) _ z₀
      ((specZ C r p₁ q₁).factorThru _ hz') (by rw [Subobject.factorThru_arrow])]
    rw [specEπ_eq_zero_iff, Subobject.factorThru_arrow, ← assoc, Subobject.factorThru_arrow]
    apply factors_sup_left
    refine specZN_factors_of C (r - 1) (p₁ + 1) (p₁ + q₁) (p₁ + q₁ + 1) rfl _ ?_ ?_
    · have hp₁ : p₁ + 1 = p + (r + 1) := by dsimp [p₁, p, pAt]; ring
      rw [hp₁]
      exact specZN_factors_d C (r + 1) p (p + q) (p₁ + q₁) (pqAt_succ r p₀ q₀ m) _
        (specZ C (r + 1) p q).factors_self
    · rw [assoc, HomologicalComplex.d_comp_d, comp_zero]; exact Subobject.factors_zero
  let c := K.liftCycles _ (m + 1) (by simp) hcoc
  have h₁ := hα _ (𝟙 _) z₀ c
    (by rw [id_comp, Subobject.factorThru_arrow]) (HomologicalComplex.liftCycles_i _ _ _ _ _)
  have h₂ := mkNextPageHom_spec C m hK _ (𝟙 _) z₀ c
    (by rw [id_comp, Subobject.factorThru_arrow]) (HomologicalComplex.liftCycles_i _ _ _ _ _)
  simpa using h₁.trans h₂.symm

/-! ### Part 4: Universal derived-category lift `K^• ⟶ L^•⟦1⟧` for all `r ≥ 0`

For `p_m = p₀ + r m`, `q_m = q₀ + (1 - r) m`, `n_m = p_m + q_m`, set:
* `denA r p q := Z_{r - 2}^{p + 2, q - 2} ⊔ B_{r - 1}^{p, q}`
* `denKhat r p q := Z_r^{p + 1, q - 1} ⊔ denA r p q`
* `Ahat^m := Z_r^{p_m, q_m} / denA r p_m q_m`
* `Khat^m := Z_r^{p_m, q_m} / denKhat r p_m q_m`

Then:
1. `0 ⟶ L₀ ⟶ Ahat ⟶ Khat ⟶ 0` is a short exact sequence of cochain complexes, where
   `L₀ = stdPageComplex C r (p₀ + 1) (q₀ - 1)` has `L₀^m = E_r^{p_m + 1, q_m - 1}`.
2. The natural projection `π : Khat ⟶ K₀ = stdPageComplex C r p₀ q₀` has acyclic kernel
   `Nhat^m = (Z_{r - 1}^{p_m + 1, q_m - 1} ⊔ B_r^{p_m, q_m}) / denKhat r p_m q_m`, hence is a
   quasi-isomorphism.
3. The composite `φ := (Q.map π)⁻¹ ≫ triangleOfSESδ hS ≫ (Q.commShiftIso 1).hom.app L₀`
   in `DerivedCategory 𝒜` induces `d_{r + 1}` on `m`-th cohomology for every `m ∈ ℤ`. -/

private noncomputable def denA (r p q : ℤ) :
    Subobject ((C.total (ComplexShape.up ℤ)).X (p + q)) :=
  specZN C (r - 2) (p + 2) (p + q) ⊔ specBN C (r - 1) p (p + q)

private noncomputable def denKhat (r p q : ℤ) :
    Subobject ((C.total (ComplexShape.up ℤ)).X (p + q)) :=
  specZN C r (p + 1) (p + q) ⊔ denA C r p q

private lemma denA_d {r p q p' q' : ℤ} (hp : p' = p + r) (hn : p + q + 1 = p' + q')
    {W : 𝒜} (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q))
    (_ : (specZ C r p q).Factors x) (hx : (denA C r p q).Factors x) :
    (denA C r p' q').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) := by
  obtain ⟨W', π, hπ, a, b, ha, hb, hsum⟩ :=
    sup_factors_up_to_refinements (specZN C (r - 2) (p + 2) (p + q))
      (specBN C (r - 1) p (p + q)) x hx
  refine factors_of_epi_comp (denA C r p' q') π _ ?_
  rw [← assoc, hsum, add_comp, specBN_d_eq_zero C (r - 1) p (p + q) (p' + q') b hb, add_zero]
  apply factors_sup_right
  refine specBN_factors_of C (r - 1) p' (p' + q') (p + q) (by omega) a ?_ ?_
  · have heq : p' - (r - 1) + 1 = p + 2 := by omega
    rw [heq]
    exact ((specZN_factors_iff C _ _ _ a).1 ha).1
  · have heq : p + 2 + (r - 2) = p' := by omega
    exact heq ▸ specZN_factors_d C (r - 2) (p + 2) (p + q) (p' + q') hn a ha

private lemma denKhat_d {r p q p' q' : ℤ} (hp : p' = p + r) (hn : p + q + 1 = p' + q')
    {W : 𝒜} (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q))
    (hZ : (specZ C r p q).Factors x) (hx : (denKhat C r p q).Factors x) :
    (denKhat C r p' q').Factors (x ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) := by
  obtain ⟨W', π, hπ, a, b, ha, hb, hsum⟩ :=
    sup_factors_up_to_refinements (specZN C r (p + 1) (p + q)) (denA C r p q) x hx
  refine factors_of_epi_comp (denKhat C r p' q') π _ ?_
  rw [← assoc, hsum, add_comp]
  have ha' : (specZN C r (p' + 1) (p' + q')).Factors
      (a ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) := by
    refine specZN_factors_of C r (p' + 1) (p' + q') (p' + q' + 1) rfl _ ?_ ?_
    · have heq : p' + 1 = p + 1 + r := by omega
      rw [heq]
      exact specZN_factors_d C r (p + 1) (p + q) (p' + q') hn a ha
    · rw [assoc, HomologicalComplex.d_comp_d, comp_zero]; exact Subobject.factors_zero
  have hbZ : (specZ C r p q).Factors b := by
    have : b = π ≫ x - a := by rw [hsum, add_sub_cancel_left]
    rw [this]
    exact factors_sub (Subobject.factors_of_factors_right π hZ)
      (specZN_mono C (by omega) (by omega) a ha)
  exact factors_sup_add ha' (denA_d C hp hn b hbZ hb)

private lemma denKhat_le_specD {r p q : ℤ} {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q)) (hx : (denKhat C r p q).Factors x) :
    (specD C r p q).Factors x := by
  obtain ⟨W₁, π₁, hπ₁, a, b, ha, hb, h₁⟩ :=
    sup_factors_up_to_refinements (specZN C r (p + 1) (p + q)) (denA C r p q) x hx
  obtain ⟨W₂, π₂, hπ₂, u, v, hu, hv, h₂⟩ :=
    sup_factors_up_to_refinements (specZN C (r - 2) (p + 2) (p + q))
      (specBN C (r - 1) p (p + q)) b hb
  have : Epi (π₂ ≫ π₁) := epi_comp π₂ π₁
  refine factors_of_epi_comp (specD C r p q) (π₂ ≫ π₁) x ?_
  rw [assoc, h₁, comp_add, h₂]
  refine Subobject.factors_add _ _
    (factors_sup_left (Subobject.factors_of_factors_right π₂
      (specZN_mono C le_rfl (by omega) a ha)))
    (factors_sup_add (specZN_mono C (by omega) (by omega) u hu)
      (specBN_mono C le_rfl (by omega) v hv))

/-- Key intersection identity: `Z_r^{p+1, q-1} ∩ denA r p q = D_r^{p+1, q-1}`. -/
private lemma inter_denA_iff {r p q : ℤ} {W : 𝒜}
    (x : W ⟶ (C.total (ComplexShape.up ℤ)).X (p + q))
    (hZ : (specZN C r (p + 1) (p + q)).Factors x) :
    (denA C r p q).Factors x ↔
      (specZN C (r - 1) (p + 2) (p + q) ⊔ specBN C r (p + 1) (p + q)).Factors x := by
  constructor
  · intro hA
    obtain ⟨W', π, hπ, u, b, hu, hb, hsum⟩ :=
      sup_factors_up_to_refinements (specZN C (r - 2) (p + 2) (p + q))
        (specBN C (r - 1) p (p + q)) x hA
    refine factors_of_epi_comp _ π x ?_
    have hb' : (specBN C r (p + 1) (p + q)).Factors b := by
      obtain ⟨W'', π', hπ', y, hy, hdy⟩ :=
        specBN_factors_elim C (r - 1) p (p + q) (p + q - 1) rfl b hb
      refine factors_of_epi_comp _ π' b ?_
      rw [← hdy]
      refine specBN_factors_of C r (p + 1) (p + q) (p + q - 1) rfl y ?_ ?_
      · have heq : (p + 1) - r + 1 = p - (r - 1) + 1 := by omega
        rw [heq]
        exact ((specZN_factors_iff C _ _ _ y).1 hy).1
      · have hbeq : b = π ≫ x - u := by rw [hsum, add_sub_cancel_left]
        rw [hdy, hbeq]
        exact Subobject.factors_of_factors_right π' (factors_sub
          (Subobject.factors_of_factors_right π ((specZN_factors_iff C _ _ _ x).1 hZ).1)
          (colFilt_mono C (show p + 1 ≤ p + 2 by omega) u
            ((specZN_factors_iff C _ _ _ u).1 hu).1))
    have hu' : (specZN C (r - 1) (p + 2) (p + q)).Factors u := by
      refine specZN_factors_of C (r - 1) (p + 2) (p + q) (p + q + 1) rfl u
        ((specZN_factors_iff C _ _ _ u).1 hu).1 ?_
      have hueq : u = π ≫ x - b := by rw [hsum, add_sub_cancel_right]
      rw [hueq, sub_comp, specBN_d_eq_zero C (r - 1) p (p + q) (p + q + 1) b hb, sub_zero, assoc]
      have heq : p + 2 + (r - 1) = p + 1 + r := by omega
      rw [heq]
      exact Subobject.factors_of_factors_right π ((specZN_factors_iff C _ _ _ x).1 hZ).2
    rw [hsum]
    exact factors_sup_add hu' hb'
  · intro hD
    obtain ⟨W', π, hπ, u, b, hu, hb, hsum⟩ :=
      sup_factors_up_to_refinements (specZN C (r - 1) (p + 2) (p + q))
        (specBN C r (p + 1) (p + q)) x hD
    refine factors_of_epi_comp _ π x ?_
    rw [hsum]
    exact factors_sup_add (specZN_mono C le_rfl (by omega) u hu)
      (specBN_mono C (by omega) (by omega) b hb)

private noncomputable def ahatComplex (r p₀ q₀ : ℤ) : CochainComplex 𝒜 ℤ :=
  mkCochain (fun m => subq (specZ C r (pAt r p₀ m) (qAt r q₀ m))
      (denA C r (pAt r p₀ m) (qAt r q₀ m)))
    (fun m => subqMap _
      (fun _ x hx => specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx)
      (fun _ x hx hU => denA_d C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx hU))
    (fun _ => subqMap_comp_zero _ _ (HomologicalComplex.d_comp_d _ _ _ _) _ _ _ _)

private lemma ahatComplex_d (r p₀ q₀ m : ℤ) :
    (ahatComplex C r p₀ q₀).d m (m + 1) =
      subqMap ((C.total (ComplexShape.up ℤ)).d
          (pAt r p₀ m + qAt r q₀ m) (pAt r p₀ (m + 1) + qAt r q₀ (m + 1)))
        (fun _ x hx => specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx)
        (fun _ x hx hU => denA_d C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx hU) := by
  simp [ahatComplex, mkCochain]

private noncomputable def khatComplex (r p₀ q₀ : ℤ) : CochainComplex 𝒜 ℤ :=
  mkCochain (fun m => subq (specZ C r (pAt r p₀ m) (qAt r q₀ m))
      (denKhat C r (pAt r p₀ m) (qAt r q₀ m)))
    (fun m => subqMap _
      (fun _ x hx => specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx)
      (fun _ x hx hU => denKhat_d C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx hU))
    (fun _ => subqMap_comp_zero _ _ (HomologicalComplex.d_comp_d _ _ _ _) _ _ _ _)

private lemma khatComplex_d (r p₀ q₀ m : ℤ) :
    (khatComplex C r p₀ q₀).d m (m + 1) =
      subqMap ((C.total (ComplexShape.up ℤ)).d
          (pAt r p₀ m + qAt r q₀ m) (pAt r p₀ (m + 1) + qAt r q₀ (m + 1)))
        (fun _ x hx => specZ_d_to_specZ C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx)
        (fun _ x hx hU => denKhat_d C (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) x hx hU) := by
  simp [khatComplex, mkCochain]

private noncomputable def nhatDiff (r p₀ q₀ i j : ℤ)
    (hp : pAt r p₀ j = pAt r p₀ i + r)
    (hn : pAt r p₀ i + qAt r q₀ i + 1 = pAt r p₀ j + qAt r q₀ j) :
    subq (specZ C r (pAt r p₀ i) (qAt r q₀ i) ⊓ specD C r (pAt r p₀ i) (qAt r q₀ i))
        (denKhat C r (pAt r p₀ i) (qAt r q₀ i)) ⟶
      subq (specZ C r (pAt r p₀ j) (qAt r q₀ j) ⊓ specD C r (pAt r p₀ j) (qAt r q₀ j))
        (denKhat C r (pAt r p₀ j) (qAt r q₀ j)) :=
  subqMap ((C.total (ComplexShape.up ℤ)).d
      (pAt r p₀ i + qAt r q₀ i) (pAt r p₀ j + qAt r q₀ j))
    (fun _ x hx =>
      let ⟨hZ, hD⟩ := (inf_factors_iff _ _ _).1 hx
      (inf_factors_iff _ _ _).2
        ⟨specZ_d_to_specZ C hp hn x hZ, specD_d_to_specD C hp hn x hZ hD⟩)
    (fun _ x hx hU => denKhat_d C hp hn x ((inf_factors_iff _ _ _).1 hx).1 hU)

private noncomputable def nhatComplex (r p₀ q₀ : ℤ) : CochainComplex 𝒜 ℤ :=
  mkCochain (fun m => subq (specZ C r (pAt r p₀ m) (qAt r q₀ m) ⊓
        specD C r (pAt r p₀ m) (qAt r q₀ m))
      (denKhat C r (pAt r p₀ m) (qAt r q₀ m)))
    (fun m => nhatDiff C r p₀ q₀ m (m + 1) (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m))
    (fun _ => subqMap_comp_zero _ _ (HomologicalComplex.d_comp_d _ _ _ _) _ _ _ _)

/-- Exactness of `nhatComplex` in every degree `m ∈ ℤ`. -/
private lemma nhatComplex_exactAt (r p₀ q₀ m : ℤ) :
    (nhatComplex C r p₀ q₀).ExactAt m := by
  rw [HomologicalComplex.exactAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp)]
  let pm := pAt r p₀ (m - 1)
  let qm := qAt r q₀ (m - 1)
  let p := pAt r p₀ m
  let q := qAt r q₀ m
  let p₁ := pAt r p₀ (m + 1)
  let q₁ := qAt r q₀ (m + 1)
  have hm1 : m - 1 + 1 = m := by omega
  have hpm : p = pm + r := by dsimp [p, pm, pAt]; ring
  have hnm : pm + qm + 1 = p + q := by dsimp [p, q, pm, qm, pAt, qAt]; ring
  have hd_prev : (nhatComplex C r p₀ q₀).d (m - 1) m = nhatDiff C r p₀ q₀ (m - 1) m hpm hnm := by
    have hgen : ∀ (k : ℤ) (hk : (m - 1) + 1 = k)
        (hp' : pAt r p₀ k = pAt r p₀ (m - 1) + r)
        (hn' : pAt r p₀ (m - 1) + qAt r q₀ (m - 1) + 1 = pAt r p₀ k + qAt r q₀ k),
        (nhatComplex C r p₀ q₀).d (m - 1) k = nhatDiff C r p₀ q₀ (m - 1) k hp' hn' := by
      rintro _ rfl _ _
      exact mkCochain_d _ _ _ (m - 1)
    exact hgen m hm1 hpm hnm
  have hd_cur : (nhatComplex C r p₀ q₀).d m (m + 1) =
      nhatDiff C r p₀ q₀ m (m + 1) (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) :=
    mkCochain_d _ _ _ m
  have hw' : nhatDiff C r p₀ q₀ (m - 1) m hpm hnm ≫
      nhatDiff C r p₀ q₀ m (m + 1) (pAt_succ r p₀ m) (pqAt_succ r p₀ q₀ m) = 0 := by
    rw [← hd_prev, ← hd_cur]
    exact (nhatComplex C r p₀ q₀).d_comp_d (m - 1) m (m + 1)
  have he : ShortComplex.mk _ _ hw' ≅ (nhatComplex C r p₀ q₀).sc' (m - 1) m (m + 1) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by exact (id_comp _).trans (hd_prev.trans (comp_id _).symm))
      (by exact (id_comp _).trans (hd_cur.trans (comp_id _).symm))
  refine ShortComplex.exact_of_iso he ?_
  dsimp [nhatDiff] at hw' ⊢
  apply subqMap_exact _ _ _ _ _ _ hw'
  intro W y hy hdy
  obtain ⟨hyZ, hyD⟩ := (inf_factors_iff _ _ _).1 hy
  obtain ⟨W₁, π₁, hπ₁, u, b, hu, hb, h₁⟩ :=
    sup_factors_up_to_refinements (specZN C (r - 1) (p + 1) (p + q)) (specBN C r p (p + q)) y hyD
  obtain ⟨W₂, π₂, hπ₂, xprev, hxprev, hdxprev⟩ :=
    specBN_factors_elim C r p (p + q) (pm + qm)
      (by dsimp [p, q, pm, qm, pAt, qAt]; ring) b hb
  have hdu : (denKhat C r p₁ q₁).Factors
      (u ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
    have : u ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) =
        π₁ ≫ y ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) := by
      rw [← assoc, h₁, add_comp, specBN_d_eq_zero C r p (p + q) (p₁ + q₁) b hb, add_zero]
    rw [this]
    exact Subobject.factors_of_factors_right π₁ hdy
  obtain ⟨W₃, π₃, hπ₃, a₁, a₂, ha₁, ha₂, ha12⟩ :=
    sup_factors_up_to_refinements (specZN C r (p₁ + 1) (p₁ + q₁)) (denA C r p₁ q₁)
      (π₂ ≫ u ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁))
      (Subobject.factors_of_factors_right π₂ hdu)
  obtain ⟨W₄, π₄, hπ₄, c₁, c₂, hc₁, hc₂, hc12⟩ :=
    sup_factors_up_to_refinements (specZN C (r - 2) (p₁ + 2) (p₁ + q₁))
      (specBN C (r - 1) p₁ (p₁ + q₁)) a₂ ha₂
  obtain ⟨W₅, π₅, hπ₅, w, hw, hdw⟩ :=
    specBN_factors_elim C (r - 1) p₁ (p₁ + q₁) (p + q)
      (by dsimp [p, q, p₁, q₁, pAt, qAt]; ring) c₂ hc₂
  have hwp : p₁ - (r - 1) + 1 = p + 2 := by dsimp [p, p₁, pAt]; ring
  rw [hwp] at hw
  refine ⟨W₅, π₅ ≫ π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance,
    (π₅ ≫ π₄ ≫ π₃) ≫ xprev,
    ((π₅ ≫ π₄ ≫ π₃ ≫ π₂) ≫ u - w) + w, ?_, ?_, ?_⟩
  · have hpmp : p - r + 1 = pm + 1 := by dsimp [p, pm, pAt]; ring
    rw [hpmp] at hxprev
    have hxD : (specD C r pm qm).Factors ((π₅ ≫ π₄ ≫ π₃) ≫ xprev) :=
      Subobject.factors_of_factors_right _ (factors_sup_left hxprev)
    have hxZ : (specZ C r pm qm).Factors ((π₅ ≫ π₄ ≫ π₃) ≫ xprev) :=
      Subobject.factors_of_factors_right _ (specZN_mono C (by omega) (by omega) xprev hxprev)
    exact (inf_factors_iff _ _ _).2 ⟨hxZ, hxD⟩
  · have hw' : (specZN C (r - 2) (p + 2) (p + q)).Factors w := by
      rwa [show r - 2 = r - 1 - 1 by omega]
    refine factors_sup_add ?_ (factors_sup_left hw')
    refine specZN_factors_of C r (p + 1) (p + q) (p₁ + q₁) (pqAt_succ r p₀ q₀ m) _ ?_ ?_
    · exact factors_sub
        (Subobject.factors_of_factors_right _ ((specZN_factors_iff C _ _ _ u).1 hu).1)
        (colFilt_mono C (by omega) w ((specZN_factors_iff C _ _ _ w).1 hw).1)
    · rw [sub_comp, hdw]
      have hcalc : ((π₅ ≫ π₄ ≫ π₃ ≫ π₂) ≫ u) ≫
            (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) - π₅ ≫ c₂ =
          (π₅ ≫ π₄) ≫ a₁ + π₅ ≫ c₁ := by
        calc ((π₅ ≫ π₄ ≫ π₃ ≫ π₂) ≫ u) ≫
              (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁) - π₅ ≫ c₂
            = π₅ ≫ π₄ ≫ (π₃ ≫ π₂ ≫ u ≫
                (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) - π₅ ≫ c₂ := by simp [assoc]
          _ = π₅ ≫ π₄ ≫ (a₁ + a₂) - π₅ ≫ c₂ := by rw [ha12]
          _ = (π₅ ≫ π₄) ≫ a₁ + π₅ ≫ (c₁ + c₂) - π₅ ≫ c₂ := by
              rw [comp_add, comp_add, hc12]; simp [assoc]
          _ = (π₅ ≫ π₄) ≫ a₁ + π₅ ≫ c₁ := by rw [comp_add, ← add_assoc, add_sub_cancel_right]
      rw [hcalc]
      have hp1r : p + 1 + r = p₁ + 1 := by dsimp [p, p₁, pAt]; ring
      rw [hp1r]
      exact Subobject.factors_add _ _
        (Subobject.factors_of_factors_right _ ((specZN_factors_iff C _ _ _ a₁).1 ha₁).1)
        (Subobject.factors_of_factors_right _
          (colFilt_mono C (by omega) c₁ ((specZN_factors_iff C _ _ _ c₁).1 hc₁).1))
  · rw [sub_add_cancel, assoc ((π₅ ≫ π₄ ≫ π₃)), hdxprev]
    simp only [assoc, h₁, comp_add]
    abel

private lemma subqMap_id_comm {X Y : 𝒜}
    {V₁ U₁ U₁' : Subobject X} {V₂ U₂ U₂' : Subobject Y} (d : X ⟶ Y)
    (hV₁ : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₁.Factors (x ≫ 𝟙 X))
    (hU₁ : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₁'.Factors (x ≫ 𝟙 X))
    (hV₂ : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → V₂.Factors (y ≫ 𝟙 Y))
    (hU₂ : ∀ ⦃W : 𝒜⦄ (y : W ⟶ Y), V₂.Factors y → U₂.Factors y → U₂'.Factors (y ≫ 𝟙 Y))
    (hdV : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → V₂.Factors (x ≫ d))
    (hdU : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁.Factors x → U₂.Factors (x ≫ d))
    (hdU' : ∀ ⦃W : 𝒜⦄ (x : W ⟶ X), V₁.Factors x → U₁'.Factors x → U₂'.Factors (x ≫ d)) :
    subqMap (𝟙 X) hV₁ hU₁ ≫ subqMap d hdV hdU' = subqMap d hdV hdU ≫ subqMap (𝟙 Y) hV₂ hU₂ := by
  rw [← cancel_epi (subqπ V₁ U₁)]
  let v₂ := V₂.factorThru (V₁.arrow ≫ d) (hdV V₁.arrow V₁.factors_self)
  have h₁ := subqπ_subqMap (𝟙 X) hV₁ hU₁ (𝟙 _) (𝟙 _) (by simp)
  have h₂ := subqπ_subqMap d hdV hdU' (𝟙 _) v₂ (by simp [v₂, Subobject.factorThru_arrow])
  have h₃ := subqπ_subqMap d hdV hdU (𝟙 _) v₂ (by simp [v₂, Subobject.factorThru_arrow])
  have h₄ := subqπ_subqMap (𝟙 Y) hV₂ hU₂ v₂ v₂ (by simp)
  rw [id_comp] at h₁ h₂ h₃
  rw [← assoc, h₁, id_comp, h₂, ← assoc, h₃, assoc, h₄]

/-- Canonical projection `π : khatComplex ⟶ stdPageComplex`. -/
private noncomputable def khatToStd (r p₀ q₀ : ℤ) :
    khatComplex C r p₀ q₀ ⟶ stdPageComplex C r p₀ q₀ where
  f m := subqMap (𝟙 _) (fun W x hx => by simpa using hx)
    (fun W x _ hU => by rw [comp_id]; exact denKhat_le_specD C x hU)
  comm' i j hij := by
    subst hij
    rw [khatComplex_d, stdPageComplex_d]
    dsimp [mkSpecDiff]
    exact subqMap_id_comm _ _ _ _ _ _ _ _

/-- Inclusion `nhatComplex ⟶ khatComplex`. -/
private noncomputable def nhatToKhat (r p₀ q₀ : ℤ) :
    nhatComplex C r p₀ q₀ ⟶ khatComplex C r p₀ q₀ where
  f m := subqMap (𝟙 _) (fun W x hx => by rw [comp_id]; exact ((inf_factors_iff _ _ _).1 hx).1)
    (fun W x _ hU => by rw [comp_id]; exact hU)
  comm' i j hij := by
    subst hij
    rw [khatComplex_d]
    have hnd : (nhatComplex C r p₀ q₀).d i (i + 1) =
        nhatDiff C r p₀ q₀ i (i + 1) (pAt_succ r p₀ i) (pqAt_succ r p₀ q₀ i) := by
      simp [nhatComplex, mkCochain]
    rw [hnd]
    exact subqMap_comm _ _ _ _ ((id_comp _).trans (comp_id _).symm) _ _ _ _ _ _ _ _

private lemma khatToStd_quasiIso (r p₀ q₀ : ℤ) : QuasiIso (khatToStd C r p₀ q₀) := by
  have hw : nhatToKhat C r p₀ q₀ ≫ khatToStd C r p₀ q₀ = 0 := by
    ext m
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, nhatToKhat, khatToStd]
    refine subqMap_comp_eq_zero _ _ _ _ _ _ ?_
    rw [id_comp, comp_id]
    exact ((inf_factors_iff _ _ _).1 (specZ C r (pAt r p₀ m) (qAt r q₀ m) ⊓
      specD C r (pAt r p₀ m) (qAt r q₀ m)).factors_self).2
  let S := ShortComplex.mk (nhatToKhat C r p₀ q₀) (khatToStd C r p₀ q₀) hw
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro m
    have hwm : (nhatToKhat C r p₀ q₀).f m ≫ (khatToStd C r p₀ q₀).f m = 0 :=
      congrArg (fun f => f.f m) hw
    dsimp only [nhatToKhat, khatToStd] at hwm
    refine
      { exact := subqMap_exact _ _ _ _ _ _ hwm (fun W y hyZ hyD =>
          ⟨W, 𝟙 W, inferInstance, y, 0,
            (inf_factors_iff _ _ _).2 ⟨hyZ, by rwa [comp_id] at hyD⟩,
            Subobject.factors_zero, by simp⟩)
        mono_f := show Mono ((nhatToKhat C r p₀ q₀).f m) from
          subqMap_mono (fun _ x hx => by rw [comp_id]; exact ((inf_factors_iff _ _ _).1 hx).1)
            (fun _ x _ hU => by rwa [comp_id]) (fun _ _ _ hU => hU)
        epi_g := show Epi ((khatToStd C r p₀ q₀).f m) from
          subqMap_epi (fun _ x hx => by rwa [comp_id])
            (fun _ x _ hU => by rw [comp_id]; exact denKhat_le_specD C x hU) (fun W x hx =>
            ⟨W, 𝟙 W, inferInstance, x, 0, hx, Subobject.factors_zero, by simp⟩) }
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hzero₁ : IsZero (S.X₁.homology m) := (nhatComplex_exactAt C r p₀ q₀ m).isZero_homology
  have hzero₂ : IsZero (S.X₁.homology (m + 1)) :=
    (nhatComplex_exactAt C r p₀ q₀ (m + 1)).isZero_homology
  have hmono : Mono (HomologicalComplex.homologyMap S.g m) := by
    have hex₂ := hS.homology_exact₂ m
    rw [Preadditive.mono_iff_cancel_zero]
    intro W a ha
    rw [ShortComplex.exact_iff_exact_up_to_refinements] at hex₂
    obtain ⟨W', π, hπ, b, hb⟩ := hex₂ a ha
    rw [← cancel_epi π, comp_zero, hb, hzero₁.eq_of_tgt b 0, zero_comp]
  have hepi : Epi (HomologicalComplex.homologyMap S.g m) := by
    have hex₃ := hS.homology_exact₃ m (m + 1) rfl
    have hδ0 : hS.δ m (m + 1) (by simp) = 0 := hzero₂.eq_of_tgt _ _
    rw [epi_iff_surjective_up_to_refinements]
    intro W y
    rw [ShortComplex.exact_iff_exact_up_to_refinements] at hex₃
    have hy0 : y ≫ hS.δ m (m + 1) (by simp) = 0 := by rw [hδ0, comp_zero]
    exact hex₃ y hy0
  exact isIso_of_mono_of_epi _

/-- Canonical projection `g : ahatComplex ⟶ khatComplex`. -/
private noncomputable def ahatToKhat (r p₀ q₀ : ℤ) :
    ahatComplex C r p₀ q₀ ⟶ khatComplex C r p₀ q₀ where
  f m := subqMap (𝟙 _) (fun W x hx => by rw [comp_id]; exact hx)
    (fun W x _ hU => by rw [comp_id]; exact factors_sup_right hU)
  comm' i j hij := by
    subst hij
    dsimp [ahatComplex, khatComplex]
    rw [mkCochain_d, mkCochain_d]
    exact subqMap_id_comm _ _ _ _ _ _ _ _

private lemma adj_tot_eq (r p₀ q₀ m : ℤ) :
    pAt r (p₀ + 1) m + qAt r (q₀ - 1) m = pAt r p₀ m + qAt r q₀ m := by
  dsimp [pAt, qAt]; ring

private lemma adj_p_eq (r p₀ m : ℤ) : pAt r (p₀ + 1) m = pAt r p₀ m + 1 := by
  dsimp [pAt]; ring

/-- Canonical embedding `f : stdPageComplex C r (p₀ + 1) (q₀ - 1) ⟶ ahatComplex C r p₀ q₀`. -/
private noncomputable def adjToAhat (r p₀ q₀ : ℤ) :
    stdPageComplex C r (p₀ + 1) (q₀ - 1) ⟶ ahatComplex C r p₀ q₀ where
  f m :=
    subqMap (eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X (adj_tot_eq r p₀ q₀ m)))
      (fun W x hx => by
        have htot := adj_tot_eq r p₀ q₀ m
        have hp := adj_p_eq r p₀ m
        have hgen : ∀ (p₁ n₁ n₂ : ℤ) (hp' : p₁ = pAt r p₀ m + 1) (hn' : n₁ = n₂)
            (y : W ⟶ (C.total (ComplexShape.up ℤ)).X n₁),
            (specZN C r p₁ n₁).Factors y →
            (specZN C r (pAt r p₀ m + 1) n₂).Factors
              (y ≫ eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X hn')) := by
          rintro _ _ _ rfl rfl y hy; simpa using hy
        exact specZN_mono C (show pAt r p₀ m ≤ pAt r p₀ m + 1 by omega) (by omega) _
          (hgen _ _ _ hp htot x hx))
      (fun W x hx hU => by
        have htot := adj_tot_eq r p₀ q₀ m
        have hp := adj_p_eq r p₀ m
        have hgen₁ : ∀ (p₁ n₁ n₂ : ℤ) (hp' : p₁ = pAt r p₀ m + 1) (hn' : n₁ = n₂)
            (y : W ⟶ (C.total (ComplexShape.up ℤ)).X n₁),
            (specZN C r p₁ n₁).Factors y →
            (specZN C r (pAt r p₀ m + 1) n₂).Factors
              (y ≫ eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X hn')) := by
          rintro _ _ _ rfl rfl y hy; simpa using hy
        have hgen₂ : ∀ (p₁ n₁ n₂ : ℤ) (hp' : p₁ = pAt r p₀ m + 1) (hn' : n₁ = n₂)
            (y : W ⟶ (C.total (ComplexShape.up ℤ)).X n₁),
            (specZN C (r - 1) (p₁ + 1) n₁ ⊔ specBN C r p₁ n₁).Factors y →
            (specZN C (r - 1) (pAt r p₀ m + 2) n₂ ⊔
              specBN C r (pAt r p₀ m + 1) n₂).Factors
              (y ≫ eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X hn')) := by
          rintro _ _ _ rfl rfl y hy
          have h12 : pAt r p₀ m + 1 + 1 = pAt r p₀ m + 2 := by ring
          rwa [eqToHom_refl, comp_id, ← h12]
        exact (inter_denA_iff (p := pAt r p₀ m) (q := qAt r q₀ m) C _
          (hgen₁ _ _ _ hp htot x hx)).2 (hgen₂ _ _ _ hp htot x hU))
  comm' i j hij := by
    subst hij
    rw [stdPageComplex_d, ahatComplex_d]
    dsimp [mkSpecDiff]
    have hcomm :
        eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X (adj_tot_eq r p₀ q₀ i)) ≫
          (C.total (ComplexShape.up ℤ)).d
            (pAt r p₀ i + qAt r q₀ i) (pAt r p₀ (i + 1) + qAt r q₀ (i + 1)) =
        (C.total (ComplexShape.up ℤ)).d
            (pAt r (p₀ + 1) i + qAt r (q₀ - 1) i)
            (pAt r (p₀ + 1) (i + 1) + qAt r (q₀ - 1) (i + 1)) ≫
          eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X (adj_tot_eq r p₀ q₀ (i + 1))) := by
      exact d_eqToHom_comm (C.total (ComplexShape.up ℤ))
        (adj_tot_eq r p₀ q₀ i) (adj_tot_eq r p₀ q₀ (i + 1))
    exact subqMap_comm _ _ _ _ hcomm _ _ _ _ _ _ _ _

private lemma adjToAhat_comp_ahatToKhat (r p₀ q₀ : ℤ) :
    adjToAhat C r p₀ q₀ ≫ ahatToKhat C r p₀ q₀ = 0 := by
  ext m
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, adjToAhat, ahatToKhat]
  refine subqMap_comp_eq_zero _ _ _ _ _ _ ?_
  rw [comp_id]
  exact factors_sup_left (specZN_eqToHom C (adj_p_eq r p₀ m) (adj_tot_eq r p₀ q₀ m) _
    (specZ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)).factors_self)

private noncomputable def liftSES (r p₀ q₀ : ℤ) : ShortComplex (CochainComplex 𝒜 ℤ) :=
  ShortComplex.mk (adjToAhat C r p₀ q₀) (ahatToKhat C r p₀ q₀)
    (adjToAhat_comp_ahatToKhat C r p₀ q₀)

private lemma liftSES_shortExact (r p₀ q₀ : ℤ) : (liftSES C r p₀ q₀).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro m
  let p := pAt r p₀ m
  let q := qAt r q₀ m
  have htot := adj_tot_eq r p₀ q₀ m
  have hp := adj_p_eq r p₀ m
  let fₘ := (adjToAhat C r p₀ q₀).f m
  let gₘ := (ahatToKhat C r p₀ q₀).f m
  have hmono : Mono fₘ := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W a ha
    obtain ⟨W', π, hπ, v, hv⟩ :=
      surjective_up_to_refinements_of_epi (specEπ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)) a
    apply (cancel_epi π).1
    refine (hv.trans ?_).trans comp_zero.symm
    let eₘ := eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X htot)
    have hve : (specZN C r (p + 1) (p + q)).Factors
        (v ≫ (specZ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)).arrow ≫ eₘ) := by
      simpa only [assoc] using specZN_eqToHom C hp htot _ (Subobject.factors_comp_arrow v)
    have hvA : (specZ C r p q).Factors _ := specZN_mono C (by omega) (by omega) _ hve
    let vA := (specZ C r p q).factorThru _ hvA
    have h0 : vA ≫ subqπ (specZ C r p q) (denA C r p q) = 0 := by
      have hvf : (v ≫ specEπ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)) ≫ fₘ =
          vA ≫ subqπ (specZ C r p q) (denA C r p q) := by
        dsimp only [fₘ, adjToAhat]
        exact (assoc _ _ _).trans (subqπ_subqMap eₘ _ _ v vA
          (by rw [Subobject.factorThru_arrow]))
      rw [← hvf]
      exact (congrArg (· ≫ fₘ) hv.symm).trans
        ((assoc π a fₘ).trans ((congrArg (π ≫ ·) ha).trans comp_zero))
    rw [subqπ_eq_zero_iff, Subobject.factorThru_arrow] at h0
    have hD : (specZN C (r - 1) ((p + 1) + 1) (p + q) ⊔ specBN C r (p + 1) (p + q)).Factors
        ((v ≫ (specZ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)).arrow) ≫ eₘ) := by
      have hD0 := (inter_denA_iff C _ hve).1 h0
      have h2 : p + 2 = p + 1 + 1 := by omega
      rw [h2] at hD0
      simpa only [assoc] using hD0
    exact (specEπ_eq_zero_iff C r _ _ v).2 (specD_of_eqToHom C hp htot _ hD)
  have hepi : Epi gₘ :=
    subqMap_epi (fun _ x hx => by rwa [comp_id])
      (fun _ _ _ hU => by rw [comp_id]; exact factors_sup_right hU)
      (fun W x hx => ⟨W, 𝟙 W, inferInstance, x, 0, hx, Subobject.factors_zero, by simp⟩)
  have hex : (ShortComplex.mk fₘ gₘ
      (congrArg (fun φ => φ.f m) (adjToAhat_comp_ahatToKhat C r p₀ q₀))).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro W b hb
    obtain ⟨W₁, π₁, hπ₁, vA, hvA⟩ :=
      surjective_up_to_refinements_of_epi (subqπ (specZ C r p q) (denA C r p q)) b
    have hK0 : vA ≫ subqπ (specZ C r p q) (denKhat C r p q) = 0 := by
      have hvg : (vA ≫ subqπ (specZ C r p q) (denA C r p q)) ≫ gₘ =
          vA ≫ subqπ (specZ C r p q) (denKhat C r p q) := by
        dsimp only [gₘ, ahatToKhat]
        exact (assoc _ _ _).trans (subqπ_subqMap (𝟙 _) _ _ vA vA (by rw [comp_id]))
      rw [← hvg]
      exact (congrArg (· ≫ gₘ) hvA.symm).trans
        ((assoc π₁ b gₘ).trans ((congrArg (π₁ ≫ ·) hb).trans comp_zero))
    rw [subqπ_eq_zero_iff] at hK0
    obtain ⟨W₂, π₂, hπ₂, x₁, uA, hx₁, huA, hsum⟩ :=
      sup_factors_up_to_refinements (specZN C r (p + 1) (p + q)) (denA C r p q) _ hK0
    let eₘ := eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X htot)
    let eₘ' := eqToHom (congrArg (C.total (ComplexShape.up ℤ)).X htot.symm)
    have hxL : (specZ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)).Factors (x₁ ≫ eₘ') :=
      specZN_eqToHom C hp.symm htot.symm x₁ hx₁
    let vL := (specZ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)).factorThru (x₁ ≫ eₘ') hxL
    have hxA : (specZ C r p q).Factors x₁ := specZN_mono C (by omega) (by omega) x₁ hx₁
    let vxA := (specZ C r p q).factorThru x₁ hxA
    refine ⟨W₂, π₂ ≫ π₁, epi_comp π₂ π₁, vL ≫ specEπ C r _ _, ?_⟩
    have hf : (vL ≫ specEπ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)) ≫ fₘ =
        vxA ≫ subqπ (specZ C r p q) (denA C r p q) := by
      dsimp only [fₘ, adjToAhat]
      exact (assoc _ _ _).trans (subqπ_subqMap eₘ _ _ vL vxA (by
        rw [Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow, assoc]
        simp [eₘ, eₘ']))
    refine ((assoc π₂ π₁ b).trans (congrArg (π₂ ≫ ·) hvA)).trans ?_
    change π₂ ≫ vA ≫ subqπ (specZ C r p q) (denA C r p q) =
      (vL ≫ specEπ C r (pAt r (p₀ + 1) m) (qAt r (q₀ - 1) m)) ≫ fₘ
    rw [hf, ← sub_eq_zero, ← assoc, ← sub_comp, subqπ_eq_zero_iff, sub_comp, assoc,
      hsum, Subobject.factorThru_arrow, add_sub_cancel_left]
    exact huA
  exact { exact := hex, mono_f := hmono, epi_g := hepi }

noncomputable def hFactorIso [HasDerivedCategory.{w} 𝒜]
    (K : CochainComplex 𝒜 ℤ) (m : ℤ) :
    (DerivedCategory.homologyFunctor 𝒜 m).obj (DerivedCategory.Q.obj K) ≅ K.homology m :=
  (DerivedCategory.homologyFunctorFactors 𝒜 m).app K

lemma hFactorIso_hom_naturality [HasDerivedCategory.{w} 𝒜]
    {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℤ) :
    (DerivedCategory.homologyFunctor 𝒜 m).map (DerivedCategory.Q.map f) ≫
      (hFactorIso L m).hom =
    (hFactorIso K m).hom ≫ HomologicalComplex.homologyMap f m :=
  DerivedCategory.homologyFunctorFactors_hom_naturality f m

lemma hFactorIso_inv_naturality [HasDerivedCategory.{w} 𝒜]
    {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℤ) :
    HomologicalComplex.homologyMap f m ≫ (hFactorIso L m).inv =
      (hFactorIso K m).inv ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map (DerivedCategory.Q.map f) := by
  rw [← cancel_mono (hFactorIso L m).hom, assoc, assoc, Iso.inv_hom_id, comp_id,
    hFactorIso_hom_naturality, Iso.inv_hom_id_assoc]

lemma hFactorIso_inv_map_inv [HasDerivedCategory.{w} 𝒜]
    {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) [QuasiIso f] (m : ℤ) :
    (hFactorIso L m).inv ≫
      (DerivedCategory.homologyFunctor 𝒜 m).map (inv (DerivedCategory.Q.map f)) =
    inv (HomologicalComplex.homologyMap f m) ≫ (hFactorIso K m).inv := by
  have : IsIso (HomologicalComplex.homologyMap f m) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; exact inferInstance
  rw [← cancel_epi (HomologicalComplex.homologyMap f m), IsIso.hom_inv_id_assoc,
    ← assoc, hFactorIso_inv_naturality, assoc, ← CategoryTheory.Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, comp_id]

/-- Connecting homomorphism identity for `triangleOfSESδ` in `DerivedCategory 𝒜`. -/
private lemma derived_triangleOfSESδ_homology [HasDerivedCategory.{w} 𝒜]
    {S : ShortComplex (CochainComplex 𝒜 ℤ)} (hS : S.ShortExact) (m : ℤ) :
    (DerivedCategory.homologyFunctorFactors 𝒜 m).inv.app S.X₃ ≫
      (DerivedCategory.homologyFunctor 𝒜 m).map
        (DerivedCategory.triangleOfSESδ hS ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app S.X₁) ≫
      (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app (S.X₁⟦(1 : ℤ)⟧) =
    hS.δ m (m + 1) (by simp) ≫ (shiftOneHomologyIso S.X₁ m).inv := by
  have : QuasiIso (CochainComplex.mappingCone.descShortComplex S) :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have : IsIso (HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.descShortComplex S) m) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    exact inferInstance
  let p₃ : CochainComplex.mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangle S.f).mor₃
  let q₃ := CochainComplex.mappingCone.descShortComplex S
  have : QuasiIso q₃ := inferInstance
  have hmor : DerivedCategory.triangleOfSESδ hS ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app S.X₁ =
      inv (DerivedCategory.Q.map q₃) ≫ DerivedCategory.Q.map p₃ := by
    apply (cancel_epi (DerivedCategory.Q.map q₃)).1
    rw [← assoc, DerivedCategory.descShortComplex_triangleOfSESδ, assoc, Iso.hom_inv_id_app]
    exact (comp_id _).trans (IsIso.hom_inv_id_assoc (DerivedCategory.Q.map q₃) _).symm
  have hstep1 :
      (hFactorIso S.X₃ m).inv ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map
          (DerivedCategory.triangleOfSESδ hS ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app S.X₁) ≫
        (hFactorIso (S.X₁⟦(1 : ℤ)⟧) m).hom =
      inv (HomologicalComplex.homologyMap q₃ m) ≫
        HomologicalComplex.homologyMap p₃ m := by
    rw [hmor, CategoryTheory.Functor.map_comp, assoc, hFactorIso_hom_naturality,
      reassoc_of% (hFactorIso_inv_map_inv q₃ m), Iso.inv_hom_id_assoc]
  refine hstep1.trans ?_
  rw [
    ← cancel_epi (HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.descShortComplex S) m),
    IsIso.hom_inv_id_assoc,
    ← cancel_mono (shiftOneHomologyIso S.X₁ m).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
  have htri := CochainComplex.mappingCone.homologySequenceδ_triangleh hS m (m + 1) rfl
  have hq := CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
    (CochainComplex.mappingCone.triangle S.f) m (m + 1) rfl
  have heq := (cancel_epi
    ((HomotopyCategory.homologyFunctorFactors 𝒜 (ComplexShape.up ℤ) m).hom.app _)).1
    (hq.symm.trans htri)
  have heq' := (cancel_mono
    ((HomotopyCategory.homologyFunctorFactors 𝒜 (ComplexShape.up ℤ) (m + 1)).inv.app _)).1
    (heq.trans (assoc _ _ _).symm)
  exact heq'

/-- The main derived lifting theorem on the canonical page complexes. -/
private lemma std_derived_lift [HasDerivedCategory.{w} 𝒜] (r : ℕ) (p₀ q₀ : ℤ) :
    let K₀ := stdPageComplex C (r : ℤ) p₀ q₀
    let L₀ := stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)
    ∃ φ₀ : DerivedCategory.Q.obj K₀ ⟶ DerivedCategory.Q.obj (L₀⟦(1 : ℤ)⟧),
      ∀ m : ℤ,
        mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
          (DerivedCategory.homologyFunctorFactors 𝒜 m).inv.app K₀ ≫
          (DerivedCategory.homologyFunctor 𝒜 m).map φ₀ ≫
          (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app (L₀⟦(1 : ℤ)⟧) =
        mkSpecDiff C (pAt_adj (r : ℤ) p₀ m) (pqAt_adj (r : ℤ) p₀ q₀ m) ≫
          mkNextPageHom C (m + 1) (stdPageComplex_isPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) ≫
          (shiftOneHomologyIso L₀ m).inv := by
  intro K₀ L₀
  let π := khatToStd C (r : ℤ) p₀ q₀
  have : QuasiIso π := khatToStd_quasiIso C (r : ℤ) p₀ q₀
  have : IsIso (DerivedCategory.Q.map π) := inferInstance
  let hS := liftSES_shortExact C (r : ℤ) p₀ q₀
  refine ⟨inv (DerivedCategory.Q.map π) ≫ DerivedCategory.triangleOfSESδ hS ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app L₀, ?_⟩
  intro m
  have : IsIso (HomologicalComplex.homologyMap π m) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; exact inferInstance
  let δm : (khatComplex C (r : ℤ) p₀ q₀).homology m ⟶ L₀.homology (m + 1) :=
    hS.δ m (m + 1) (by simp)
  have hstep :
      mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
        (DerivedCategory.homologyFunctorFactors 𝒜 m).inv.app K₀ ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map
          (inv (DerivedCategory.Q.map π) ≫
            DerivedCategory.triangleOfSESδ hS ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app L₀) ≫
        (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app (L₀⟦(1 : ℤ)⟧) =
      mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
        inv (HomologicalComplex.homologyMap π m) ≫
        δm ≫ (shiftOneHomologyIso L₀ m).inv := by
    change mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
        (hFactorIso K₀ m).inv ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map
          (inv (DerivedCategory.Q.map π) ≫
            DerivedCategory.triangleOfSESδ hS ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app L₀) ≫
        (hFactorIso (L₀⟦(1 : ℤ)⟧) m).hom = _
    have hδ0 : (hFactorIso (khatComplex C (r : ℤ) p₀ q₀) m).inv ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map
          (DerivedCategory.triangleOfSESδ hS ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app L₀) ≫
        (hFactorIso (L₀⟦(1 : ℤ)⟧) m).hom =
        δm ≫ (shiftOneHomologyIso L₀ m).inv :=
      derived_triangleOfSESδ_homology hS m
    have hmf := (DerivedCategory.homologyFunctor 𝒜 m).map_comp
      (inv (DerivedCategory.Q.map π))
      (DerivedCategory.triangleOfSESδ hS ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app L₀)
    have hinvπ := hFactorIso_inv_map_inv π m
    rw [hmf]
    simp only [assoc]
    rw [reassoc_of% hinvπ, hδ0]
  rw [hstep]
  apply (cancel_mono (shiftOneHomologyIso L₀ m).hom).1
  simp only [assoc, Iso.inv_hom_id, comp_id]
  let p := pAt (r : ℤ) p₀ m
  let q := qAt (r : ℤ) q₀ m
  let p₁ := pAt (r : ℤ) p₀ (m + 1)
  let q₁ := qAt (r : ℤ) q₀ (m + 1)
  let p' := pAt (r : ℤ) (p₀ + 1) (m + 1)
  let q' := qAt (r : ℤ) (q₀ - 1) (m + 1)
  rw [← cancel_epi (specEπ C ((r : ℤ) + 1) p q)]
  let Z1 := specZ C ((r : ℤ) + 1) p q
  have hz₀ : (specZ C (r : ℤ) p q).Factors Z1.arrow :=
    specZN_mono C le_rfl (by omega) _ Z1.factors_self
  let z₀ : (Z1 : 𝒜) ⟶ (specZ C (r : ℤ) p q : 𝒜) := (specZ C (r : ℤ) p q).factorThru _ hz₀
  let x₃ : (Z1 : 𝒜) ⟶ (khatComplex C (r : ℤ) p₀ q₀).X m :=
    z₀ ≫ subqπ (specZ C (r : ℤ) p q) (denKhat C (r : ℤ) p q)
  let x₂ : (Z1 : 𝒜) ⟶ (ahatComplex C (r : ℤ) p₀ q₀).X m :=
    z₀ ≫ subqπ (specZ C (r : ℤ) p q) (denA C (r : ℤ) p q)
  have hdz_p1 : (specZN C (r : ℤ) (p₁ + 1) (p₁ + q₁)).Factors
      (Z1.arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) := by
    refine specZN_factors_of C (r : ℤ) (p₁ + 1) (p₁ + q₁) (p₁ + q₁ + 1) rfl _ ?_ ?_
    · have hp1 : p₁ + 1 = p + ((r : ℤ) + 1) := by dsimp [p₁, p, pAt]; ring
      rw [hp1]
      exact specZN_factors_d C ((r : ℤ) + 1) p (p + q) (p₁ + q₁)
        (pqAt_succ (r : ℤ) p₀ q₀ m) _ Z1.factors_self
    · rw [assoc, HomologicalComplex.d_comp_d, comp_zero]; exact Subobject.factors_zero
  have hx₃ : x₃ ≫ (khatComplex C (r : ℤ) p₀ q₀).d m (m + 1) = 0 := by
    have hdzZ : (specZ C (r : ℤ) p₁ q₁).Factors
        (Z1.arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) :=
      specZN_mono C (by omega) (by omega) _ hdz_p1
    rw [khatComplex_d]
    refine ((assoc _ _ _).trans (subqπ_subqMap _ _ _ z₀
      ((specZ C (r : ℤ) p₁ q₁).factorThru _ hdzZ)
      (by rw [Subobject.factorThru_arrow, Subobject.factorThru_arrow_assoc]))).trans ?_
    apply (subqπ_eq_zero_iff (specZ C (r : ℤ) p₁ q₁) (denKhat C (r : ℤ) p₁ q₁) _).2
    rw [Subobject.factorThru_arrow]
    exact factors_sup_left hdz_p1
  have hx₂ : x₂ ≫ (liftSES C (r : ℤ) p₀ q₀).g.f m = x₃ := by
    dsimp only [x₂, x₃, liftSES, ahatToKhat]
    exact (assoc _ _ _).trans (subqπ_subqMap (𝟙 _) _ _ z₀ z₀ (by rw [comp_id]))
  have hdz1' : (specZ C ((r : ℤ) + 1) p' q').Factors
      (Z1.arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) :=
    specZ_d_to_specZ C (pAt_adj (r : ℤ) p₀ m) (pqAt_adj (r : ℤ) p₀ q₀ m) _ Z1.factors_self
  let z₁' := (specZ C ((r : ℤ) + 1) p' q').factorThru _ hdz1'
  have hdz0' : (specZ C (r : ℤ) p' q').Factors
      (Z1.arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q')) :=
    specZN_mono C le_rfl (by omega) _ hdz1'
  let z₀' := (specZ C (r : ℤ) p' q').factorThru _ hdz0'
  let x₁ : (Z1 : 𝒜) ⟶ L₀.X (m + 1) := z₀' ≫ specEπ C (r : ℤ) p' q'
  have hx₁ : x₁ ≫ (liftSES C (r : ℤ) p₀ q₀).f.f (m + 1) =
      x₂ ≫ (ahatComplex C (r : ℤ) p₀ q₀).d m (m + 1) := by
    have hdzA : (specZ C (r : ℤ) p₁ q₁).Factors
        (Z1.arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p₁ + q₁)) :=
      specZN_mono C (by omega) (by omega) _ hdz_p1
    let vA1 := (specZ C (r : ℤ) p₁ q₁).factorThru _ hdzA
    rw [ahatComplex_d]
    dsimp only [x₁, x₂, liftSES, adjToAhat]
    have hL : (z₀' ≫ specEπ C (r : ℤ) p' q') ≫ (adjToAhat C (r : ℤ) p₀ q₀).f (m + 1) =
        vA1 ≫ subqπ (specZ C (r : ℤ) p₁ q₁) (denA C (r : ℤ) p₁ q₁) := by
      dsimp only [adjToAhat]
      exact (assoc _ _ _).trans (subqπ_subqMap _ _ _ z₀' vA1 (by
        rw [Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow, assoc,
          ← d_eqToHom_comm (C.total (ComplexShape.up ℤ)) rfl
            (adj_tot_eq (r : ℤ) p₀ q₀ (m + 1)), eqToHom_refl, id_comp]))
    refine hL.trans ((assoc _ _ _).trans (subqπ_subqMap _ _ _ z₀ vA1 ?_)).symm
    rw [Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow]
  let c₃ := (khatComplex C (r : ℤ) p₀ q₀).liftCycles x₃ (m + 1) (by simp) hx₃
  have hleft :
      specEπ C ((r : ℤ) + 1) p q ≫
        mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
        inv (HomologicalComplex.homologyMap π m) =
      c₃ ≫ (khatComplex C (r : ℤ) p₀ q₀).homologyπ m := by
    rw [← cancel_mono (HomologicalComplex.homologyMap π m), assoc, assoc, IsIso.inv_hom_id,
      comp_id, assoc, HomologicalComplex.homologyπ_naturality]
    have hspec := mkNextPageHom_spec C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀)
      (Z1 : 𝒜) (𝟙 _) z₀ (c₃ ≫ HomologicalComplex.cyclesMap π m)
      (by exact (id_comp _).trans (Subobject.factorThru_arrow _ _ _).symm)
      (by
        rw [assoc, HomologicalComplex.cyclesMap_i, ← assoc]
        dsimp only [c₃]
        rw [HomologicalComplex.liftCycles_i]
        dsimp only [x₃, π, khatToStd]
        refine ((assoc _ _ _).trans (subqπ_subqMap (𝟙 _) _ _ z₀ z₀ (by rw [comp_id]))).trans ?_
        exact congrArg (z₀ ≫ ·) (comp_id _).symm)
    rw [id_comp] at hspec
    exact hspec.trans (assoc _ _ _)
  have hsnake := hS.δ_eq m (m + 1) (by simp) x₃ hx₃ x₂ hx₂ x₁ hx₁ (m + 2) (by simp; ring)
  have hleft' : specEπ C ((r : ℤ) + 1) p q ≫
      mkNextPageHom C m (stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
      inv (HomologicalComplex.homologyMap π m) ≫ δm =
      c₃ ≫ (khatComplex C (r : ℤ) p₀ q₀).homologyπ m ≫ δm := by
    exact ((congrArg (specEπ C ((r : ℤ) + 1) p q ≫ ·) (assoc _ _ _).symm).trans
      ((assoc _ _ _).symm.trans (congrArg (· ≫ δm) hleft))).trans (assoc _ _ _)
  refine (hleft'.trans hsnake).trans ?_
  have hright₁ := mkSpecDiff_isSpecDiff C (pAt_adj (r : ℤ) p₀ m) (pqAt_adj (r : ℤ) p₀ q₀ m)
    (Z1 : 𝒜) (𝟙 _) z₁' (by rw [id_comp, Subobject.factorThru_arrow])
  rw [id_comp] at hright₁
  rw [← assoc, hright₁]
  have hx₁d : x₁ ≫ L₀.d (m + 1) (m + 2) = 0 := by
    have : Mono (adjToAhat C (r : ℤ) p₀ q₀) := hS.mono_f
    have : Mono ((adjToAhat C (r : ℤ) p₀ q₀).f (m + 2)) :=
      (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) (m + 2)).map_mono
        (adjToAhat C (r : ℤ) p₀ q₀)
    have hx₁' : x₁ ≫ (adjToAhat C (r : ℤ) p₀ q₀).f (m + 1) =
        x₂ ≫ (ahatComplex C (r : ℤ) p₀ q₀).d m (m + 1) := hx₁
    rw [← cancel_mono ((adjToAhat C (r : ℤ) p₀ q₀).f (m + 2)), zero_comp, assoc,
      ← (adjToAhat C (r : ℤ) p₀ q₀).comm, ← assoc, hx₁', assoc,
      HomologicalComplex.d_comp_d, comp_zero]
  exact (mkNextPageHom_spec C (m + 1) (stdPageComplex_isPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1))
    (Z1 : 𝒜) z₁' z₀'
    ((liftSES C (r : ℤ) p₀ q₀).X₁.liftCycles x₁ (m + 2) (by simp; ring) hx₁d)
    (by rw [Subobject.factorThru_arrow, Subobject.factorThru_arrow])
    (by exact ((liftSES C (r : ℤ) p₀ q₀).X₁.liftCycles_i x₁ (m + 2)
          (by simp; ring) hx₁d).trans
          (congrArg (z₀' ≫ ·) (comp_id _).symm))).symm.trans (assoc _ _ _).symm

end ColumnFiltration

end Mo479597Proof

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_479597.main := by
  intro 𝒜 _ _ _ C _ _ r p₀ q₀
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Mo479597Proof.stdPageComplex C (r : ℤ) p₀ q₀, fun _ => CategoryTheory.Iso.refl _,
      Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀, fun m => ?_⟩
    have hK := Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀
    have := Mo479597Proof.mkNextPageHom_isIso C (Int.natCast_nonneg r) m hK
    refine ⟨CategoryTheory.asIso (Mo479597Proof.mkNextPageHom C m hK), ?_⟩
    intro W z₁ z₀ c hz hc
    exact Mo479597Proof.mkNextPageHom_spec C m hK W z₁ z₀ c hz hc
  · intro m
    refine ⟨Mo479597Proof.mkSpecDiff C
        (Mo479597Proof.pAt_adj (r : ℤ) p₀ m) (Mo479597Proof.pqAt_adj (r : ℤ) p₀ q₀ m),
      Mo479597Proof.mkSpecDiff_isSpecDiff C _ _, fun δ hδ =>
        Mo479597Proof.isSpecDiff_unique C _ _ hδ⟩
  · intro K L eK eL αK αL δ hK hL hαK hαL hδ
    obtain ⟨φ₀, hφ₀⟩ := Mo479597Proof.std_derived_lift C r p₀ q₀
    let iK := Mo479597Proof.isoOfIsPageComplex C hK
    let iL := Mo479597Proof.isoOfIsPageComplex C hL
    let iLs : (Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1))⟦(1 : ℤ)⟧ ≅ L⟦(1 : ℤ)⟧ :=
      (CategoryTheory.shiftFunctor (CochainComplex 𝒜 ℤ) (1 : ℤ)).mapIso iL
    refine ⟨DerivedCategory.Q.map iK.inv ≫ φ₀ ≫ DerivedCategory.Q.map iLs.hom, ?_⟩
    intro m
    have hαK_eq : (αK m).hom =
        Mo479597Proof.mkNextPageHom C m
          (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
        HomologicalComplex.homologyMap iK.hom m := by
      rw [Mo479597Proof.isNextPageIso_eq C m hK (hαK m),
        ← CategoryTheory.cancel_epi (OMA.S_mo_479597.specEπ C ((r : ℤ) + 1) _ _)]
      let p := OMA.S_mo_479597.pAt (r : ℤ) p₀ m
      let q := OMA.S_mo_479597.qAt (r : ℤ) q₀ m
      have hz₀ := Mo479597Proof.specZN_mono C le_rfl
        (show p + (r : ℤ) ≤ p + ((r : ℤ) + 1) by omega) _
        (OMA.S_mo_479597.specZ C ((r : ℤ) + 1) p q).factors_self
      let z₀ := (OMA.S_mo_479597.specZ C (r : ℤ) p q).factorThru _ hz₀
      have hcoc : (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) ≫
          (Mo479597Proof.stdPageComplex C (r : ℤ) p₀ q₀).d m (m + 1) = 0 := by
        rw [Mo479597Proof.stdPageComplex_d]
        have hz' := Mo479597Proof.specZ_d_to_specZ C
          (Mo479597Proof.pAt_succ (r : ℤ) p₀ m) (Mo479597Proof.pqAt_succ (r : ℤ) p₀ q₀ m) _
          (CategoryTheory.Subobject.factors_comp_arrow z₀)
        refine ((CategoryTheory.Category.assoc _ _ _).trans
          (Mo479597Proof.mkSpecDiff_isSpecDiff C
            (Mo479597Proof.pAt_succ (r : ℤ) p₀ m)
            (Mo479597Proof.pqAt_succ (r : ℤ) p₀ q₀ m) _ z₀
            ((OMA.S_mo_479597.specZ C (r : ℤ) _ _).factorThru _ (by simpa using hz'))
            (by rw [CategoryTheory.Subobject.factorThru_arrow]))).trans ?_
        apply (Mo479597Proof.specEπ_eq_zero_iff C (r : ℤ) _ _ _).2
        rw [CategoryTheory.Subobject.factorThru_arrow,
          CategoryTheory.Subobject.factorThru_arrow_assoc]
        apply Mo479597Proof.factors_sup_left
        refine Mo479597Proof.specZN_factors_of C ((r : ℤ) - 1) _ _ _ rfl _ ?_ ?_
        · have hp₁ : OMA.S_mo_479597.pAt (r : ℤ) p₀ (m + 1) + 1 = p + ((r : ℤ) + 1) := by
            dsimp [p, OMA.S_mo_479597.pAt]; ring
          rw [hp₁]
          exact Mo479597Proof.specZN_factors_d C ((r : ℤ) + 1) p (p + q) _
            (Mo479597Proof.pqAt_succ (r : ℤ) p₀ q₀ m) _
            (OMA.S_mo_479597.specZ C ((r : ℤ) + 1) p q).factors_self
        · rw [CategoryTheory.Category.assoc, HomologicalComplex.d_comp_d,
            CategoryTheory.Limits.comp_zero]
          exact CategoryTheory.Subobject.factors_zero
      let c₀ := (Mo479597Proof.stdPageComplex C (r : ℤ) p₀ q₀).liftCycles _ (m + 1) (by simp) hcoc
      have h₁ := Mo479597Proof.mkNextPageHom_spec C m hK _ (𝟙 _) z₀
        (c₀ ≫ HomologicalComplex.cyclesMap iK.hom m)
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Subobject.factorThru_arrow])
        (by let hc := (Mo479597Proof.stdPageComplex C (r : ℤ) _ _).liftCycles_i
              (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) _ (by simp) hcoc;
            refine (CategoryTheory.Category.assoc _ _ _).trans ?_;
            rw [HomologicalComplex.cyclesMap_i, ← CategoryTheory.Category.assoc];
            exact (congrArg (· ≫ _) hc).trans (CategoryTheory.Category.assoc _ _ _))
      have h₂ := Mo479597Proof.mkNextPageHom_spec C m
        (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) _ (𝟙 _) z₀ c₀
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Subobject.factorThru_arrow])
        (by let h := (Mo479597Proof.stdPageComplex C (r : ℤ) _ _).liftCycles_i
              (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) _ (by simp) hcoc;
            refine h.trans ?_;
            exact congrArg (z₀ ≫ ·) (CategoryTheory.Category.comp_id _).symm)
      rw [CategoryTheory.Category.id_comp] at h₁ h₂
      rw [h₁, CategoryTheory.Category.assoc, ← HomologicalComplex.homologyπ_naturality,
        ← CategoryTheory.Category.assoc, ← h₂, CategoryTheory.Category.assoc]
    have hαL_eq : (αL (m + 1)).hom =
        Mo479597Proof.mkNextPageHom C (m + 1)
          (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) ≫
        HomologicalComplex.homologyMap iL.hom (m + 1) := by
      rw [Mo479597Proof.isNextPageIso_eq C (m + 1) hL (hαL (m + 1)),
        ← CategoryTheory.cancel_epi (OMA.S_mo_479597.specEπ C ((r : ℤ) + 1) _ _)]
      let p := OMA.S_mo_479597.pAt (r : ℤ) (p₀ + 1) (m + 1)
      let q := OMA.S_mo_479597.qAt (r : ℤ) (q₀ - 1) (m + 1)
      have hz₀ := Mo479597Proof.specZN_mono C le_rfl
        (show p + (r : ℤ) ≤ p + ((r : ℤ) + 1) by omega) _
        (OMA.S_mo_479597.specZ C ((r : ℤ) + 1) p q).factors_self
      let z₀ := (OMA.S_mo_479597.specZ C (r : ℤ) p q).factorThru _ hz₀
      have hcoc : (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) ≫
          (Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)).d (m + 1) (m + 1 + 1) = 0 := by
        rw [Mo479597Proof.stdPageComplex_d]
        have hz' := Mo479597Proof.specZ_d_to_specZ C
          (Mo479597Proof.pAt_succ (r : ℤ) (p₀ + 1) (m + 1))
          (Mo479597Proof.pqAt_succ (r : ℤ) (p₀ + 1) (q₀ - 1) (m + 1)) _
          (CategoryTheory.Subobject.factors_comp_arrow z₀)
        refine ((CategoryTheory.Category.assoc _ _ _).trans
          (Mo479597Proof.mkSpecDiff_isSpecDiff C
            (Mo479597Proof.pAt_succ (r : ℤ) (p₀ + 1) (m + 1))
            (Mo479597Proof.pqAt_succ (r : ℤ) (p₀ + 1) (q₀ - 1) (m + 1)) _ z₀
            ((OMA.S_mo_479597.specZ C (r : ℤ) _ _).factorThru _ (by simpa using hz'))
            (by rw [CategoryTheory.Subobject.factorThru_arrow]))).trans ?_
        apply (Mo479597Proof.specEπ_eq_zero_iff C (r : ℤ) _ _ _).2
        rw [CategoryTheory.Subobject.factorThru_arrow,
          CategoryTheory.Subobject.factorThru_arrow_assoc]
        apply Mo479597Proof.factors_sup_left
        refine Mo479597Proof.specZN_factors_of C ((r : ℤ) - 1) _ _ _ rfl _ ?_ ?_
        · have hp₁ :
              OMA.S_mo_479597.pAt (r : ℤ) (p₀ + 1) (m + 1 + 1) + 1 = p + ((r : ℤ) + 1) := by
            dsimp [p, OMA.S_mo_479597.pAt]; ring
          rw [hp₁]
          exact Mo479597Proof.specZN_factors_d C ((r : ℤ) + 1) p (p + q) _
            (Mo479597Proof.pqAt_succ (r : ℤ) (p₀ + 1) (q₀ - 1) (m + 1)) _
            (OMA.S_mo_479597.specZ C ((r : ℤ) + 1) p q).factors_self
        · rw [CategoryTheory.Category.assoc, HomologicalComplex.d_comp_d,
            CategoryTheory.Limits.comp_zero]
          exact CategoryTheory.Subobject.factors_zero
      let c₀ := (Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)).liftCycles _
        (m + 1 + 1) (by simp) hcoc
      have h₁ := Mo479597Proof.mkNextPageHom_spec C (m + 1) hL _ (𝟙 _) z₀
        (c₀ ≫ HomologicalComplex.cyclesMap iL.hom (m + 1))
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Subobject.factorThru_arrow])
        (by let hc := (Mo479597Proof.stdPageComplex C (r : ℤ) _ _).liftCycles_i
              (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) _ (by simp) hcoc;
            refine (CategoryTheory.Category.assoc _ _ _).trans ?_;
            rw [HomologicalComplex.cyclesMap_i, ← CategoryTheory.Category.assoc];
            exact (congrArg (· ≫ _) hc).trans (CategoryTheory.Category.assoc _ _ _))
      have h₂ := Mo479597Proof.mkNextPageHom_spec C (m + 1)
        (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) _ (𝟙 _) z₀ c₀
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Subobject.factorThru_arrow])
        (by let h := (Mo479597Proof.stdPageComplex C (r : ℤ) _ _).liftCycles_i
              (z₀ ≫ OMA.S_mo_479597.specEπ C (r : ℤ) p q) _ (by simp) hcoc;
            refine h.trans ?_;
            exact congrArg (z₀ ≫ ·) (CategoryTheory.Category.comp_id _).symm)
      rw [CategoryTheory.Category.id_comp] at h₁ h₂
      rw [h₁, CategoryTheory.Category.assoc, ← HomologicalComplex.homologyπ_naturality,
        ← CategoryTheory.Category.assoc, ← h₂, CategoryTheory.Category.assoc]
    have hδ_eq := Mo479597Proof.isSpecDiff_unique C
      (Mo479597Proof.pAt_adj (r : ℤ) p₀ m) (Mo479597Proof.pqAt_adj (r : ℤ) p₀ q₀ m) (hδ m)
    have hshift :
        (OMA.S_mo_479597.shiftOneHomologyIso
            (Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) m).inv ≫
          HomologicalComplex.homologyMap iLs.hom m =
        HomologicalComplex.homologyMap iL.hom (m + 1) ≫
          (OMA.S_mo_479597.shiftOneHomologyIso L m).inv := by
      dsimp [OMA.S_mo_479597.shiftOneHomologyIso, iLs]
      exact (((HomologicalComplex.homologyFunctor 𝒜 (ComplexShape.up ℤ) 0).shiftIso
        (1 : ℤ) m (m + 1) (add_comm 1 m)).inv.naturality iL.hom).symm
    change (Mo479597Proof.hFactorIso K m).inv ≫
        (DerivedCategory.homologyFunctor 𝒜 m).map
          (DerivedCategory.Q.map iK.inv ≫ φ₀ ≫ DerivedCategory.Q.map iLs.hom) ≫
        (Mo479597Proof.hFactorIso (L⟦(1 : ℤ)⟧) m).hom =
      (αK m).inv ≫ δ m ≫ (αL (m + 1)).hom ≫ (OMA.S_mo_479597.shiftOneHomologyIso L m).inv
    have hφ₀' :
        Mo479597Proof.mkNextPageHom C m
          (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) p₀ q₀) ≫
          (Mo479597Proof.hFactorIso
            (Mo479597Proof.stdPageComplex C (r : ℤ) p₀ q₀) m).inv ≫
          (DerivedCategory.homologyFunctor 𝒜 m).map φ₀ ≫
          (Mo479597Proof.hFactorIso
            ((Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1))⟦(1 : ℤ)⟧) m).hom =
        Mo479597Proof.mkSpecDiff C
          (Mo479597Proof.pAt_adj (r : ℤ) p₀ m) (Mo479597Proof.pqAt_adj (r : ℤ) p₀ q₀ m) ≫
          Mo479597Proof.mkNextPageHom C (m + 1)
            (Mo479597Proof.stdPageComplex_isPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) ≫
          (OMA.S_mo_479597.shiftOneHomologyIso
            (Mo479597Proof.stdPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1)) m).inv := hφ₀ m
    have hinvK :
        HomologicalComplex.homologyMap iK.hom m ≫
          (Mo479597Proof.hFactorIso K m).inv ≫
          (DerivedCategory.homologyFunctor 𝒜 m).map (DerivedCategory.Q.map iK.inv) =
        (Mo479597Proof.hFactorIso
          (Mo479597Proof.stdPageComplex C (r : ℤ) p₀ q₀) m).inv := by
      rw [← CategoryTheory.Category.assoc, Mo479597Proof.hFactorIso_inv_naturality,
        CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, CategoryTheory.Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Category.comp_id]
    rw [← CategoryTheory.cancel_epi (αK m).hom, CategoryTheory.Iso.hom_inv_id_assoc,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Category.assoc ((DerivedCategory.homologyFunctor 𝒜 m).map _),
      CategoryTheory.Category.assoc ((DerivedCategory.homologyFunctor 𝒜 m).map φ₀),
      Mo479597Proof.hFactorIso_hom_naturality, hαK_eq, CategoryTheory.Category.assoc,
      reassoc_of% hinvK, reassoc_of% hφ₀', hshift,
      ← CategoryTheory.Category.assoc (Mo479597Proof.mkNextPageHom C (m + 1) _),
      ← hαL_eq, ← hδ_eq]
