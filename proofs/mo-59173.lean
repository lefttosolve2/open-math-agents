import OMAStatements.S_mo_59173

/-!
# Disproof of mo-59173

Source: https://mathoverflow.net/questions/59173
Credit: @kent234535

Counterexample over `k = ℚ`:
- `C = ℚ[X]`, `u = X^2 - 1`, `v = X(X^2 - 1)`,
- `A = ℚ[u, v] ⊂ C` (the coordinate ring of the nodal cubic `v^2 = u^2(u+1)`),
- `B = Localization.Away (X - 1 : C)` (the coordinate ring of `𝔸¹ \ {1}`),
- `X = Spec B`, `Y = Spec A`, `f : X ⟶ Y` induced by `A ↪ B`.

`B` is a PID (hence every stalk of `X` is a regular local ring), `X` is connected,
both `X` and `Y` are Noetherian of finite type over `ℚ` and of Krull dimension `≤ 1 < ⊤`,
and `f` is universally injective (`radiciel`) and surjective.
If `f = u ≫ i` with `u : X ⟶ Z` a universal homeomorphism and `i : Z ⟶ Y` an immersion,
then `i` is a surjective immersion. Pulling back along the normalization `ν : Spec C ⟶ Y`
yields a homeomorphism `Spec (C ⊗_A B) ≃ₜ Spec C`, contradicting the fact that `Spec C`
is connected while `C ⊗_A B` contains a nontrivial idempotent `1 - (1 ⊗ₜ (X - 1)⁻¹) * (X ⊗ₜ 1 - 1)`.
-/

namespace OMA.P_mo_59173

noncomputable section

open AlgebraicGeometry CategoryTheory Classical

-- Wrap C = Polynomial ℚ as an opaque def so Polynomial.module never clashes with Algebra A C
def C : Type := Polynomial ℚ

instance : CommRing C := inferInstanceAs (CommRing (Polynomial ℚ))
instance : IsDomain C := inferInstanceAs (IsDomain (Polynomial ℚ))
instance : IsPrincipalIdealRing C := inferInstanceAs (IsPrincipalIdealRing (Polynomial ℚ))
instance : Algebra ℚ C := inferInstanceAs (Algebra ℚ (Polynomial ℚ))
instance : Algebra.FiniteType ℚ C := inferInstanceAs (Algebra.FiniteType ℚ (Polynomial ℚ))
instance : IsNoetherianRing C := inferInstanceAs (IsNoetherianRing (Polynomial ℚ))

def toPoly : C ≃ₐ[ℚ] Polynomial ℚ := AlgEquiv.refl
def ofPoly : Polynomial ℚ ≃ₐ[ℚ] C := AlgEquiv.refl

def tC : C := ofPoly Polynomial.X
def uC : C := tC ^ 2 - 1
def vC : C := tC * (tC ^ 2 - 1)

def gensA : Set C := {uC, vC}
abbrev subalgA : Subalgebra ℚ C := Algebra.adjoin ℚ gensA
def A : Type := subalgA

instance : CommRing A := inferInstanceAs (CommRing subalgA)
instance : IsDomain A := inferInstanceAs (IsDomain subalgA)
instance : Algebra ℚ A := inferInstanceAs (Algebra ℚ subalgA)

def valA : A →ₐ[ℚ] C := subalgA.val
def mkA (x : C) (hx : x ∈ subalgA) : A := (⟨x, hx⟩ : subalgA)

instance : Algebra A C := valA.toRingHom.toAlgebra

lemma valA_eq (a : A) : valA a = algebraMap A C a := rfl
lemma valA_inj : Function.Injective valA := Subtype.val_injective
lemma A_ext {a b : A} (h : valA a = valA b) : a = b := valA_inj h

def uA : A := mkA uC (Algebra.subset_adjoin (by simp [gensA]))
def vA : A := mkA vC (Algebra.subset_adjoin (by simp [gensA]))

lemma uA_val : valA uA = tC ^ 2 - 1 := rfl
lemma vA_val : valA vA = tC * (tC ^ 2 - 1) := rfl

instance : Algebra.FiniteType ℚ A := by
  refine ⟨⟨({uA, vA} : Finset A), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hmem : ∀ y (hy : y ∈ Algebra.adjoin ℚ gensA),
      mkA y hy ∈ Algebra.adjoin ℚ (({uA, vA} : Finset A) : Set A) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · change uA ∈ Algebra.adjoin ℚ (({uA, vA} : Finset A) : Set A)
        exact Algebra.subset_adjoin (by simp)
      · change vA ∈ Algebra.adjoin ℚ (({uA, vA} : Finset A) : Set A)
        exact Algebra.subset_adjoin (by simp)
    | algebraMap r =>
      change algebraMap ℚ A r ∈ Algebra.adjoin ℚ (({uA, vA} : Finset A) : Set A)
      exact Subalgebra.algebraMap_mem _ r
    | add x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change mkA x₁ h₁ + mkA x₂ h₂ ∈ _
      exact Subalgebra.add_mem _ ih₁ ih₂
    | mul x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change mkA x₁ h₁ * mkA x₂ h₂ ∈ _
      exact Subalgebra.mul_mem _ ih₁ ih₂
  exact hmem x hx

instance : IsNoetherianRing A :=
  Algebra.FiniteType.isNoetherianRing ℚ A

-- Wrap B = Localization.Away (X - 1 : ℚ[X]) as an opaque def so OreLocalization instances never clash
abbrev PolyB : Type := Localization.Away (Polynomial.X - 1 : Polynomial ℚ)
def B : Type := PolyB

instance : CommRing B := inferInstanceAs (CommRing PolyB)
instance : Algebra ℚ B := inferInstanceAs (Algebra ℚ PolyB)

def toPolyB : B ≃ₐ[ℚ] PolyB := AlgEquiv.refl
def ofPolyB : PolyB ≃ₐ[ℚ] B := AlgEquiv.refl

noncomputable def polyBMap : Polynomial ℚ →ₐ[ℚ] B :=
  ofPolyB.toAlgHom.comp (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) PolyB)

def algCB : C →ₐ[ℚ] B :=
  polyBMap.comp toPoly.toAlgHom

instance : Algebra C B := algCB.toRingHom.toAlgebra

lemma algebraMap_CB_eq (p : C) :
    algebraMap C B p = algebraMap (Polynomial ℚ) PolyB (toPoly p) := rfl

instance : IsDomain B :=
  IsLocalization.isDomain_of_le_nonZeroDivisors PolyB
    (M := Submonoid.powers (Polynomial.X - 1 : Polynomial ℚ)) (by
    rintro _ ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hpow
    have h1 := congrArg (Polynomial.eval 0) hpow
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      zero_sub, Polynomial.eval_zero] at h1
    exact pow_ne_zero k (by norm_num) h1)

instance : IsPrincipalIdealRing B := ⟨fun I => by
  let I' : Ideal PolyB := I
  set g : Polynomial ℚ := Submodule.IsPrincipal.generator (I'.comap (algebraMap (Polynomial ℚ) PolyB))
  have hgen : I'.comap (algebraMap (Polynomial ℚ) PolyB) = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hspan : I' = Ideal.span {algebraMap (Polynomial ℚ) PolyB g} := by
    have h1 : Ideal.map (algebraMap (Polynomial ℚ) PolyB)
        (I'.comap (algebraMap (Polynomial ℚ) PolyB)) = I' :=
      IsLocalization.map_comap (Submonoid.powers (Polynomial.X - 1 : Polynomial ℚ)) PolyB I'
    rw [← h1, hgen, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨(algebraMap (Polynomial ℚ) PolyB g : B), hspan⟩⟩⟩

def tB : B := algebraMap C B tC
def invTm1 : B := IsLocalization.Away.invSelf (S := PolyB) (Polynomial.X - 1 : Polynomial ℚ)

lemma tm1_mul_inv : (tB - 1) * invTm1 = 1 := by
  dsimp [tB, invTm1]
  have h : algebraMap C B tC - 1 = algebraMap (Polynomial ℚ) PolyB (Polynomial.X - 1) := by
    rw [algebraMap_CB_eq, map_sub, map_one]; rfl
  rw [h]
  exact IsLocalization.Away.mul_invSelf (S := PolyB) (Polynomial.X - 1 : Polynomial ℚ)

lemma inv_mul_tm1 : invTm1 * (tB - 1) = 1 := by
  rw [mul_comm]; exact tm1_mul_inv

lemma polyB_mk'_eq (b : B) :
    ∃ (p : Polynomial ℚ) (k : ℕ),
      b = polyBMap p * invTm1 ^ k ∧
      b * polyBMap ((Polynomial.X - 1) ^ k) = polyBMap p := by
  rcases IsLocalization.mk'_surjective (Submonoid.powers (Polynomial.X - 1 : Polynomial ℚ)) (toPolyB b) with
    ⟨⟨p, ⟨_, k, rfl⟩⟩, hmk⟩
  let s : Submonoid.powers (Polynomial.X - 1 : Polynomial ℚ) := ⟨(Polynomial.X - 1) ^ k, ⟨k, rfl⟩⟩
  have h1 : b * polyBMap ((Polynomial.X - 1) ^ k) = polyBMap p := by
    apply toPolyB.injective
    rw [map_mul]
    have hs : toPolyB (polyBMap ((Polynomial.X - 1) ^ k)) =
        algebraMap (Polynomial ℚ) PolyB (s : Polynomial ℚ) := rfl
    have hp : toPolyB (polyBMap p) = algebraMap (Polynomial ℚ) PolyB p := rfl
    have hb : toPolyB b = IsLocalization.mk' PolyB p s := hmk.symm
    rw [hs, hp, hb, mul_comm]
    exact IsLocalization.mk'_spec' PolyB p s
  have hinv : invTm1 ^ k * polyBMap ((Polynomial.X - 1) ^ k) = 1 := by
    have hsub : polyBMap (Polynomial.X - 1) = tB - 1 := by
      rw [map_sub, map_one]; rfl
    rw [map_pow, hsub, ← mul_pow, inv_mul_tm1, one_pow]
  refine ⟨p, k, ?_, h1⟩
  calc b = (invTm1 ^ k * polyBMap ((Polynomial.X - 1) ^ k)) * b := by rw [hinv, one_mul]
    _ = invTm1 ^ k * (b * polyBMap ((Polynomial.X - 1) ^ k)) := by ring
    _ = invTm1 ^ k * polyBMap p := by rw [h1]
    _ = polyBMap p * invTm1 ^ k := mul_comm _ _

instance : Algebra.FiniteType ℚ B := by
  refine ⟨⟨({tB, invTm1} : Finset B), ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  let S : Subalgebra ℚ B := Algebra.adjoin ℚ (({tB, invTm1} : Finset B) : Set B)
  have htB : tB ∈ S := Algebra.subset_adjoin (by simp)
  have hinv : invTm1 ∈ S := Algebra.subset_adjoin (by simp)
  have hC : ∀ p : Polynomial ℚ, polyBMap p ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hq : polyBMap (Polynomial.C q) = algebraMap ℚ B q := polyBMap.commutes q
      have ht : polyBMap Polynomial.X = tB := rfl
      rw [hq, ht]
      exact S.mul_mem (S.algebraMap_mem q) (S.pow_mem htB n)
  rcases polyB_mk'_eq b with ⟨p, k, hmk, _⟩
  rw [hmk]
  exact S.mul_mem (hC p) (S.pow_mem hinv k)

instance : IsNoetherianRing B :=
  Algebra.FiniteType.isNoetherianRing ℚ B

def phi : A →ₐ[ℚ] B :=
  algCB.comp valA

instance instAlgebraAB : Algebra A B := phi.toRingHom.toAlgebra

instance : IsScalarTower A C B :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma algebraMap_AB_eq (a : A) : algebraMap A B a = algebraMap C B (valA a) := rfl

lemma algebraMap_AB_uA : algebraMap A B uA = (tB - 1) * (tB + 1) := by
  rw [algebraMap_AB_eq, uA_val, map_sub, map_pow, map_one]
  change tB ^ 2 - 1 = (tB - 1) * (tB + 1)
  ring

lemma algebraMap_AB_inj : Function.Injective (algebraMap A B) := by
  intro a₁ a₂ h
  have h1 : algebraMap (Polynomial ℚ) PolyB (toPoly (valA a₁)) =
      algebraMap (Polynomial ℚ) PolyB (toPoly (valA a₂)) := h
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) PolyB) := by
    apply IsLocalization.injective PolyB (M := Submonoid.powers (Polynomial.X - 1 : Polynomial ℚ))
    rintro x ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hpow
    have h0 := congrArg (Polynomial.eval 0) hpow
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      zero_sub, Polynomial.eval_zero] at h0
    exact pow_ne_zero k (by norm_num) h0
  exact valA_inj (toPoly.injective (hinj h1))

-- Every element of C is of the form valA a + tC * valA b
lemma poly_decomp_pow (n : ℕ) : ∃ a b : A, tC ^ n = valA a + tC * valA b := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, b, hab⟩
    refine ⟨(uA + 1) * b, a, ?_⟩
    rw [pow_succ', hab, mul_add, ← mul_assoc, ← sq]
    have hsq : tC ^ 2 = valA (uA + 1) := by simp [uA_val]
    rw [hsq, map_mul]
    ring

lemma poly_decomp (p : C) : ∃ a b : A, p = valA a + tC * valA b := by
  let q := toPoly p
  have hq : ∃ a b : A, ofPoly q = valA a + tC * valA b := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rcases hp₁ with ⟨ap, bp, hp⟩
      rcases hp₂ with ⟨aq, bq, hq⟩
      exact ⟨ap + aq, bp + bq, by rw [map_add, hp, hq, map_add, map_add]; ring⟩
    | monomial n c =>
      rcases poly_decomp_pow n with ⟨a, b, hab⟩
      refine ⟨algebraMap ℚ A c * a, algebraMap ℚ A c * b, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change (algebraMap ℚ C c) * tC ^ n = _
      rw [hab, ← valA.commutes c, map_mul, map_mul]
      ring
  exact hq

lemma uC_mul_mem_A (p : C) : ∃ a : A, uC * p = valA a := by
  rcases poly_decomp p with ⟨a, b, rfl⟩
  refine ⟨uA * a + vA * b, ?_⟩
  simp only [map_add, map_mul, uA_val, vA_val, uC]
  ring

lemma exists_pow_uA_mul_B (b : B) :
    ∃ (n : ℕ) (a : A), (algebraMap A B uA) ^ n * b = algebraMap A B a := by
  rcases polyB_mk'_eq b with ⟨p, k, _, h1⟩
  rcases uC_mul_mem_A (ofPoly p * (tC + 1) ^ k) with ⟨a, ha⟩
  refine ⟨k + 1, a, ?_⟩
  have hu : algebraMap A B uA = polyBMap ((Polynomial.X - 1) * (Polynomial.X + 1)) := by
    rw [algebraMap_AB_eq, uA_val, algebraMap_CB_eq]
    change polyBMap (Polynomial.X ^ 2 - 1) = _
    congr 1; ring
  have hu0 : algebraMap A B uA = algebraMap C B uC := rfl
  have hpB : polyBMap p = algebraMap C B (ofPoly p) := rfl
  have htpB : polyBMap ((Polynomial.X + 1) ^ k) = algebraMap C B ((tC + 1) ^ k) := rfl
  calc (algebraMap A B uA) ^ (k + 1) * b
      = algebraMap C B uC * (polyBMap ((Polynomial.X - 1) * (Polynomial.X + 1)) ^ k * b) := by
          rw [pow_succ', mul_assoc, ← hu0, hu]
    _ = algebraMap C B uC * (polyBMap ((Polynomial.X + 1) ^ k) *
          (b * polyBMap ((Polynomial.X - 1) ^ k))) := by
          have hmul : polyBMap ((Polynomial.X - 1) * (Polynomial.X + 1)) ^ k =
              polyBMap ((Polynomial.X + 1) ^ k) * polyBMap ((Polynomial.X - 1) ^ k) := by
            rw [← map_pow, mul_comm (Polynomial.X - 1), mul_pow, map_mul]
          rw [hmul]; ring
    _ = algebraMap C B uC * (algebraMap C B ((tC + 1) ^ k) * algebraMap C B (ofPoly p)) := by
          rw [h1, htpB, hpB]
    _ = algebraMap C B (uC * (ofPoly p * (tC + 1) ^ k)) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
    _ = algebraMap A B a := by rw [ha]; rfl

-- Evaluations at t = 1 and t = -1
def evNeg1P : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (-1)

lemma evNeg1P_tm1 : IsUnit (evNeg1P (Polynomial.X - 1)) := by
  simp [evNeg1P]
  norm_num

noncomputable def evNeg1Poly : PolyB →+* ℚ :=
  IsLocalization.Away.lift (Polynomial.X - 1) evNeg1P_tm1

def evNeg1 : B →+* ℚ := evNeg1Poly

lemma evNeg1_poly (p : Polynomial ℚ) :
    evNeg1 (polyBMap p) = p.eval (-1) := by
  change evNeg1Poly (algebraMap (Polynomial ℚ) PolyB p) = p.eval (-1)
  simp [evNeg1Poly, evNeg1P]

lemma evNeg1_algebraMap (p : C) : evNeg1 (algebraMap C B p) = (toPoly p).eval (-1) :=
  evNeg1_poly (toPoly p)

lemma evNeg1_tB : evNeg1 tB = -1 := by
  dsimp [tB]; rw [evNeg1_algebraMap]
  change (Polynomial.X : Polynomial ℚ).eval (-1) = -1
  simp

lemma evNeg1_invTm1 : evNeg1 invTm1 = -(1 / 2 : ℚ) := by
  have h : evNeg1 ((tB - 1) * invTm1) = 1 := by rw [tm1_mul_inv, map_one]
  rw [map_mul, map_sub, map_one, evNeg1_tB] at h
  linarith

def ev1A : A →+* ℚ := (Polynomial.evalRingHom 1).comp (toPoly.toRingHom.comp valA.toRingHom)

lemma evNeg1_eq_ev1A (a : A) : evNeg1 (algebraMap A B a) = ev1A a := by
  rcases a with ⟨x, hx⟩
  change evNeg1 (algebraMap A B (mkA x hx)) = ev1A (mkA x hx)
  rw [algebraMap_AB_eq, evNeg1_algebraMap]
  change (toPoly x).eval (-1) = (toPoly x).eval 1
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · change ((Polynomial.X : Polynomial ℚ) ^ 2 - 1).eval (-1) =
        ((Polynomial.X : Polynomial ℚ) ^ 2 - 1).eval 1
      simp
    · change ((Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 2 - 1)).eval (-1) =
        ((Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 2 - 1)).eval 1
      simp
  | algebraMap r => simp
  | add x₁ x₂ _ _ hx hy => simp [map_add, hx, hy]
  | mul x₁ x₂ _ _ hx hy => simp [map_mul, hx, hy]

lemma sub_ev1A_mem_span (a : A) :
    a - algebraMap ℚ A (ev1A a) ∈ Ideal.span ({uA, vA} : Set A) := by
  rcases a with ⟨x, hx⟩
  have hmem : ∀ y (hy : y ∈ Algebra.adjoin ℚ gensA),
      mkA y hy - algebraMap ℚ A (ev1A (mkA y hy)) ∈ Ideal.span ({uA, vA} : Set A) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · have hev : ev1A uA = 0 := by
          change ((Polynomial.X : Polynomial ℚ) ^ 2 - 1).eval 1 = 0
          simp
        change uA - algebraMap ℚ A (ev1A uA) ∈ _
        rw [hev, map_zero, sub_zero]
        exact Ideal.subset_span (by simp)
      · have hev : ev1A vA = 0 := by
          change ((Polynomial.X : Polynomial ℚ) * (Polynomial.X ^ 2 - 1)).eval 1 = 0
          simp
        change vA - algebraMap ℚ A (ev1A vA) ∈ _
        rw [hev, map_zero, sub_zero]
        exact Ideal.subset_span (by simp)
    | algebraMap r =>
      have hev : ev1A (algebraMap ℚ A r) = r := by
        change (toPoly (algebraMap ℚ C r)).eval 1 = r
        simp
      change algebraMap ℚ A r - algebraMap ℚ A (ev1A (algebraMap ℚ A r)) ∈ _
      rw [hev, sub_self]
      exact Ideal.zero_mem _
    | add x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change (mkA x₁ h₁ + mkA x₂ h₂) - algebraMap ℚ A (ev1A (mkA x₁ h₁ + mkA x₂ h₂)) ∈ _
      rw [map_add, map_add]
      have hsplit : (mkA x₁ h₁ + mkA x₂ h₂) - (algebraMap ℚ A (ev1A (mkA x₁ h₁)) +
          algebraMap ℚ A (ev1A (mkA x₂ h₂))) =
          (mkA x₁ h₁ - algebraMap ℚ A (ev1A (mkA x₁ h₁))) +
          (mkA x₂ h₂ - algebraMap ℚ A (ev1A (mkA x₂ h₂))) := by ring
      rw [hsplit]
      exact Ideal.add_mem _ ih₁ ih₂
    | mul x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change (mkA x₁ h₁ * mkA x₂ h₂) - algebraMap ℚ A (ev1A (mkA x₁ h₁ * mkA x₂ h₂)) ∈ _
      rw [map_mul, map_mul]
      have hsplit : (mkA x₁ h₁ * mkA x₂ h₂) - (algebraMap ℚ A (ev1A (mkA x₁ h₁)) *
          algebraMap ℚ A (ev1A (mkA x₂ h₂))) =
          (mkA x₁ h₁ - algebraMap ℚ A (ev1A (mkA x₁ h₁))) * mkA x₂ h₂ +
          algebraMap ℚ A (ev1A (mkA x₁ h₁)) * (mkA x₂ h₂ - algebraMap ℚ A (ev1A (mkA x₂ h₂))) := by ring
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih₁) (Ideal.mul_mem_left _ _ ih₂)
  exact hmem x hx

lemma sub_evNeg1_mem_span (b : B) :
    ∃ b' : B, b - algebraMap ℚ B (evNeg1 b) = (tB + 1) * b' := by
  rcases polyB_mk'_eq b with ⟨p, k, _, h1⟩
  set q : ℚ := evNeg1 b
  set g : Polynomial ℚ := p - Polynomial.C q * (Polynomial.X - 1) ^ k
  have hq : q * (-2 : ℚ) ^ k = p.eval (-1) := by
    have hev := congr_arg evNeg1 h1
    rw [map_mul, evNeg1_poly, evNeg1_poly] at hev
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
    norm_num at hev
    exact hev
  have hroot : Polynomial.IsRoot g (-1) := by
    dsimp [g, Polynomial.IsRoot]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have h12 : (-1 - 1 : ℚ) = -2 := by norm_num
    rw [h12, ← hq, sub_self]
  have hdvd : (Polynomial.X + 1) ∣ g := by
    have h := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa [sub_neg_eq_add] using h
  rcases hdvd with ⟨r, hr⟩
  refine ⟨polyBMap r * invTm1 ^ k, ?_⟩
  have hpowB : polyBMap ((Polynomial.X - 1) ^ k) = (tB - 1) ^ k := by
    have hsub : polyBMap (Polynomial.X - 1) = tB - 1 := by
      rw [map_sub, map_one]; rfl
    rw [map_pow, hsub]
  have hmul : (b - algebraMap ℚ B q) * (tB - 1) ^ k = polyBMap g := by
    rw [sub_mul, ← hpowB, h1]
    have hqC : algebraMap ℚ B q = polyBMap (Polynomial.C q) := (polyBMap.commutes q).symm
    have hqeq : algebraMap ℚ B q * polyBMap ((Polynomial.X - 1) ^ k) =
        polyBMap (Polynomial.C q * (Polynomial.X - 1) ^ k) := by
      rw [hqC, ← map_mul]
    rw [hqeq, ← map_sub]
  have hinv_pow : (tB - 1) ^ k * invTm1 ^ k = 1 := by
    rw [← mul_pow, tm1_mul_inv, one_pow]
  have htp1 : polyBMap (Polynomial.X + 1) = tB + 1 := by
    rw [map_add, map_one]; rfl
  calc b - algebraMap ℚ B q
      = (b - algebraMap ℚ B q) * ((tB - 1) ^ k * invTm1 ^ k) := by rw [hinv_pow, mul_one]
    _ = ((b - algebraMap ℚ B q) * (tB - 1) ^ k) * invTm1 ^ k := by ring
    _ = polyBMap g * invTm1 ^ k := by rw [hmul]
    _ = (tB + 1) * (polyBMap r * invTm1 ^ k) := by
          rw [hr, map_mul, htp1, mul_assoc]

-- Finite Krull dimension for any PID and for A
lemma pid_krullDim_le_one (R : Type) [CommRing R] [IsPrincipalIdealRing R] [IsDomain R] :
    ringKrullDim R ≤ 1 := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun c => ?_
  by_contra hlt
  have hnot : ¬ (c.length : WithBot ℕ∞) ≤ 1 := hlt
  have hc2 : 2 ≤ c.length := by
    by_contra hc
    have hc1 : c.length ≤ 1 := by omega
    apply hnot
    exact_mod_cast hc1
  have h01 : c ⟨0, by omega⟩ < c ⟨1, by omega⟩ := c.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : c ⟨1, by omega⟩ < c ⟨2, by omega⟩ := c.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hne : (c ⟨1, by omega⟩).asIdeal ≠ ⊥ := by
    intro hbot
    have : (c ⟨0, by omega⟩).asIdeal < (c ⟨1, by omega⟩).asIdeal := h01
    rw [hbot] at this
    exact not_lt_bot this
  have hmax : (c ⟨1, by omega⟩).asIdeal.IsMaximal :=
    (c ⟨1, by omega⟩).isPrime.isMaximal hne
  have heq : (c ⟨1, by omega⟩).asIdeal = (c ⟨2, by omega⟩).asIdeal :=
    hmax.eq_of_le (c ⟨2, by omega⟩).isPrime.ne_top h12.le
  exact h12.ne (PrimeSpectrum.ext heq)

lemma C_isIntegral_over_A : Algebra.IsIntegral A C := by
  rw [Algebra.isIntegral_def]
  intro p
  have ht : IsIntegral A tC := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (uA + 1), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        ← valA_eq, map_add, map_one, uA_val]
      ring
  rcases poly_decomp p with ⟨a, b, rfl⟩
  rw [valA_eq, valA_eq]
  exact IsIntegral.add isIntegral_algebraMap (IsIntegral.mul ht isIntegral_algebraMap)

lemma A_krullDim_le_one : ringKrullDim A ≤ 1 := by
  have : Algebra.IsIntegral A C := C_isIntegral_over_A
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun c => ?_
  by_contra hlt
  have hnot : ¬ (c.length : WithBot ℕ∞) ≤ 1 := hlt
  have hc2 : 2 ≤ c.length := by
    by_contra hc
    have hc1 : c.length ≤ 1 := by omega
    apply hnot
    exact_mod_cast hc1
  have h01 : (c ⟨0, by omega⟩).asIdeal < (c ⟨1, by omega⟩).asIdeal :=
    c.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : (c ⟨1, by omega⟩).asIdeal < (c ⟨2, by omega⟩).asIdeal :=
    c.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hbot : Ideal.comap (algebraMap A C) (⊥ : Ideal C) ≤ (c ⟨0, by omega⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have ha0 : a = 0 := valA_inj ha
    rw [ha0]
    exact (c ⟨0, by omega⟩).asIdeal.zero_mem
  obtain ⟨Q₀, _, hQ₀p, hQ₀c⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (c ⟨0, by omega⟩).asIdeal (⊥ : Ideal C) hbot
  obtain ⟨Q₁, hQ₀₁, hQ₁p, hQ₁c⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (c ⟨1, by omega⟩).asIdeal Q₀ (hQ₀c ▸ h01.le)
  obtain ⟨Q₂, hQ₁₂, hQ₂p, hQ₂c⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (c ⟨2, by omega⟩).asIdeal Q₁ (hQ₁c ▸ h12.le)
  have hlt01 : Q₀ < Q₁ := lt_of_le_of_ne hQ₀₁ (fun heq => h01.ne (hQ₀c ▸ hQ₁c ▸ heq ▸ rfl))
  have hlt12 : Q₁ < Q₂ := lt_of_le_of_ne hQ₁₂ (fun heq => h12.ne (hQ₁c ▸ hQ₂c ▸ heq ▸ rfl))
  have hne : Q₁ ≠ ⊥ := by
    intro hb
    rw [hb] at hlt01
    exact not_lt_bot hlt01
  have hmax : Q₁.IsMaximal := hQ₁p.isMaximal hne
  exact hlt12.ne (hmax.eq_of_le hQ₂p.ne_top hQ₁₂)

-- Tensor product injectivity on Spec for ANY R over A
lemma tensor_includeLeft_comap_inj (R : Type) [CommRing R] [Algebra A R] :
    Function.Injective
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : R →ₐ[A] TensorProduct A R B).toRingHom) := by
  intro Q₁ Q₂ hQ
  set p : PrimeSpectrum R :=
    PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : R →ₐ[A] TensorProduct A R B).toRingHom Q₁
  have hp2 : PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeft : R →ₐ[A] TensorProduct A R B).toRingHom Q₂ = p := hQ.symm
  have hmemR : ∀ r : R, (r ⊗ₜ[A] (1 : B) ∈ Q₁.asIdeal) ↔ (r ⊗ₜ[A] (1 : B) ∈ Q₂.asIdeal) := by
    intro r
    have e1 : (r ⊗ₜ[A] (1 : B) ∈ Q₁.asIdeal) ↔ r ∈ p.asIdeal := Iff.rfl
    have e2 : (r ⊗ₜ[A] (1 : B) ∈ Q₂.asIdeal) ↔ r ∈ p.asIdeal := by
      rw [← hp2]; rfl
    exact e1.trans e2.symm
  by_cases hu : algebraMap A R uA ∈ p.asIdeal
  · have hu1 : (algebraMap A R uA) ⊗ₜ[A] (1 : B) ∈ Q₁.asIdeal := hu
    have hu2 : (algebraMap A R uA) ⊗ₜ[A] (1 : B) ∈ Q₂.asIdeal := by
      rw [← hp2] at hu; exact hu
    have hprod : (1 : R) ⊗ₜ[A] (tB - 1) * ((1 : R) ⊗ₜ[A] (tB + 1)) =
        (algebraMap A R uA) ⊗ₜ[A] (1 : B) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← algebraMap_AB_uA,
        ← mul_one (algebraMap A B uA), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    have hunit : IsUnit ((1 : R) ⊗ₜ[A] (tB - 1)) := by
      refine ⟨⟨(1 : R) ⊗ₜ[A] (tB - 1), (1 : R) ⊗ₜ[A] invTm1, ?_, ?_⟩, rfl⟩
      · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tm1_mul_inv]; rfl
      · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_tm1]; rfl
    have htp1 : (1 : R) ⊗ₜ[A] (tB + 1) ∈ Q₁.asIdeal := by
      rw [← hprod] at hu1
      rcases Q₁.isPrime.mem_or_mem hu1 with hbad | hok
      · exact False.elim (Q₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbad hunit))
      · exact hok
    have htp2 : (1 : R) ⊗ₜ[A] (tB + 1) ∈ Q₂.asIdeal := by
      rw [← hprod] at hu2
      rcases Q₂.isPrime.mem_or_mem hu2 with hbad | hok
      · exact False.elim (Q₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbad hunit))
      · exact hok
    have hdecomp : ∀ z : TensorProduct A R B,
        ∃ (r : R) (w : TensorProduct A R B), z = r ⊗ₜ[A] 1 + ((1 : R) ⊗ₜ[A] (tB + 1)) * w := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul r b =>
        set q := evNeg1 b
        rcases sub_evNeg1_mem_span b with ⟨b', hb'⟩
        have hb : b = algebraMap ℚ B q + (tB + 1) * b' := eq_add_of_sub_eq' hb'
        refine ⟨algebraMap A R (algebraMap ℚ A q) * r, r ⊗ₜ[A] b', ?_⟩
        conv_lhs => rw [hb, TensorProduct.tmul_add]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        congr 1
        have hq : algebraMap ℚ B q = algebraMap A B (algebraMap ℚ A q) := rfl
        rw [hq, ← mul_one (algebraMap A B (algebraMap ℚ A q)), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      | add x y hx hy =>
        rcases hx with ⟨rx, wx, rfl⟩
        rcases hy with ⟨ry, wy, rfl⟩
        exact ⟨rx + ry, wx + wy, by rw [TensorProduct.add_tmul, mul_add]; ring⟩
    apply PrimeSpectrum.ext
    ext z
    rcases hdecomp z with ⟨r, w, rfl⟩
    have ha1 : (1 : R) ⊗ₜ[A] (tB + 1) * w ∈ Q₁.asIdeal := Q₁.asIdeal.mul_mem_right w htp1
    have ha2 : (1 : R) ⊗ₜ[A] (tB + 1) * w ∈ Q₂.asIdeal := Q₂.asIdeal.mul_mem_right w htp2
    rw [Ideal.add_mem_iff_left _ ha1, Ideal.add_mem_iff_left _ ha2, hmemR r]
  · have hu1 : (algebraMap A R uA) ⊗ₜ[A] (1 : B) ∉ Q₁.asIdeal := hu
    have hu2 : (algebraMap A R uA) ⊗ₜ[A] (1 : B) ∉ Q₂.asIdeal := by
      rw [← hp2] at hu; exact hu
    have hpow : ∀ z : TensorProduct A R B,
        ∃ (n : ℕ) (r : R), ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ n * z = r ⊗ₜ[A] 1 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul r b =>
        rcases exists_pow_uA_mul_B b with ⟨n, a, ha⟩
        refine ⟨n, algebraMap A R a * r, ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        calc ((algebraMap A R uA) ^ n * r) ⊗ₜ[A] b
            = (algebraMap A R (uA ^ n) * r) ⊗ₜ[A] b := by rw [map_pow]
          _ = ((uA ^ n) • r) ⊗ₜ[A] b := by rw [← Algebra.smul_def]
          _ = r ⊗ₜ[A] ((uA ^ n) • b) := TensorProduct.smul_tmul (uA ^ n) r b
          _ = r ⊗ₜ[A] (algebraMap A B a) := by rw [Algebra.smul_def, map_pow, ha]
          _ = (algebraMap A R a * r) ⊗ₜ[A] 1 := by
                rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
                  Algebra.smul_def]
      | add x y hx hy =>
        rcases hx with ⟨nx, rx, hrx⟩
        rcases hy with ⟨ny, ry, hry⟩
        refine ⟨nx + ny, (algebraMap A R uA) ^ ny * rx + (algebraMap A R uA) ^ nx * ry, ?_⟩
        have hupow : ∀ k (s : R), ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ k * (s ⊗ₜ[A] 1) =
            ((algebraMap A R uA) ^ k * s) ⊗ₜ[A] 1 := by
          intro k s
          rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        calc ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ (nx + ny) * (x + y)
            = ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ ny *
                (((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ nx * x) +
              ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ nx *
                (((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ ny * y) := by
                rw [mul_add, pow_add]; ring
          _ = ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ ny * (rx ⊗ₜ[A] 1) +
              ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ nx * (ry ⊗ₜ[A] 1) := by rw [hrx, hry]
          _ = ((algebraMap A R uA) ^ ny * rx) ⊗ₜ[A] 1 +
              ((algebraMap A R uA) ^ nx * ry) ⊗ₜ[A] 1 := by rw [hupow ny rx, hupow nx ry]
          _ = ((algebraMap A R uA) ^ ny * rx + (algebraMap A R uA) ^ nx * ry) ⊗ₜ[A] 1 := by
                rw [TensorProduct.add_tmul]
    apply PrimeSpectrum.ext
    ext z
    rcases hpow z with ⟨n, r, hr⟩
    have hpow1 : ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ n ∉ Q₁.asIdeal :=
      fun h => hu1 (Q₁.isPrime.mem_of_pow_mem n h)
    have hpow2 : ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ n ∉ Q₂.asIdeal :=
      fun h => hu2 (Q₂.isPrime.mem_of_pow_mem n h)
    have e1 : z ∈ Q₁.asIdeal ↔ ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ n * z ∈ Q₁.asIdeal :=
      ⟨fun hz => Q₁.asIdeal.mul_mem_left _ hz, fun hmul =>
        (Q₁.isPrime.mem_or_mem hmul).resolve_left hpow1⟩
    have e2 : z ∈ Q₂.asIdeal ↔ ((algebraMap A R uA) ⊗ₜ[A] (1 : B)) ^ n * z ∈ Q₂.asIdeal :=
      ⟨fun hz => Q₂.asIdeal.mul_mem_left _ hz, fun hmul =>
        (Q₂.isPrime.mem_or_mem hmul).resolve_left hpow2⟩
    rw [e1, e2, hr, hmemR r]

-- Base schemes and morphism f
noncomputable abbrev X₀ : Scheme.{0} := Spec (CommRingCat.of B)
noncomputable abbrev Y₀ : Scheme.{0} := Spec (CommRingCat.of A)
noncomputable abbrev S₀ : Scheme.{0} := Spec (CommRingCat.of ℚ)
noncomputable abbrev f₀ : X₀ ⟶ Y₀ := Spec.map (CommRingCat.ofHom (algebraMap A B))
noncomputable abbrev pX₀ : X₀ ⟶ S₀ := Spec.map (CommRingCat.ofHom (algebraMap ℚ B))
noncomputable abbrev pY₀ : Y₀ ⟶ S₀ := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))

instance lft_pX₀ : LocallyOfFiniteType pX₀ := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ B)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℚ B)

instance lft_pY₀ : LocallyOfFiniteType pY₀ := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℚ A)

instance isNoetherian_X₀ : IsNoetherian X₀ := by
  change IsNoetherian (Spec (CommRingCat.of B))
  infer_instance

instance isNoetherian_Y₀ : IsNoetherian Y₀ := by
  change IsNoetherian (Spec (CommRingCat.of A))
  infer_instance

instance connected_X₀ : ConnectedSpace X₀ := by
  change ConnectedSpace (PrimeSpectrum B)
  infer_instance

lemma regular_stalks_X₀ : ∀ x : X₀, IsRegularLocalRing (X₀.presheaf.stalk x) := by
  intro x
  let x' : PrimeSpectrum B := x
  have : x'.asIdeal.IsPrime := x'.isPrime
  have hB : IsRegularRing B := inferInstance
  have hx : IsRegularLocalRing (Localization.AtPrime x'.asIdeal) :=
    hB.isRegularLocalRing_localization x'.asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (Spec.stalkIso (CommRingCat.of B) x').symm.commRingCatIsoToRingEquiv

lemma krullDim_X₀ : topologicalKrullDim X₀ < ⊤ := by
  change topologicalKrullDim (PrimeSpectrum B) < ⊤
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have h1 : (1 : WithBot ℕ∞) < ⊤ := lt_top_iff_ne_top.mpr (by decide)
  exact lt_of_le_of_lt (pid_krullDim_le_one B) h1

lemma krullDim_Y₀ : topologicalKrullDim Y₀ < ⊤ := by
  change topologicalKrullDim (PrimeSpectrum A) < ⊤
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have h1 : (1 : WithBot ℕ∞) < ⊤ := lt_top_iff_ne_top.mpr (by decide)
  exact lt_of_le_of_lt A_krullDim_le_one h1

lemma univInj_f₀ : UniversallyInjective f₀ := by
  refine UniversallyInjective.mk ?_
  intro X' Y' i₁ i₂ f' hp x₁ x₂ hfx
  set y := f'.base x₁
  set 𝒰 := Y'.affineCover
  set idx := 𝒰.idx y
  set U := 𝒰.X idx
  set j : U ⟶ Y' := 𝒰.f idx
  have hj_open : IsOpenImmersion j := inferInstance
  have hj_imm : IsImmersion j := inferInstance
  have hj_emb : Topology.IsEmbedding j.base := hj_imm.isEmbedding
  have hy_range : y ∈ Set.range j.base := 𝒰.covers y
  set W := Limits.pullback j f'
  set p₁ : W ⟶ U := Limits.pullback.fst j f'
  set p₂ : W ⟶ X' := Limits.pullback.snd j f'
  have hx₁ : x₁ ∈ Set.range p₂.base := by
    rw [Scheme.Pullback.range_snd]; exact hy_range
  have hx₂ : x₂ ∈ Set.range p₂.base := by
    rw [Scheme.Pullback.range_snd]
    change f'.base x₂ ∈ Set.range j.base
    rw [← (hfx : f'.base x₁ = f'.base x₂)]
    exact hy_range
  rcases hx₁ with ⟨w₁, hw₁⟩
  rcases hx₂ with ⟨w₂, hw₂⟩
  have hp₁ : p₁.base w₁ = p₁.base w₂ := by
    apply hj_emb.injective
    have hc1 : j.base (p₁.base w₁) = f'.base (p₂.base w₁) :=
      congrArg (fun m : W ⟶ Y' => m.base w₁) (Limits.pullback.condition (f := j) (g := f'))
    have hc2 : j.base (p₁.base w₂) = f'.base (p₂.base w₂) :=
      congrArg (fun m : W ⟶ Y' => m.base w₂) (Limits.pullback.condition (f := j) (g := f'))
    rw [hc1, hc2, hw₁, hw₂]
    exact hfx
  have hpb : IsPullback p₁ (p₂ ≫ i₁) (j ≫ i₂) f₀ :=
    IsPullback.paste_vert (IsPullback.of_hasPullback j f') hp
  have : IsAffine U := inferInstance
  let eU : U ≅ Spec (CommRingCat.of (Γ(U, ⊤))) := U.isoSpec
  let gR : Spec (CommRingCat.of (Γ(U, ⊤))) ⟶ Spec (CommRingCat.of A) := eU.inv ≫ j ≫ i₂
  let φR : A →+* Γ(U, ⊤) := CommRingCat.Hom.hom (Scheme.Spec.preimage gR).unop
  let : Algebra A (Γ(U, ⊤)) := φR.toAlgebra
  have hgR : gR = Spec.map (CommRingCat.ofHom (algebraMap A (Γ(U, ⊤)))) :=
    (Functor.map_preimage Scheme.Spec gR).symm
  have hpb' : IsPullback (p₁ ≫ eU.hom) (p₂ ≫ i₁) gR f₀ :=
    IsPullback.of_iso hpb (Iso.refl W) eU (Iso.refl X₀) (Iso.refl Y₀)
      (by simp)
      (by simp)
      (by dsimp [gR]; simp)
      (by simp)
  rw [hgR] at hpb'
  let isoP : W ≅ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap A (Γ(U, ⊤))))) f₀ :=
    IsPullback.isoPullback hpb'
  have hcomp : isoP.hom ≫ Limits.pullback.fst _ _ = p₁ ≫ eU.hom :=
    IsPullback.isoPullback_hom_fst hpb'
  let isoT := isoP.trans (pullbackSpecIso A (Γ(U, ⊤)) B)
  have hcompT : isoT.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : Γ(U, ⊤) →ₐ[A] TensorProduct A (Γ(U, ⊤)) B).toRingHom) =
      p₁ ≫ eU.hom := by
    have hfst : (pullbackSpecIso A (Γ(U, ⊤)) B).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
          Γ(U, ⊤) →ₐ[A] TensorProduct A (Γ(U, ⊤)) B).toRingHom) =
        Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Γ(U, ⊤))))) f₀ :=
      pullbackSpecIso_hom_fst A (Γ(U, ⊤)) B
    change (isoP.hom ≫ (pullbackSpecIso A (Γ(U, ⊤)) B).hom) ≫ _ = _
    rw [Category.assoc, hfst, hcomp]
  have hpe_inj : Function.Injective (p₁ ≫ eU.hom).base := by
    rw [← hcompT]
    have h1 : Function.Injective (isoT.hom.base) := isoT.schemeIsoToHomeo.injective
    have h2 : Function.Injective
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
          Γ(U, ⊤) →ₐ[A] TensorProduct A (Γ(U, ⊤)) B).toRingHom)).base :=
      tensor_includeLeft_comap_inj (Γ(U, ⊤))
    exact h2.comp h1
  have hw_eq : w₁ = w₂ := by
    apply hpe_inj
    change eU.hom.base (p₁.base w₁) = eU.hom.base (p₁.base w₂)
    rw [hp₁]
  rw [← hw₁, ← hw₂, hw_eq]

-- Surjectivity of f₀
lemma surjective_f₀ : Surjective f₀ := by
  rw [surjective_iff]
  intro p
  by_cases hu : uA ∈ p.asIdeal
  · have hv : vA ∈ p.asIdeal := by
      have hv2 : vA ^ 2 = uA ^ 2 * (uA + 1) := by
        apply A_ext; simp [uA_val, vA_val]; ring
      have hmem : vA ^ 2 ∈ p.asIdeal := by
        rw [hv2]; exact p.asIdeal.mul_mem_right _ (by rw [sq]; exact p.asIdeal.mul_mem_left uA hu)
      exact p.isPrime.mem_of_pow_mem 2 hmem
    have hspan : Ideal.span ({uA, vA} : Set A) ≤ p.asIdeal := by
      rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl <;> assumption
    let q : PrimeSpectrum B := ⟨RingHom.ker evNeg1, RingHom.ker_isPrime evNeg1⟩
    refine ⟨q, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
    change evNeg1 (algebraMap A B a) = 0 ↔ a ∈ p.asIdeal
    rw [evNeg1_eq_ev1A]
    constructor
    · intro hev
      have ha : a - algebraMap ℚ A (ev1A a) ∈ p.asIdeal := hspan (sub_ev1A_mem_span a)
      rw [hev, map_zero, sub_zero] at ha
      exact ha
    · intro ha
      by_contra hne
      have hsub : a - algebraMap ℚ A (ev1A a) ∈ p.asIdeal := hspan (sub_ev1A_mem_span a)
      have hmem : algebraMap ℚ A (ev1A a) ∈ p.asIdeal := by
        simpa using p.asIdeal.sub_mem ha hsub
      have hunit : IsUnit (algebraMap ℚ A (ev1A a)) := (Ne.isUnit hne).map _
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  · by_cases hbot : p.asIdeal = ⊥
    · let q : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
      refine ⟨q, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
      change algebraMap A B a = 0 ↔ a ∈ p.asIdeal
      rw [hbot, Ideal.mem_bot]
      exact ⟨fun h => algebraMap_AB_inj (h.trans (map_zero _).symm), fun h => h ▸ map_zero _⟩
    · have hmax : p.asIdeal.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨(Ideal.ne_top_iff_one _).mp p.isPrime.ne_top, fun J a hpJ ha_not haJ => ?_⟩
        by_contra hJtop
        obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J ((Ideal.ne_top_iff_one _).mpr hJtop)
        let p' : PrimeSpectrum A := p
        let m' : PrimeSpectrum A := ⟨M, hMmax.isPrime⟩
        have hlt1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < p' :=
          bot_lt_iff_ne_bot.mpr (fun h => hbot (congrArg PrimeSpectrum.asIdeal h))
        have hle : p' ≤ m' := hpJ.trans hJM
        have hlt2 : p' < m' :=
          lt_of_le_of_ne hle fun heq => ha_not (congrArg PrimeSpectrum.asIdeal heq ▸ hJM haJ)
        have hkr := A_krullDim_le_one
        rw [ringKrullDim, Order.krullDim] at hkr
        let ch : LTSeries (PrimeSpectrum A) :=
          { length := 2
            toFun := ![⟨⊥, Ideal.isPrime_bot⟩, p', m']
            step := fun i => by
              fin_cases i
              · exact hlt1
              · exact hlt2 }
        have hle := le_iSup (fun c : LTSeries (PrimeSpectrum A) => (c.length : WithBot ℕ∞)) ch
        have h21 : ((2 : ℕ) : WithBot ℕ∞) ≤ 1 := hle.trans hkr
        norm_num at h21
      have hdisj : Disjoint (p.asIdeal.map (algebraMap A B) : Set B)
          (Submonoid.powers (algebraMap A B uA) : Set B) := by
        rw [Set.disjoint_iff]
        intro x ⟨hxI, ⟨n, hn⟩⟩
        change (algebraMap A B uA) ^ n = x at hn
        have hpow_mem : ∀ y ∈ p.asIdeal.map (algebraMap A B),
            ∃ (k : ℕ) (a : A), a ∈ p.asIdeal ∧ (algebraMap A B uA) ^ k * y = algebraMap A B a := by
          intro y hy
          rw [Ideal.map] at hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨a, ha, rfl⟩
            exact ⟨0, a, ha, by simp⟩
          | zero => exact ⟨0, 0, p.asIdeal.zero_mem, by simp⟩
          | add x₁ x₂ _ _ ih₁ ih₂ =>
            rcases ih₁ with ⟨k₁, a₁, ha₁, h₁⟩
            rcases ih₂ with ⟨k₂, a₂, ha₂, h₂⟩
            refine ⟨k₁ + k₂, uA ^ k₂ * a₁ + uA ^ k₁ * a₂,
              p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ ha₁) (p.asIdeal.mul_mem_left _ ha₂), ?_⟩
            calc (algebraMap A B uA) ^ (k₁ + k₂) * (x₁ + x₂)
                = (algebraMap A B uA) ^ k₂ * ((algebraMap A B uA) ^ k₁ * x₁) +
                    (algebraMap A B uA) ^ k₁ * ((algebraMap A B uA) ^ k₂ * x₂) := by ring
              _ = (algebraMap A B uA) ^ k₂ * algebraMap A B a₁ +
                    (algebraMap A B uA) ^ k₁ * algebraMap A B a₂ := by rw [h₁, h₂]
              _ = algebraMap A B (uA ^ k₂ * a₁ + uA ^ k₁ * a₂) := by
                    simp only [map_add, map_mul, map_pow]
          | smul b z _ ih =>
            rcases ih with ⟨k, a, ha, hza⟩
            rcases exists_pow_uA_mul_B b with ⟨m, c, hmc⟩
            refine ⟨m + k, c * a, p.asIdeal.mul_mem_left _ ha, ?_⟩
            change (algebraMap A B uA) ^ (m + k) * (b * z) = algebraMap A B (c * a)
            rw [pow_add, map_mul]
            calc ((algebraMap A B uA) ^ m * (algebraMap A B uA) ^ k) * (b * z)
                = ((algebraMap A B uA) ^ m * b) * ((algebraMap A B uA) ^ k * z) := by ring
              _ = algebraMap A B c * algebraMap A B a := by rw [hmc, hza]
        rcases hpow_mem x hxI with ⟨k, a, ha, hka⟩
        have heq : algebraMap A B (uA ^ (k + n)) = algebraMap A B a := by
          rw [map_pow, pow_add, hn, hka]
        have ha_eq : uA ^ (k + n) = a := algebraMap_AB_inj heq
        exact hu (p.isPrime.mem_of_pow_mem (k + n) (ha_eq ▸ ha))
      obtain ⟨q, hqp, hle, _⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
      refine ⟨⟨q, hqp⟩, PrimeSpectrum.ext ?_⟩
      exact (hmax.eq_of_le (hqp.comap (algebraMap A B)).ne_top
        (Ideal.le_comap_of_map_le hle)).symm

-- Nontrivial idempotent in C ⊗[A] B
noncomputable def eT : TensorProduct A C B :=
  1 - ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] 1 - 1)

lemma eT_idemp : eT * eT = eT := by
  have h1 : (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * (tC ⊗ₜ[A] (1 : B) + (1 : C) ⊗ₜ[A] tB) = 0 := by
    have hsq : (tC ^ 2) ⊗ₜ[A] (1 : B) = (1 : C) ⊗ₜ[A] (tB ^ 2) := by
      have h : tC ^ 2 = algebraMap A C (uA + 1) := by
        rw [← valA_eq, map_add, map_one, uA_val]; ring
      have h' : tB ^ 2 = algebraMap A B (uA + 1) := by
        rw [map_add, map_one, algebraMap_AB_uA]; ring
      rw [h, h', ← mul_one (algebraMap A C (uA + 1)), ← mul_one (algebraMap A B (uA + 1)),
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
    have hCC : (tC ⊗ₜ[A] (1 : B)) * (tC ⊗ₜ[A] (1 : B)) = (tC ^ 2) ⊗ₜ[A] (1 : B) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq]
    have hBB : ((1 : C) ⊗ₜ[A] tB) * ((1 : C) ⊗ₜ[A] tB) = (1 : C) ⊗ₜ[A] (tB ^ 2) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq]
    calc (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * (tC ⊗ₜ[A] (1 : B) + (1 : C) ⊗ₜ[A] tB)
        = (tC ⊗ₜ[A] (1 : B)) * (tC ⊗ₜ[A] (1 : B)) -
            ((1 : C) ⊗ₜ[A] tB) * ((1 : C) ⊗ₜ[A] tB) := by ring
      _ = (tC ^ 2) ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] (tB ^ 2) := by rw [hCC, hBB]
      _ = 0 := sub_eq_zero.mpr hsq
  have h2 : (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * (1 ⊗ₜ[A] (tB ^ 2 - 1)) = 0 := by
    have hL : (tC ⊗ₜ[A] (1 : B)) * (1 ⊗ₜ[A] (tB ^ 2 - 1)) = vA • (1 ⊗ₜ[A] (1 : B)) := by
      have hsq : tB ^ 2 - 1 = algebraMap A B uA := by rw [algebraMap_AB_uA]; ring
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hsq,
        ← mul_one (algebraMap A B uA), ← Algebra.smul_def, TensorProduct.tmul_smul]
      have hv : tC * algebraMap A C uA = algebraMap A C vA := by
        rw [← valA_eq, ← valA_eq, uA_val, vA_val]
      calc uA • (tC ⊗ₜ[A] (1 : B))
          = (uA • tC) ⊗ₜ[A] (1 : B) := by rw [TensorProduct.smul_tmul']
        _ = (tC * algebraMap A C uA) ⊗ₜ[A] (1 : B) := by rw [Algebra.smul_def, mul_comm]
        _ = (algebraMap A C vA * 1) ⊗ₜ[A] (1 : B) := by rw [hv, mul_one]
        _ = (vA • (1 : C)) ⊗ₜ[A] (1 : B) := by rw [← Algebra.smul_def]
        _ = vA • ((1 : C) ⊗ₜ[A] (1 : B)) := by rw [← TensorProduct.smul_tmul']
    have hR : ((1 : C) ⊗ₜ[A] tB) * (1 ⊗ₜ[A] (tB ^ 2 - 1)) = vA • (1 ⊗ₜ[A] (1 : B)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hvB : tB * (tB ^ 2 - 1) = algebraMap A B vA := by
        rw [algebraMap_AB_eq, vA_val, map_mul, map_sub, map_pow, map_one]; rfl
      rw [hvB, ← mul_one (algebraMap A B vA), ← Algebra.smul_def, TensorProduct.tmul_smul]
    rw [sub_mul, hL, hR, sub_self]
  have h3 : (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * ((1 : C) ⊗ₜ[A] (tB + 1)) = 0 := by
    have hfac : ((1 : C) ⊗ₜ[A] (tB ^ 2 - 1)) =
        ((1 : C) ⊗ₜ[A] (tB - 1)) * ((1 : C) ⊗ₜ[A] (tB + 1)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; congr 1; ring
    have hinv : ((1 : C) ⊗ₜ[A] invTm1) * ((1 : C) ⊗ₜ[A] (tB - 1)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_tm1]; rfl
    calc (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * ((1 : C) ⊗ₜ[A] (tB + 1))
        = ((tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) *
            (((1 : C) ⊗ₜ[A] invTm1) * ((1 : C) ⊗ₜ[A] (tB - 1)))) *
            ((1 : C) ⊗ₜ[A] (tB + 1)) := by rw [hinv, mul_one]
      _ = ((1 : C) ⊗ₜ[A] invTm1) *
            ((tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) *
              (((1 : C) ⊗ₜ[A] (tB - 1)) * ((1 : C) ⊗ₜ[A] (tB + 1)))) := by ring
      _ = 0 := by rw [← hfac, h2, mul_zero]
  have hts : (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * (tC ⊗ₜ[A] (1 : B) - 1) = 0 := by
    have hadd : (1 : C) ⊗ₜ[A] (tB + 1) = (1 : C) ⊗ₜ[A] tB + 1 := by
      rw [TensorProduct.tmul_add]; rfl
    have h4 : (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) *
        ((tC ⊗ₜ[A] (1 : B) + (1 : C) ⊗ₜ[A] tB) - (1 : C) ⊗ₜ[A] (tB + 1)) = 0 := by
      rw [mul_sub, h1, h3, sub_zero]
    rw [hadd] at h4
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h4
  have hdiff : ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1) - 1 =
      ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) := by
    have hinv : ((1 : C) ⊗ₜ[A] invTm1) * ((1 : C) ⊗ₜ[A] (tB - 1)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_tm1]; rfl
    have htm : (1 : C) ⊗ₜ[A] (tB - 1) = (1 : C) ⊗ₜ[A] tB - 1 := by
      rw [TensorProduct.tmul_sub]; rfl
    calc ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1) - 1
        = ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1) -
            ((1 : C) ⊗ₜ[A] invTm1) * ((1 : C) ⊗ₜ[A] tB - 1) := by rw [← htm, hinv]
      _ = ((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) := by
            rw [← mul_sub]; congr 1; abel
  have hprod : (((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1)) *
      (((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1) - 1) = 0 := by
    rw [hdiff]
    calc (((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - 1)) *
          (((1 : C) ⊗ₜ[A] invTm1) * (tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB))
        = ((1 : C) ⊗ₜ[A] invTm1) ^ 2 *
            ((tC ⊗ₜ[A] (1 : B) - (1 : C) ⊗ₜ[A] tB) * (tC ⊗ₜ[A] (1 : B) - 1)) := by ring
      _ = 0 := by rw [hts, mul_zero]
  dsimp [eT]
  linear_combination hprod

lemma not_connected_tensor : ¬ ConnectedSpace (PrimeSpectrum (TensorProduct A C B)) := by
  intro hconn
  let : Algebra A ℚ := ev1A.toAlgebra
  let fC1 : C →ₐ[A] ℚ :=
    { toRingHom := (Polynomial.evalRingHom 1).comp toPoly.toRingHom
      commutes' := fun _ => rfl }
  let gBNeg1 : B →ₐ[A] ℚ :=
    { toRingHom := evNeg1
      commutes' := fun a => evNeg1_eq_ev1A a }
  have hcomm₁ : ∀ (x : C) (y : B), Commute (fC1 x) (gBNeg1 y) := fun _ _ => Commute.all _ _
  have hcomm₂ : ∀ (x : C) (y : B),
      Commute ((IsScalarTower.toAlgHom A C B) x) ((AlgHom.id A B) y) := fun _ _ => Commute.all _ _
  let ψ₁ : TensorProduct A C B →+* ℚ :=
    (Algebra.TensorProduct.lift fC1 gBNeg1 hcomm₁).toRingHom
  let ψ₂ : TensorProduct A C B →+* B :=
    (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A C B) (AlgHom.id A B) hcomm₂).toRingHom
  have hψ₁ : ψ₁ eT = 1 := by
    dsimp [eT, ψ₁]
    rw [map_sub, map_one, map_mul, map_sub, map_one]
    have ht1 : Algebra.TensorProduct.lift fC1 gBNeg1 hcomm₁ (tC ⊗ₜ[A] (1 : B)) = 1 := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change (Polynomial.X : Polynomial ℚ).eval 1 = 1
      simp
    have hinv : Algebra.TensorProduct.lift fC1 gBNeg1 hcomm₁ ((1 : C) ⊗ₜ[A] invTm1) =
        -(1 / 2 : ℚ) := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact evNeg1_invTm1
    rw [ht1, hinv]
    norm_num
  have hψ₂ : ψ₂ eT = 0 := by
    dsimp [eT, ψ₂]
    rw [map_sub, map_one, map_mul, map_sub, map_one]
    have ht1 : Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A C B) (AlgHom.id A B) hcomm₂
        (tC ⊗ₜ[A] (1 : B)) = tB := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
    have hinv : Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A C B) (AlgHom.id A B) hcomm₂
        ((1 : C) ⊗ₜ[A] invTm1) = invTm1 := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    rw [ht1, hinv, mul_comm invTm1, tm1_mul_inv, sub_self]
  let P₁ : PrimeSpectrum (TensorProduct A C B) := ⟨RingHom.ker ψ₁, RingHom.ker_isPrime ψ₁⟩
  let P₂ : PrimeSpectrum (TensorProduct A C B) := ⟨RingHom.ker ψ₂, RingHom.ker_isPrime ψ₂⟩
  have hP₁ : P₁ ∈ (PrimeSpectrum.basicOpen eT : Set (PrimeSpectrum (TensorProduct A C B))) := by
    change eT ∉ RingHom.ker ψ₁
    rw [RingHom.mem_ker, hψ₁]
    norm_num
  have hP₂ : P₂ ∈ (PrimeSpectrum.basicOpen (1 - eT) : Set (PrimeSpectrum (TensorProduct A C B))) := by
    change 1 - eT ∉ RingHom.ker ψ₂
    rw [RingHom.mem_ker, map_sub, map_one, hψ₂, sub_zero]
    exact one_ne_zero
  let U₁ : Set (PrimeSpectrum (TensorProduct A C B)) := PrimeSpectrum.basicOpen eT
  let U₂ : Set (PrimeSpectrum (TensorProduct A C B)) := PrimeSpectrum.basicOpen (1 - eT)
  have hU₁ : IsOpen U₁ := PrimeSpectrum.isOpen_basicOpen
  have hU₂ : IsOpen U₂ := PrimeSpectrum.isOpen_basicOpen
  have huniv : Set.univ ⊆ U₁ ∪ U₂ := by
    intro Q _
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have he1 : eT ∈ Q.asIdeal := by simpa [U₁] using hnot.1
    have he2 : 1 - eT ∈ Q.asIdeal := by simpa [U₂] using hnot.2
    have h1 : (1 : TensorProduct A C B) ∈ Q.asIdeal := by
      simpa using Q.asIdeal.add_mem he1 he2
    exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_iff]
    intro Q ⟨hQ₁, hQ₂⟩
    have he1 : eT ∉ Q.asIdeal := hQ₁
    have he2 : 1 - eT ∉ Q.asIdeal := hQ₂
    have hmul : eT * (1 - eT) = 0 := by
      rw [mul_sub, mul_one, eT_idemp, sub_self]
    have hmem : eT * (1 - eT) ∈ Q.asIdeal := by rw [hmul]; exact Q.asIdeal.zero_mem
    rcases Q.isPrime.mem_or_mem hmem with h | h
    · exact he1 h
    · exact he2 h
  rcases hconn.isPreconnected_univ U₁ U₂ hU₁ hU₂ huniv ⟨P₁, trivial, hP₁⟩ ⟨P₂, trivial, hP₂⟩ with
    ⟨Q, _, hQ₁, hQ₂⟩
  exact Set.disjoint_left.mp hdisj hQ₁ hQ₂

lemma connected_of_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) [ConnectedSpace β] : ConnectedSpace α := by
  have : Nonempty α := ⟨e.symm (Classical.arbitrary β)⟩
  refine @ConnectedSpace.mk α _ ⟨?_⟩ ⟨e.symm (Classical.arbitrary β)⟩
  have h := (isPreconnected_univ (α := β)).image e.symm e.symm.continuous.continuousOn
  simpa [Set.image_univ, e.symm.surjective.range_eq] using h

end

end OMA.P_mo_59173

section

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59173.main) := by
  intro h
  have hfact := h ℚ OMA.P_mo_59173.X₀ OMA.P_mo_59173.Y₀
    OMA.P_mo_59173.pX₀ OMA.P_mo_59173.pY₀
    OMA.P_mo_59173.krullDim_X₀ OMA.P_mo_59173.krullDim_Y₀
    OMA.P_mo_59173.connected_X₀ OMA.P_mo_59173.regular_stalks_X₀
    OMA.P_mo_59173.f₀ OMA.P_mo_59173.univInj_f₀
  rcases hfact with ⟨Z, u, i, hu, hi, hui⟩
  have hsurj_f : Surjective OMA.P_mo_59173.f₀ := OMA.P_mo_59173.surjective_f₀
  have hsurj_i : Surjective i := by
    rw [surjective_iff]
    intro y
    obtain ⟨x, hx⟩ := hsurj_f.surj y
    refine ⟨u.base x, ?_⟩
    rw [← hx, ← hui]
    rfl
  let Y' : Scheme.{0} := Spec (CommRingCat.of OMA.P_mo_59173.C)
  let ν : Y' ⟶ OMA.P_mo_59173.Y₀ :=
    Spec.map (CommRingCat.ofHom (algebraMap OMA.P_mo_59173.A OMA.P_mo_59173.C))
  let PZ := Limits.pullback ν i
  let p₁ : PZ ⟶ Y' := Limits.pullback.fst ν i
  let p₂ : PZ ⟶ Z := Limits.pullback.snd ν i
  have hp₁_imm : IsImmersion p₁ := inferInstance
  have hp₁_surj : Surjective p₁ := inferInstance
  have hp₁_homeo : IsHomeomorph p₁.base :=
    (hp₁_imm.isEmbedding.toHomeomorphOfSurjective hp₁_surj.surj).isHomeomorph
  let PX := Limits.pullback ν OMA.P_mo_59173.f₀
  let q₁ : PX ⟶ Y' := Limits.pullback.fst ν OMA.P_mo_59173.f₀
  let q₂ : PX ⟶ OMA.P_mo_59173.X₀ := Limits.pullback.snd ν OMA.P_mo_59173.f₀
  let hh : PX ⟶ PZ :=
    Limits.pullback.lift q₁ (q₂ ≫ u) (by rw [Category.assoc, hui, Limits.pullback.condition])
  have hpb_u : IsPullback hh q₂ p₂ u := by
    refine IsPullback.of_right (h₁₁ := hh) (h₁₂ := p₁) (v₁₁ := q₂) (v₁₂ := p₂) (v₁₃ := ν)
      (h₂₁ := u) (h₂₂ := i) ?_ ?_ (IsPullback.of_hasPullback ν i)
    · have hlift : hh ≫ p₁ = q₁ := Limits.pullback.lift_fst _ _ _
      rw [hlift, hui]
      exact IsPullback.of_hasPullback ν OMA.P_mo_59173.f₀
    · exact Limits.pullback.lift_snd _ _ _
  have hhh_homeo : IsHomeomorph hh.base :=
    hu q₂ p₂ hh hpb_u
  have hq₁_homeo : IsHomeomorph q₁.base := by
    have hcomp : hh ≫ p₁ = q₁ := Limits.pullback.lift_fst _ _ _
    rw [← hcomp]
    exact hp₁_homeo.comp hhh_homeo
  have hconn_Y' : ConnectedSpace Y' := by
    change ConnectedSpace (PrimeSpectrum OMA.P_mo_59173.C)
    infer_instance
  have hconn_PX : ConnectedSpace PX :=
    OMA.P_mo_59173.connected_of_homeomorph (hq₁_homeo.homeomorph q₁.base)
  let isoT := pullbackSpecIso OMA.P_mo_59173.A OMA.P_mo_59173.C OMA.P_mo_59173.B
  have hconn_T : ConnectedSpace (PrimeSpectrum
      (TensorProduct OMA.P_mo_59173.A OMA.P_mo_59173.C OMA.P_mo_59173.B)) :=
    @OMA.P_mo_59173.connected_of_homeomorph _ _ _ _ isoT.schemeIsoToHomeo.symm hconn_PX
  exact OMA.P_mo_59173.not_connected_tensor hconn_T

end
