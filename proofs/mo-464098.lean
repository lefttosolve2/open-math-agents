import OMAStatements.S_mo_464098
import Mathlib

/-!
# Disproof of the formal statement for MathOverflow 464098

The structure `GaAction` records only that the action map lies over the base and is unital; it
does not ask for associativity. The map `(t, (x₀, x₁, x₂)) ↦ (x₀ + t, x₁ + t * x₀, x₂)` is unital
and lies over the base, and its shear map has the retraction `(y, x) ↦ (y₀ - x₀, x)`, so it is free
in the sense of `GaAction.IsFree`. It is not associative: on `k`-points,
`μ(1, μ(1, 0)) = (2, 1, 0)` while `μ(2, 0) = (2, 0, 0)`. An action conjugate to the translation is
associative, so this one is not conjugate to the translation. This works over every field; we use
the algebraic closure of `ZMod 2` (characteristic `2 ≠ 0`).
-/

namespace OMA.DMO464098
open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits OMA.S_mo_464098
universe u
variable {k : Type u} [Field k]

def F {R : Type*} [CommRing R] (t : R) (x : ULift.{u} (Fin 3) → R) : ULift.{u} (Fin 3) → R :=
  fun i => if i.down = 0 then x i + t else if i.down = 1 then x i + t * x ⟨0⟩ else x i

lemma map_F {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R)
    (x : ULift.{u} (Fin 3) → R) (i : ULift.{u} (Fin 3)) :
    φ (F t x i) = F (φ t) (φ ∘ x) i := by
  unfold F
  split_ifs <;> simp

lemma appTop_appTop {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Γ(Z, ⊤)) :
    f.appTop (g.appTop a) = (f ≫ g).appTop a := rfl

noncomputable def badAct : GaTimesA3 k ⟶ A3 k :=
  homOfVector (pullback.snd _ _ ≫ A3 k ↘ Base k)
    (F ((pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨⟩))
      (fun j => (pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) j)))

noncomputable def pt {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) : X ⟶ GaTimesA3 k :=
  pullback.lift (homOfVector (q ≫ A3 k ↘ Base k) (fun _ => c)) q (by simp)

lemma pt_snd {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) :
    pt c q ≫ pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k) = q := by
  unfold pt
  exact pullback.lift_snd _ _ _

lemma pt_fst {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) :
    pt c q ≫ pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k) =
      homOfVector (q ≫ A3 k ↘ Base k) (fun _ => c) := by
  unfold pt
  exact pullback.lift_fst _ _ _

lemma pt_fst_coord {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) :
    (pt c q).appTop ((pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop
      (coord (Base k) ⟨⟩)) = c := by
  rw [appTop_appTop, pt_fst, homOfVector_appTop_coord]

lemma pt_snd_coord {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) (j) :
    (pt c q).appTop ((pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)).appTop
      (coord (Base k) j)) = q.appTop (coord (Base k) j) := by
  rw [appTop_appTop, pt_snd]

lemma act_pt {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) :
    pt c q ≫ badAct = homOfVector (q ≫ A3 k ↘ Base k)
      (F c (fun j => q.appTop (coord (Base k) j))) := by
  rw [badAct, comp_homOfVector, ← Category.assoc, pt_snd]
  congr 1
  funext i
  simp only [Function.comp_apply, F]
  split_ifs <;> simp only [map_add, map_mul, pt_fst_coord, pt_snd_coord]

lemma trans_pt {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) :
    pt c q ≫ translationAction k = homOfVector (q ≫ A3 k ↘ Base k)
      (fun i => if i.down = 0 then q.appTop (coord (Base k) i) + c
        else q.appTop (coord (Base k) i)) := by
  rw [translationAction, comp_homOfVector, ← Category.assoc, pt_snd]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split_ifs
  · rw [map_add, pt_fst_coord, pt_snd_coord]
  · rw [pt_snd_coord]

lemma idTimes_pt {X : Scheme.{u}} (c : Γ(X, ⊤)) (q : X ⟶ A3 k) (φ : A3 k ⟶ A3 k)
    (hφ : φ ≫ A3 k ↘ Base k = A3 k ↘ Base k) :
    pt c q ≫ idTimes φ hφ = pt c (q ≫ φ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, idTimes, pullback.lift_fst, ← Category.assoc, pt_fst, Category.comp_id,
      pt_fst, Category.assoc, hφ]
  · rw [Category.assoc, idTimes, pullback.lift_snd, ← Category.assoc, pt_snd, pt_snd]

lemma zeroTimesId_eq : zeroTimesId k = pt 0 (𝟙 (A3 k)) := by
  apply pullback.hom_ext
  · rw [zeroTimesId, pullback.lift_fst, pt_fst, gaZero, comp_homOfVector, Category.comp_id,
      Category.id_comp]
    congr 1
    funext i
    simp only [Function.comp_apply, map_zero]
  · rw [zeroTimesId, pullback.lift_snd, pt_snd]

/-- The non-associative action as a `GaAction`. -/
noncomputable def badAction : GaAction k where
  act := badAct
  is_over := by rw [badAct, homOfVector_over]
  unital := by
    rw [zeroTimesId_eq, act_pt]
    apply hom_ext
    · rw [homOfVector_over, Category.id_comp]
    · intro i
      rw [homOfVector_appTop_coord]
      simp only [F]
      split_ifs <;> simp

/-- A retraction of the shear map of `badAction`. -/
noncomputable def retr : pullback (A3 k ↘ Base k) (A3 k ↘ Base k) ⟶ GaTimesA3 k :=
  pullback.lift (homOfVector (pullback.fst _ _ ≫ A3 k ↘ Base k)
      (fun _ => (pullback.fst (A3 k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨0⟩) -
        (pullback.snd (A3 k ↘ Base k) (A3 k ↘ Base k)).appTop (coord (Base k) ⟨0⟩)))
    (pullback.snd _ _) (by rw [homOfVector_over, pullback.condition])

lemma shear_retr : shear (badAction (k := k)) ≫ retr = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, retr, pullback.lift_fst, Category.id_comp]
    apply hom_ext
    · rw [Category.assoc, homOfVector_over, ← Category.assoc, shear, pullback.lift_fst]
      erw [(badAction (k := k)).is_over]
      exact pullback.condition.symm
    · intro i
      rw [← appTop_appTop, homOfVector_appTop_coord, map_sub, appTop_appTop, appTop_appTop, shear,
        pullback.lift_fst, pullback.lift_snd]
      change (badAct (k := k)).appTop _ - _ = _
      rw [badAct, homOfVector_appTop_coord]
      simp only [F]
      simp
  · rw [Category.assoc, retr, pullback.lift_snd, Category.id_comp, shear, pullback.lift_snd]

lemma badAction_free : (badAction (k := k)).IsFree := by
  have : IsSplitMono (shear (badAction (k := k))) := IsSplitMono.mk' ⟨retr, shear_retr⟩
  unfold GaAction.IsFree
  infer_instance

instance : Nontrivial Γ(Base k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial

lemma not_conj : ¬ (badAction (k := k)).IsConjugateToTranslation := by
  rintro ⟨φ, hφ, h⟩
  have key : ∀ (c : Γ(Base k, ⊤)) (q : Base k ⟶ A3 k),
      (pt c q ≫ badAct) ≫ φ = pt c (q ≫ φ) ≫ translationAction k := by
    intro c q
    rw [Category.assoc]
    erw [h]
    rw [← Category.assoc, idTimes_pt]
  let q0 : Base k ⟶ A3 k := homOfVector (𝟙 _) (fun _ => 0)
  let p1 := pt 1 q0 ≫ badAct
  have e : (pt 1 p1 ≫ badAct) ≫ φ = (pt (1 + 1) q0 ≫ badAct) ≫ φ := by
    rw [key, key, key, trans_pt, trans_pt, trans_pt]
    apply hom_ext
    · simp only [homOfVector_over]
    · intro i
      simp only [homOfVector_appTop_coord]
      split_ifs <;> ring
  have e2 : pt 1 p1 ≫ badAct = pt (1 + 1) q0 ≫ badAct := by
    have := hφ.1
    exact (cancel_mono φ).1 e
  have c1 := congrArg (fun f => f.appTop (coord (Base k) ⟨1⟩)) e2
  simp only [p1, act_pt, homOfVector_appTop_coord, q0, F] at c1
  norm_num at c1

end OMA.DMO464098

open OMA.DMO464098 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098.main) := by
  intro H
  refine not_conj (H (AlgebraicClosure (ULift (ZMod 2))) ?_ _ badAction_free)
  rw [ringChar.eq _ 2]
  norm_num
