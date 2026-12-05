import OMAStatements.S_mo_352607
import Mathlib

/-!
# Proof of mo-352607

Given a nonempty category `J` in which every pair of objects are retracts of a common
object, and a functor `F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat` admitting a coend `coend F`:

1. Retraction lift: if `s : j ⟶ k` and `r : k ⟶ j` satisfy `s ≫ r = 𝟙 j`, then for any
   `y : (F.obj (op j)).obj j`, the coend wedge condition applied to `s` maps
   `z := (F.obj (op k)).map s ((F.map r.op).app j y)` in `(F.obj (op k)).obj k` to
   `coend.ι F k z = coend.ι F j y`.
2. Subgroup property: the set `H` of elements of `coend F` represented by some diagonal
   summand `(F.obj (op j)).obj j` contains `0` (via `Nonempty J`), is closed under negation,
   and is closed under addition (moving any two representatives to a common dominating object
   `k` and adding there).
3. Surjectivity: applying `coend.hom_ext` to the quotient map `coend F ⟶ coend F ⧸ H` and
   the zero morphism shows the quotient map vanishes, so every `x : ↥(coend F)` lies in `H`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA_mo_352607

private lemma retract_lift {J : Type*} [Category J] (F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat)
    [HasCoend F] {j k : J} (s : j ⟶ k) (r : k ⟶ j) (hsr : s ≫ r = 𝟙 j)
    (y : (F.obj (op j)).obj j) :
    ∃ z : (F.obj (op k)).obj k, coend.ι F k z = coend.ι F j y := by
  let u : (F.obj (op k)).obj j := (F.map r.op).app j y
  refine ⟨(F.obj (op k)).map s u, ?_⟩
  have hcond := coend.condition F s
  have happ := congrArg (fun f : (F.obj (op k)).obj j ⟶ coend F => f u) hcond
  simp only [ConcreteCategory.comp_apply] at happ
  rw [← happ]
  have hcomp : ((F.map s.op).app j) (((F.map r.op).app j) y) = y := by
    have hmap : F.map r.op ≫ F.map s.op = 𝟙 (F.obj (op j)) := by
      rw [← F.map_comp, ← op_comp, hsr, op_id, F.map_id]
    have happ2 := congrArg (fun η : F.obj (op j) ⟶ F.obj (op j) => η.app j y) hmap
    simpa using happ2
  change coend.ι F j (((F.map s.op).app j) (((F.map r.op).app j) y)) = coend.ι F j y
  rw [hcomp]

end OMA_mo_352607

theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ hneJ hpair F _ x
  let j₀ : J := Classical.arbitrary J
  let H : AddSubgroup ↥(coend F) :=
    { carrier := {w : ↥(coend F) | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = w}
      zero_mem' := ⟨j₀, 0, map_zero _⟩
      neg_mem' := by
        rintro w ⟨j, y, rfl⟩
        exact ⟨j, -y, map_neg _ y⟩
      add_mem' := by
        rintro w₁ w₂ ⟨i, y₁, rfl⟩ ⟨j, y₂, rfl⟩
        rcases hpair i j with ⟨k, ⟨si, ri, hsi⟩, ⟨sj, rj, hsj⟩⟩
        rcases OMA_mo_352607.retract_lift F si ri hsi y₁ with ⟨z₁, hz₁⟩
        rcases OMA_mo_352607.retract_lift F sj rj hsj y₂ with ⟨z₂, hz₂⟩
        refine ⟨k, z₁ + z₂, ?_⟩
        rw [map_add, hz₁, hz₂] }
  let q : coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  let z : coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ H) :=
    AddCommGrpCat.ofHom (0 : ↥(coend F) →+ (↥(coend F) ⧸ H))
  have hqz : q = z := by
    apply coend.hom_ext
    intro j
    ext y
    change (coend.ι F j y : ↥(coend F) ⧸ H) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨j, y, rfl⟩
  have hxH : x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have hqx := congrArg (fun f : coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ H) => f x) hqz
    change (x : ↥(coend F) ⧸ H) = 0 at hqx
    exact hqx
  exact hxH
