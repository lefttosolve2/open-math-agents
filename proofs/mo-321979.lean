import OMAStatements.S_mo_321979
import Mathlib

-- Problem: MathOverflow 321979 (Automorphism group of a torsor)
-- Credit: @scott-cmd11

namespace OMA.P_mo_321979

open CategoryTheory Opposite OMA.S_mo_321979

universe u v w

variable {C : Type u} [Category.{v} C]
variable {G : Cᵒᵖ ⥤ GrpCat.{w}} {P : Cᵒᵖ ⥤ Type w}

private lemma diff_self (T : Torsor G P) {V : C} (p : P.obj (op V)) :
    T.diff p p = 1 := by
  have h := T.diff_move p 1
  rwa [T.move_one] at h

private lemma diff_move_right (T : Torsor G P) {V : C} (p q : P.obj (op V)) (g : G.obj (op V)) :
    T.diff p (T.move q g) = T.diff p q * g := by
  have h : T.move p (T.diff p q * g) = T.move q g := by
    rw [← T.move_mul, T.move_diff]
  rw [← h, T.diff_move]

private lemma diff_restrict (T : Torsor G P) {V W : C} (f : V ⟶ W)
    (p q : P.obj (op W)) :
    T.diff (P.map f.op p) (P.map f.op q) = G.map f.op (T.diff p q) := by
  have h := T.restrict f p (T.diff p q)
  rw [T.move_diff] at h
  rw [h, T.diff_move]

private lemma move_inj (T : Torsor G P) {V : C} (p : P.obj (op V)) {g h : G.obj (op V)}
    (hgh : T.move p g = T.move p h) : g = h := by
  have := congrArg (T.diff p) hgh
  rwa [T.diff_move, T.diff_move] at this

private def toAuto (T : Torsor G P) (U : C) (a : AdjointSections T U) : Automorphisms T U :=
  ⟨fun I p => T.move p (a.val I p),
    ⟨fun I => by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun q => T.move q (a.val I q)⁻¹, ?_, ?_⟩
      · intro p
        dsimp only
        rw [a.2.2 I p (a.val I p), T.move_mul]
        have h1 : a.val I p * ((a.val I p)⁻¹ * a.val I p * a.val I p)⁻¹ = 1 := by group
        rw [h1, T.move_one]
      · intro q
        dsimp only
        rw [a.2.2 I q (a.val I q)⁻¹]
        simp only [inv_inv, mul_inv_cancel_right]
        rw [T.move_mul, inv_mul_cancel, T.move_one],
     fun {I K} h p => by
      dsimp only
      rw [a.2.1 h p, T.restrict],
     fun I p g => by
      dsimp only
      rw [a.2.2 I p g, T.move_mul, T.move_mul]
      congr 1
      group⟩⟩

private def ofAuto (T : Torsor G P) (U : C) (f : Automorphisms T U) : AdjointSections T U :=
  ⟨fun I p => T.diff p (f.val I p),
    ⟨fun {I K} h p => by
      dsimp only
      rw [f.2.2.1 h p, diff_restrict],
     fun I p g => by
      dsimp only
      rw [f.2.2.2 I p g]
      have h : T.move (T.move p g) (g⁻¹ * T.diff p (f.val I p) * g) = T.move (f.val I p) g := by
        rw [T.move_mul]
        have hmul : g * (g⁻¹ * T.diff p (f.val I p) * g) = T.diff p (f.val I p) * g := by group
        rw [hmul, ← T.move_mul, T.move_diff]
      rw [← h, T.diff_move]⟩⟩

private def equivAuto (T : Torsor G P) (U : C) : AdjointSections T U ≃ Automorphisms T U where
  toFun := toAuto T U
  invFun := ofAuto T U
  left_inv a := by
    apply Subtype.ext
    funext I p
    exact T.diff_move p (a.val I p)
  right_inv f := by
    apply Subtype.ext
    funext I p
    exact T.move_diff p (f.val I p)

end OMA.P_mo_321979

theorem OMA.solution : type_of% @OMA.S_mo_321979.main := by
  open CategoryTheory Opposite OMA.S_mo_321979 OMA.P_mo_321979 in
  intro C _ J G P _ _ _ T U
  refine ⟨equivAuto T U, ?_, ?_, ?_⟩
  · intro a I p
    rfl
  · intro a b d
    constructor
    · intro h I p
      change T.move p (d.val I p) = T.move (T.move p (b.val I p)) (a.val I (T.move p (b.val I p)))
      rw [a.2.2 I p (b.val I p), T.move_mul, h I p]
      congr 1
      group
    · intro h I p
      have hp := h I p
      change T.move p (d.val I p) =
        T.move (T.move p (b.val I p)) (a.val I (T.move p (b.val I p))) at hp
      rw [a.2.2 I p (b.val I p), T.move_mul] at hp
      have hmul : b.val I p * ((b.val I p)⁻¹ * a.val I p * b.val I p) = a.val I p * b.val I p := by
        group
      rw [hmul] at hp
      exact move_inj T p hp
  · intro p
    constructor
    · -- Injective
      intro a b hab
      apply Subtype.ext
      funext I q
      let h : I ⟶ Over.mk (𝟙 U) := Over.homMk I.hom (Category.comp_id I.hom)
      let pI : P.obj (op I.left) := P.map h.left.op p
      let g : G.obj (op I.left) := T.diff pI q
      have hq : T.move pI g = q := T.move_diff pI q
      rw [← hq, a.2.2 I pI g, b.2.2 I pI g]
      have ha : a.val I pI = G.map h.left.op (a.val (Over.mk (𝟙 U)) p) := a.2.1 h p
      have hb : b.val I pI = G.map h.left.op (b.val (Over.mk (𝟙 U)) p) := b.2.1 h p
      dsimp only at hab
      rw [ha, hb, hab]
    · -- Surjective
      intro g₀
      let a : AdjointSections T U :=
        ⟨fun I q =>
          (T.diff (P.map I.hom.op p) q)⁻¹ * G.map I.hom.op g₀ * T.diff (P.map I.hom.op p) q,
         ⟨fun {I K} h q => by
            have hcomp : h.left ≫ K.hom = I.hom := Over.w h
            have hop : I.hom.op = K.hom.op ≫ h.left.op := by rw [← hcomp]; rfl
            have hp : P.map I.hom.op p = P.map h.left.op (P.map K.hom.op p) := by
              rw [hop, P.map_comp]; rfl
            have hg : G.map I.hom.op g₀ = G.map h.left.op (G.map K.hom.op g₀) := by
              rw [hop, G.map_comp]; rfl
            dsimp only
            rw [hp, diff_restrict, hg]
            simp only [map_mul, map_inv],
          fun I q g => by
            dsimp only
            rw [diff_move_right]
            group⟩⟩
      refine ⟨a, ?_⟩
      change (T.diff (P.map (𝟙 U).op p) p)⁻¹ * G.map (𝟙 U).op g₀ * T.diff (P.map (𝟙 U).op p) p = g₀
      have hp1 : P.map (𝟙 U).op p = p := by
        change P.map (𝟙 (op U)) p = p
        rw [P.map_id]
        rfl
      have hg1 : G.map (𝟙 U).op g₀ = g₀ := by
        change G.map (𝟙 (op U)) g₀ = g₀
        rw [G.map_id]
        rfl
      rw [hp1, diff_self, hg1]
      group
