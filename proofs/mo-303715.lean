import OMAStatements.S_mo_303715

open OMA.S_mo_303715

namespace Mo303715Proof

section Cast2Calculus

private lemma cast2_trans {α : Type*} {Cell : α → α → Type*} {f₁ f₂ f₃ g₁ g₂ g₃ : α}
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₂ : f₂ = f₃) (hg₂ : g₂ = g₃) (a : Cell f₁ g₁) :
    cast2 hf₂ hg₂ (cast2 hf₁ hg₁ a) = cast2 (hf₁.trans hf₂) (hg₁.trans hg₂) a := by
  cases hf₁; cases hg₁; cases hf₂; cases hg₂; rfl

private lemma cast2_self {α : Type*} {Cell : α → α → Type*} {f g : α}
    (hf : f = f) (hg : g = g) (a : Cell f g) :
    cast2 hf hg a = a := rfl

private lemma cast2_cast2_cast2_cast2_self {α : Type*} {Cell : α → α → Type*}
    {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : α}
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂)
    (hf₂ : f₂ = f₃) (hg₂ : g₂ = g₃)
    (hf₃ : f₃ = f₄) (hg₃ : g₃ = g₄)
    (hf₄ : f₄ = f₁) (hg₄ : g₄ = g₁)
    (a : Cell f₁ g₁) :
    cast2 hf₄ hg₄ (cast2 hf₃ hg₃ (cast2 hf₂ hg₂ (cast2 hf₁ hg₁ a))) = a := by
  cases hf₁; cases hg₁; cases hf₂; cases hg₂; cases hf₃; cases hg₃; rfl

private lemma cast2_id2 (C : Strict2Cat) {X Y : C.Obj} {f f' : C.Hom1 X Y} (hf : f = f') :
    cast2 hf hf (C.id2 f) = C.id2 f' := by
  cases hf; rfl

private lemma vcomp_cast2 (C : Strict2Cat) {X Y : C.Obj} {f f' g g' h h' : C.Hom1 X Y}
    (hf : f = f') (hg : g = g') (hh : h = h') (b : C.Cell2 g h) (a : C.Cell2 f g) :
    C.vcomp (cast2 hg hh b) (cast2 hf hg a) = cast2 hf hh (C.vcomp b a) := by
  cases hf; cases hg; cases hh; rfl

private lemma vcomp_cast2_left (C : Strict2Cat) {X Y : C.Obj} {f g h h' : C.Hom1 X Y}
    (hh : h = h') (b : C.Cell2 g h) (a : C.Cell2 f g) :
    C.vcomp (cast2 rfl hh b) a = cast2 rfl hh (C.vcomp b a) := by
  cases hh; rfl

private lemma vcomp_cast2_right (C : Strict2Cat) {X Y : C.Obj} {f f' g h : C.Hom1 X Y}
    (hf : f = f') (b : C.Cell2 g h) (a : C.Cell2 f g) :
    C.vcomp b (cast2 hf rfl a) = cast2 hf rfl (C.vcomp b a) := by
  cases hf; rfl

private lemma hcomp_cast2_left (C : Strict2Cat) {X Y Z : C.Obj}
    {f₁ f₂ : C.Hom1 X Y} {g₁ g₁' g₂ g₂' : C.Hom1 Y Z}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.hcomp (cast2 hg₁ hg₂ b) a =
      cast2 (congrArg₂ C.comp1 hg₁ rfl) (congrArg₂ C.comp1 hg₂ rfl) (C.hcomp b a) := by
  cases hg₁; cases hg₂; rfl

private lemma hcomp_cast2_right (C : Strict2Cat) {X Y Z : C.Obj}
    {f₁ f₁' f₂ f₂' : C.Hom1 X Y} {g₁ g₂ : C.Hom1 Y Z}
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.hcomp b (cast2 hf₁ hf₂ a) =
      cast2 (congrArg₂ C.comp1 rfl hf₁) (congrArg₂ C.comp1 rfl hf₂) (C.hcomp b a) := by
  cases hf₁; cases hf₂; rfl

private lemma hcomp_assoc_symm (C : Strict2Cat) {W X Y Z : C.Obj}
    {f₁ f₂ : C.Hom1 W X} {g₁ g₂ : C.Hom1 X Y} {h₁ h₂ : C.Hom1 Y Z}
    (c : C.Cell2 h₁ h₂) (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.hcomp (C.hcomp c b) a =
      cast2 (C.comp1_assoc h₁ g₁ f₁) (C.comp1_assoc h₂ g₂ f₂) (C.hcomp c (C.hcomp b a)) := by
  rw [C.hcomp_assoc, cast2_trans]; rfl

private lemma map2_cast2 {C : Strict2Cat} (T : Strict2Monad C) {X Y : C.Obj}
    {f f' g g' : C.Hom1 X Y} (hf : f = f') (hg : g = g') (a : C.Cell2 f g) :
    T.map2 (cast2 hf hg a) = cast2 (congrArg T.map1 hf) (congrArg T.map1 hg) (T.map2 a) := by
  cases hf; cases hg; rfl

end Cast2Calculus

section KleisliEMEquiv

variable {C : Strict2Cat} (T : Strict2Monad C)

/-- Kleisli extension of a 1-cell s : X -> TY to a strict T-algebra morphism TX -> TY. -/
private abbrev ext1 {X Y : C.Obj} (s : C.Hom1 X (T.obj Y)) : C.Hom1 (T.obj X) (T.obj Y) :=
  C.comp1 (T.mu Y) (T.map1 s)

/-- Kleisli extension of a 2-cell a : s₁ => s₂ to a strict T-algebra 2-cell ext1 s₁ => ext1 s₂. -/
private abbrev ext2 {X Y : C.Obj} {s₁ s₂ : C.Hom1 X (T.obj Y)} (a : C.Cell2 s₁ s₂) :
    C.Cell2 (ext1 T s₁) (ext1 T s₂) :=
  C.hcomp (C.id2 (T.mu Y)) (T.map2 a)

/-- Restriction of a 1-cell M : TX -> TY along eta_X : X -> TX. -/
private abbrev res1 {X Y : C.Obj} (M : C.Hom1 (T.obj X) (T.obj Y)) : C.Hom1 X (T.obj Y) :=
  C.comp1 M (T.eta X)

/-- Restriction of a 2-cell a : M₁ => M₂ along eta_X. -/
private abbrev res2 {X Y : C.Obj} {M₁ M₂ : C.Hom1 (T.obj X) (T.obj Y)} (a : C.Cell2 M₁ M₂) :
    C.Cell2 (res1 T M₁) (res1 T M₂) :=
  C.hcomp a (C.id2 (T.eta X))

private lemma ext1_eta (A : C.Obj) : ext1 T (T.eta A) = C.id1 (T.obj A) :=
  T.mu_eta_right A

private lemma ext1_klComp1 {X Y Z : C.Obj}
    (t : C.Hom1 Y (T.obj Z)) (s : C.Hom1 X (T.obj Y)) :
    ext1 T (klComp1 T t s) = C.comp1 (ext1 T t) (ext1 T s) := by
  dsimp only [ext1, klComp1]
  rw [T.map1_comp, T.map1_comp, C.comp1_assoc, C.comp1_assoc, ← T.mu_assoc,
    ← C.comp1_assoc (T.mu Z) (T.mu (T.obj Z)), ← T.mu_nat1, C.comp1_assoc (T.mu Z), C.comp1_assoc]

private lemma ext1_alg {X Y : C.Obj} (s : C.Hom1 X (T.obj Y)) :
    C.comp1 (ext1 T s) (T.mu X) = C.comp1 (T.mu Y) (T.map1 (ext1 T s)) := by
  dsimp only [ext1]
  rw [← C.comp1_assoc, T.mu_nat1, C.comp1_assoc, T.mu_assoc, ← C.comp1_assoc, ← T.map1_comp]

private lemma ext2_id2 {X Y : C.Obj} (s : C.Hom1 X (T.obj Y)) :
    ext2 T (C.id2 s) = C.id2 (ext1 T s) := by
  dsimp only [ext2, ext1]
  rw [T.map2_id, C.hcomp_id2]

private lemma ext2_vcomp {X Y : C.Obj} {s₁ s₂ s₃ : C.Hom1 X (T.obj Y)}
    (b : C.Cell2 s₂ s₃) (a : C.Cell2 s₁ s₂) :
    ext2 T (C.vcomp b a) = C.vcomp (ext2 T b) (ext2 T a) := by
  dsimp only [ext2]
  rw [C.interchange, C.vcomp_id_left, T.map2_vcomp]

private lemma ext2_cast2 {X Y : C.Obj} {s₁ s₁' s₂ s₂' : C.Hom1 X (T.obj Y)}
    (h₁ : s₁ = s₁') (h₂ : s₂ = s₂') (a : C.Cell2 s₁ s₂) :
    ext2 T (cast2 h₁ h₂ a) = cast2 (congrArg (ext1 T) h₁) (congrArg (ext1 T) h₂) (ext2 T a) := by
  cases h₁; cases h₂; rfl

private lemma res2_cast2 {X Y : C.Obj} {M₁ M₁' M₂ M₂' : C.Hom1 (T.obj X) (T.obj Y)}
    (h₁ : M₁ = M₁') (h₂ : M₂ = M₂') (a : C.Cell2 M₁ M₂) :
    res2 T (cast2 h₁ h₂ a) = cast2 (congrArg (res1 T) h₁) (congrArg (res1 T) h₂) (res2 T a) := by
  cases h₁; cases h₂; rfl

private lemma ext2_alg {X Y : C.Obj} {s₁ s₂ : C.Hom1 X (T.obj Y)} (a : C.Cell2 s₁ s₂) :
    C.hcomp (ext2 T a) (C.id2 (T.mu X)) =
      cast2 (ext1_alg T s₁).symm (ext1_alg T s₂).symm
        (C.hcomp (C.id2 (T.mu Y)) (T.map2 (ext2 T a))) := by
  dsimp only [ext2]
  rw [hcomp_assoc_symm, T.mu_nat2, hcomp_cast2_right, cast2_trans, C.hcomp_assoc, cast2_trans]
  have hmu : C.hcomp (C.id2 (T.mu Y)) (C.id2 (T.mu (T.obj Y))) =
      cast2 (T.mu_assoc Y).symm (T.mu_assoc Y).symm
        (C.hcomp (C.id2 (T.mu Y)) (C.id2 (T.map1 (T.mu Y)))) := by
    rw [C.hcomp_id2, C.hcomp_id2, cast2_id2]
  rw [hmu, hcomp_cast2_left, cast2_trans, hcomp_assoc_symm, cast2_trans]
  have h3 : T.map2 (C.hcomp (C.id2 (T.mu Y)) (T.map2 a)) =
      cast2 (T.map1_comp _ _).symm (T.map1_comp _ _).symm
        (C.hcomp (C.id2 (T.map1 (T.mu Y))) (T.map2 (T.map2 a))) := by
    rw [T.map2_hcomp, T.map2_id]
  rw [h3, hcomp_cast2_right, cast2_trans]

private lemma ext2_klHcomp {X Y Z : C.Obj}
    {s₁ s₂ : C.Hom1 X (T.obj Y)} {t₁ t₂ : C.Hom1 Y (T.obj Z)}
    (b : C.Cell2 t₁ t₂) (a : C.Cell2 s₁ s₂) :
    ext2 T (klHcomp T b a) =
      cast2 (ext1_klComp1 T t₁ s₁).symm (ext1_klComp1 T t₂ s₂).symm
        (C.hcomp (ext2 T b) (ext2 T a)) := by
  have hk1 : C.comp1 (T.mu Z) (T.map1 (C.comp1 (T.mu Z) (C.comp1 (T.map1 t₁) s₁))) =
      C.comp1 (ext1 T t₁) (ext1 T s₁) := ext1_klComp1 T t₁ s₁
  have hk2 : C.comp1 (T.mu Z) (T.map1 (C.comp1 (T.mu Z) (C.comp1 (T.map1 t₂) s₂))) =
      C.comp1 (ext1 T t₂) (ext1 T s₂) := ext1_klComp1 T t₂ s₂
  suffices h : C.hcomp (C.id2 (T.mu Z)) (T.map2 (C.hcomp (C.id2 (T.mu Z)) (C.hcomp (T.map2 b) a))) =
      cast2 hk1.symm hk2.symm (C.hcomp (ext2 T b) (ext2 T a)) from h
  rw [T.map2_hcomp, T.map2_id, T.map2_hcomp, hcomp_cast2_right, hcomp_cast2_right, hcomp_cast2_right, cast2_trans]
  rw [C.hcomp_assoc, cast2_trans]
  have hmu : C.hcomp (C.id2 (T.mu Z)) (C.id2 (T.map1 (T.mu Z))) =
      cast2 (T.mu_assoc Z) (T.mu_assoc Z)
        (C.hcomp (C.id2 (T.mu Z)) (C.id2 (T.mu (T.obj Z)))) := by
    rw [C.hcomp_id2, C.hcomp_id2, cast2_id2]
  rw [hmu, hcomp_cast2_left, cast2_trans, hcomp_assoc_symm, cast2_trans]
  rw [C.hcomp_assoc (C.id2 (T.mu (T.obj Z))), hcomp_cast2_right, cast2_trans]
  have hnat : C.hcomp (C.id2 (T.mu (T.obj Z))) (T.map2 (T.map2 b)) =
      cast2 (T.mu_nat1 t₁) (T.mu_nat1 t₂) (C.hcomp (T.map2 b) (C.id2 (T.mu Y))) := by
    rw [T.mu_nat2, cast2_trans, cast2_self]
  rw [hnat, hcomp_cast2_left, hcomp_cast2_right, cast2_trans]
  rw [hcomp_assoc_symm C (T.map2 b), hcomp_cast2_right, cast2_trans]
  rw [C.hcomp_assoc, cast2_trans]

private lemma res1_ext1 {X Y : C.Obj} (s : C.Hom1 X (T.obj Y)) :
    res1 T (ext1 T s) = s := by
  dsimp only [res1, ext1]
  rw [← C.comp1_assoc, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left]

private lemma res2_ext2 {X Y : C.Obj} {s₁ s₂ : C.Hom1 X (T.obj Y)} (a : C.Cell2 s₁ s₂) :
    res2 T (ext2 T a) = cast2 (res1_ext1 T s₁).symm (res1_ext1 T s₂).symm a := by
  dsimp only [res2, res1, ext2, ext1]
  rw [hcomp_assoc_symm, T.eta_nat2, hcomp_cast2_right, cast2_trans, C.hcomp_assoc, cast2_trans]
  have hmu : C.hcomp (C.id2 (T.mu Y)) (C.id2 (T.eta (T.obj Y))) =
      cast2 (T.mu_eta_left Y).symm (T.mu_eta_left Y).symm (C.id2 (C.id1 (T.obj Y))) := by
    rw [C.hcomp_id2, cast2_id2]
  rw [hmu, hcomp_cast2_left, cast2_trans, C.hcomp_id1_left, cast2_trans]

private lemma ext1_res1 {X Y : C.Obj} {M : C.Hom1 (T.obj X) (T.obj Y)}
    (hM : C.comp1 M (T.mu X) = C.comp1 (T.mu Y) (T.map1 M)) :
    ext1 T (res1 T M) = M := by
  dsimp only [ext1, res1]
  rw [T.map1_comp, C.comp1_assoc, ← hM, ← C.comp1_assoc, T.mu_eta_right, C.comp1_id_right]

private lemma ext2_res2 {X Y : C.Obj} {M₁ M₂ : C.Hom1 (T.obj X) (T.obj Y)}
    (hM₁ : C.comp1 M₁ (T.mu X) = C.comp1 (T.mu Y) (T.map1 M₁))
    (hM₂ : C.comp1 M₂ (T.mu X) = C.comp1 (T.mu Y) (T.map1 M₂))
    (a : C.Cell2 M₁ M₂)
    (ha : C.hcomp a (C.id2 (T.mu X)) =
      cast2 hM₁.symm hM₂.symm (C.hcomp (C.id2 (T.mu Y)) (T.map2 a))) :
    ext2 T (res2 T a) = cast2 (ext1_res1 T hM₁).symm (ext1_res1 T hM₂).symm a := by
  dsimp only [ext2, ext1, res2, res1]
  rw [T.map2_hcomp, T.map2_id, hcomp_cast2_right, C.hcomp_assoc, cast2_trans]
  have hrev : C.hcomp (C.id2 (T.mu Y)) (T.map2 a) =
      cast2 hM₁ hM₂ (C.hcomp a (C.id2 (T.mu X))) := by
    rw [ha, cast2_trans, cast2_self]
  rw [hrev, hcomp_cast2_left, cast2_trans, hcomp_assoc_symm, cast2_trans]
  have hmu : C.hcomp (C.id2 (T.mu X)) (C.id2 (T.map1 (T.eta X))) =
      cast2 (T.mu_eta_right X).symm (T.mu_eta_right X).symm (C.id2 (C.id1 (T.obj X))) := by
    rw [C.hcomp_id2, cast2_id2]
  rw [hmu, hcomp_cast2_right, cast2_trans, C.hcomp_id1_right, cast2_trans]

private lemma klToEM_unit_left (A : C.Obj) (m : KleisliMonad T A) :
    C.vcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult))
      (C.hcomp (cast2 (ext1_eta T A) rfl (ext2 T m.unit)) (C.id2 (ext1 T m.endo))) =
      cast2 (C.comp1_id_left (ext1 T m.endo)).symm rfl (C.id2 (ext1 T m.endo)) := by
  rw [hcomp_cast2_left]
  have hkl := ext2_klHcomp T m.unit (C.id2 m.endo)
  rw [ext2_id2] at hkl
  have hkl' : C.hcomp (ext2 T m.unit) (C.id2 (ext1 T m.endo)) =
      cast2 (ext1_klComp1 T (T.eta A) m.endo) (ext1_klComp1 T m.endo m.endo)
        (ext2 T (klHcomp T m.unit (C.id2 m.endo))) := by
    rw [hkl, cast2_trans, cast2_self]
  rw [hkl', cast2_trans, vcomp_cast2 C _ _ rfl, ← ext2_vcomp, m.unit_left,
    ext2_cast2, ext2_id2, cast2_trans]

private lemma klToEM_unit_right (A : C.Obj) (m : KleisliMonad T A) :
    C.vcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult))
      (C.hcomp (C.id2 (ext1 T m.endo)) (cast2 (ext1_eta T A) rfl (ext2 T m.unit))) =
      cast2 (C.comp1_id_right (ext1 T m.endo)).symm rfl (C.id2 (ext1 T m.endo)) := by
  rw [hcomp_cast2_right]
  have hkl := ext2_klHcomp T (C.id2 m.endo) m.unit
  rw [ext2_id2] at hkl
  have hkl' : C.hcomp (C.id2 (ext1 T m.endo)) (ext2 T m.unit) =
      cast2 (ext1_klComp1 T m.endo (T.eta A)) (ext1_klComp1 T m.endo m.endo)
        (ext2 T (klHcomp T (C.id2 m.endo) m.unit)) := by
    rw [hkl, cast2_trans, cast2_self]
  rw [hkl', cast2_trans, vcomp_cast2 C _ _ rfl, ← ext2_vcomp, m.unit_right,
    ext2_cast2, ext2_id2, cast2_trans]

private lemma klToEM_assoc (A : C.Obj) (m : KleisliMonad T A) :
    C.vcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult))
      (C.hcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult)) (C.id2 (ext1 T m.endo))) =
      C.vcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult))
        (cast2 (C.comp1_assoc (ext1 T m.endo) (ext1 T m.endo) (ext1 T m.endo)) rfl
          (C.hcomp (C.id2 (ext1 T m.endo)) (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult)))) := by
  rw [hcomp_cast2_left]
  have hklL := ext2_klHcomp T m.mult (C.id2 m.endo)
  rw [ext2_id2] at hklL
  have hklL' : C.hcomp (ext2 T m.mult) (C.id2 (ext1 T m.endo)) =
      cast2 (ext1_klComp1 T (klComp1 T m.endo m.endo) m.endo) (ext1_klComp1 T m.endo m.endo)
        (ext2 T (klHcomp T m.mult (C.id2 m.endo))) := by
    rw [hklL, cast2_trans, cast2_self]
  rw [hklL', cast2_trans, vcomp_cast2 C _ _ rfl, ← ext2_vcomp, m.assoc, ext2_vcomp,
    ext2_cast2]
  rw [hcomp_cast2_right]
  have hklR := ext2_klHcomp T (C.id2 m.endo) m.mult
  rw [ext2_id2] at hklR
  have hklR' : C.hcomp (C.id2 (ext1 T m.endo)) (ext2 T m.mult) =
      cast2 (ext1_klComp1 T m.endo (klComp1 T m.endo m.endo)) (ext1_klComp1 T m.endo m.endo)
        (ext2 T (klHcomp T (C.id2 m.endo) m.mult)) := by
    rw [hklR, cast2_trans, cast2_self]
  rw [hklR', cast2_trans, cast2_trans, vcomp_cast2 C _ _ rfl, vcomp_cast2_right, cast2_trans]

private lemma klToEM_unit_alg (A : C.Obj) (m : KleisliMonad T A) :
    C.hcomp (cast2 (ext1_eta T A) rfl (ext2 T m.unit)) (C.id2 (T.mu A)) =
      cast2 (Eq.symm (by rw [C.comp1_id_left, T.map1_id, C.comp1_id_right])) (ext1_alg T m.endo).symm
        (C.hcomp (C.id2 (T.mu A)) (T.map2 (cast2 (ext1_eta T A) rfl (ext2 T m.unit)))) := by
  rw [hcomp_cast2_left, ext2_alg, cast2_trans, map2_cast2, hcomp_cast2_right, cast2_trans]

private lemma klToEM_mult_alg (A : C.Obj) (m : KleisliMonad T A) :
    C.hcomp (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult)) (C.id2 (T.mu A)) =
      cast2 (Eq.symm (by rw [← C.comp1_assoc, ext1_alg, C.comp1_assoc, ext1_alg, ← C.comp1_assoc, ← T.map1_comp]))
        (ext1_alg T m.endo).symm
        (C.hcomp (C.id2 (T.mu A)) (T.map2 (cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult)))) := by
  rw [hcomp_cast2_left, ext2_alg, cast2_trans, map2_cast2, hcomp_cast2_right, cast2_trans]

/-- Forward map: KleisliMonad T A -> EMFreeMonad T A. -/
private def klToEM (A : C.Obj) (m : KleisliMonad T A) : EMFreeMonad T A where
  monad := {
    endo := ext1 T m.endo
    unit := cast2 (ext1_eta T A) rfl (ext2 T m.unit)
    mult := cast2 (ext1_klComp1 T m.endo m.endo) rfl (ext2 T m.mult)
    unit_left := klToEM_unit_left T A m
    unit_right := klToEM_unit_right T A m
    assoc := klToEM_assoc T A m
  }
  endo_alg := ext1_alg T m.endo
  unit_alg := klToEM_unit_alg T A m
  mult_alg := klToEM_mult_alg T A m

private lemma res1_comp1_eq_klComp1 {A : C.Obj} {M₁ M₂ : C.Hom1 (T.obj A) (T.obj A)}
    (hM₁ : C.comp1 M₁ (T.mu A) = C.comp1 (T.mu A) (T.map1 M₁)) :
    res1 T (C.comp1 M₁ M₂) = klComp1 T (res1 T M₁) (res1 T M₂) := by
  have heq : ext1 T (res1 T M₁) = M₁ := ext1_res1 T hM₁
  dsimp only [klComp1, res1]
  have h1 : C.comp1 (T.mu A) (C.comp1 (T.map1 (C.comp1 M₁ (T.eta A))) (C.comp1 M₂ (T.eta A))) =
      C.comp1 (ext1 T (res1 T M₁)) (C.comp1 M₂ (T.eta A)) := by
    dsimp only [ext1, res1]
    rw [C.comp1_assoc]
  rw [h1, heq, C.comp1_assoc]

private lemma res2_hcomp_eq_klHcomp {A : C.Obj}
    {M₁ M₂ N₁ N₂ : C.Hom1 (T.obj A) (T.obj A)}
    (hM₁ : C.comp1 M₁ (T.mu A) = C.comp1 (T.mu A) (T.map1 M₁))
    (hM₂ : C.comp1 M₂ (T.mu A) = C.comp1 (T.mu A) (T.map1 M₂))
    (b : C.Cell2 M₁ M₂) (a : C.Cell2 N₁ N₂)
    (hb : C.hcomp b (C.id2 (T.mu A)) =
      cast2 hM₁.symm hM₂.symm (C.hcomp (C.id2 (T.mu A)) (T.map2 b))) :
    res2 T (C.hcomp b a) =
      cast2 (res1_comp1_eq_klComp1 T hM₁).symm (res1_comp1_eq_klComp1 T hM₂).symm
        (klHcomp T (res2 T b) (res2 T a)) := by
  have hk1 : res1 T (C.comp1 M₁ N₁) =
      C.comp1 (T.mu A) (C.comp1 (T.map1 (res1 T M₁)) (res1 T N₁)) :=
    res1_comp1_eq_klComp1 T hM₁
  have hk2 : res1 T (C.comp1 M₂ N₂) =
      C.comp1 (T.mu A) (C.comp1 (T.map1 (res1 T M₂)) (res1 T N₂)) :=
    res1_comp1_eq_klComp1 T hM₂
  suffices h : res2 T (C.hcomp b a) =
      cast2 hk1.symm hk2.symm (C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 (res2 T b)) (res2 T a))) from h
  have h1 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 (res2 T b)) (res2 T a)) =
      cast2 (C.comp1_assoc _ _ _).symm (C.comp1_assoc _ _ _).symm
        (C.hcomp (ext2 T (res2 T b)) (res2 T a)) :=
    C.hcomp_assoc (C.id2 (T.mu A)) (T.map2 (res2 T b)) (res2 T a)
  rw [h1, ext2_res2 T hM₁ hM₂ b hb, hcomp_cast2_left, cast2_trans, cast2_trans]
  rw [C.hcomp_assoc b a (C.id2 (T.eta A)), cast2_trans, cast2_self]

private lemma res1_id1 (A : C.Obj) : res1 T (C.id1 (T.obj A)) = T.eta A :=
  C.comp1_id_left (T.eta A)

private lemma res2_id2 {X Y : C.Obj} (M : C.Hom1 (T.obj X) (T.obj Y)) :
    res2 T (C.id2 M) = C.id2 (res1 T M) := by
  dsimp only [res2, res1]
  exact C.hcomp_id2 M (T.eta X)

private lemma res2_vcomp {X Y : C.Obj} {M₁ M₂ M₃ : C.Hom1 (T.obj X) (T.obj Y)}
    (b : C.Cell2 M₂ M₃) (a : C.Cell2 M₁ M₂) :
    res2 T (C.vcomp b a) = C.vcomp (res2 T b) (res2 T a) := by
  dsimp only [res2, res1]
  rw [C.interchange, C.vcomp_id_left]

/-- Backward map: EMFreeMonad T A -> KleisliMonad T A. -/
private def emToKl (A : C.Obj) (n : EMFreeMonad T A) : KleisliMonad T A where
  endo := res1 T n.monad.endo
  unit := cast2 (res1_id1 T A) rfl (res2 T n.monad.unit)
  mult := cast2 (res1_comp1_eq_klComp1 T n.endo_alg) rfl (res2 T n.monad.mult)
  unit_left := by
    have hid_alg : C.comp1 (C.id1 (T.obj A)) (T.mu A) = C.comp1 (T.mu A) (T.map1 (C.id1 (T.obj A))) := by
      rw [C.comp1_id_left, T.map1_id, C.comp1_id_right]
    have hkl := res2_hcomp_eq_klHcomp T hid_alg n.endo_alg n.monad.unit (C.id2 n.monad.endo) n.unit_alg
    rw [res2_id2] at hkl
    have hkl' : klHcomp T (res2 T n.monad.unit) (C.id2 (res1 T n.monad.endo)) =
        cast2 (res1_comp1_eq_klComp1 T hid_alg) (res1_comp1_eq_klComp1 T n.endo_alg)
          (res2 T (C.hcomp n.monad.unit (C.id2 n.monad.endo))) := by
      rw [hkl, cast2_trans]; rfl
    have hcast : klHcomp T (cast2 (res1_id1 T A) rfl (res2 T n.monad.unit)) (C.id2 (res1 T n.monad.endo)) =
        cast2 (congrArg (fun x => klComp1 T x (res1 T n.monad.endo)) (res1_id1 T A)) rfl
          (klHcomp T (res2 T n.monad.unit) (C.id2 (res1 T n.monad.endo))) := by
      dsimp only [klHcomp]
      rw [map2_cast2, hcomp_cast2_left, hcomp_cast2_right]; rfl
    rw [hcast, hkl', cast2_trans, vcomp_cast2 C _ _ rfl, ← res2_vcomp, n.monad.unit_left,
      res2_cast2, res2_id2, cast2_trans]
  unit_right := by
    have hkl := res2_hcomp_eq_klHcomp T n.endo_alg n.endo_alg (C.id2 n.monad.endo) n.monad.unit
      (by rw [T.map2_id, C.hcomp_id2, C.hcomp_id2, cast2_id2])
    rw [res2_id2] at hkl
    have hkl' : klHcomp T (C.id2 (res1 T n.monad.endo)) (res2 T n.monad.unit) =
        cast2 (res1_comp1_eq_klComp1 T n.endo_alg) (res1_comp1_eq_klComp1 T n.endo_alg)
          (res2 T (C.hcomp (C.id2 n.monad.endo) n.monad.unit)) := by
      rw [hkl, cast2_trans]; rfl
    have hcast : klHcomp T (C.id2 (res1 T n.monad.endo)) (cast2 (res1_id1 T A) rfl (res2 T n.monad.unit)) =
        cast2 (congrArg (fun x => klComp1 T (res1 T n.monad.endo) x) (res1_id1 T A)) rfl
          (klHcomp T (C.id2 (res1 T n.monad.endo)) (res2 T n.monad.unit)) := by
      dsimp only [klHcomp]
      rw [hcomp_cast2_right, hcomp_cast2_right]; rfl
    rw [hcast, hkl', cast2_trans, vcomp_cast2 C _ _ rfl, ← res2_vcomp, n.monad.unit_right,
      res2_cast2, res2_id2, cast2_trans]
  assoc := by
    have hcc_alg : C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.mu A) =
        C.comp1 (T.mu A) (T.map1 (C.comp1 n.monad.endo n.monad.endo)) := by
      rw [← C.comp1_assoc, n.endo_alg, C.comp1_assoc, n.endo_alg, ← C.comp1_assoc, ← T.map1_comp]
    have hklL := res2_hcomp_eq_klHcomp T hcc_alg n.endo_alg n.monad.mult (C.id2 n.monad.endo) n.mult_alg
    rw [res2_id2] at hklL
    have hklL' : klHcomp T (res2 T n.monad.mult) (C.id2 (res1 T n.monad.endo)) =
        cast2 (res1_comp1_eq_klComp1 T hcc_alg) (res1_comp1_eq_klComp1 T n.endo_alg)
          (res2 T (C.hcomp n.monad.mult (C.id2 n.monad.endo))) := by
      rw [hklL, cast2_trans]; rfl
    have hcastL : klHcomp T (cast2 (res1_comp1_eq_klComp1 T n.endo_alg) rfl (res2 T n.monad.mult))
          (C.id2 (res1 T n.monad.endo)) =
        cast2 (congrArg (fun x => klComp1 T x (res1 T n.monad.endo)) (res1_comp1_eq_klComp1 T n.endo_alg)) rfl
          (klHcomp T (res2 T n.monad.mult) (C.id2 (res1 T n.monad.endo))) := by
      dsimp only [klHcomp]
      rw [map2_cast2, hcomp_cast2_left, hcomp_cast2_right]; rfl
    rw [hcastL, hklL', cast2_trans, vcomp_cast2 C _ _ rfl, ← res2_vcomp, n.monad.assoc,
      res2_vcomp, res2_cast2]
    have hklR := res2_hcomp_eq_klHcomp T n.endo_alg n.endo_alg (C.id2 n.monad.endo) n.monad.mult
      (by rw [T.map2_id, C.hcomp_id2, C.hcomp_id2, cast2_id2])
    rw [res2_id2] at hklR
    have hklR' : klHcomp T (C.id2 (res1 T n.monad.endo)) (res2 T n.monad.mult) =
        cast2 (res1_comp1_eq_klComp1 T n.endo_alg) (res1_comp1_eq_klComp1 T n.endo_alg)
          (res2 T (C.hcomp (C.id2 n.monad.endo) n.monad.mult)) := by
      rw [hklR, cast2_trans]; rfl
    have hcastR : klHcomp T (C.id2 (res1 T n.monad.endo))
          (cast2 (res1_comp1_eq_klComp1 T n.endo_alg) rfl (res2 T n.monad.mult)) =
        cast2 (congrArg (fun x => klComp1 T (res1 T n.monad.endo) x) (res1_comp1_eq_klComp1 T n.endo_alg)) rfl
          (klHcomp T (C.id2 (res1 T n.monad.endo)) (res2 T n.monad.mult)) := by
      dsimp only [klHcomp]
      rw [hcomp_cast2_right, hcomp_cast2_right]; rfl
    rw [hcastR, hklR', cast2_trans, cast2_trans, vcomp_cast2 C _ _ rfl, vcomp_cast2_right, cast2_trans]

private lemma klMonad_ext {A : C.Obj} {m₁ m₂ : KleisliMonad T A}
    (he : m₁.endo = m₂.endo)
    (hu : cast2 rfl he m₁.unit = m₂.unit)
    (hm : cast2 (congrArg₂ (klComp1 T) he he) he m₁.mult = m₂.mult) :
    m₁ = m₂ := by
  cases m₁; cases m₂; dsimp only at he hu hm
  subst he
  dsimp only [cast2] at hu hm
  subst hu; subst hm; rfl

private lemma emFreeMonad_ext {A : C.Obj} {n₁ n₂ : EMFreeMonad T A}
    (he : n₁.monad.endo = n₂.monad.endo)
    (hu : cast2 rfl he n₁.monad.unit = n₂.monad.unit)
    (hm : cast2 (congrArg₂ C.comp1 he he) he n₁.monad.mult = n₂.monad.mult) :
    n₁ = n₂ := by
  cases n₁ with | mk mon1 _ _ _ =>
  cases n₂ with | mk mon2 _ _ _ =>
  cases mon1; cases mon2
  dsimp only at he hu hm
  subst he
  dsimp only [cast2] at hu hm
  subst hu; subst hm; rfl

private lemma emToKl_klToEM (A : C.Obj) (m : KleisliMonad T A) :
    emToKl T A (klToEM T A m) = m := by
  refine klMonad_ext T (res1_ext1 T m.endo) ?_ ?_
  · dsimp only [emToKl, klToEM]
    rw [res2_cast2, res2_ext2]; apply cast2_cast2_cast2_cast2_self
  · dsimp only [emToKl, klToEM]
    rw [res2_cast2, res2_ext2]; apply cast2_cast2_cast2_cast2_self

private lemma klToEM_emToKl (A : C.Obj) (n : EMFreeMonad T A) :
    klToEM T A (emToKl T A n) = n := by
  refine emFreeMonad_ext T (ext1_res1 T n.endo_alg) ?_ ?_
  · dsimp only [klToEM, emToKl]
    have hid_alg : C.comp1 (C.id1 (T.obj A)) (T.mu A) = C.comp1 (T.mu A) (T.map1 (C.id1 (T.obj A))) := by
      rw [C.comp1_id_left, T.map1_id, C.comp1_id_right]
    rw [ext2_cast2, ext2_res2 T hid_alg n.endo_alg n.monad.unit n.unit_alg]
    apply cast2_cast2_cast2_cast2_self
  · dsimp only [klToEM, emToKl]
    have hcc_alg : C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.mu A) =
        C.comp1 (T.mu A) (T.map1 (C.comp1 n.monad.endo n.monad.endo)) := by
      rw [← C.comp1_assoc, n.endo_alg, C.comp1_assoc, n.endo_alg, ← C.comp1_assoc, ← T.map1_comp]
    rw [ext2_cast2, ext2_res2 T hcc_alg n.endo_alg n.monad.mult n.mult_alg]
    apply cast2_cast2_cast2_cast2_self

private def klEMEquiv (A : C.Obj) : KleisliMonad T A ≃ EMFreeMonad T A where
  toFun := klToEM T A
  invFun := emToKl T A
  left_inv := emToKl_klToEM T A
  right_inv := klToEM_emToKl T A

end KleisliEMEquiv

section DownsetPromonads

private def klToCoarsening (A : PreordObj) (m : KleisliMonad downsetMonad A) :
    CoarseningPreorder A where
  rel := fun x y => (m.endo.toFun y).mem x
  extends_le := fun {x y} hxy => m.unit.down y x hxy
  rel_trans := fun {x y z} hxy hyz => by
    apply m.mult.down z x
    exact ⟨m.endo.toFun y, ⟨y, hyz, fun _ h => h⟩, hxy⟩

private def coarseningToKl (A : PreordObj) (r : CoarseningPreorder A) :
    KleisliMonad downsetMonad A where
  endo := {
    toFun := fun y => {
      mem := fun x => r.rel x y
      down_closed := fun h₁ h₂ => r.rel_trans (r.extends_le h₁) h₂
    }
    monotone := fun h₁ _ h₂ => r.rel_trans h₂ (r.extends_le h₁)
  }
  unit := ⟨fun _ _ hxy => r.extends_le hxy⟩
  mult := ⟨fun z x ⟨U, ⟨y, hyz, hUy⟩, hxU⟩ => r.rel_trans (hUy x hxU) hyz⟩
  unit_left := by apply Subsingleton.elim (α := PLift _)
  unit_right := by apply Subsingleton.elim (α := PLift _)
  assoc := by apply Subsingleton.elim (α := PLift _)

private def downsetEquiv (A : PreordObj) :
    KleisliMonad downsetMonad A ≃ CoarseningPreorder A where
  toFun := klToCoarsening A
  invFun := coarseningToKl A
  left_inv := fun m => by
    have hendo : (coarseningToKl A (klToCoarsening A m)).endo = m.endo := by
      cases m with | mk endo unit mult ul ur ass =>
      cases endo with | mk f mono =>
      change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
      congr 1
    refine klMonad_ext downsetMonad hendo ?_ ?_
    · apply Subsingleton.elim (α := PLift _)
    · apply Subsingleton.elim (α := PLift _)
  right_inv := fun r => by
    cases r; rfl

end DownsetPromonads

end Mo303715Proof

theorem OMA.solution : type_of% @OMA.S_mo_303715.main := by
  refine ⟨fun C T A => ?_, fun A => ?_⟩
  · exact ⟨Mo303715Proof.klEMEquiv T A, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨Mo303715Proof.downsetEquiv A, fun _ _ _ => Iff.rfl⟩
