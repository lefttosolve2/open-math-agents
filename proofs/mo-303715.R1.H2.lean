import OMAReductions.R_mo_303715_R1

-- Step mo-303715.R1.H2: hypothesis H2 of reduction mo-303715.R1
-- Credit: @ordinarybob

open OMA.S_mo_303715

namespace OMA.P_mo_303715_R1_H2

section HEqCalc

private lemma cast2_heq {α : Type*} {Cell : α → α → Type*} {f f' g g' : α}
    (hf : f = f') (hg : g = g') (a : Cell f g) : cast2 hf hg a ≍ a := by
  cases hf
  cases hg
  rfl

private lemma eq_cast2_of_heq {α : Type*} {Cell : α → α → Type*} {f f' g g' : α}
    (hf : f = f') (hg : g = g') {a : Cell f' g'} {b : Cell f g}
    (h : a ≍ b) : a = cast2 hf hg b := by
  cases hf
  cases hg
  exact eq_of_heq h

private lemma heq_id2 {C : Strict2Cat} {X Y : C.Obj} {f f' : C.Hom1 X Y}
    (hf : f = f') : C.id2 f ≍ C.id2 f' := by
  cases hf
  rfl

private lemma heq_vcomp {C : Strict2Cat} {X Y : C.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : C.Hom1 X Y}
    {b₁ : C.Cell2 g₁ h₁} {b₂ : C.Cell2 g₂ h₂}
    {a₁ : C.Cell2 f₁ g₁} {a₂ : C.Cell2 f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hb : b₁ ≍ b₂) (ha : a₁ ≍ a₂) :
    C.vcomp b₁ a₁ ≍ C.vcomp b₂ a₂ := by
  cases hf
  cases hg
  cases hh
  cases eq_of_heq hb
  cases eq_of_heq ha
  rfl

private lemma heq_hcomp {C : Strict2Cat} {X Y Z : C.Obj}
    {f₁ f₁' f₂ f₂' : C.Hom1 X Y} {g₁ g₁' g₂ g₂' : C.Hom1 Y Z}
    {b : C.Cell2 g₁ g₂} {b' : C.Cell2 g₁' g₂'}
    {a : C.Cell2 f₁ f₂} {a' : C.Cell2 f₁' f₂'}
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂')
    (hb : b ≍ b') (ha : a ≍ a') :
    C.hcomp b a ≍ C.hcomp b' a' := by
  cases hf₁
  cases hf₂
  cases hg₁
  cases hg₂
  cases eq_of_heq hb
  cases eq_of_heq ha
  rfl

private lemma heq_map2 {C : Strict2Cat} (T : Strict2Monad C) {X Y : C.Obj}
    {f f' g g' : C.Hom1 X Y} {a : C.Cell2 f g} {a' : C.Cell2 f' g'}
    (hf : f = f') (hg : g = g') (ha : a ≍ a') :
    T.map2 a ≍ T.map2 a' := by
  cases hf
  cases hg
  cases eq_of_heq ha
  rfl

private lemma hcomp_id1_left_heq {C : Strict2Cat} {X Y : C.Obj}
    {f g : C.Hom1 X Y} (a : C.Cell2 f g) :
    C.hcomp (C.id2 (C.id1 Y)) a ≍ a := by
  rw [C.hcomp_id1_left]
  exact cast2_heq _ _ a

private lemma hcomp_id1_right_heq {C : Strict2Cat} {X Y : C.Obj}
    {f g : C.Hom1 X Y} (a : C.Cell2 f g) :
    C.hcomp a (C.id2 (C.id1 X)) ≍ a := by
  rw [C.hcomp_id1_right]
  exact cast2_heq _ _ a

private lemma hcomp_assoc_heq {C : Strict2Cat} {W X Y Z : C.Obj}
    {f₁ f₂ : C.Hom1 W X} {g₁ g₂ : C.Hom1 X Y} {h₁ h₂ : C.Hom1 Y Z}
    (c : C.Cell2 h₁ h₂) (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.hcomp c (C.hcomp b a) ≍ C.hcomp (C.hcomp c b) a := by
  rw [C.hcomp_assoc]
  exact cast2_heq _ _ _

private lemma map2_hcomp_heq {C : Strict2Cat} (T : Strict2Monad C) {X Y Z : C.Obj}
    {f₁ f₂ : C.Hom1 X Y} {g₁ g₂ : C.Hom1 Y Z}
    (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    T.map2 (C.hcomp b a) ≍ C.hcomp (T.map2 b) (T.map2 a) := by
  rw [T.map2_hcomp]
  exact cast2_heq _ _ _

private lemma eta_nat2_heq {C : Strict2Cat} (T : Strict2Monad C) {X Y : C.Obj}
    {f g : C.Hom1 X Y} (a : C.Cell2 f g) :
    C.hcomp (T.map2 a) (C.id2 (T.eta X)) ≍ C.hcomp (C.id2 (T.eta Y)) a := by
  rw [T.eta_nat2]
  exact cast2_heq _ _ _

private lemma mu_nat2_heq {C : Strict2Cat} (T : Strict2Monad C) {X Y : C.Obj}
    {f g : C.Hom1 X Y} (a : C.Cell2 f g) :
    C.hcomp (T.map2 a) (C.id2 (T.mu X)) ≍ C.hcomp (C.id2 (T.mu Y)) (T.map2 (T.map2 a)) := by
  rw [T.mu_nat2]
  exact cast2_heq _ _ _

end HEqCalc

section CoreLemmas

variable {C : Strict2Cat} (T : Strict2Monad C) (A : C.Obj)

private lemma ext_endo_alg (s : C.Hom1 A (T.obj A)) :
    C.comp1 (C.comp1 (T.mu A) (T.map1 s)) (T.mu A) =
      C.comp1 (T.mu A) (T.map1 (C.comp1 (T.mu A) (T.map1 s))) := by
  calc
    C.comp1 (C.comp1 (T.mu A) (T.map1 s)) (T.mu A)
      = C.comp1 (T.mu A) (C.comp1 (T.map1 s) (T.mu A)) := (C.comp1_assoc _ _ _).symm
    _ = C.comp1 (T.mu A) (C.comp1 (T.mu (T.obj A)) (T.map1 (T.map1 s))) := by rw [T.mu_nat1]
    _ = C.comp1 (C.comp1 (T.mu A) (T.mu (T.obj A))) (T.map1 (T.map1 s)) := C.comp1_assoc _ _ _
    _ = C.comp1 (C.comp1 (T.mu A) (T.map1 (T.mu A))) (T.map1 (T.map1 s)) := by rw [T.mu_assoc]
    _ = C.comp1 (T.mu A) (C.comp1 (T.map1 (T.mu A)) (T.map1 (T.map1 s))) :=
        (C.comp1_assoc _ _ _).symm
    _ = C.comp1 (T.mu A) (T.map1 (C.comp1 (T.mu A) (T.map1 s))) := by rw [T.map1_comp]

private lemma ext_comp_eq (g f : C.Hom1 A (T.obj A)) :
    C.comp1 (C.comp1 (T.mu A) (T.map1 g)) (C.comp1 (T.mu A) (T.map1 f)) =
      C.comp1 (T.mu A) (T.map1 (klComp1 T g f)) := by
  calc
    C.comp1 (C.comp1 (T.mu A) (T.map1 g)) (C.comp1 (T.mu A) (T.map1 f))
      = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.map1 g) (T.mu A)) (T.map1 f)) := by
          simp only [C.comp1_assoc]
    _ = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.mu (T.obj A)) (T.map1 (T.map1 g))) (T.map1 f)) := by
          rw [T.mu_nat1]
    _ = C.comp1 (C.comp1 (T.mu A) (T.mu (T.obj A))) (C.comp1 (T.map1 (T.map1 g)) (T.map1 f)) := by
          simp only [C.comp1_assoc]
    _ = C.comp1 (C.comp1 (T.mu A) (T.map1 (T.mu A))) (C.comp1 (T.map1 (T.map1 g)) (T.map1 f)) := by
          rw [T.mu_assoc]
    _ = C.comp1 (T.mu A) (T.map1 (klComp1 T g f)) := by
          dsimp only [klComp1]
          simp only [T.map1_comp, C.comp1_assoc]

private lemma res_ext_1 (s : C.Hom1 A (T.obj A)) :
    C.comp1 (C.comp1 (T.mu A) (T.map1 s)) (T.eta A) = s := by
  rw [← C.comp1_assoc, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left]

private lemma ext_res_1 (M : C.Hom1 (T.obj A) (T.obj A))
    (hM : C.comp1 M (T.mu A) = C.comp1 (T.mu A) (T.map1 M)) :
    C.comp1 (T.mu A) (T.map1 (C.comp1 M (T.eta A))) = M := by
  rw [T.map1_comp, C.comp1_assoc, ← hM, ← C.comp1_assoc, T.mu_eta_right, C.comp1_id_right]

private lemma klComp1_res (F G : C.Hom1 (T.obj A) (T.obj A))
    (hF : C.comp1 F (T.mu A) = C.comp1 (T.mu A) (T.map1 F)) :
    klComp1 T (C.comp1 F (T.eta A)) (C.comp1 G (T.eta A)) = C.comp1 (C.comp1 F G) (T.eta A) := by
  calc
    klComp1 T (C.comp1 F (T.eta A)) (C.comp1 G (T.eta A))
      = C.comp1 (C.comp1 (C.comp1 (T.mu A) (T.map1 F)) (T.map1 (T.eta A)))
          (C.comp1 G (T.eta A)) := by
          dsimp only [klComp1]
          simp only [T.map1_comp, C.comp1_assoc]
    _ = C.comp1 (C.comp1 (C.comp1 F (T.mu A)) (T.map1 (T.eta A)))
          (C.comp1 G (T.eta A)) := by rw [← hF]
    _ = C.comp1 (C.comp1 F (C.comp1 (T.mu A) (T.map1 (T.eta A))))
          (C.comp1 G (T.eta A)) := by rw [← C.comp1_assoc F]
    _ = C.comp1 (C.comp1 F (C.id1 (T.obj A))) (C.comp1 G (T.eta A)) := by rw [T.mu_eta_right]
    _ = C.comp1 F (C.comp1 G (T.eta A)) := by rw [C.comp1_id_right]
    _ = C.comp1 (C.comp1 F G) (T.eta A) := C.comp1_assoc _ _ _

private lemma ext_hcomp {f₁ f₂ g₁ g₂ : C.Hom1 A (T.obj A)}
    (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 b)) (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T b a)) := by
  have h1 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 b)) (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 b) (C.hcomp (C.id2 (T.mu A)) (T.map2 a))) :=
    (hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 b) (C.hcomp (C.id2 (T.mu A)) (T.map2 a))).symm
  have h2 : C.hcomp (T.map2 b) (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) ≍
      C.hcomp (C.hcomp (T.map2 b) (C.id2 (T.mu A))) (T.map2 a) :=
    hcomp_assoc_heq (T.map2 b) (C.id2 (T.mu A)) (T.map2 a)
  have h3 : C.hcomp (C.hcomp (T.map2 b) (C.id2 (T.mu A))) (T.map2 a) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 b))) (T.map2 a) :=
    heq_hcomp rfl rfl (T.mu_nat1 g₁) (T.mu_nat1 g₂) (mu_nat2_heq T b) HEq.rfl
  have h4 : C.hcomp (C.hcomp (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 b))) (T.map2 a) ≍
      C.hcomp (C.id2 (T.mu (T.obj A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) :=
    (hcomp_assoc_heq (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 b)) (T.map2 a)).symm
  have h24 : C.hcomp (T.map2 b) (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) ≍
      C.hcomp (C.id2 (T.mu (T.obj A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) :=
    h2.trans (h3.trans h4)
  have h5 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 b) (C.hcomp (C.id2 (T.mu A)) (T.map2 a))) ≍
      C.hcomp (C.id2 (T.mu A))
        (C.hcomp (C.id2 (T.mu (T.obj A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))) :=
    heq_hcomp
      (by simp only [C.comp1_assoc, T.mu_nat1])
      (by simp only [C.comp1_assoc, T.mu_nat1])
      rfl rfl HEq.rfl h24
  have h6 : C.hcomp (C.id2 (T.mu A))
        (C.hcomp (C.id2 (T.mu (T.obj A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A))))
        (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A)))
      (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))
  have hmu_id : C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A))) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A))) := by
    rw [C.hcomp_id2, T.map2_id, C.hcomp_id2]
    exact heq_id2 (T.mu_assoc A)
  have h7 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A))))
        (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A))))
        (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) :=
    heq_hcomp rfl rfl (T.mu_assoc A) (T.mu_assoc A) hmu_id HEq.rfl
  have h8 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A))))
        (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) ≍
      C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 (C.id2 (T.mu A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))) :=
    (hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A)))
      (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))).symm
  have hT1 : C.hcomp (T.map2 (T.map2 b)) (T.map2 a) ≍ T.map2 (C.hcomp (T.map2 b) a) :=
    (map2_hcomp_heq T (T.map2 b) a).symm
  have hT2 : C.hcomp (T.map2 (C.id2 (T.mu A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a)) ≍
      C.hcomp (T.map2 (C.id2 (T.mu A))) (T.map2 (C.hcomp (T.map2 b) a)) :=
    heq_hcomp (T.map1_comp _ _).symm (T.map1_comp _ _).symm rfl rfl HEq.rfl hT1
  have hT3 : C.hcomp (T.map2 (C.id2 (T.mu A))) (T.map2 (C.hcomp (T.map2 b) a)) ≍
      T.map2 (klHcomp T b a) :=
    (map2_hcomp_heq T (C.id2 (T.mu A)) (C.hcomp (T.map2 b) a)).symm
  have h9 : C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 (C.id2 (T.mu A))) (C.hcomp (T.map2 (T.map2 b)) (T.map2 a))) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T b a)) :=
    heq_hcomp
      (by dsimp only [klComp1]; simp only [T.map1_comp])
      (by dsimp only [klComp1]; simp only [T.map1_comp])
      rfl rfl HEq.rfl (hT2.trans hT3)
  exact h1.trans (h5.trans (h6.trans (h7.trans (h8.trans h9))))

private lemma ext_alg {f₁ f₂ : C.Hom1 A (T.obj A)} (a : C.Cell2 f₁ f₂) :
    C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) (C.id2 (T.mu A)) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp (C.id2 (T.mu A)) (T.map2 a))) := by
  have h1 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) (C.id2 (T.mu A)) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 a) (C.id2 (T.mu A))) :=
    (hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 a) (C.id2 (T.mu A))).symm
  have h2 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 a) (C.id2 (T.mu A))) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 a))) :=
    heq_hcomp (T.mu_nat1 f₁) (T.mu_nat1 f₂) rfl rfl HEq.rfl (mu_nat2_heq T a)
  have h3 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 a))) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A)))) (T.map2 (T.map2 a)) :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A))) (T.map2 (T.map2 a))
  have hmu_id : C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A))) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A))) := by
    rw [C.hcomp_id2, T.map2_id, C.hcomp_id2]
    exact heq_id2 (T.mu_assoc A)
  have h4 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.mu (T.obj A)))) (T.map2 (T.map2 a)) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A)))) (T.map2 (T.map2 a)) :=
    heq_hcomp rfl rfl (T.mu_assoc A) (T.mu_assoc A) hmu_id HEq.rfl
  have h5 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A)))) (T.map2 (T.map2 a)) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 (C.id2 (T.mu A))) (T.map2 (T.map2 a))) :=
    (hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 (C.id2 (T.mu A))) (T.map2 (T.map2 a))).symm
  have h6 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 (C.id2 (T.mu A))) (T.map2 (T.map2 a))) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp (C.id2 (T.mu A)) (T.map2 a))) :=
    heq_hcomp (T.map1_comp _ _).symm (T.map1_comp _ _).symm rfl rfl HEq.rfl
      (map2_hcomp_heq T (C.id2 (T.mu A)) (T.map2 a)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

private lemma res_klHcomp {F₁ F₂ G₁ G₂ : C.Hom1 (T.obj A) (T.obj A)}
    (α : C.Cell2 F₁ F₂) (β : C.Cell2 G₁ G₂)
    (hF₁ : C.comp1 F₁ (T.mu A) = C.comp1 (T.mu A) (T.map1 F₁))
    (hF₂ : C.comp1 F₂ (T.mu A) = C.comp1 (T.mu A) (T.map1 F₂))
    (hα : C.hcomp α (C.id2 (T.mu A)) ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 α)) :
    klHcomp T (C.hcomp α (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))) ≍
      C.hcomp (C.hcomp α β) (C.id2 (T.eta A)) := by
  have h1 : klHcomp T (C.hcomp α (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))) ≍
      C.hcomp (C.id2 (T.mu A))
        (C.hcomp (C.hcomp (T.map2 α) (T.map2 (C.id2 (T.eta A)))) (C.hcomp β (C.id2 (T.eta A)))) :=
    heq_hcomp
      (by simp only [T.map1_comp])
      (by simp only [T.map1_comp])
      rfl rfl HEq.rfl
      (heq_hcomp rfl rfl (T.map1_comp _ _) (T.map1_comp _ _)
        (map2_hcomp_heq T α (C.id2 (T.eta A))) HEq.rfl)
  have h2 : C.hcomp (C.id2 (T.mu A))
        (C.hcomp (C.hcomp (T.map2 α) (T.map2 (C.id2 (T.eta A)))) (C.hcomp β (C.id2 (T.eta A)))) ≍
      C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 α) (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))) :=
    heq_hcomp (C.comp1_assoc _ _ _).symm (C.comp1_assoc _ _ _).symm rfl rfl HEq.rfl
      (hcomp_assoc_heq (T.map2 α) (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))).symm
  have h3 : C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 α) (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 α))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))) :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 α)
      (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))
  have h4 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 α))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))) ≍
      C.hcomp (C.hcomp α (C.id2 (T.mu A)))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))) :=
    heq_hcomp rfl rfl hF₁.symm hF₂.symm hα.symm HEq.rfl
  have h5 : C.hcomp (C.hcomp α (C.id2 (T.mu A)))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))) ≍
      C.hcomp α (C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))) :=
    (hcomp_assoc_heq α (C.id2 (T.mu A))
      (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))).symm
  have h6 : C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A)))) (C.hcomp β (C.id2 (T.eta A))) :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A)))
  have hmu_eta : C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A))) ≍
      C.id2 (C.id1 (T.obj A)) := by
    rw [T.map2_id, C.hcomp_id2]
    exact heq_id2 (T.mu_eta_right A)
  have h7 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A))))
        (C.hcomp β (C.id2 (T.eta A))) ≍
      C.hcomp (C.id2 (C.id1 (T.obj A))) (C.hcomp β (C.id2 (T.eta A))) :=
    heq_hcomp rfl rfl (T.mu_eta_right A) (T.mu_eta_right A) hmu_eta HEq.rfl
  have h8 : C.hcomp (C.id2 (C.id1 (T.obj A))) (C.hcomp β (C.id2 (T.eta A))) ≍
      C.hcomp β (C.id2 (T.eta A)) :=
    hcomp_id1_left_heq (C.hcomp β (C.id2 (T.eta A)))
  have h68 : C.hcomp α (C.hcomp (C.id2 (T.mu A))
        (C.hcomp (T.map2 (C.id2 (T.eta A))) (C.hcomp β (C.id2 (T.eta A))))) ≍
      C.hcomp α (C.hcomp β (C.id2 (T.eta A))) :=
    heq_hcomp
      (by rw [C.comp1_assoc, T.mu_eta_right, C.comp1_id_left])
      (by rw [C.comp1_assoc, T.mu_eta_right, C.comp1_id_left])
      rfl rfl HEq.rfl (h6.trans (h7.trans h8))
  have h9 : C.hcomp α (C.hcomp β (C.id2 (T.eta A))) ≍
      C.hcomp (C.hcomp α β) (C.id2 (T.eta A)) :=
    hcomp_assoc_heq α β (C.id2 (T.eta A))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h68.trans h9)))))

private lemma res_ext_2 {f₁ f₂ : C.Hom1 A (T.obj A)} (a : C.Cell2 f₁ f₂) :
    C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) (C.id2 (T.eta A)) ≍ a := by
  have h1 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 a)) (C.id2 (T.eta A)) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 a) (C.id2 (T.eta A))) :=
    (hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 a) (C.id2 (T.eta A))).symm
  have h2 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 a) (C.id2 (T.eta A))) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (C.id2 (T.eta (T.obj A))) a) :=
    heq_hcomp (T.eta_nat1 f₁) (T.eta_nat1 f₂) rfl rfl HEq.rfl (eta_nat2_heq T a)
  have h3 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (C.id2 (T.eta (T.obj A))) a) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.eta (T.obj A)))) a :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (C.id2 (T.eta (T.obj A))) a
  have hmu_eta : C.hcomp (C.id2 (T.mu A)) (C.id2 (T.eta (T.obj A))) ≍
      C.id2 (C.id1 (T.obj A)) := by
    rw [C.hcomp_id2]
    exact heq_id2 (T.mu_eta_left A)
  have h4 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (C.id2 (T.eta (T.obj A)))) a ≍
      C.hcomp (C.id2 (C.id1 (T.obj A))) a :=
    heq_hcomp rfl rfl (T.mu_eta_left A) (T.mu_eta_left A) hmu_eta HEq.rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (hcomp_id1_left_heq a))))

private lemma ext_res_2 {F₁ F₂ : C.Hom1 (T.obj A) (T.obj A)} (α : C.Cell2 F₁ F₂)
    (hF₁ : C.comp1 F₁ (T.mu A) = C.comp1 (T.mu A) (T.map1 F₁))
    (hF₂ : C.comp1 F₂ (T.mu A) = C.comp1 (T.mu A) (T.map1 F₂))
    (hα : C.hcomp α (C.id2 (T.mu A)) ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 α)) :
    C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp α (C.id2 (T.eta A)))) ≍ α := by
  have h1 : C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp α (C.id2 (T.eta A)))) ≍
      C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 α) (T.map2 (C.id2 (T.eta A)))) :=
    heq_hcomp (T.map1_comp _ _) (T.map1_comp _ _) rfl rfl HEq.rfl
      (map2_hcomp_heq T α (C.id2 (T.eta A)))
  have h2 : C.hcomp (C.id2 (T.mu A)) (C.hcomp (T.map2 α) (T.map2 (C.id2 (T.eta A)))) ≍
      C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 α)) (T.map2 (C.id2 (T.eta A))) :=
    hcomp_assoc_heq (C.id2 (T.mu A)) (T.map2 α) (T.map2 (C.id2 (T.eta A)))
  have h3 : C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 α)) (T.map2 (C.id2 (T.eta A))) ≍
      C.hcomp (C.hcomp α (C.id2 (T.mu A))) (T.map2 (C.id2 (T.eta A))) :=
    heq_hcomp rfl rfl hF₁.symm hF₂.symm hα.symm HEq.rfl
  have h4 : C.hcomp (C.hcomp α (C.id2 (T.mu A))) (T.map2 (C.id2 (T.eta A))) ≍
      C.hcomp α (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A)))) :=
    (hcomp_assoc_heq α (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A)))).symm
  have hmu_eta : C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A))) ≍
      C.id2 (C.id1 (T.obj A)) := by
    rw [T.map2_id, C.hcomp_id2]
    exact heq_id2 (T.mu_eta_right A)
  have h5 : C.hcomp α (C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 (T.eta A)))) ≍
      C.hcomp α (C.id2 (C.id1 (T.obj A))) :=
    heq_hcomp (T.mu_eta_right A) (T.mu_eta_right A) rfl rfl HEq.rfl hmu_eta
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (hcomp_id1_right_heq α)))))

private lemma id2_alg {F : C.Hom1 (T.obj A) (T.obj A)}
    (hF : C.comp1 F (T.mu A) = C.comp1 (T.mu A) (T.map1 F)) :
    C.hcomp (C.id2 F) (C.id2 (T.mu A)) ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 F)) := by
  rw [C.hcomp_id2, T.map2_id, C.hcomp_id2]
  exact heq_id2 hF

private def toEM (m : KleisliMonad T A) : EMFreeMonad T A :=
  let M : C.Hom1 (T.obj A) (T.obj A) := C.comp1 (T.mu A) (T.map1 m.endo)
  let iota : C.Cell2 (C.id1 (T.obj A)) M :=
    cast2 (T.mu_eta_right A) rfl (C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit))
  let theta : C.Cell2 (C.comp1 M M) M :=
    cast2 (ext_comp_eq T A m.endo m.endo).symm rfl
      (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
  have hiota : iota ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit) := cast2_heq _ _ _
  have htheta : theta ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult) := cast2_heq _ _ _
  have hidM : C.id2 M ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 m.endo)) := by
    rw [T.map2_id, C.hcomp_id2]
  have hkl_ul : klComp1 T (T.eta A) m.endo = m.endo := by
    rw [klComp1, C.comp1_assoc, T.mu_eta_right, C.comp1_id_left]
  have hkl_ur : klComp1 T m.endo (T.eta A) = m.endo := by
    rw [klComp1, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left]
  have hkl_ass : klComp1 T (klComp1 T m.endo m.endo) m.endo =
      klComp1 T m.endo (klComp1 T m.endo m.endo) := by
    calc klComp1 T (klComp1 T m.endo m.endo) m.endo
        = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.map1 (T.mu A))
            (C.comp1 (T.map1 (T.map1 m.endo)) (T.map1 m.endo))) m.endo) := by
            dsimp only [klComp1]; rw [T.map1_comp, T.map1_comp]
      _ = C.comp1 (C.comp1 (T.mu A) (T.map1 (T.mu A)))
            (C.comp1 (T.map1 (T.map1 m.endo)) (C.comp1 (T.map1 m.endo) m.endo)) := by
            simp only [C.comp1_assoc]
      _ = C.comp1 (C.comp1 (T.mu A) (T.mu (T.obj A)))
            (C.comp1 (T.map1 (T.map1 m.endo)) (C.comp1 (T.map1 m.endo) m.endo)) := by
            rw [← T.mu_assoc]
      _ = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.mu (T.obj A)) (T.map1 (T.map1 m.endo)))
            (C.comp1 (T.map1 m.endo) m.endo)) := by
            simp only [C.comp1_assoc]
      _ = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.map1 m.endo) (T.mu A))
            (C.comp1 (T.map1 m.endo) m.endo)) := by
            rw [← T.mu_nat1]
      _ = klComp1 T m.endo (klComp1 T m.endo m.endo) := by
            dsimp only [klComp1]; simp only [C.comp1_assoc]
  { monad :=
      { endo := M
        unit := iota
        mult := theta
        unit_left := by
          apply eq_cast2_of_heq
          have hstep1 : C.hcomp iota (C.id2 M) ≍
              C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T m.unit (C.id2 m.endo))) :=
            (heq_hcomp rfl rfl (T.mu_eta_right A).symm rfl hiota hidM).trans
              (ext_hcomp T A m.unit (C.id2 m.endo))
          have hstep2 : C.vcomp theta (C.hcomp iota (C.id2 M)) ≍
              C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T m.unit (C.id2 m.endo)))) :=
            heq_vcomp
              (by rw [C.comp1_id_left, hkl_ul])
              (ext_comp_eq T A m.endo m.endo)
              rfl htheta hstep1
          have hstep3 :
              C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T m.unit (C.id2 m.endo)))) =
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T m.unit (C.id2 m.endo)))) := by
            rw [C.interchange, C.vcomp_id_left, ← T.map2_vcomp]
          have hm_ul : C.vcomp m.mult (klHcomp T m.unit (C.id2 m.endo)) ≍ C.id2 m.endo := by
            rw [m.unit_left]
            exact cast2_heq _ _ _
          have hstep4 :
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T m.unit (C.id2 m.endo)))) ≍ C.id2 M := by
            have h : C.hcomp (C.id2 (T.mu A))
                  (T.map2 (C.vcomp m.mult (klHcomp T m.unit (C.id2 m.endo)))) ≍
                C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 m.endo)) :=
              heq_hcomp (congrArg T.map1 hkl_ul) rfl rfl rfl HEq.rfl
                (heq_map2 T hkl_ul rfl hm_ul)
            exact h.trans hidM.symm
          exact hstep2.trans (hstep3 ▸ hstep4)
        unit_right := by
          apply eq_cast2_of_heq
          have hstep1 : C.hcomp (C.id2 M) iota ≍
              C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.unit)) :=
            (heq_hcomp (T.mu_eta_right A).symm rfl rfl rfl hidM hiota).trans
              (ext_hcomp T A (C.id2 m.endo) m.unit)
          have hstep2 : C.vcomp theta (C.hcomp (C.id2 M) iota) ≍
              C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.unit))) :=
            heq_vcomp
              (by rw [C.comp1_id_right, hkl_ur])
              (ext_comp_eq T A m.endo m.endo)
              rfl htheta hstep1
          have hstep3 :
              C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.unit))) =
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.unit))) := by
            rw [C.interchange, C.vcomp_id_left, ← T.map2_vcomp]
          have hm_ur : C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.unit) ≍ C.id2 m.endo := by
            rw [m.unit_right]
            exact cast2_heq _ _ _
          have hstep4 :
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.unit))) ≍ C.id2 M := by
            have h : C.hcomp (C.id2 (T.mu A))
                  (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.unit))) ≍
                C.hcomp (C.id2 (T.mu A)) (T.map2 (C.id2 m.endo)) :=
              heq_hcomp (congrArg T.map1 hkl_ur) rfl rfl rfl HEq.rfl
                (heq_map2 T hkl_ur rfl hm_ur)
            exact h.trans hidM.symm
          exact hstep2.trans (hstep3 ▸ hstep4)
        assoc := by
          have h3_eq1 : C.comp1 (C.comp1 M M) M =
              C.comp1 (T.mu A) (T.map1 (klComp1 T (klComp1 T m.endo m.endo) m.endo)) := by
            rw [ext_comp_eq T A m.endo m.endo, ext_comp_eq T A (klComp1 T m.endo m.endo) m.endo]
          have h3_eq2 : C.comp1 M (C.comp1 M M) =
              C.comp1 (T.mu A) (T.map1 (klComp1 T m.endo (klComp1 T m.endo m.endo))) := by
            rw [ext_comp_eq T A m.endo m.endo, ext_comp_eq T A m.endo (klComp1 T m.endo m.endo)]
          have hlhs1 : C.hcomp theta (C.id2 M) ≍
              C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T m.mult (C.id2 m.endo))) :=
            (heq_hcomp rfl rfl (ext_comp_eq T A m.endo m.endo) rfl htheta hidM).trans
              (ext_hcomp T A m.mult (C.id2 m.endo))
          have hlhs2 : C.vcomp theta (C.hcomp theta (C.id2 M)) ≍
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T m.mult (C.id2 m.endo)))) := by
            have h := heq_vcomp h3_eq1 (ext_comp_eq T A m.endo m.endo) rfl htheta hlhs1
            have hi :
                C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                  (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T m.mult (C.id2 m.endo)))) =
                C.hcomp (C.id2 (T.mu A))
                  (T.map2 (C.vcomp m.mult (klHcomp T m.mult (C.id2 m.endo)))) := by
              rw [C.interchange, C.vcomp_id_left, ← T.map2_vcomp]
            exact hi ▸ h
          have hrhs1 : C.hcomp (C.id2 M) theta ≍
              C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.mult)) :=
            (heq_hcomp (ext_comp_eq T A m.endo m.endo) rfl rfl rfl hidM htheta).trans
              (ext_hcomp T A (C.id2 m.endo) m.mult)
          have hrhs1' : cast2 (C.comp1_assoc M M M) rfl (C.hcomp (C.id2 M) theta) ≍
              C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.mult)) :=
            (cast2_heq _ _ _).trans hrhs1
          have hrhs2 :
              C.vcomp theta (cast2 (C.comp1_assoc M M M) rfl (C.hcomp (C.id2 M) theta)) ≍
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.mult))) := by
            have h := heq_vcomp
              (by rw [← C.comp1_assoc, h3_eq2])
              (ext_comp_eq T A m.endo m.endo)
              rfl htheta hrhs1'
            have hi :
                C.vcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))
                  (C.hcomp (C.id2 (T.mu A)) (T.map2 (klHcomp T (C.id2 m.endo) m.mult))) =
                C.hcomp (C.id2 (T.mu A))
                  (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.mult))) := by
              rw [C.interchange, C.vcomp_id_left, ← T.map2_vcomp]
            exact hi ▸ h
          have hm_ass : C.vcomp m.mult (klHcomp T m.mult (C.id2 m.endo)) ≍
              C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.mult) := by
            rw [m.assoc]
            exact heq_vcomp hkl_ass rfl rfl HEq.rfl (cast2_heq _ _ _)
          have hmid :
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T m.mult (C.id2 m.endo)))) ≍
              C.hcomp (C.id2 (T.mu A))
                (T.map2 (C.vcomp m.mult (klHcomp T (C.id2 m.endo) m.mult))) :=
            heq_hcomp (congrArg T.map1 hkl_ass) rfl rfl rfl HEq.rfl
              (heq_map2 T hkl_ass rfl hm_ass)
          exact eq_of_heq (hlhs2.trans (hmid.trans hrhs2.symm)) }
    endo_alg := ext_endo_alg T A m.endo
    unit_alg := by
      apply eq_cast2_of_heq
      have h1 : C.hcomp iota (C.id2 (T.mu A)) ≍
          C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit)) (C.id2 (T.mu A)) :=
        heq_hcomp rfl rfl (T.mu_eta_right A).symm rfl hiota HEq.rfl
      have h2 := ext_alg T A m.unit
      have h3 : C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit))) ≍
          C.hcomp (C.id2 (T.mu A)) (T.map2 iota) :=
        heq_hcomp (congrArg T.map1 (T.mu_eta_right A)) rfl rfl rfl HEq.rfl
          (heq_map2 T (T.mu_eta_right A) rfl hiota.symm)
      exact h1.trans (h2.trans h3)
    mult_alg := by
      apply eq_cast2_of_heq
      have h1 : C.hcomp theta (C.id2 (T.mu A)) ≍
          C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult)) (C.id2 (T.mu A)) :=
        heq_hcomp rfl rfl (ext_comp_eq T A m.endo m.endo) rfl htheta HEq.rfl
      have h2 := ext_alg T A m.mult
      have h3 : C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult))) ≍
          C.hcomp (C.id2 (T.mu A)) (T.map2 theta) :=
        heq_hcomp (congrArg T.map1 (ext_comp_eq T A m.endo m.endo).symm) rfl rfl rfl HEq.rfl
          (heq_map2 T (ext_comp_eq T A m.endo m.endo).symm rfl htheta.symm)
      exact h1.trans (h2.trans h3) }

private def ofEM (n : EMFreeMonad T A) : KleisliMonad T A :=
  let s : C.Hom1 A (T.obj A) := C.comp1 n.monad.endo (T.eta A)
  let u : C.Cell2 (T.eta A) s :=
    cast2 (C.comp1_id_left (T.eta A)) rfl (C.hcomp n.monad.unit (C.id2 (T.eta A)))
  let hkl : klComp1 T s s = C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.eta A) :=
    klComp1_res T A n.monad.endo n.monad.endo n.endo_alg
  let μm : C.Cell2 (klComp1 T s s) s :=
    cast2 hkl.symm rfl (C.hcomp n.monad.mult (C.id2 (T.eta A)))
  have hu : u ≍ C.hcomp n.monad.unit (C.id2 (T.eta A)) := cast2_heq _ _ _
  have hμm : μm ≍ C.hcomp n.monad.mult (C.id2 (T.eta A)) := cast2_heq _ _ _
  have hids : C.id2 s ≍ C.hcomp (C.id2 n.monad.endo) (C.id2 (T.eta A)) := by
    rw [C.hcomp_id2]
  have hid1_alg : C.comp1 (C.id1 (T.obj A)) (T.mu A) =
      C.comp1 (T.mu A) (T.map1 (C.id1 (T.obj A))) := by
    rw [C.comp1_id_left, T.map1_id, C.comp1_id_right]
  have hMM_alg : C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.mu A) =
      C.comp1 (T.mu A) (T.map1 (C.comp1 n.monad.endo n.monad.endo)) := by
    rw [← C.comp1_assoc, n.endo_alg, C.comp1_assoc, n.endo_alg, ← C.comp1_assoc, ← T.map1_comp]
  have hu_alg : C.hcomp n.monad.unit (C.id2 (T.mu A)) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 n.monad.unit) := by
    rw [n.unit_alg]
    exact cast2_heq _ _ _
  have hm_alg : C.hcomp n.monad.mult (C.id2 (T.mu A)) ≍
      C.hcomp (C.id2 (T.mu A)) (T.map2 n.monad.mult) := by
    rw [n.mult_alg]
    exact cast2_heq _ _ _
  have hkl_ul : klComp1 T (T.eta A) s = s := by
    rw [klComp1, C.comp1_assoc, T.mu_eta_right, C.comp1_id_left]
  have hkl_ur : klComp1 T s (T.eta A) = s := by
    rw [klComp1, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left]
  { endo := s
    unit := u
    mult := μm
    unit_left := by
      apply eq_cast2_of_heq
      have h1 : klHcomp T u (C.id2 s) ≍
          klHcomp T (C.hcomp n.monad.unit (C.id2 (T.eta A)))
            (C.hcomp (C.id2 n.monad.endo) (C.id2 (T.eta A))) :=
        heq_hcomp
          (by rw [C.comp1_id_left])
          rfl rfl rfl HEq.rfl
          (heq_hcomp rfl rfl
            (congrArg T.map1 (C.comp1_id_left (T.eta A)).symm) rfl
            (heq_map2 T (C.comp1_id_left (T.eta A)).symm rfl hu) hids)
      have h2 := res_klHcomp T A n.monad.unit (C.id2 n.monad.endo) hid1_alg n.endo_alg hu_alg
      have h12 : klHcomp T u (C.id2 s) ≍
          C.hcomp (C.hcomp n.monad.unit (C.id2 n.monad.endo)) (C.id2 (T.eta A)) :=
        h1.trans h2
      have h3 : C.vcomp μm (klHcomp T u (C.id2 s)) ≍
          C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
            (C.hcomp (C.hcomp n.monad.unit (C.id2 n.monad.endo)) (C.id2 (T.eta A))) :=
        heq_vcomp
          (by rw [hkl_ul, C.comp1_id_left])
          hkl rfl hμm h12
      have h4 :
          C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
            (C.hcomp (C.hcomp n.monad.unit (C.id2 n.monad.endo)) (C.id2 (T.eta A))) =
          C.hcomp (C.vcomp n.monad.mult (C.hcomp n.monad.unit (C.id2 n.monad.endo)))
            (C.id2 (T.eta A)) := by
        rw [C.interchange, C.vcomp_id_left]
      have hn_ul : C.vcomp n.monad.mult (C.hcomp n.monad.unit (C.id2 n.monad.endo)) ≍
          C.id2 n.monad.endo := by
        rw [n.monad.unit_left]
        exact cast2_heq _ _ _
      have h5 :
          C.hcomp (C.vcomp n.monad.mult (C.hcomp n.monad.unit (C.id2 n.monad.endo)))
            (C.id2 (T.eta A)) ≍ C.id2 s :=
        (heq_hcomp rfl rfl (C.comp1_id_left n.monad.endo) rfl hn_ul HEq.rfl).trans hids.symm
      exact h3.trans (h4 ▸ h5)
    unit_right := by
      apply eq_cast2_of_heq
      have h1 : klHcomp T (C.id2 s) u ≍
          klHcomp T (C.hcomp (C.id2 n.monad.endo) (C.id2 (T.eta A)))
            (C.hcomp n.monad.unit (C.id2 (T.eta A))) :=
        heq_hcomp
          (by rw [C.comp1_id_left])
          rfl rfl rfl HEq.rfl
          (heq_hcomp (C.comp1_id_left (T.eta A)).symm rfl rfl rfl
            (heq_map2 T rfl rfl hids) hu)
      have h2 := res_klHcomp T A (C.id2 n.monad.endo) n.monad.unit
        n.endo_alg n.endo_alg (id2_alg T A n.endo_alg)
      have h12 : klHcomp T (C.id2 s) u ≍
          C.hcomp (C.hcomp (C.id2 n.monad.endo) n.monad.unit) (C.id2 (T.eta A)) :=
        h1.trans h2
      have h3 : C.vcomp μm (klHcomp T (C.id2 s) u) ≍
          C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
            (C.hcomp (C.hcomp (C.id2 n.monad.endo) n.monad.unit) (C.id2 (T.eta A))) :=
        heq_vcomp
          (by rw [hkl_ur, C.comp1_id_right])
          hkl rfl hμm h12
      have h4 :
          C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
            (C.hcomp (C.hcomp (C.id2 n.monad.endo) n.monad.unit) (C.id2 (T.eta A))) =
          C.hcomp (C.vcomp n.monad.mult (C.hcomp (C.id2 n.monad.endo) n.monad.unit))
            (C.id2 (T.eta A)) := by
        rw [C.interchange, C.vcomp_id_left]
      have hn_ur : C.vcomp n.monad.mult (C.hcomp (C.id2 n.monad.endo) n.monad.unit) ≍
          C.id2 n.monad.endo := by
        rw [n.monad.unit_right]
        exact cast2_heq _ _ _
      have h5 :
          C.hcomp (C.vcomp n.monad.mult (C.hcomp (C.id2 n.monad.endo) n.monad.unit))
            (C.id2 (T.eta A)) ≍ C.id2 s :=
        (heq_hcomp rfl rfl (C.comp1_id_right n.monad.endo) rfl hn_ur HEq.rfl).trans hids.symm
      exact h3.trans (h4 ▸ h5)
    assoc := by
      have hkl3_l : klComp1 T (klComp1 T s s) s =
          C.comp1 (C.comp1 (C.comp1 n.monad.endo n.monad.endo) n.monad.endo) (T.eta A) := by
        rw [hkl, klComp1_res T A (C.comp1 n.monad.endo n.monad.endo) n.monad.endo hMM_alg]
      have hkl3_r : klComp1 T s (klComp1 T s s) =
          C.comp1 (C.comp1 n.monad.endo (C.comp1 n.monad.endo n.monad.endo)) (T.eta A) := by
        rw [hkl, klComp1_res T A n.monad.endo (C.comp1 n.monad.endo n.monad.endo) n.endo_alg]
      have hl1 : klHcomp T μm (C.id2 s) ≍
          klHcomp T (C.hcomp n.monad.mult (C.id2 (T.eta A)))
            (C.hcomp (C.id2 n.monad.endo) (C.id2 (T.eta A))) :=
        heq_hcomp
          (by rw [hkl])
          rfl rfl rfl HEq.rfl
          (heq_hcomp rfl rfl (congrArg T.map1 hkl) rfl (heq_map2 T hkl rfl hμm) hids)
      have hl2 := res_klHcomp T A n.monad.mult (C.id2 n.monad.endo) hMM_alg n.endo_alg hm_alg
      have hl12 : klHcomp T μm (C.id2 s) ≍
          C.hcomp (C.hcomp n.monad.mult (C.id2 n.monad.endo)) (C.id2 (T.eta A)) :=
        hl1.trans hl2
      have hl3 : C.vcomp μm (klHcomp T μm (C.id2 s)) ≍
          C.hcomp (C.vcomp n.monad.mult (C.hcomp n.monad.mult (C.id2 n.monad.endo)))
            (C.id2 (T.eta A)) := by
        have h := heq_vcomp hkl3_l hkl rfl hμm hl12
        have hi :
            C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
              (C.hcomp (C.hcomp n.monad.mult (C.id2 n.monad.endo)) (C.id2 (T.eta A))) =
            C.hcomp (C.vcomp n.monad.mult (C.hcomp n.monad.mult (C.id2 n.monad.endo)))
              (C.id2 (T.eta A)) := by
          rw [C.interchange, C.vcomp_id_left]
        exact hi ▸ h
      have hr1 : klHcomp T (C.id2 s) μm ≍
          klHcomp T (C.hcomp (C.id2 n.monad.endo) (C.id2 (T.eta A)))
            (C.hcomp n.monad.mult (C.id2 (T.eta A))) :=
        heq_hcomp
          (by rw [hkl])
          rfl rfl rfl HEq.rfl
          (heq_hcomp hkl rfl rfl rfl (heq_map2 T rfl rfl hids) hμm)
      have hr2 := res_klHcomp T A (C.id2 n.monad.endo) n.monad.mult
        n.endo_alg n.endo_alg (id2_alg T A n.endo_alg)
      have hr12 : klHcomp T (C.id2 s) μm ≍
          C.hcomp (C.hcomp (C.id2 n.monad.endo) n.monad.mult) (C.id2 (T.eta A)) :=
        hr1.trans hr2
      have hr3 :
          C.vcomp μm (cast2 (by rw [hkl3_l, hkl3_r, C.comp1_assoc] :
              klComp1 T (klComp1 T s s) s = klComp1 T s (klComp1 T s s)).symm rfl
            (klHcomp T (C.id2 s) μm)) ≍
          C.hcomp (C.vcomp n.monad.mult (cast2 (C.comp1_assoc n.monad.endo n.monad.endo n.monad.endo) rfl
              (C.hcomp (C.id2 n.monad.endo) n.monad.mult))) (C.id2 (T.eta A)) := by
        have hcast :
            cast2 (by rw [hkl3_l, hkl3_r, C.comp1_assoc] :
              klComp1 T (klComp1 T s s) s = klComp1 T s (klComp1 T s s)).symm rfl
              (klHcomp T (C.id2 s) μm) ≍
            C.hcomp (cast2 (C.comp1_assoc n.monad.endo n.monad.endo n.monad.endo) rfl
              (C.hcomp (C.id2 n.monad.endo) n.monad.mult)) (C.id2 (T.eta A)) :=
          (cast2_heq _ _ _).trans (hr12.trans
            (heq_hcomp rfl rfl (C.comp1_assoc _ _ _) rfl (cast2_heq _ _ _).symm HEq.rfl))
        have h := heq_vcomp hkl3_l hkl rfl hμm hcast
        have hi :
            C.vcomp (C.hcomp n.monad.mult (C.id2 (T.eta A)))
              (C.hcomp (cast2 (C.comp1_assoc n.monad.endo n.monad.endo n.monad.endo) rfl
                (C.hcomp (C.id2 n.monad.endo) n.monad.mult)) (C.id2 (T.eta A))) =
            C.hcomp (C.vcomp n.monad.mult
              (cast2 (C.comp1_assoc n.monad.endo n.monad.endo n.monad.endo) rfl
                (C.hcomp (C.id2 n.monad.endo) n.monad.mult))) (C.id2 (T.eta A)) := by
          rw [C.interchange, C.vcomp_id_left]
        exact hi ▸ h
      have hmid :
          C.hcomp (C.vcomp n.monad.mult (C.hcomp n.monad.mult (C.id2 n.monad.endo)))
            (C.id2 (T.eta A)) =
          C.hcomp (C.vcomp n.monad.mult
            (cast2 (C.comp1_assoc n.monad.endo n.monad.endo n.monad.endo) rfl
              (C.hcomp (C.id2 n.monad.endo) n.monad.mult))) (C.id2 (T.eta A)) := by
        rw [n.monad.assoc]
      exact eq_of_heq (hl3.trans ((hmid ▸ hr3.symm))) }

private lemma kleisliMonad_ext {m₁ m₂ : KleisliMonad T A}
    (he : m₁.endo = m₂.endo) (hu : m₁.unit ≍ m₂.unit) (hm : m₁.mult ≍ m₂.mult) :
    m₁ = m₂ := by
  cases m₁
  cases m₂
  simp only at he hu hm
  cases he
  cases eq_of_heq hu
  cases eq_of_heq hm
  rfl

private lemma monadIn_ext {X : C.Obj} {m₁ m₂ : MonadIn C X}
    (he : m₁.endo = m₂.endo) (hu : m₁.unit ≍ m₂.unit) (hm : m₁.mult ≍ m₂.mult) :
    m₁ = m₂ := by
  cases m₁
  cases m₂
  simp only at he hu hm
  cases he
  cases eq_of_heq hu
  cases eq_of_heq hm
  rfl

private lemma emFreeMonad_ext {n₁ n₂ : EMFreeMonad T A}
    (h : n₁.monad = n₂.monad) : n₁ = n₂ := by
  cases n₁
  cases n₂
  simp only at h
  cases h
  rfl

private lemma toEM_unit_heq (m : KleisliMonad T A) :
    (toEM T A m).monad.unit ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit) := by
  dsimp only [toEM]
  exact cast2_heq _ _ _

private lemma toEM_mult_heq (m : KleisliMonad T A) :
    (toEM T A m).monad.mult ≍ C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult) := by
  dsimp only [toEM]
  exact cast2_heq _ _ _

private lemma ofEM_unit_heq (n : EMFreeMonad T A) :
    (ofEM T A n).unit ≍ C.hcomp n.monad.unit (C.id2 (T.eta A)) := by
  dsimp only [ofEM]
  exact cast2_heq _ _ _

private lemma ofEM_mult_heq (n : EMFreeMonad T A) :
    (ofEM T A n).mult ≍ C.hcomp n.monad.mult (C.id2 (T.eta A)) := by
  dsimp only [ofEM]
  exact cast2_heq _ _ _

private lemma left_inv (m : KleisliMonad T A) : ofEM T A (toEM T A m) = m := by
  apply kleisliMonad_ext
  · exact res_ext_1 T A m.endo
  · have h1 := ofEM_unit_heq T A (toEM T A m)
    have h2 : C.hcomp (toEM T A m).monad.unit (C.id2 (T.eta A)) ≍
        C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.unit)) (C.id2 (T.eta A)) :=
      heq_hcomp rfl rfl (T.mu_eta_right A).symm rfl (toEM_unit_heq T A m) HEq.rfl
    exact h1.trans (h2.trans (res_ext_2 T A m.unit))
  · have h1 := ofEM_mult_heq T A (toEM T A m)
    have h2 : C.hcomp (toEM T A m).monad.mult (C.id2 (T.eta A)) ≍
        C.hcomp (C.hcomp (C.id2 (T.mu A)) (T.map2 m.mult)) (C.id2 (T.eta A)) :=
      heq_hcomp rfl rfl (ext_comp_eq T A m.endo m.endo) rfl (toEM_mult_heq T A m) HEq.rfl
    exact h1.trans (h2.trans (res_ext_2 T A m.mult))

private lemma right_inv (n : EMFreeMonad T A) : toEM T A (ofEM T A n) = n := by
  apply emFreeMonad_ext
  apply monadIn_ext
  · exact ext_res_1 T A n.monad.endo n.endo_alg
  · have hid1_alg : C.comp1 (C.id1 (T.obj A)) (T.mu A) =
        C.comp1 (T.mu A) (T.map1 (C.id1 (T.obj A))) := by
      rw [C.comp1_id_left, T.map1_id, C.comp1_id_right]
    have hu_alg : C.hcomp n.monad.unit (C.id2 (T.mu A)) ≍
        C.hcomp (C.id2 (T.mu A)) (T.map2 n.monad.unit) := by
      rw [n.unit_alg]
      exact cast2_heq _ _ _
    have h1 := toEM_unit_heq T A (ofEM T A n)
    have h2 : C.hcomp (C.id2 (T.mu A)) (T.map2 (ofEM T A n).unit) ≍
        C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp n.monad.unit (C.id2 (T.eta A)))) :=
      heq_hcomp (congrArg T.map1 (C.comp1_id_left (T.eta A)).symm) rfl rfl rfl HEq.rfl
        (heq_map2 T (C.comp1_id_left (T.eta A)).symm rfl (ofEM_unit_heq T A n))
    exact h1.trans (h2.trans (ext_res_2 T A n.monad.unit hid1_alg n.endo_alg hu_alg))
  · have hMM_alg : C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.mu A) =
        C.comp1 (T.mu A) (T.map1 (C.comp1 n.monad.endo n.monad.endo)) := by
      rw [← C.comp1_assoc, n.endo_alg, C.comp1_assoc, n.endo_alg, ← C.comp1_assoc, ← T.map1_comp]
    have hm_alg : C.hcomp n.monad.mult (C.id2 (T.mu A)) ≍
        C.hcomp (C.id2 (T.mu A)) (T.map2 n.monad.mult) := by
      rw [n.mult_alg]
      exact cast2_heq _ _ _
    have hkl : klComp1 T (C.comp1 n.monad.endo (T.eta A)) (C.comp1 n.monad.endo (T.eta A)) =
        C.comp1 (C.comp1 n.monad.endo n.monad.endo) (T.eta A) :=
      klComp1_res T A n.monad.endo n.monad.endo n.endo_alg
    have h1 := toEM_mult_heq T A (ofEM T A n)
    have h2 : C.hcomp (C.id2 (T.mu A)) (T.map2 (ofEM T A n).mult) ≍
        C.hcomp (C.id2 (T.mu A)) (T.map2 (C.hcomp n.monad.mult (C.id2 (T.eta A)))) :=
      heq_hcomp (congrArg T.map1 hkl) rfl rfl rfl HEq.rfl
        (heq_map2 T hkl rfl (ofEM_mult_heq T A n))
    exact h1.trans (h2.trans (ext_res_2 T A n.monad.mult hMM_alg n.endo_alg hm_alg))

end CoreLemmas

end OMA.P_mo_303715_R1_H2

theorem OMA.solution : OMA.R_mo_303715_R1.H2 := by
  intro C T A
  refine ⟨⟨OMA.P_mo_303715_R1_H2.toEM T A,
    OMA.P_mo_303715_R1_H2.ofEM T A,
    OMA.P_mo_303715_R1_H2.left_inv T A,
    OMA.P_mo_303715_R1_H2.right_inv T A⟩, ?_, ?_⟩
  · intro m
    rfl
  · intro n
    rfl
