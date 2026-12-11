import OMAStatements.S_mo_448131

namespace OMA.P_mo_448131

open OMA.S_mo_448131

/-!
# Proof of Weak Filtered Colimits in the Effective Topos (mo-448131)
-/

section Combinators

private lemma app_idComb (P : PCA) (x : P.A) : P.app (idComb P) x = some x :=
  P.app_s2 P.k P.k x (P.k1 x) (P.k1 x) x (P.app_k x) (P.app_k x) (P.app_k1 x (P.k1 x))

private def trueComb (P : PCA) : P.A := P.k

private def falseComb (P : PCA) : P.A := P.k1 (idComb P)

private def fstComb (P : PCA) : P.A := P.s2 (idComb P) (P.k1 (trueComb P))

private def sndComb (P : PCA) : P.A := P.s2 (idComb P) (P.k1 (falseComb P))

private def compComb (P : PCA) (g f : P.A) : P.A := P.s2 (P.k1 g) f

private lemma app_pairComb (P : PCA) (a b f x y : P.A)
    (h1 : P.app f a = some x) (h2 : P.app x b = some y) :
    P.app (pairComb P a b) f = some y := by
  have hfa : P.app (P.s2 (idComb P) (P.k1 a)) f = some x :=
    P.app_s2 (idComb P) (P.k1 a) f f a x (app_idComb P f) (P.app_k1 a f) h1
  exact P.app_s2 (P.s2 (idComb P) (P.k1 a)) (P.k1 b) f x b y hfa (P.app_k1 b f) h2

private lemma app_fstComb (P : PCA) (a b : P.A) :
    P.app (fstComb P) (pairComb P a b) = some a := by
  have h1 : P.app (pairComb P a b) (trueComb P) = some a :=
    app_pairComb P a b (trueComb P) (P.k1 a) a (P.app_k a) (P.app_k1 a b)
  exact P.app_s2 (idComb P) (P.k1 (trueComb P)) (pairComb P a b)
    (pairComb P a b) (trueComb P) a (app_idComb P _) (P.app_k1 _ _) h1

private lemma app_sndComb (P : PCA) (a b : P.A) :
    P.app (sndComb P) (pairComb P a b) = some b := by
  have h1 : P.app (pairComb P a b) (falseComb P) = some b :=
    app_pairComb P a b (falseComb P) (idComb P) b (P.app_k1 (idComb P) a) (app_idComb P b)
  exact P.app_s2 (idComb P) (P.k1 (falseComb P)) (pairComb P a b)
    (pairComb P a b) (falseComb P) b (app_idComb P _) (P.app_k1 _ _) h1

private lemma app_compComb (P : PCA) (g f x y z : P.A)
    (hf : P.app f x = some y) (hg : P.app g y = some z) :
    P.app (compComb P g f) x = some z :=
  P.app_s2 (P.k1 g) f x g y z (P.app_k1 g x) hf hg

private inductive CTerm1 (A : Type) where
  | var : CTerm1 A
  | const : A → CTerm1 A
  | app : CTerm1 A → CTerm1 A → CTerm1 A

private def eval1 (P : PCA) (x : P.A) : CTerm1 P.A → Option P.A
  | .var => some x
  | .const a => some a
  | .app f g =>
    match eval1 P x f, eval1 P x g with
    | some a, some b => P.app a b
    | _, _ => none

private def abs1 (P : PCA) : CTerm1 P.A → P.A
  | .var => idComb P
  | .const a => P.k1 a
  | .app f g => P.s2 (abs1 P f) (abs1 P g)

private lemma app_abs1 (P : PCA) (t : CTerm1 P.A) (x y : P.A)
    (h : eval1 P x t = some y) : P.app (abs1 P t) x = some y := by
  induction t generalizing y with
  | var =>
    simp [eval1] at h
    subst h
    exact app_idComb P x
  | const a =>
    simp [eval1] at h
    subst h
    exact P.app_k1 a x
  | app f g ihf ihg =>
    simp only [eval1] at h
    cases hf : eval1 P x f with
    | none => simp [hf] at h
    | some a =>
      cases hg : eval1 P x g with
      | none => simp [hf, hg] at h
      | some b =>
        simp [hf, hg] at h
        exact P.app_s2 (abs1 P f) (abs1 P g) x a b y (ihf a hf) (ihg b hg) h

private def pairT1 (P : PCA) (t1 t2 : CTerm1 P.A) : CTerm1 P.A :=
  .app (.app (.const P.s) (.app (.app (.const P.s) (.const (idComb P))) (.app (.const P.k) t1)))
    (.app (.const P.k) t2)

private lemma eval1_pairT1 (P : PCA) (x a b : P.A) (t1 t2 : CTerm1 P.A)
    (h1 : eval1 P x t1 = some a) (h2 : eval1 P x t2 = some b) :
    eval1 P x (pairT1 P t1 t2) = some (pairComb P a b) := by
  simp [pairT1, eval1, h1, h2, P.app_k, P.app_s, P.app_s1, pairComb]

private inductive CTerm2 (A : Type) where
  | var0 : CTerm2 A
  | var1 : CTerm2 A
  | const : A → CTerm2 A
  | app : CTerm2 A → CTerm2 A → CTerm2 A

private def eval2 (P : PCA) (x y : P.A) : CTerm2 P.A → Option P.A
  | .var0 => some x
  | .var1 => some y
  | .const a => some a
  | .app f g =>
    match eval2 P x y f, eval2 P x y g with
    | some a, some b => P.app a b
    | _, _ => none

private def abs2Step (P : PCA) : CTerm2 P.A → CTerm1 P.A
  | .var0 => .app (.const P.k) .var
  | .var1 => .const (idComb P)
  | .const a => .const (P.k1 a)
  | .app f g => .app (.app (.const P.s) (abs2Step P f)) (abs2Step P g)

private def abs2 (P : PCA) (t : CTerm2 P.A) : P.A :=
  abs1 P (abs2Step P t)

private lemma eval1_abs2Step (P : PCA) (t : CTerm2 P.A) (x : P.A) :
    ∃ fx, eval1 P x (abs2Step P t) = some fx ∧
      ∀ y z, eval2 P x y t = some z → P.app fx y = some z := by
  induction t with
  | var0 =>
    refine ⟨P.k1 x, ?_, fun y z hz => ?_⟩
    · simp [abs2Step, eval1, P.app_k]
    · simp [eval2] at hz; subst hz; exact P.app_k1 x y
  | var1 =>
    refine ⟨idComb P, rfl, fun y z hz => ?_⟩
    simp [eval2] at hz; subst hz; exact app_idComb P y
  | const a =>
    refine ⟨P.k1 a, rfl, fun y z hz => ?_⟩
    simp [eval2] at hz; subst hz; exact P.app_k1 a y
  | app f g ihf ihg =>
    rcases ihf with ⟨fx, hfx, hfx_app⟩
    rcases ihg with ⟨gx, hgx, hgx_app⟩
    refine ⟨P.s2 fx gx, ?_, fun y z hz => ?_⟩
    · simp [abs2Step, eval1, hfx, hgx, P.app_s, P.app_s1]
    · simp only [eval2] at hz
      cases hf : eval2 P x y f with
      | none => simp [hf] at hz
      | some a =>
        cases hg : eval2 P x y g with
        | none => simp [hf, hg] at hz
        | some b =>
          simp [hf, hg] at hz
          exact P.app_s2 fx gx y a b z (hfx_app y a hf) (hgx_app y b hg) hz

private lemma app_abs2 (P : PCA) (t : CTerm2 P.A) (x y z : P.A)
    (h : eval2 P x y t = some z) :
    ∃ fx, P.app (abs2 P t) x = some fx ∧ P.app fx y = some z := by
  rcases eval1_abs2Step P t x with ⟨fx, hfx, hfx_app⟩
  exact ⟨fx, app_abs1 P (abs2Step P t) x fx hfx, hfx_app y z h⟩

private inductive CTerm3 (A : Type) where
  | var0 : CTerm3 A
  | var1 : CTerm3 A
  | var2 : CTerm3 A
  | const : A → CTerm3 A
  | app : CTerm3 A → CTerm3 A → CTerm3 A

private def eval3 (P : PCA) (x y w : P.A) : CTerm3 P.A → Option P.A
  | .var0 => some x
  | .var1 => some y
  | .var2 => some w
  | .const a => some a
  | .app f g =>
    match eval3 P x y w f, eval3 P x y w g with
    | some a, some b => P.app a b
    | _, _ => none

private def abs3Step (P : PCA) : CTerm3 P.A → CTerm2 P.A
  | .var0 => .app (.const P.k) .var0
  | .var1 => .app (.const P.k) .var1
  | .var2 => .const (idComb P)
  | .const a => .const (P.k1 a)
  | .app f g => .app (.app (.const P.s) (abs3Step P f)) (abs3Step P g)

private def abs3 (P : PCA) (t : CTerm3 P.A) : P.A :=
  abs2 P (abs3Step P t)

private lemma eval2_abs3Step (P : PCA) (t : CTerm3 P.A) (x y : P.A) :
    ∃ fxy, eval2 P x y (abs3Step P t) = some fxy ∧
      ∀ w z, eval3 P x y w t = some z → P.app fxy w = some z := by
  induction t with
  | var0 =>
    refine ⟨P.k1 x, ?_, fun w z hz => ?_⟩
    · simp [abs3Step, eval2, P.app_k]
    · simp [eval3] at hz; subst hz; exact P.app_k1 x w
  | var1 =>
    refine ⟨P.k1 y, ?_, fun w z hz => ?_⟩
    · simp [abs3Step, eval2, P.app_k]
    · simp [eval3] at hz; subst hz; exact P.app_k1 y w
  | var2 =>
    refine ⟨idComb P, rfl, fun w z hz => ?_⟩
    simp [eval3] at hz; subst hz; exact app_idComb P w
  | const a =>
    refine ⟨P.k1 a, rfl, fun w z hz => ?_⟩
    simp [eval3] at hz; subst hz; exact P.app_k1 a w
  | app f g ihf ihg =>
    rcases ihf with ⟨fxy, hfxy, hfxy_app⟩
    rcases ihg with ⟨gxy, hgxy, hgxy_app⟩
    refine ⟨P.s2 fxy gxy, ?_, fun w z hz => ?_⟩
    · simp [abs3Step, eval2, hfxy, hgxy, P.app_s, P.app_s1]
    · simp only [eval3] at hz
      cases hf : eval3 P x y w f with
      | none => simp [hf] at hz
      | some a =>
        cases hg : eval3 P x y w g with
        | none => simp [hf, hg] at hz
        | some b =>
          simp [hf, hg] at hz
          exact P.app_s2 fxy gxy w a b z (hfxy_app w a hf) (hgxy_app w b hg) hz

private lemma app_abs3 (P : PCA) (t : CTerm3 P.A) (x y w z : P.A)
    (h : eval3 P x y w t = some z) :
    ∃ fx fxy, P.app (abs3 P t) x = some fx ∧ P.app fx y = some fxy ∧ P.app fxy w = some z := by
  rcases eval2_abs3Step P t x y with ⟨fxy, hfxy, hfxy_app⟩
  rcases app_abs2 P (abs3Step P t) x y fxy hfxy with ⟨fx, hfx, hfx_y⟩
  exact ⟨fx, fxy, hfx, hfx_y, hfxy_app w z h⟩

private def pairT3 (P : PCA) (t1 t2 : CTerm3 P.A) : CTerm3 P.A :=
  .app (.app (.const P.s) (.app (.app (.const P.s) (.const (idComb P))) (.app (.const P.k) t1)))
    (.app (.const P.k) t2)

private lemma eval3_pairT3 (P : PCA) (x y w a b : P.A) (t1 t2 : CTerm3 P.A)
    (h1 : eval3 P x y w t1 = some a) (h2 : eval3 P x y w t2 = some b) :
    eval3 P x y w (pairT3 P t1 t2) = some (pairComb P a b) := by
  simp [pairT3, eval3, h1, h2, P.app_k, P.app_s, P.app_s1, pairComb]

end Combinators

section EffCategory

private lemma effRelEq_refl (P : PCA) {α β : Type} (R : α → β → Set P.A) :
    EffRelEq P R R :=
  ⟨⟨idComb P, fun _ _ a ha => ⟨a, app_idComb P a, ha⟩⟩,
   ⟨idComb P, fun _ _ a ha => ⟨a, app_idComb P a, ha⟩⟩⟩

private lemma effRelEq_symm {P : PCA} {α β : Type} {R S : α → β → Set P.A}
    (h : EffRelEq P R S) : EffRelEq P S R :=
  ⟨h.2, h.1⟩

private lemma effRelEq_trans {P : PCA} {α β : Type} {R S T : α → β → Set P.A}
    (h1 : EffRelEq P R S) (h2 : EffRelEq P S T) : EffRelEq P R T := by
  rcases h1 with ⟨⟨r1, hr1⟩, ⟨s1, hs1⟩⟩
  rcases h2 with ⟨⟨r2, hr2⟩, ⟨s2, hs2⟩⟩
  refine ⟨⟨compComb P r2 r1, fun x y a ha => ?_⟩, ⟨compComb P s1 s2, fun x y a ha => ?_⟩⟩
  · rcases hr1 x y a ha with ⟨b, hb1, hb2⟩
    rcases hr2 x y b hb2 with ⟨c, hc1, hc2⟩
    exact ⟨c, app_compComb P r2 r1 a b c hb1 hc1, hc2⟩
  · rcases hs2 x y a ha with ⟨b, hb1, hb2⟩
    rcases hs1 x y b hb2 with ⟨c, hc1, hc2⟩
    exact ⟨c, app_compComb P s1 s2 a b c hb1 hc1, hc2⟩

private lemma effCompRel_congr {P : PCA} {α β γ : Type}
    {F F' : α → β → Set P.A} {G G' : β → γ → Set P.A}
    (hF : EffRelEq P F F') (hG : EffRelEq P G G') :
    EffRelEq P (effCompRel P F G) (effCompRel P F' G') := by
  have dir : ∀ (A A' : α → β → Set P.A) (B B' : β → γ → Set P.A),
      (∃ r, ∀ x y a, a ∈ A x y → ∃ b, P.app r a = some b ∧ b ∈ A' x y) →
      (∃ r, ∀ y z a, a ∈ B y z → ∃ b, P.app r a = some b ∧ b ∈ B' y z) →
      ∃ r, ∀ x z p, p ∈ effCompRel P A B x z → ∃ q, P.app r p = some q ∧ q ∈ effCompRel P A' B' x z := by
    rintro A A' B B' ⟨rA, hrA⟩ ⟨rB, hrB⟩
    let t : CTerm1 P.A := pairT1 P (.app (.const rA) (.app (.const (fstComb P)) .var))
      (.app (.const rB) (.app (.const (sndComb P)) .var))
    refine ⟨abs1 P t, fun x z p hp => ?_⟩
    rcases hp with ⟨y, a, b, ha, hb, rfl⟩
    rcases hrA x y a ha with ⟨a', ha'1, ha'2⟩
    rcases hrB y z b hb with ⟨b', hb'1, hb'2⟩
    refine ⟨pairComb P a' b', app_abs1 P t (pairComb P a b) (pairComb P a' b') ?_, y, a', b', ha'2, hb'2, rfl⟩
    exact eval1_pairT1 P (pairComb P a b) a' b' _ _
      (by simp [eval1, app_fstComb, ha'1]) (by simp [eval1, app_sndComb, hb'1])
  exact ⟨dir F F' G G' hF.1 hG.1, dir F' F G' G hF.2 hG.2⟩

private lemma effCompRel_assoc (P : PCA) {α β γ δ : Type}
    (F : α → β → Set P.A) (G : β → γ → Set P.A) (H : γ → δ → Set P.A) :
    EffRelEq P (effCompRel P (effCompRel P F G) H) (effCompRel P F (effCompRel P G H)) := by
  let tLR : CTerm1 P.A := pairT1 P
    (.app (.const (fstComb P)) (.app (.const (fstComb P)) .var))
    (pairT1 P (.app (.const (sndComb P)) (.app (.const (fstComb P)) .var))
      (.app (.const (sndComb P)) .var))
  let tRL : CTerm1 P.A := pairT1 P
    (pairT1 P (.app (.const (fstComb P)) .var)
      (.app (.const (fstComb P)) (.app (.const (sndComb P)) .var)))
    (.app (.const (sndComb P)) (.app (.const (sndComb P)) .var))
  refine ⟨⟨abs1 P tLR, fun x w p hp => ?_⟩, ⟨abs1 P tRL, fun x w p hp => ?_⟩⟩
  · rcases hp with ⟨z, q, c, ⟨y, a, b, ha, hb, rfl⟩, hc, rfl⟩
    refine ⟨pairComb P a (pairComb P b c), app_abs1 P tLR _ _ ?_, y, a, pairComb P b c, ha, ⟨z, b, c, hb, hc, rfl⟩, rfl⟩
    refine eval1_pairT1 P _ a (pairComb P b c) _ _
      (by simp [eval1, app_fstComb]) ?_
    exact eval1_pairT1 P _ b c _ _ (by simp [eval1, app_fstComb, app_sndComb]) (by simp [eval1, app_sndComb])
  · rcases hp with ⟨y, a, q, ha, ⟨z, b, c, hb, hc, rfl⟩, rfl⟩
    refine ⟨pairComb P (pairComb P a b) c, app_abs1 P tRL _ _ ?_, z, pairComb P a b, c, ⟨y, a, b, ha, hb, rfl⟩, hc, rfl⟩
    refine eval1_pairT1 P _ (pairComb P a b) c _ _ ?_ (by simp [eval1, app_sndComb])
    exact eval1_pairT1 P _ a b _ _ (by simp [eval1, app_fstComb]) (by simp [eval1, app_fstComb, app_sndComb])

private lemma isEffMorphism_id {P : PCA} {X : EffObj P} (hX : IsEffObj P X) :
    IsEffMorphism P X X X.E := by
  rcases hX with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let tL : CTerm1 P.A := .app (.app (.const t) .var) (.app (.const s) .var)
    refine ⟨abs1 P tL, fun x y a ha => ?_⟩
    rcases hs x y a ha with ⟨b, hb1, hb2⟩
    rcases ht x y x a b ha hb2 with ⟨ta, c, hta, hc1, hc2⟩
    exact ⟨c, app_abs1 P tL a c (by simp [tL, eval1, hb1, hta, hc1]), hc2⟩
  · let tR : CTerm1 P.A := .app (.app (.const t) (.app (.const s) .var)) .var
    refine ⟨abs1 P tR, fun x y a ha => ?_⟩
    rcases hs x y a ha with ⟨b, hb1, hb2⟩
    rcases ht y x y b a hb2 ha with ⟨tb, c, htb, hc1, hc2⟩
    exact ⟨c, app_abs1 P tR a c (by simp [tR, eval1, hb1, htb, hc1]), hc2⟩
  · let tRel : CTerm3 P.A :=
      .app (.app (.const t) (.app (.const s) .var0)) (.app (.app (.const t) .var2) .var1)
    refine ⟨abs3 P tRel, fun x x' y y' u v a hu hv ha => ?_⟩
    rcases hs x x' u hu with ⟨us, hus1, hus2⟩
    rcases ht x y y' a v ha hv with ⟨ta, av, hta, hav1, hav2⟩
    rcases ht x' x y' us av hus2 hav2 with ⟨tus, c, htus, hc1, hc2⟩
    rcases app_abs3 P tRel u v a c (by simp [tRel, eval3, hus1, hta, hav1, htus, hc1]) with
      ⟨r1, r2, hr1, hr2, hr3⟩
    exact ⟨r1, r2, c, hr1, hr2, hr3, hc2⟩
  · let tSV : CTerm2 P.A := .app (.app (.const t) (.app (.const s) .var0)) .var1
    refine ⟨abs2 P tSV, fun x y y' a b ha hb => ?_⟩
    rcases hs x y a ha with ⟨as, has1, has2⟩
    rcases ht y x y' as b has2 hb with ⟨tas, c, htas, hc1, hc2⟩
    rcases app_abs2 P tSV a b c (by simp [tSV, eval2, has1, htas, hc1]) with ⟨r1, hr1, hr2⟩
    exact ⟨r1, c, hr1, hr2, hc2⟩
  · exact ⟨idComb P, fun x a ha => ⟨x, a, app_idComb P a, ha⟩⟩

private lemma effCompRel_id_left {P : PCA} {X Y : EffObj P} {F : X.carrier → Y.carrier → Set P.A}
    (hX : IsEffObj P X) (hF : IsEffMorphism P X Y F) :
    EffRelEq P (effCompRel P X.E F) F := by
  rcases hX with ⟨⟨s, hs⟩, _⟩
  rcases hF with ⟨⟨rL, hrL⟩, ⟨rR, hrR⟩, ⟨rRel, hrRel⟩, _, _⟩
  let tLR : CTerm1 P.A :=
    .app (.app (.app (.const rRel) (.app (.const s) (.app (.const (fstComb P)) .var)))
      (.app (.const rR) (.app (.const (sndComb P)) .var)))
      (.app (.const (sndComb P)) .var)
  let tRL : CTerm1 P.A := pairT1 P (.app (.const rL) .var) .var
  refine ⟨⟨abs1 P tLR, fun x y p hp => ?_⟩, ⟨abs1 P tRL, fun x y a ha => ?_⟩⟩
  · rcases hp with ⟨x', a, b, ha, hb, rfl⟩
    rcases hs x x' a ha with ⟨as, has1, has2⟩
    rcases hrR x' y b hb with ⟨ey, hey1, hey2⟩
    rcases hrRel x' x y y as ey b has2 hey2 hb with ⟨r1, r2, c, hr1, hr2, hr3, hc⟩
    exact ⟨c, app_abs1 P tLR _ c (by simp [tLR, eval1, app_fstComb, app_sndComb, has1, hey1, hr1, hr2, hr3]), hc⟩
  · rcases hrL x y a ha with ⟨ex, hex1, hex2⟩
    refine ⟨pairComb P ex a, app_abs1 P tRL a _ ?_, x, ex, a, hex2, ha, rfl⟩
    exact eval1_pairT1 P a ex a _ _ (by simp [eval1, hex1]) rfl

private lemma effCompRel_id_right {P : PCA} {X Y : EffObj P} {F : X.carrier → Y.carrier → Set P.A}
    (hF : IsEffMorphism P X Y F) :
    EffRelEq P (effCompRel P F Y.E) F := by
  rcases hF with ⟨⟨rL, hrL⟩, ⟨rR, hrR⟩, ⟨rRel, hrRel⟩, _, _⟩
  let tLR : CTerm1 P.A :=
    .app (.app (.app (.const rRel) (.app (.const rL) (.app (.const (fstComb P)) .var)))
      (.app (.const (sndComb P)) .var))
      (.app (.const (fstComb P)) .var)
  let tRL : CTerm1 P.A := pairT1 P .var (.app (.const rR) .var)
  refine ⟨⟨abs1 P tLR, fun x y' p hp => ?_⟩, ⟨abs1 P tRL, fun x y a ha => ?_⟩⟩
  · rcases hp with ⟨y, a, b, ha, hb, rfl⟩
    rcases hrL x y a ha with ⟨ex, hex1, hex2⟩
    rcases hrRel x x y y' ex b a hex2 hb ha with ⟨r1, r2, c, hr1, hr2, hr3, hc⟩
    exact ⟨c, app_abs1 P tLR _ c (by simp [tLR, eval1, app_fstComb, app_sndComb, hex1, hr1, hr2, hr3]), hc⟩
  · rcases hrR x y a ha with ⟨ey, hey1, hey2⟩
    refine ⟨pairComb P a ey, app_abs1 P tRL a _ ?_, y, a, ey, ha, hey2, rfl⟩
    exact eval1_pairT1 P a a ey _ _ rfl (by simp [eval1, hey1])

private lemma isEffMorphism_comp {P : PCA} {X Y Z : EffObj P}
    {F : X.carrier → Y.carrier → Set P.A} {G : Y.carrier → Z.carrier → Set P.A}
    (hF : IsEffMorphism P X Y F) (hG : IsEffMorphism P Y Z G) :
    IsEffMorphism P X Z (effCompRel P F G) := by
  rcases hF with ⟨⟨rFL, hrFL⟩, ⟨rFR, hrFR⟩, ⟨rFRel, hrFRel⟩, ⟨rFSV, hrFSV⟩, ⟨rFTot, hrFTot⟩⟩
  rcases hG with ⟨_, ⟨rGR, hrGR⟩, ⟨rGRel, hrGRel⟩, ⟨rGSV, hrGSV⟩, ⟨rGTot, hrGTot⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨compComb P rFL (fstComb P), fun x z p hp => ?_⟩
    rcases hp with ⟨y, a, b, ha, _, rfl⟩
    rcases hrFL x y a ha with ⟨ex, hex1, hex2⟩
    exact ⟨ex, app_compComb P rFL (fstComb P) _ a ex (app_fstComb P a b) hex1, hex2⟩
  · refine ⟨compComb P rGR (sndComb P), fun x z p hp => ?_⟩
    rcases hp with ⟨y, a, b, _, hb, rfl⟩
    rcases hrGR y z b hb with ⟨ez, hez1, hez2⟩
    exact ⟨ez, app_compComb P rGR (sndComb P) _ b ez (app_sndComb P a b) hez1, hez2⟩
  · let tA : CTerm3 P.A := .app (.const (fstComb P)) .var2
    let tB : CTerm3 P.A := .app (.const (sndComb P)) .var2
    let tEY : CTerm3 P.A := .app (.const rFR) tA
    let tA' : CTerm3 P.A := .app (.app (.app (.const rFRel) .var0) tEY) tA
    let tB' : CTerm3 P.A := .app (.app (.app (.const rGRel) tEY) .var1) tB
    let tRel : CTerm3 P.A := pairT3 P tA' tB'
    refine ⟨abs3 P tRel, fun x x' z z' u w p hu hw hp => ?_⟩
    rcases hp with ⟨y, a, b, ha, hb, rfl⟩
    rcases hrFR x y a ha with ⟨ey, hey1, hey2⟩
    rcases hrFRel x x' y y u ey a hu hey2 ha with ⟨f1, f2, a', hf1, hf2, hf3, ha'⟩
    rcases hrGRel y y z z' ey w b hey2 hw hb with ⟨g1, g2, b', hg1, hg2, hg3, hb'⟩
    have hev : eval3 P u w (pairComb P a b) tRel = some (pairComb P a' b') :=
      eval3_pairT3 P u w (pairComb P a b) a' b' tA' tB'
        (by simp [tA', tEY, tA, eval3, app_fstComb, hey1, hf1, hf2, hf3])
        (by simp [tB', tEY, tA, tB, eval3, app_fstComb, app_sndComb, hey1, hg1, hg2, hg3])
    rcases app_abs3 P tRel u w (pairComb P a b) (pairComb P a' b') hev with ⟨r1, r2, hr1, hr2, hr3⟩
    exact ⟨r1, r2, pairComb P a' b', hr1, hr2, hr3, y, a', b', ha', hb', rfl⟩
  · let tA1 : CTerm2 P.A := .app (.const (fstComb P)) .var0
    let tB1 : CTerm2 P.A := .app (.const (sndComb P)) .var0
    let tA2 : CTerm2 P.A := .app (.const (fstComb P)) .var1
    let tB2 : CTerm2 P.A := .app (.const (sndComb P)) .var1
    let tEY : CTerm2 P.A := .app (.app (.const rFSV) tA1) tA2
    let tEZ1 : CTerm2 P.A := .app (.const rGR) tB1
    let tB1' : CTerm2 P.A := .app (.app (.app (.const rGRel) tEY) tEZ1) tB1
    let tSV : CTerm2 P.A := .app (.app (.const rGSV) tB1') tB2
    refine ⟨abs2 P tSV, fun x z1 z2 p1 p2 hp1 hp2 => ?_⟩
    rcases hp1 with ⟨y1, a1, b1, ha1, hb1, rfl⟩
    rcases hp2 with ⟨y2, a2, b2, ha2, hb2, rfl⟩
    rcases hrFSV x y1 y2 a1 a2 ha1 ha2 with ⟨f1, ey, hf1, hey1, hey2⟩
    rcases hrGR y1 z1 b1 hb1 with ⟨ez1, hez1, hez2⟩
    rcases hrGRel y1 y2 z1 z1 ey ez1 b1 hey2 hez2 hb1 with ⟨g1, g2, b1', hg1, hg2, hg3, hb1'⟩
    rcases hrGSV y2 z1 z2 b1' b2 hb1' hb2 with ⟨s1, c, hs1, hc1, hc2⟩
    have hev : eval2 P (pairComb P a1 b1) (pairComb P a2 b2) tSV = some c := by
      simp [tSV, tB1', tEY, tEZ1, tA1, tB1, tA2, tB2, eval2, app_fstComb, app_sndComb,
        hf1, hey1, hez1, hg1, hg2, hg3, hs1, hc1]
    rcases app_abs2 P tSV _ _ c hev with ⟨r1, hr1, hr2⟩
    exact ⟨r1, c, hr1, hr2, hc2⟩
  · let tA : CTerm1 P.A := .app (.const rFTot) .var
    let tB : CTerm1 P.A := .app (.const rGTot) (.app (.const rFR) tA)
    let tTot : CTerm1 P.A := pairT1 P tA tB
    refine ⟨abs1 P tTot, fun x u hu => ?_⟩
    rcases hrFTot x u hu with ⟨y, a, ha1, ha2⟩
    rcases hrFR x y a ha2 with ⟨ey, hey1, hey2⟩
    rcases hrGTot y ey hey2 with ⟨z, b, hb1, hb2⟩
    refine ⟨z, pairComb P a b, app_abs1 P tTot u _ ?_, y, a, b, ha2, hb2, rfl⟩
    exact eval1_pairT1 P u a b tA tB (by simp [tA, eval1, ha1])
      (by simp [tB, tA, eval1, ha1, hey1, hb1])

private lemma isEffMorphism_graphRel {P : PCA} {X Y : EffObj P}
    (hX : IsEffObj P X) (hY : IsEffObj P Y) (f : X.carrier → Y.carrier)
    (r : P.A) (hr : ∀ x x' a, a ∈ X.E x x' → ∃ b, P.app r a = some b ∧ b ∈ Y.E (f x) (f x')) :
    IsEffMorphism P X Y (graphRel P X Y f) := by
  rcases hX with ⟨⟨sX, hsX⟩, ⟨tX, htX⟩⟩
  rcases hY with ⟨⟨sY, hsY⟩, ⟨tY, htY⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fstComb P, fun x y p ⟨a, b, ha, _, hp⟩ => ⟨a, hp ▸ app_fstComb P a b, ha⟩⟩
  · let tR : CTerm1 P.A :=
      .app (.app (.const tY) (.app (.const sY) (.app (.const (sndComb P)) .var)))
        (.app (.const (sndComb P)) .var)
    refine ⟨abs1 P tR, fun x y p ⟨a, b, _, hb, hp⟩ => ?_⟩
    subst hp
    rcases hsY (f x) y b hb with ⟨bs, hbs1, hbs2⟩
    rcases htY y (f x) y bs b hbs2 hb with ⟨tb, c, htb, hc1, hc2⟩
    exact ⟨c, app_abs1 P tR _ c (by simp [tR, eval1, app_sndComb, hbs1, htb, hc1]), hc2⟩
  · let tA' : CTerm3 P.A := .app (.app (.const tX) (.app (.const sX) .var0)) .var0
    let tB' : CTerm3 P.A :=
      .app (.app (.const tY) (.app (.const sY) (.app (.const r) .var0)))
        (.app (.app (.const tY) (.app (.const (sndComb P)) .var2)) .var1)
    let tRel : CTerm3 P.A := pairT3 P tA' tB'
    refine ⟨abs3 P tRel, fun x x' y y' u v p hu hv hp => ?_⟩
    rcases hp with ⟨a, b, _, hb, rfl⟩
    rcases hsX x x' u hu with ⟨us, hus1, hus2⟩
    rcases htX x' x x' us u hus2 hu with ⟨tx1, a', htx1, ha'1, ha'2⟩
    rcases hr x x' u hu with ⟨ru, hru1, hru2⟩
    rcases hsY (f x) (f x') ru hru2 with ⟨rus, hrus1, hrus2⟩
    rcases htY (f x) y y' b v hb hv with ⟨tb, bv, htb, hbv1, hbv2⟩
    rcases htY (f x') (f x) y' rus bv hrus2 hbv2 with ⟨trus, b', htrus, hb'1, hb'2⟩
    have hev : eval3 P u v (pairComb P a b) tRel = some (pairComb P a' b') :=
      eval3_pairT3 P u v (pairComb P a b) a' b' tA' tB'
        (by simp [tA', eval3, hus1, htx1, ha'1])
        (by simp [tB', eval3, app_sndComb, hru1, hrus1, htb, hbv1, htrus, hb'1])
    rcases app_abs3 P tRel u v (pairComb P a b) (pairComb P a' b') hev with ⟨r1, r2, hr1, hr2, hr3⟩
    exact ⟨r1, r2, pairComb P a' b', hr1, hr2, hr3, a', b', ha'2, hb'2, rfl⟩
  · let tSV : CTerm2 P.A :=
      .app (.app (.const tY) (.app (.const sY) (.app (.const (sndComb P)) .var0)))
        (.app (.const (sndComb P)) .var1)
    refine ⟨abs2 P tSV, fun x y1 y2 p1 p2 hp1 hp2 => ?_⟩
    rcases hp1 with ⟨a1, b1, _, hb1, rfl⟩
    rcases hp2 with ⟨a2, b2, _, hb2, rfl⟩
    rcases hsY (f x) y1 b1 hb1 with ⟨b1s, hb1s1, hb1s2⟩
    rcases htY y1 (f x) y2 b1s b2 hb1s2 hb2 with ⟨tb1s, c, htb1s, hc1, hc2⟩
    rcases app_abs2 P tSV (pairComb P a1 b1) (pairComb P a2 b2) c (by simp [tSV, eval2, app_sndComb, hb1s1, htb1s, hc1]) with ⟨r1, hr1, hr2⟩
    exact ⟨r1, c, hr1, hr2, hc2⟩
  · let tTot : CTerm1 P.A := pairT1 P .var (.app (.const r) .var)
    refine ⟨abs1 P tTot, fun x a ha => ?_⟩
    rcases hr x x a ha with ⟨b, hb1, hb2⟩
    refine ⟨f x, pairComb P a b, app_abs1 P tTot a _ ?_, a, b, ha, hb2, rfl⟩
    exact eval1_pairT1 P a a b _ _ rfl (by simp [eval1, hb1])

private lemma effCompRel_graphRel_left {P : PCA} {X Y Z : EffObj P}
    (hY : IsEffObj P Y) (f : X.carrier → Y.carrier)
    (hfE : ∀ x, X.E x x = Y.E (f x) (f x))
    {G : Y.carrier → Z.carrier → Set P.A} (hG : IsEffMorphism P Y Z G) :
    EffRelEq P (effCompRel P (graphRel P X Y f) G) (fun x z => G (f x) z) := by
  rcases hY with ⟨⟨sY, hsY⟩, _⟩
  rcases hG with ⟨⟨rGL, hrGL⟩, ⟨rGR, hrGR⟩, ⟨rGRel, hrGRel⟩, _, _⟩
  let tLR : CTerm1 P.A :=
    .app (.app (.app (.const rGRel)
      (.app (.const sY) (.app (.const (sndComb P)) (.app (.const (fstComb P)) .var))))
      (.app (.const rGR) (.app (.const (sndComb P)) .var)))
      (.app (.const (sndComb P)) .var)
  let tRL : CTerm1 P.A :=
    pairT1 P (pairT1 P (.app (.const rGL) .var) (.app (.const rGL) .var)) .var
  refine ⟨⟨abs1 P tLR, fun x z p hp => ?_⟩, ⟨abs1 P tRL, fun x z c hc => ?_⟩⟩
  · rcases hp with ⟨y, q, c, ⟨a, b, _, hb, rfl⟩, hc, rfl⟩
    rcases hsY (f x) y b hb with ⟨bs, hbs1, hbs2⟩
    rcases hrGR y z c hc with ⟨ez, hez1, hez2⟩
    rcases hrGRel y (f x) z z bs ez c hbs2 hez2 hc with ⟨r1, r2, d, hr1, hr2, hr3, hd⟩
    exact ⟨d, app_abs1 P tLR _ d (by simp [tLR, eval1, app_fstComb, app_sndComb, hbs1, hez1, hr1, hr2, hr3]), hd⟩
  · rcases hrGL (f x) z c hc with ⟨ey, hey1, hey2⟩
    have hex : ey ∈ X.E x x := by rw [hfE x]; exact hey2
    refine ⟨pairComb P (pairComb P ey ey) c, app_abs1 P tRL c _ ?_, f x, pairComb P ey ey, c,
      ⟨ey, ey, hex, hey2, rfl⟩, hc, rfl⟩
    refine eval1_pairT1 P c (pairComb P ey ey) c _ _ ?_ rfl
    exact eval1_pairT1 P c ey ey _ _ (by simp [eval1, hey1]) (by simp [eval1, hey1])

private lemma effCompRel_graphRel_graphRel {P : PCA} {X Y Z : EffObj P}
    (_hX : IsEffObj P X) (_hY : IsEffObj P Y) (hZ : IsEffObj P Z)
    (f : X.carrier → Y.carrier) (g : Y.carrier → Z.carrier)
    (rf : P.A) (hrf : ∀ x x' a, a ∈ X.E x x' → ∃ b, P.app rf a = some b ∧ b ∈ Y.E (f x) (f x'))
    (rg : P.A) (hrg : ∀ y y' a, a ∈ Y.E y y' → ∃ b, P.app rg a = some b ∧ b ∈ Z.E (g y) (g y')) :
    EffRelEq P (effCompRel P (graphRel P X Y f) (graphRel P Y Z g))
      (graphRel P X Z (fun x => g (f x))) := by
  rcases hZ with ⟨_, ⟨tZ, htZ⟩⟩
  let tLR : CTerm1 P.A := pairT1 P
    (.app (.const (fstComb P)) (.app (.const (fstComb P)) .var))
    (.app (.app (.const tZ) (.app (.const rg) (.app (.const (sndComb P)) (.app (.const (fstComb P)) .var))))
      (.app (.const (sndComb P)) (.app (.const (sndComb P)) .var)))
  let tRL : CTerm1 P.A := pairT1 P
    (pairT1 P (.app (.const (fstComb P)) .var) (.app (.const rf) (.app (.const (fstComb P)) .var)))
    (pairT1 P (.app (.const rf) (.app (.const (fstComb P)) .var)) (.app (.const (sndComb P)) .var))
  refine ⟨⟨abs1 P tLR, fun x z p hp => ?_⟩, ⟨abs1 P tRL, fun x z p hp => ?_⟩⟩
  · rcases hp with ⟨y, q1, q2, ⟨a1, b1, ha1, hb1, rfl⟩, ⟨a2, b2, _, hb2, rfl⟩, rfl⟩
    rcases hrg (f x) y b1 hb1 with ⟨c1, hc1a, hc1b⟩
    rcases htZ (g (f x)) (g y) z c1 b2 hc1b hb2 with ⟨tc1, d, htc1, hd1, hd2⟩
    refine ⟨pairComb P a1 d, app_abs1 P tLR _ _ ?_, a1, d, ha1, hd2, rfl⟩
    exact eval1_pairT1 P _ a1 d _ _ (by simp [eval1, app_fstComb])
      (by simp [eval1, app_fstComb, app_sndComb, hc1a, htc1, hd1])
  · rcases hp with ⟨a, b, ha, hb, rfl⟩
    rcases hrf x x a ha with ⟨fa, hfa1, hfa2⟩
    refine ⟨pairComb P (pairComb P a fa) (pairComb P fa b), app_abs1 P tRL _ _ ?_,
      f x, pairComb P a fa, pairComb P fa b, ⟨a, fa, ha, hfa2, rfl⟩, ⟨fa, b, hfa2, hb, rfl⟩, rfl⟩
    refine eval1_pairT1 P _ (pairComb P a fa) (pairComb P fa b) _ _ ?_ ?_
    · exact eval1_pairT1 P _ a fa _ _ (by simp [eval1, app_fstComb]) (by simp [eval1, app_fstComb, hfa1])
    · exact eval1_pairT1 P _ fa b _ _ (by simp [eval1, app_fstComb, hfa1]) (by simp [eval1, app_sndComb])

end EffCategory

section DirectedColimit

private lemma dirRel_refl {P : PCA} {I : Type} (D : DirectedEffSystem P I) (p : Sigma0Carrier D) :
    dirRel D p p :=
  ⟨p.1, D.le_refl p.1, D.le_refl p.1, rfl⟩

private lemma dirRel_symm {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {p q : Sigma0Carrier D} (h : dirRel D p q) : dirRel D q p := by
  rcases h with ⟨k, hik, hjk, heq⟩
  exact ⟨k, hjk, hik, heq.symm⟩

private lemma dirRel_trans {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {p q r : Sigma0Carrier D} (h1 : dirRel D p q) (h2 : dirRel D q r) : dirRel D p r := by
  rcases h1 with ⟨k1, hik1, hjk1, heq1⟩
  rcases h2 with ⟨k2, hjk2, hlk2, heq2⟩
  rcases D.directed k1 k2 with ⟨m, hk1m, hk2m⟩
  refine ⟨m, D.le_trans hik1 hk1m, D.le_trans hlk2 hk2m, ?_⟩
  calc D.g (D.le_trans hik1 hk1m) p.2
      = D.g hk1m (D.g hik1 p.2) := (D.g_comp hik1 hk1m p.2).symm
    _ = D.g hk1m (D.g hjk1 q.2) := by rw [heq1]
    _ = D.g (D.le_trans hjk1 hk1m) q.2 := D.g_comp hjk1 hk1m q.2
    _ = D.g (D.le_trans hjk2 hk2m) q.2 := rfl
    _ = D.g hk2m (D.g hjk2 q.2) := (D.g_comp hjk2 hk2m q.2).symm
    _ = D.g hk2m (D.g hlk2 r.2) := by rw [heq2]
    _ = D.g (D.le_trans hlk2 hk2m) r.2 := D.g_comp hlk2 hk2m r.2

private lemma quot_mk_eq_iff {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p q : Sigma0Carrier D) :
    Quot.mk (dirRel D) p = Quot.mk (dirRel D) q ↔ dirRel D p q := by
  constructor
  · intro h
    let f : ColimCarrier D → Prop :=
      Quot.lift (fun r => dirRel D p r)
        (fun _ _ hab => propext ⟨fun hpa => dirRel_trans D hpa hab,
          fun hpb => dirRel_trans D hpb (dirRel_symm D hab)⟩)
    have hp : f (Quot.mk (dirRel D) p) := dirRel_refl D p
    rw [h] at hp
    exact hp
  · exact Quot.sound

private lemma colimE_mk {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {i j k : I} (x : D.X i) (y : D.X j) (hik : D.le i k) (hjk : D.le j k) :
    colimE D (Quot.mk (dirRel D) ⟨i, x⟩) (Quot.mk (dirRel D) ⟨j, y⟩) =
      D.E k (D.g hik x) (D.g hjk y) := by
  ext a
  constructor
  · rintro ⟨i', j', k', x', y', hi'k', hj'k', hzx, hzw, ha⟩
    have h1 : dirRel D ⟨i', x'⟩ ⟨i, x⟩ := (quot_mk_eq_iff D _ _).mp hzx
    have h2 : dirRel D ⟨j', y'⟩ ⟨j, y⟩ := (quot_mk_eq_iff D _ _).mp hzw
    rcases h1 with ⟨m1, hi'm1, him1, heq1⟩
    rcases h2 with ⟨m2, hj'm2, hjm2, heq2⟩
    rcases D.directed k' k with ⟨n0, hk'n0, hkn0⟩
    rcases D.directed m1 m2 with ⟨n1, hm1n1, hm2n1⟩
    rcases D.directed n0 n1 with ⟨n, hn0n, hn1n⟩
    have hk'n : D.le k' n := D.le_trans hk'n0 hn0n
    have hkn : D.le k n := D.le_trans hkn0 hn0n
    have hm1n : D.le m1 n := D.le_trans hm1n1 hn1n
    have hm2n : D.le m2 n := D.le_trans hm2n1 hn1n
    have ha1 : a ∈ D.E n (D.g hk'n (D.g hi'k' x')) (D.g hk'n (D.g hj'k' y')) := by
      rw [D.g_preserves_E hk'n]; exact ha
    have hx_eq : D.g hk'n (D.g hi'k' x') = D.g hkn (D.g hik x) := by
      calc D.g hk'n (D.g hi'k' x')
          = D.g (D.le_trans hi'k' hk'n) x' := D.g_comp hi'k' hk'n x'
        _ = D.g (D.le_trans hi'm1 hm1n) x' := rfl
        _ = D.g hm1n (D.g hi'm1 x') := (D.g_comp hi'm1 hm1n x').symm
        _ = D.g hm1n (D.g him1 x) := by rw [heq1]
        _ = D.g (D.le_trans him1 hm1n) x := D.g_comp him1 hm1n x
        _ = D.g (D.le_trans hik hkn) x := rfl
        _ = D.g hkn (D.g hik x) := (D.g_comp hik hkn x).symm
    have hy_eq : D.g hk'n (D.g hj'k' y') = D.g hkn (D.g hjk y) := by
      calc D.g hk'n (D.g hj'k' y')
          = D.g (D.le_trans hj'k' hk'n) y' := D.g_comp hj'k' hk'n y'
        _ = D.g (D.le_trans hj'm2 hm2n) y' := rfl
        _ = D.g hm2n (D.g hj'm2 y') := (D.g_comp hj'm2 hm2n y').symm
        _ = D.g hm2n (D.g hjm2 y) := by rw [heq2]
        _ = D.g (D.le_trans hjm2 hm2n) y := D.g_comp hjm2 hm2n y
        _ = D.g (D.le_trans hjk hkn) y := rfl
        _ = D.g hkn (D.g hjk y) := (D.g_comp hjk hkn y).symm
    rw [hx_eq, hy_eq, D.g_preserves_E hkn] at ha1
    exact ha1
  · intro ha
    exact ⟨i, j, k, x, y, hik, hjk, rfl, rfl, ha⟩

private lemma colimE_mk_same {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {i : I} (x y : D.X i) :
    colimE D (Quot.mk (dirRel D) ⟨i, x⟩) (Quot.mk (dirRel D) ⟨i, y⟩) = D.E i x y := by
  rw [colimE_mk D x y (D.le_refl i) (D.le_refl i), D.g_id, D.g_id]

private lemma isEffObj_colimObj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (colimObj D) := by
  rcases D.sym_uniform with ⟨s, hs⟩
  rcases D.trans_uniform with ⟨t, ht⟩
  refine ⟨⟨s, fun z w a ha => ?_⟩, ⟨t, fun z1 z2 z3 a b ha hb => ?_⟩⟩
  · rcases ha with ⟨i, j, k, x, y, hik, hjk, rfl, rfl, ha⟩
    rcases hs k (D.g hik x) (D.g hjk y) a ha with ⟨b, hb1, hb2⟩
    exact ⟨b, hb1, j, i, k, y, x, hjk, hik, rfl, rfl, hb2⟩
  · rcases Quot.exists_rep z1 with ⟨⟨i1, x1⟩, rfl⟩
    rcases Quot.exists_rep z2 with ⟨⟨i2, x2⟩, rfl⟩
    rcases Quot.exists_rep z3 with ⟨⟨i3, x3⟩, rfl⟩
    rcases D.directed i1 i2 with ⟨k12, h1, h2⟩
    rcases D.directed k12 i3 with ⟨k, h12, h3⟩
    have hi1k : D.le i1 k := D.le_trans h1 h12
    have hi2k : D.le i2 k := D.le_trans h2 h12
    have ha' : a ∈ D.E k (D.g hi1k x1) (D.g hi2k x2) := by
      rw [← colimE_mk D x1 x2 hi1k hi2k]; exact ha
    have hb' : b ∈ D.E k (D.g hi2k x2) (D.g h3 x3) := by
      rw [← colimE_mk D x2 x3 hi2k h3]; exact hb
    rcases ht k (D.g hi1k x1) (D.g hi2k x2) (D.g h3 x3) a b ha' hb' with ⟨ta, c, hta, hc1, hc2⟩
    refine ⟨ta, c, hta, hc1, ?_⟩
    change c ∈ colimE D (Quot.mk (dirRel D) ⟨i1, x1⟩) (Quot.mk (dirRel D) ⟨i3, x3⟩)
    rw [colimE_mk D x1 x3 hi1k h3]
    exact hc2

private lemma isEffObj_sigma0Obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (sigma0Obj D) := by
  rcases D.sym_uniform with ⟨s, hs⟩
  rcases D.trans_uniform with ⟨t, ht⟩
  refine ⟨⟨s, fun p q a ha => ?_⟩, ⟨t, fun p q r a b ha hb => ?_⟩⟩
  · rcases p with ⟨i, x⟩
    rcases q with ⟨j, y⟩
    rcases ha with ⟨h, ha⟩
    dsimp only at h
    subst h
    rcases hs i x y a ha with ⟨b, hb1, hb2⟩
    exact ⟨b, hb1, rfl, hb2⟩
  · rcases p with ⟨i, x⟩
    rcases q with ⟨j, y⟩
    rcases r with ⟨k, z⟩
    rcases ha with ⟨h1, ha⟩
    dsimp only at h1
    subst h1
    rcases hb with ⟨h2, hb⟩
    dsimp only at h2
    subst h2
    rcases ht i x y z a b ha hb with ⟨ta, c, hta, hc1, hc2⟩
    exact ⟨ta, c, hta, hc1, rfl, hc2⟩

private lemma isEffObj_sigma1Obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (sigma1Obj D) := by
  rcases D.sym_uniform with ⟨s, hs⟩
  rcases D.trans_uniform with ⟨t, ht⟩
  refine ⟨⟨s, fun p q a ha => ?_⟩, ⟨t, fun p q r a b ha hb => ?_⟩⟩
  · rcases p with ⟨idx1, x⟩
    rcases q with ⟨idx2, y⟩
    rcases ha with ⟨h, ha⟩
    dsimp only at h
    subst h
    rcases hs idx1.1.1 x y a ha with ⟨b, hb1, hb2⟩
    exact ⟨b, hb1, rfl, hb2⟩
  · rcases p with ⟨idx1, x⟩
    rcases q with ⟨idx2, y⟩
    rcases r with ⟨idx3, z⟩
    rcases ha with ⟨h1, ha⟩
    dsimp only at h1
    subst h1
    rcases hb with ⟨h2, hb⟩
    dsimp only at h2
    subst h2
    rcases ht idx1.1.1 x y z a b ha hb with ⟨ta, c, hta, hc1, hc2⟩
    exact ⟨ta, c, hta, hc1, rfl, hc2⟩

private lemma isEffMorphism_colimProjRel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma0Obj D) (colimObj D) (colimProjRel D) := by
  refine isEffMorphism_graphRel (isEffObj_sigma0Obj D) (isEffObj_colimObj D)
    (fun p => Quot.mk (dirRel D) p) (idComb P) (fun p q a ha => ?_)
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  rcases ha with ⟨h, ha⟩
  dsimp only at h
  subst h
  refine ⟨a, app_idComb P a, ?_⟩
  change a ∈ colimE D (Quot.mk (dirRel D) ⟨i, x⟩) (Quot.mk (dirRel D) ⟨i, y⟩)
  rw [colimE_mk_same]
  exact ha

private lemma isEffMorphism_d0Rel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma1Obj D) (sigma0Obj D) (d0Rel D) := by
  refine isEffMorphism_graphRel (isEffObj_sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p => ⟨p.1.1.1, p.2⟩) (idComb P) (fun p q a ha => ?_)
  rcases p with ⟨idx1, x⟩
  rcases q with ⟨idx2, y⟩
  rcases ha with ⟨h, ha⟩
  dsimp only at h
  subst h
  exact ⟨a, app_idComb P a, rfl, ha⟩

private lemma isEffMorphism_d1Rel {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma1Obj D) (sigma0Obj D) (d1Rel D) := by
  refine isEffMorphism_graphRel (isEffObj_sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p => ⟨p.1.1.2, D.g p.1.2 p.2⟩) (idComb P) (fun p q a ha => ?_)
  rcases p with ⟨idx1, x⟩
  rcases q with ⟨idx2, y⟩
  rcases ha with ⟨h, ha⟩
  dsimp only at h
  subst h
  refine ⟨a, app_idComb P a, rfl, ?_⟩
  rw [D.g_preserves_E idx1.2]
  exact ha

private lemma sigma0_diag_eq {P : PCA} {I : Type} (D : DirectedEffSystem P I) (p : Sigma0Carrier D) :
    (sigma0Obj D).E p p = (colimObj D).E (Quot.mk (dirRel D) p) (Quot.mk (dirRel D) p) := by
  rcases p with ⟨i, x⟩
  ext a
  change (∃ h : i = i, a ∈ D.E i (h ▸ x) x) ↔ a ∈ colimE D (Quot.mk (dirRel D) ⟨i, x⟩) (Quot.mk (dirRel D) ⟨i, x⟩)
  rw [colimE_mk_same]
  exact ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨rfl, ha⟩⟩

private lemma sigma1_d0_diag_eq {P : PCA} {I : Type} (D : DirectedEffSystem P I) (p : Sigma1Carrier D) :
    (sigma1Obj D).E p p = (sigma0Obj D).E ⟨p.1.1.1, p.2⟩ ⟨p.1.1.1, p.2⟩ := by
  rcases p with ⟨idx, x⟩
  ext a
  constructor
  · rintro ⟨_, ha⟩; exact ⟨rfl, ha⟩
  · rintro ⟨_, ha⟩; exact ⟨rfl, ha⟩

private lemma sigma1_d1_diag_eq {P : PCA} {I : Type} (D : DirectedEffSystem P I) (p : Sigma1Carrier D) :
    (sigma1Obj D).E p p = (sigma0Obj D).E ⟨p.1.1.2, D.g p.1.2 p.2⟩ ⟨p.1.1.2, D.g p.1.2 p.2⟩ := by
  rcases p with ⟨idx, x⟩
  ext a
  constructor
  · rintro ⟨_, ha⟩
    refine ⟨rfl, ?_⟩
    rw [D.g_preserves_E idx.2]
    exact ha
  · rintro ⟨_, ha⟩
    refine ⟨rfl, ?_⟩
    rw [← D.g_preserves_E idx.2]
    exact ha

private lemma colimProj_coequalizes {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    EffRelEq P (effCompRel P (d0Rel D) (colimProjRel D))
      (effCompRel P (d1Rel D) (colimProjRel D)) := by
  have h0 := effCompRel_graphRel_left (X := sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p : Sigma1Carrier D => (⟨p.1.1.1, p.2⟩ : Sigma0Carrier D))
    (sigma1_d0_diag_eq D) (isEffMorphism_colimProjRel D)
  have h1 := effCompRel_graphRel_left (X := sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p : Sigma1Carrier D => (⟨p.1.1.2, D.g p.1.2 p.2⟩ : Sigma0Carrier D))
    (sigma1_d1_diag_eq D) (isEffMorphism_colimProjRel D)
  refine effRelEq_trans h0 (effRelEq_trans ?_ (effRelEq_symm h1))
  have heq : ∀ (p : Sigma1Carrier D) (z : ColimCarrier D),
      colimProjRel D ⟨p.1.1.1, p.2⟩ z = colimProjRel D ⟨p.1.1.2, D.g p.1.2 p.2⟩ z := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, x⟩ z
    ext a
    have hq : Quot.mk (dirRel D) ⟨i, x⟩ = Quot.mk (dirRel D) ⟨j, D.g hij x⟩ :=
      Quot.sound ⟨j, hij, D.le_refl j, (D.g_id j (D.g hij x)).symm⟩
    have hE : (sigma0Obj D).E ⟨i, x⟩ ⟨i, x⟩ = (sigma0Obj D).E ⟨j, D.g hij x⟩ ⟨j, D.g hij x⟩ := by
      rw [← sigma1_d0_diag_eq D ⟨⟨(i, j), hij⟩, x⟩, sigma1_d1_diag_eq D ⟨⟨(i, j), hij⟩, x⟩]
    simp only [colimProjRel, graphRel, Set.mem_ofPred_eq, hq, hE]
  exact ⟨⟨idComb P, fun p z a ha => ⟨a, app_idComb P a, by dsimp only at ha ⊢; rw [← heq p z]; exact ha⟩⟩,
    ⟨idComb P, fun p z a ha => ⟨a, app_idComb P a, by dsimp only at ha ⊢; rw [heq p z]; exact ha⟩⟩⟩

private lemma colim_coequalizer {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (Y : EffObj P) (_hY : IsEffObj P Y)
    (F : Sigma0Carrier D → Y.carrier → Set P.A)
    (hF : IsEffMorphism P (sigma0Obj D) Y F)
    (hcoeq : EffRelEq P (effCompRel P (d0Rel D) F) (effCompRel P (d1Rel D) F)) :
    ∃ Fbar : ColimCarrier D → Y.carrier → Set P.A,
      IsEffMorphism P (colimObj D) Y Fbar ∧
      EffRelEq P (effCompRel P (colimProjRel D) Fbar) F ∧
      ∀ G : ColimCarrier D → Y.carrier → Set P.A,
        IsEffMorphism P (colimObj D) Y G →
        EffRelEq P (effCompRel P (colimProjRel D) G) F →
        EffRelEq P G Fbar := by
  have h0 := effCompRel_graphRel_left (X := sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p : Sigma1Carrier D => (⟨p.1.1.1, p.2⟩ : Sigma0Carrier D))
    (sigma1_d0_diag_eq D) hF
  have h1 := effCompRel_graphRel_left (X := sigma1Obj D) (isEffObj_sigma0Obj D)
    (fun p : Sigma1Carrier D => (⟨p.1.1.2, D.g p.1.2 p.2⟩ : Sigma0Carrier D))
    (sigma1_d1_diag_eq D) hF
  have hshift : EffRelEq P
      (fun (p : Sigma1Carrier D) (y : Y.carrier) => F ⟨p.1.1.1, p.2⟩ y)
      (fun (p : Sigma1Carrier D) (y : Y.carrier) => F ⟨p.1.1.2, D.g p.1.2 p.2⟩ y) :=
    effRelEq_trans (effRelEq_symm h0) (effRelEq_trans hcoeq h1)
  rcases hshift with ⟨⟨eFwd, heFwd⟩, ⟨eBwd, heBwd⟩⟩
  rcases hF with ⟨⟨rL, hrL⟩, ⟨rR, hrR⟩, ⟨rRel, hrRel⟩, ⟨rSV, hrSV⟩, ⟨rTot, hrTot⟩⟩
  let Fbar : ColimCarrier D → Y.carrier → Set P.A :=
    fun z y => {a | ∃ p : Sigma0Carrier D, Quot.mk (dirRel D) p = z ∧ a ∈ F p y}
  have hFbar_morph : IsEffMorphism P (colimObj D) Y Fbar := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rL, fun z y a ⟨p, hpz, ha⟩ => ?_⟩
      rcases hrL p y a ha with ⟨b, hb1, hb2⟩
      refine ⟨b, hb1, ?_⟩
      rw [← hpz, ← sigma0_diag_eq D p]
      exact hb2
    · refine ⟨rR, fun z y a ⟨p, _, ha⟩ => hrR p y a ha⟩
    · let tRel : CTerm3 P.A :=
        .app (.app (.app (.const rRel) .var0) .var1) (.app (.const eFwd) .var2)
      refine ⟨abs3 P tRel, fun z z' y y' u v a hu hv ⟨⟨i, x⟩, hpz, ha⟩ => ?_⟩
      rcases Quot.exists_rep z' with ⟨⟨j, x'⟩, rfl⟩
      subst hpz
      rcases D.directed i j with ⟨k, hik, hjk⟩
      have hu' : u ∈ (sigma0Obj D).E ⟨k, D.g hik x⟩ ⟨k, D.g hjk x'⟩ := by
        refine ⟨rfl, ?_⟩
        rw [← colimE_mk D x x' hik hjk]
        exact hu
      rcases heFwd ⟨⟨(i, k), hik⟩, x⟩ y a ha with ⟨a1, ha1_app, ha1_mem⟩
      rcases hrRel ⟨k, D.g hik x⟩ ⟨k, D.g hjk x'⟩ y y' u v a1 hu' hv ha1_mem with
        ⟨r1, r2, c, hr1, hr2, hr3, hc⟩
      have hev : eval3 P u v a tRel = some c := by
        simp [tRel, eval3, ha1_app, hr1, hr2, hr3]
      rcases app_abs3 P tRel u v a c hev with ⟨q1, q2, hq1, hq2, hq3⟩
      refine ⟨q1, q2, c, hq1, hq2, hq3, ⟨k, D.g hjk x'⟩, ?_, hc⟩
      exact Quot.sound ⟨k, D.le_refl k, hjk, D.g_id k (D.g hjk x')⟩
    · let tSV : CTerm2 P.A :=
        .app (.app (.const rSV) (.app (.const eFwd) .var0)) (.app (.const eFwd) .var1)
      refine ⟨abs2 P tSV, fun z y1 y2 a b ⟨⟨i, x⟩, hpz1, ha⟩ ⟨⟨j, x'⟩, hpz2, hb⟩ => ?_⟩
      have hrel : dirRel D ⟨i, x⟩ ⟨j, x'⟩ := (quot_mk_eq_iff D _ _).mp (hpz1.trans hpz2.symm)
      rcases hrel with ⟨k, hik, hjk, hgx⟩
      rcases heFwd ⟨⟨(i, k), hik⟩, x⟩ y1 a ha with ⟨a1, ha1_app, ha1_mem⟩
      rcases heFwd ⟨⟨(j, k), hjk⟩, x'⟩ y2 b hb with ⟨b1, hb1_app, hb1_mem⟩
      have hb1_mem' : b1 ∈ F ⟨k, D.g hik x⟩ y2 := by
        simpa [hgx] using hb1_mem
      rcases hrSV ⟨k, D.g hik x⟩ y1 y2 a1 b1 ha1_mem hb1_mem' with ⟨s1, c, hs1, hc1, hc2⟩
      have hev : eval2 P a b tSV = some c := by
        simp [tSV, eval2, ha1_app, hb1_app, hs1, hc1]
      rcases app_abs2 P tSV a b c hev with ⟨q1, hq1, hq2⟩
      exact ⟨q1, c, hq1, hq2, hc2⟩
    · refine ⟨rTot, fun z a ha => ?_⟩
      rcases Quot.exists_rep z with ⟨p, rfl⟩
      have ha' : a ∈ (sigma0Obj D).E p p := by
        rw [sigma0_diag_eq D p]; exact ha
      rcases hrTot p a ha' with ⟨y, b, hb1, hb2⟩
      exact ⟨y, b, hb1, p, rfl, hb2⟩
  have hFbar_comp : EffRelEq P (effCompRel P (colimProjRel D) Fbar) F := by
    have hq := effCompRel_graphRel_left (X := sigma0Obj D) (isEffObj_colimObj D)
      (fun p : Sigma0Carrier D => Quot.mk (dirRel D) p)
      (sigma0_diag_eq D) hFbar_morph
    refine effRelEq_trans hq ⟨?_, ?_⟩
    · refine ⟨compComb P eBwd eFwd, fun ⟨i, x⟩ y a ⟨⟨j, x'⟩, hqeq, ha⟩ => ?_⟩
      have hrel : dirRel D ⟨j, x'⟩ ⟨i, x⟩ := (quot_mk_eq_iff D _ _).mp hqeq
      rcases hrel with ⟨k, hjk, hik, hgx⟩
      rcases heFwd ⟨⟨(j, k), hjk⟩, x'⟩ y a ha with ⟨a1, ha1_app, ha1_mem⟩
      have ha1_mem' : a1 ∈ F ⟨k, D.g hik x⟩ y := by
        simpa [hgx] using ha1_mem
      rcases heBwd ⟨⟨(i, k), hik⟩, x⟩ y a1 ha1_mem' with ⟨b, hb_app, hb_mem⟩
      exact ⟨b, app_compComb P eBwd eFwd a a1 b ha1_app hb_app, hb_mem⟩
    · exact ⟨idComb P, fun p y a ha => ⟨a, app_idComb P a, p, rfl, ha⟩⟩
  refine ⟨Fbar, hFbar_morph, hFbar_comp, fun G hG hGcomp => ?_⟩
  have hGq := effCompRel_graphRel_left (X := sigma0Obj D) (isEffObj_colimObj D)
    (fun p : Sigma0Carrier D => Quot.mk (dirRel D) p)
    (sigma0_diag_eq D) hG
  have hGF : EffRelEq P (fun p y => G (Quot.mk (dirRel D) p) y) F :=
    effRelEq_trans (effRelEq_symm hGq) hGcomp
  rcases hGF with ⟨⟨cFwd, hcFwd⟩, ⟨cBwd, hcBwd⟩⟩
  refine ⟨⟨cFwd, fun z y a ha => ?_⟩, ⟨cBwd, fun z y a ⟨p, hpz, ha⟩ => ?_⟩⟩
  · rcases Quot.exists_rep z with ⟨p, rfl⟩
    rcases hcFwd p y a ha with ⟨b, hb1, hb2⟩
    exact ⟨b, hb1, p, rfl, hb2⟩
  · subst hpz
    exact hcBwd p y a ha

private lemma colim_iso_of_uniform_iso {P : PCA} {I : Type} (D D' : DirectedEffSystem P I)
    (Phi : Sigma0Carrier D → Sigma0Carrier D' → Set P.A)
    (Phi1 : Sigma1Carrier D → Sigma1Carrier D' → Set P.A)
    (hPhi : IsEffIso P (sigma0Obj D) (sigma0Obj D') Phi)
    (hPhi1 : IsEffIso P (sigma1Obj D) (sigma1Obj D') Phi1)
    (hd0 : EffRelEq P (effCompRel P (d0Rel D) Phi) (effCompRel P Phi1 (d0Rel D')))
    (hd1 : EffRelEq P (effCompRel P (d1Rel D) Phi) (effCompRel P Phi1 (d1Rel D'))) :
    ∃ PhiInf : ColimCarrier D → ColimCarrier D' → Set P.A,
      IsEffIso P (colimObj D) (colimObj D') PhiInf ∧
      EffRelEq P (effCompRel P (colimProjRel D) PhiInf) (effCompRel P Phi (colimProjRel D')) ∧
      ∀ Psi : ColimCarrier D → ColimCarrier D' → Set P.A,
        IsEffMorphism P (colimObj D) (colimObj D') Psi →
        EffRelEq P (effCompRel P (colimProjRel D) Psi) (effCompRel P Phi (colimProjRel D')) →
        EffRelEq P Psi PhiInf := by
  rcases hPhi with ⟨hPhiM, PhiInv, hPhiInvM, hPhiL, hPhiR⟩
  rcases hPhi1 with ⟨hPhi1M, Phi1Inv, hPhi1InvM, hPhi1L, hPhi1R⟩
  have hq' := isEffMorphism_colimProjRel D'
  have hq := isEffMorphism_colimProjRel D
  have hF_morph : IsEffMorphism P (sigma0Obj D) (colimObj D') (effCompRel P Phi (colimProjRel D')) :=
    isEffMorphism_comp hPhiM hq'
  have hF_coeq : EffRelEq P
      (effCompRel P (d0Rel D) (effCompRel P Phi (colimProjRel D')))
      (effCompRel P (d1Rel D) (effCompRel P Phi (colimProjRel D'))) := by
    refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P (d0Rel D) Phi (colimProjRel D'))) ?_
    refine effRelEq_trans (effCompRel_congr hd0 (effRelEq_refl P (colimProjRel D'))) ?_
    refine effRelEq_trans (effCompRel_assoc P Phi1 (d0Rel D') (colimProjRel D')) ?_
    refine effRelEq_trans (effCompRel_congr (effRelEq_refl P Phi1) (colimProj_coequalizes D')) ?_
    refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P Phi1 (d1Rel D') (colimProjRel D'))) ?_
    refine effRelEq_trans (effCompRel_congr (effRelEq_symm hd1) (effRelEq_refl P (colimProjRel D'))) ?_
    exact effCompRel_assoc P (d1Rel D) Phi (colimProjRel D')
  rcases colim_coequalizer D (colimObj D') (isEffObj_colimObj D') _ hF_morph hF_coeq with
    ⟨PhiInf, hPhiInfM, hPhiInfComm, hPhiInfUniq⟩
  -- Build inverse PsiInf : colimObj D' → colimObj D
  have hd0_inv : EffRelEq P (effCompRel P (d0Rel D') PhiInv) (effCompRel P Phi1Inv (d0Rel D)) := by
    have h1 : EffRelEq P (effCompRel P Phi1Inv (effCompRel P (d0Rel D) Phi))
        (effCompRel P Phi1Inv (effCompRel P Phi1 (d0Rel D'))) :=
      effCompRel_congr (effRelEq_refl P Phi1Inv) hd0
    have h2 : EffRelEq P (effCompRel P Phi1Inv (effCompRel P Phi1 (d0Rel D'))) (d0Rel D') :=
      effRelEq_trans (effRelEq_symm (effCompRel_assoc P Phi1Inv Phi1 (d0Rel D')))
        (effRelEq_trans (effCompRel_congr hPhi1R (effRelEq_refl P (d0Rel D')))
          (effCompRel_id_left (isEffObj_sigma1Obj D') (isEffMorphism_d0Rel D')))
    have h3 : EffRelEq P (effCompRel P (effCompRel P Phi1Inv (d0Rel D)) Phi) (d0Rel D') :=
      effRelEq_trans (effCompRel_assoc P Phi1Inv (d0Rel D) Phi) (effRelEq_trans h1 h2)
    have h4 : EffRelEq P (effCompRel P (effCompRel P (effCompRel P Phi1Inv (d0Rel D)) Phi) PhiInv)
        (effCompRel P (d0Rel D') PhiInv) :=
      effCompRel_congr h3 (effRelEq_refl P PhiInv)
    have h5 : EffRelEq P (effCompRel P (effCompRel P (effCompRel P Phi1Inv (d0Rel D)) Phi) PhiInv)
        (effCompRel P Phi1Inv (d0Rel D)) :=
      effRelEq_trans (effCompRel_assoc P (effCompRel P Phi1Inv (d0Rel D)) Phi PhiInv)
        (effRelEq_trans (effCompRel_congr (effRelEq_refl P _) hPhiL)
          (effCompRel_id_right (isEffMorphism_comp hPhi1InvM (isEffMorphism_d0Rel D))))
    exact effRelEq_trans (effRelEq_symm h4) h5
  have hd1_inv : EffRelEq P (effCompRel P (d1Rel D') PhiInv) (effCompRel P Phi1Inv (d1Rel D)) := by
    have h1 : EffRelEq P (effCompRel P Phi1Inv (effCompRel P (d1Rel D) Phi))
        (effCompRel P Phi1Inv (effCompRel P Phi1 (d1Rel D'))) :=
      effCompRel_congr (effRelEq_refl P Phi1Inv) hd1
    have h2 : EffRelEq P (effCompRel P Phi1Inv (effCompRel P Phi1 (d1Rel D'))) (d1Rel D') :=
      effRelEq_trans (effRelEq_symm (effCompRel_assoc P Phi1Inv Phi1 (d1Rel D')))
        (effRelEq_trans (effCompRel_congr hPhi1R (effRelEq_refl P (d1Rel D')))
          (effCompRel_id_left (isEffObj_sigma1Obj D') (isEffMorphism_d1Rel D')))
    have h3 : EffRelEq P (effCompRel P (effCompRel P Phi1Inv (d1Rel D)) Phi) (d1Rel D') :=
      effRelEq_trans (effCompRel_assoc P Phi1Inv (d1Rel D) Phi) (effRelEq_trans h1 h2)
    have h4 : EffRelEq P (effCompRel P (effCompRel P (effCompRel P Phi1Inv (d1Rel D)) Phi) PhiInv)
        (effCompRel P (d1Rel D') PhiInv) :=
      effCompRel_congr h3 (effRelEq_refl P PhiInv)
    have h5 : EffRelEq P (effCompRel P (effCompRel P (effCompRel P Phi1Inv (d1Rel D)) Phi) PhiInv)
        (effCompRel P Phi1Inv (d1Rel D)) :=
      effRelEq_trans (effCompRel_assoc P (effCompRel P Phi1Inv (d1Rel D)) Phi PhiInv)
        (effRelEq_trans (effCompRel_congr (effRelEq_refl P _) hPhiL)
          (effCompRel_id_right (isEffMorphism_comp hPhi1InvM (isEffMorphism_d1Rel D))))
    exact effRelEq_trans (effRelEq_symm h4) h5
  have hF'_morph : IsEffMorphism P (sigma0Obj D') (colimObj D) (effCompRel P PhiInv (colimProjRel D)) :=
    isEffMorphism_comp hPhiInvM hq
  have hF'_coeq : EffRelEq P
      (effCompRel P (d0Rel D') (effCompRel P PhiInv (colimProjRel D)))
      (effCompRel P (d1Rel D') (effCompRel P PhiInv (colimProjRel D))) := by
    refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P (d0Rel D') PhiInv (colimProjRel D))) ?_
    refine effRelEq_trans (effCompRel_congr hd0_inv (effRelEq_refl P (colimProjRel D))) ?_
    refine effRelEq_trans (effCompRel_assoc P Phi1Inv (d0Rel D) (colimProjRel D)) ?_
    refine effRelEq_trans (effCompRel_congr (effRelEq_refl P Phi1Inv) (colimProj_coequalizes D)) ?_
    refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P Phi1Inv (d1Rel D) (colimProjRel D))) ?_
    refine effRelEq_trans (effCompRel_congr (effRelEq_symm hd1_inv) (effRelEq_refl P (colimProjRel D))) ?_
    exact effCompRel_assoc P (d1Rel D') PhiInv (colimProjRel D)
  rcases colim_coequalizer D' (colimObj D) (isEffObj_colimObj D) _ hF'_morph hF'_coeq with
    ⟨PsiInf, hPsiInfM, hPsiInfComm, _⟩
  -- Check PhiInf ∘ PsiInf = id and PsiInf ∘ PhiInf = id via uniqueness of coequalizers
  have hLR : EffRelEq P (effCompRel P PhiInf PsiInf) (colimObj D).E := by
    rcases colim_coequalizer D (colimObj D) (isEffObj_colimObj D) (colimProjRel D) hq
      (colimProj_coequalizes D) with ⟨U, _, _, hUniq⟩
    have hId_eq : EffRelEq P (effCompRel P (colimProjRel D) (colimObj D).E) (colimProjRel D) :=
      effCompRel_id_right hq
    have hComp_eq : EffRelEq P (effCompRel P (colimProjRel D) (effCompRel P PhiInf PsiInf))
        (colimProjRel D) := by
      refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P (colimProjRel D) PhiInf PsiInf)) ?_
      refine effRelEq_trans (effCompRel_congr hPhiInfComm (effRelEq_refl P PsiInf)) ?_
      refine effRelEq_trans (effCompRel_assoc P Phi (colimProjRel D') PsiInf) ?_
      refine effRelEq_trans (effCompRel_congr (effRelEq_refl P Phi) hPsiInfComm) ?_
      refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P Phi PhiInv (colimProjRel D))) ?_
      refine effRelEq_trans (effCompRel_congr hPhiL (effRelEq_refl P (colimProjRel D))) ?_
      exact effCompRel_id_left (isEffObj_sigma0Obj D) hq
    exact effRelEq_trans
      (hUniq (effCompRel P PhiInf PsiInf) (isEffMorphism_comp hPhiInfM hPsiInfM) hComp_eq)
      (effRelEq_symm (hUniq (colimObj D).E (isEffMorphism_id (isEffObj_colimObj D)) hId_eq))
  have hRL : EffRelEq P (effCompRel P PsiInf PhiInf) (colimObj D').E := by
    rcases colim_coequalizer D' (colimObj D') (isEffObj_colimObj D') (colimProjRel D') hq'
      (colimProj_coequalizes D') with ⟨U, _, _, hUniq⟩
    have hId_eq : EffRelEq P (effCompRel P (colimProjRel D') (colimObj D').E) (colimProjRel D') :=
      effCompRel_id_right hq'
    have hComp_eq : EffRelEq P (effCompRel P (colimProjRel D') (effCompRel P PsiInf PhiInf))
        (colimProjRel D') := by
      refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P (colimProjRel D') PsiInf PhiInf)) ?_
      refine effRelEq_trans (effCompRel_congr hPsiInfComm (effRelEq_refl P PhiInf)) ?_
      refine effRelEq_trans (effCompRel_assoc P PhiInv (colimProjRel D) PhiInf) ?_
      refine effRelEq_trans (effCompRel_congr (effRelEq_refl P PhiInv) hPhiInfComm) ?_
      refine effRelEq_trans (effRelEq_symm (effCompRel_assoc P PhiInv Phi (colimProjRel D'))) ?_
      refine effRelEq_trans (effCompRel_congr hPhiR (effRelEq_refl P (colimProjRel D'))) ?_
      exact effCompRel_id_left (isEffObj_sigma0Obj D') hq'
    exact effRelEq_trans
      (hUniq (effCompRel P PsiInf PhiInf) (isEffMorphism_comp hPsiInfM hPhiInfM) hComp_eq)
      (effRelEq_symm (hUniq (colimObj D').E (isEffMorphism_id (isEffObj_colimObj D')) hId_eq))
  exact ⟨PhiInf, ⟨hPhiInfM, PsiInf, hPsiInfM, hLR, hRL⟩, hPhiInfComm, hPhiInfUniq⟩

end DirectedColimit

section Counterexample

private lemma scottNum_zero_ne_succ (P : PCA) (hnt : ∃ x y : P.A, x ≠ y) (n : Nat) :
    scottNum P 0 ≠ scottNum P (n + 1) := by
  rcases hnt with ⟨x, y, hxy⟩
  intro heq
  have hL1 : P.app (scottNum P 0) x = some (P.k1 x) := P.app_k x
  have hL2 : P.app (P.k1 x) (P.k1 y) = some x := P.app_k1 x (P.k1 y)
  have hR1 : P.app (scottNum P (n + 1)) x = some (P.s2 (idComb P) (P.k1 (scottNum P n))) :=
    P.app_k1 _ x
  have hR2 : P.app (P.s2 (idComb P) (P.k1 (scottNum P n))) (P.k1 y) = some y :=
    P.app_s2 (idComb P) (P.k1 (scottNum P n)) (P.k1 y) (P.k1 y) (scottNum P n) y
      (app_idComb P _) (P.app_k1 _ _) (P.app_k1 y _)
  rw [heq] at hL1
  have hmid : P.k1 x = P.s2 (idComb P) (P.k1 (scottNum P n)) :=
    Option.some.inj (hL1.symm.trans hR1)
  rw [hmid] at hL2
  exact hxy (Option.some.inj (hL2.symm.trans hR2))

private lemma scottNum_succ_inj (P : PCA) {m n : Nat}
    (h : scottNum P (m + 1) = scottNum P (n + 1)) : scottNum P m = scottNum P n := by
  have h1 : P.app (scottNum P (m + 1)) P.k = some (P.s2 (idComb P) (P.k1 (scottNum P m))) :=
    P.app_k1 _ P.k
  have h2 : P.app (scottNum P (n + 1)) P.k = some (P.s2 (idComb P) (P.k1 (scottNum P n))) :=
    P.app_k1 _ P.k
  rw [h] at h1
  have hmid : P.s2 (idComb P) (P.k1 (scottNum P m)) = P.s2 (idComb P) (P.k1 (scottNum P n)) :=
    Option.some.inj (h1.symm.trans h2)
  have hm : P.app (P.s2 (idComb P) (P.k1 (scottNum P m))) (idComb P) = some (scottNum P m) :=
    P.app_s2 (idComb P) (P.k1 (scottNum P m)) (idComb P) (idComb P) (scottNum P m) (scottNum P m)
      (app_idComb P _) (P.app_k1 _ _) (app_idComb P _)
  have hn : P.app (P.s2 (idComb P) (P.k1 (scottNum P n))) (idComb P) = some (scottNum P n) :=
    P.app_s2 (idComb P) (P.k1 (scottNum P n)) (idComb P) (idComb P) (scottNum P n) (scottNum P n)
      (app_idComb P _) (P.app_k1 _ _) (app_idComb P _)
  rw [hmid] at hm
  exact Option.some.inj (hm.symm.trans hn)

private lemma scottNum_inj (P : PCA) (hnt : ∃ x y : P.A, x ≠ y) :
    ∀ m n : Nat, scottNum P m = scottNum P n → m = n := by
  intro m
  induction m with
  | zero =>
    intro n hn
    cases n with
    | zero => rfl
    | succ k => exact False.elim (scottNum_zero_ne_succ P hnt k hn)
  | succ m ih =>
    intro n hn
    cases n with
    | zero => exact False.elim (scottNum_zero_ne_succ P hnt m hn.symm)
    | succ k => exact congrArg Nat.succ (ih k (scottNum_succ_inj P hn))

private def trackFin (P : PCA) (f : Nat → Nat) : Nat → P.A
  | 0 => idComb P
  | m + 1 =>
    P.s2 (P.s2 (idComb P) (P.k1 (scottNum P (f 0))))
      (P.k1 (trackFin P (fun k => f (k + 1)) m))

private lemma app_trackFin (P : PCA) (m : Nat) :
    ∀ (f : Nat → Nat) (u : Nat), u < m →
      P.app (trackFin P f m) (scottNum P u) = some (scottNum P (f u)) := by
  induction m with
  | zero => intro _ _ hu; exact False.elim (Nat.not_lt_zero _ hu)
  | succ m ih =>
    intro f u hu
    cases u with
    | zero =>
      have h1 : P.app (P.s2 (idComb P) (P.k1 (scottNum P (f 0)))) (scottNum P 0) =
          some (P.k1 (scottNum P (f 0))) :=
        P.app_s2 (idComb P) (P.k1 (scottNum P (f 0))) (scottNum P 0)
          (scottNum P 0) (scottNum P (f 0)) (P.k1 (scottNum P (f 0)))
          (app_idComb P _) (P.app_k1 _ _) (P.app_k _)
      exact P.app_s2 _ _ (scottNum P 0) _ _ (scottNum P (f 0))
        h1 (P.app_k1 _ _) (P.app_k1 _ _)
    | succ k =>
      have hk : k < m := Nat.lt_of_succ_lt_succ hu
      have h1 : P.app (P.s2 (idComb P) (P.k1 (scottNum P (f 0)))) (scottNum P (k + 1)) =
          some (P.s2 (idComb P) (P.k1 (scottNum P k))) :=
        P.app_s2 (idComb P) (P.k1 (scottNum P (f 0))) (scottNum P (k + 1))
          (scottNum P (k + 1)) (scottNum P (f 0)) (P.s2 (idComb P) (P.k1 (scottNum P k)))
          (app_idComb P _) (P.app_k1 _ _) (P.app_k1 _ _)
      have hrec : P.app (trackFin P (fun j => f (j + 1)) m) (scottNum P k) =
          some (scottNum P (f (k + 1))) := ih (fun j => f (j + 1)) k hk
      have h2 : P.app (P.s2 (idComb P) (P.k1 (scottNum P k)))
          (trackFin P (fun j => f (j + 1)) m) = some (scottNum P (f (k + 1))) :=
        P.app_s2 (idComb P) (P.k1 (scottNum P k)) _ _ (scottNum P k) (scottNum P (f (k + 1)))
          (app_idComb P _) (P.app_k1 _ _) hrec
      exact P.app_s2 _ _ (scottNum P (k + 1)) _ _ (scottNum P (f (k + 1)))
        h1 (P.app_k1 _ _) h2

private noncomputable def diagFun (P : PCA) (enum : Nat → P.A) (n : Nat) : Nat :=
  let e := n / 2
  @ite Nat (P.app (enum e) (scottNum P (2 * e)) = some (scottNum P (2 * e)))
    (Classical.propDecidable _)
    (if n % 2 = 0 then 2 * e + 1 else 2 * e)
    n

private lemma diagFun_invol (P : PCA) (enum : Nat → P.A) (n : Nat) :
    diagFun P enum (diagFun P enum n) = n := by
  unfold diagFun
  by_cases hcond : P.app (enum (n / 2)) (scottNum P (2 * (n / 2))) = some (scottNum P (2 * (n / 2)))
  · by_cases hpar : n % 2 = 0
    · have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
      have hmod : (2 * (n / 2) + 1) % 2 ≠ 0 := by omega
      simp only [hcond, hpar, ite_true, hdiv, hmod, ite_false]
      omega
    · have hdiv : (2 * (n / 2)) / 2 = n / 2 := by omega
      have hmod : (2 * (n / 2)) % 2 = 0 := by omega
      simp only [hcond, hpar, ite_true, ite_false, hdiv, hmod]
      omega
  · simp only [hcond, ite_false]

private lemma diagFun_lt (P : PCA) (enum : Nat → P.A) {m n : Nat} (hn : n < 2 * m) :
    diagFun P enum n < 2 * m := by
  unfold diagFun
  by_cases hcond : P.app (enum (n / 2)) (scottNum P (2 * (n / 2))) = some (scottNum P (2 * (n / 2)))
  · by_cases hpar : n % 2 = 0
    · simp only [hcond, hpar, ite_true]; omega
    · simp only [hcond, hpar, ite_true, ite_false]; omega
  · simp only [hcond, ite_false]; omega

private noncomputable def diagFin (P : PCA) (enum : Nat → P.A) (m : Nat)
    (u : Fin (2 * m)) : Fin (2 * m) :=
  ⟨diagFun P enum u.val, diagFun_lt P enum u.isLt⟩

private lemma isEffObj_finAsmObj (P : PCA) (m : Nat) : IsEffObj P (finAsmObj P m) := by
  refine ⟨⟨idComb P, fun u v a ⟨huv, ha⟩ => ⟨a, app_idComb P a, huv.symm, huv ▸ ha⟩⟩,
    ⟨P.k, fun u v w a b ⟨huv, ha⟩ ⟨hvw, _⟩ => ⟨P.k1 a, a, P.app_k a, P.app_k1 a b, huv.trans hvw, ha⟩⟩⟩

private lemma counterexample_part1 (P : PCA) (hnt : ∃ x y : P.A, x ≠ y)
    (henum : ∃ enum : Nat → P.A, ∀ a, ∃ n, enum n = a) :
    ∃ (h : ∀ m : Nat, Fin (2 * m) → Fin (2 * m) → Set P.A),
      (∀ m, IsEffIso P (finAsmObj P m) (finAsmObj P m) (h m)) ∧
      (∀ (m n : Nat) (hmn : m ≤ n),
        EffRelEq P
          (effCompRel P (h m) (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)))
          (effCompRel P (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)) (h n))) ∧
      (¬ ∃ H : ColimCarrier (finAsmSystem P) → ColimCarrier (finAsmSystem P) → Set P.A,
        IsEffMorphism P (colimObj (finAsmSystem P)) (colimObj (finAsmSystem P)) H ∧
        ∀ m, EffRelEq P
          (effCompRel P (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)) H)
          (effCompRel P (h m) (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)))) := by
  rcases henum with ⟨enum, hsurj⟩
  let h : ∀ m : Nat, Fin (2 * m) → Fin (2 * m) → Set P.A :=
    fun m => graphRel P (finAsmObj P m) (finAsmObj P m) (diagFin P enum m)
  have htrack : ∀ m (u v : Fin (2 * m)) (a : P.A), a ∈ (finAsmObj P m).E u v →
      ∃ b, P.app (trackFin P (diagFun P enum) (2 * m)) a = some b ∧
        b ∈ (finAsmObj P m).E (diagFin P enum m u) (diagFin P enum m v) := by
    intro m u v a ⟨huv, ha⟩
    subst huv; subst ha
    exact ⟨scottNum P (diagFun P enum u.val), app_trackFin P (2 * m) (diagFun P enum) u.val u.isLt, rfl, rfl⟩
  have hmorph : ∀ m, IsEffMorphism P (finAsmObj P m) (finAsmObj P m) (h m) :=
    fun m => isEffMorphism_graphRel (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P m)
      (diagFin P enum m) (trackFin P (diagFun P enum) (2 * m)) (htrack m)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro m
    have hcomp_id : EffRelEq P (effCompRel P (h m) (h m)) (finAsmObj P m).E := by
      have hc := effCompRel_graphRel_graphRel
        (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P m)
        (diagFin P enum m) (diagFin P enum m)
        (trackFin P (diagFun P enum) (2 * m)) (htrack m)
        (trackFin P (diagFun P enum) (2 * m)) (htrack m)
      have hfn : (fun u : (finAsmObj P m).carrier => diagFin P enum m (diagFin P enum m u)) = id := by
        funext u; exact Fin.ext (diagFun_invol P enum u.val)
      rw [hfn] at hc
      refine effRelEq_trans hc ⟨⟨sndComb P, fun u v p ⟨_, b, _, hb, hp⟩ => ⟨b, hp ▸ app_sndComb P _ b, hb⟩⟩,
        ⟨abs1 P (pairT1 P .var .var), fun u v a ha => ?_⟩⟩
      rcases ha with ⟨rfl, rfl⟩
      refine ⟨pairComb P (scottNum P u.val) (scottNum P u.val),
        app_abs1 P (pairT1 P .var .var) _ _ (eval1_pairT1 P _ _ _ .var .var rfl rfl),
        scottNum P u.val, scottNum P u.val, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hmorph m, h m, hmorph m, hcomp_id, hcomp_id⟩
  · intro m n hmn
    have htrack_incl : ∀ (u v : Fin (2 * m)) (a : P.A), a ∈ (finAsmObj P m).E u v →
        ∃ b, P.app (idComb P) a = some b ∧ b ∈ (finAsmObj P n).E (finIncl hmn u) (finIncl hmn v) := by
      intro u v a ⟨huv, ha⟩
      subst huv; subst ha
      exact ⟨scottNum P u.val, app_idComb P _, rfl, rfl⟩
    have hL := effCompRel_graphRel_graphRel
      (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P n)
      (diagFin P enum m) (finIncl hmn)
      (trackFin P (diagFun P enum) (2 * m)) (htrack m) (idComb P) htrack_incl
    have hR := effCompRel_graphRel_graphRel
      (isEffObj_finAsmObj P m) (isEffObj_finAsmObj P n) (isEffObj_finAsmObj P n)
      (finIncl hmn) (diagFin P enum n)
      (idComb P) htrack_incl (trackFin P (diagFun P enum) (2 * n)) (htrack n)
    have hfn : (fun u : (finAsmObj P m).carrier => finIncl hmn (diagFin P enum m u)) =
        (fun u : (finAsmObj P m).carrier => diagFin P enum n (finIncl hmn u)) := by
      funext u; rfl
    rw [hfn] at hL
    exact effRelEq_trans hL (effRelEq_symm hR)
  · rintro ⟨H, hHM, hHcompat⟩
    rcases hHM with ⟨_, ⟨rHR, hrHR⟩, _, _, ⟨rHTot, hrHTot⟩⟩
    let c : P.A := compComb P rHR rHTot
    have hc_tracks : ∀ u : Nat, P.app c (scottNum P u) = some (scottNum P (diagFun P enum u)) := by
      intro u
      let m := u + 1
      let uFin : Fin (2 * m) := ⟨u, by omega⟩
      let uFinX : (finAsmSystem P).X m := uFin
      have huE : scottNum P u ∈ (colimObj (finAsmSystem P)).E
          (colimIncl (finAsmSystem P) m uFin) (colimIncl (finAsmSystem P) m uFin) := by
        change scottNum P u ∈ colimE (finAsmSystem P) (Quot.mk _ ⟨m, uFinX⟩) (Quot.mk _ ⟨m, uFinX⟩)
        rw [colimE_mk_same (finAsmSystem P) uFinX uFinX]
        exact ⟨rfl, rfl⟩
      rcases hrHTot (colimIncl (finAsmSystem P) m uFin) (scottNum P u) huE with ⟨y, b, hb1, hb2⟩
      rcases hrHR (colimIncl (finAsmSystem P) m uFin) y b hb2 with ⟨d, hd1, hd2⟩
      have hp_mem : pairComb P (pairComb P (scottNum P u) (scottNum P u)) b ∈
          effCompRel P (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)) H uFin y :=
        ⟨colimIncl (finAsmSystem P) m uFin, pairComb P (scottNum P u) (scottNum P u), b,
          ⟨scottNum P u, scottNum P u, ⟨rfl, rfl⟩, huE, rfl⟩, hb2, rfl⟩
      rcases (hHcompat m).1 with ⟨rC, hrC⟩
      rcases hrC uFin y _ hp_mem with ⟨q, _, hq_mem⟩
      rcases hq_mem with ⟨vFin, q1, q2, ⟨_, b1, _, hb1_eq, rfl⟩, ⟨_, b2, _, hb2_eq, rfl⟩, rfl⟩
      rcases hb1_eq with ⟨hv_eq, _⟩
      have hy_eq : y = colimIncl (finAsmSystem P) m (diagFin P enum m uFin) := by
        rcases Quot.exists_rep y with ⟨⟨ky, yFin⟩, hy_rep⟩
        subst hy_rep
        let vFinX : (finAsmSystem P).X m := vFin
        change b2 ∈ colimE (finAsmSystem P) (Quot.mk _ ⟨m, vFinX⟩) (Quot.mk _ ⟨ky, yFin⟩) at hb2_eq
        let k := Nat.max m ky
        rw [colimE_mk (finAsmSystem P) vFinX yFin (Nat.le_max_left m ky) (Nat.le_max_right m ky)] at hb2_eq
        rcases hb2_eq with ⟨heq_fin, _⟩
        have hrel : dirRel (finAsmSystem P) ⟨ky, yFin⟩ ⟨m, diagFin P enum m uFin⟩ :=
          ⟨k, Nat.le_max_right m ky, Nat.le_max_left m ky, by rw [← heq_fin, hv_eq]⟩
        exact Quot.sound hrel
      rw [hy_eq] at hd2
      let wFin : (finAsmSystem P).X m := diagFin P enum m uFin
      have hd2' : d ∈ (finAsmSystem P).E m wFin wFin := by
        rw [← colimE_mk_same (finAsmSystem P) wFin wFin]
        exact hd2
      rcases hd2' with ⟨_, hd_eq⟩
      rw [hd_eq] at hd1
      exact app_compComb P rHR rHTot (scottNum P u) b (scottNum P (diagFun P enum u)) hb1 hd1
    rcases hsurj c with ⟨e, he⟩
    have hce := hc_tracks (2 * e)
    rw [← he] at hce
    by_cases hcond : P.app (enum e) (scottNum P (2 * e)) = some (scottNum P (2 * e))
    · have hdiag : diagFun P enum (2 * e) = 2 * e + 1 := by
        unfold diagFun
        have hdiv : (2 * e) / 2 = e := by omega
        have hmod : (2 * e) % 2 = 0 := by omega
        simp only [hdiv, hcond, ite_true, hmod]
      rw [hdiag] at hce
      have heq_num : scottNum P (2 * e) = scottNum P (2 * e + 1) :=
        Option.some.inj (hcond.symm.trans hce)
      have hnat := scottNum_inj P hnt (2 * e) (2 * e + 1) heq_num
      omega
    · have hdiag : diagFun P enum (2 * e) = 2 * e := by
        unfold diagFun
        have hdiv : (2 * e) / 2 = e := by omega
        simp only [hdiv, hcond, ite_false]
      rw [hdiag] at hce
      exact hcond hce

end Counterexample

end OMA.P_mo_448131

theorem OMA.solution : type_of% @OMA.S_mo_448131.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hnt henum
    exact OMA.P_mo_448131.counterexample_part1 P hnt henum
  · intro P I D
    refine ⟨OMA.P_mo_448131.isEffObj_colimObj D,
      OMA.P_mo_448131.isEffMorphism_colimProjRel D,
      OMA.P_mo_448131.colimProj_coequalizes D,
      fun Y hY F hF hcoeq => OMA.P_mo_448131.colim_coequalizer D Y hY F hF hcoeq⟩
  · intro P I D D' Phi Phi1 hPhi hPhi1 hd0 hd1
    exact OMA.P_mo_448131.colim_iso_of_uniform_iso D D' Phi Phi1 hPhi hPhi1 hd0 hd1
