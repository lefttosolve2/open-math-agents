/-
Constructive proof for MathOverflow #401438.
-/

import OMAStatements.S_mo_401438

open OMA.S_mo_401438

private theorem inv_inv_eq {G : Grpd} {a b : G.Obj} (f : G.Hom a b) : G.inv (G.inv f) = f := by
  calc G.inv (G.inv f)
      = G.comp (G.inv (G.inv f)) (G.comp (G.inv f) f) := by rw [G.inv_comp, G.comp_id]
    _ = G.comp (G.comp (G.inv (G.inv f)) (G.inv f)) f := (G.assoc _ _ _).symm
    _ = f := by rw [G.inv_comp, G.id_comp]

private theorem inv_unique {G : Grpd} {a b : G.Obj}
    (f : G.Hom a b) (g : G.Hom b a) (h : G.comp f g = G.id a) : g = G.inv f := by
  calc g = G.comp (G.comp (G.inv f) f) g := by rw [G.inv_comp, G.id_comp]
    _ = G.comp (G.inv f) (G.comp f g) := G.assoc _ _ _
    _ = G.inv f := by rw [h, G.comp_id]

private theorem strictPointedHom_ext {G H : PointedGrpd} {F₁ F₂ : StrictPointedHom G H}
    (hobj : F₁.obj = F₂.obj)
    (hmap : ∀ {a b} (f : G.Hom a b), HEq (F₁.map f) (F₂.map f)) : F₁ = F₂ := by
  cases F₁ with | mk F1 mp1 =>
  cases F1 with | mk o1 m1 mi1 mc1 =>
  cases F₂ with | mk F2 mp2 =>
  cases F2 with | mk o2 m2 mi2 mc2 =>
  dsimp at hobj hmap
  subst hobj
  have hm : @m1 = @m2 := by
    funext a b f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

private theorem bipointedFunctor_ext {G H K : PointedGrpd} {B₁ B₂ : BipointedFunctor G H K}
    (hobj : B₁.obj = B₂.obj)
    (hmap : ∀ {a a' b b'} (f : G.Hom a a') (g : H.Hom b b'), HEq (B₁.map f g) (B₂.map f g)) :
    B₁ = B₂ := by
  cases B₁ with | mk o1 m1 _ _ _ _ _ _ =>
  cases B₂ with | mk o2 m2 _ _ _ _ _ _ =>
  dsimp at hobj hmap
  subst hobj
  have hm : @m1 = @m2 := by
    funext a a' b b' f g
    exact eq_of_heq (hmap f g)
  subst hm
  rfl

private def laxOplaxEquiv (G H : PointedGrpd) : LaxPointedHom G H ≃ OplaxPointedHom G H where
  toFun F := ⟨F.toGrpdFunctor, H.inv F.ptHom⟩
  invFun F := ⟨F.toGrpdFunctor, H.inv F.ptHom⟩
  left_inv F := by cases F; dsimp; congr 1; exact inv_inv_eq _
  right_inv F := by cases F; dsimp; congr 1; exact inv_inv_eq _

private def laxStrongEquiv (G H : PointedGrpd) : LaxPointedHom G H ≃ StrongPointedHom G H where
  toFun F := ⟨F.toGrpdFunctor, F.ptHom, H.inv F.ptHom, H.comp_inv F.ptHom, H.inv_comp F.ptHom⟩
  invFun F := ⟨F.toGrpdFunctor, F.ptHom⟩
  left_inv F := by cases F; rfl
  right_inv F := by
    cases F with
    | mk F ptHom ptInv h1 h2 =>
      dsimp; congr 1
      exact (inv_unique ptHom ptInv h1).symm

private theorem strictPointedHom_eq_const {H K : PointedGrpd} (F : StrictPointedHom H K)
    (hobj : ∀ b, F.obj b = K.pt)
    (hmap : ∀ {b b'} (g : H.Hom b b'), F.map g = K.baseIso (hobj b) (hobj b')) :
    F = constPointedHom H K := by
  apply strictPointedHom_ext (funext hobj)
  intro b b' g
  rw [hmap g]
  have haux : ∀ (x y : K.Obj) (hx : x = K.pt) (hy : y = K.pt),
      HEq (K.baseIso hx hy) (K.id K.pt) := fun x y hx hy => by cases hx; cases hy; rfl
  exact haux (F.obj b) (F.obj b') (hobj b) (hobj b')

private def smashClosedEquiv (G H K : PointedGrpd) :
    BipointedFunctor G H K ≃ StrictPointedHom G (pointedHomGrpd H K) where
  toFun B :=
    { obj := fun a =>
        { obj := fun b => B.obj a b, map := fun g => B.map (G.id a) g
          map_id := fun b => B.map_id a b
          map_comp := fun g g' => by rw [← B.map_comp, G.id_comp]
          map_pt := B.pt_right a }
      map := fun f =>
        { app := fun b => B.map f (H.id b)
          nat := fun g => by
            calc K.comp (B.map (G.id _) g) (B.map f (H.id _))
                = B.map (G.comp (G.id _) f) (H.comp g (H.id _)) := (B.map_comp _ _ _ _).symm
              _ = B.map f g := by rw [G.id_comp, H.comp_id]
              _ = B.map (G.comp f (G.id _)) (H.comp (H.id _) g) := by rw [G.comp_id, H.id_comp]
              _ = K.comp (B.map f (H.id _)) (B.map (G.id _) g) := B.map_comp _ _ _ _
          app_pt := B.map_pt_right f }
      map_id := fun a => by
        show StrictPointedNatIso.mk _ _ _ = StrictPointedNatIso.mk _ _ _
        congr 1; funext b; exact B.map_id a b
      map_comp := fun f f' => by
        show StrictPointedNatIso.mk _ _ _ = StrictPointedNatIso.mk _ _ _
        congr 1; funext b; rw [← B.map_comp, H.id_comp]
      map_pt := strictPointedHom_eq_const _ B.pt_left B.map_pt_left }
  invFun Φ :=
    { obj := fun a b => (Φ.obj a).obj b
      map := fun f g => K.comp ((Φ.obj _).map g) ((Φ.map f).app _)
      map_id := fun a b => by rw [(Φ.obj a).map_id, Φ.map_id]; exact K.id_comp (K.id _)
      map_comp := fun f f' g g' => by
        rw [(Φ.obj _).map_comp, Φ.map_comp]; dsimp [pointedHomGrpd]
        rw [K.assoc, ← K.assoc ((Φ.obj _).map g'), (Φ.map f).nat g', K.assoc, ← K.assoc]
      pt_left := fun b => congrArg (fun F : StrictPointedHom H K => F.obj b) Φ.map_pt
      pt_right := fun a => (Φ.obj a).map_pt
      map_pt_left := fun {b b'} g => by
        have hid : (Φ.map (G.id G.pt)).app b' = K.id ((Φ.obj G.pt).obj b') := by rw [Φ.map_id]; rfl
        rw [hid, K.comp_id]
        have haux : ∀ (F : StrictPointedHom H K) (hF : F = constPointedHom H K),
            F.map g = K.baseIso (congrArg (fun F' : StrictPointedHom H K => F'.obj b) hF)
                                (congrArg (fun F' : StrictPointedHom H K => F'.obj b') hF) := by
          intro F hF; cases hF; rfl
        exact haux (Φ.obj G.pt) Φ.map_pt
      map_pt_right := fun f => by rw [(Φ.obj _).map_id, K.id_comp]; exact (Φ.map f).app_pt }
  left_inv B := by
    apply bipointedFunctor_ext
    · rfl
    intro a a' b b' f g
    apply heq_of_eq
    dsimp
    rw [← B.map_comp, G.id_comp, H.comp_id]
  right_inv Φ := by
    have hobj : ∀ a,
        (StrictPointedHom.mk
          (GrpdFunctor.mk (fun b => (Φ.obj a).obj b)
            (fun g => K.comp ((Φ.obj a).map g) ((Φ.map (G.id a)).app _))
            (fun b => by rw [(Φ.obj a).map_id, Φ.map_id]; exact K.id_comp (K.id _))
            (fun g g' => by
              rw [(Φ.obj a).map_comp, ← K.assoc]
              have hid : ∀ b, (Φ.map (G.id a)).app b = K.id ((Φ.obj a).obj b) := fun b => by rw [Φ.map_id]; rfl
              rw [hid, hid, K.comp_id, K.comp_id, K.comp_id]))
          (Φ.obj a).map_pt : StrictPointedHom H K) = Φ.obj a := by
      intro a
      apply strictPointedHom_ext
      · rfl
      intro b b' g
      apply heq_of_eq
      dsimp
      have hid : (Φ.map (G.id a)).app b' = K.id ((Φ.obj a).obj b') := by rw [Φ.map_id]; rfl
      rw [hid, K.comp_id]
    apply strictPointedHom_ext (funext hobj)
    intro a a' f
    have happ : ∀ b, K.comp ((Φ.obj a).map (H.id b)) ((Φ.map f).app b) = (Φ.map f).app b :=
      fun b => by rw [(Φ.obj a).map_id, K.id_comp]
    have haux : ∀ (F₁ F₂ : StrictPointedHom H K) (h₁ : F₁ = Φ.obj a) (h₂ : F₂ = Φ.obj a')
        (α : StrictPointedNatIso F₁ F₂),
        (∀ b, HEq (α.app b) ((Φ.map f).app b)) → HEq α (Φ.map f) := by
      intro F₁ F₂ h₁ h₂ α hα
      subst h₁; subst h₂
      apply heq_of_eq
      cases α; cases hmf : Φ.map f
      congr 1; funext b
      have hb := hα b
      rw [hmf] at hb
      exact eq_of_heq hb
    exact haux _ _ (hobj a) (hobj a') _ (fun b => heq_of_eq (happ b))

private def smashSymmEquiv (G H K : PointedGrpd) : BipointedFunctor G H K ≃ BipointedFunctor H G K where
  toFun B := ⟨fun b a => B.obj a b, fun g f => B.map f g, fun b a => B.map_id a b,
    fun g g' f f' => B.map_comp f f' g g', B.pt_right, B.pt_left, B.map_pt_right, B.map_pt_left⟩
  invFun B := ⟨fun a b => B.obj b a, fun f g => B.map g f, fun a b => B.map_id b a,
    fun f f' g g' => B.map_comp g g' f f', B.pt_right, B.pt_left, B.map_pt_right, B.map_pt_left⟩
  left_inv B := by cases B; rfl
  right_inv B := by cases B; rfl

private def s0LeftUnitEquiv (G K : PointedGrpd) : BipointedFunctor s0Grpd G K ≃ StrictPointedHom G K where
  toFun B := ⟨⟨fun x => B.obj true x, fun g => B.map ⟨rfl⟩ g, fun x => B.map_id true x,
    fun g g' => B.map_comp ⟨rfl⟩ ⟨rfl⟩ g g'⟩, B.pt_right true⟩
  invFun F :=
    { obj := fun b x => match b with | false => K.pt | true => F.obj x
      map := fun {a _ _ _} f g => by cases f with | up hf => subst hf; cases a with | false => exact K.id K.pt | true => exact F.map g
      map_id := fun a x => by cases a with | false => rfl | true => exact F.map_id x
      map_comp := fun {a _ _ _ _ _} f f' g g' => by
        cases f with | up hf => cases f' with | up hf' =>
        subst hf; subst hf'; cases a with | false => exact (K.id_comp (K.id K.pt)).symm | true => exact F.map_comp g g'
      pt_left := fun _ => rfl
      pt_right := fun a => by cases a with | false => rfl | true => exact F.map_pt
      map_pt_left := fun _ => rfl
      map_pt_right := fun {a _} f => by
        rcases f with ⟨rfl⟩
        cases a with
        | false => rfl
        | true =>
          rw [F.map_id]
          have haux : ∀ (x : K.Obj) (hx : x = K.pt), K.id x = K.baseIso hx hx :=
            fun x hx => by cases hx; rfl
          exact haux (F.obj G.pt) F.map_pt }
  left_inv B := by
    have hobj : (fun b x => match b with | false => K.pt | true => B.obj true x) = B.obj := by
      funext b x; cases b with | false => exact (B.pt_left x).symm | true => rfl
    apply bipointedFunctor_ext hobj
    intro a a' x x' f g
    rcases f with ⟨rfl⟩
    cases a with
    | false =>
      dsimp
      have hmp : B.map ({ down := rfl } : s0Grpd.Hom false false) g = K.baseIso (B.pt_left x) (B.pt_left x') :=
        B.map_pt_left g
      rw [hmp]
      have haux : ∀ (u v : K.Obj) (hu : u = K.pt) (hv : v = K.pt),
          HEq (K.id K.pt) (K.baseIso hu hv) := fun u v hu hv => by cases hu; cases hv; rfl
      exact haux (B.obj false x) (B.obj false x') (B.pt_left x) (B.pt_left x')
    | true => rfl
  right_inv F := by cases F; rfl

private def s0RepEquiv (G : PointedGrpd) : StrictPointedHom s0Grpd G ≃ G.Obj where
  toFun F := F.obj true
  invFun x :=
    { obj := fun b => match b with | false => G.pt | true => x
      map := fun {a _} f => by cases f with | up hf => subst hf; cases a <;> exact G.id _
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a _ _} f f' => by
        cases f with | up hf => cases f' with | up hf' =>
        subst hf; subst hf'; cases a <;> exact (G.id_comp (G.id _)).symm
      map_pt := rfl }
  left_inv F := by
    have hobj : (fun b => match b with | false => G.pt | true => F.obj true) = F.obj := by
      funext b; cases b with | false => exact F.map_pt.symm | true => rfl
    apply strictPointedHom_ext hobj
    intro a a' f
    rcases f with ⟨rfl⟩
    cases a with
    | false =>
      dsimp
      have hmid : F.map ({ down := rfl } : s0Grpd.Hom false false) = G.id (F.obj false) :=
        F.map_id false
      rw [hmid]
      have haux : ∀ (u : G.Obj) (hu : u = G.pt), HEq (G.id G.pt) (G.id u) :=
        fun u hu => by cases hu; rfl
      exact haux (F.obj false) F.map_pt
    | true =>
      dsimp
      exact heq_of_eq (F.map_id true).symm
  right_inv _ := rfl

private theorem strictify_strong (G H : PointedGrpd)
    (hdec : ∀ x : G.Obj, Decidable (x = G.pt)) (F : StrongPointedHom G H) :
    ∃ F' : StrictPointedHom G H, Nonempty (GrpdNatIso F.toGrpdFunctor F'.toGrpdFunctor) := by
  let obj' : G.Obj → H.Obj := fun x => match hdec x with | isTrue _ => H.pt | isFalse _ => F.obj x
  let α : ∀ x, H.Hom (F.obj x) (obj' x) := fun x => by
    dsimp only [obj']
    cases hdec x with
    | isTrue hx => subst hx; exact F.ptInv
    | isFalse _ => exact H.id (F.obj x)
  let αInv : ∀ x, H.Hom (obj' x) (F.obj x) := fun x => by
    dsimp only [obj']
    cases hdec x with
    | isTrue hx => subst hx; exact F.ptHom
    | isFalse _ => exact H.id (F.obj x)
  have hα_left : ∀ x, H.comp (αInv x) (α x) = H.id (obj' x) := fun x => by
    dsimp only [obj', α, αInv]; cases hdec x with | isTrue hx => subst hx; exact F.pt_hom_inv | isFalse _ => exact H.id_comp _
  have hα_right : ∀ x, H.comp (α x) (αInv x) = H.id (F.obj x) := fun x => by
    dsimp only [obj', α, αInv]; cases hdec x with | isTrue hx => subst hx; exact F.pt_inv_hom | isFalse _ => exact H.id_comp _
  let F' : StrictPointedHom G H :=
    { obj := obj', map := fun {a b} f => H.comp (αInv a) (H.comp (F.map f) (α b))
      map_id := fun a => by rw [F.map_id, H.id_comp, hα_left]
      map_comp := fun {a b c} f g => by
        calc H.comp (αInv a) (H.comp (F.map (G.comp f g)) (α c))
            = H.comp (αInv a) (H.comp (H.comp (F.map f) (F.map g)) (α c)) := by rw [F.map_comp]
          _ = H.comp (αInv a) (H.comp (H.comp (F.map f) (H.id (F.obj b))) (H.comp (F.map g) (α c))) := by
              rw [H.comp_id, H.assoc]
          _ = H.comp (αInv a) (H.comp (H.comp (F.map f) (H.comp (α b) (αInv b))) (H.comp (F.map g) (α c))) := by
              rw [hα_right b]
          _ = H.comp (H.comp (αInv a) (H.comp (F.map f) (α b))) (H.comp (αInv b) (H.comp (F.map g) (α c))) := by
              simp only [H.assoc]
      map_pt := by dsimp only [obj']; cases hdec G.pt with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl) }
  exact ⟨F', ⟨{ app := α, nat := fun f => by dsimp only [F']; rw [← H.assoc, ← H.assoc, hα_right, H.id_comp] }⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_401438.main :=
  ⟨fun G H => ⟨⟨laxOplaxEquiv G H⟩, ⟨laxStrongEquiv G H⟩⟩,
   fun G H K => ⟨⟨smashClosedEquiv G H K⟩, ⟨smashSymmEquiv G H K⟩⟩,
   fun G K => ⟨⟨s0LeftUnitEquiv G K⟩, ⟨(smashSymmEquiv G s0Grpd K).trans (s0LeftUnitEquiv G K)⟩, ⟨s0RepEquiv G⟩⟩,
   strictify_strong⟩
