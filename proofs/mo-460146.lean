import OMAStatements.S_mo_460146

namespace OMA.P_mo_460146

open OMA.S_mo_460146

private theorem pshHom_ext {C : SmallCat} {X Y : PSh C} {u v : PShHom X Y}
    (h : ∀ c x, u.app c x = v.app c x) : u = v := by
  cases u
  cases v
  congr
  funext c x
  exact h c x

private theorem coPShHom_ext {C : SmallCat} {A B : CoPSh C} {u v : CoPShHom A B}
    (h : ∀ c a, u.app c a = v.app c a) : u = v := by
  cases u
  cases v
  congr
  funext c a
  exact h c a

private theorem profHom_ext {C : SmallCat} {P Q : Prof C} {p q : ProfHom P Q}
    (h : ∀ d c x, p.app d c x = q.app d c x) : p = q := by
  cases p
  cases q
  congr
  funext d c x
  exact h d c x

private theorem adjHom_ext {C : SmallCat} {A1 A2 : PShCoPShAdj C} {φ ψ : AdjHom A1 A2}
    (hα : ∀ X, φ.alpha X = ψ.alpha X) (hβ : ∀ A, φ.beta A = ψ.beta A) : φ = ψ := by
  cases φ
  cases ψ
  congr
  · funext X
    exact hα X
  · funext A
    exact hβ A

private theorem adjIso_ext {C : SmallCat} {A1 A2 : PShCoPShAdj C} {ψ1 ψ2 : AdjIso A1 A2}
    (hto : ψ1.to = ψ2.to) (hinv : ψ1.inv = ψ2.inv) : ψ1 = ψ2 := by
  cases ψ1
  cases ψ2
  cases hto
  cases hinv
  rfl

private def pshYoneda {C : SmallCat} (X : PSh C) (d : C.Obj) (x : X.obj d) :
    PShHom (yoneda C d) X where
  app := fun _ h => X.map h x
  naturality := fun f h => (X.map_comp f h x).symm

private def coPShYoneda {C : SmallCat} (A : CoPSh C) (c : C.Obj) (a : A.obj c) :
    CoPShHom (coyoneda C c) A where
  app := fun _ h => A.map h a
  naturality := fun f h => (A.map_comp h f a).symm

private theorem pshComp_yoneda {C : SmallCat} {X Y : PSh C} (u : PShHom X Y)
    (d : C.Obj) (x : X.obj d) :
    pshComp (pshYoneda X d x) u = pshYoneda Y d (u.app d x) := by
  apply pshHom_ext
  intro e h
  exact (u.naturality h x).symm

private theorem coPShComp_yoneda {C : SmallCat} {A B : CoPSh C} (v : CoPShHom A B)
    (c : C.Obj) (a : A.obj c) :
    coPShComp (coPShYoneda A c a) v = coPShYoneda B c (v.app c a) := by
  apply coPShHom_ext
  intro e h
  exact (v.naturality h a).symm

private theorem coPShYoneda_coyoneda {C : SmallCat} {d c : C.Obj} (h : C.Hom d c) :
    coPShYoneda (coyoneda C d) c h = coyonedaMap C h := by
  apply coPShHom_ext
  intro e k
  rfl

private theorem pshYoneda_yoneda {C : SmallCat} {d c : C.Obj} (h : C.Hom d c) :
    pshYoneda (yoneda C c) d h = yonedaMap C h := by
  apply pshHom_ext
  intro e k
  rfl

private theorem homEquiv_symm_nat_left {C : SmallCat} (A : PShCoPShAdj C)
    {X' X : PSh C} (B : CoPSh C) (u : PShHom X' X) (g : PShHom X (A.Spec B)) :
    (A.homEquiv X' B).symm (pshComp u g) =
      coPShComp ((A.homEquiv X B).symm g) (A.O_map u) := by
  apply (A.homEquiv X' B).injective
  rw [(A.homEquiv X' B).apply_symm_apply]
  rw [A.homEquiv_nat_left B u ((A.homEquiv X B).symm g)]
  rw [(A.homEquiv X B).apply_symm_apply]

private theorem homEquiv_symm_nat_right {C : SmallCat} (A : PShCoPShAdj C)
    (X : PSh C) {B' B : CoPSh C} (v : CoPShHom B' B) (g : PShHom X (A.Spec B)) :
    (A.homEquiv X B').symm (pshComp g (A.Spec_map v)) =
      coPShComp v ((A.homEquiv X B).symm g) := by
  apply (A.homEquiv X B').injective
  rw [(A.homEquiv X B').apply_symm_apply]
  rw [A.homEquiv_nat_right X v ((A.homEquiv X B).symm g)]
  rw [(A.homEquiv X B).apply_symm_apply]

/-- Construct the adjunction morphism `isbellAdj C → A` induced by `θ : YonedaComp A`. -/
private def mkAdjHom {C : SmallCat} (A : PShCoPShAdj C) (θ : YonedaComp A) :
    AdjHom (isbellAdj C) A where
  alpha := fun X =>
    { app := fun c u =>
        ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)
      naturality := fun {c d} f u => by
        change PShHom X (yoneda C c) at u
        have hcomp : pshComp (pshComp u (yonedaMap C f)) (θ.app d) =
            pshComp (pshComp u (θ.app c)) (A.Spec_map (coyonedaMap C f)) := by
          apply pshHom_ext
          intro e x
          have hn := congrArg (fun w => w.app e (u.app e x)) (θ.naturality f)
          exact hn.symm
        have hsym := homEquiv_symm_nat_right A X (coyonedaMap C f) (pshComp u (θ.app c))
        have h1 : ((A.homEquiv X (coyoneda C d)).symm (pshComp (pshComp u (yonedaMap C f)) (θ.app d))).app d (C.id d) =
            ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app d (C.comp f (C.id d)) := by
          rw [hcomp, hsym]
          rfl
        have hnat := ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).naturality f (C.id c)
        have h2 : (A.O X).map f (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)) =
            ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app d (C.comp (C.id c) f) := hnat
        change (A.O X).map f (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)) =
            ((A.homEquiv X (coyoneda C d)).symm (pshComp (pshComp u (yonedaMap C f)) (θ.app d))).app d (C.id d)
        rw [h2, h1, C.id_comp, C.comp_id] }
  alpha_nat := fun {X Y} u => by
    apply coPShHom_ext
    intro c v
    have hcomp : pshComp (pshComp u v) (θ.app c) = pshComp u (pshComp v (θ.app c)) := rfl
    have hsym := homEquiv_symm_nat_left A (coyoneda C c) u (pshComp v (θ.app c))
    dsimp [coPShComp, isbellAdj]
    rw [hcomp, hsym]
    rfl
  beta := fun B =>
    { app := fun d v => (A.Spec_map v).app d ((θ.app d).app d (C.id d))
      naturality := fun {d' d} f v => by
        dsimp [isbellAdj]
        have hnat := (A.Spec_map v).naturality f ((θ.app d).app d (C.id d))
        rw [hnat]
        have hcomp : A.Spec_map (coPShComp v (coyonedaMap C f)) =
            pshComp (A.Spec_map (coyonedaMap C f)) (A.Spec_map v) :=
          A.Spec_map_comp v (coyonedaMap C f)
        have hval := congrArg (fun w => w.app d' ((θ.app d').app d' (C.id d'))) hcomp
        rw [hval]
        dsimp [pshComp]
        congr 1
        have hθ := congrArg (fun w => w.app d' (C.id d')) (θ.naturality f)
        dsimp [pshComp, yonedaMap] at hθ
        rw [hθ, C.id_comp]
        have hnat2 := (θ.app d).naturality f (C.id d)
        dsimp [yoneda] at hnat2
        rw [hnat2, C.comp_id] }
  beta_nat := fun {B D} v => by
    apply pshHom_ext
    intro d w
    dsimp [pshComp, isbellAdj]
    have h := congrArg (fun u => u.app d ((θ.app d).app d (C.id d))) (A.Spec_map_comp v w)
    exact h
  mate := fun X B f => by
    apply pshHom_ext
    intro d x
    let αX : CoPShHom ((isbellAdj C).O X) (A.O X) :=
      { app := fun c u =>
          ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)
        naturality := fun {c e} g u => by
          change PShHom X (yoneda C c) at u
          have hcomp : pshComp (pshComp u (yonedaMap C g)) (θ.app e) =
              pshComp (pshComp u (θ.app c)) (A.Spec_map (coyonedaMap C g)) := by
            apply pshHom_ext
            intro y z
            exact (congrArg (fun w => w.app y (u.app y z)) (θ.naturality g)).symm
          have hsym := homEquiv_symm_nat_right A X (coyonedaMap C g) (pshComp u (θ.app c))
          have h1 : ((A.homEquiv X (coyoneda C e)).symm (pshComp (pshComp u (yonedaMap C g)) (θ.app e))).app e (C.id e) =
              ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app e (C.comp g (C.id e)) := by
            rw [hcomp, hsym]
            rfl
          have hnat := ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).naturality g (C.id c)
          have h2 : (A.O X).map g (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)) =
              ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app e (C.comp (C.id c) g) := hnat
          change (A.O X).map g (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.app c))).app c (C.id c)) =
              ((A.homEquiv X (coyoneda C e)).symm (pshComp (pshComp u (yonedaMap C g)) (θ.app e))).app e (C.id e)
          rw [h2, h1, C.id_comp, C.comp_id] }
    change (A.homEquiv X B (coPShComp f αX)).app d x =
        (A.Spec_map (((isbellAdj C).homEquiv X B f).app d x)).app d ((θ.app d).app d (C.id d))
    have h1 : (A.homEquiv X B (coPShComp f αX)).app d x =
        (pshComp (pshYoneda X d x) (A.homEquiv X B (coPShComp f αX))).app d (C.id d) := by
      dsimp [pshComp, pshYoneda]
      rw [X.map_id]
    rw [h1, ← A.homEquiv_nat_left B (pshYoneda X d x) (coPShComp f αX)]
    let v : CoPShHom B (coyoneda C d) := ((isbellAdj C).homEquiv X B f).app d x
    have hEq : coPShComp (coPShComp f αX) (A.O_map (pshYoneda X d x)) =
        coPShComp v ((A.homEquiv (yoneda C d) (coyoneda C d)).symm (θ.app d)) := by
      apply coPShHom_ext
      intro c b
      dsimp [coPShComp, αX, v, isbellAdj]
      have hsymL := homEquiv_symm_nat_left A (coyoneda C c) (pshYoneda X d x)
        (pshComp (f.app c b) (θ.app c))
      have hL : (A.O_map (pshYoneda X d x)).app c
            (((A.homEquiv X (coyoneda C c)).symm (pshComp (f.app c b) (θ.app c))).app c (C.id c)) =
          ((A.homEquiv (yoneda C d) (coyoneda C c)).symm
            (pshComp (pshYoneda X d x) (pshComp (f.app c b) (θ.app c)))).app c (C.id c) := by
        rw [hsymL]
        rfl
      rw [hL]
      have hmid : pshComp (pshYoneda X d x) (pshComp (f.app c b) (θ.app c)) =
          pshComp (θ.app d) (A.Spec_map (coyonedaMap C ((f.app c b).app d x))) := by
        apply pshHom_ext
        intro e k
        dsimp [pshComp, pshYoneda]
        have hnatf := (f.app c b).naturality k x
        dsimp [yoneda] at hnatf
        rw [← hnatf]
        have hθ := congrArg (fun w => w.app e k) (θ.naturality ((f.app c b).app d x))
        dsimp [pshComp, yonedaMap] at hθ
        exact hθ.symm
      rw [hmid]
      have hsymR := homEquiv_symm_nat_right A (yoneda C d)
        (coyonedaMap C ((f.app c b).app d x)) (θ.app d)
      rw [hsymR]
      let m : C.Hom d c := (f.app c b).app d x
      exact congrArg (((A.homEquiv (yoneda C d) (coyoneda C d)).symm (θ.app d)).app c) (C.comp_id m)
    rw [hEq, A.homEquiv_nat_right (yoneda C d) v ((A.homEquiv (yoneda C d) (coyoneda C d)).symm (θ.app d))]
    rw [(A.homEquiv (yoneda C d) (coyoneda C d)).apply_symm_apply]
    rfl

private theorem mkAdjHom_restrict {C : SmallCat} (A : PShCoPShAdj C) (θ : YonedaComp A)
    (c : C.Obj) :
    pshComp ((isbellUnit C).app c) ((mkAdjHom A θ).beta (coyoneda C c)) = θ.app c := by
  apply pshHom_ext
  intro d h
  change C.Hom d c at h
  dsimp [pshComp, isbellUnit, mkAdjHom]
  have hθ := congrArg (fun w => w.app d (C.id d)) (θ.naturality h)
  dsimp [pshComp, yonedaMap] at hθ
  rw [hθ, C.id_comp]

private theorem adjHom_unique_from_unit {C : SmallCat} {A : PShCoPShAdj C}
    {φ ψ : AdjHom (isbellAdj C) A}
    (h : ∀ c, pshComp ((isbellUnit C).app c) (φ.beta (coyoneda C c)) =
      pshComp ((isbellUnit C).app c) (ψ.beta (coyoneda C c))) :
    φ = ψ := by
  have hβ : ∀ B : CoPSh C, φ.beta B = ψ.beta B := by
    intro B
    apply pshHom_ext
    intro d v
    have hnat1 := congrArg (fun w => w.app d (coyonedaMap C (C.id d))) (φ.beta_nat v)
    have hnat2 := congrArg (fun w => w.app d (coyonedaMap C (C.id d))) (ψ.beta_nat v)
    dsimp [pshComp, isbellAdj] at hnat1 hnat2
    have hv : coPShComp v (coyonedaMap C (C.id d)) = v := by
      apply coPShHom_ext
      intro c b
      dsimp [coPShComp, coyonedaMap]
      exact C.id_comp _
    rw [hv] at hnat1 hnat2
    rw [hnat1, hnat2]
    congr 1
    have hc := congrArg (fun w => w.app d (C.id d)) (h d)
    exact hc
  have hα : ∀ X : PSh C, φ.alpha X = ψ.alpha X := by
    intro X
    apply coPShHom_ext
    intro c u
    have h1 := φ.mate X (coyoneda C c) (coPShYoneda ((isbellAdj C).O X) c u)
    have h2 := ψ.mate X (coyoneda C c) (coPShYoneda ((isbellAdj C).O X) c u)
    rw [hβ (coyoneda C c)] at h1
    have heq := (A.homEquiv X (coyoneda C c)).injective (h1.trans h2.symm)
    have hev := congrArg (fun w => w.app c (C.id c)) heq
    dsimp [coPShComp, coPShYoneda] at hev
    rw [((isbellAdj C).O X).map_id] at hev
    exact hev
  exact adjHom_ext hα hβ

private theorem universal_initiality (C : SmallCat) (A : PShCoPShAdj C) (θ : YonedaComp A) :
    ∃! φ : AdjHom (isbellAdj C) A,
      ∀ c : C.Obj, pshComp ((isbellUnit C).app c) (φ.beta (coyoneda C c)) = θ.app c := by
  refine ⟨mkAdjHom A θ, mkAdjHom_restrict A θ, ?_⟩
  intro ψ hψ
  apply adjHom_unique_from_unit
  intro c
  rw [hψ c, mkAdjHom_restrict A θ c]

private def profHomToYonedaComp {C : SmallCat} {A : PShCoPShAdj C}
    (p : ProfHom (homProf C) (adjProf A)) : YonedaComp A where
  app := fun c =>
    { app := fun d h => p.app d c h
      naturality := fun f h => p.nat_left f h }
  naturality := fun f => by
    apply pshHom_ext
    intro d h
    exact p.nat_right f h

private theorem universal_profunctor (C : SmallCat) (A : PShCoPShAdj C)
    (p : ProfHom (homProf C) (adjProf A)) :
    ∃! φ : AdjHom (isbellAdj C) A, adjHomToProfHom φ = p := by
  let θ := profHomToYonedaComp p
  refine ⟨mkAdjHom A θ, ?_, ?_⟩
  · apply profHom_ext
    intro d c h
    have hr := congrArg (fun w => w.app d h) (mkAdjHom_restrict A θ c)
    exact hr
  · intro ψ hψ
    apply adjHom_unique_from_unit
    intro c
    apply pshHom_ext
    intro d h
    have h1 := congrArg (fun q => q.app d c h) hψ
    have h2 := congrArg (fun w => w.app d h) (mkAdjHom_restrict A θ c)
    exact h1.trans h2.symm

/-- Construct the inverse adjunction morphism `A → isbellAdj C` from `θ : YonedaIso A`. -/
private def mkAdjHomInv {C : SmallCat} (A : PShCoPShAdj C) (θ : YonedaIso A) :
    AdjHom A (isbellAdj C) where
  alpha := fun X =>
    { app := fun c t =>
        pshComp (A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c t)) (θ.inv c)
      naturality := fun {c d} f t => by
        apply pshHom_ext
        intro e x
        dsimp [isbellAdj, pshComp]
        have hco : coPShYoneda (A.O X) d ((A.O X).map f t) =
            coPShComp (coyonedaMap C f) (coPShYoneda (A.O X) c t) := by
          apply coPShHom_ext
          intro y k
          dsimp [coPShYoneda, coPShComp, coyonedaMap]
          exact ((A.O X).map_comp f k t).symm
        rw [hco, A.homEquiv_nat_right X (coyonedaMap C f) (coPShYoneda (A.O X) c t)]
        dsimp [pshComp]
        -- Naturality of θ.inv along f:
        have hinv_nat : pshComp (A.Spec_map (coyonedaMap C f)) (θ.inv d) =
            pshComp (θ.inv c) (yonedaMap C f) := by
          have h1 : pshComp (θ.to.app c) (pshComp (A.Spec_map (coyonedaMap C f)) (θ.inv d)) =
              yonedaMap C f := by
            have hassoc : pshComp (θ.to.app c) (pshComp (A.Spec_map (coyonedaMap C f)) (θ.inv d)) =
                pshComp (pshComp (θ.to.app c) (A.Spec_map (coyonedaMap C f))) (θ.inv d) := rfl
            rw [hassoc, θ.to.naturality f]
            have hassoc2 : pshComp (pshComp (yonedaMap C f) (θ.to.app d)) (θ.inv d) =
                pshComp (yonedaMap C f) (pshComp (θ.to.app d) (θ.inv d)) := rfl
            rw [hassoc2, θ.left_inv d]
            rfl
          apply pshHom_ext
          intro y z
          have hr := congrArg (fun w => w.app y z) (θ.right_inv c)
          dsimp [pshComp, pshId] at hr
          have h1' := congrArg (fun w => w.app y ((θ.inv c).app y z)) h1
          dsimp [pshComp] at h1'
          rw [hr] at h1'
          exact h1'
        have hres := congrArg (fun w => w.app e ((A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c t)).app e x)) hinv_nat
        exact hres.symm }
  alpha_nat := fun {X Y} u => by
    apply coPShHom_ext
    intro c t
    apply pshHom_ext
    intro e x
    dsimp [coPShComp, isbellAdj, pshComp]
    have hco : coPShYoneda (A.O X) c ((A.O_map u).app c t) =
        coPShComp (coPShYoneda (A.O Y) c t) (A.O_map u) :=
      (coPShComp_yoneda (A.O_map u) c t).symm
    rw [hco, A.homEquiv_nat_left (coyoneda C c) u (coPShYoneda (A.O Y) c t)]
    rfl
  beta := fun B =>
    { app := fun d s =>
        { app := fun c b => (θ.inv c).app d ((A.Spec_map (coPShYoneda B c b)).app d s)
          naturality := fun {c e} f b => by
            have hco : coPShYoneda B e (B.map f b) =
                coPShComp (coyonedaMap C f) (coPShYoneda B c b) := by
              apply coPShHom_ext
              intro y k
              dsimp [coPShYoneda, coPShComp, coyonedaMap]
              exact (B.map_comp f k b).symm
            have hsp : (A.Spec_map (coPShYoneda B e (B.map f b))).app d s =
                (A.Spec_map (coyonedaMap C f)).app d ((A.Spec_map (coPShYoneda B c b)).app d s) := by
              rw [hco, A.Spec_map_comp]
              rfl
            change C.comp ((θ.inv c).app d ((A.Spec_map (coPShYoneda B c b)).app d s)) f =
              (θ.inv e).app d ((A.Spec_map (coPShYoneda B e (B.map f b))).app d s)
            rw [hsp]
            -- Naturality of θ.inv along f:
            have h1 : pshComp (θ.to.app c) (pshComp (A.Spec_map (coyonedaMap C f)) (θ.inv e)) =
                yonedaMap C f := by
              have ha : pshComp (θ.to.app c) (pshComp (A.Spec_map (coyonedaMap C f)) (θ.inv e)) =
                  pshComp (pshComp (θ.to.app c) (A.Spec_map (coyonedaMap C f))) (θ.inv e) := rfl
              rw [ha, θ.to.naturality f]
              have ha2 : pshComp (pshComp (yonedaMap C f) (θ.to.app e)) (θ.inv e) =
                  pshComp (yonedaMap C f) (pshComp (θ.to.app e) (θ.inv e)) := rfl
              rw [ha2, θ.left_inv e]
              rfl
            let z := (A.Spec_map (coPShYoneda B c b)).app d s
            have hr := congrArg (fun w => w.app d z) (θ.right_inv c)
            dsimp [pshComp, pshId] at hr
            have h1' := congrArg (fun w => w.app d ((θ.inv c).app d z)) h1
            dsimp [pshComp, yonedaMap] at h1'
            rw [hr] at h1'
            exact h1'.symm }
      naturality := fun {d' d} f s => by
        apply coPShHom_ext
        intro c b
        dsimp [isbellAdj, coPShComp, coyonedaMap]
        have hnat1 := (θ.inv c).naturality f ((A.Spec_map (coPShYoneda B c b)).app d s)
        have hnat2 := (A.Spec_map (coPShYoneda B c b)).naturality f s
        dsimp [yoneda] at hnat1
        rw [hnat1, hnat2] }
  beta_nat := fun {B D} v => by
    apply pshHom_ext
    intro d s
    apply coPShHom_ext
    intro c b
    dsimp [pshComp, isbellAdj, coPShComp]
    have hco : coPShYoneda D c (v.app c b) = coPShComp (coPShYoneda B c b) v :=
      (coPShComp_yoneda v c b).symm
    rw [hco, A.Spec_map_comp (coPShYoneda B c b) v]
    rfl
  mate := fun X B f => by
    apply pshHom_ext
    intro d x
    apply coPShHom_ext
    intro c b
    change (θ.inv c).app d ((A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c (f.app c b))).app d x) =
        (θ.inv c).app d ((A.Spec_map (coPShYoneda B c b)).app d ((A.homEquiv X B f).app d x))
    have hco : coPShYoneda (A.O X) c (f.app c b) = coPShComp (coPShYoneda B c b) f :=
      (coPShComp_yoneda f c b).symm
    rw [hco, A.homEquiv_nat_right X (coPShYoneda B c b) f]
    rfl

private def mkAdjIso_from_yonedaIso {C : SmallCat} (A : PShCoPShAdj C) (θ : YonedaIso A) :
    AdjIso (isbellAdj C) A where
  to := mkAdjHom A θ.to
  inv := mkAdjHomInv A θ
  alpha_left_inv := fun X => by
    apply coPShHom_ext
    intro c u
    change PShHom X (yoneda C c) at u
    apply pshHom_ext
    intro d x
    change (θ.inv c).app d
        ((A.homEquiv X (coyoneda C c)
          (coPShYoneda (A.O X) c
            (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app c (C.id c)))).app d x) =
      u.app d x
    have hco : coPShYoneda (A.O X) c
          (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app c (C.id c)) =
        (A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c)) := by
      apply coPShHom_ext
      intro e h
      change C.Hom c e at h
      change (A.O X).map h (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app c (C.id c)) =
        ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app e h
      have hnat := ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).naturality h (C.id c)
      have hnat' : (A.O X).map h
            (((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app c (C.id c)) =
          ((A.homEquiv X (coyoneda C c)).symm (pshComp u (θ.to.app c))).app e (C.comp (C.id c) h) := hnat
      rw [hnat', C.id_comp]
    rw [hco, (A.homEquiv X (coyoneda C c)).apply_symm_apply]
    have hl := congrArg (fun w => w.app d (u.app d x)) (θ.left_inv c)
    exact hl
  alpha_right_inv := fun X => by
    apply coPShHom_ext
    intro c t
    dsimp [coPShComp, coPShId, mkAdjHom, mkAdjHomInv]
    have hcomp : pshComp (pshComp (A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c t)) (θ.inv c)) (θ.to.app c) =
        A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c t) := by
      apply pshHom_ext
      intro d x
      have hr := congrArg (fun w => w.app d ((A.homEquiv X (coyoneda C c) (coPShYoneda (A.O X) c t)).app d x)) (θ.right_inv c)
      exact hr
    rw [hcomp, (A.homEquiv X (coyoneda C c)).symm_apply_apply]
    dsimp [coPShYoneda]
    exact (A.O X).map_id c t
  beta_left_inv := fun B => by
    apply pshHom_ext
    intro d v
    change CoPShHom B (coyoneda C d) at v
    apply coPShHom_ext
    intro c b
    dsimp [pshComp, pshId, mkAdjHom, mkAdjHomInv]
    have hcomp : A.Spec_map (coPShComp (coPShYoneda B c b) v) =
        pshComp (A.Spec_map v) (A.Spec_map (coPShYoneda B c b)) :=
      A.Spec_map_comp (coPShYoneda B c b) v
    have h1 := congrArg (fun w => w.app d ((θ.to.app d).app d (C.id d))) hcomp
    dsimp [pshComp] at h1
    rw [← h1]
    have hco : coPShComp (coPShYoneda B c b) v = coyonedaMap C (v.app c b) := by
      rw [coPShComp_yoneda]
      exact coPShYoneda_coyoneda (v.app c b)
    rw [hco]
    let f : C.Hom d c := v.app c b
    have hθ := congrArg (fun w => w.app d (C.id d)) (θ.to.naturality f)
    dsimp [pshComp, yonedaMap] at hθ
    have hθ' : (A.Spec_map (coyonedaMap C f)).app d ((θ.to.app d).app d (C.id d)) =
        (θ.to.app c).app d f := by
      rw [hθ, C.id_comp]
    change (θ.inv c).app d ((A.Spec_map (coyonedaMap C f)).app d ((θ.to.app d).app d (C.id d))) = f
    rw [hθ']
    have hl := congrArg (fun w => w.app d f) (θ.left_inv c)
    exact hl
  beta_right_inv := fun B => by
    apply pshHom_ext
    intro d s
    dsimp [pshComp, pshId, mkAdjHom, mkAdjHomInv]
    -- Show two morphisms yoneda C d → A.Spec B are equal by pulling back across A.homEquiv
    let v : CoPShHom B (coyoneda C d) := ((mkAdjHomInv A θ).beta B).app d s
    have hmap : pshComp (θ.to.app d) (A.Spec_map v) = pshYoneda (A.Spec B) d s := by
      apply (A.homEquiv (yoneda C d) B).symm.injective
      apply coPShHom_ext
      intro c b
      -- Evaluate both sides at b by precomposing with coPShYoneda B c b and applying homEquiv
      have hpre : coPShComp (coPShYoneda B c b) ((A.homEquiv (yoneda C d) B).symm (pshComp (θ.to.app d) (A.Spec_map v))) =
          coPShComp (coPShYoneda B c b) ((A.homEquiv (yoneda C d) B).symm (pshYoneda (A.Spec B) d s)) := by
        apply (A.homEquiv (yoneda C d) (coyoneda C c)).injective
        rw [A.homEquiv_nat_right, A.homEquiv_nat_right]
        rw [(A.homEquiv (yoneda C d) B).apply_symm_apply, (A.homEquiv (yoneda C d) B).apply_symm_apply]
        have hcomp : pshComp (pshComp (θ.to.app d) (A.Spec_map v)) (A.Spec_map (coPShYoneda B c b)) =
            pshComp (θ.to.app d) (A.Spec_map (coPShComp (coPShYoneda B c b) v)) := by
          rw [A.Spec_map_comp]
          rfl
        rw [hcomp]
        have hco : coPShComp (coPShYoneda B c b) v = coyonedaMap C (v.app c b) := by
          rw [coPShComp_yoneda]
          exact coPShYoneda_coyoneda (v.app c b)
        rw [hco, θ.to.naturality (v.app c b)]
        apply pshHom_ext
        intro e k
        dsimp [pshComp, yonedaMap, pshYoneda]
        have hv : v.app c b = (θ.inv c).app d ((A.Spec_map (coPShYoneda B c b)).app d s) := rfl
        rw [hv]
        have hnat1 := (θ.to.app c).naturality k ((θ.inv c).app d ((A.Spec_map (coPShYoneda B c b)).app d s))
        dsimp [yoneda] at hnat1
        rw [← hnat1]
        have hr := congrArg (fun w => w.app d ((A.Spec_map (coPShYoneda B c b)).app d s)) (θ.right_inv c)
        dsimp [pshComp, pshId] at hr
        rw [hr]
        exact (A.Spec_map (coPShYoneda B c b)).naturality k s
      have hev := congrArg (fun w => w.app c (C.id c)) hpre
      dsimp [coPShComp, coPShYoneda] at hev
      rw [B.map_id] at hev
      exact hev
    have hev := congrArg (fun w => w.app d (C.id d)) hmap
    dsimp [pshComp, pshYoneda] at hev
    rw [(A.Spec B).map_id] at hev
    exact hev

private theorem universal_uniqueness (C : SmallCat) (A : PShCoPShAdj C) (θ : YonedaIso A) :
    ∃! ψ : AdjIso (isbellAdj C) A,
      ∀ c : C.Obj, pshComp ((isbellUnit C).app c) (ψ.to.beta (coyoneda C c)) = θ.to.app c := by
  refine ⟨mkAdjIso_from_yonedaIso A θ, mkAdjHom_restrict A θ.to, ?_⟩
  intro ψ hψ
  have hto : ψ.to = mkAdjHom A θ.to := by
    apply adjHom_unique_from_unit
    intro c
    rw [hψ c, mkAdjHom_restrict A θ.to c]
  have hinv : ψ.inv = mkAdjHomInv A θ := by
    apply adjHom_ext
    · intro X
      apply coPShHom_ext
      intro c t
      have h1 := congrArg (fun w => w.app c t) (ψ.alpha_right_inv X)
      have h2 := congrArg (fun w => w.app c ((ψ.inv.alpha X).app c t))
        ((mkAdjIso_from_yonedaIso A θ).alpha_left_inv X)
      dsimp [coPShComp, coPShId, mkAdjIso_from_yonedaIso] at h1 h2
      rw [hto] at h1
      rw [h1] at h2
      exact h2.symm
    · intro B
      apply pshHom_ext
      intro d s
      have h1 := congrArg (fun w => w.app d s) (ψ.beta_right_inv B)
      have h2 := congrArg (fun w => w.app d ((ψ.inv.beta B).app d s))
        ((mkAdjIso_from_yonedaIso A θ).beta_left_inv B)
      dsimp [pshComp, pshId, mkAdjIso_from_yonedaIso] at h1 h2
      rw [hto] at h1
      rw [h1] at h2
      exact h2.symm
  exact adjIso_ext hto hinv

private theorem walkingArrow_nondegenerate :
    ¬ Nonempty (AdjIso (isbellAdj walkingArrow) (terminalAdj walkingArrow)) ∧
    ∃! _φ : AdjHom (isbellAdj walkingArrow) (terminalAdj walkingArrow), True := by
  constructor
  · rintro ⟨ψ⟩
    -- (terminalAdj walkingArrow).Spec (coyoneda walkingArrow false) true = PUnit,
    -- whereas (isbellAdj walkingArrow).Spec (coyoneda walkingArrow false) true
    -- is CoPShHom (coyoneda false) (coyoneda true), which is empty!
    let v : CoPShHom (coyoneda walkingArrow false) (coyoneda walkingArrow true) :=
      (ψ.inv.beta (coyoneda walkingArrow false)).app true PUnit.unit
    exact PEmpty.elim (v.app false PUnit.unit)
  · let φ0 : AdjHom (isbellAdj walkingArrow) (terminalAdj walkingArrow) :=
      { alpha := fun _ => { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }
        alpha_nat := fun _ => rfl
        beta := fun _ => { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }
        beta_nat := fun _ => rfl
        mate := fun _ _ _ => rfl }
    refine ⟨φ0, trivial, ?_⟩
    intro φ _
    apply adjHom_ext
    · intro X
      apply coPShHom_ext
      intro c u
      rfl
    · intro B
      apply pshHom_ext
      intro d v
      rfl

end OMA.P_mo_460146

theorem OMA.solution : type_of% @OMA.S_mo_460146.main :=
  ⟨OMA.P_mo_460146.universal_initiality,
   OMA.P_mo_460146.universal_profunctor,
   OMA.P_mo_460146.universal_uniqueness,
   OMA.P_mo_460146.walkingArrow_nondegenerate⟩
