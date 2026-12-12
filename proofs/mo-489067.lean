import OMAStatements.S_mo_489067

/-!
# Proof of MO 489067 (Quotient of a DM stack by a groupoid action)

Purely constructive proof (zero `Classical.choice`, zero extra imports beyond
`OMAStatements.S_mo_489067`) of all four conjuncts of `OMA.S_mo_489067.main`:
- `part1`: Fundamental presentation theorem (`X x_{[X/G]} X = G`) via trivial
  `G`-torsors and their isomorphisms.
- `part2`: Action-groupoid specialization (`GroupoidTorsor (actionGroupoid H X A) S`
  bijects canonically with `EquivGroupTorsor H X A S`).
- `part3`: Pullback atlas fiber factorization (`pullbackGroupoid G U u`).
- `part4`: Concrete non-action etale groupoid witness `splitStabGroupoid` on
  `Bool` and necessity of surjectivity for `f : T -> S`.
-/

namespace OMA.S_mo_489067

/-! ## Helper Lemmas for Groupoid Algebra -/

private theorem comp_congr (G : Groupoid) {a a' b b' : G.Mor}
    (ha : a = a') (hb : b = b') (h : G.src a = G.tgt b) (h' : G.src a' = G.tgt b') :
    G.comp a b h = G.comp a' b' h' := by
  subst ha
  subst hb
  rfl

private theorem comp_id_eq (G : Groupoid) (γ : G.Mor) (x : G.Obj) (hx : G.src γ = x)
    (h : G.src γ = G.tgt (G.id x)) : G.comp γ (G.id x) h = γ := by
  subst hx
  exact G.comp_id γ

private theorem id_comp_eq (G : Groupoid) (γ : G.Mor) (x : G.Obj) (hx : x = G.tgt γ)
    (h : G.src (G.id x) = G.tgt γ) : G.comp (G.id x) γ h = γ := by
  subst hx
  exact G.id_comp γ

private theorem inv_id (G : Groupoid) (x : G.Obj) : G.inv (G.id x) = G.id x := by
  have h1 : G.comp (G.inv (G.id x)) (G.id x) (G.src_inv (G.id x)) = G.id x := by
    rw [G.inv_comp (G.id x), G.src_id x]
  have h2 : G.comp (G.inv (G.id x)) (G.id x) (G.src_inv (G.id x)) = G.inv (G.id x) :=
    comp_id_eq G (G.inv (G.id x)) x ((G.src_inv (G.id x)).trans (G.tgt_id x)) _
  exact h2.symm.trans h1

private theorem inv_inv (G : Groupoid) (γ : G.Mor) : G.inv (G.inv γ) = γ := by
  have hSrc1 : G.src (G.inv (G.inv γ)) = G.tgt (G.inv γ) := G.src_inv (G.inv γ)
  have hSrc2 : G.src (G.inv γ) = G.tgt γ := G.src_inv γ
  have hAssoc := G.comp_assoc (G.inv (G.inv γ)) (G.inv γ) γ hSrc2 hSrc1
  have hLeft : G.comp (G.inv (G.inv γ)) (G.comp (G.inv γ) γ hSrc2)
      (hSrc1.trans (G.tgt_comp (G.inv γ) γ hSrc2).symm) = G.inv (G.inv γ) := by
    have hEq := comp_congr G rfl (G.inv_comp γ)
      (hSrc1.trans (G.tgt_comp (G.inv γ) γ hSrc2).symm)
      (((G.src_inv (G.inv γ)).trans (G.tgt_inv γ)).trans (G.tgt_id (G.src γ)).symm)
    exact hEq.trans (comp_id_eq G (G.inv (G.inv γ)) (G.src γ)
      ((G.src_inv (G.inv γ)).trans (G.tgt_inv γ)) _)
  have hRight : G.comp (G.comp (G.inv (G.inv γ)) (G.inv γ) hSrc1) γ
      ((G.src_comp (G.inv (G.inv γ)) (G.inv γ) hSrc1).trans hSrc2) = γ := by
    have hEq := comp_congr G (G.inv_comp (G.inv γ)) rfl
      ((G.src_comp (G.inv (G.inv γ)) (G.inv γ) hSrc1).trans hSrc2)
      ((G.src_id (G.src (G.inv γ))).trans (G.src_inv γ))
    exact hEq.trans (id_comp_eq G γ (G.src (G.inv γ)) (G.src_inv γ) _)
  exact hLeft.symm.trans (hAssoc.trans hRight)

private theorem inv_comp_anti (G : Groupoid) (δ γ : G.Mor) (h : G.src δ = G.tgt γ) :
    G.inv (G.comp δ γ h) =
      G.comp (G.inv γ) (G.inv δ) ((G.src_inv γ).trans (h.symm.trans (G.tgt_inv δ).symm)) := by
  let α := G.comp δ γ h
  let β := G.comp (G.inv γ) (G.inv δ) ((G.src_inv γ).trans (h.symm.trans (G.tgt_inv δ).symm))
  have hβα : G.src β = G.tgt α :=
    (G.src_comp _ _ _).trans ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm)
  have hProd : G.comp β α hβα = G.id (G.src α) := by
    have h1 : G.comp β α hβα =
        G.comp (G.inv γ) (G.comp (G.inv δ) (G.comp δ γ h)
          ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm))
          ((G.src_inv γ).trans (h.symm.trans ((G.tgt_inv δ).symm.trans
            (G.tgt_comp (G.inv δ) (G.comp δ γ h) _).symm))) :=
      (G.comp_assoc (G.inv γ) (G.inv δ) α _ _).symm
    have hInner : G.comp (G.inv δ) (G.comp δ γ h)
        ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm) = γ := by
      rw [G.comp_assoc (G.inv δ) δ γ h (G.src_inv δ)]
      have hStep := comp_congr G (G.inv_comp δ) rfl
        ((G.src_comp (G.inv δ) δ (G.src_inv δ)).trans h)
        ((G.src_id (G.src δ)).trans h)
      exact hStep.trans (id_comp_eq G γ (G.src δ) h _)
    have h2 : G.comp (G.inv γ) (G.comp (G.inv δ) (G.comp δ γ h)
        ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm))
        ((G.src_inv γ).trans (h.symm.trans ((G.tgt_inv δ).symm.trans
          (G.tgt_comp (G.inv δ) (G.comp δ γ h) _).symm))) =
        G.comp (G.inv γ) γ (G.src_inv γ) :=
      comp_congr G rfl hInner _ _
    have h3 : G.comp (G.inv γ) γ (G.src_inv γ) = G.id (G.src α) := by
      rw [G.inv_comp γ]
      exact congrArg G.id (G.src_comp δ γ h).symm
    exact h1.trans (h2.trans h3)
  have hS1 : G.src α = G.tgt (G.inv α) := (G.tgt_inv α).symm
  have hAssoc := G.comp_assoc β α (G.inv α) hS1 hβα
  have hL : G.comp β (G.comp α (G.inv α) hS1) (hβα.trans (G.tgt_comp α (G.inv α) hS1).symm) = β := by
    have hEq := comp_congr G rfl (G.comp_inv α)
      (hβα.trans (G.tgt_comp α (G.inv α) hS1).symm)
      (hβα.trans (G.tgt_id (G.tgt α)).symm)
    exact hEq.trans (comp_id_eq G β (G.tgt α) hβα _)
  have hR : G.comp (G.comp β α hβα) (G.inv α)
      ((G.src_comp β α hβα).trans hS1) = G.inv α := by
    have hEq := comp_congr G hProd rfl
      ((G.src_comp β α hβα).trans hS1)
      ((G.src_id (G.src α)).trans (G.tgt_inv α).symm)
    exact hEq.trans (id_comp_eq G (G.inv α) (G.src α) (G.tgt_inv α).symm _)
  exact hR.symm.trans (hAssoc.symm.trans hL)

/-! ## Part 1: Fundamental Presentation Theorem (`X x_{[X/G]} X = G`) -/

private def isoToMor (G : Groupoid) {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } :=
  let p0 : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
  let α : (trivialTorsor G y).T := φ.toFun p0
  ⟨G.inv α.1,
    (G.src_inv α.1).trans ((φ.g_compat p0).trans (G.tgt_id x)),
    (G.tgt_inv α.1).trans α.2⟩

private def morToIso (G : Groupoid) {x y : G.Obj}
    (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun p :=
    ⟨G.comp p.1 (G.inv m.1) (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)),
      (G.src_comp _ _ _).trans ((G.src_inv m.1).trans m.2.2)⟩
  invFun q :=
    ⟨G.comp q.1 m.1 (q.2.trans m.2.2.symm),
      (G.src_comp _ _ _).trans m.2.1⟩
  left_inv p := Subtype.ext (by
    show G.comp (G.comp p.1 (G.inv m.1) _) m.1 _ = p.1
    have hA := (G.comp_assoc p.1 (G.inv m.1) m.1 (G.src_inv m.1)
      (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm))).symm
    have hEq := comp_congr G rfl (G.inv_comp m.1)
      ((p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)).trans
        (G.tgt_comp (G.inv m.1) m.1 (G.src_inv m.1)).symm)
      (p.2.trans (m.2.1.symm.trans (G.tgt_id (G.src m.1)).symm))
    exact hA.trans (hEq.trans (comp_id_eq G p.1 (G.src m.1) (p.2.trans m.2.1.symm) _)))
  right_inv q := Subtype.ext (by
    show G.comp (G.comp q.1 m.1 _) (G.inv m.1) _ = q.1
    have hA := (G.comp_assoc q.1 m.1 (G.inv m.1) (G.tgt_inv m.1).symm
      (q.2.trans m.2.2.symm)).symm
    have hEq := comp_congr G rfl (G.comp_inv m.1)
      ((q.2.trans m.2.2.symm).trans
        (G.tgt_comp m.1 (G.inv m.1) (G.tgt_inv m.1).symm).symm)
      (q.2.trans (m.2.2.symm.trans (G.tgt_id (G.tgt m.1)).symm))
    exact hA.trans (hEq.trans (comp_id_eq G q.1 (G.tgt m.1) (q.2.trans m.2.2.symm) _)))
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat p δ hδ := Subtype.ext (G.comp_assoc δ p.1 (G.inv m.1) _ hδ).symm

private theorem part1 (G : Groupoid) :
    ∃ (toMor : ∀ {x y : G.Obj}, TorsorIso (trivialTorsor G x) (trivialTorsor G y) →
        { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y })
      (ofMor : ∀ {x y : G.Obj}, { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } →
        TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
      (∀ {x y} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) (p : (trivialTorsor G x).T),
        (ofMor (toMor φ)).toFun p = φ.toFun p) ∧
      (∀ {x y} (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }),
        toMor (ofMor m) = m) ∧
      (∀ x, (toMor (torsorIsoId (trivialTorsor G x))).1 = G.id x) ∧
      (∀ {x y z} (ψ : TorsorIso (trivialTorsor G y) (trivialTorsor G z))
        (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
        (toMor (torsorIsoComp ψ φ)).1 =
          G.comp (toMor ψ).1 (toMor φ).1 ((toMor ψ).2.1.trans (toMor φ).2.2.symm)) := by
  refine ⟨fun φ => isoToMor G φ, fun m => morToIso G m, ?_, ?_, ?_, ?_⟩
  · intro x y φ p
    let p0 : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
    have hpAct : p = (trivialTorsor G x).act p0 p.1 (p.2.trans (G.tgt_id x).symm) :=
      Subtype.ext (comp_id_eq G p.1 x p.2 (p.2.trans (G.tgt_id x).symm)).symm
    have hPhi : φ.toFun p =
        (trivialTorsor G y).act (φ.toFun p0) p.1
          ((p.2.trans (G.tgt_id x).symm).trans (φ.g_compat p0).symm) := by
      conv => lhs; rw [hpAct]
      exact φ.act_compat p0 p.1 (p.2.trans (G.tgt_id x).symm)
    rw [hPhi]
    apply Subtype.ext
    show G.comp p.1 (G.inv (G.inv (φ.toFun p0).1)) _ = G.comp p.1 (φ.toFun p0).1 _
    exact comp_congr G rfl (inv_inv G (φ.toFun p0).1) _ _
  · intro x y m
    apply Subtype.ext
    show G.inv (G.comp (G.id x) (G.inv m.1) _) = m.1
    have hId : G.comp (G.id x) (G.inv m.1)
        ((G.src_id x).trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)) = G.inv m.1 :=
      id_comp_eq G (G.inv m.1) x (m.2.1.symm.trans (G.tgt_inv m.1).symm) _
    rw [hId]
    exact inv_inv G m.1
  · intro x
    exact inv_id G x
  · intro x y z ψ φ
    let p0 : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
    have hPsi : ψ.toFun (φ.toFun p0) = (morToIso G (isoToMor G ψ)).toFun (φ.toFun p0) := by
      let q0 : (trivialTorsor G y).T := ⟨G.id y, G.src_id y⟩
      let q := φ.toFun p0
      have hqAct : q = (trivialTorsor G y).act q0 q.1 (q.2.trans (G.tgt_id y).symm) :=
        Subtype.ext (comp_id_eq G q.1 y q.2 (q.2.trans (G.tgt_id y).symm)).symm
      have hStep : ψ.toFun q =
          (trivialTorsor G z).act (ψ.toFun q0) q.1
            ((q.2.trans (G.tgt_id y).symm).trans (ψ.g_compat q0).symm) := by
        conv => lhs; rw [hqAct]
        exact ψ.act_compat q0 q.1 (q.2.trans (G.tgt_id y).symm)
      rw [hStep]
      apply Subtype.ext
      show G.comp q.1 (ψ.toFun q0).1 _ = G.comp q.1 (G.inv (G.inv (ψ.toFun q0).1)) _
      exact (comp_congr G rfl (inv_inv G (ψ.toFun q0).1) _ _).symm
    show G.inv (ψ.toFun (φ.toFun p0)).1 =
      G.comp (isoToMor G ψ).1 (isoToMor G φ).1 ((isoToMor G ψ).2.1.trans (isoToMor G φ).2.2.symm)
    rw [hPsi]
    show G.inv (G.comp (φ.toFun p0).1 (G.inv (isoToMor G ψ).1) _) =
      G.comp (isoToMor G ψ).1 (isoToMor G φ).1 _
    rw [inv_comp_anti G (φ.toFun p0).1 (G.inv (isoToMor G ψ).1) _]
    exact comp_congr G (inv_inv G (isoToMor G ψ).1) rfl _ _

/-! ## Part 2: Action-Groupoid Specialization -/

private def toEquivTorsor (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type)
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act t h := P.f_act t (P.g t, h) rfl
  g_equiv t h := P.g_act t (P.g t, h) rfl
  act_one t := P.act_id t
  act_mul t h1 h2 := by
    have hComp := P.act_comp t (P.g t, h1) (A.smul (P.g t) h1, h2) rfl rfl
    have hPairCong : ∀ (u : P.T) (x y : X) (h : H.carrier) (hx : x = P.g u) (hy : y = P.g u),
        P.act u (x, h) hx = P.act u (y, h) hy := by
      intro u x y h hx hy
      subst hx
      subst hy
      rfl
    have hActEq := hPairCong (P.act t (P.g t, h1) rfl)
      (P.g (P.act t (P.g t, h1) rfl)) (A.smul (P.g t) h1) h2 rfl
      (rfl.trans (P.g_act t (P.g t, h1) rfl).symm)
    exact hActEq.trans hComp
  shear_exists t1 t2 hf := by
    rcases P.shear_exists t1 t2 hf with ⟨⟨x, h⟩, hx, hAct⟩
    dsimp only [actionGroupoid] at hx
    subst hx
    exact ⟨h, hAct⟩
  shear_unique t1 h1 h2 hEq := by
    have hPair := P.shear_unique t1 (P.g t1, h1) (P.g t1, h2) rfl rfl hEq
    exact congrArg Prod.snd hPair

private def ofEquivTorsor (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type)
    (Q : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := Q.T
  f := Q.f
  f_surj := Q.f_surj
  g := Q.g
  act t γ _ := Q.act t γ.2
  f_act t γ _ := Q.f_act t γ.2
  g_act t γ h := by
    have hx : γ.1 = Q.g t := h
    show Q.g (Q.act t γ.2) = A.smul γ.1 γ.2
    rw [Q.g_equiv t γ.2, hx]
  act_id t := Q.act_one t
  act_comp t γ δ _ _ := Q.act_mul t γ.2 δ.2
  shear_exists t1 t2 hf := by
    rcases Q.shear_exists t1 t2 hf with ⟨h, hAct⟩
    exact ⟨(Q.g t1, h), rfl, hAct⟩
  shear_unique t1 γ1 γ2 h1 h2 hEq := by
    have hSnd : γ1.2 = γ2.2 := Q.shear_unique t1 γ1.2 γ2.2 hEq
    exact Prod.ext (h1.trans h2.symm) hSnd

private theorem part2 (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type) :
    ∃ (toEq : GroupoidTorsor (actionGroupoid H X A) S → EquivGroupTorsor H X A S)
      (ofEq : EquivGroupTorsor H X A S → GroupoidTorsor (actionGroupoid H X A) S),
      (∀ P, (toEq P).T = P.T) ∧
      (∀ Q, (ofEq Q).T = Q.T) ∧
      (∀ Q, toEq (ofEq Q) = Q) ∧
      (∀ P, ofEq (toEq P) = P) := by
  refine ⟨toEquivTorsor H X A S, ofEquivTorsor H X A S,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro Q
    cases Q
    rfl
  · intro P
    cases P with
    | mk T f f_surj g act f_act g_act act_id act_comp shear_exists shear_unique =>
      dsimp only [ofEquivTorsor, toEquivTorsor]
      have hActFun : (fun (t : T) (γ : X × H.carrier) (_ : γ.1 = g t) => act t (g t, γ.2) rfl) = act := by
        funext t
        funext γ
        funext h
        cases γ with
        | mk x y =>
          dsimp only at h
          subst h
          rfl
      congr 1

/-! ## Part 3: Pullback Atlas Fiber Factorization -/

private theorem part3 (G : Groupoid) (U : Type) (u : U → G.Obj) (u1 : U) :
    ∃ (fwd : { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 } →
        Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }))
      (bwd : Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }) →
        { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 }),
      (∀ x, bwd (fwd x) = x) ∧ (∀ y, fwd (bwd y) = y) := by
  refine ⟨
    fun x => ⟨⟨x.1.1.2.2, x.1.2.1.trans (congrArg u x.2)⟩, ⟨x.1.1.2.1, x.1.2.2.symm⟩⟩,
    fun y => ⟨⟨(u1, y.2.1, y.1.1), y.1.2, y.2.2.symm⟩, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨⟨⟨a, b, γ⟩, hS, hT⟩, ha⟩
    dsimp only [pullbackGroupoid] at ha
    subst ha
    rfl
  · rintro ⟨⟨γ, hS⟩, ⟨b, hb⟩⟩
    rfl

/-! ## Part 4: Genuine Non-Action Etale Groupoid Witness & Surjectivity Necessity -/

private def splitStabGroupoid : Groupoid where
  Obj := Bool
  Mor := Sum Bool Unit
  src m := match m with | Sum.inl _ => false | Sum.inr _ => true
  tgt m := match m with | Sum.inl _ => false | Sum.inr _ => true
  id b := match b with | false => Sum.inl false | true => Sum.inr ()
  comp δ γ _ :=
    match δ, γ with
    | Sum.inl a, Sum.inl b => Sum.inl (xor a b)
    | Sum.inr _, Sum.inr _ => Sum.inr ()
    | Sum.inl _, Sum.inr _ => Sum.inl false
    | Sum.inr _, Sum.inl _ => Sum.inr ()
  inv m := m
  src_id b := by cases b <;> rfl
  tgt_id b := by cases b <;> rfl
  src_comp δ γ h := by
    cases δ <;> cases γ
    · rfl
    · cases h
    · cases h
    · rfl
  tgt_comp δ γ h := by
    cases δ <;> cases γ
    · rfl
    · cases h
    · cases h
    · rfl
  comp_assoc ε δ γ h1 h2 := by
    cases ε with
    | inl a =>
      cases δ with
      | inl b =>
        cases γ with
        | inl c =>
          cases a <;> cases b <;> cases c <;> rfl
        | inr _ => cases h1
      | inr _ => cases h2
    | inr _ =>
      cases δ with
      | inl _ => cases h2
      | inr _ =>
        cases γ with
        | inl _ => cases h1
        | inr _ => rfl
  id_comp γ := by
    cases γ with
    | inl a => cases a <;> rfl
    | inr u => cases u; rfl
  comp_id γ := by
    cases γ with
    | inl a => cases a <;> rfl
    | inr u => cases u; rfl
  src_inv γ := by cases γ <;> rfl
  tgt_inv γ := by cases γ <;> rfl
  inv_comp γ := by
    cases γ with
    | inl a => cases a <;> rfl
    | inr u => cases u; rfl
  comp_inv γ := by
    cases γ with
    | inl a => cases a <;> rfl
    | inr u => cases u; rfl

private theorem part4 :
    ∃ (G : Groupoid) (x0 x1 : G.Obj),
      x0 ≠ x1 ∧
      (¬ Nonempty (TorsorIso (trivialTorsor G x0) (trivialTorsor G x1))) ∧
      (∃ φ : TorsorIso (trivialTorsor G x0) (trivialTorsor G x0),
        ∃ p, φ.toFun p ≠ (torsorIsoId (trivialTorsor G x0)).toFun p) ∧
      (∀ φ : TorsorIso (trivialTorsor G x1) (trivialTorsor G x1),
        ∀ p, φ.toFun p = (torsorIsoId (trivialTorsor G x1)).toFun p) ∧
      (∃ γ1 γ2 : G.Mor, G.src γ1 = x0 ∧ G.src γ2 = x0 ∧ γ1 ≠ γ2) ∧
      (∀ γ1 γ2 : G.Mor, G.src γ1 = x1 → G.src γ2 = x1 → γ1 = γ2) ∧
      (∀ (t1 t2 : Empty), (fun _ : Empty => ()) t1 = (fun _ : Empty => ()) t2 →
        ∃ (γ : G.Mor) (_ : G.src γ = Empty.rec (motive := fun _ => G.Obj) t1),
          Empty.rec (motive := fun _ => Empty) t1 = t2) ∧
      (¬ ∃ t : Empty, (fun _ : Empty => ()) t = ()) := by
  refine ⟨splitStabGroupoid, false, true, (by intro h; cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hM := (isoToMor splitStabGroupoid φ).2
    cases hγ : (isoToMor splitStabGroupoid φ).1 with
    | inl _ =>
      have hT := hM.2
      rw [hγ] at hT
      cases hT
    | inr _ =>
      have hS := hM.1
      rw [hγ] at hS
      cases hS
  · let flipIso := morToIso splitStabGroupoid ⟨Sum.inl true, rfl, rfl⟩
    refine ⟨flipIso, ⟨Sum.inl false, rfl⟩, ?_⟩
    intro hEq
    have hVal : Sum.inl true = (Sum.inl false : Sum Bool Unit) := congrArg Subtype.val hEq
    cases hVal
  · intro φ p
    have hPhi : (morToIso splitStabGroupoid (isoToMor splitStabGroupoid φ)).toFun p = φ.toFun p := by
      let p0 : (trivialTorsor splitStabGroupoid true).T := ⟨Sum.inr (), rfl⟩
      have hpAct : p = (trivialTorsor splitStabGroupoid true).act p0 p.1 (p.2.trans rfl) :=
        Subtype.ext (comp_id_eq splitStabGroupoid p.1 true p.2 p.2).symm
      have hStep : φ.toFun p =
          (trivialTorsor splitStabGroupoid true).act (φ.toFun p0) p.1
            ((p.2.trans rfl).trans (φ.g_compat p0).symm) := by
        conv => lhs; rw [hpAct]
        exact φ.act_compat p0 p.1 (p.2.trans rfl)
      rw [hStep]
      apply Subtype.ext
      show splitStabGroupoid.comp p.1 (splitStabGroupoid.inv (splitStabGroupoid.inv (φ.toFun p0).1)) _ =
        splitStabGroupoid.comp p.1 (φ.toFun p0).1 _
      exact comp_congr splitStabGroupoid rfl (inv_inv splitStabGroupoid (φ.toFun p0).1) _ _
    rw [← hPhi]
    apply Subtype.ext
    rcases p with ⟨γ, hγ⟩
    cases γ with
    | inl _ => cases hγ
    | inr u =>
      cases u
      cases hm : (isoToMor splitStabGroupoid φ).1 with
      | inl _ =>
        have hS := (isoToMor splitStabGroupoid φ).2.1
        rw [hm] at hS
        cases hS
      | inr v =>
        cases v
        show splitStabGroupoid.comp (Sum.inr ()) (splitStabGroupoid.inv (isoToMor splitStabGroupoid φ).1) _ =
          Sum.inr ()
        exact comp_congr splitStabGroupoid rfl (congrArg splitStabGroupoid.inv hm) _ rfl
  · exact ⟨Sum.inl false, Sum.inl true, rfl, rfl, by intro h; cases h⟩
  · intro γ1 γ2 h1 h2
    cases γ1 with
    | inl _ => cases h1
    | inr u1 =>
      cases u1
      cases γ2 with
      | inl _ => cases h2
      | inr u2 =>
        cases u2
        rfl
  · intro t1
    exact Empty.elim t1
  · rintro ⟨t, _⟩
    exact Empty.elim t

end OMA.S_mo_489067

theorem OMA.solution : type_of% @OMA.S_mo_489067.main :=
  ⟨fun G => OMA.S_mo_489067.part1 G,
   fun H X A S => OMA.S_mo_489067.part2 H X A S,
   fun G U u u1 => OMA.S_mo_489067.part3 G U u u1,
   OMA.S_mo_489067.part4⟩
