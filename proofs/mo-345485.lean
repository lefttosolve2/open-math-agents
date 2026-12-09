import OMAStatements.S_mo_345485

open OMA.S_mo_345485

namespace OMA.P_mo_345485

/-! ## Part 1: 1-Categorical Shulman Generator-to-Colimit-Generator Theorem -/

private theorem coequalizer_isEpi (C : SmallCat) {K E X : C.Obj}
    {π₁ π₂ : C.Hom K E} {p : C.Hom E X} (hcoeq : IsCoequalizer C π₁ π₂ p) :
    IsEpi C p := by
  intro Z g₁ g₂ hEq
  have hfork : C.comp (C.comp g₁ p) π₁ = C.comp (C.comp g₁ p) π₂ := by
    rw [C.comp_assoc, C.comp_assoc, hcoeq.1]
  rcases hcoeq.2 Z (C.comp g₁ p) hfork with ⟨u, _, huniq⟩
  have h1 : g₁ = u := huniq g₁ rfl
  have h2 : g₂ = u := huniq g₂ hEq.symm
  exact h1.trans h2.symm

private theorem effectiveEpi_isEpi (C : SmallCat) {E X : C.Obj} (p : C.Hom E X)
    (heff : IsEffectiveEpi C p) : IsEpi C p := by
  rcases heff with ⟨K, π₁, π₂, _, hcoeq⟩
  exact coequalizer_isEpi C hcoeq

private theorem coequalizer_precomp_epi (C : SmallCat) {F K E X : C.Obj}
    (π₁ π₂ : C.Hom K E) (p : C.Hom E X) (q : C.Hom F K)
    (hcoeq : IsCoequalizer C π₁ π₂ p) (hq : IsEpi C q) :
    IsCoequalizer C (C.comp π₁ q) (C.comp π₂ q) p := by
  refine ⟨?_, ?_⟩
  · rw [← C.comp_assoc, ← C.comp_assoc, hcoeq.1]
  · intro Z f hf
    have hf' : C.comp f π₁ = C.comp f π₂ := by
      apply hq
      rw [C.comp_assoc, C.comp_assoc]
      exact hf
    exact hcoeq.2 Z f hf'

private def discreteCat (I : Type) : SmallCat where
  Obj := I
  Hom i j := PLift (i = j)
  id _ := PLift.up rfl
  comp g f := PLift.up (f.down.trans g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def discreteDiagram (C : SmallCat) {I : Type} (F : I → C.Obj) :
    Diagram (discreteCat I) C where
  obj := F
  map {i j} f := by
    cases f with
    | up h =>
      subst h
      exact C.id (F i)
  map_id _ := rfl
  map_comp {i j k} g f := by
    cases f with
    | up hf =>
      cases g with
      | up hg =>
        subst hf
        subst hg
        exact (C.id_comp _).symm

private theorem smallCoprod_isColimit (C : SmallCat) {I : Type} (F : I → C.Obj) (E : C.Obj)
    (hcop : IsSmallCoprod C F E) :
    IsColimit (discreteDiagram C F) E := by
  rcases hcop with ⟨inj, huniv⟩
  let coc : Cocone (discreteDiagram C F) E :=
    { leg := inj
      comm := fun {i j} f => by
        cases f with
        | up h =>
          subst h
          exact C.comp_id (inj i) }
  refine ⟨coc, ?_⟩
  intro Y d
  exact huniv Y d.leg

private def parallelHom : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Bool
  | true, false => PEmpty

private def parallelId : (b : Bool) → parallelHom b b
  | false => ()
  | true => ()

private def parallelComp : {a b c : Bool} → parallelHom b c → parallelHom a b → parallelHom a c
  | false, false, false, _, _ => ()
  | false, false, true, g, _ => g
  | false, true, true, _, f => f
  | true, true, true, _, _ => ()
  | true, false, _, _, f => PEmpty.elim f
  | _, true, false, g, _ => PEmpty.elim g

private def parallelCat : SmallCat where
  Obj := Bool
  Hom := parallelHom
  id := parallelId
  comp := parallelComp
  id_comp := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · rfl
    · exact PEmpty.elim f
    · cases f; rfl
  comp_id := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · rfl
    · exact PEmpty.elim f
    · cases f; rfl
  comp_assoc := by
    intro a b c d h g f
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

private def parallelDiagram (C : SmallCat) {K E : C.Obj} (a b : C.Hom K E) :
    Diagram parallelCat C where
  obj x := match (x : Bool) with
    | false => K
    | true => E
  map {i j} f :=
    match i, j, f with
    | false, false, _ => C.id K
    | true, true, _ => C.id E
    | false, true, false => a
    | false, true, true => b
    | true, false, e => PEmpty.elim e
  map_id x := by cases x <;> rfl
  map_comp {i j l} g f := by
    cases i <;> cases j <;> cases l
    · exact (C.id_comp _).symm
    · cases g
      · exact (C.comp_id a).symm
      · exact (C.comp_id b).symm
    · exact PEmpty.elim g
    · cases f
      · exact (C.id_comp a).symm
      · exact (C.id_comp b).symm
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact (C.id_comp _).symm

private theorem coequalizer_isColimit (C : SmallCat) {K E X : C.Obj}
    (a b : C.Hom K E) (p : C.Hom E X) (hcoeq : IsCoequalizer C a b p) :
    IsColimit (parallelDiagram C a b) X := by
  let coc : Cocone (parallelDiagram C a b) X :=
    { leg := fun x => match x with
        | false => C.comp p a
        | true => p
      comm := fun {i j} f => by
        cases i <;> cases j
        · exact C.comp_id _
        · cases f
          · rfl
          · exact hcoeq.1.symm
        · exact PEmpty.elim f
        · exact C.comp_id _ }
  refine ⟨coc, ?_⟩
  intro Y d
  have hda : C.comp (d.leg true) a = d.leg false := d.comm (i := false) (j := true) false
  have hdb : C.comp (d.leg true) b = d.leg false := d.comm (i := false) (j := true) true
  have hfork : C.comp (d.leg true) a = C.comp (d.leg true) b := hda.trans hdb.symm
  rcases hcoeq.2 Y (d.leg true) hfork with ⟨u, hu, huniq⟩
  refine ⟨u, ?_, ?_⟩
  · intro x
    cases x
    · change C.comp u (C.comp p a) = d.leg false
      rw [← C.comp_assoc, hu]
      exact hda
    · exact hu
  · intro v hv
    exact huniq v (hv true)

private theorem coprodOf_colimClosure (C : SmallCat) (G : C.Obj → Prop) {E : C.Obj}
    (hE : IsCoprodOf C G E) : ColimClosure C G E := by
  rcases hE with ⟨I, F, hG, hcop⟩
  exact ColimClosure.colim (discreteDiagram C F) (fun i => ColimClosure.base (hG i))
    (smallCoprod_isColimit C F E hcop)

private theorem shulman_1cat (C : SmallCat) (G : C.Obj → Prop)
    (hgen : HasEffectiveEpiGen C G) :
    IsTwoStepColimGen C G ∧ IsColimGenerator C G := by
  have htwo : IsTwoStepColimGen C G := by
    intro X
    rcases hgen X with ⟨E, p, hE, K, π₁, π₂, _, hcoeq⟩
    rcases hgen K with ⟨F, q, hF, hqeff⟩
    have hqepi : IsEpi C q := effectiveEpi_isEpi C q hqeff
    exact ⟨F, E, C.comp π₁ q, C.comp π₂ q, p, hF, hE, coequalizer_precomp_epi C π₁ π₂ p q hcoeq hqepi⟩
  refine ⟨htwo, ?_⟩
  intro X
  rcases htwo X with ⟨F, E, a, b, p, hF, hE, hcoeq⟩
  refine ColimClosure.colim (parallelDiagram C a b) ?_ (coequalizer_isColimit C a b p hcoeq)
  intro i
  cases i
  · exact coprodOf_colimClosure C G hF
  · exact coprodOf_colimClosure C G hE

/-! ## Part 2: 2-Categorical Generator-to-Colimit-Generator Theorem -/

private theorem hom2Cast_trans {α : Type} {R : α → α → Type}
    {f₁ f₂ f₃ g₁ g₂ g₃ : α}
    (hf1 : f₁ = f₂) (hf2 : f₂ = f₃) (hg1 : g₁ = g₂) (hg2 : g₂ = g₃)
    (a : R f₁ g₁) :
    hom2Cast hf2 hg2 (hom2Cast hf1 hg1 a) = hom2Cast (hf1.trans hf2) (hg1.trans hg2) a := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

private theorem rwhisker_hom2Cast (B : Strict2Cat) {x y z : B.Obj}
    {g₁ g₂ g₃ g₄ : B.Hom1 y z} (h1 : g₁ = g₂) (h2 : g₃ = g₄)
    (β : B.Hom2 g₁ g₃) (f : B.Hom1 x y) :
    B.rwhisker (hom2Cast h1 h2 β) f =
      hom2Cast (congrArg (fun u => B.comp1 u f) h1) (congrArg (fun u => B.comp1 u f) h2)
        (B.rwhisker β f) := by
  cases h1; cases h2; rfl

private theorem hom2Cast_eq_iff {α : Type} {R : α → α → Type}
    {f₁ f₂ g₁ g₂ : α} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (a : R f₁ g₁) (b : R f₂ g₂) :
    hom2Cast hf hg a = b ↔ a = hom2Cast hf.symm hg.symm b := by
  cases hf; cases hg; rfl

private theorem rwhisker_eq_of_eq (B : Strict2Cat) {x y z : B.Obj}
    {g₁ g₂ : B.Hom1 y z} (α : B.Hom2 g₁ g₂) {f₁ f₂ : B.Hom1 x y} (hf : f₁ = f₂) :
    hom2Cast (congrArg (B.comp1 g₁) hf) (congrArg (B.comp1 g₂) hf) (B.rwhisker α f₁) =
      B.rwhisker α f₂ := by
  cases hf; rfl

private theorem coequalizer2_is2Epi (B : Strict2Cat) {K E X : B.Obj}
    {π₁ π₂ : B.Hom1 K E} {p : B.Hom1 E X} (hcoeq : Is2Coequalizer B π₁ π₂ p) :
    Is2Epi B p := by
  rcases hcoeq with ⟨hp, h1, h2⟩
  constructor
  · intro Z g₁ g₂ hEq
    have hfork : B.comp1 (B.comp1 g₁ p) π₁ = B.comp1 (B.comp1 g₁ p) π₂ := by
      rw [B.comp1_assoc, B.comp1_assoc, hp]
    rcases h1 Z (B.comp1 g₁ p) hfork with ⟨u, _, huniq⟩
    exact (huniq g₁ rfl).trans (huniq g₂ hEq.symm).symm
  · intro Z g₁ g₂ α β hEq
    have hcompat :
        hom2Cast (B.comp1_assoc g₁ p π₁) (B.comp1_assoc g₂ p π₁)
          (B.rwhisker (B.rwhisker α p) π₁) =
        hom2Cast ((B.comp1_assoc g₁ p π₂).trans (congrArg (B.comp1 g₁) hp.symm))
          ((B.comp1_assoc g₂ p π₂).trans (congrArg (B.comp1 g₂) hp.symm))
          (B.rwhisker (B.rwhisker α p) π₂) := by
      rw [← B.rwhisker_comp1 α p π₁, ← B.rwhisker_comp1 α p π₂, hom2Cast_trans, hom2Cast_trans]
      have h1 := rwhisker_eq_of_eq B α hp.symm
      rw [← h1]
      rfl
    rcases h2 Z g₁ g₂ (B.rwhisker α p) hcompat with ⟨γ, _, huniq⟩
    exact (huniq α rfl).trans (huniq β hEq.symm).symm

private theorem effective2Epi_is2Epi (B : Strict2Cat) {E X : B.Obj} (p : B.Hom1 E X)
    (heff : IsEffective2Epi B p) : Is2Epi B p := by
  rcases heff with ⟨K, π₁, π₂, _, hcoeq⟩
  exact coequalizer2_is2Epi B hcoeq

private theorem coequalizer2_precomp_2epi (B : Strict2Cat) {F K E X : B.Obj}
    (π₁ π₂ : B.Hom1 K E) (p : B.Hom1 E X) (q : B.Hom1 F K)
    (hcoeq : Is2Coequalizer B π₁ π₂ p) (hq : Is2Epi B q) :
    Is2Coequalizer B (B.comp1 π₁ q) (B.comp1 π₂ q) p := by
  rcases hcoeq with ⟨hp, h1, h2⟩
  have hp' : B.comp1 p (B.comp1 π₁ q) = B.comp1 p (B.comp1 π₂ q) := by
    rw [← B.comp1_assoc, ← B.comp1_assoc, hp]
  refine ⟨hp', ?_, ?_⟩
  · intro Z f hf
    have hf' : B.comp1 f π₁ = B.comp1 f π₂ := by
      apply hq.1
      rw [B.comp1_assoc, B.comp1_assoc]
      exact hf
    exact h1 Z f hf'
  · intro Z u₁ u₂ α hcompat
    have hcompat' :
        hom2Cast (B.comp1_assoc u₁ p π₁) (B.comp1_assoc u₂ p π₁) (B.rwhisker α π₁) =
        hom2Cast ((B.comp1_assoc u₁ p π₂).trans (congrArg (B.comp1 u₁) hp.symm))
          ((B.comp1_assoc u₂ p π₂).trans (congrArg (B.comp1 u₂) hp.symm))
          (B.rwhisker α π₂) := by
      apply hq.2
      rw [rwhisker_hom2Cast, rwhisker_hom2Cast]
      rw [← B.rwhisker_comp1 α π₁ q, ← B.rwhisker_comp1 α π₂ q, hom2Cast_trans, hom2Cast_trans]
      have hstep := congrArg
        (hom2Cast
          ((congrArg (B.comp1 u₁) (B.comp1_assoc p π₁ q).symm).trans
            (B.comp1_assoc u₁ (B.comp1 p π₁) q).symm)
          ((congrArg (B.comp1 u₂) (B.comp1_assoc p π₁ q).symm).trans
            (B.comp1_assoc u₂ (B.comp1 p π₁) q).symm))
        hcompat
      rw [hom2Cast_trans, hom2Cast_trans] at hstep
      exact hstep
    exact h2 Z u₁ u₂ α hcompat'

private theorem coprod2Of_colim2Closure (B : Strict2Cat) (G : B.Obj → Prop) {E : B.Obj}
    (hE : Is2CoprodOf B G E) : Colim2Closure B G E := by
  rcases hE with ⟨I, F, hG, hcop⟩
  exact Colim2Closure.coprod2 F (fun i => Colim2Closure.base (hG i)) hcop

private theorem shulman_2cat (B : Strict2Cat) (G : B.Obj → Prop)
    (hgen : HasEffective2EpiGen B G) :
    IsTwoStep2ColimGen B G ∧ Is2ColimGenerator B G := by
  have htwo : IsTwoStep2ColimGen B G := by
    intro X
    rcases hgen X with ⟨E, p, hE, K, π₁, π₂, _, hcoeq⟩
    rcases hgen K with ⟨F, q, hF, hqeff⟩
    have hq2epi : Is2Epi B q := effective2Epi_is2Epi B q hqeff
    exact ⟨F, E, B.comp1 π₁ q, B.comp1 π₂ q, p, hF, hE,
      coequalizer2_precomp_2epi B π₁ π₂ p q hcoeq hq2epi⟩
  refine ⟨htwo, ?_⟩
  intro X
  rcases htwo X with ⟨F, E, a, b, p, hF, hE, hcoeq⟩
  exact Colim2Closure.coeq2 a b p (coprod2Of_colim2Closure B G hF)
    (coprod2Of_colim2Closure B G hE) hcoeq

/-! ## Part 3: Non-Degenerate Positive and Negative Witnesses -/

private theorem id_isEffectiveEpi (C : SmallCat) (X : C.Obj) : IsEffectiveEpi C (C.id X) := by
  refine ⟨X, C.id X, C.id X, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro T a b hab
    rw [C.id_comp, C.id_comp] at hab
    refine ⟨a, ⟨C.id_comp a, (C.id_comp a).trans hab⟩, ?_⟩
    intro h ⟨h1, _⟩
    rw [C.id_comp] at h1
    exact h1
  · refine ⟨rfl, ?_⟩
    intro Z f _
    refine ⟨f, C.comp_id f, ?_⟩
    intro u hu
    rw [C.comp_id] at hu
    exact hu

private theorem finSet_hasEffectiveEpiGen :
    HasEffectiveEpiGen finSetCat (fun (n : Nat) => n = 1) := by
  intro n
  refine ⟨n, finSetCat.id n, ?_, id_isEffectiveEpi finSetCat n⟩
  refine ⟨Fin n, fun _ => (1 : Nat), fun _ => rfl, ?_⟩
  refine ⟨fun i _ => i, ?_⟩
  intro Z f
  refine ⟨fun i => f i ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
  · intro i
    funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    rw [hj]
    rfl
  · intro u hu
    funext i
    exact congrFun (hu i) ⟨0, Nat.zero_lt_one⟩

private theorem finSetBool2Cat_id_isEffective2Epi (n : Nat) :
    IsEffective2Epi finSetBool2Cat (finSetBool2Cat.id1 n) := by
  refine ⟨n, finSetBool2Cat.id1 n, finSetBool2Cat.id1 n, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro T a b hab
    refine ⟨a, ⟨rfl, hab⟩, fun _ ⟨h1, _⟩ => h1⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro Z f _
      exact ⟨f, rfl, fun _ hu => hu⟩
    · intro Z u₁ u₂ α _
      exact ⟨α, rfl, fun _ hγ => hγ⟩

private theorem finSetBool2Cat_hasEffective2EpiGen :
    HasEffective2EpiGen finSetBool2Cat (fun (n : Nat) => n = 1) := by
  intro n
  refine ⟨n, finSetBool2Cat.id1 n, ?_, finSetBool2Cat_id_isEffective2Epi n⟩
  refine ⟨Fin n, fun _ => (1 : Nat), fun _ => rfl, ?_⟩
  refine ⟨fun i _ => i, ?_, ?_⟩
  · intro Z f
    refine ⟨fun i => f i ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · intro i
      funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      rw [hj]
      rfl
    · intro u hu
      funext i
      exact congrFun (hu i) ⟨0, Nat.zero_lt_one⟩
  · intro Z u₁ u₂ α
    have heq : u₁ = u₂ := by
      funext i
      exact congrFun (α i).1.down ⟨0, Nat.zero_lt_one⟩
    refine ⟨⟨PLift.up heq, fun i => (α i).2 ⟨0, Nat.zero_lt_one⟩⟩, ?_, ?_⟩
    · intro i
      rcases hα : α i with ⟨⟨hp⟩, b⟩
      have hb : (fun (_ : Fin 1) => (α i).2 ⟨0, Nat.zero_lt_one⟩) = b := by
        rw [hα]
        funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        rw [hj]
      exact congrArg (Prod.mk _) hb
    · intro γ hγ
      rcases γ with ⟨⟨h1⟩, b⟩
      have hb : b = fun i => (α i).2 ⟨0, Nat.zero_lt_one⟩ := by
        funext i
        exact congrFun (congrArg Prod.snd (hγ i)) ⟨0, Nat.zero_lt_one⟩
      exact congrArg (Prod.mk _) hb

private theorem finSetBool2Cat_nonDiscrete :
    ∃ (x : finSetBool2Cat.Obj) (f : finSetBool2Cat.Hom1 x x)
      (α β : finSetBool2Cat.Hom2 f f), α ≠ β := by
  refine ⟨(1 : Nat), finSetBool2Cat.id1 (1 : Nat),
    ⟨PLift.up rfl, fun _ => true⟩, ⟨PLift.up rfl, fun _ => false⟩, ?_⟩
  intro h
  have h0 := congrFun (congrArg Prod.snd h) ⟨0, Nat.zero_lt_one⟩
  exact Bool.noConfusion h0

private theorem walkingArrow_hasEpiGen :
    HasEpiGen walkingArrowCat (fun (b : Bool) => b = false) := by
  intro b
  refine ⟨false, PLift.up (fun h => Bool.noConfusion h), ?_, ?_⟩
  · refine ⟨Unit, fun _ => false, fun _ => rfl, ?_⟩
    refine ⟨fun _ => walkingArrowCat.id false, ?_⟩
    intro Z f
    exact ⟨f (), fun u => by cases u; rfl, fun v hv => hv ()⟩
  · intro Z g₁ g₂ _
    cases g₁; cases g₂; rfl

private theorem walkingArrow_closure_false {b : walkingArrowCat.Obj}
    (h : ColimClosure walkingArrowCat (fun (x : Bool) => x = false) b) : b = false := by
  induction h with
  | base hx => exact hx
  | @colim _ D X _ hcolim ih =>
    rcases hcolim with ⟨_, hc⟩
    let d : Cocone D false :=
      { leg := fun i => PLift.up (fun h => by rw [ih i] at h; exact Bool.noConfusion h)
        comm := fun _ => rfl }
    rcases hc false d with ⟨u, _, _⟩
    cases X with
    | false => rfl
    | true => exact Bool.noConfusion (u.down rfl)

private theorem walkingArrow_not_colimGen :
    ¬ IsColimGenerator walkingArrowCat (fun (b : Bool) => b = false) := by
  intro hgen
  exact Bool.noConfusion (walkingArrow_closure_false (hgen true))

private theorem walkingArrow_not_effEpiGen :
    ¬ HasEffectiveEpiGen walkingArrowCat (fun (b : Bool) => b = false) := by
  intro heff
  exact walkingArrow_not_colimGen (shulman_1cat walkingArrowCat _ heff).2

end OMA.P_mo_345485

theorem OMA.solution : type_of% @OMA.S_mo_345485.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_345485.effectiveEpi_isEpi
  · exact OMA.P_mo_345485.coequalizer_precomp_epi
  · exact OMA.P_mo_345485.shulman_1cat
  · exact OMA.P_mo_345485.effective2Epi_is2Epi
  · exact OMA.P_mo_345485.coequalizer2_precomp_2epi
  · exact OMA.P_mo_345485.shulman_2cat
  · have h1 := OMA.P_mo_345485.finSet_hasEffectiveEpiGen
    exact ⟨h1, (OMA.P_mo_345485.shulman_1cat finSetCat _ h1).2⟩
  · have h2 := OMA.P_mo_345485.finSetBool2Cat_hasEffective2EpiGen
    exact ⟨OMA.P_mo_345485.finSetBool2Cat_nonDiscrete, h2,
      (OMA.P_mo_345485.shulman_2cat finSetBool2Cat _ h2).2⟩
  · exact ⟨OMA.P_mo_345485.walkingArrow_hasEpiGen,
      OMA.P_mo_345485.walkingArrow_not_effEpiGen,
      OMA.P_mo_345485.walkingArrow_not_colimGen⟩
