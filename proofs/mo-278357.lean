import OMAStatements.S_mo_278357

namespace OMA.P_mo_278357

open OMA.S_mo_278357

/-! ## Section 1: Extensionality and Heterogeneous Congruence Helpers -/

private theorem mulPshHom_ext {M : Multicategory} {P Q : MulPsh M} {α β : MulPshHom P Q}
    (h : ∀ (Γ : List M.Obj) (p : P.obj Γ), α.app Γ p = β.app Γ p) : α = β := by
  cases α with
  | mk app1 nat1 =>
    cases β with
    | mk app2 nat2 =>
      have happ : app1 = app2 := funext fun Γ => funext fun p => h Γ p
      subst happ
      rfl

private theorem ctxCopshHom_ext {M : Multicategory} {Q1 Q2 : CtxCopsh M} {α β : CtxCopshHom Q1 Q2}
    (h : ∀ (ΓL ΓR : List M.Obj) (b : M.Obj) (q : Q1.obj ΓL ΓR b),
      α.app ΓL ΓR b q = β.app ΓL ΓR b q) : α = β := by
  cases α with
  | mk app1 np1 nl1 nr1 =>
    cases β with
    | mk app2 np2 nl2 nr2 =>
      have happ : app1 = app2 :=
        funext fun ΓL => funext fun ΓR => funext fun b => funext fun q => h ΓL ΓR b q
      subst happ
      rfl

private theorem psh_app_heq {M : Multicategory} {P Q : MulPsh M} (φ : MulPshHom P Q)
    {L1 L2 : List M.Obj} (hL : L1 = L2) {p1 : P.obj L1} {p2 : P.obj L2} (hp : HEq p1 p2) :
    HEq (φ.app L1 p1) (φ.app L2 p2) := by
  cases hL
  cases hp
  rfl

private theorem psh_act_heq {M : Multicategory} (P : MulPsh M)
    {ΓL1 ΓL2 ΓR1 ΓR2 Δ : List M.Obj} {a : M.Obj}
    (hL : ΓL1 = ΓL2) (hR : ΓR1 = ΓR2)
    {p1 : P.obj (ΓL1 ++ (a :: ΓR1))} {p2 : P.obj (ΓL2 ++ (a :: ΓR2))}
    (hp : HEq p1 p2) (f : M.Hom Δ a) :
    HEq (P.act p1 f) (P.act p2 f) := by
  cases hL
  cases hR
  cases hp
  rfl

private theorem ctx_app_heq {M : Multicategory} {Q1 Q2 : CtxCopsh M} (φ : CtxCopshHom Q1 Q2)
    {L1 L2 R1 R2 : List M.Obj} {b : M.Obj} (hL : L1 = L2) (hR : R1 = R2)
    {q1 : Q1.obj L1 R1 b} {q2 : Q1.obj L2 R2 b} (hq : HEq q1 q2) :
    HEq (φ.app L1 R1 b q1) (φ.app L2 R2 b q2) := by
  cases hL
  cases hR
  cases hq
  rfl

private theorem ctx_post_heq {M : Multicategory} (Q : CtxCopsh M)
    {ΔL1 ΔL2 ΔR1 ΔR2 ΓL1 ΓL2 ΓR1 ΓR2 : List M.Obj} {b c : M.Obj}
    (hΔL : ΔL1 = ΔL2) (hΔR : ΔR1 = ΔR2) (hΓL : ΓL1 = ΓL2) (hΓR : ΓR1 = ΓR2)
    {g1 : M.Hom (ΔL1 ++ (b :: ΔR1)) c} {g2 : M.Hom (ΔL2 ++ (b :: ΔR2)) c}
    {q1 : Q.obj ΓL1 ΓR1 b} {q2 : Q.obj ΓL2 ΓR2 b}
    (hg : HEq g1 g2) (hq : HEq q1 q2) :
    HEq (Q.post g1 q1) (Q.post g2 q2) := by
  cases hΔL
  cases hΔR
  cases hΓL
  cases hΓR
  cases hg
  cases hq
  rfl

private theorem ctx_preL_heq {M : Multicategory} (Q : CtxCopsh M)
    {L1a L1b L2a L2b Ra Rb Δ : List M.Obj} {a b : M.Obj}
    (h1 : L1a = L1b) (h2 : L2a = L2b) (hR : Ra = Rb)
    {q1 : Q.obj (L1a ++ (a :: L2a)) Ra b} {q2 : Q.obj (L1b ++ (a :: L2b)) Rb b}
    (hq : HEq q1 q2) (f : M.Hom Δ a) :
    HEq (Q.preL q1 f) (Q.preL q2 f) := by
  cases h1
  cases h2
  cases hR
  cases hq
  rfl

private theorem ctx_preR_heq {M : Multicategory} (Q : CtxCopsh M)
    {La Lb R1a R1b R2a R2b Δ : List M.Obj} {a b : M.Obj}
    (hL : La = Lb) (h1 : R1a = R1b) (h2 : R2a = R2b)
    {q1 : Q.obj La (R1a ++ (a :: R2a)) b} {q2 : Q.obj Lb (R1b ++ (a :: R2b)) b}
    (hq : HEq q1 q2) (f : M.Hom Δ a) :
    HEq (Q.preR q1 f) (Q.preR q2 f) := by
  cases hL
  cases h1
  cases h2
  cases hq
  rfl

/-! ## Section 2: Part 1 — Multicategorical `T`-Presheaf Yoneda Lemma & Product Representability -/

private def mulPshYoneda (M : Multicategory) (X : M.Obj) (P : MulPsh M) :
    TypeIso (MulPshHom (repPsh M X) P) (P.obj [X]) where
  toFun := fun φ => φ.app [X] (M.id X)
  invFun := fun p => {
    app := fun Γ f => List.append_nil Γ ▸ P.act (ΓL := []) (ΓR := []) p f
    nat := fun {ΓL ΓR Δ a} f g => by
      apply eq_of_heq
      simp only [eqRec_heq_iff]
      have hseq := P.act_subst_seq (ΔL := []) (ΔR := []) p f g
      refine hseq.symm.trans ?_
      refine psh_act_heq P rfl (List.append_nil ΓR) ?_ g
      simp only [eqRec_heq_iff, heq_eqRec_iff]
      exact HEq.rfl
  }
  left_inv := fun φ => by
    apply mulPshHom_ext
    intro Γ f
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    have hnat := φ.nat (ΓL := []) (ΓR := []) (M.id X) f
    exact (heq_of_eq hnat.symm).trans (psh_app_heq φ (List.append_nil Γ) (M.subst_id_left f))
  right_inv := fun p => by
    exact P.act_id (ΓL := []) (ΓR := []) p

private def prodRepIso (M : Multicategory) (A B P : M.Obj)
    (iso : MulPshIso (repPsh M P) (prodPsh M A B)) (Γ : List M.Obj) :
    TypeIso (M.Hom Γ P) (M.Hom Γ A × M.Hom Γ B) where
  toFun := iso.toHom.app Γ
  invFun := iso.invHom.app Γ
  left_inv := iso.left_inv Γ
  right_inv := iso.right_inv Γ

/-! ## Section 3: Part 2 — Failure of Naive Dual Copresheaves in `diamondMul` -/

private theorem diamond_meetList_rep_top (n : Nat) :
    Diamond.meetList (List.replicate n .top) = .top := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Diamond.meet .top (Diamond.meetList (List.replicate k .top)) = .top
    rw [ih]
    rfl

private theorem diamond_meetList_rep_a (n : Nat) :
    Diamond.meetList (List.replicate (n + 1) .a) = .a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Diamond.meet .a (Diamond.meetList (List.replicate (k + 1) .a)) = .a
    rw [ih]
    rfl

private theorem diamond_meetList_rep_b (n : Nat) :
    Diamond.meetList (List.replicate (n + 1) .b) = .b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Diamond.meet .b (Diamond.meetList (List.replicate (k + 1) .b)) = .b
    rw [ih]
    rfl

private def diamondNaiveCoprodIso :
    NaiveCopshIso (repNaiveCopsh diamondMul .top) (naiveCoprodCopsh diamondMul .a .b) where
  isoAt := fun n x => {
    toFun := fun h m l _ => ⟨by
      let x' : Diamond := x
      have hh : Diamond.le .top x' := by
        have h0 : Diamond.le (Diamond.meetList (List.replicate n .top)) x' := h.down
        rw [diamond_meetList_rep_top] at h0
        exact h0
      have hx : x' = .top := by
        generalize hy : x' = y
        rw [hy] at hh
        cases y <;> first | rfl | cases hh
      change Diamond.le (Diamond.meetList (List.replicate m .a ++ List.replicate l .b)) x'
      rw [hx]
      show Diamond.meet (Diamond.meetList (List.replicate m .a ++ List.replicate l .b)) .top =
        Diamond.meetList (List.replicate m .a ++ List.replicate l .b)
      cases Diamond.meetList (List.replicate m .a ++ List.replicate l .b) <;> rfl⟩
    invFun := fun f => ⟨by
      let x' : Diamond := x
      change Diamond.le (Diamond.meetList (List.replicate n .top)) x'
      rw [diamond_meetList_rep_top]
      cases n with
      | zero =>
        exact (f 0 0 rfl).down
      | succ k =>
        have ha : Diamond.le (Diamond.meetList (List.replicate (k + 1) .a ++ List.replicate 0 .b)) x' :=
          (f (k + 1) 0 (Nat.add_zero (k + 1))).down
        have hb : Diamond.le (Diamond.meetList (List.replicate 0 .a ++ List.replicate (k + 1) .b)) x' :=
          (f 0 (k + 1) (Nat.zero_add (k + 1))).down
        rw [List.replicate_zero] at ha hb
        rw [List.append_nil, diamond_meetList_rep_a] at ha
        rw [List.nil_append, diamond_meetList_rep_b] at hb
        unfold Diamond.le at ha hb
        generalize hy : x' = y at ha hb ⊢
        cases y with | top => rfl | bot => cases ha | a => cases hb | b => cases ha | c => cases ha⟩
    left_inv := fun h => by
      cases h
      rfl
    right_inv := fun f => by
      funext m l hml
      cases f m l hml
      rfl
  }

private theorem diamondNotDistributive :
    ¬ Nonempty (TypeIso (diamondMul.Hom [.top, .c] .bot)
      (diamondMul.Hom [.a, .c] .bot × diamondMul.Hom [.b, .c] .bot)) := by
  rintro ⟨iso⟩
  have h1 : diamondMul.Hom [.a, .c] .bot := ⟨rfl⟩
  have h2 : diamondMul.Hom [.b, .c] .bot := ⟨rfl⟩
  have hbot : diamondMul.Hom [.top, .c] .bot := iso.invFun (h1, h2)
  cases hbot.down

/-! ## Section 4: Part 3 — Context-Based Copresheaf Yoneda Lemma & Forced Distributivity -/

private def ctxCopshYoneda (M : Multicategory) (X : M.Obj) (Q : CtxCopsh M) :
    TypeIso (CtxCopshHom (repCtxCopsh M X) Q) (Q.obj [] [] X) where
  toFun := fun φ => φ.app [] [] X (M.id X)
  invFun := fun q => {
    app := fun ΓL ΓR b f => List.append_nil ΓL ▸ Q.post (ΔL := ΓL) (ΔR := ΓR) (ΓL := []) (ΓR := []) f q
    nat_post := fun {ΔL ΔR ΓL ΓR b c} g f => by
      apply eq_of_heq
      simp only [eqRec_heq_iff]
      have hpp := Q.post_post (ΓL := []) (ΓR := []) g f q
      refine hpp.symm.trans ?_
      exact ctx_post_heq Q rfl rfl (List.append_nil ΓL) rfl HEq.rfl
        (by simp only [heq_eqRec_iff]; exact HEq.rfl)
    nat_preL := fun {ΓL1 ΓL2 ΓR Δ a b} f h => by
      apply eq_of_heq
      simp only [eqRec_heq_iff]
      have hlp := Q.preL_post (ΓL := []) (ΓR := []) f q h
      refine hlp.symm.trans ?_
      refine ctx_preL_heq Q rfl (List.append_nil ΓL2) rfl ?_ h
      simp only [eqRec_heq_iff, heq_eqRec_iff]
      exact HEq.rfl
    nat_preR := fun {ΓL ΓR1 ΓR2 Δ a b} f h => by
      apply eq_of_heq
      simp only [eqRec_heq_iff]
      have hrp := Q.preR_post (ΓL := []) (ΓR := []) f q h
      refine hrp.symm.trans ?_
      refine ctx_preR_heq Q (List.append_nil ΓL) rfl rfl ?_ h
      simp only [heq_eqRec_iff]
      exact HEq.rfl
  }
  left_inv := fun φ => by
    apply ctxCopshHom_ext
    intro ΓL ΓR b f
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    have hnat := φ.nat_post (ΔL := ΓL) (ΔR := ΓR) (ΓL := []) (ΓR := []) f (M.id X)
    refine (heq_of_eq hnat.symm).trans ?_
    refine ctx_app_heq φ (List.append_nil ΓL) rfl ?_
    show HEq ((by simp :
        ΓL ++ (([] ++ (X :: [])) ++ ΓR) = (ΓL ++ []) ++ (X :: ([] ++ ΓR))) ▸ M.subst f (M.id X)) f
    simp only [eqRec_heq_iff]
    rw [M.subst_id_right f]
    exact HEq.rfl
  right_inv := fun q => by
    apply eq_of_heq
    exact Q.post_id q

private def coprodDistIso (M : Multicategory) (A B S : M.Obj)
    (iso : CtxCopshIso (repCtxCopsh M S) (coprodCtxCopsh M A B))
    (ΓL ΓR : List M.Obj) (D : M.Obj) :
    TypeIso (M.Hom (ΓL ++ (S :: ΓR)) D)
      (M.Hom (ΓL ++ (A :: ΓR)) D × M.Hom (ΓL ++ (B :: ΓR)) D) where
  toFun := iso.toHom.app ΓL ΓR D
  invFun := iso.invHom.app ΓL ΓR D
  left_inv := iso.left_inv ΓL ΓR D
  right_inv := iso.right_inv ΓL ΓR D

/-! ## Section 5: Part 4 — Positive Existence (`boolMul`) & Strict Separation (`diamondMul`) -/

private theorem boolMeetList_append (L1 L2 : List Bool) :
    boolMeetList (L1 ++ L2) = (boolMeetList L1 && boolMeetList L2) := by
  induction L1 with
  | nil => simp [boolMeetList]
  | cons x xs ih =>
    show (x && boolMeetList (xs ++ L2)) = ((x && boolMeetList xs) && boolMeetList L2)
    rw [ih]
    cases x <;> cases boolMeetList xs <;> cases boolMeetList L2 <;> rfl

private theorem boolMeetList_false_in (ΓL ΓR : List Bool) :
    boolMeetList (ΓL ++ (false :: ΓR)) = false := by
  rw [boolMeetList_append]
  show (boolMeetList ΓL && (false && boolMeetList ΓR)) = false
  cases boolMeetList ΓL <;> rfl

private def boolCoprodIso :
    CtxCopshIso (repCtxCopsh boolMul true) (coprodCtxCopsh boolMul false true) where
  toHom := {
    app := fun ΓL ΓR _ h => (⟨Or.inl (boolMeetList_false_in ΓL ΓR)⟩, h)
    nat_post := fun _ _ => rfl
    nat_preL := fun _ _ => rfl
    nat_preR := fun _ _ => rfl
  }
  invHom := {
    app := fun _ _ _ p => p.2
    nat_post := fun _ _ => rfl
    nat_preL := fun _ _ => rfl
    nat_preR := fun _ _ => rfl
  }
  left_inv := fun _ _ _ _ => rfl
  right_inv := fun _ _ _ p => by
    cases p with
    | mk p1 p2 =>
      cases p1
      cases p2
      rfl

private theorem diamondNoCoprod (S : Diamond) :
    ¬ Nonempty (CtxCopshIso (repCtxCopsh diamondMul S) (coprodCtxCopsh diamondMul .a .b)) := by
  rintro ⟨iso⟩
  cases S with
  | bot =>
    have h := (iso.toHom.app [] [] .a ⟨rfl⟩).2.down
    cases h
  | a =>
    have h := (iso.toHom.app [] [] .a ⟨rfl⟩).2.down
    cases h
  | b =>
    have h := (iso.toHom.app [] [] .b ⟨rfl⟩).1.down
    cases h
  | c =>
    have h := (iso.toHom.app [] [] .c ⟨rfl⟩).1.down
    cases h
  | top =>
    have h := (iso.invHom.app [] [.c] .bot (⟨rfl⟩, ⟨rfl⟩)).down
    cases h

/-! ## Main Theorem Proof -/

private theorem main_proof :
    (∀ (M : Multicategory) (X : M.Obj) (P : MulPsh M),
      Nonempty (TypeIso (MulPshHom (repPsh M X) P) (P.obj [X]))) ∧
    (∀ (M : Multicategory) (A B P : M.Obj),
      Nonempty (MulPshIso (repPsh M P) (prodPsh M A B)) →
        ∀ Γ : List M.Obj, Nonempty (TypeIso (M.Hom Γ P) (M.Hom Γ A × M.Hom Γ B))) ∧
    (Nonempty (NaiveCopshIso (repNaiveCopsh diamondMul .top)
        (naiveCoprodCopsh diamondMul .a .b)) ∧
      ¬ Nonempty (TypeIso (diamondMul.Hom [.top, .c] .bot)
        (diamondMul.Hom [.a, .c] .bot × diamondMul.Hom [.b, .c] .bot))) ∧
    (∀ (M : Multicategory) (X : M.Obj) (Q : CtxCopsh M),
      Nonempty (TypeIso (CtxCopshHom (repCtxCopsh M X) Q) (Q.obj [] [] X))) ∧
    (∀ (M : Multicategory) (A B S : M.Obj),
      Nonempty (CtxCopshIso (repCtxCopsh M S) (coprodCtxCopsh M A B)) →
        (∀ (ΓL ΓR : List M.Obj) (D : M.Obj),
          Nonempty (TypeIso (M.Hom (ΓL ++ (S :: ΓR)) D)
            (M.Hom (ΓL ++ (A :: ΓR)) D × M.Hom (ΓL ++ (B :: ΓR)) D))) ∧
        (∀ (C D : M.Obj),
          Nonempty (TypeIso (M.Hom [S, C] D) (M.Hom [A, C] D × M.Hom [B, C] D)))) ∧
    (Nonempty (CtxCopshIso (repCtxCopsh boolMul true) (coprodCtxCopsh boolMul false true)) ∧
      ∀ S : Diamond, ¬ Nonempty (CtxCopshIso (repCtxCopsh diamondMul S)
        (coprodCtxCopsh diamondMul .a .b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M X P
    exact ⟨mulPshYoneda M X P⟩
  · intro M A B P ⟨iso⟩ Γ
    exact ⟨prodRepIso M A B P iso Γ⟩
  · exact ⟨⟨diamondNaiveCoprodIso⟩, diamondNotDistributive⟩
  · intro M X Q
    exact ⟨ctxCopshYoneda M X Q⟩
  · intro M A B S ⟨iso⟩
    refine ⟨?_, ?_⟩
    · intro ΓL ΓR D
      exact ⟨coprodDistIso M A B S iso ΓL ΓR D⟩
    · intro C D
      exact ⟨coprodDistIso M A B S iso [] [C] D⟩
  · exact ⟨⟨boolCoprodIso⟩, diamondNoCoprod⟩

end OMA.P_mo_278357

theorem OMA.solution : type_of% @OMA.S_mo_278357.main :=
  OMA.P_mo_278357.main_proof
