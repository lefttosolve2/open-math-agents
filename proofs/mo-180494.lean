import OMAStatements.S_mo_180494
namespace OMA.P_mo_180494

open OMA.S_mo_180494

private def q0 (C : Cat) : Func C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def q3 {C D E : Cat} (G : Func D E) (F : Func C D) : Func C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

private structure NatTrans {C D : Cat} (F G : Func C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

private def htObj {C D : Cat} (F G : Func C D) (X : C.Obj) (b : Fin 2) : D.Obj :=
  match b.1 with
  | 0 => F.obj X
  | _ => G.obj X

private def htHom {C D : Cat} {F G : Func C D} (η : NatTrans F G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    ∀ (a b : Fin 2), a.1 ≤ b.1 → D.Hom (htObj F G X a) (htObj F G Y b)
  | ⟨0, _⟩, ⟨0, _⟩, _ => F.map f
  | ⟨0, _⟩, ⟨1, _⟩, _ => D.comp (η.app Y) (F.map f)
  | ⟨1, _⟩, ⟨1, _⟩, _ => G.map f
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)

private theorem q4 {C D : Cat} {F G : Func C D} (η : NatTrans F G)
    (X : C.Obj) (a : Fin 2) :
    htHom η (C.id X) a a (Nat.le_refl a.1) = D.id (htObj F G X a) := by
  rcases a with ⟨a, ha⟩
  match a, ha with
  | 0, _ => exact F.map_id X
  | 1, _ => exact G.map_id X

private theorem q5 {C D : Cat} {F G : Func C D} (η : NatTrans F G)
    {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (a b c : Fin 2) (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) :
    htHom η (C.comp g f) a c (Nat.le_trans hab hbc) =
      D.comp (htHom η g b c hbc) (htHom η f a b hab) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases c with ⟨c, hc⟩
  match a, ha, b, hb, c, hc with
  | 0, _, 0, _, 0, _ => exact F.map_comp g f
  | 0, _, 0, _, 1, _ =>
    dsimp only [htHom]
    rw [F.map_comp]
    exact D.assoc (η.app Z) (F.map g) (F.map f)
  | 0, _, 1, _, 1, _ =>
    dsimp only [htHom]
    rw [F.map_comp]
    exact (D.assoc (η.app Z) (F.map g) (F.map f)).trans
      ((congrArg (fun u => D.comp u (F.map f)) (η.naturality g)).trans
        (D.assoc (G.map g) (η.app Y) (F.map f)).symm)
  | 1, _, 1, _, 1, _ => exact G.map_comp g f
  | 0, _, 1, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hbc)
  | 1, _, 0, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hab)
  | 1, _, 0, _, 1, _ => exact False.elim (Nat.not_succ_le_zero 0 hab)
  | 1, _, 1, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hbc)

private def q6 {C D : Cat} {F G : Func C D} (η : NatTrans F G) :
    SimpHomotopy (nerveMap F) (nerveMap G) where
  homotopy := {
    app := fun p => {
      obj := fun i => htObj F G (p.1.obj i) (p.2.down.1 i)
      hom := fun i j hij =>
        htHom η (p.1.hom i j hij) (p.2.down.1 i) (p.2.down.1 j) (p.2.down.2 i j hij)
      hom_refl := fun i => by
        rw [p.1.hom_refl i, q4]
      hom_trans := fun i j k hij hjk => by
        rw [p.1.hom_trans i j k hij hjk, q5]
    }
    naturality := fun _ _ => rfl
  }
  at_zero _ := rfl
  at_one _ := rfl

private def q7 {C D : Cat} (F : Func C D) (G : Func D C)
    (η : NatTrans (q0 C) (q3 G F)) :
    SimpHomotopy (idSSetHom (nerve C)) (compSSetHom (nerveMap G) (nerveMap F)) where
  homotopy := (q6 η).homotopy
  at_zero _ := rfl
  at_one _ := rfl

private theorem q8 (C : Cat) (X : C.Obj) : IsIso C (C.id X) :=
  ⟨C.id X, C.id_comp (C.id X), C.id_comp (C.id X)⟩

private theorem q9 (C : CFO) (X : C.cat.Obj) : C.isWeq (C.cat.id X) :=
  C.iso_isWeq (C.cat.id X) (q8 C.cat X)

private theorem qa (C : CFO) (X : C.cat.Obj) : C.isFib (C.cat.id X) :=
  C.iso_isFib (C.cat.id X) (q8 C.cat X)

private def qb (C : CFO) (A B : C.cat.Obj) : C.cat.Obj :=
  C.pbObj (C.toTerm B) (C.toTerm_isFib B) (C.toTerm A)

private def qc (C : CFO) (A B : C.cat.Obj) : C.cat.Hom (qb C A B) A :=
  C.pbFst (C.toTerm B) (C.toTerm_isFib B) (C.toTerm A)

private def qd (C : CFO) (A B : C.cat.Obj) : C.cat.Hom (qb C A B) B :=
  C.pbSnd (C.toTerm B) (C.toTerm_isFib B) (C.toTerm A)

private def qe (C : CFO) {Z A B : C.cat.Obj}
    (u : C.cat.Hom Z A) (v : C.cat.Hom Z B) : C.cat.Hom Z (qb C A B) :=
  C.pbLift (C.toTerm B) (C.toTerm_isFib B) (C.toTerm A) u v (C.toTerm_uniq _ _)

private theorem qf (C : CFO) {Z A B : C.cat.Obj}
    (u : C.cat.Hom Z A) (v : C.cat.Hom Z B) :
    C.cat.comp (qc C A B) (qe C u v) = u :=
  C.pbLift_fst _ _ _ u v _

private theorem qg (C : CFO) {Z A B : C.cat.Obj}
    (u : C.cat.Hom Z A) (v : C.cat.Hom Z B) :
    C.cat.comp (qd C A B) (qe C u v) = v :=
  C.pbLift_snd _ _ _ u v _

private theorem qh (C : CFO) {Z A B : C.cat.Obj}
    (h₁ h₂ : C.cat.Hom Z (qb C A B))
    (h1 : C.cat.comp (qc C A B) h₁ = C.cat.comp (qc C A B) h₂)
    (h2 : C.cat.comp (qd C A B) h₁ = C.cat.comp (qd C A B) h₂) :
    h₁ = h₂ :=
  C.pbLift_uniq _ _ _ h₁ h₂ h1 h2

private def qi (C : CFO) (A B : C.cat.Obj) :
    C.cat.Hom (qb C A B) (qb C B A) :=
  qe C (qd C A B) (qc C A B)

private theorem qj (C : CFO) (A B : C.cat.Obj) :
    IsIso C.cat (qi C A B) := by
  refine ⟨qi C B A, ?_, ?_⟩
  · apply qh C
    · dsimp only [qi]
      rw [C.cat.assoc, qf, qg, C.cat.comp_id]
    · dsimp only [qi]
      rw [C.cat.assoc, qg, qf, C.cat.comp_id]
  · apply qh C
    · dsimp only [qi]
      rw [C.cat.assoc, qf, qg, C.cat.comp_id]
    · dsimp only [qi]
      rw [C.cat.assoc, qg, qf, C.cat.comp_id]

private theorem qk (C : CFO) (A B : C.cat.Obj) :
    C.isFib (qd C A B) := by
  have heq : qd C A B = C.cat.comp (qc C B A) (qi C A B) := by
    rw [qi, qf]
  rw [heq]
  exact C.fib_comp _ _ (C.pbFst_isFib _ _ _) (C.iso_isFib _ (qj C A B))

private def d0 (C : CFO) (Y : C.cat.Obj) : C.cat.Hom (C.pathObj Y) Y :=
  C.cat.comp (qc C Y Y) (C.pathEnd Y)

private def d1 (C : CFO) (Y : C.cat.Obj) : C.cat.Hom (C.pathObj Y) Y :=
  C.cat.comp (qd C Y Y) (C.pathEnd Y)

private theorem ql (C : CFO) (Y : C.cat.Obj) : C.isFib (d0 C Y) :=
  C.fib_comp _ _ (C.pbFst_isFib _ _ _) (C.pathEnd_isFib Y)

private theorem qm (C : CFO) (Y : C.cat.Obj) :
    C.cat.comp (d0 C Y) (C.pathRefl Y) = C.cat.id Y :=
  (C.cat.assoc (qc C Y Y) (C.pathEnd Y) (C.pathRefl Y)).symm.trans (C.pathEnd_fst_refl Y)

private theorem qn (C : CFO) (Y : C.cat.Obj) :
    C.cat.comp (d1 C Y) (C.pathRefl Y) = C.cat.id Y :=
  (C.cat.assoc (qd C Y Y) (C.pathEnd Y) (C.pathRefl Y)).symm.trans (C.pathEnd_snd_refl Y)

private theorem qo (C : CFO) (Y : C.cat.Obj) : C.isWeq (d0 C Y) := by
  apply C.weq_of_comp_right (d0 C Y) (C.pathRefl Y)
  · rw [qm]
    exact q9 C Y
  · exact C.pathRefl_isWeq Y

private def qp (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) : C.cat.Obj :=
  C.pbObj (d0 C Y) (ql C Y) f

private def qq (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.cat.Hom (qp C f) A :=
  C.pbFst (d0 C Y) (ql C Y) f

private def qr (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.cat.Hom (qp C f) (C.pathObj Y) :=
  C.pbSnd (d0 C Y) (ql C Y) f

private theorem qs (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.cat.comp f (qq C f) = C.cat.comp (d0 C Y) (qr C f) :=
  C.pbComm (d0 C Y) (ql C Y) f

private theorem qt (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.isFib (qq C f) :=
  C.pbFst_isFib (d0 C Y) (ql C Y) f

private theorem qu (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.isWeq (qq C f) :=
  C.pbFst_isWeq (d0 C Y) (ql C Y) f (qo C Y)

private theorem qv (C : CFO) {A Y : C.cat.Obj} (f : C.cat.Hom A Y) :
    C.isFib (C.cat.comp (d1 C Y) (qr C f)) := by
  let fId : C.cat.Hom (qb C A Y) (qb C Y Y) :=
    qe C (C.cat.comp f (qc C A Y)) (qd C A Y)
  let Q : C.cat.Obj := C.pbObj (C.pathEnd Y) (C.pathEnd_isFib Y) fId
  let q1 : C.cat.Hom Q (qb C A Y) := C.pbFst (C.pathEnd Y) (C.pathEnd_isFib Y) fId
  let q2 : C.cat.Hom Q (C.pathObj Y) := C.pbSnd (C.pathEnd Y) (C.pathEnd_isFib Y) fId
  let uP : C.cat.Hom (qp C f) (qb C A Y) :=
    qe C (qq C f) (C.cat.comp (d1 C Y) (qr C f))
  have hP : C.cat.comp fId uP = C.cat.comp (C.pathEnd Y) (qr C f) := by
    apply qh C
    · rw [C.cat.assoc, qf, ← C.cat.assoc, qf, qs]
      exact (C.cat.assoc (qc C Y Y) (C.pathEnd Y) (qr C f)).symm
    · rw [C.cat.assoc, qg, qg]
      exact (C.cat.assoc (qd C Y Y) (C.pathEnd Y) (qr C f)).symm
  let phi : C.cat.Hom (qp C f) Q :=
    C.pbLift (C.pathEnd Y) (C.pathEnd_isFib Y) fId uP (qr C f) hP
  have hphi_fst : C.cat.comp q1 phi = uP := C.pbLift_fst _ _ _ _ _ _
  have hphi_snd : C.cat.comp q2 phi = qr C f := C.pbLift_snd _ _ _ _ _ _
  have hQ : C.cat.comp f (C.cat.comp (qc C A Y) q1) = C.cat.comp (d0 C Y) q2 := by
    have hcomm : C.cat.comp fId q1 = C.cat.comp (C.pathEnd Y) q2 :=
      C.pbComm (C.pathEnd Y) (C.pathEnd_isFib Y) fId
    have h1 := congrArg (C.cat.comp (qc C Y Y)) hcomm
    rw [C.cat.assoc, qf, ← C.cat.assoc] at h1
    exact h1.trans (C.cat.assoc (qc C Y Y) (C.pathEnd Y) q2)
  let psi : C.cat.Hom Q (qp C f) :=
    C.pbLift (d0 C Y) (ql C Y) f (C.cat.comp (qc C A Y) q1) q2 hQ
  have hpsi_fst : C.cat.comp (qq C f) psi = C.cat.comp (qc C A Y) q1 :=
    C.pbLift_fst _ _ _ _ _ _
  have hpsi_snd : C.cat.comp (qr C f) psi = q2 :=
    C.pbLift_snd _ _ _ _ _ _
  have hphi_iso : IsIso C.cat phi := by
    refine ⟨psi, ?_, ?_⟩
    · apply C.pbLift_uniq (d0 C Y) (ql C Y) f
      · change C.cat.comp (qq C f) (C.cat.comp psi phi) =
          C.cat.comp (qq C f) (C.cat.id _)
        rw [C.cat.assoc, hpsi_fst, ← C.cat.assoc, hphi_fst, qf, C.cat.comp_id]
      · change C.cat.comp (qr C f) (C.cat.comp psi phi) =
          C.cat.comp (qr C f) (C.cat.id _)
        rw [C.cat.assoc, hpsi_snd, hphi_snd, C.cat.comp_id]
    · apply C.pbLift_uniq (C.pathEnd Y) (C.pathEnd_isFib Y) fId
      · change C.cat.comp q1 (C.cat.comp phi psi) = C.cat.comp q1 (C.cat.id Q)
        rw [C.cat.assoc, hphi_fst, C.cat.comp_id]
        apply qh C
        · rw [C.cat.assoc, qf, hpsi_fst]
        · rw [C.cat.assoc, qg, ← C.cat.assoc, hpsi_snd]
          have hcomm : C.cat.comp fId q1 = C.cat.comp (C.pathEnd Y) q2 :=
            C.pbComm (C.pathEnd Y) (C.pathEnd_isFib Y) fId
          have h2 := congrArg (C.cat.comp (qd C Y Y)) hcomm
          rw [C.cat.assoc, qg] at h2
          exact (h2.trans (C.cat.assoc (qd C Y Y) (C.pathEnd Y) q2)).symm
      · change C.cat.comp q2 (C.cat.comp phi psi) = C.cat.comp q2 (C.cat.id Q)
        rw [C.cat.assoc, hphi_snd, hpsi_snd, C.cat.comp_id]
  have hfac : C.cat.comp (d1 C Y) (qr C f) =
      C.cat.comp (qd C A Y) (C.cat.comp q1 phi) := by
    rw [hphi_fst, qg]
  rw [hfac]
  exact C.fib_comp _ _ (qk C A Y)
    (C.fib_comp _ _ (C.pbFst_isFib _ _ _) (C.iso_isFib _ hphi_iso))

private def qw (C : CFO) {X Y : C.cat.Obj} (s : SpanObj C X Y) : FibSpanObj C X Y where
  span := {
    apex := qp C s.right
    left := C.cat.comp s.left (qq C s.right)
    right := C.cat.comp (d1 C Y) (qr C s.right)
    left_trivFib :=
      ⟨C.weq_comp _ _ s.left_trivFib.1 (qu C s.right),
       C.fib_comp _ _ s.left_trivFib.2 (qt C s.right)⟩
  }
  right_fib := qv C s.right

private def qx (C : CFO) {X Y : C.cat.Obj} {s t : SpanObj C X Y}
    (m : SpanHom C s t) : C.cat.Hom (qp C s.right) (qp C t.right) :=
  C.pbLift (d0 C Y) (ql C Y) t.right
    (C.cat.comp m.hom (qq C s.right))
    (qr C s.right)
    (by rw [C.cat.assoc, m.right_comm, qs])

private theorem qy (C : CFO) {X Y : C.cat.Obj} {s t : SpanObj C X Y}
    (m : SpanHom C s t) :
    C.cat.comp (qq C t.right) (qx C m) =
      C.cat.comp m.hom (qq C s.right) :=
  C.pbLift_fst _ _ _ _ _ _

private theorem qz (C : CFO) {X Y : C.cat.Obj} {s t : SpanObj C X Y}
    (m : SpanHom C s t) :
    C.cat.comp (qr C t.right) (qx C m) = qr C s.right :=
  C.pbLift_snd _ _ _ _ _ _

private def qA (C : CFO) {X Y : C.cat.Obj} {s t : SpanObj C X Y}
    (m : SpanHom C s t) : SpanHom C (qw C s).span (qw C t).span where
  hom := qx C m
  left_comm := by
    dsimp only [qw]
    rw [← C.cat.assoc, qy, C.cat.assoc, m.left_comm]
  right_comm := by
    dsimp only [qw]
    rw [← C.cat.assoc, qz]

private def qB (C : CFO) (X Y : C.cat.Obj) :
    Func (SpanCat C X Y) (SpanCat' C X Y) where
  obj s := qw C s
  map m := qA C m
  map_id s := by
    dsimp only [SpanCat, SpanCat', qA]
    congr 1
    apply C.pbLift_uniq (d0 C Y) (ql C Y) s.right
    · have hL := qy C ((SpanCat C X Y).id s)
      dsimp only [SpanCat] at hL
      rw [C.cat.id_comp] at hL
      have hR : C.cat.comp (qq C s.right) (C.cat.id (qp C s.right)) =
          qq C s.right := C.cat.comp_id _
      exact hL.trans hR.symm
    · have hL := qz C ((SpanCat C X Y).id s)
      have hR : C.cat.comp (qr C s.right) (C.cat.id (qp C s.right)) =
          qr C s.right := C.cat.comp_id _
      exact hL.trans hR.symm
  map_comp {s t u} g f := by
    dsimp only [SpanCat, SpanCat', qA]
    congr 1
    apply C.pbLift_uniq (d0 C Y) (ql C Y) u.right
    · have hL := qy C ((SpanCat C X Y).comp g f)
      dsimp only [SpanCat] at hL
      have hR : C.cat.comp (qq C u.right)
          (C.cat.comp (qx C g) (qx C f)) =
          C.cat.comp (C.cat.comp g.hom f.hom) (qq C s.right) := by
        rw [C.cat.assoc, qy C g, ← C.cat.assoc, qy C f, C.cat.assoc]
      exact hL.trans hR.symm
    · have hL := qz C ((SpanCat C X Y).comp g f)
      have hR : C.cat.comp (qr C u.right)
          (C.cat.comp (qx C g) (qx C f)) =
          qr C s.right := by
        rw [C.cat.assoc, qz C g, qz C f]
      exact hL.trans hR.symm

private def qC (C : CFO) {X Y : C.cat.Obj} (s : SpanObj C X Y) :
    C.cat.Hom s.apex (qp C s.right) :=
  C.pbLift (d0 C Y) (ql C Y) s.right
    (C.cat.id s.apex)
    (C.cat.comp (C.pathRefl Y) s.right)
    (by rw [C.cat.comp_id, C.cat.assoc, qm, C.cat.id_comp])

private theorem qD (C : CFO) {X Y : C.cat.Obj} (s : SpanObj C X Y) :
    C.cat.comp (qq C s.right) (qC C s) = C.cat.id s.apex :=
  C.pbLift_fst _ _ _ _ _ _

private theorem qE (C : CFO) {X Y : C.cat.Obj} (s : SpanObj C X Y) :
    C.cat.comp (qr C s.right) (qC C s) = C.cat.comp (C.pathRefl Y) s.right :=
  C.pbLift_snd _ _ _ _ _ _

private def qF (C : CFO) {X Y : C.cat.Obj} (s : SpanObj C X Y) :
    SpanHom C s (qw C s).span where
  hom := qC C s
  left_comm := by
    dsimp only [qw]
    rw [← C.cat.assoc, qD, C.cat.comp_id]
  right_comm := by
    dsimp only [qw]
    rw [← C.cat.assoc, qE, C.cat.assoc, qn, C.cat.id_comp]

private theorem qG (C : CFO) {X Y : C.cat.Obj} {s t : SpanObj C X Y}
    (m : SpanHom C s t) :
    (SpanCat C X Y).comp (qF C t) m =
      (SpanCat C X Y).comp (qA C m) (qF C s) := by
  dsimp only [SpanCat, qF, qA]
  congr 1
  apply C.pbLift_uniq (d0 C Y) (ql C Y) t.right
  · change C.cat.comp (qq C t.right) (C.cat.comp (qC C t) m.hom) =
      C.cat.comp (qq C t.right) (C.cat.comp (qx C m) (qC C s))
    rw [C.cat.assoc, qD, C.cat.id_comp,
        C.cat.assoc, qy, ← C.cat.assoc, qD, C.cat.comp_id]
  · change C.cat.comp (qr C t.right) (C.cat.comp (qC C t) m.hom) =
      C.cat.comp (qr C t.right) (C.cat.comp (qx C m) (qC C s))
    rw [C.cat.assoc, qE, ← C.cat.assoc, m.right_comm,
        C.cat.assoc, qz, qE]

private def qH (C : CFO) (X Y : C.cat.Obj) :
    NatTrans (q0 (SpanCat C X Y)) (q3 (spanIncl C X Y) (qB C X Y)) where
  app s := qF C s
  naturality m := qG C m

private def replaceUnit' (C : CFO) (X Y : C.cat.Obj) :
    NatTrans (q0 (SpanCat' C X Y)) (q3 (qB C X Y) (spanIncl C X Y)) where
  app s := qF C s.span
  naturality m := qG C m

private def spanInclHomotopyEquiv (C : CFO) (X Y : C.cat.Obj) :
    IsSimpHomotopyEquiv (nerveMap (spanIncl C X Y)) where
  inv := nerveMap (qB C X Y)
  leftHomotopy := q7 (spanIncl C X Y) (qB C X Y) (replaceUnit' C X Y)
  rightHomotopy := q7 (qB C X Y) (spanIncl C X Y) (qH C X Y)

private structure SetoidObj : Type 1 where
  carrier : Type
  rel : carrier → carrier → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

private structure SetoidHom (A B : SetoidObj) : Type where
  fn : A.carrier → B.carrier
  resp : ∀ {x y}, A.rel x y → B.rel (fn x) (fn y)

private def qI : Cat where
  Obj := SetoidObj
  Hom := SetoidHom
  id A := { fn := fun x => x, resp := fun h => h }
  comp g f := { fn := fun x => g.fn (f.fn x), resp := fun h => g.resp (f.resp h) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def qJ {A B : SetoidObj} (f : SetoidHom A B) : Prop :=
  (∀ x y : A.carrier, B.rel (f.fn x) (f.fn y) → A.rel x y) ∧
  (∀ b : B.carrier, ∃ a : A.carrier, B.rel (f.fn a) b)

private def qK {A B : SetoidObj} (f : SetoidHom A B) : Prop :=
  ∀ (a : A.carrier) (b : B.carrier), B.rel (f.fn a) b →
    ∃ a' : A.carrier, A.rel a a' ∧ f.fn a' = b

private def qL : SetoidObj where
  carrier := PUnit
  rel _ _ := True
  refl _ := True.intro
  symm _ := True.intro
  trans _ _ := True.intro

private def qM {A B C : SetoidObj} (p : SetoidHom A B) (g : SetoidHom C B) :
    SetoidObj where
  carrier := { q : C.carrier × A.carrier // g.fn q.1 = p.fn q.2 }
  rel q₁ q₂ := C.rel q₁.1.1 q₂.1.1 ∧ A.rel q₁.1.2 q₂.1.2
  refl q := ⟨C.refl q.1.1, A.refl q.1.2⟩
  symm h := ⟨C.symm h.1, A.symm h.2⟩
  trans h₁ h₂ := ⟨C.trans h₁.1 h₂.1, A.trans h₁.2 h₂.2⟩

private def qN (Y : SetoidObj) : SetoidObj where
  carrier := { q : Y.carrier × Y.carrier // Y.rel q.1 q.2 }
  rel q₁ q₂ := Y.rel q₁.1.1 q₂.1.1 ∧ Y.rel q₁.1.2 q₂.1.2
  refl q := ⟨Y.refl q.1.1, Y.refl q.1.2⟩
  symm h := ⟨Y.symm h.1, Y.symm h.2⟩
  trans h₁ h₂ := ⟨Y.trans h₁.1 h₂.1, Y.trans h₁.2 h₂.2⟩

private def qO : CFO where
  cat := qI
  isWeq f := qJ f
  isFib f := qK f
  iso_isWeq {A B} f := by
    rintro ⟨g, hgf, hfg⟩
    constructor
    · intro x y h
      have hx : g.fn (f.fn x) = x := congrFun (congrArg SetoidHom.fn hgf) x
      have hy : g.fn (f.fn y) = y := congrFun (congrArg SetoidHom.fn hgf) y
      rw [← hx, ← hy]
      exact g.resp h
    · intro b
      refine ⟨g.fn b, ?_⟩
      have hb : f.fn (g.fn b) = b := congrFun (congrArg SetoidHom.fn hfg) b
      rw [hb]
      exact B.refl b
  iso_isFib {A B} f := by
    rintro ⟨g, hgf, hfg⟩ a b h
    refine ⟨g.fn b, ?_, congrFun (congrArg SetoidHom.fn hfg) b⟩
    have ha : g.fn (f.fn a) = a := congrFun (congrArg SetoidHom.fn hgf) a
    rw [← ha]
    exact g.resp h
  weq_comp {A B C} g f hg hf := by
    refine ⟨fun x y h => hf.1 x y (hg.1 _ _ h), fun c => ?_⟩
    rcases hg.2 c with ⟨b, hb⟩
    rcases hf.2 b with ⟨a, ha⟩
    exact ⟨a, C.trans (g.resp ha) hb⟩
  weq_of_comp_left {A B C} g f hgf hg := by
    refine ⟨fun x y h => hgf.1 x y (g.resp h), fun b => ?_⟩
    rcases hgf.2 (g.fn b) with ⟨a, ha⟩
    exact ⟨a, hg.1 _ _ ha⟩
  weq_of_comp_right {A B C} g f hgf hf := by
    refine ⟨fun x y h => ?_, fun c => ?_⟩
    · rcases hf.2 x with ⟨a, ha⟩
      rcases hf.2 y with ⟨b, hb⟩
      have h1 : C.rel (g.fn (f.fn a)) (g.fn (f.fn b)) :=
        C.trans (g.resp ha) (C.trans h (g.resp (B.symm hb)))
      exact B.trans (B.symm ha) (B.trans (f.resp (hgf.1 a b h1)) hb)
    · rcases hgf.2 c with ⟨a, ha⟩
      exact ⟨f.fn a, ha⟩
  fib_comp {A B C} g f hg hf a c h := by
    rcases hg (f.fn a) c h with ⟨b', hb', hgb'⟩
    rcases hf a b' hb' with ⟨a', ha', hfa'⟩
    exact ⟨a', ha', by dsimp only [qI]; rw [hfa', hgb']⟩
  term := qL
  toTerm _ := { fn := fun _ => PUnit.unit, resp := fun _ => True.intro }
  toTerm_uniq f g := by
    cases f with
    | mk fn1 _ =>
      cases g with
      | mk fn2 _ =>
        congr 1
        funext x
        cases fn1 x
        cases fn2 x
        rfl
  toTerm_isFib A a b _ := ⟨a, A.refl a, by cases b; rfl⟩
  pbObj p _ g := qM p g
  pbFst _ _ _ := { fn := fun q => q.1.1, resp := fun h => h.1 }
  pbSnd _ _ _ := { fn := fun q => q.1.2, resp := fun h => h.2 }
  pbComm _ _ _ := by
    dsimp only [qI]
    congr 1
    funext q
    exact q.2
  pbLift _ _ _ u v h := {
    fn := fun z => ⟨(u.fn z, v.fn z), congrFun (congrArg SetoidHom.fn h) z⟩
    resp := fun hz => ⟨u.resp hz, v.resp hz⟩
  }
  pbLift_fst _ _ _ _ _ _ := rfl
  pbLift_snd _ _ _ _ _ _ := rfl
  pbLift_uniq _ _ _ h₁ h₂ hf hs := by
    cases h₁ with
    | mk fn1 _ =>
      cases h₂ with
      | mk fn2 _ =>
        congr 1
        funext z
        have h1 : (fn1 z).1.1 = (fn2 z).1.1 := congrFun (congrArg SetoidHom.fn hf) z
        have h2 : (fn1 z).1.2 = (fn2 z).1.2 := congrFun (congrArg SetoidHom.fn hs) z
        apply Subtype.ext
        exact Prod.ext h1 h2
  pbFst_isFib {A B C} p hp g q c' hc' := by
    have hb : B.rel (p.fn q.1.2) (g.fn c') := by
      rw [← q.2]
      exact g.resp hc'
    rcases hp q.1.2 (g.fn c') hb with ⟨a', ha', hpa'⟩
    exact ⟨⟨(c', a'), hpa'.symm⟩, ⟨hc', ha'⟩, rfl⟩
  pbFst_isWeq {A B C} p hp g hpw := by
    constructor
    · intro q₁ q₂ h1
      refine ⟨h1, hpw.1 _ _ ?_⟩
      rw [← q₁.2, ← q₂.2]
      exact g.resp h1
    · intro c
      rcases hpw.2 (g.fn c) with ⟨a₀, ha₀⟩
      rcases hp a₀ (g.fn c) ha₀ with ⟨a, _, hpa⟩
      exact ⟨⟨(c, a), hpa.symm⟩, C.refl c⟩
  pathObj Y := qN Y
  pathRefl Y := {
    fn := fun y => ⟨(y, y), Y.refl y⟩
    resp := fun h => ⟨h, h⟩
  }
  pathEnd Y := {
    fn := fun q => ⟨q.1, rfl⟩
    resp := fun h => h
  }
  pathRefl_isWeq Y := by
    refine ⟨fun _ _ h => h.1, fun q => ?_⟩
    exact ⟨q.1.1, ⟨Y.refl q.1.1, q.2⟩⟩
  pathEnd_isFib Y q r hr := by
    have hrel : Y.rel r.1.1 r.1.2 := Y.trans (Y.symm hr.1) (Y.trans q.2 hr.2)
    refine ⟨⟨r.1, hrel⟩, hr, ?_⟩
    apply Subtype.ext
    rfl
  pathEnd_fst_refl _ := rfl
  pathEnd_snd_refl _ := rfl

private def qP : SetoidObj where
  carrier := Bool
  rel _ _ := True
  refl _ := True.intro
  symm _ := True.intro
  trans _ _ := True.intro

private theorem witness_nondegenerate :
    ∃ (C : CFO) (X Y : C.cat.Obj),
      Nonempty (SpanCat' C X Y).Obj ∧
      ∃ s : (SpanCat C X Y).Obj, ¬ C.isFib s.right := by
  refine ⟨qO, qL, qP, ?_, ?_⟩
  · refine ⟨{
      span := {
        apex := qP
        left := qO.toTerm qP
        right := qI.id qP
        left_trivFib :=
          ⟨⟨fun _ _ _ => True.intro, fun _ => ⟨false, True.intro⟩⟩,
           qO.toTerm_isFib qP⟩
      }
      right_fib := qa qO qP
    }⟩
  · refine ⟨{
      apex := qL
      left := qI.id qL
      right := { fn := fun _ => false, resp := fun _ => True.intro }
      left_trivFib := ⟨q9 qO qL, qa qO qL⟩
    }, ?_⟩
    intro hfib
    rcases hfib PUnit.unit true True.intro with ⟨_, _, hEq⟩
    cases hEq

end OMA.P_mo_180494

theorem OMA.solution : type_of% @OMA.S_mo_180494.main :=
  ⟨fun C X Y => ⟨OMA.P_mo_180494.spanInclHomotopyEquiv C X Y⟩,
   OMA.P_mo_180494.witness_nondegenerate⟩
