import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Case `M 2 0 = ?A` of the four-state tree enumeration. Every machine of the class is in one of
four situations: all eight transitions are defined (the one-state reader pair works); a guarded
segment repeats within 107 steps (excluded by hypothesis); it is one of the 28 listed tables;
or it has a FAR reader pair, given explicitly and checked by the kernel.

The table, position, guarded-segment and repetition machinery (everything up to
`findRepAux_sound`) and the shape of the tree walk come from the merged proof
`BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1` by @pageman, with certificates by
@hyprspacecoyote. The case split is the reduction by @zacb03. New here: the hypotheses are
joined with the negated FAR conclusion, so every leaf ends in `False`; leaf certificates are
reader pairs in the statement's own form; the advice is one packed number per root.
-/
-- Credit: @lorenzopi
namespace OMA.BB4C0A

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move
  deriving DecidableEq

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : startPos.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h


-- ============================================================
-- The step's hypotheses, with the FAR conclusion negated
-- ============================================================

/-- The encoding used by the step statement for its excluded machines. -/
def entry (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def listed : List ℕ :=
  [394870650, 515740378, 1336417724, 1408830431, 1627390098, 2446657396,
   2452336858, 2460855813, 2460855983, 3133858477, 3267241361, 3267325035,
   3267408318, 3267408386, 3672067699, 3673413691, 3673413861, 4079576433,
   4093775003, 4100731862, 4498257380, 5439716071, 5439804454, 5453953928,
   6745900956, 6775658997, 6778655859, 6852444036]

/-- The second disjunct of the step's conclusion: a FAR reader pair. -/
def FarConclusion (M : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
      M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
      ∃ q' z, M q a = some (some q', z)

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  UsedHyp M ∧
  NoRepeatHyp M ∧
  (∀ z ∈ listed, M ≠ entry z) ∧
  ¬ FarConclusion M

-- ============================================================
-- Leaf certificates
-- ============================================================

/-- Every transition is defined: the one-state reader pair accepting everything works. -/
def fullOK (tb : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a => (tb.get q a).isSome

theorem far_of_full {M : Machine4} {tb : Table} (hm : Matches M tb) (h : fullOK tb = true) :
    FarConclusion M := by
  refine ⟨1, 1, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => true, rfl, rfl, rfl, ?_⟩
  intro q a s t i j _
  have hq : (tb.get q a).isSome = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  obtain ⟨⟨st, wr, lf⟩, hmv⟩ := Option.isSome_iff_exists.mp hq
  refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hmv, ?_⟩
  cases lf <;> rfl

/-- A FAR reader pair, packed in one number. -/
structure FarData where
  n : ℕ
  m : ℕ
  lc : ℕ
  rc : ℕ
  sb : ℕ

def decodeFar (v : ℕ) : FarData :=
  let n := v % 16 + 1
  let v1 := v / 16
  let m := v1 % 64 + 1
  let v2 := v1 / 64
  let v3 := v2 / n ^ (2 * n)
  ⟨n, m, v2 % n ^ (2 * n), v3 % m ^ (2 * m), v3 / m ^ (2 * m)⟩

def FarData.L (d : FarData) (s i : ℕ) : ℕ := d.lc / d.n ^ (2 * i + s) % d.n
def FarData.R (d : FarData) (t j : ℕ) : ℕ := d.rc / d.m ^ (2 * j + t) % d.m
def FarData.S (d : FarData) (q a i j : ℕ) : Bool := d.sb.testBit (((q * 2 + a) * d.n + i) * d.m + j)

def FarData.stepOK (d : FarData) (tb : Table) (q : State) (a : Symbol) (s t i j : ℕ) : Bool :=
  !(d.S q.val a.val (d.L s i) (d.R t j)) ||
    match tb.get q a with
    | none => false
    | some mv =>
      if mv.left then d.S mv.state.val s i (d.R mv.write.val (d.R t j))
      else d.S mv.state.val t (d.L mv.write.val (d.L s i)) j

def FarData.ok (d : FarData) (tb : Table) : Bool :=
  Nat.beq (d.L 0 0) 0 && Nat.beq (d.R 0 0) 0 && d.S 0 0 0 0 &&
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.range 2).all fun s => (List.range 2).all fun t =>
      (List.range d.n).all fun i => (List.range d.m).all fun j => d.stepOK tb q a s t i j

theorem far_of_ok {M : Machine4} {tb : Table} (hm : Matches M tb) {d : FarData}
    (hn : 0 < d.n) (hmpos : 0 < d.m) (h : d.ok tb = true) : FarConclusion M := by
  simp only [FarData.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL0, hR0⟩, hS0⟩, hall⟩ := h
  refine ⟨d.n, d.m, ⟨0, hn⟩, ⟨0, hmpos⟩, fun s i => ⟨d.L s.val i.val, Nat.mod_lt _ hn⟩,
    fun t j => ⟨d.R t.val j.val, Nat.mod_lt _ hmpos⟩, fun q a i j => d.S q.val a.val i.val j.val,
    Fin.ext (Nat.eq_of_beq_eq_true hL0), Fin.ext (Nat.eq_of_beq_eq_true hR0), hS0, ?_⟩
  intro q a s t i j hS
  have hstep : d.stepOK tb q a s.val t.val i.val j.val = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_finRange q)) a (List.mem_finRange a))
      s.val (List.mem_range.mpr s.isLt)) t.val (List.mem_range.mpr t.isLt))
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hS' : d.S q.val a.val (d.L s.val i.val) (d.R t.val j.val) = true := hS
  simp only [FarData.stepOK, hS', Bool.not_true, Bool.false_or] at hstep
  cases hget : tb.get q a with
  | none => simp [hget] at hstep
  | some mv =>
    rw [hget] at hstep
    obtain ⟨st, wr, lf⟩ := mv
    refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hget, ?_⟩
    cases lf <;> simpa using hstep

def farOK (tb : Table) (v : ℕ) : Bool := (decodeFar v).ok tb

theorem far_of_farOK {M : Machine4} {tb : Table} (hm : Matches M tb) {v : ℕ}
    (h : farOK tb v = true) : FarConclusion M :=
  far_of_ok hm (Nat.succ_pos _) (Nat.succ_pos _) h

/-- Slot code used by `entry`: 16 for an undefined transition. -/
def slotCode : Option Move → ℕ
  | none => 16
  | some m => 4 * m.state.val + 2 * m.write.val + (if m.left then 0 else 1)

/-- The machine value of a table slot. -/
def slotCmd : Option Move → Option (Option State × Stmt Symbol)
  | none => none
  | some m => m.command

theorem entry_slot (z : ℕ) (q : State) (a : Symbol) (o : Option Move)
    (h : z / 17 ^ (2 * q.val + a.val) % 17 = slotCode o) :
    entry z q a = slotCmd o := by
  unfold entry
  dsimp only
  rw [h]
  rcases o with _ | ⟨st, wr, lf⟩
  · rfl
  · fin_cases st <;> fin_cases wr <;> cases lf <;> rfl

def slotsMatch (tb : Table) (z : ℕ) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    Nat.beq (z / 17 ^ (2 * q.val + a.val) % 17) (slotCode (tb.get q a))

/-- The history lists every step below 107. -/
def covers (hist : List HistItem) : Bool :=
  (List.range 107).all fun i => hist.any fun h => Nat.beq h.step i

/-- Every slot read before step 107 is defined in the table. -/
def visitedDefined (tb : Table) (hist : List HistItem) : Bool :=
  hist.all fun h => !(Nat.blt h.step 107) || (tb.get h.c.state h.c.head).isSome

def listedOK (tb : Table) (hist : List HistItem) : Bool :=
  covers hist && visitedDefined tb hist && listed.any (slotsMatch tb)

theorem listed_contra {M : Machine4} {tb : Table} {hist : List HistItem} (hm : Matches M tb)
    (hG : GoodMachine M) (hv : HistValid M hist) (h : listedOK tb hist = true) : False := by
  simp only [listedOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcov, hvis⟩, hz⟩ := h
  obtain ⟨z, hzmem, hzm⟩ := List.any_eq_true.mp hz
  apply hG.2.2.2.2.1 z hzmem
  funext q a
  have hslot := List.all_eq_true.mp (List.all_eq_true.mp hzm q (List.mem_finRange q)) a
    (List.mem_finRange a)
  rw [entry_slot z q a (tb.get q a) (Nat.eq_of_beq_eq_true hslot)]
  cases hget : tb.get q a with
  | some mv => exact hm q a mv hget
  | none =>
    show M q a = none
    rcases hG.2.1 q a with hnone | hsome
    · exact hnone
    · exfalso
      obtain ⟨i, hi, t, hrun, hhead⟩ := (hG.2.2.1 q a).mpr hsome
      obtain ⟨h, hmem, hstep⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi))
      have hstep' : h.step = i := Nat.eq_of_beq_eq_true hstep
      have hrun' := (hv h hmem).2
      rw [hstep', hrun] at hrun'
      have hvd := List.all_eq_true.mp hvis h hmem
      have hlt : Nat.blt h.step 107 = true := by rw [hstep']; exact Nat.blt_eq.mpr hi
      rw [hlt] at hvd
      simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hrun'
      obtain ⟨hq, ht⟩ := hrun'
      have ha : h.c.head = a := by rw [← hhead, ht]
      rw [← hq, ha, hget] at hvd
      simp at hvd

def leafOK (tb : Table) (hist : List HistItem) (v : ℕ) : Bool :=
  if Nat.beq v 0 then fullOK tb
  else if Nat.beq v 1 then listedOK tb hist
  else farOK tb (v - 2)

theorem leaf_contra {M : Machine4} {tb : Table} {hist : List HistItem} {v : ℕ}
    (hm : Matches M tb) (hG : GoodMachine M) (hv : HistValid M hist)
    (h : leafOK tb hist v = true) : False := by
  unfold leafOK at h
  split at h
  · exact hG.2.2.2.2.2 (far_of_full hm h)
  · split at h
    · exact listed_contra hm hG hv h
    · exact hG.2.2.2.2.2 (far_of_farOK hm h)

-- ============================================================
-- Advice-guided tree walk (adapted from the merged walk, without state symmetry)
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : Table) (q : State) (a : Symbol) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

theorem fullOK_of_card {tb : Table} (h : (holes tb).card = 0) : fullOK tb = true := by
  rw [Finset.card_eq_zero] at h
  refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => ?_
  have hn : (q, a) ∉ holes tb := by rw [h]; exact Finset.notMem_empty _
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  exact Option.ne_none_iff_isSome.mp hn

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepResult where
  | rep
  | done (cur : HistItem) (prev : List HistItem)
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

/-- `f n`, written so that kernel evaluation computes `n` once, before `f` uses it. Without it
the step and position of every history item stay unevaluated chains back to the start. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def limitedStep (stop : ℕ) (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, cur, prev => .done cur prev
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      forceNat (cur.step + 1) fun nstep =>
      forceNat (if m.left then cur.pos - 1 else cur.pos + 1) fun npos =>
        if Nat.beq nstep stop && findRep tb ⟨nstep, npos, cur.c.move m⟩ (cur :: prev) then
          .rep
        else
          limitedStep stop tb rem ⟨nstep, npos, cur.c.move m⟩ (cur :: prev)

theorem limitedStep_sound (stop : ℕ) {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M) {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107) (hv : HistValid M (cur :: prev)) :
    match limitedStep stop tb rem cur prev with
    | .rep => False
    | .done cur' prev' => HistValid M (cur' :: prev')
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧ HistValid M (cur' :: prev') := by
  induction rem generalizing cur prev with
  | zero => simpa [limitedStep] using hv
  | succ rem ih =>
    unfold limitedStep
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv⟩
    | some m =>
      simp only [ht, forceNat_eq]
      have ⟨_, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      by_cases hrep : (Nat.beq (cur.step + 1) stop && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv

/-- Reads one number from the advice stream: 16-bit digits, a digit at least `2^15` announces
how many digits the next (large) number takes. -/
def next (s : ℕ) : ℕ × ℕ :=
  let d := s % 65536
  let s' := s / 65536
  if Nat.blt d 32768 then (d, s')
  else (s' % 65536 ^ (d - 32768), s' / 65536 ^ (d - 32768))

def checkMoves (f : Move → ℕ → Option ℕ) : List Move → ℕ → Option ℕ
  | [], s => some s
  | m :: ms, s =>
    match f m s with
    | none => none
    | some s' => checkMoves f ms s'

theorem checkMoves_each {f : Move → ℕ → Option ℕ} {ms : List Move}
    {a b : ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

/-- Advice per node: `0, v` closes the node with leaf certificate `v`; `s + 1` runs the
machine with a repetition check at step `s`, then branches on the next undefined slot or,
at step 107, reads a leaf certificate. -/
def gtree : ℕ → Table → ℕ → HistItem → List HistItem → ℕ → Option ℕ
  | 0, _, _, _, _, _ => none
  | f + 1, tb, rem, cur, prev, s0 =>
    forceNat s0 fun s =>
    if Nat.beq (next s).1 0 then
      if leafOK tb (cur :: prev) (next (next s).2).1 then some (next (next s).2).2 else none
    else
      match limitedStep ((next s).1 - 1) tb rem cur prev with
      | .rep => some (next s).2
      | .done cur' prev' =>
        if leafOK tb (cur' :: prev') (next (next s).2).1 then some (next (next s).2).2 else none
      | .missing q a rem' cur' prev' =>
        if Nat.beq f 0 then some (next s).2
        else checkMoves (fun m s' => gtree f (tb.set q a m) rem' cur' prev' s') moves16 (next s).2

theorem gtree_sound {f : ℕ} {tb : Table} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {s s' : ℕ} (hCount : (holes tb).card ≤ f) (hCheck : gtree f tb rem cur prev s = some s') :
    ∀ M : Machine4, GoodMachine M → Matches M tb → cur.step + rem = 107 →
      HistValid M (cur :: prev) → False := by
  induction f generalizing tb rem cur prev s s' with
  | zero => simp [gtree] at hCheck
  | succ f ih =>
    intro M hG hm hsum hv
    unfold gtree at hCheck
    rw [forceNat_eq] at hCheck
    split at hCheck
    · split at hCheck
      · rename_i hleaf
        exact leaf_contra hm hG hv hleaf
      · simp at hCheck
    · have hstep := limitedStep_sound ((next s).1 - 1) hm hG hsum hv
      split at hCheck
      · rename_i hsl
        rw [hsl] at hstep
        exact hstep
      · rename_i cur' prev' hsl
        rw [hsl] at hstep
        split at hCheck
        · rename_i hleaf
          exact leaf_contra hm hG hstep hleaf
        · simp at hCheck
      · rename_i q a rem' cur' prev' hsl
        rw [hsl] at hstep
        obtain ⟨hnone, hq_eq, ha_eq, hsum', _, hv'⟩ := hstep
        have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
        have hM_def : ∃ q' z, M q a = some (some q', z) := by
          rcases hG.2.1 q a with hMnone | hMsome
          · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
              rw [Machine.multiStep_succ, hcur'_run]
              simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
            have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
            obtain ⟨q0, t0, hrun107⟩ := hG.1
            rw [h107] at hrun107
            contradiction
          · exact hMsome
        obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : M q a = m.command := by
          cases d <;> simpa [m, Move.command] using hMqa
        have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
        split at hCheck
        · rename_i h0
          have h0' : f = 0 := Nat.eq_of_beq_eq_true h0
          have hcard : (holes (tb.set q a m)).card = 0 := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact hG.2.2.2.2.2 (far_of_full (matches_set hm hm_cmd) (fullOK_of_card hcard))
        · obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
          have hcard_next : (holes (tb.set q a m)).card ≤ f := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'

-- ============================================================
-- Roots: A0 = 0RB and B0 = 1LC are given, C0 = ?A is split four ways
-- ============================================================

def A0 : Move := ⟨1, 0, false⟩
def B0 : Move := ⟨2, 1, true⟩
def rootTable (c0 : Move) : Table := ((Table.empty.set 0 0 A0).set 1 0 B0).set 2 0 c0
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move A0⟩
def h2 : HistItem := ⟨2, 128, (startPos.move A0).move B0⟩

theorem root_matches {M : Machine4} {c0 : Move} (hA : M 0 0 = A0.command)
    (hB : M 1 0 = B0.command) (hC : M 2 0 = c0.command) : Matches M (rootTable c0) := by
  intro q a m h
  fin_cases q <;> fin_cases a <;>
    simp [rootTable, Table.set, Table.empty, Table.get] at h <;> subst h <;> assumption

theorem root_hist {M : Machine4} {c0 : Move} (hm : Matches M (rootTable c0)) :
    HistValid M [h2, h1, h0] := by
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm startPos A0 rfl
  have hrun2 : M.multiStep (Machine.init []) (1 + 1) = some h2.c.view := by
    rw [Machine.multiStep_succ, hrun1]
    exact step_move hm (startPos.move A0) B0 rfl
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide, hrun2⟩
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

theorem root_holes (c0 : Move) : (holes (rootTable c0)).card ≤ 5 := by
  obtain ⟨q, a, d⟩ := c0
  fin_cases q <;> fin_cases a <;> cases d <;> decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_0L : gtree 5 (rootTable ⟨0, 0, true⟩) 105 h2 [h1, h0]
    0x4 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_0R : gtree 5 (rootTable ⟨0, 0, false⟩) 105 h2 [h1, h0]
    0x6000800080009000800080008000d00090008000a0001000a00080001000800010001000a000800080001000800080009000900090008000900090009000800010008000800010008000800080001000800080008000d000900080001000c000100080001000800090009000a00080008000100010009000100090001000b0001000b00010001000100010001000100090009000100080009000900090008000900090009000800010008000800090008000800080001000700070007000700070001000600070008000800080007000800080008000700010009000a00090001000b0001000b000100010009000100010001000100090001000700070009000a000a000a0009000a000a000a000900010009000900090009000900090001000700070007000100060008000b0001000b000800080001000900080001000800010001000900080008000100090008000a000a000a000800090009000900080011000800080001000800080008000100090008000800090008000800010001000100080008000c00090008000c00080009000900010008000800010001000c0001000c000a000b000a000b0010000a000c000a0001000a0001000a00010008000a000a000a00080009000900090008000a00080008000900080008000800010007000700070007000700010009000b000b000d000d000b000c000c000c0001000d000b000b000b0011000b000b0001000b000b0009000a000a000a00090001000100010001003fa994640480030001000d000b000d0016000b000b000b000100010001000b00010009000900093d8965bf753def6ea0d20357fdc91184ec4480090001000f00010001000f0001834b0b19db8f4b67918ff3aad03480080001000f0001000f00010001000f00010011000f06d66166443def6ea7736676edc3f8e7d84480090001000f00010009000900010007000900090009000700080008000800070001000c0001000c000a000b000a000b000f000a000b000a000c000a000a000a0001000700070009000b000b000b0009000a000a000a00090001000900090009000900090009000100070007000700010006000800010001000100080001000b00010008000800080009000a000900080008000100010001000100010001000c00010001000c0001000a000b000a000100010001000a00010008000100010001000800090009000900080001000800080001000800080008000100010001000100010001000c000c000c0001000a0008c888951541407df9283380060001000a000100010001000a000100080001000a00010008000a000b000a0008000800080009000a0001000800080001000800080001000a000100080009000900090008000a00080008000b0008000800080001000800080001000100010001003fa994640480030001000b003fa994640480030001000b000b0009000c000900010001000900090001000800070007000700070007000100060007000800080008000700080008000800070001000100010001003fa994640480030001000b000b000b00120009000900090001000100010009000100070007000800070007000700010008000a000d000e001f0001000a0001000a00090001000b009c1d555fdb90058004000100090010000900090001000800090013000c000c0009000a000a000a0009000100090009000c00140009000900010008000100010001000d000a000a000b000a0009000d000b001c9d555fdb90058004000100090001000900090001000c00090001000d000d0009000a000a000a0009000d00090009000c000100090009000100080001000100010001003fa994640480030001000d003fa994640480030001000d000c000b000e000b00010001000b00010001000800090008000a000e0023001a000a0001001e0001000a0015000a0019000a000a000a000a00010008000800010008000a00140026001c002e0014000c000c000c000100010001000b000b00240014000b0001000a00080009000a000b000a000a000a000b000a000100010001000900090009000900090001000b000100010001000b000c000c000c000b0001000b000b000b0001000b000b00010009000a000a000a0009000a000a000a00090001000900090001000900090009000100080009000a0001000a0001000a0001000a000a0001000a00090009000900090009000100080009000a000a000a0009000a000a000a0009000100090009000a0009000900090001000a000b0b3beeb9b00480030001001e000a0001000e0001000a0001000a000b000a000a000a000a000100080008000800010006000600010008000800080009000c000b000c000c000b000d0001000d000c0001000b00010001000f000d000b000100080008000a000e000d0009000a00090001000100010008000b0008000800080001000b000a000b000b000a000b000b000b00010001000a000a000a000a000a000a000100090008000900090008000900090009000d00010008000800010008000800080001000d000c000d000c000c000100130001000c0001000c000e000d0011000d000f000100080008000100010001000900010009000e00010009000800010008000800080001000700090008000900090008000900090009000c00010008000800090008000800080001000a000b000a000d000c0001000d0001000d00010009000a0009000d000e000900010007000c00070001000600080007000800080007000800080008000d000c000d000c000c000100100001000c0001000c000d000d000e000d000c0001000a0009000a00090001000b0001000b00010001000900010001000900010009000100070007000a0009000a000a0009000a000a000a000d0001000900090009000900090009000100070007000700010006000c000f000d000d000b000c000b000c0001000100010001000b001b000b02e48806c5ab9032800400010001000c0008000a000900080009000900090001000900010008000900080008000800010008000c0008000900090008000900090009000100090008000800010008000800080001000c047fe480a42280030001000c000b000a000b000b000b000100010001000a000a000a000a000a000100090001000a000b000b000a000b000b000b0001000b000a000a000a000a000a000a00010009000d0001000d000d000b0001000b000d0001000100010001000b0001000b16c8b6416e034806188a685025981434800800010001000100080001000900080009000a000900010009000900080001000800080008000100070001000800090009000800090009000900010009000800080009000800080008000100010001000a000100010001000d000d000100010009000a000900010001000900010007000e00cc880dd7fd903280040001000e000d000c000d000d000d000100010001000c000c000c000c000c0001000700010007000b000b000d000d000b000c000c000c00010001000b000b000b40da10e44a42489fa0d20357fdc91184ec4480090001000b000b0001000700090009000700080008000800010001000e000d000b000c000b000c0001000100010001000b0001000b000b00010001000a0001000c000a000b000a000b0001000a000b000a0001000a000a000a000100070007000b0009000b000b0009000a000a000a00010001000900090009000900090009000100070007000700010007000d0010000d00010001000100010001000c000d000c000d000c0017000c00010001000d0008000d00010001000900010009000800010009000800090008000800080001000d000f000d00010001001700010001000c0001000c030340028c8cccc06bdf901580060001000c0013000c00010001000d0008000d00010008000900090009000c000100080008000f0008000800080001000d0001000d00010001000b0001000b000a0001000b000a000a000a000a000a0001000100080001000100010009000a00090008000c000a000800010008000800080001000b000100080001000100080009000900090001000c00080008000b0008000800080001000d03351de2640480030001000d00010001000100010001000b000d000b0001000b16c85b2000334a8b0cd1364d51ab902580080001000b0001000100010001000100010001000c0001000c000b000a00015cc71a961f49fb7ef7f7206c19fda85380090001000a0001000a000d000a00010007000800080007000e03351e98a40480030001000e00010001000d0001000d000c0001000d000c000c000c000c000c0001000700010001000b00010001000100090001000100010001000100010001000b0001000b000100010009000e00090009000a000a000a0001000900010009000a000900090009000100010001000c000100010009001200090001000c0009000d0001000100010001000100010009000900090009000a000a000a00010009000c0009000100090009000900010001047fe480a42280030001000f0012000c000d0001000d0001000100010001000c047fe480a422800300010001000c0001000a000100010001000100010010001100100001000f0001000f000f000f000f000f0001000a000100010001000100010009001000010001000b0010000b000a000100010001000100010009000100090009000a000a000a00010009000b0009000100090009000900010001000b0001000c895547df903280040001000d000900010009000103345079014b0fa9b04cea5468438007000100090001000a000b79a844ccfae450311d970828fc5da85380080001000b000100010009000900090009000a000a000a00010009000c0009000a00090009000900010001000b000100010001000e000100010001000100010001000a000a0001000a000100080001000b00010001000b000c000c000c0001000b000d000b0001000b000b000b00010008000100080007000800080007000800080008000d03351de2640480030001000d00010001000c0001000c000b0001000b0001000b0001000b000b0001000a0001000a00010001000b000b000b00010009000900090001000900010009000100070007000800070007000700010006000c000c000c000c000d000100130001000e0001000c000e000c000e000f000c00010008000c000c000c000c000c000d000d000d000e0001000c000c000c0014000c000c0001019c1d555fdb900580040001000b000b000b000b000c000c000c000100010001000b000b000b000b000b0001000100090001000a000a000b0001000b000b00010009000100010009000c00090001000900010009000100010009000a000a000a000b000100090009000100090009000900010009000b0009000b000c000a0001000d0001000b00010009000a000a0009000c000900010001000a0001000a0001000c000f000c00010001000100010001000a0001000a0001000b0009000b000b0009000a000a000a000b000100090009000a000900090009000100080008000800080008000100060006000600010006000600060006000600070007000700060001000100010001000a0001000a000e000b0001000b000b000a0001000a0001000100010009000a00090009000a000a000a000100090001000900090009000900090001000800010009000900090009000a000a000a0009000900090009000100090009000900010008000a00010001000b000b000b000c000c000c000b000b000b000b000b0001000b000b0001000a000800010009000100090009000a000a000a000a0009000a000900090009000900090001000800010009000900090009000a000a000a0009000900090009000a000900090009000100010001000a0001000a000b000e000e000a0001000a000b000a0001000a000a00010001000a000a000a000a000b000b000b000a000a000a000a0001000a000a000a00010008000800010006000600080009000800080008000900090009000800010001000a0001000a000c000b000c000a000a000a000a00010001000a000a00010008000800081117f15bfaa986516fd23f0402877586304480090001000800080001000600060006000100060006000600060006000700070007000a0015000c000c000c000c00010010000104cf2de2640480030001000104cf2de2640480030001000d000d0001000d000c0001000a000a000a000b000b000b000a0001000c000c000c000c000e0001000e000100010001000100010010000d000c0001000a000a000c000f000c000c000c000d000d000d000c0001000c000c000c000c000c000c0001000a000a000a00010001000100010001000a0001000a000e00010001000b000b0001000a000d000a000100010009000a00090009000a000a000a000100090001000900010009000900090001000800010009000900090009000a000a000a000c000900090009000100090009000900010001047fe480a42280030001000b000b000b000c000c000c000c000b000b000b0001000b000b000b0001000a00010001000b000b000b000c000c000c0001000b000b000b000b000b000b000b0001000a00010001000c000d000f000100010012000c0001000100010001016c8b6584cb4806cf30ec502596d034800800010011000c000100010009000100090009000a000a000a00010009000a000900010009000900090001000100110001000c895547df903280040001000d000e000e000e0001001a5ca24d4b0fa9b04cea54684380070001000e000d0001000d000d000d000100010009000900090009000a000a000a0001000900090009000a000900090009000100010001000a000100010001000e000e000100010010000b000a000a0001000a0001000800010001000d000d000d000e000e000e000d000d000d000d0001000d000d000d000100080001000600060008000f000b000b000b000b000c000c000c000d0001000b000b000b000b000b000b0001000800080008000900090009000c000d000c000c000c000d000d000d000c0001000c000c000c000c000c000c000100010001000a00010001000c000b000c0001000a058865821f8ce20338497c33c1fda85380080001000a0001000a0001000a000100080008000800080008000800010006000600060001000500060006000600050008000a000b0012000b0009000a0009000d00010001000100010001000100090009000100080009000b000d000b0001000a0001000d0001000100090001000100010001000900010001000100010001000b0001000b000d000d0001000c000c000b0001000b000dc87df932a9fcfc06800500010001000a000e0001000e0001000a0001000a00010001000a000100010001000100010001000b000100010001000e0001000f0011000f0001000b000c000b00010010000b000100080001000100010001000c0001000c000f000d0001000d000e000c0001000c001b00010001000100010001000900010009000d000d0001000a000a000a000100090009000100080009000100010001000c0001000d000d000d00010009000a000a0001000e00090001000a0001000a0001000d00010011000a000e0001000a000c000a0014000f000c00010001000b0001000b0001000b0001000b000f0001000c000a000a000a0001000a00010001000100010001000d0001000d000f000e0001000e000e000d0001000d001d5ddd5fdb90058004000100010001000b0001000b000a000b000c000b000d0001000b000a000a000a000a000a00010001000a000a000a000a0001000c0001000a00010001000a000100010001000100010001000a0009000900090009000a000a000a000100090001000900010009000900090001000a000a000a000a000a000b000b000b0001000a000a000a0001000a000a000a0001000e0009000c00090009000a000a000a000100090009000900010009000900090001000800090001000a000c000a000a000b000a000b0001000a0001000a0001000a000a000a000100090001000900010001000c0001000d0001000d000a0009000a000a0009000e00090001000800010001000100010009000a000a000a000d000900090009000a000900090009000100080001000100010001000a000b0001000b000d000a000b000a000a000a000a000a000100080008000800010008000d000b000d000b000c000b000d000b000100010001000a0001000a000e000a00010008000a000b000b000b000a000b000b000b0001000a000a000a0001000a000a000a0001000800080001000100010010000e000f0011000f000f0001000f001d5ddd57db900580040001000e0001000e000e00010008000100010001000d000c0001000c001d5ddd57db900580040001000d0001000d0017000c0001000c000e0001000800080001000d0001000d000c000d000e000d000d0001000d000c000c000c000c000c0001000a0001000a0001000a00100015000a000e000a000a0015000a0014000a000c00010001000b000b000b000a000b000b000b000a000a000a000a000a000a000a000a00010008000b000b000b000b000a000b000b000b000e000a000a000a000a000a000a000a000100010009000a000900090001000c0001000c000100010009000100010009000100090001000a0009000900090009000a000c000a00010009000100090001000900090009000100090009000900090009000a000a000a00010009000900090001000900090009000100090009000900090009000a000a000a0001000900090009000100090009000900010008000900090009000c0001000c0001000c000d0001000d000d04529e8aa42280030001000d000c000c000c000c000c00010008000800080001000100010001000a000b000b000b000e000a000a000a000a000a000a000a000100080008000800010001000100010001000b000c0001000c000c000b000b000100010033454135435394682380050001000d000b00010001000b0001000b0001000c000c000c00010001000b000b000b000b0001000b00010001000100010001000b000c000c000c000c000b000b000b0001000b000b000b00010001000b0001000b000b000c000c000c0001000b000b000b000c000b000b000b0001000a000b000b000b000c000d18d8a42280030001000b000a000a000a000a000a00010009000b0001000b00010001000e000b000d00010001000b000b000b00010001000b00010001000b0001000b000b000c000d000c00010001000b000b000c000b000b000b0001000b000b000b000b000b000c000c000c0001000b000b000b000b000b000b000b0001000b000b000b000b000b000c000c000c0001000b000b000b000b000b000b000b0001000a000b000b000b000e000a000a000a000a000a000a000a000100090001000100010001000c00010001000c000c000c000c000100010014000d000f00010001000100010001000f000d0001000d000c000100010001000100160011000c00010001000100010001000c00350aaee28a30b77b7933ad64f8c87918a8a444800a00010014000c000c000c000c001100010001000c00010001000100010001000100010001000d000d000d000c00010001000c000c0001002100010001000c0001000b000c000b000c000c000f000c000c000b001b000b8ae6c5ab90328003000100010001000100010001000b000a0001000a000c00090009000100010009000d0009000100010009000100090009000a000a000a0001000900090009000a000900090009000100010001000100010009000a000a000a000c0009000900090001000900090009000100010009000100090009000a000a000a0001000900090009000a00090009000900010008000900090009000c00080009000800090008000800080001000700090001000900010001000a000b000a0001000100090009000a000900010009000100010009000100090009000a000a000a0001000900090009000a000900090009000100090009000900090009000a000a000a0001000900090009000a000900090009000100090009000900090009000a000a000a0001000900090009000a00090009000900010008000900090009000c00080008000800090008000800080001000a0001000a000100010001000b000a00010001000a000a000a00010001000100010001000100010001000a000b0001000b000a000d0001000a0001000a000a000a0001000a0001000a0001000a000a0001000a0001000a000a0001000a000d000a000d00010001000100010001000a000b000b000b0001000a000a000a0001000a000a000a0001000c000d000d000d000d000d0009000a0009000d000e0009000100070001000100010001000d000e0001000e000d000d000d00010001001c7bc92f5988a3081480050001000d000d00010001000d0001000d0001000e000e000e00010001000d000d000d000d0001000d00010001000100010001000d000e000e000e000d000d000d000d0001000d000d000d00010001000d0001000d000d000e000e000e0001000d000d000d000e000d000d000d0001000c000d000d000d000d00121a4aa40480030001000d000c000c000c000c000c000100070001000500050008000a000a000b000a0001000a0001000a00090001000900090009000900090009000100080009000a000a000a0009000a000a000a00090001000900090009000900090009000100080001000b0001000b000a000a000b000a00090001000900090009000900090009000100090009000b000b000b0009000a000a000a0009000100090009000900090009000900010008000a000100010001000a0001000b0001000a000a000a000a000a000b000a000a00010008000800080009000800080001000a000a000a000b00010001000a0001000f000900090009000d000e0010000900010008000a0009000a000a0009000a000a000a000f00010009000900090009000900090001000800010001000a00010001000b000a000b0001000900090009000100010001000900010009000b0009000b000b0009000a000a000a0001000b000900090009000900090009000100090010000a001000010001000b0001000b000a0001000a000a000c000a000a000a000100010001000100010001000c0001000c0001000a000c000a000100010001000a000100080008000e0334f108a40480030001000e000d0001000d0001000d000c0001000c000c000c000c000c000c0001000800080008000100080008000800080008000900090009000800010001000a0001000a000c000b000c000a0001000a000a000a000b000a000a0001000800080008000800080008000100080008000800080008000900090009000e000f000e000e000e000f000f000f000e0001000e000e000e000e000e000e000100010001000a00010001000c000b000c0001000ac88895554148fdf9283380050001000a000100010001000a0001000800080008000800080008000100070008000800080007000a0001000a0001000100010001000a00010001000a0001000100010001000100010001000100010001000a000b0001000b000b000a000a000a00408ac6efab903280040001000a000a000a0001000a0001000a0001000a000a0001000a0001000a000a0001000a000a000a000a00010001000100010001000a000b000b000b04529ea16c2280030001000a000a000a000a000a000a000a0001000d18ef6c2280030001000b000a000b001200090009000900121a4aa4048003000103fff8038002000100121a4aa404800300010009000100070007000700070007000700010005000500050001 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_1L : gtree 5 (rootTable ⟨0, 1, true⟩) 105 h2 [h1, h0]
    0x70009000a0011000a00090009000e000a00090001000900100009000b00090009000900010009000100010009000a0001000a000b000100010001000c000c00010001000100010001000900010009000d0011000d00090001000900090009000d00090009000900010009000e0001000e000a000a000a000100010001000e000b000c000b0009000e00010001000900010008000900080012000e00cc0d54c7fd900580040001000e0001000100010001001f00100014000e008c0d54c7fd9005800400010011000f0010000100090009000e000a00090001000900010009000b000900090009000e0009000b00010009000a000f000a0001000100010001000c0001001f000c000b000e000b000900010009000d0011000d00090001000900090009000100090009000900130009000e0001000b000a000a000a000b00010001000e0001000100010009000d000e000d00090001000100070008000a000c000a00080009000a0001000a000a0001000100010009000c00010001000100010001000900010008000e000a000a000a00090001000e000e0009000c00090009000e0001000900090001000800090008000b00080009000a000f000a0001000100010001000900010010000c000a000e000a000900010008000b000a000a000a00090001000e000e0009000100090009000d000e000900090001000100070009000100010001000900090009000a0009000a0009000900090001000900010001000b0001000100010009000100010001000b000a000b000100010001000100090001000900010001000100090001000900090009000100090009000900010009000e000100010001000100010001000100010001000c000a000c00090001000100010009000100090001000100010001000c000b0015000b000100010001000d003b3188a404800300010010000d000c00010009000d0008000b000100010001000d000c0015000c000a000a000e000e00010001000100010001000800010001000100010012000e000ccd54c7fd900580040001000e000100010014000e000c8d54c7fd9005800400010011000f0010000100090001000b0001000900090009000a00090001000900090009000e0009000b0001000100010001000100090010000f00120001000a0001000c000b000e000b0009000100090001000b00010009000b000900090009000b00090009000900130009000e0001000b000100010001000b000c001e000e000c000a000c0009000d000e000d00090001000100070008000a000f0010000f00090001000f000f0009000a000f0001000100010001000900010009000f000f000f000f00090001000f000f0009000a00090009000f000100090009000100080001000100010001000c000b0012000b000100010010000d0040e388a404800300010010000c000c00010008000d0008000a0012000b0012000a000c0010000c000a000a000a000e000a0001000a000100010008000b0008000100010001000100090010000d5d55cfdf90058004000100120009000a0010000c000a000e000a000900010008000b000f000f000f0009000c000e000e0009000a00090009000d000e000900090001000100070009000e000e0011000e04e049394404800300010001001a00140010000f0013001100010001000100010001000c000d000c000c000c0001000c0017000c000c000c000c000c0001000c00010001000e000e000e000e00140001001700140016000f00190011000e00010016000100010009000a000100010001000b0001000b0011000a000e000a0001000100010001000100010009000a0014000c0014000a0001000a0011000a000e000a000f000a0001000a0001000100090009000900090009000a0001001700010001000100010001000a0001000a0012000b000f000b000b00010009000a000b0001000b000a0001000a0001000a0001000a000f000a000f000a000b00010001000700070007000900110015001300090001000900010009000a00090009000900090009000a0001000b000f0010000f0001000a00010001000b0001000b001200090010001200090001000900120014001200090012000900090009000100090009000900130009000e00010011000f0014000f000c000a001c0001000100010001000900130010000e0009000100090001000100010009000c000900100009000100090009000900090009000a00010001000100010001000b000a0011000f000100010001001100090010000b0009000100090012000e00180009000b000900090009000100090009000900130009000e0001000e000100150001000c000a0011000e000b0001000b0009000e0013000e000900010008000b0012001900120001000100010001000a000a00010001000d00010001000100010008000e0009000d00090009000100070008000a000a000b000a0001000a0001000f00090001000d001100090010000b00090001000e000c000a000a000a0009000a000f000f0009000100090009000e001000090009000100080001000a0001000a000a000a0010000f00090001000d001100090010000b000900010008000e000a000a000a0009000a000e000e0009000100090009000e00130009000900010008000a000c0001000c000a000100010001000a000a000a0001000a0001000a000100010008000b0008000d000800090001000100090009000900090009000a000b000a0001000b000100010001000a00010001000100010001000100010001000e000e000e000e000e0001000e000e000e0012000e000e000e0012000e000e0001000a000a000b0011000a00010001000f000a000e000a000e000a0001000a000100010009000b000900090009000a000b000a00120001000100010001000a001a00140010000b000f000b000b00010009000a000a000e000e000a000100100001000a000c000a000c000a000f000a000b000100010009000800080008000b0009000d0009034605f74404800300010001000e000d000b000a000c000a00010001000100010001000c000a0001000a0001000100010001000c000b0001000b2c04000c82806aa27ab9283380060001000f000c000b0001000a000900100001034605f74404800300010001000e000c0009000c000c000100010001000100090001000b0008000c000a000d000a02aac66407ab90058004000100010011000e000c000b000d000b000100010001000100010009000e000c000d000c0001000100010001000e000b000d000b00880d55cfdd900580040001000e00880d55cfdd900580040001000d0001000b0009000f00090001000100010001000b000a000c000a0334f108a40480030001000e000a000a0001000f000d0012000d0001000100010001000f000c0013000c00c01738b159d09bb40680050001000e00c01738b159d09bb40680050001000e0001000a0009000d000f000100010001000c00090001000c000c000a000e000a0009000100080001000900090009000900090001000b000b000b000b000100010001000b000c000b000c000b0010000b000c0001000e000e000e000e000e0001000e000e000e0010000e000e000e0001000e000e0001000c0009000e000b000b000b000b0001001b000f000b000c000b000c000b0001000b0001000100090009000e000d000d000d000d0001000e0001000d000d000d000d000d0012000d000e00010019000d00170011000d000100010001000d000f000d000d000d000f000d000f0001000900090001000d0008000b00080013000d000b000d00110001000100010013000a000a000a000f000e0013000c00010001000a0001000a00190001000100010001000b0001000b000a000f001f000b00010001000a00010001000100010001000100010001000a0001000a000f0001000b0001000b000100010001000100010001000100100001000a000a000a00010001000100010001000b000a000f000a000100010001000e001c000b0018000b000a0001000100010001000b000a000b000c00010001000e000f00010001000c000a000c000a00010001000100010008001d000c0011000c001d0001001200010001000c0001000c000c00110023000d00010011000d000d000d001e0001000100010001000c0001000c000f000e0024000e00010017000f000d000f00130001001000010015000c000c000c0011000e0015000e000100080001000900090009000a0009000b000d00090009000d000900090009000100090001000100080009000d0009000b00090001000d00090009000a00090009000100010009000c0001000900080016000b000c2ec02eae82806aa27ab9283380060001000c000b0001000b000e0001000100012c002e8c82806aa27ab92833800600010010000c000c0001000d034605f7440480030001000d0001000c0001000c0001000c0018000c0001000100010001000100010013000d000e000d000d0001000d000d000d000e000d0001000100010001000d00010008000c000a000a000a000a0001000c000c000a000b000a0001000100010001000a000100080010000a000b000a000a0001000b000c000a000b000a0001000100010001000a00010008000a0001000a000100090010000100010009000a0001000c000a000e000a00090001000800010001000100010009000c000100010009000a000900090001000e0009000900010001000b000b000100010011000c00010001000e000100010001000100140001000100010009000d0001000d0001000d000d0001000100010001000d00010010000d000d000d0001000900010001000100010010000c00010001001a000a000a000a000e000a001100100001000b0001000a00010010000a00010001000a000100010001000a0010000b000a00010001000100010001000a00010001000a0015000c000a000100010001000a0001000100010001000100010013000a00010001001e0001000c000a000100010001000a0001000c0001000c00010010000c00010001000c000100010001000c0014000d000c00010001000b000b000b0001000b0001000d000b0001000b000e000b000f0001000b00010001000b000e0001000100010001000100010001000b0001000c0014000c000100010001000b000b000b0001000b0001000d000b0001000b000e000b000f000c000b0001000e0001000e000100112c002c0c82806aa27ab9283380060001000100012c002c0caa806aa27ab9283380060001000100010001000e00190010000e0001000e000a000a0001000900090009000e00090010000d0009000904e049394404800300010009000100090001000900010001000d0009000d0009000a00010009000c0009000b000a000100010001000100090001000900090009000900090001000d000c0009000a0009000900010001000900090001000900090009000900090001000d000c00090001000900090001000100090009000100080001000a00010001000a000a0001000a000a0001000a0001000a000f000a000b0001000d000c000d000c000c0001000c000c000c000e000c000100010001000100010001000d000c000d000c000d0001000c000c000c000e000c0001000100010001000c000100080010000c000c000c000c0001000c000e000c000c000c0001000100010001000c000100080008000d000b000d000b000c0001000b000c000b0001000b0001000100010001000b00010001000100010001000100010010000100010001000c000c000c0001000e00010001000e00010008000800010012000d0012001d000d0001000d000d0001000f0001000d000d0001000d000d0001000b000b000b0013000c03034c8c8cc0c002ebdf901580060001000c000100010001000d0013000c03030c8c8cc1c002ebdf901580060001000c000c00010001000100010001000d000e000d00010001000100010001000d0001000d000100120001000e00010012000c0012000d000100010001000c0013000e03030ccc8cc1c002ebdf901580060001000c000c00010001000c0001000b000b0010000d000e000d000100010001000e0019000d000f000d00010001000100010001000b00010001000100010001000101a8734d1360288fb8ae4e539184ffb4aa06f444800a000100010001000e0001000e000100110001001000010001000c0011000c00010001001200010001000c0001000c000c00110001000d0001000100010001000100010001000100010001000f0015000f000100110001001100010001000c000f000d000100010012000c000100010001000c000c00110001000c0001000b00010007000a0009000d0011000d0011000d00010011001504e04939440480030001000d000d01005000044204002200204204000000049571ab9035800b00010001000d000d000d0001000905b20183fe7344efd364000d51ab902580080001000d000c000f000c000d000c0001000c00010001000100010001dd6025f4c88c4570c7a8c1bcd5dc7e479d88bc44800b00010011000e000d000104b2b93944048003000102aac66407ab90058004000100100001000e0001000e0001000e000e000e000100010001000100010001000f000e000e000e000e0001000e000e000e000e000e0001000100010001000e0001000d000d000d000d000d0001000e000f000d000d000d0001000100010001000d0001000c000b000b000b000b0001000c000d000b000b000b0001000100010001000b0001000c000b000e0026000c0001000c000e000f000d000b000100010001000100010001000c000b000b000b000b0001000c000d000b000b000b0001000100010001000b000100010001000100010240888625ab903280040001000a0001000b0001000a000a000a0001000f0017000c000100010001000a0001000a001100100001000a000a0001000d0001000f000c000a00010001000100010001000a000c0001000a0001cfd41b9102e3aae5b5d3cb93016ad035d9b6735785398454800c0001000a000100010001000a0001000100010001000100010240888665ab903280040001000d00010001000b8bc8b03cfd8ade36272f9cc7b93223a65dadf1355827800c0001000a000d000a0001000f001f000a00010001000a0009000a0009000b000a000b000b000a0001000c000d000a000a000a000a000a0001000a00010001000c000b000c000100010001000100010001000b0001000b00010010000c000c0001000d000a000d000d000a0001000c000c000a000c000a000a000b0001000a000a0001000b0009000c000b000c000f008ac66405ab9005800400010001000e000e000f000b000d000b0001000100010001000100090011000f008c0d5547df900580040001000d00880d5547df900580040001000100880d5547df90058004000100010001000c000c000c0011000f00880d554fdf900580040001000e0001000b000a000c000b000a0001000c0001000a000a000a000a000a000f000a000b0001001b0011000e000100010001000100010017000d0013000d0014000f00266c27e959cbd7000680050001000f0001000b000a000b000b000a0001000c000c000a0001000a000a000b000f000a000a000100090001000b000c000b000c0001000100010001001e0001000b000f008c0d5547df90058004000100140022000b0001000d000d000e000d0001000f0001000f000d0001000d000d000e000e000e000d0001000b000f000b000f000b000b00010013008c0d5547df9005800400010001000b008c0d5547df900580040001000e000b000b000b0001000d000d000e000d000100100001000f000d0001000d000d000f000e000f000d000100010001000c000b0001000c00010001000e000100010001000100010001000b0010000c000f00010013001101c81d555fdb9005800400010011000100010001000100880d5547df9005800400010001000e00880d5547df900580040001000e0001000e000f00010001000b0001000c0001000e00010001000100010001000b0001000b000100010001000100130013000100130001001500010015000100010013000100010001000100010001000a000a000a000f000f0010000f0001001100010011000f0001000f000f001000170011000f0001000d00010001000c0001000900090009000a00090001000100010009000d000900090009000b00090009000100080009000f0009000e0009000a000100090009000100090009000c001c0009000c0001000d000c000c000c0001000d0001000d000c0001000c0010000c0011000e000c00010008000a000100010001000a000a00010001000900010001000100090010000b00090001000d0001000d00100001000100010001000c0001000c00880d5547df900580040001000c0001000c000e000100010001000100010009000a000100010009000100090009000100010009000900010008000c000a000a000a0001000b0001000c000a0001000a000d000a000e0001000a00010008000b000a000c000a0001000b0001000c000a0001000a000d000a000e000b000a00010008000d000800090001000c000e000e000e000e0001001000010011000e0001000f000e000f000e000e000e0001000c0011000e000f000e000e001000100011000100010001000e0012000e000e000e0001000100120001001a001200110001000100130001000100010013000c001f001500010012000c0001000c0014000f000100010012000100010001000c0010000d00100001000100010001000100013ca65120000002540c7dab1112817f690edd02b4368601aa3045800e000100010001000100130001000c00010001000c00013ca6512000004cd588fdab111281a4a9cd1d02b44e5d85ab3045800e0001000c00010001000c0001000c0015000f000100010017000100010001000c00010019000100010011000b000e0011000e001100010001000100010017000d000d000d00010013000e00010001000b0010000d040c8c000000000000725a59e80071e80410a1af12ec0e7d633855527d69d07480100001000d0001000900090009000a000900010001000100090001000900140009000b000900090001000a0009000a00090001000b0001000c00090001000a0010000a001000090009000100090009000900090009000a0001000c0009000100090009000c001800090009000100090009000900090009000c0001000c0009000100090009000e00160009000900010008000c0001000c0001000c000b00010001000b000100010001000b0010000b000b0001000d000c000d000c000100010001000c000c0001000c00880d5547df900580040001000c0001000c001900010014000c000d000c000100010001000c000c0001000c000100010001000c000c000100080001000a0001000b000a000100010001000a0001000a0001000a000a000a000a000100080008000c000b000c000b000100010001000c000b0001000b0015000c0018000b000b0001000d000800080001000700010007000c000a000c000a000b000a000b0001000b0001037395f7440480030001000f000a000f0012000c000100010001000100010001000b0001000b00010001000100010001000c000f000d00010010000d000c00010016000b000f000b000b0001000f000e000a0017000c0001000100010001000a0001000d000b0016000b0015000b0014000102aec66407ab90058004000100100017000c000f000d00010001000100010001000b0013000f00cc0d54c7fd900580040001000f000100010001000100cc0dd4c7fd9005800400010011a00326f7058006358491a2ae2843800800010013000c008c0d54c7fd900580040001000f000d000e0001000b000a0014000e0001000100010001000a0012001d000c000b000f000b000b0001000e0010000e00100001000100010001001a00120027000d0015000f000f000f0001000b000b000b000b000100010001000e000a0001000c000d000b000f000b000a00010009000100070009000a000a000a00090001000b000b000b00010001000f00010001000c000b000d000b00100001000c0001000d000d0009000e000b000b000b00120001000f00100013000c000b000d000b000100140001000100090009000c00100010001100100001000100010001001f0012001c13fb713ab7ea0aa66ff82e63181680080001000d0014000f0022000f000100090009000100070001000100010001000c0001000c0014000b0001000b0001000b0001000b000100010001000e000b000e0001000100010001000a0001000a0010000a00110001000f000100090001000e000a000e000a0001000a0001000a0001000a000f000a0011000a000f000100090001000100010001000b000d000b0011000a0001000a0010000a0010000b000e0001000900010001000a0001000a000d000a0011000a0001000a000f000a0014000a00120001000900010001000b0001000b000b000b000b000b0001000b000b000b0014000b00120001000900090009000d0009000b0001000700070007000c0017000c0015000c0001000c000c000c000c000c000c000c0001000c000c0001000d000e000b000e000a000100120012000a000e000a0001000100010001000100010009000c000e000a000e000a0001000a0012000a000e000a000f000a0001000a0001000100090001000100010001000d000d0019000d000100010001001073b080c3e280ebab9015800500010012000f000e0001000900100009000c0011000b0011000b0001000b000b000b000b000b000b000b0001000b001200010009000900090001000100010001000a001200170016000a0001000a0012000b000f000b000b0001000900010001000a0001000a000b000a000b000a0001000a000f000a000f000a000b0001000100070007000700100012002600180001000100180001003c0001000f001100cc0d54cffd900580040001000f003b0011000100120010001600100001000100010001002300010011000f000f0010001200100001001000150039001b000f014140038cccc283ebfd90158006000100010013001f0001000f00cc0d54cffd9005800400010068000f000f000f000100140010000f00100862eeb9b00480030001000100180001000100010001000f000f00100862eeb9b00480030001001000010010000100010001000ccd54cffd90058004000100140050002100010001000f0011000ccd54cffd900580040001000f000ccd54cffd900580040001016c4cb9b0048003000100010001000100010001000ccd54cffd900580040001001200190011000100010001000f000f0013001000130001001000150017001d000f001700170013001f0001000f000ccd54cffd9005800400010017000f000f000f000100150001000f0001000d5d54cffd900580040001001200180011000100010011000f000f0011000d5d54cffd9005800400010011000100cc0dd4cffd9005800400010020003c00200001014140038eccc283ebfd9015800600010001002100550001003e00cc0dd4cffd9005800400010023001f0058001f000100120001001700010001001000010010001000010018014140028fccc283ebfd901580060001001900100001001000010014000e000c0d54cffd9005800400010010000f001000010007000a0001000800090008000800080009000100090001000a000100010001000900010001000100010001000100090001000b0009000d000d000d00090001000d000d0009000f00090009000d00010009000900010008000d000f0021000c000100010001000f0026000cba5fac77f21873818539f3f3a5de3b74001747e161b57045800c0001000c000c00010001000100010008000a00080009001400090011000100010001000100090001061b6f735412385aa80346803505d400d81780090001000c000a000e000a0009000100080009000a000a000a00090001000d000d0009000100090009000c000e0009000900010001000900080008000800120009000a000904e015f7440480030001000104e015f7440480030001000e001300010009000b00090001000100010001000c000a0001000a0001000100010001000c000b0001000b2ec4000c82806aa27ab9283380060001000f0001000b0001000d0009000d000d00090001000d000d0011000100090009000d0001000900090001000b0008000c000a0015000a0002da1c4778130706584d5298248007000100010001000e000c000bbb8de62c95e75d14572eaadffb6a313c51d4001fd83e01821436800d0001000b00010001000100010001000a0015000c0019000c00010001000f00010018000b00078a282d60e1fcea7ba6020644941680080001000b00d34d757cde3614c80680050001000e00d34d757cde3614c80680050001000d000100110009000d000900010001000d00010013000c0009000c0009000e04cf0108a40480030001000a0001000f000d0012000d0001000100010001000f000c0037000c00d34d757cde3614c80680050001000e0064000e000100130009000a000a00090001000d000d0011000100090009000c000e00090009000100080001000800080008000800080001000b000a000a000a000100010001000a000b000a000b000a000f000a000b0001000b000b00080010000b000a000a000a00010001000e000a000b000a000b000a0001000a0001000100080008000a0016000d000d001000014f4bca6e0ea4133a0a3a62b15955aecf1a6dd38a63f62045800d00010001000100010001000c000c000c0012000e0148e3019b10982dc40680050001000e0001000800080001000800080008000800080001000a000a000a000e0001000100010010000b0001000b000a000f0010000b0001000b000b000d000b000a000a000a000e00010001000e0010000bba5faecbfdfc73818539f3f3a5de3b74001747e161b57045800c0001000b000a000100100001000100080008000a0011000d000d000d00110001000100010013000c0017000c000f000e0013000e00010008000800010007000a0001000a000100010001000d00010001000a000a000a000100010001000a00010009000a0001000a000b000a000a000d000a00010001000a0001000d0012000a000d00010009000e0001000e0001000f001200010001000e000100010001000e0013000f000e0001000b0001000a0001000f000a00010001000a000100010001000a0010000b000a0001000d0001000d000d00010001000d000100010001000d000f000d00010001001200010001000100010001000a000a0001000100100001000a000a00010001000a000a0001000f0001000f001400100014000100010012000100010001000f0017000f001200010001000b000c000b000d000b000b000d000100010001000b000c000f000f000b00010009000b000b000b000b000b000b000d000d00010001000b000b000c000f000b000b00010009000e0010000100100001001103c03c3e8283fbb379b928338006000100010001001000010001000100100001001100100001000a0001000b000b000b000b000b00010001000d000d00010001000100010001000d000d000d000d00120001000e0001000b000b000b0001000f000d000d000100010001000e0001000d000d000d000d0001000100010001000b000b000b001500010010001500010001000100010027001301468ef5b5e6929d6c0680050001000f00180011002500110001000b000b0001000b000b000b000b000b0001000d000d000d00010001000100010001000d0012000d000d00120001000e0001000b000b00110012001100110011000100110011001100170011001100110001001100110001000e000d000d000d001200010001000e0012000d0012000d000d0001001400010001000b000b000b000100010010000100010001000100010001000f0001000f00010011000100110001000b000b00010007000a000d000a000d00010001000c000d000a0016000a000a000a001000010001000100010009000a0038000a000b000a0001000d000a0011000a000a0011000d0001000a000d000100090001000f0010000f000100010001001100010001000f000f001000010001000f0001000d000c000f000c000d000c0001000c00010001000100010001001101808d8e686403bbb5353ad0aae3286d51be0444800a0001000d0001000db70d2035ec96c977ef640044533b543480080001000d000d00010001000d001200010001000d000f000d0001000100010001000e000e000e000e000e0001000e000e0017000e000e000e000e0001000e000e000100010001000d000b000c000b000100010001000d000d000b000b000b000c00010001000b00010009000b000b000b000b000b0001000d000d0014000b000b000b000c0001000b000b0001000900010001000a0001000a001100010001000a000a0001000d000b000f000b000a0001000100110012001100010001000100130001000100110011001200010001001100010001000100010001000a000d000100010001000a000a000a0001000f000a000a0001000100070007000a000a000a000a000a0001000d000c000c00100001000100010014000c0001000c000c00110012000d0001000b000b000f000d0001000c000c001000010001000e0014000cba5faecbfdfc7381853aae375d1e3b74001beff929b57045800c0001000c000c0001001200010001000a000a000a0017000f000f000f00150001000100010019000e001a000e00110010001700100001000a000a0001000c000e000c000e00110001000f00010012000f0015000f0010000e0013000c0001000e000e000e000e0001001000010011000e00010001000e000f000e000e000e0001000c0015000c000f0148e09a5871d0d8180680050001000c000f001100120001000c00160013000c0148e30199e6929d6c0680050001000c00010011000e000f000e000e001000100011000100010001000e0010000e000e000e00010001001a000100140011001400010001001200010001d437fe37896871d2188fab69cd50789d991bdc26800a00010011001600110013001900010012000c0001000c0013000f000100010012000100010001000c0010000d00100001000f0001000f000100010001000f0001000100b69b20018360348b6a13f5a856d03480080001002276c091176a00066f90f67e3cae6d4026e4d6f73080a70dd6dbf62055800f0001000f000100010001001900010001000c0001000c0001000f000100010014000100010001000c00010001000100010017000b0002794ca2400000133a0a3a62b626ae0fce5c2d611983f72045800d0001000b0010000d0027001c001e001c001c0026001d001d002d0001001c001c001c001c001c001c0001000d000100070007000100060009000a00090009000900090001000a0009000c0009000900090001000900010001000a000a000a000a000c0001000a0001000a000d00010001000100010001000a00010009000e0009000c00090001000100090009000f0009000900010001000900010001000a000a000a000a000a0001000100010010000d000a000a00010001000a000a000100080008000100010001000d000d000d000d0001000d0001000d000d000d0011000d000f0001000a0001000a0001000a000a0001000a000a0001000a0001000a0001000a000100010008000c000f000100010001000b00010001000e000b000e000b001c7c2ce25af63f8814800500010010000c000c000100080001000f0001000c0010000b000d00010014000b000b000b000b00100012000c0001000800090001000100010001000b000100010009000f000c000c000a000e000a00090001000800010001000100010009000b000d00010009000100090009000d000e0009000900010001000b000a000b0012000a000900010009000c000100010001000100010001000100010008000b0009000b000d000a0001000100010009000b000100010001000100010009000100080010000a000d0001000a0001000a0001000a000b00010001000100010001000a000100010001000100010001000a000c000a0001000b0001000b0001000f000c000b0001000800010001000e00010001000d0023000d0001000d0001000d000d00120001000e000100080010000b0011000b000b0001000b0001000b000b00010001000100010001000b000100010001000100010001000b0012000b0001000b000e000b00010010000c000c0001000100010001000100010001000d00010001000b0001000b0001000e00029fca06d12099ab111281a4aa19f28acdcce105ab3045800c0001000d0001000100010001000100010009001000090001000b000c000b0001000e000a000a0001000100010001000100010001001200010001000c001a000c0001000e059aec84ba001608ab14cb3ccd8ff229b601a1865c429ab3c457117059665a4ce05680110001000e000100010009000100010001000b0010000e00090001000c000c000a000e000a00090001000800010009000a000900090009000900010001000900010009000100090001000900010001000a000900090009000b000100010001000900010001000100010001000100090001000900090009000900090001000100010009000b0009000900010001000900090001000900090009000900090001000100010009000b000900090001000100090009000100080001000a0001000a000a000a000d0001000a000b000a000b000a000f000a000b0001000100010001000d000d000d000d0001000d000d000d000d000d0012000d000e00010001000d0001000d0012000d000d00010018000d000d000d000d00120014000e00010008000b001d000b000c000b00010001000b000b000b000b000b00010001000b00010001000800080001000d0001000c000c000c000d0001000c000c000c000c000c0011000c000d00010001000100010001044003038cccc883ebdf9015800600010012000f00010001000c000c000c0014000e01408d55cfdf900580040001000e0001000800080001000b000d000b000d00010001000100010012000a000a000a000100010001000100010008000b000a000b000b000a0001000100010012000c000a000a00010001000a000a0001000800010001000b000100010001000d00010001000a000a000a0001000e0001000c000100010001000100010001000a000f000a0001000b0001000b000a000f0001000b0001000e0001000e00010001000a000d000f0001000b000a000b000a000f0001000b000100010001000e00010001000d0017000d0001000d0001000d000d00120001000e00010013000d001300010001000b0001000100110001000b0001000b00010001000100010001000b000b000b000b0001000100010001000b0001000b00010001000b000b0001000c0001000c000c000b0001000100010011000b000b000b00010001000b000b0001000800010001001200010001000c0011000c0001000c0001000c000c00110001000d000100010001000d000100010001001100010001000c0001000c0001000e0001000e000100010001000d000100010001000f00010001000c000c000c0001000e0001000e000100080001000800010001000100010014000b0001000b0016000a000a000a0001000a0001000100010001000100010001000b000a000a000d000a000c000b000f000a00010001000a00010001000100010001000a00010001000a0013000d000a000100010001000a000100010001000100010001045900d44c2280030001000a0010000d000d000c000c000a000c00010cc0030380ccc281ebfd901580060001000a0001000b0009000f0009000b000a000c000a000da188a40480030001000e000a000a0001000e0001000e0001000e000e000e000e000e0010000e000e000e0001000e000e00010001000100010001000e000e000e000e000e000f000e0012000e0001000100150001000e0001000e0001000e000e000e000e000e000f000e000e000e000e000e000e00010001000100010001000e000e000e000e000e0029000e000e000e0001000e000e0001000d000d000d000d000d000d000d000d000d0012000d000e00010001000100010001001a000e001f000e0031000d0035000d001d00010044000d00010001000100010001000e000d000d000d000d000f000d0011000d00010001000d00010001000100010001000f00010014000d000f0010001100230012000d000f000d00010001000100010001000d000d000d000d0023000f011be5ff4cd5cec352e7d85280060001000d000d0001000d000d0001001d000c0011000c001a000c000f000c000c00110023000d000100070001000100010001000f000d0011000d000f000d0001000d0001000d0001000100010001000100010001000d000d000d000f000d000d000d0011000d00010001000d00010001000100010001ef276b1b21d7e32f4abdab6df76c2016fd4cb426800a000100010001000d0011000f00010001000100010001000100010001000100010001045900d44c2280030001000d0016000f000f000d000d000d000e00016672d972d70ace9ff3b34e8f284380070001000d0001000d000c000f000c000d000c0002aee6c7ab900580040001000c0002cec6afab9032800400010011000e000d0001000b0001000b0001000b000b000d000c000b0001000b000b000b0001000b000b00010001000100010001000c000b000c000d000b0011000b000f000b00010001000b0001000b0001000b0001000b000b000d000b000b000d000b000b000c000c000b000c00010001000100010001000b000b000d000d000b000d000b000b000c0001000b000b0001000a000a000c000b000a000a000a000a000a000f000a000b0001000b0001000b00010015000c000e000c00200001000b0011000c8d5547df90058004000100010023000b00010001000100010001000c000b0016000c00110011000c000f000b0001000100010001000b0001000b0001000b000b000e001300140015000b000c8d5547df900580040001000d000b000b000b000100010001000100010013000b000e000c045906864c22800300010011000b000f000b0001001500010001001380d44c2280030001000e000d000f0015000a000a000a0010000d03fef81280020001000c0001000900010009000100090009000d000a0009000100090009000900010009000900010001000100010001000a000a000d000d0009000f000b000f0009000100010009000100090001000900010009000a000d00090009000b00090009000c000c0009000c000100010001000100010009000a000d000d0009000b00090009000c000100090009000100080008000c000c0008000a0008000a0008000d0008000900010001000100010001001300120001000100130014000100010001000c00010001000100010001000100010001000c0012000c00010001000d0010000c000100010001000100010001000100010002540be53ca6512099ab1112817f690edd02b4368601aa3045800d00010001000100010013000e000c00010001000c004cd588653ca6512099ab111281a4a9cd1d02b44e5d85ab3045800d0001000c000100010001000100010015000c0012000c000e000100010010000c0001001900010001000c000f000c00120011000b03fff81280020001000b0010000d03fff81280020001000d0001000900010009000100090009000d000a000900010009000d000900010009000900010001000900010009000a0001000a000100090001000100010001000100090009000100090009000900090009000a000d000f0009000b00090009000c0001000900090001000900090009000900090001000100010009000100090009000100010009000900010008000a000c000e0008000a00080008000c000d0008000800010007000100060008000a000a000b000a000900010009000c0009000c000c00010001000100010009000100080009000a000a000a00090001000c000c0009001000090009000c00010009000900010008000a000100010001000a000a000d000a000a000d000a000d000a0001000a00010001000b00080008000b0008000b00080001000100010001000900010009000c00090001000c000c000a000e000a0009000100080009000a000a000a00090001000c000c0009001000090009000c000e0009000900010001000a000a000a000b000e0009000c00090012000c0009000c000900010001000100010008000a0009000a000a00090001000c000c000f000b00090009000c00010009000900010008000f000a000c0001000a0001000a000d000a000b000d0001000100010001000a000100010001000100010001000a000c000a0001000d000b000d0001000f00010001000b00010008000b00080013000b0010000b000b0001000b000e000b000b000e0001000100010001000b0001000b000100010001000100010001000100010001000b0053d1ac12795fdc4a3a62b626ae0fce52dd318983f72045800c0001000b0001000e0001000d000100010001000c000100010009000c00090001000c0009000c0009000e0001000a0001000100010001000100010001001200010001000c0001000c0001000e0021000e000100010009000a000a0009000b000c000c0001000100090009000c000e000900090001000800010008000800080008000800010001000a0001000a0001000d000a000a000d000a000d000a000f000a000b0001000b000b0008000900080008000b00010001000d0001027d61ec39d1b4e63033a2017016800700010001001700110019000c000c000c0013000e000c8bda0f58982dc40680050001000e00010008000800010008000800080008000800010001000a00010001000a000d000a0001000d0001000d000a000f0001000b0001000b000b000e000f000e000e000e000100110011000e000f000e000e00110001000e000e0001000f000b000b000b000b0001000e000e000f000b000b000b000e0001000b000b000100080008000b00010001000d000100010001000100010001000c0014000c0001000e0001000e00010008000800010007000a0001000a000100010001000100010001000a000a000a000100010001000a00010001000100010001000b000a000a000d000a000c000d0011000a00010001000a0001000a0001000a0001000a000a0010000a00010001000a0001000c000d000a000d00010001000100010001000a000a000d000d0015000c000a000a000d0001000a000a000100110009000c00090013000c0009000c0009000e03fef81280020001000a0001000a000a0007000c00070007000a000c0001000c000100010001000100010001000100010001000100010001000c000100010001000100010001000c0010000c0001000f000d000f000c0001000100010001000c0001000c00010004cd5888b95fdc4a3a62b15955898e5c2d611983f72045800c0001000c0001000100010001000c00010001000c36b307df01f687f50a24d8752be43857e84480090001000c000100010001000100010001000c000f000c0014000f0014000f000c00010001000100010010000f001300100017000b03fff81280020001000b0010000d001c000d00010007000700010006000b000c000b000b04852939440480030001000b0010000c0485293944048003000104852939440480030001000b048529394404800300010485293944048003000100010485293944048003000100010001000d000d000d000d000d0001000e0013000d000d000d0001000100010001000d0001000b0019000b0011000b00010010001b00140020000b00180028000b000b000b0001000d000d000d000d000d00010012001300110010000d000d00140001000d000d000100016d364016c8334aa1d364000d51ab902580090001000a001000110010001000390010001000100041003b00100485293944048003000100430001003f00010001000c0014000c001402828ec083c3c000ebfd901580060001000c0010000c0019000c000c000c000100010001000100010015000a000a000a000100120001001200012a19bc651209597fbf9b243a4bc1ae1de0d364d378bdfd45fc36800e0001000612d207908053a135f5773342f7958c348009000100010001001f001200012a19bc651209597fbf9b243a4bc1ae1de0d364d378bdfd45fc36800e000100120005cba108ad2c4e7c434d87a14173ab9025800900010018004700150001000b0001000100010001000f00010001000c000b000100010005cba108ad2c4e7c43506c054173ab9025800900010010000c000c0001000100010017000100010008b1718a2000445c4351e05a0173ab902580090001000100180005cba108ad2c4e7c43492ee88173ab90258009000100016d364016c8334aa1d369b20d51ab9025800900010001001900016d364016c8334aa1d91e8b0d51ab90258009000100270017001600010001000c0001000c01037f33b60200008241d28f3d5854d8873735eb9499d7ed527a5bb8e404583780100001000f0001000105b2016c801d31acec376ceb458efc3480080001000b000b0001000b0010005f000c00010001000d000d000d000d04e04939440480030001000d0012000e04e0493944048003000104e04939440480030001000d0027f69137e1de9f8814800500010027f69137e1de9f88148005000100010027f69137e1de9f88148005000100010001000c000b000b000b000b0001000c000d000b000b000b0001000100010001000b0001000d000d000d000d000d0001001200120016000f000d000d00110001000d000d00010019000b0011000b000100010001000d0001000b000b000b000c00010001000b0001000a000d000c0001000c0001000100010001000d000c0001000c00408ec6afab9032800400010011000e000d00010015000c0015000c000c0001000c000e000c000c000c0001000100010001000c0001000c000a000a000a000f000e00016d36401723534aa1d369c8d551eb902580090001000e000f000d0001000d000f000d0011000d00408ac627ab903280040001001002408ae625eb903280040001000f00010001000b0001000d045298944c2280030001000100010001000c000b0010000b00408ac6afab9032800400010010000c000c0001000f0001000f00010014000e0001000e0010000e0018000e00408ac627ab90328004000100100a0506bbb022800300010010000100010001000c0001000e00010001000d000b000b0010000e000c0010000c000b0001000a0001000b000c000b000b04852939440480030001000b00100485293944048003000104852939440480030001000b000b04852939440480030001000b00010485293944048003000100010001000f000d000b000d000d000100110013000c000b000f000100010001000100010001000b0012000b000f000b00010010048529394404800300010014000d000b000b000f0001000b000e4a2d37e1de9f8814800500010001000b000d000b000d0001000100100013014cc28083c3c000ebfd901580060001000b000b0013000b0001000100010001000a000100110001001101001000000200022200604004400400049571ab9035800b0001000c000100010019000c000c000c000172e848adce445c43506d71c173ab9025800900010010001b000e000100100012001000110010000100100010001900100010001b00100001001000150001000a0013000d04e04939440480030001000d000f000d00010010048529394404800300010016000d000d04852939440480030001000f000d000d000d0001000a000100170001001771489151afe96106db9193515b23b10df57b1b7f5cb878c284d89809e5116a1b10a79cb2305680130001db011c1c3229ca2b7cec57240ecad31ec4205c44800a000100010001002500164b864d36ddc84daab14de1ed21c7ed598b9be1095ff968f49501e15f51597b6a7dfe2d64a0478013000100161afcaf7d133f42d09acd2759753cd7a607e1cc26800a0001001c005300190001000f0001000f0011000f0001001000010001000f000f0001000f000f000f000f0001000100010001000167f14dd7e12efbcc600c01af43dd90258008000100010015000f00140012001300010001000f0001000f0001000a000f0011000f0011001600010010000f0018000f000f0013000f000f0018000f00010001000d000f000d000b0cc2828083c3c000ebfd90158006000100010013000f000c000b0010000b00010001000100010001000c000b000b000b000b0001000f000d000b000b000b0001000100010001000b0001000d000b000d000b000e00010013000d000b000b00100001000100010001000b00010012000b000f000b000b0001000d000d0001000b0001000b000c0001000b000b0001000102c2aac627ab903280040001000102c2aac627ab90328004000102408ac625ab903280040001000c0001000e0019000c000c000c00408ac627ab9032800400010010001b000e00010001000c0001000c0001000100010001000f000c0023000c000c00110001000d00010001000100010012001c0001001200010018000c000c0012000c00110019000d0001000c0cc0028083c3c000ebfd901580060001000a000d000a000b00010001000100010035000e0001000e0014000e0011000e00100010004a001000010001000100010cc0028283cfc281ebfd90158006000102408ae665eb903280040001000e00010010001d000e000e000e00408ac6efab9032800400010010001f00100001000a0001001219394404800300010001000100010001000f000d0001000d000f000d0011000d0001000d0001000100010001000100010001000d000d000d000f000d000d000d0011000d00010001000d00010001000100010001114033b0b3f3e200ebab90158006000100010001000d0011000f001400010001000e0001000e00010001000100010001045900d44c2280030001000d0019000f000f000d000d000d000e00016672446fde0ace9ff3b34e8f284380070001000d0001000d000c001386caa40480030001000c000d000c000f000c001386caa404800300010011000e000d0001000e000c000a0009000c0009000b0001000b00010001000b0001000100010001000b0001000100010001000b000100010001000100010282aac627ab903280040001000f08b226965822800300010010000c000b00ba73ceb9b5c488644280050001000e000b0001000100010001000b0001000b0001000b000c0010000100010001000b00010001000b000b000b000100010001000100010282aac627ab903280040001000f08b22696582280030001001000808ae625ab903280040001000b000b000e000b00010cc0028283cfc281ebfd9015800600010001000100121a4aa40480030001000a00121a4aa40480030001000b0015000a000a000a00121a4aa40480030001000f0017000c00010001000100010001001c7bc937e4015f881480050001001400010001000c000b0010000b0001000b0001000100010001000b0001000b000b00010001000d000b000b000b000100010001000b000b00010001000100010001000e00010001000d000b000b00100001000100100001000b00010001000b0001000b000100010001000d0001000b000b000b000c00010001000b0001000a00110010000c000a000a000a000d8ac6efab903280030001000f000c000a0001000b0001000b00010001000b0001000c0001000b000b0001000b00010001000b000100010001000100018a7937e2c26f8814800400010001000c0001000c000b8a7937e2c26f881480040001000100010001000b000d0001000b0001000b0001000b000c0001000100010001000b000b00010001000b00010001000b0001000b0001000100010001000c000cc28083c3c140ebfd901580060001000b000b0013000b00010001000d0001000a000c001a000a001300121a4aa40480030001000a001600121a4aa404800300010018000a0013000100010001000100010002828083c3ccc0ebfd901580060001000c0013000c000c000b0010000b000100010001000b00010001000b0001000b000b0001000c000d000b000b000b000100010001000b000b00010001000b0001000b000e0001000c000d000b000b0010000100110001000d000b00010001000b0001000b000b0001000d000d0001000b0001000b000c0001000b000b000103fff80380020001000d0011000c03fff80380020001000a000d000a000b000f001f000a000100010006000700060009000a0009000900090001000100010009000c00090009000900090009000a0001000a000a000a000a0001000d00010001000a00010011000f000c0010000a000a00010009000e0009000c00090001000100090009000100090009001f005f000900100001000a000a000a000a000a00010019000100100001000a000a00160012000a000a000100080009000100010001000a000d00010001000900120001000100010012000100090001001d0001001b015c1d55dfdb9005800400010001000100010001002200010029014c0d55cfdf9005800400010020000100230012000100010001000100010009000100010001000900120009000900010001000900090001000800110008000e000f000e000f0019000100150001001d0011001020103002200220000000001220123014201434102014355200135012601276b571bb1af9bb1a203980150001001100150013001b000e0001000800080008000a000b000a000b000a000100010001000a0017000a0015000a000a000a000a00010001000b000a000b00120001000100010001000c000e0010000e000a00090013000900010008000b0009000b000d0001000b00010001000900010011000f000a000e000c000900010008000100010001000100010001000100010001000100010001000100090001000900010001000b0011000b0001000b00010001000b000100130011000b0010000b000b000100010009000100010001000100010001000900010001000100010001000c000900010001001100150011000100010001000100130010001100100010001000010010000100080001000100010001000100010001000100010001000100010001000a0001000a0001001e000f0011001000010001000100010011000e0010000e000e000e0012000e00010010000d000f000e0001000100010001000f000e0010000e000c000c0010000c0001000f000a001300120001000b00010001000a000100120010000a000f000a000a00010012000e0015000e00010001000100010010000e0010000e000d000d000f000d00010008000800010009000a000900090009000100010001000900210009014c0d55cfdf900580040001000900090009000b0001000a000900090009000100010001000100090001000f011dce53604247088c0680050001011dcd295a5048f0d406800500010012000b0009000100090009000900090009000b0010001a0009000100090009014c0d55cfdf900580040001001600090009000100090009000900090009000b0010000100090001000900090012000e0009000900010008000b0001000b000c000b000b0010000b000b0001000b000b044140038ccccb83ebdf9015800600010012000b00120001001000010010001500100010001000100010000100100010014c0d55cfdf90058004000100230010001000010010000100100001c94149a9dfdf48b8d70c45e34247d5fc446dfbd27a3c077aee96d6428046800f0001001000100015000100010010001b001200100009f107a9e3d5edb1afe817a1257016800800010010000100080001000a0001000a000a001000010001000a0017000a0001000a000a000a0001000100080008000f011dcd295a5048f0d40680050001000f0011000f000f00100016014c0d55cfdf9005800400010001000f014c0d55cfdf900580040001014c0d55cfdf900580040001000f000f000f0001000d0016000d000f000d000d00100014014c0d55cfdf9005800400010001000d014c0d55cfdf900580040001014c0d55cfdf900580040001000d000d000d0001000800080001000b000d000b000d00110001003300010001000a000a000a001500110015000c00010008000b000a000b000b000a000c0015000100010001000a000a0011000f000a000a0001000800010001000c000d00100001001200010001000e000b000e000b000b0014000d00010001000b000b000b000b000b00160001000100010001000b00120010000b000b0001000104c87e98d06842fe4e43d02b3a564d6cd71bdd6ec3f62045800d0001000100110014000b000b0016000100010001000b000b00120010000b000b000100010011001100110015000100130001000100100001001000100010001700100001000100010001000100010001000100010001000a000a000a00010001000100010001000b00010001000100010001000100010001000100010001000a000a0001000a0001000b0001000b0001000100010001000100010001000a0001000a000a0001000c00010008001500120012001000140001001200010001000f0044ed923d1f300004605855b2820cb312dee38d05caeecf3a67dbf62055800f0001000f000f000f0016000f00010011000e0010000e00120001001200010001000e4a825c047580133a0a3a62b28caeb96df76effd563f62045800c0001000e000d000d0014000d00010017000f000e000f00120001001200010001000e000d000e000d000d0014000f000100080001000900010009000100090001000d4d55cfdf90058004000100090009000100090009000900090009000a00010001000100010001000900010001000100010009000a01d1b2fbdfd3d5069442800500010240888665ab903280040001000a0012000a0009000100090001000900010009000b001000090009000a00090009002000010009001a0001000100010001000100090001001c0c7f527e54c18112d73c904d14168008000100160009000a00090009001a00160009000900010008000c001f001600080011000800150008000800080009000100010001000100010001000b00010001000c0012000100120010000b0015000b00010001000b0001000b0001000b000b0001000b000100010001000b0001000b000b000100010001000100010001000b00010014000b000100120014001800130010000b00010001000b0001000b0001000b000b0001000100010001000b000100010001000b0001000f000a00130012000a001100120010000a000f000a000a0001000900010009000100090001000d4d55cfdf9005800400010009000900010009000d4d55cfdf900580040001000900090009001d5d55dfdb900580040001000100010009000100090001000d00090350ab24233e9ace4e53fb9b31a3a58f7444800900010009000100030443cccccb83ebdf90158006000100030443cccccb83ebdf90158006000100030443cccccb83ebdf90158006000100120002860f3e0a1ce22823800500010009000100090009000900090009000bae3ec7be4612d73d25130416800700010018000d5d55cfdf9005800400010009000a00090009000d4d55cfdf900580040001001800090009000100090009000900090009001a858cdb0e1a2b7e499c3c7c2efb554444800900010019fcaf5429e033e71006c0a843800700010013000900010009000900120010000900090001000803fff8128002000103fff812800200010012000800170008000800014d55cfdf90058004000100014d55cfdf9005800400010008000800010001000100010001001a0001001d5d55dfdb9005800400010010001a0010003b001000150013003400130001000100010001000100100001000100100010001100100010000100100010001000010001000100010001001d5d55dfdb900580040001001000190010003f0001001d5d5ddfdb900580040001001700120010001d5d55dfdb90058004000100100001000100010001000100100001001000100001001100100010001000100010001000010014001200120010001a000f00015d5ddfdb900580040001000f000f000f0016000f00010007000100010001000105b2016c8016c96c91cc406b458efc3480080001000a00150001001c000a000a000a0018001000016d364016c83344efd369b20d51ab902580090001001000010001000100010001000a001100010011000a000a000f000d0010000e000a000a00010001000100010001000a000c0001000a0751006928fd8d379259bea67c3a68963107faa6db294b91dd65f02c1a86d046801000010001000a001c00180010000a001000010001000100010001000c00110011001102c2aaeee7ab903280040001000a000d000a0010000e000e000a00010002aac6e7ab9032800400010011002b00110010000e0010000e000a00090001cdddcfdd90058004000100090001000c000a0008000c00080007000100060008000a000a000b000a000100010001000c00090001000a000e0009000e00090009000100080009000a000a000a00090001000c000c0009000100090009000b001000090009000100080001000100010001000a0001000d000c0009000c000a000e00090001000900090001000d0009000d000d000d00090001000c000c0009000c00090009000b000100090009000100080009000800090008000a0012000d0014000a0001000f0001000a000b000a000b000a000a000a000a0001000800080001000a000a000a000b00010001000e00010012000a0009000a000900090010000900010008000a0009000a000a0009000b000c000c000f000100090009000b000e000900090001000800010001000a000100010001000e000d0001000a0009000a000900090001000900010001000b0010000b0001000b0001000e000b0001000c0010000b0010000b000b0001000f0009000d000d00090001000c000c0001000c00090009000b0001000900090001000b00080001000100010001000100010001000e0001000b000d000b0001000a000d000a000100090013000d0015000e0001000100010001000f000d000f000d000c000c000f000c0001000e000a000e000d0001000b0001000d000a0001000b000f000a000f000a000a00010010000e0014000e00010001000100010010000e0010000e000d000d000f000d0001000800080001000800080008000800080009000b000b000800010001000a0001000a0001000f000e000a000b000a000b000a0001000a000a000100080008000a000d000800080001000800080008000800080001000b000b000b000b000b000e000e000f0001000b000b000d0010000b000b0001000b000b000e000f000e000e000e000f00110011000e0001000e000e00100001000e000e0001000b0001000a000100010001000f000e0001000b0011000b000a000a0001000a000100080008000a0011000e0010000e00120001001200010011000e4a826300992c133a0b6468a48caed17a023dcfd563b62045800c0001000e000d000d0014000d000100080008000100070001000100010001000e000b00100001000f000c000b000c000b000b0010000b00010001000b0001000b0001000b000b000e000b0001000c0001000b0001000b000b00010001000100010001000b000b000e000e000f0001000b000b000d0013000b000b00010001000b0001000b0001000b000b000e000100010001000b000d00010001000b0001000e000a000e000d000a000d000b000f000a000f000a000a0001000a000a0007000a0001000a0001001d5ddd5fdb9005800400010001000d000a0020000a000a000a000e000c001d5ddd5fdb900580040001000c00010001000100010001000a000d0001000d000a000a000b000d000c000e000a000a0001000a0001000a0001000a000c001f000a0012000a000a0010000e000c000a000c00010001000100010001000a000d000d000d0010000a000a000a000c000e000a000a0001000e000d000e000d8ae6e5ab903280030001000a0009000a00090009001000090001000700070009000c0007000700010001 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_1R : gtree 5 (rootTable ⟨0, 1, false⟩) 105 h2 [h1, h0]
    0x700080007000700070008000a00080019000902aacc0447ab903280040001000f001200010001000100010009000a0009000b00010001000100010001000d000100c40d548ffd9005800400010001000100010001000b000a0001000f000f00010008000900090015000802aacc0447ab903280040001000100120008000100080001000100080008000b000100070008000a00080001000100010001000100090001000900090009000a0009000b00010007000800090009000c0008000100c40d548ffd90058004000100010008000100080009000900080008000b00010009000a000900090009000100c40d548ffd9005800400010001000900010009000b000900090009000a000100070007000800010008000800080008000a0009000d000904db0480a42280030001000b001f000b000100010001000100150009001204db0480a4228003000100010009000900090016000b004a69fb008faae4682380050001000a0013000a0001000100010009000100090001000900010009000a000900150009000100010001000133b00000a280c3006bab9015800600010001000a000a0017000900190007805c97423786bd446fa61d910416800800010001000b000a0001000a004a6860f0eacae4682380050001000c0001000c0001000100010001000d000a00010001000100090009000d00010001000a0001000a33b00000b380c3006bab9015800600010001000a0009000b0009000b000900010008000a00080008000800010007000c0007000a00070001002a0020003200180028001e00120001000100010020000f00110018000f0001000d000700070001000a000900090009001e00010016000900010009000100010009000900010001000700070009000f0009001000090001000f000900090001000900090009001e0009000b00010011001e001600240010001e0016002400010001000100090009001c0010000900010007000b000a000a000a0009000100c40d54cffd9005800400010001000900010009000900090018000900090001000100080008000800080008000900090009000c0001000a000a000a000d000c0001000c000f0001000100010001000a000f0001000100080008000a000f000a000a000a000b000b000b000e0001000a000a000a000a000a000a000100080008000800010006000700080008000a0008000b0009000800090001000c00010008000d00080008000800010009000d0008000b00080008000900090009000a000c000c00080001000800080008000100080008000f00080001000a0001000a00080008001300090008000c0008000900090008000800010001000a0001000c0001000a000b000a000b0010000a000c000a000c000a000a000a0001000100010001000100080009001100090008000a000800080009000800080008000100070009000b00090009000900090001000100090001000900010001000900090009000100070009001700090014000900090001000a00090001000900010001000900090009000100070001000a0001000100010001000100010001000c0001000c000a000e0001000c000b0001000a000a0001000a000100010001000100010001000a0001000100010001000a0001000a000a0001000a0001000100010001000c0001000c0001000e0001000c000a00010010000a0001000a000a000100010001000100010001000a000a0001000a000a00010001000100010001000d000d0010000d000d0010000d000d000f000d000d000f00010001000100010001001e0010001f0010001100160011001d00010010000100100001001000010001000100c0cd548ffd90058004000100100017001000110013001800c0cd548ffd9005800400010001001000010010000100010001000100010016001000250010001c00160a250e06800480030001001800120010001800100001000100010001000b000b0014000b0014000b000d000b000c000d000b000b000100010001000100010001000f0013000b0013001a000b000d000b0001000b0011000100010001000100010001000b0013000b0013000b000d000b000c000d000b000b0001000100090009000100010001000101c1cd548fdd900580040001000f001d000f01c1cddc8fdd900580040001001201c1cddc8fdd90058004000100160011000f026f0f434acd247b4812e6267761971d220a54bb891d065e949585f6f7c92953464a10fdd04780130001000f00010001000100010001000f000f0010000f000f0001000f000f0011000f000f00110001000900010008000a0008000a000800090001000800080001000800010001000800080009000100080008000a0008000b0009000800090001000c000100080001000801cdcc0dd7dd903280040001000800010008000800080008000800090010000900080009000800080001000800080008000100080008000800080008000900090009000f000c000800080001000800080008000100070008000800080007000a0001000c0001000a000b000a000b000f000a000b000a0001000a0001000a00010007000700010001000100010009000a000a000a000900010009000900090009000900090001000700070007000100060007000800080001000800010009000100090001000100080008000100080008000800010001000a0001000a000a000c0001000c000a000a000a00010001000a000a00010001000100080001000800080009000900090001000100010008000900080008000800010001000a0001000a0008000a0014000a0008000800080009000a00080008000100010008000100010001000100080009001000090008000a000800080001000800080008000100080008000b000a0001000a00c1cddc8fed900580040001000b001f000b000b0009000c000900010009000100010001000800070009000b0009000900090001000c0001000900090009000b000b0009000900090001000700090001000900010009000100120001000900090009000a000b00090009000900010007000100060008000900080009000800010001000100080009000800080009000800080009000100080008000900080001000900010009000a0001000800080b3beeb9b0048003000100080b3beeb9b00480030001000800010008000800080008000800090001000900080001000800080009000800080008000100080008000800080008000900090009000e00010008000800090008000800080001000700080008000800070001000a0001000a00c1cddc8fed900580040001000b000b000b00120009000900090001000900010001000100070007000800070007000700010009000b0009000900090001000100010009000a00090009000900090009000a0001000b000b000b000b000b000100010001000b000d000b000b000b000b000b000b00010009000b0009000e00090001000100090009000100090009000900cc0d54cffd9005800400010009000c0001000c000c000c000c000c00190017000100120001000c000c000c001a000c000c000100080009000100010001000a00010001000100091ec4b27b4967d28e665cec7defdb9a44b988bc44800a00010001000100010001000100090001ad7bac80ea350c4e202086b0f35f9e4c5650f841c888fdab0eed1a33b1d4c84680100001000100010001000100091ec4b2811870536fd8a8c1c2675b9a44b988bc44800a0001000100010009000100090009000100010009000900010008000100010001000d00802280b3f3c300ebab9015800600011ec4b273d41c458e9dab20f4675b9a44b988bc44800a000100010001000c000b000e000b0001000100010001000100080009000800080008000a000b000a000d000a0001000d0001000a000b000a000b000a000a000a000a0001000100060006000800090008000900080009000b000a000b000a000a0013000a00010001000100090009000900090009000100010001000100010001000100010001000100010001000b000b00010001000b00010009000b000b000b0009000a000a000a000900010009000900010009000900090001000800090001000a00010001000a0001000a000a0001000a00090009000900090009000100080009000a000a000a0009000a000a000a0009000100090009000a0009000900090001000a000b000a000b000a00010b3beeb9b004800300010001000a0001000a000b000a000a000a000a0001000800080008000100010009000800090010000900080009000e000c000b0001000b00010001000800010001000b0011000f000100080008000a000e000e0009001200090001000100010008000b000800080008000100090001000900090008000800180008000100010008000d00010001000800010001000c0008000c0010000800090009000900010001000a00080001000800080008000100090008000900010001000100010001000d00010008000a0009000b00110011000100080008000100010001000900010009000f0001000a0008000100080008000800010009000a000900090008000800010008000d00010008000d0009000a0008000a0001000c0008000c0010000800090009000900010001000100080009000800080008000100080007000f000700010006000900070009000b0009000800090009000c000a0001000a0001000100080001000100080011000b0001000800090012000900090008000900100009000100010008000800010008000800080001000800090008000900010001000100010001000d0001000800090009000800110001000100010009000d00090001000b001d000b0001000100010001000100090001000900010009000a000900090008000900010009000d00010008000800090008000800080001000700080007000a000700010006000d000a0009000b000b00080001000e00010001000800010001000a000d000a0001000d0008000b00090008000900090009000100090001000800090008000800080001000d000b0009000d00080008001200080001000b0008000c0001000100080001000100100008000c0009000800090009000900010009000b000800010008000800080001000e047fe480a42280030001000e000d000b000d000b04864cc0a422800300010001000100010001000b047fe480a42280030001000b001100010009001400190012001d0017002100170029000100190001001d000e001f0017000e00010009000100010009000100010008000100010001000b0008000a00090001000100010001000100080001000900080009000a000900010009000a0008000100080008000800010001000a0009000100080008000100080001000a000800010009000a0008000a000100010008000c0009000800090009000900010009000b000800090008000800080001000e000a000b000b0001000d000100010001000100010001000900090001000100010007001200cc880dd7fd90328004000100120011000f0013000f00cccc0dd7fd9032800400010001000100010001000f00cc880dd7fd903280040001000f0017000100070001000700010009001a000b000b000800010001000100010008000100010008000d000100010007000100130011000a00080009001200090001000100080008000100080008000800010009000104864cc0a4228003000100150029000b001a000b04864cc0a422800300010001000100010001000b04864cc0a42280030001000b000b00010008000f0008000100010001000100010008000100010001000c00080009000900080001000100010001000a0001000c000a000b000a000b0001000a000c000a0001000a000a000a0001000e000a0001000a00080009001100090001000a00080008000900080008000800010007000100090014000b0001000a0001000a0001000100010009000900090001000900010007000a000700010007000e000a000e00010001000100010001000c00080008000f000f000a000d000a0001000e0008000e00010001000900010009000800010009000800090008000800080001000e0012000e00010008000800010008000c00010008000c000f00180008000f0001001100080011000100080009000900090001000100010008000f000800080008000100010001000100010001000b0001000b000100080008000100010001000100010001000100080001000100010009001200090008000c000a00080001000800080008000100010333dd50b1da5ba60fc63c142843800700010001000100080008000100080001000a000800010001000b0008000b0001000100080001000100080009000900090001000c000a0008000b0008000800080001000f30300000a280c3006bab901580060001000f00010001000100010001000c000e000c0001000c000802c1e99a26c8000005b4d933fb75ba15b240f9e1090d3654ebde92d6249a202980110001000c0001000100010001000100010001000c0024000c000b000a00015cc71a961f49fb81768f832c19fda85380090001000a0001000a000d000a000100080008000f000a000f00010001000100010001000b0001000b000b00090009000d000d00010007001200880dd4cffd900580040001001200010001000100010001000f0013000f00880dd4cffd900580040001000f00880dd4cffd900580040001000f00170001000700010001000b0001000100010009000100010001000100010001000a000b0001000b000100010009000f00090009000a000a000a0001000900010009000a000900090009000100010001000d0001000c0009000c00090001000f0001000d000a000100010001000100010009000900090009000a000a000a00010009000f0009000100090009000900010001047fe480a4228003000100110014000d000e000d04864cc0a422800300010001000100010001000d047fe480a422800300010001000f0001000a0001002000010016001c0028001c00320001001e0015002400010026002000110001000a000100010001000100010009000100010001000b000a000b00010001000f0001000100010009000100090009000a000a000a00010009000c0009000100090009000900010001000b0001000c895547df903280040001000f0009000a0009000103345079014b1003e919ad54684380070001000a00010001000b79a844ccfae450311d970828fc5da85380080001000b000100010009000900090009000a000a000a00010009000f0009000a00090009000900010001000b000100010001000e000100010001000100010001000a000a0001000a000100080001000b00010001000b000c000c000c0001000b000e000b0001000b000b000b000100080001000900090009000a00010001000e0001000c00080008000a000b0008000d000c000100070009000b000900090008000900010009000c000100080008000b0008000800080001000b0001000b00010001000c0001000c0001000a000a000c0001000a0001000e000100090001000900010001000a0001000a0001000800080009000100080001000b00010008000900120009000900080009001000090001000a00080008000100080008000800010008000f30300000b380c3006bab901580060001000f000100010001000100010001000c000e000c0001000c0005b29f7800003355ef223d160d99ab902580090001000c0001000100010001000100010001000b0001000b000b0009000c00090001000900010009000100080007000b0009000b00010001000a0001000a000b0001000b000900090009000d000900010007000a000700010006000d000d000d000d000e000100d222d0ece0608ba806800500010001000f0001000d0010000d000d0010000e00010008000d000f000d000d000d001600150015000f0001000d000d000d0014000d000d000109cf6eb9b00480030001000b000b000b000b000c000c000c000100010001000b000b000b000b000b0001000b0009000a000a000b000b0019000b00010001000100010001000900110009000100090001000900010001000b000a0013000a000100010001000900010009000e000900010009000c0009000c00010001000100010001000c0001000a000a000d00090011000900010001000a0001000a0001000c0001000c00010001000100010001000a0001000a0001000a0009000a000b0001000a0001000a000c0001000a0009000d0009000e000900010008000800080008000800010006000600060001000700080007000700070008001500080016000902eecc0447ab903280040001000f00110001000100010001000d00120001000800010001000100010001000d000100c40d548ffd90058004000100010001000100010001000a0001000f000a00010008001200130012000802eecc0447ab9032800400010001001100080001000800080001001000080008000100070008000100080001000100010001000100090001000900b5458693a30fef3c148005000100010012000100080001000700080010000900090008000100c40d548ffd90058004000100010008000100080008000900100008000800010009000a000900090009000100c40d548ffd9005800400010001000900010009000a000900090009000d00010007000700090001000800070007000700090008000900080008000a0001000a0008000100080001000100080008000a00010008000100080011000a00080009001000090008000100080008000100080008000800010008000900080009000800080001000100010008000100080009000900080008000a0001000b0009000100090001000b0001000b0001000100010001000100090001000a0001000900080009000900080009000100090008000100080008000900080008000800010007000b000b000b000e000b000f0012000b000b0001000b000b000b01cc0d55cfdd900580040001000b000d0001000700090007000100070007000700070007000e000d000d00070001000a0009000900090012000100100009000100090001000100090009000a0001000700070009000b0009000900090010000f000f00090001000900090009000e000900090001000c00070007000100070007000700070007000800080008000700010009000900090001000b0001000b0001000100090001000100090001000a0001000700070009000b000900090009000a000a000a000900010009000900090009000900090001000700070007000100060007000e000e000e000e000e00010001000e000e0001000e00010001000e000e001000010001000e000e000e000f000e000e000e000100100001000e0001000e0010000e0001000e000e000e000e000e0015000e000e000e000f000e000e0001000e000e000e0001000e000e000e000e000e000e000e000e000e0010000e000e0001000e000e000e0001000d000d000d000d000d00010001001000010010001000100010001100100011001000010010000100100001000d000d0001000100010001000f0001000f000f000f0001000f000f000f000f000f000f0001000d000d000d000100070006000900010009000100090001000100090009000100090001000100090009000100010008000900010009000a0009000e0011000900090009000900090001000100090001000100080008000a000100010001000100140026001c002e000b000b000b000b000b00240014000b0001000a0008000a0001000900010009000a000a000a000a0009000a000900010009000100090001000800010001000100010009000a000a000a0009000900090009000a0009000900090001000100010001000a000a00010002b691280277372368c85ecb9ae72c5ed84eca0f84a991666607158113f446801000010001000a0001000a000b000a000a000a0001000100080008000a000a000a000a000a000b0015000b000a000a000a000a0001000a000a000a00010001000600060009000e0009000900090001000100010009000a00090009000900090009000b0001000f0009000900090001001400010011000d0001000901cc0d55cfdd900580040001000b0017000b00090001000900090009000900090006022ed3c1421ac83dd10970e028438008000100100011000900010009000900090018000900090001000900090009000900090001001000110009000100090009000900100009000900010008001700180017001800010017001a00170019000100170019001700170acf5ff2c40ca6b73da718013735310da853800900010017000100100012001000110010001000100010001000010010001000100018001000100001001000160010001100400404440004040400000002800c0aac0004040400000c0c4048c0c8c00808ceab11adb6f36b1a2039801500010010001000100001000100100016001200100acf5ff2c365051d51a718013735310da85380090001001000010008000100010001000a000a0001000b0001000a000a000a000a0001000a000a00010001000800080008000f01cc0d55cfdd900580040001000f0010000f000f0010000f01cc0dd5cfdd9005800400010001000f01cc0d55cfdd90058004000101cc0d55cfdd900580040001000f000f000f000100080008000100060006000600010009000b0009000b04db0480a4228003000100140034001404db0480a42280030001001a0001001a0001000100010001001800140016001400010009000b000a000b0025000b0031000b0001000100010001000f0009000b00120001000b0001000b00010001000100010001000100010001000c000b000b000100190001000a000b000a000b000d000b0001000b002500010009000100010009000f000b0001000f0001000f000e000e000100010001000e0001000e00010001000e000f000f00010009000100010001000100010001000100010001000a000a00010009000b000100010008000a000a000a000a000c0001000d0001001200010009000a000a0009000e000b0001000b0015000b0011001a00010019000100010001000a000c000a00160020000e0001000a0e8ec002800cc3416bfd901580060001000a00010006000900080009000900080009001200110012001200110011001100110001000100110011000100110011001100010009000f0001000f000e000e000100010001000e0001000e00010001000e000f000f0001000b000a000b000a000c000c0001000c00010001000a00010001000a000e000c000100080008000b000a000b000b000a00130013001300010001000a000a000a0012000a000a000100080008000800010006000600070007000700010001000100140e8c82828002c3006bfd901580060001000e0001000e000d0001000d0001000100010e8cc282800ec3416bfd901580060001002a0001000100010001000e00090001000100010001000100010001000100090f0cc282800ec3416bfd901580060001000f000100010001000100180013001800010018000d0001000d000100010001001500010001000100010001000e000c000a00010010000d00010009000100010009000e000f0001000100010001001002c0622a8008ec007ab928338006000100230001000c000b0001000b00010001000b0c0c0282800ec3016bfd90158006000100110001000b00010001000100010001000100010001000b0001000b000c000b000b000100010001000b00010001000100120001000100010001000c0001000c0001000100010001000e000100010001000100010009000e000a000e0001000c000a000a00010009000100010001000800010001000100010001000a000d000a0001000c0009000a000a00090001000100010001000100010001000100010001000100010001000a000c000a0001000100010001000100010001000d000a000b000b000b000a000c000c000a0001000a000a000a000100010001000100120c0cc2828002c3406bfd901580060001002f0001000e000d0001000d00010001000d0c0cc282800ec3416bfd90158006000100130001000100010001000d000a000b000b000b000e0010000a000a0001000a000a000a000100010001000100010001000100010001000e00010001000c000b0001000a000d000a000100010009001300090009000a000a000a00010009000100090001000900090009000100010001000f000100010010000100100013000f000c00010001000100010001000100010009000900090009000a000a000a0016000900090009000100090009000900010001047fe480a422800300010015000b000b000c000c000c0012000b0012000b0001000b000b000b0001000a000100010001000b000b000c000c000c0001000b0001000b000b000b000b000b0001000a00010001000100170001000100010001000e0001000e000100010001000100010016000100010009000100090009000a000a000a00010009000e000900010009000900090001000100140001000c895547df903280040001000f001e000f000c8d5547df90328004000100100012001000010001001c00210011000100010009000900090009000a000a000a0001000900090009000a0009000900090001000100010001000100010001000e000e000100010013000b000a000a0001000a00010008000100010001000d000d000e000e000e0001000d0001000d0001000d000d000d0001000800010009000b0001000b00090009000a0001000a000100090001000900010009000b000900010009000a0001000a000a0009000a000a000a000d00090009000900010009000900090001000100010001000899a4f0eacae4682380050001000899a4f0eacae4682380050001001e00010018000b000b000b000b0001001600c048888004cc157fd9283380060001000b0001000a000e000c000e00010001000100010001000b000b000b000b000b00010001000b0001000a000100010001000100010001000100010001000c0001000c000100010001000100010001000100010001000a000100090009000a000a000a00010009000a000900010009000b000900010008000a000a000a000a0009000a000a000a0001000900090009000a0009000900090001000b0001000b0001000100010001000100010001000a000b000a000a0001000c000100080001000100010016001400452e98109343014a189089b568e843800700010022000d000d000d000d000100010016000d0001000a00010006000e000e000e000f000e0001000c00010001000c000b000e000e000b0010000f00010017000b000b000b000b000c000c000c00010001000b000b000b000b000b000b0001000e000b000e000e000b000c000c000c00010001000b000b000e000b000b000b00010008000800090009000900010001000100010001000d000b000d00010001000a00010001000100010001000100010001000100010001000c000b000c0001000a0015000a0001000a0001000a0001000d0001000d00010001000c000b000c0001000c000a000b000c000a0001000e0001000800080008000800080001000600060006000100070009000a0011000a000800090008001200010001000100010009000b0009000e000100070008000a000c000a0008000900010012000800010008000100010008000800090001000700090011000c001100090009000100090009000100090001000100090009000a0001000b0001000b00010001000100010001000b0001000b000b000a00019b25a5c569602253df81a7df9025800800010001000100010001000700070001000100010001000800010008000100090001000900090009000100090001000100070008000100090001000800010001000100080001000800090009000800080009000100090001000900010009000100010009000900010009000b000900090009000a0001000700070008000100090009000900090009000b000100090009000100090001000100090009000a0001000900080008000800080009000900090001000900010008000b0008000800080001000900090009000900090011001000100009000a000900090001000f000900090001000d0008000b000800080009000900090010000900090008000100080008000800010007000800010009001300090009000a0009000a0001000a00010009000a0009000a000900010008000100080001000900080001000100010008000a00080009000900080008000900010008000100010001000100080009000100090008000900080008000900080008000800010007000800070008000700010007000c000a000c000a000b00100010001000010001000100010009000100090009000100070009000a000a000a00090010000f00100009000a00090009000100010009000900010007000c001200010012000b000b000e000b000b000c000b000b00010001000b000100010001000f000e0001000e000e000e000e000e000f000e000e00010001000e00010001000700070008000700070009000b0009000100090001000100090009000a00090009000900010009000b000100010001000100010001000100010001000a000a000a0009000900010001000900010007000b000a000a000a00090001000100010009000a0009000900090001000900090001000100080009000800080008000b0001000b000800010008000100010008000800090001000900080008000800080009000b00090001000900010008000f00080009000800010008000800080008000800090011000900080009000800080001000800080008000100080008000800080008000900090009000d000900080008000100080008000800010007000800080008000700080007000700010001000100010009000a000a000a0009000a00090009000900090009000900010007000700070001000600080001000100010001000a001200110018000c0001000c000a000b0011000b001200010001000a0001000a000a0020001800260001001a000a001c0012001e0012000a00010001000a0001000a000a00180011001e000c0012000c0011000b0016000b000a00010001000a0001000a000a0026001e002c0011000b0011000a000a0024000a000a00010010001e00160024000a000a000a00090009001c0010000900010008000600010001000100010008000a0001000a000800080008000100010008000800090001000100080001000800080009000a0009000100090008000800010008000800080001000100010001000100080009001200090008000900080008000100080008000800010001000800010008000800090009000900010009000900080009000800080008000100070008000900080008000800080007000800070008000700010006000800010008000100080009000d0009000800010008000800090008000800090001000100080001000800080009000900090001000900080008000100080009000800010008000800080008000800090011000900080009000800080009000800080008000100080008000800080008000900090009000100090008000800090008000800080001000700080008000800070008000700070008000700070007000100090001000900010009000b000d00090009000100090009000900090009000a0001000100010001000100090019000102408c8665ab90328004000100090240888665ab90328004000100010240888665ab903280040001000a0017000a0009000100090001000900010009000d001000090009000a000900090009000ccd54cffd9005800400010009000c00010001000100010001000900170001000100160009000a000900090001001a0009000900010008000a03fff81280020001001a00088ac665ab903280030001000800090008000800080009000100060006000700010006000700090009000a00090008000f0008000f000100010001000100010011001000080001000700080009000900090008000f0001000f00080001000800080001000e000800080001000700090010000c001000090009000100090009000100090001000100090009000f0001000b000d000b00010001000100010001000b000d000b000f000a00010001000a000100070007000100010001000100080001000800010009000100090001000c000100010008000100070008000100090009000800010001000100080001000800080009000100080008000100090001000900010009000100010009000900010009000a00090009000900010001000700070001001100010011000f000f0001000f000f0001000f00010001000f000f000f00010001000900090009000a00080008000100080008000100080001000100080008000a00010007000900080009000900080009001000090008000a00080008000100080008000800010007000b0009000b000a0009000a0009000a0001000a000100090001000900130009000100080007000800090001000900010008000800030143ce8cc3036bfd90158006000100080008000100080009000900080008000a00010001000a000f000a000a000b000a000b0001000a0001000a0001000a000a000a0001000900080009000900080009001000090008000100080008000900080008000800010007000b000b000b000c000f000100030143cc0cc3836bfd9015800600010019000100010001000b000b00180011000b00010007000f00070001000700070007000700070011000e000f000e0014000e000e000e00010016000100130001000e0016000e00010001000f000e000e000e000e000e000e000e000f000e000e0001000e000e000e0001000f000e000e000e000e000e000e000e00010011000e000e0001000e000e000e000100070008000700070009000c0009000900090001000100010009000a0009000900090001000900090001000e000d000d000d000d000e000e000e000d0001000d000d0001000d000d000d00010007000700010007000700070007000700080008000800070001000a000a000a000a000b000b000b0001000a000a000a0001000a000a000a0001000700070009000c000900090009000a000a000a000900010009000900090009000900090001000700070007000100060007000c000700060001000100010001000a000a0001000a000a000a000a00010001000a000a000c00010001000a0001000a000a000b000a000b0001000a000a000a0001000a000a000a00010001000100010001000a000b0014000b000a000a000a000a0001000a000a000a00010001000a0001000a000a000b000b000b0001000a000a000a000b000a000a000a00010009000a0009000a000a0009000a0009000d000900130009000100060006000900010009000100090010000d00090009000100090009000900090009001c000100010009000100090001001900090011000100010009000f000b0017001c0009000100090009000900090009000ccd54cffd900580040001001400110009000a000900090009001800090009000100090009000900090009001700110011000900010009000900090010000900090001000800170018001000080011000800080008000f0008000800010006000600060001000600070009000a0011000a000100010001000100080009000800100009000b00090001000100070008000a000c000a0008000100010001000800090008000b000900080008000900010007000100010001000100090001000100010008000100080001000900010009000c0001000c000c0001000c000c00010001000c000c0001000c000c000d000c000c000d000100080001000900010008000100010001000800010008000b000900080008000900010007000900010001000100090001000100010009000900090009000a00090009000a00010007000700080007000700080001000900090009000900090001000100010009000b00090009000a00090009000a0001000900080008000800010009000100090008000100090008000b0008000800080001000900090009000900090011001000100009000100090009000d000f000900090001000d0008000b0008000800090009000900010001000100080001000800080008000100010008000100090008000a0001000a00080001000800010009000800080009000100080001000100010001000800090010000900080001000800080001000800080008000100080007000a0009000100090006684001723216c96c91cc4010258efc3480090001000b0001000b0001000100010001000100090001000b8bc8b03cfd8ade36272f9cc7b932181a950971355827800c00010001000a0009000a00090001000a0001000a0009000100090009000a0009000a000900010007000800070008000700010007000c000a000c000a0001001000010010000b0001000b00cc0dd48ffd9005800400010009001200090009000100070009000a000a000a00090010000f00100009000100090009000c001200090009000100070001000100210001000b000b000e000b000b0001000b000b002b0011000b0011000100010001000e0001000e000e000e000e000e0001000e000e000f0001000e000f000100070007000100010009000100090001000100010009000100090009000a00090009000a000100070007000800cc0dd48ffd900580040001001100170011000100100001001000100001001800cc0dd48ffd900580040001002e00100022001000010007000a000100080009000800080008000100010001000800010008000a000900080008000900010009000800080008000100090001000900080001000a000800130008001000080001000800080008000800080009000100090008000100080008000a000800080008000100080008000800080008000900090009000d000100080008000a00080008000800010007000800080008000700010009000100090001000b0001000b00010001000100090001000a000900010001000100070007000a000a000a000a000a000b000b000b00100001000a000a000a000a000a000a000100070007000700010006000100010001000100080008000100010008000a0008000a000900080008000900010001000800010008000100090008000900080001000a00080001000800080008000100010001000100010008000900010009000800010008000800200008000800080001000100080001000800080009000900090001000100010008000b000800080008000100080008000f00080007000b0009000700080007000800070001000100010001000100010011001100010001000100110001001200110025000100010001000100010001000100130011001300030143ce8cc3036bfd9015800600010001001a001100030143ce8cc3836bfd9015800600010011001100010001000100010001000100110011000100110023000100110011000100010011001800010001000100010001911dc8c04c0c7fd9283380050001001300110013000100010001001100120011911dc8c0cc1d7fd92833800500010932b207622c024e40b81386801680070001000103fff812800200010010001700100010001200180001dccccffd903280040001002e0010002200100001000800010008000100080001001800080008000a0008000a000900080008000900010001000800010008000100090008000900080001000a00080001000800010008000100080008000800080008000900100009000800090008000800220008000800080001000800080008000800080009000900090001000100080008000b000800080008000100070008000800080007000b00070007000a00070007000700010006000100010001000105b2016c801d31ac91cc4010258efc3480080001000a000c00010015000a000a000a001f000c22802200b3b0d3406bab90158006000105b2016c801d31acecedac90258efc348008000100010001000100010001000a000b0001000b000a000a000a000a000c000a000a000a00010001000100010001000a000a0001000a00130001000a000e00010001000a000100010001000100010001000a000b000b000b04529e8aa42280030001000a000d000a000b000a000a000a0001000d1e8aa42280030001000b001f000b000a0009000c000900150009001203fff80380020001000100060007000700060006000700010009000a00090009000100090001000a000100010009000100010001000100010001000b000b000b000b000b000c000c000c0001000b0001000b0001000b000b000b0001000900170009000f0009000100010001000100010009000100010001000900010001000b000b000b000b000b000c000c000c00010001000b000b0001000b000b000b00010001000100010668416c8016c96c91cc4010258efc3480080001000b000d000b0001000e05b2016c801d31ac91cc4010258efc3480080001000d000c000b05b2016c8016c96c91cc4010258efc3480080001000b000100010008000100010001000100010001000100010001000c0001000c000b000b000100010001000a000f000a000f0001000a0001000a00010001000a0001000100010001000100010001000d0001000d000c0012000c0001000e0012000e000e000c0018000c000100010009000a000100010001000d00010001000e000a000a000a000a000900010001000100080001000a0001000a000c000d000d0001000e000a0009000a000a0009000e000100010001000100010001000d000a00010001000f0010000a000c000a0014000f000c0001000b0001000b0001000a000b000c000b000e000a000c000a000a000a000a000a000100010001000100016d364017235344efd369c8d551eb902580090001000d000f000d0001000f00016d364016c8334aa1d369b20d51ab902580090001000f000e000d00016d364016c83344efd369b20d51ab902580090001000d0001000100010001000b00010001000b0001000b000f000a000b000a000a000a0001000a00010001000b000b000b000b0001000b0001000c00010001000b000100010001000100010001000a0009000900090009000a000a000a000100090001000900010009000900090001000b000b000b000b000b0014001300130001000d000b000b00010012000b000b000100170009000f00090009000a000a000a000100090009000900010009000900090001000800090001000a0018000a000a000b000a000b0001000a0001000a0001000a000a000a000100090001000900010014000f000100010001000e000a000a000a000a00090013000900010008000a0001000a0001000c000a0001000a000e0009000a0009000a0009000e0009000100080001000100010001000a000b0001000b000e000a000c000a000a000a000a000a000100080008000800010009000a000900090001000900010001000100010009000100010009000100010001000d000b0009000b000b000d0014000c000100010001000100010009000d00010001000900100009000d00090001001100010001000b00090009000100010009000100010009000b0009000b0001000d0001000c00010001000900010001000900010001000100080008000100010001000100010001000100010014000100110001000e00010001000e000100080001000100010001000c0027000c95038e02f90012b2ff91c9afe4b83c124e380be736bb4e646c36800d0001000e0011000e0017000c001bf516ef719228db259c9df325d7a05885d4c17e49c77983e404bbc598dc4680100001000c000e0001000b0001000b0001000b0001000100010001000b000b000100010001000b00010001000800010001000d0001000c000d000e000d000e000c000e000c000c000c000c000c00010001000100010001000a00100001000a000f0001000a0015000a0014000a000c00010001000100010001000a000b000b000b000100010001000a000a000a000a000a000100080001000100010001000a000b000b000b000f0001000a000a000a000a000a000a00010001000b000d000b00090001000c0001000c000100010001000100010009000100090001000a0009000900090009000a000c000a000100090001000900010009000900090001000b0009000b0009000c000a000c000a000100090001000900010009000e0009000100100009000d00090009000a000a000a00010009000900090001000900090009000100080009000900090001001000010010000f000100010001001104529e8aa4228003000100110010000f04529e8aa42280030001000f001700010008000b00080001000100010001000a000b000b000b0014000a000f000a000a000a000a000a000100080008000800010001000100010001000c000d000d0033456ec542cae46823800500010001000c000100010001003345413542cae4682380050001000e001300010001000100010001000d001d000d00010001000c0006684001723216c96c91cc4010258efc34800900010001000100010015000100000000012601472400000114200320200400440440004240000000447561433c934b1a203980150001000f000c00010001000100010001000c1540088c8c044c047fd9283380060001000d000c0001000c0001154008888c04cc007fd928338006000100010001000e000100010001000100010001066841723216c96c91cc4010258efc3480080001001a0001001a000c0001000c000c000100180077580b26c5cd5c3d63ee2d94f512473e1b6c44800a0001000c0001000b000d000b00138118a42280030001000e000d18d8a42280030001000d000c000b000d18d8a42280030001000b0011000100090001000100010001000f0019001800210001000f001100010001001b000f000100010001000f0001000f001900230019002b0001001b000f001f000f0021001b000f00010001000100010001000f002100180029000100180011001d0001001f000f000f00010001000f0001000f001d002b00210033001800130018000f00100029001f000f00010017002100170029001400190011001d000e001f0017000e00010009000900010009000100010009000100010001000100090009000a000100010001000100010001000100010012000d00010017000900010001000100010009001600010001000900010009000100090001000100010001000100090001000a00010009000f000100010001000100010001000d00010001000e00010009000100010009000100110001000b00080035000e000d000a0008000a0009000a000d000a00010001000100010001000e000a0001000a00010009000100010001000900120009000100010009000100090009000a000a000a0001000900090009000a00090009000900010001000100010001000c000a0018000a000100090001000900010009000e0009000100010009000100090009000a000a000a0001000900090009000a00090009000900010008000900090009000d0008000a000800090008000800080001000900010009000100010009000e000a0001000100090009000a00090001000c00010001000100010001000a000d000a000c0001000b0009000b00010009000c00220001000900010009000100090001000100010001000b00090009000a00010009000100010009000100090001000d000d000e000a000100010009000b00010009000f001600010008000800110008000d000a0008000c0009000a0008000a000100010001000100010001000a0001000a00010001000b00090001000900010009000100010009000100090009000a000a000a0001000900090009000a00090009000900010001000900010009000c000a000a000a00010009000b000900010009000e0009000100010009000100090009000a000a000a0001000900090009000a0009000900090001000800090009000900100008000b00080009000800080008000100010001000100010001000a000100010001000a000a00010001000d0001000100010001000100010001000a000b0001000b000a000a0001000a0001000a000a000a00010001000100010001000a000a0001000a00010001000a000f00010001000a000100010001000100010001000a000b000b000b0014000d000f000a0001000a000a000a0001000f000d0021000d000e000a000a000a000900090013000d000100070001000100010001001000110011088008c88c0cdd157fd928338006000100010010000100010001088008888c0cdd117fd928338006000100100019000100010001000100010011002f0011000100010010cfd41b9102e3aae5b5d3cb93016c41aeee184434f3398454800c000100010001000100123eee77e2531e664000000168db78c62bdca897fa38e5cf4bafda801449ec8893c26de5e8a785b2fbcb7bdb1306fd8fa922db24956042fd8ee877801e0001001300100001000100010001000100101540088c8c0cdd157fd928338006000100110010000100100001154008888c0cdd117fd9283380060001000100010010000100010001000100010001000cfd41bbf3aae5b5d3cb93016c41aeee184434f3398454800c0001002600010024001000010010001000010022000cfd41bbf3aae5b5d3cb93016c41aeee184434f3398454800c000100100001000f0013000f03fff80380020001001188cdd7fd90328003000100110010000f88cdd7fd903280030001000f0017000100070001000700090009000a00090001000100010001000800010008000d0009001100090008000100070008000900090009000800010001000100080001000800080009000e000800080001000700010001000100010009000100010001000800010008000100090001000900080001000c000c0001000c000c00010001000c000c0001000c000c000d000c000c000d0001000800010001000100080001000100010008000100080008000900010008000800010007000900010001000100090001000100010009000900090009000a00090009000a00010007000700080007000700080001000900090009000a00080001000a00010008000800080008000c0008000800090001000700090008000900090008000900010009000800010008000800090008000800080001000700090001000900010008000a000a000a0008000800080008000100080008000900010008000e00080001000a00080009001000090008000a00080008000900080008000800010008000b0009000b00010001000a0001000a0009000100090009000a0009000a0009000100010001000100010001000b0021000b00010009000b0009000a0009000a000d00010007000700080007000800070001000700070007000700070001000e000f000e0001000e0001000e00240001000e0013000f000e000f000e000100010001000e000e000e000e000e000e000e0001000e000e000f000e000e000e00010001000e000e000e000e000e000e000e00010001000e000e000f000e000e000e00010007000100010009000100090001000100010009000100090009000a00090009000a0001000700070008000e000d000d000d000d000e000e000e000d0001000d000d000e000d000d000d00010007000700010007000700070007000700080008000800070001000100090001000d000b000b000b000100090009000900010009000f000a0001000700070008000700070007000100060007000e0001000e0001000e00010001000e000e000e000e000e0001000e000e000f00010001000e0001000e0001000e000e000e00030143cfccc3036bfd9015800600010001000e000e000f000e000f000e0001000e000e000e000e000e0001000e000e000e000f000e000e000f000e000e000e0001000e000e000e000e000e000e000e000e000e0001000e000e000f000e000e000e0001000d000d000d000d000d000f000d000d000e000d000d000d000100070006000900010009000100090001000100090009000100090001000100090009000a000100010001000100010009000a0001000a000a000900090009000a0009000a00090001000900010009000100090001000100090009000900090009000a000a0009000a000100010001000100010009000a000a000a0009000900090009000a00090009000900010008000a000a000a0008000800080008000e0008000800090001000600060007000600060006000100050009000b000c0013000c0001000100010001000a000b000a008c0d54cffd900580040001000a000b000a000f00010009000a000c000e000c000a00010862eeb9b004800300010001000a000b000a000d000a000a000a000f000100090001000100010001000b000c8d54cffd90058004000100100016000a0001000a000c8d54cffd900580040001000a000b000a000f0001000e000e0014000e000e00100013000e000e0001000e000e000e000e000e000e0001000a0001000b0001000a000ddd55cfdd900580040001000d5d55cfdd9005800400010016000a0001000a000d000a000a000a000f00010009000b000100010001000b000100010001000b000b000b000b000b000b000b000b00010009000900090009000900090001000b000b000b000b000b000100010001000b000d000b000b000b000b000b000b0001000b000a000a000a00012c04000c82806ea67ab928338006000100010014000a0001000b00880d55cfdd9005800400010159c15b8ba43c8dfc06800500010159c15b8ba2d6ed400680050001000a000a0001000b000b000b000b000b03ffa808cf2eb2f4b9bf6474b44eaee4c53815a1c0629454800c00010010001a000b0001000b000b000e000f000b000b0001000f000a000d000a0013001600210014000100010001000a000d00130015000a00010001000a0001000b000a2c002e8c82806ea67ab928338006000100010016000a0001000a0001000a000a000a00010001001600010018000100192c002c0c82806ea67ab9283380060001001c00222c002c0caa806ea67ab92833800600010002276c04000040df88081cf88c2a004da0824a14b493882943dd30d9762055801000010001001600160016001c001600010001000100010001000a0017000f0015000a0001000a000a00010001000a000a0001000100010001000100142c002eccc2806ea67ab928338006000100010014001f000100021c034ab35be02165cc76dcda87d3d07e5d2066da316d0a4801127c123ee9c56875de8dac4884692d8466801600010014000100140014001400010009000c000b0001000b0006684001723216c96c91cdaceb458efc34800900010001dd6025f4c88c4570c7a8c1ca188836cf9d88bc44800b000100010001000100010001000100010001000100010001000c000b000c000b0001000100010001000b0001000b0015000b0017000d000b000100130013001400130001001f0001001500130001001300130013001d00150013000100090013000e000d000e000d0001000100010001000d0001000d0019000d001b000d000d0001000900010009000e000c000e000c0001000100010001000d0001000d008c0d54cffd900580040001000b0018000b000b00010009000b000c000c000c000b0001001b0001000b0001000b000b000e0016000b000b00010009000b000e0009000900010001000b0001000b013427bc0150e2916a750c7628438007000100170019000b0001000b000b000b000b000b000b0001000900090009000c0d54cffd9005800400010009000c0001000a000b000a000a000a0001001a0001000a0001000a000c000a000a000a000e0001000b000a000a000a00012ec4000c82806ea67ab928338006000100010014000a0001000c00d34fc98eb964de000680050001000a00d34fc98eb964de000680050001000e000a0001000a000a000a000a000a0017000f0015000a0001000a000a000c0016000a000a0001000a000a000a000a000a00160014001400110001000a000a000c0013000a000a0001000900150077581867caf349e588c1ca188836cf9d88bc44800a0001001e0015001702c02c0c82806ea67ab9283380060001001a00200018000100010001001a001c000100010001001b00170019001700170023001700170020000100170017001700170017001700010001000100010001001402c02eccc2806ea67ab92833800600010014001400160001001400140001001400140014000100090001000b0001000b0001000100010001000100010001000b0001000b000b00010001000100090009000c000c000c000c000c001a0016001600130001000c000c000c0015000c000c0001001200090009000100080001000100010001000a000a001f0001000a2a802c0cae806ea67ab9283380060001000a001a000a000a000a001e00010001000a0001000a00010001000a0001000a00010001000100010001000a000a00010001000100010001000a0017000f0015000a0001000a000a001b0022000a000a00010001000a0001000a0001000100010001000100010001000a000100010001000a0001000a0002cec6efab903280040001000f001300090002cec6efab9032800400010017001d00090013001b000900010d54cffd900580030001000a0001000a0001000a00010019000a000a0016000a0016000a000a000a001800010001000a0001000a00010001000a0001000a000100010001000a00010001000a0001000a000a000a000a000a0017000f0015000a000b000a000a00190017000a000a0001000a000a000a000a000a00010001000100010001000a000a00010001000a000a000100090002cec6efab903280040001001600130009001500090009001500120009000900010008000100010001000105b2016c801d31ac91cdaceb458efc3480080001000c000d00010019000c000c000c0005cba108ad2c4e7c434d9a23c173ab9025800900010005cba108ad2c4e7c43507323c173ab90258009000100016d364016c8334aa1d91e8b0d51ab902580090001000c00010001000100010001000c00408ec6efab90328004000100010015000c000c000c00408ac6efab90328004000100408ac6efab90328004000100408ac6efab903280040001000c000c00010001000100010001000cdb011c155bbb8ef39bb1e4b9c508c1e536956444800a00010001000c00170001000c1afcaf7d133f42d09acd276daf6fc8a17be1cc26800a000100010001000c00010001000100010001000100408ac6efab90328004000100170040088cee846ea67ab9283380060001001504529ea16c2280030001000c000f000c000d001400408ac6efab903280040001000c0001000d18ef6c2280030001cec6efab90328003000100290015000c000b000e000b8ac6efab9032800300018ac6efab90328003000189cddfed903280030001000d000100080009000800080008000b00010005000600050001 = some 0 := by
  decide +kernel

theorem step_proof :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro M _ hA hB hC hRun hUsed hForm hLoop hNe
  by_contra hNot
  have hG : GoodMachine M := ⟨hRun, hForm, hUsed, hLoop, hNe, fun hf => hNot (Or.inr hf)⟩
  obtain ⟨w, d, hz⟩ := hC
  fin_cases w <;> cases d
  · have hm := root_matches (M := M) (c0 := ⟨0, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_0L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_0R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_1L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_1R M hG hm rfl (root_hist hm)

end OMA.BB4C0A

theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.BB4C0A.step_proof
