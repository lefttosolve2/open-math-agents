import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1

/-!
FAR nonhalting for H1.R1.H3 residual tables (micro-batch of #7069).
Certificates and FAR checker adapted from @marcusbuffett PR #7320
(@pageman/#7069 split; checker lineage @ubuwaits/@hyprspacecoyote).
-/
-- Credit: @marcusbuffett, @pageman, @ubuwaits, @hyprspacecoyote

namespace OMA.BB4FarB1m3

open Turing Turing.BusyBeaver

abbrev q1 := Fin 2
abbrev q2 := Fin 4
abbrev q3 := Machine q1 q2

structure Move where
  state : q2
  write : q1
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

def Table.get (tb : Table) (q : q2) (a : q1) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_flip (tb : Table) (q : q2) (a : q1) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : q2
  ls : List q1
  head : q1
  rs : List q1
  deriving DecidableEq

def q4 : Position := ⟨0, [], 0, []⟩

def push (a : q1) (xs : List q1) : List q1 :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def q5 : List q1 → q1
  | [] => 0
  | x :: _ => x

theorem q6 (xs : List q1) : q5 xs = xs.headI := by
  cases xs <;> rfl

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, q5 c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, q5 c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem q7 (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem q8 (a : q1) (xs : List q1) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List q1))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg q1 q2 :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

def Move.command (m : Move) : Option (Option q2 × Stmt q1) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def q9 (M : q3) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem q10 {M : q3} {tb : Table} (hm : q9 M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, q8, q6]

theorem q11 (M : q3) (c : Cfg q1 q2) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- FAR (Finite Automata Reduction) certificate verifier
-- ============================================================

inductive CanStop (tb : Table) : Position → Prop
  | missing {c} : tb.get c.state c.head = none → CanStop tb c
  | move {c m} : tb.get c.state c.head = some m → CanStop tb (c.move m) → CanStop tb c

theorem q12 {tb : Table} {c : Position} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [Position.flip, Table.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get c.state c.head = some m.flip
      simp [Table.get_flip, h]
    · rwa [← q7]

theorem q13 {M : q3} {tb : Table}
    (hm : q9 M tb) (c : Position) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get c.state c.head with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [q11, q10 hm c m h, Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : q1) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List q1) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : q1) (xs : List q1) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List q1) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev q14 (cert : Certificate) := Option (q2 × Fin cert.dfa.size)

def q15 (cert : Certificate) : q14 cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edgeRow (cert : Certificate) (p : q14 cert) (a : q1) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * q15 cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def Certificate.edge (cert : Certificate) (p : q14 cert) (a : q1)
    (q : q14 cert) : Bool :=
  (cert.edgeRow p a).testBit (q15 cert q)

theorem q16 (cert : Certificate) (a : q1) (q : q14 cert) :
    cert.edge none a q = q.isNone := by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [q15]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [q15, hne]

def Certificate.onBlank (cert : Certificate) (p : q14 cert) : Bool :=
  cert.blankReach.testBit (q15 cert p)

def q17 (val : ℕ) : Certificate :=
  let extra := val / 2 % 16
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 32 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 32 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def q18 (cert : Certificate) : List (q14 cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem q19 {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem q20 {cert : Certificate} {p : q14 cert → Bool}
    (h : (q18 cert).all p = true) (a : q14 cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [q18]

def q21 (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (q18 cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (q18 cert).all fun q => !row.testBit (q15 cert q) || cert.onBlank q
      else true

def q22 (tb : Table) (cert : Certificate) (q : q2) (a : q1)
    (l : Fin cert.dfa.size) : Bool :=
  let p : q14 cert := some (q, l)
  let pRow := cert.edgeRow p a
  match tb.get q a with
  | none => pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow := cert.edgeRow (some (m.state, l')) a'
          (q18 cert).all fun s =>
            if sRow.testBit (q15 cert s) then
              let swRow := cert.edgeRow s m.write
              (q18 cert).all fun t => !swRow.testBit (q15 cert t) || pRow.testBit (q15 cert t)
            else true
        else true
    else pRow.testBit (q15 cert (some (m.state, cert.dfa.next m.write l)))

def q23 (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => q22 tb cert q a l

inductive Reads (cert : Certificate) : q14 cert → ListBlank q1 → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : Certificate} {p q : q14 cert} {a : q1} {xs : ListBlank q1}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : Certificate} {p : q14 cert} {xs : ListBlank q1} {a : q1}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, by simp [q16], .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem q24 {cert : Certificate} (hb : q21 cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [q21, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : q14 cert} {t : ListBlank q1} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := q20 hclosure p
      simp only [hp, if_true] at ht
      have hn := q20 ht q
      have he0 : (cert.edgeRow p 0).testBit (q15 cert q) = true := he
      simp [he0] at hn
      exact ih rfl hn
  exact fun hr => each hr rfl hstart

theorem q25 {tb : Table} {cert : Certificate} (hchk : q23 tb cert = true)
    {c : Position} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := q19 (q19 (q19 hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [q22, hh] at h
    exact Reads.push (show cert.edge (some (c.state, cert.dfa.read c.ls)) c.head none = true from h) (.done _)
  | @move c m hh _ ih =>
    have h := q19 (q19 (q19 hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [q22, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd, Certificate.edge] using h
      refine Reads.push hstep ?_
      simpa [Position.move, hd, TapeDFA.read_push, q6, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [Position.move, hd, q8, q6] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := q19 (q19 h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq : Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val = true := by
        simp [TapeDFA.read_pop]
      simp only [hbeq, if_true] at h'
      have h'' := q20 h' s
      have he' : (cert.edgeRow (some (m.state, cert.dfa.read c.ls.tail)) c.ls.headI).testBit (q15 cert s) = true := he
      simp only [he', if_true] at h''
      have h''' := q20 h'' t
      have hf' : (cert.edgeRow s m.write).testBit (q15 cert t) = true := hf
      simp [hf'] at h'''
      exact Reads.push h''' ht

def q26 (tb : Table) (val : ℕ) : Bool :=
  let C := q17 val
  q21 C && q23 (if C.mirror then tb.flip else tb) C

theorem q27 {tb : Table} {val : ℕ}
    (h : q26 tb val = true) : ¬ CanStop tb q4 := by
  intro hs
  unfold q26 at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply q24 hb
  have blank : (ListBlank.mk ([] : List q1)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [Position.flip, q4, TapeDFA.read, List.foldr_nil, blank] using
      (q25 hm (q12 hs))
  · simpa only [q4, TapeDFA.read, List.foldr_nil, blank] using (q25 hm hs)

def mv (z r s : ℕ) : Option Move :=
  if z / 17 ^ (2 * r + s) % 17 = 16 then none
  else some ⟨Fin.ofNat 4 (z / 17 ^ (2 * r + s) % 17 / 4),
    Fin.ofNat 2 (z / 17 ^ (2 * r + s) % 17 / 2), decide (z / 17 ^ (2 * r + s) % 17 % 2 = 0)⟩

def q28 (z : ℕ) : Table :=
  ⟨mv z 0 0, mv z 0 1, mv z 1 0, mv z 1 1, mv z 2 0, mv z 2 1, mv z 3 0, mv z 3 1⟩

def q29 (z : ℕ) : q3 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

theorem q30 (z : ℕ) (q : q2) (a : q1) : (q28 z).get q a = mv z q.val a.val := by
  fin_cases q <;> fin_cases a <;> rfl

theorem q31 (z : ℕ) : q9 (q29 z) (q28 z) := by
  intro q a m h
  rw [q30] at h
  unfold mv at h
  unfold q29 Move.command
  by_cases hk : z / 17 ^ (2 * q.val + a.val) % 17 = 16
  · simp [hk] at h
  · simp only [hk, if_false, Option.some.injEq] at h ⊢
    subst h
    simp

theorem nonhalt_of_cert (z v : ℕ) (h : q26 (q28 z) v = true) :
    ¬ (q29 z).IsHalting := by
  intro hh
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  exact q13 (q31 z) q4 (q27 h) (k + 1) hk

theorem cert0 : q26 (q28 1689441169) 266529538259592713261084123339689282262670312031212436093176308139508280139940854537552190859284420644 = true := by decide +kernel

theorem cert1 : q26 (q28 2446657396) 2108619710240942702854620989769378371493332699280136643416557431851649308117252986145175367680339652 = true := by decide +kernel

theorem cert2 : q26 (q28 2452336858) 2108619710240942702854620989772628414078086633454879002907031792481733166579700258732935756126432964 = true := by decide +kernel

theorem cert3 : q26 (q28 2460855813) 25690556491317449418341342858051310647612278178 = true := by decide +kernel

end OMA.BB4FarB1m3

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact OMA.BB4FarB1m3.nonhalt_of_cert _ _ OMA.BB4FarB1m3.cert0
  · exact OMA.BB4FarB1m3.nonhalt_of_cert _ _ OMA.BB4FarB1m3.cert1
  · exact OMA.BB4FarB1m3.nonhalt_of_cert _ _ OMA.BB4FarB1m3.cert2
  · exact OMA.BB4FarB1m3.nonhalt_of_cert _ _ OMA.BB4FarB1m3.cert3

