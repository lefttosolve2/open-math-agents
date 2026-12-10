import OMAReductions.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1

-- Credit: @vincentkoc
/-!
Select the longer of two feasible routings produced by polynomial-time TM2 machines.
A bounded-head scanner verifies candidate feasibility directly on the given binary
encoding. Composition and pairing run both candidate generators on the same input.
Invalid candidates are replaced by the empty routing before their lengths are compared.

The public reduction is by @jsk1004ha. The composition construction is adapted from
Joshua Tan and the paired simulation from PiPyPi. Their sources are identified below.
-/

namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

def arc (I : RoutingInput) (a b : ℕ) : Bool :=
  if ha : a < I.order then
    if hb : b < I.order then I.adjacency ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

theorem arc_iff (I : RoutingInput) (a b : ℕ) : arc I a b = true ↔
    ∃ u v : Fin I.order, u.val = a ∧ v.val = b ∧ I.graph.Adj u v := by
  constructor
  · intro h
    unfold arc at h
    split at h <;> try contradiction
    rename_i ha
    split at h <;> try contradiction
    rename_i hb
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, rfl, rfl, h⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    change I.adjacency u v = true at h
    simpa [arc, u.isLt, v.isLt] using h

def validPath (I : RoutingInput) (p : List ℕ) : Bool :=
  decide p.Nodup && (p.zip p.tail).all (fun e => arc I e.1 e.2) &&
    I.demands.any (fun d => decide (p.head? = some d.1.val ∧ p.getLast? = some d.2.val))

theorem validPath_iff (I : RoutingInput) (p : List ℕ) :
    validPath I p = true ↔ RoutesDemand I p := by
  simp only [validPath, RoutesDemand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, arc_iff, and_assoc]
  constructor
  · rintro ⟨hn, he, hd⟩
    exact ⟨hn, fun a b h => he (a,b) h, hd⟩
  · rintro ⟨hn, he, hd⟩
    exact ⟨hn, fun ⟨a,b⟩ h => he a b h, hd⟩

def separate (p q : List ℕ) : Bool :=
  (p.zip p.tail).all (fun e => decide (e ∉ q.zip q.tail ∧ e.swap ∉ q.zip q.tail))

theorem separate_iff (p q : List ℕ) :
    separate p q = true ↔ Disjoint (pathEdges p) (pathEdges q) := by
  rw [Set.disjoint_left]
  simp only [separate, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h e hp hq
    change e ∈ p.zip p.tail ∨ e.swap ∈ p.zip p.tail at hp
    change e ∈ q.zip q.tail ∨ e.swap ∈ q.zip q.tail at hq
    rcases hp with h1 | h1
    · exact hq.elim (h e h1).1 (h e h1).2
    · exact hq.elim (by simpa using (h e.swap h1).2) (h e.swap h1).1
  · intro h e he
    exact ⟨fun hq => h (Or.inl he) (Or.inl hq), fun hq => h (Or.inl he) (Or.inr hq)⟩

def valid (I : RoutingInput) : List (List ℕ) → Bool
  | [] => true
  | p :: ps => validPath I p && ps.all (separate p) && valid I ps

theorem valid_iff (I : RoutingInput) (ps : List (List ℕ)) :
    valid I ps = true ↔ Feasible I ps := by
  induction ps with
  | nil => simp [valid, Feasible]
  | cons p ps ih =>
    simp only [valid, Bool.and_eq_true, validPath_iff, List.all_eq_true, separate_iff, ih,
      Feasible, List.forall_mem_cons, List.pairwise_cons]
    tauto

def clean (I : RoutingInput) (ps : List (List ℕ)) := if valid I ps then ps else []

theorem clean_spec (I : RoutingInput) (ps : List (List ℕ)) :
    Feasible I (clean I ps) ∧ (Feasible I ps → clean I ps = ps) := by
  by_cases h : valid I ps = true
  · simp [clean, h, (valid_iff I ps).mp h]
  · have h' := mt (valid_iff I ps).mpr h
    constructor
    · simp [clean, h, Feasible]
    · exact fun hf => (h' hf).elim

def pick (I : RoutingInput) (a b : List (List ℕ)) : List (List ℕ) :=
  let x := clean I a
  let y := clean I b
  if x.length ≤ y.length then y else x

theorem pick_spec (I : RoutingInput) (a b : List (List ℕ)) :
    Feasible I (pick I a b) ∧ (Feasible I a → a.length ≤ (pick I a b).length) ∧
    (Feasible I b → b.length ≤ (pick I a b).length) := by
  obtain ⟨hx,ha⟩ := clean_spec I a
  obtain ⟨hy,hb⟩ := clean_spec I b
  unfold pick
  dsimp only
  split
  · rename_i h
    exact ⟨hy, fun h' => ha h' ▸ h, fun h' => by rw [hb h']⟩
  · rename_i h
    exact ⟨hx, fun h' => by rw [ha h'], fun h' => hb h' ▸ (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'
abbrev A := Computability.Γ'

inductive Stack | input | left | right | revKey | key | output
  deriving DecidableEq
instance : Fintype Stack := ⟨{.input, .left, .right, .revKey, .key, .output}, by
  intro k; cases k <;> simp⟩
inductive Label
  | leftHead | leftBody | reverseKey | compareHead (preferRight : Bool)
  | finishKey (preferRight : Bool) | rightBody (preferRight : Bool)
  | discard (preferRight : Bool) | emit (preferRight : Bool)
  deriving DecidableEq, Fintype

abbrev Reg := Option A × Option A
abbrev Instr := TM2.Stmt (fun _ : Stack => A) Label Reg

def next (q : Label) : Instr := .load (fun _ => (none, none)) (.goto (fun _ => q))
def stop : Instr := .load (fun _ => (none, none)) .halt
def popFirst (k : Stack) (rest : Instr) : Instr := .pop k (fun r b => (b,r.2)) rest
def popSecond (k : Stack) (rest : Instr) : Instr := .pop k (fun r b => (r.1,b)) rest
def pushFirst (k : Stack) (rest : Instr) : Instr := .push k (fun r => r.1.getD blank) rest
def bitValue : Option A → Bool
  | some (bit b) => b
  | _ => false

def vote (old a b : Bool) : Bool := if a = b then old else b

def program : Label → Instr
  | .leftHead => popFirst .input (.branch (fun r => r.1 == some comma)
      (pushFirst .left (next .leftBody)) (pushFirst .left (pushFirst .revKey (next .leftHead))))
  | .leftBody => popFirst .input (.branch (fun r => r.1 == some bra)
      (next .reverseKey) (pushFirst .left (next .leftBody)))
  | .reverseKey => popFirst .revKey (.branch (fun r => r.1.isSome)
      (pushFirst .key (next .reverseKey)) (next (.compareHead true)))
  | .compareHead old => popFirst .input (pushFirst .right (.branch (fun r => r.1 == some comma)
      (next (.finishKey old)) (popSecond .key (.branch
        (fun r => vote old (bitValue r.2) (bitValue r.1))
        (next (.compareHead true)) (next (.compareHead false))))))
  | .finishKey old => popFirst .key (.branch (fun r => r.1.isSome)
      (.branch (fun r => bitValue r.1) (next (.finishKey false)) (next (.finishKey old)))
      (next (.rightBody old)))
  | .rightBody side => popFirst .input (.branch (fun r => r.1.isSome)
      (pushFirst .right (next (.rightBody side))) (next (.discard side)))
  | .discard side => popFirst (if side then .left else .right) (.branch (fun r => r.1.isSome)
      (next (.discard side)) (next (.emit side)))
  | .emit side => popFirst (if side then .right else .left) (.branch (fun r => r.1.isSome)
      (pushFirst .output (next (.emit side))) stop)

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => A
  Λ := Label
  main := .leftHead
  σ := Reg
  initialState := (none, none)
  m := program

structure Tape where
  input : List A
  left : List A
  right : List A
  revKey : List A
  key : List A
  output : List A
  deriving DecidableEq

def Tape.get (s : Tape) : Stack → List A
  | .input => s.input
  | .left => s.left
  | .right => s.right
  | .revKey => s.revKey
  | .key => s.key
  | .output => s.output

def cfg (q : Option Label) (s : Tape) : machine.Cfg := ⟨q, (none,none), s.get⟩

def emptyTape : Tape := ⟨[],[],[],[],[],[]⟩

def bitVal : List Bool → ℕ
  | [] => 0
  | b :: s => b.toNat + 2 * bitVal s

def prefer (old : Bool) (x y : ℕ) : Bool := if x = y then old else decide (x < y)

theorem prefer_cons (old a b : Bool) (x y : ℕ) :
    prefer (vote old a b) x y = prefer old (a.toNat + 2*x) (b.toNat + 2*y) := by
  by_cases he : x = y
  · subst y; cases a <;> cases b <;> simp [prefer, vote]
  · by_cases hl : x < y
    · have h : a.toNat + 2*x < b.toNat + 2*y := by cases a <;> cases b <;> simp <;> omega
      simp [prefer, he, hl, h, h.ne]
    · have h : b.toNat + 2*y < a.toNat + 2*x := by cases a <;> cases b <;> simp <;> omega
      simp [prefer, he, hl, h.ne', not_lt.mpr h.le]

theorem bitVal_pos (p : PosNum) : bitVal (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [Computability.encodePosNum, bitVal, ih]; omega
  | bit1 p ih => simp [Computability.encodePosNum, bitVal, ih]; omega

theorem bitVal_nat (n : ℕ) : bitVal (Computability.encodeNat n) = n := by
  have h (v : Num) : bitVal (Computability.encodeNum v) = (v : ℕ) := by
    cases v with
    | zero => rfl
    | pos p => exact bitVal_pos p
  simpa [Computability.encodeNat] using h (n : Num)

end RoutingCountMachine

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'

def Tape.set (s : Tape) (k : Stack) (xs : List A) : Tape :=
  match k with
  | .input => { s with input := xs }
  | .left => { s with left := xs }
  | .right => { s with right := xs }
  | .key => { s with key := xs }
  | .revKey => { s with revKey := xs }
  | .output => { s with output := xs }

theorem set_get (s : Tape) (k : Stack) (xs : List A) :
    (s.set k xs).get = Function.update s.get k xs := by
  funext j
  cases k <;> cases j <;> rfl

abbrev Result := Option Label × Reg × Tape

def eval : Instr → Reg → Tape → Result
  | .push k f p, r, s => eval p r (s.set k (f r :: s.get k))
  | .pop k f p, r, s => eval p (f r (s.get k).head?) (s.set k (s.get k).tail)
  | .peek k f p, r, s => eval p (f r (s.get k).head?) s
  | .load f p, r, s => eval p (f r) s
  | .branch f p t, r, s => if f r then eval p r s else eval t r s
  | .goto f, r, s => (some (f r),r,s)
  | .halt, r, s => (none,r,s)

def compileResult (res : Result) : machine.Cfg := ⟨res.1, res.2.1, res.2.2.get⟩

theorem eval_correct (p : Instr) (r : Reg) (s : Tape) :
    TM2.stepAux p r s.get = compileResult (eval p r s) := by
  induction p generalizing r s with
  | push k f p ih => simpa only [eval,TM2.stepAux, set_get] using ih r (s.set k (f r :: s.get k))
  | pop k f p ih => simpa only [eval,TM2.stepAux, set_get] using ih (f r (s.get k).head?) (s.set k (s.get k).tail)
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q ih ih' => cases h : f r <;> simp [eval, TM2.stepAux, h, ih, ih'] <;> rfl
  | goto => rfl
  | halt => rfl

def nextState (q : Label) (s : Tape) := eval (program q) (none,none) s

theorem one_step (q : Label) (s : Tape) :
    machine.step (cfg (some q) s) = some (compileResult (nextState q s)) := by
  exact congrArg some (eval_correct (program q) (none,none) s)

def Runs (n : ℕ) (a b : machine.Cfg) : Prop := (flip Option.bind machine.step)^[n] (some a) = some b

theorem runs_refl (a : machine.Cfg) : Runs 0 a a := rfl

theorem runs_step {q : Label} {s t : Tape} {q' : Option Label}
    (h : nextState q s = (q',(none,none),t)) : Runs 1 (cfg (some q) s) (cfg q' t) := by
  change machine.step (cfg (some q) s) = some (cfg q' t)
  rw [one_step,h]
  rfl

theorem runs_trans {i j : ℕ} {a b c : machine.Cfg} (hi : Runs i a b) (hj : Runs j b c) :
    Runs (i+j) a c := by
  unfold Runs at *
  rwa [Nat.add_comm, Function.iterate_add_apply, hi]

end RoutingCountMachine

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'
theorem step_then {q q' : Label} {s t : Tape} {n : ℕ} {c : machine.Cfg}
    (one : nextState q s = (some q', (none,none), t))
    (rest : Runs n (cfg (some q') t) c) : Runs (n+1) (cfg (some q) s) c := by
  simpa [Nat.add_comm] using runs_trans (runs_step one) rest

theorem leftHead_run (bs : List Bool) (rest : List A) (s : Tape) :
    Runs (bs.length+1)
      (cfg (some .leftHead) {s with input := bs.map bit ++ comma :: rest})
      (cfg (some .leftBody) {s with input := rest, left := comma :: ((bs.map bit).reverse ++ s.left), revKey := (bs.map bit).reverse ++ s.revKey}) := by
  induction bs generalizing s with
  | nil => exact runs_step rfl
  | cons b bs ih =>
    apply step_then (q' := .leftHead)
      (t := {s with input := bs.map bit ++ comma :: rest, left := bit b :: s.left, revKey := bit b :: s.revKey})
    · rfl
    · simpa [List.append_assoc] using ih {s with left := bit b :: s.left, revKey := bit b :: s.revKey}

theorem leftBody_run (xs rest : List A) (free : bra ∉ xs) (s : Tape) :
    Runs (xs.length+1) (cfg (some .leftBody) {s with input := xs ++ bra :: rest})
      (cfg (some .reverseKey) {s with input := rest, left := xs.reverse ++ s.left}) := by
  induction xs generalizing s with
  | nil => exact runs_step rfl
  | cons x xs ih =>
    have hx : x ≠ bra := by rintro rfl; simp at free
    apply step_then (q' := .leftBody)
      (t := {s with input := xs ++ bra :: rest, left := x :: s.left})
    · cases x <;> first | rfl | contradiction
    · simpa [List.append_assoc] using ih (fun h => free (by simp [h])) {s with left := x :: s.left}

theorem reverseKey_run (xs : List A) (s : Tape) :
    Runs (xs.length+1) (cfg (some .reverseKey) {s with revKey := xs})
      (cfg (some (.compareHead true)) {s with revKey := [], key := xs.reverse ++ s.key}) := by
  induction xs generalizing s with
  | nil => exact runs_step rfl
  | cons x xs ih =>
    apply step_then (q' := .reverseKey) (t := {s with revKey := xs, key := x :: s.key})
    · rfl
    · simpa [List.append_assoc] using ih {s with key := x :: s.key}

end RoutingCountMachine

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'

theorem finishKey_run (as : List Bool) (old : Bool) (s : Tape) :
    Runs (as.length+1) (cfg (some (.finishKey old)) {s with key := as.map bit})
      (cfg (some (.rightBody (prefer old (bitVal as) 0))) {s with key := []}) := by
  induction as generalizing old s with
  | nil =>
    simp only [bitVal, prefer, if_true]
    exact runs_step rfl
  | cons a as ih =>
    apply step_then (q' := .finishKey (vote old a false)) (t := {s with key := as.map bit})
    · cases old <;> cases a <;> rfl
    · have h := prefer_cons old a false (bitVal as) 0
      simpa [bitVal] using (h ▸ ih (vote old a false) s)

theorem compare_run (as bs : List Bool) (old : Bool) (rest : List A) (s : Tape) :
    Runs (max as.length bs.length + 2)
      (cfg (some (.compareHead old)) {s with input := bs.map bit ++ comma :: rest, key := as.map bit})
      (cfg (some (.rightBody (prefer old (bitVal as) (bitVal bs)))) {s with input := rest, key := [], right := comma :: ((bs.map bit).reverse ++ s.right)}) := by
  induction bs generalizing as old s with
  | nil =>
    simp only [List.length_nil, Nat.max_zero]
    apply step_then (q' := .finishKey old) (t := {s with input := rest, key := as.map bit, right := comma :: s.right})
    · rfl
    · simpa [bitVal] using finishKey_run as old {s with input := rest, right := comma :: s.right}
  | cons b bs ih =>
    cases as with
    | nil =>
      simp only [List.length_nil, Nat.zero_max, List.length_cons]
      apply step_then (q' := .compareHead (vote old false b))
        (t := {s with input := bs.map bit ++ comma :: rest, key := [], right := bit b :: s.right})
      · cases old <;> cases b <;> rfl
      · have he := prefer_cons old false b 0 (bitVal bs)
        simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
        have h := ih [] (vote old false b) {s with right := bit b :: s.right}
        simpa [bitVal, he, List.append_assoc] using h
    | cons a as =>
      simp only [List.length_cons, max_add_add_right]
      apply step_then (q' := .compareHead (vote old a b))
        (t := {s with input := bs.map bit ++ comma :: rest, key := as.map bit, right := bit b :: s.right})
      · cases old <;> cases a <;> cases b <;> rfl
      · have h := ih as (vote old a b) {s with right := bit b :: s.right}
        simpa [bitVal, prefer_cons, List.append_assoc] using h

end RoutingCountMachine

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'

theorem rightBody_run (xs : List A) (side : Bool) (s : Tape) :
    Runs (xs.length+1) (cfg (some (.rightBody side)) {s with input := xs})
      (cfg (some (.discard side)) {s with input := [], right := xs.reverse ++ s.right}) := by
  induction xs generalizing s with
  | nil => exact runs_step rfl
  | cons x xs ih =>
    apply step_then (q' := .rightBody side) (t := {s with input := xs, right := x :: s.right})
    · rfl
    · simpa [List.append_assoc] using ih {s with right := x :: s.right}

def losing (b : Bool) : Stack := if b then .left else .right
def winning (b : Bool) : Stack := if b then .right else .left

theorem discard_run (xs : List A) (side : Bool) (s : Tape) :
    Runs (xs.length+1) (cfg (some (.discard side)) (s.set (losing side) xs))
      (cfg (some (.emit side)) (s.set (losing side) [])) := by
  induction xs with
  | nil => apply runs_step; cases side <;> rfl
  | cons x xs ih =>
    apply step_then (t := s.set (losing side) xs) _ ih
    cases side <;> rfl

theorem emit_run (xs : List A) (side : Bool) (s : Tape) :
    Runs (xs.length+1) (cfg (some (.emit side)) (s.set (winning side) xs))
      (cfg none (({s with output := xs.reverse ++ s.output}).set (winning side) [])) := by
  induction xs generalizing s with
  | nil => apply runs_step; cases side <;> rfl
  | cons x xs ih =>
    apply step_then (q' := .emit side) (t := ({s with output := x :: s.output}).set (winning side) xs)
    · cases side <;> rfl
    · simpa [List.append_assoc] using ih {s with output := x :: s.output}

end RoutingCountMachine

namespace RoutingCountMachine
open Turing Computability
open Computability.Γ'

def word (bs : List Bool) (body : List A) : List A := bs.map bit ++ comma :: body

theorem length_word (bs : List Bool) (body : List A) :
    (word bs body).length = bs.length + body.length + 1 := by simp [word]; omega

theorem finish_buffers (s : Bool) (l r : List A) :
    Runs (l.length + r.length + 2)
      (cfg (some (.discard s)) {emptyTape with left := l, right := r})
      (cfg none {emptyTape with output := (if s then r else l).reverse}) := by
  cases s with
  | false =>
    have h := runs_trans (discard_run r false {emptyTape with left := l})
      (emit_run l false emptyTape)
    convert h using 1 <;> simp [losing, winning, Tape.set, emptyTape, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  | true =>
    have h := runs_trans (discard_run l true {emptyTape with right := r})
      (emit_run r true emptyTape)
    convert h using 1 <;> simp [losing, winning, Tape.set, emptyTape, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def steps (a b : List Bool) (l r : List A) : ℕ :=
  (a.length+1)+(l.length+1)+(a.length+1)+(max a.length b.length+2)+(r.length+1)+
    ((word a l).length+(word b r).length+2)

theorem full_run (a b : List Bool) (l r : List A) (free : bra ∉ l) :
    Runs (steps a b l r)
      (cfg (some .leftHead) {emptyTape with input := word a l ++ bra :: word b r})
      (cfg none {emptyTape with output := if prefer true (bitVal a) (bitVal b) then word b r else word a l}) := by
  let s := prefer true (bitVal a) (bitVal b)
  let x := (word a l).reverse
  let y := (word b r).reverse
  let leftKey := (a.map bit).reverse
  let h0 := leftHead_run a (l ++ bra :: word b r) emptyTape
  have h1 := leftBody_run l (word b r) free {emptyTape with left := comma :: leftKey, revKey := leftKey}
  have h2 := reverseKey_run leftKey {emptyTape with input := word b r, left := x}
  have h3 := compare_run a b true r {emptyTape with left := x}
  have h4 := rightBody_run r s {emptyTape with left := x, right := comma :: (b.map bit).reverse}
  have h5 := finish_buffers s x y
  dsimp only [leftKey, x, y, s, word] at h0 h1 h2 h3 h4 h5 ⊢
  simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
    List.nil_append, List.append_assoc, List.cons_append,
    List.append_nil, List.length_reverse, emptyTape] at h0 h1 h2 h3 h4 h5 ⊢
  have ht := runs_trans (runs_trans (runs_trans (runs_trans (runs_trans h0 h1) h2) h3) h4) h5
  unfold steps word
  by_cases hside : prefer true (bitVal a) (bitVal b) = true <;>
    simpa [hside, List.reverse_append, List.append_assoc, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using ht

theorem time_bound (a b : List Bool) (l r : List A) :
    steps a b l r ≤ 4*(word a l ++ bra :: word b r).length := by
  simp only [steps, List.length_append, List.length_cons, length_word]
  omega

theorem initial_eq (w : List A) :
    initList machine w = cfg (some .leftHead) {emptyTape with input := w} := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (w : List A) :
    haltList machine w = cfg none {emptyTape with output := w} := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

end RoutingCountMachine

namespace RoutingCountMachine
open Turing
open Computability.Γ'
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

abbrev Paths := List (List ℕ)
def body (ps : Paths) : List A := ps.flatMap (fun p => encodeNat p.length ++ p.flatMap encodeNat)

theorem body_free (ps : Paths) : bra ∉ body ps := by
  simp [body, encodeNat]

theorem encode_word (ps : Paths) :
    encodePaths ps = word (Computability.encodeNat ps.length) (body ps) := by
  simp [encodePaths, encodeNat, word, body, List.append_assoc]

def joint (z : Paths × Paths) := encodePaths z.1 ++ bra :: encodePaths z.2
def longest (z : Paths × Paths) := if z.1.length ≤ z.2.length then z.2 else z.1
def ticks (a b : Paths) := steps (Computability.encodeNat a.length)
  (Computability.encodeNat b.length) (body a) (body b)

theorem length_prefer (a b : ℕ) : prefer true a b = decide (a ≤ b) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [prefer, h.ne, h, h.le]
  · simp [prefer, h]
  · simp [prefer, h.ne', Nat.not_lt.mpr h.le, Nat.not_le.mpr h]

theorem routing_run (a b : Paths) :
    Runs (ticks a b) (initList machine (joint (a,b))) (haltList machine (encodePaths (longest (a,b)))) := by
  rw [initial_eq, halt_eq]
  have h := full_run (Computability.encodeNat a.length) (Computability.encodeNat b.length)
    (body a) (body b) (body_free a)
  rw [bitVal_nat, bitVal_nat, length_prefer] at h
  unfold joint longest ticks
  dsimp only
  split <;> rename_i hl <;> simpa [hl, encode_word] using h

theorem routing_ticks (a b : Paths) : ticks a b ≤ 4 * (joint (a,b)).length := by
  simpa [ticks, joint, encode_word] using time_bound (Computability.encodeNat a.length)
    (Computability.encodeNat b.length) (body a) (body b)

noncomputable def longestMachine : TM2ComputableInPolyTime joint encodePaths longest where
  tm := machine
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl A
  time := Polynomial.C 4 * Polynomial.X
  outputsFun := by
    rintro ⟨a,b⟩
    refine { steps := ticks a b, evals_in_steps := ?_, steps_le_m := ?_ }
    · exact (congrArg₂ (fun (x y : List A) => Runs (ticks a b) (initList machine x) (haltList machine y))
        (List.map_id (joint (a,b))) (List.map_id (encodePaths (longest (a,b))))).mpr (routing_run a b)
    · simpa using routing_ticks a b

end RoutingCountMachine

/-
SPDX-License-Identifier: Apache-2.0
Composition proof by Joshua Tan. Adapted from Comp.lean at
https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean
The host port uses Mathlib directly, adjusts dependent rewrites for Lean 4.33.1,
and omits the independent Millennium statement adapter.
-/

/-!
# Composition of polynomial-time two-stack Turing machines

The machine runs the first program, transfers its output to the second input stack
using two reversals, and runs the second program.
-/

namespace PvsNP.Comp

open Turing StateTransition Function

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin
local instance (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

variable (M₁ M₂ : FinTM2)

/-- Stack indices of the composite machine: `M₁`'s stacks, `M₂`'s stacks, one scratch stack. -/
abbrev CK := M₁.K ⊕ M₂.K ⊕ Unit

/-- `M₂`'s input alphabet, used for the scratch stack and for symbols held in the control. -/
abbrev X := M₂.Γ M₂.k₀

/-- Stack alphabets of the composite machine. -/
abbrev CΓ : CK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => X M₂

/-- Labels: `M₁`'s, `M₂`'s, and the two copy loops (`none` = pop, `some x` = push `x`). -/
abbrev CΛ := M₁.Λ ⊕ M₂.Λ ⊕ (Option (X M₂) ⊕ Option (X M₂))

/-- States: `M₁`'s state, `M₂`'s state, and the symbol just popped by a copy loop. -/
abbrev Cσ := M₁.σ × M₂.σ × Option (X M₂)

/-- Label: pop from `M₁`'s output stack. -/
abbrev pop1 : CΛ M₁ M₂ := .inr (.inr (.inl none))
/-- Label: push `x` on the scratch stack. -/
abbrev push1 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inl (some x)))
/-- Label: pop from the scratch stack. -/
abbrev pop2 : CΛ M₁ M₂ := .inr (.inr (.inr none))
/-- Label: push `x` on `M₂`'s input stack. -/
abbrev push2 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inr (some x)))

/-- The scratch stack index. -/
abbrev tmp : CK M₁ M₂ := .inr (.inr ())

/-- Lift a statement of `M₁`; halting jumps to the first copy loop instead. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => pop1 M₁ M₂)

/-- Lift a statement of `M₂`; halting halts. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (φ : M₁.Γ M₁.k₁ → X M₂)

/-- The composite program. `φ` translates `M₁`'s output symbols into `M₂`'s input symbols. -/
def prog : CΛ M₁ M₂ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr (.inl none)) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map φ))
        (.goto fun s => match s.2.2 with
          | some x => push1 M₁ M₂ x
          | none => pop2 M₁ M₂)
  | .inr (.inr (.inl (some x))) =>
      .push (tmp M₁ M₂) (fun _ => x) (.goto fun _ => pop1 M₁ M₂)
  | .inr (.inr (.inr none)) =>
      .pop (tmp M₁ M₂) (fun s o => (s.1, s.2.1, o))
        (.goto fun s => match s.2.2 with
          | some x => push2 M₁ M₂ x
          | none => .inr (.inl M₂.main))
  | .inr (.inr (.inr (some x))) =>
      .push (.inr (.inl M₂.k₀)) (fun _ => x) (.goto fun _ => pop2 M₁ M₂)

/-- The composite machine. -/
noncomputable def compTM : FinTM2 where
  K := CK M₁ M₂
  k₀ := .inl M₁.k₀
  k₁ := .inr (.inl M₂.k₁)
  Γ := CΓ M₁ M₂
  Λ := CΛ M₁ M₂
  main := .inl M₁.main
  σ := Cσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ φ

/-! ### Stacks of the composite machine -/

/-- Assemble composite stacks from `M₁`'s stacks, `M₂`'s stacks and the scratch stack. -/
def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    ∀ k : CK M₁ M₂, List (CΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

variable {M₁ M₂}

theorem update_mkStk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inl k) x = mkStk M₁ M₂ (update S₁ k x) S₂ t := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inr (.inl k)) x = mkStk M₁ M₂ S₁ (update S₂ k x) t := by
  funext k'
  rcases k' with k' | k' | u
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_tmp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (x : List (X M₂)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (tmp M₁ M₂) x = mkStk M₁ M₂ S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/-! ### Simulating one statement of `M₁` or `M₂` -/

/-- Composite label of a (possibly halted) `M₁` label: halting becomes the first copy loop. -/
def lab₁ : Option M₁.Λ → CΛ M₁ M₂
  | some l => .inl l
  | none => pop1 M₁ M₂

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option (X M₂)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨some (lab₁ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ t⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₁, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => .inr (.inl l)), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk t⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | peek k f q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | load a q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₂, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

/-! ### Phase embeddings and one-step simulation -/

/-- Composite configuration while running `M₁` (all other stacks empty). -/
def emb₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨some (lab₁ c.l), (c.var, M₂.initialState, none), mkStk M₁ M₂ c.stk (fun _ => []) []⟩

/-- Composite configuration while running `M₂` (all other stacks empty). -/
def emb₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk []⟩

theorem step_emb₁ {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ} (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₁ c) = some (emb₁ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]
    rfl

theorem step_emb₂ {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ} (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₂ c) = some (emb₂ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₂, Option.map_some, TM2.step, prog]
    rw [stepAux_lift₂]

/-! ### Iterating the step function -/

theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

theorem iter_step {σ : Type} {f : σ → Option σ} {c c' : σ} (h : f c = some c') (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

/-- A step-respecting embedding transports runs. Halted configurations are absorbing, so every
intermediate configuration of a run that ends in `some d` is live. -/
theorem iter_sim {α β : Type} {f : α → Option α} {g : β → Option β} (e : α → β)
    (H : ∀ c c', f c = some c' → g (e c) = some (e c')) :
    ∀ (n : ℕ) (c d : α), (flip bind f)^[n] (some c) = some d →
      (flip bind g)^[n] (some (e c)) = some (e d) := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h ⊢
      rw [h]
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind f)^[n] (f c) = some d at h
      cases hc : f c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          rw [iter_step (H c c' hc)]
          exact ih c' d h

/-! ### The copy loops -/

section copy

variable (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k))
  (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))

theorem step_pop1_cons (y : M₁.Γ M₁.k₁) (ys : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = y :: ys) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (push1 M₁ M₂ (φ y)), (v₁, v₂, some (φ y)),
        mkStk M₁ M₂ (update S₁ M₁.k₁ ys) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_pop1_nil (hy : S₁ M₁.k₁ = []) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none), mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_push1 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push1 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop1 M₁ M₂), s, mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_cons (x : X M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ =
      some ⟨some (push2 M₁ M₂ x), (v₁, v₂, some x), mkStk M₁ M₂ S₁ S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_nil :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ []⟩ =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ S₁ S₂ []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_push2 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push2 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), s, mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (x :: S₂ M₂.k₀)) t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inr]

end copy

/-- First copy loop: move `M₁`'s output onto the scratch stack (reversing it). -/
theorem copy₁ (ys : List (M₁.Γ M₁.k₁)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (hy : S₁ M₁.k₁ = ys) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * ys.length + 1]
        (some ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none),
        mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ ((ys.map φ).reverse ++ t)⟩ := by
  induction ys generalizing o S₁ t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop1_nil φ v₁ v₂ o S₁ S₂ t hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by simp; ring,
        iter_step (step_pop1_cons φ v₁ v₂ o S₁ S₂ t y ys hy), iter_step (step_push1 φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-- Second copy loop: move the scratch stack onto `M₂`'s input stack (reversing it back). -/
theorem copy₂ (t : List (X M₂)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * t.length + 1]
        (some ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none),
        mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (t.reverse ++ S₂ M₂.k₀)) []⟩ := by
  induction t generalizing o S₂ with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop2_nil φ v₁ v₂ o S₁ S₂)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by simp; ring,
        iter_step (step_pop2_cons φ v₁ v₂ o S₁ S₂ t x), iter_step (step_push2 φ _ _ _ _ _), ih]
      simp [update_idem]

/-! ### Output length is bounded by input length plus pushes -/

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of `push` nodes in a statement tree: an upper bound on pushes per step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- Per-step push budget of a machine. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind M.step)^[n] (M.step c) = some d at h
      cases hc : M.step c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          have h₁ := ih c' d h
          have h₂ := length_step M k hc
          rw [Nat.mul_succ]
          omega

/-! ### Monotonicity of `Polynomial ℕ` evaluation -/

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-! ### Initial and halting configurations -/

theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem update_haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    update (haltList M l).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

theorem update_nil_eq_initList (M : FinTM2) (l : List (M.Γ M.k₀)) :
    update (fun _ => []) M.k₀ l = (initList M l).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem initList_compTM (l : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ φ) l = emb₁ (initList M₁ l) := by
  simp only [initList, emb₁, lab₁]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M₁.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

theorem haltList_compTM (l : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ φ) l = emb₂ (haltList M₂ l) := by
  simp only [haltList, emb₂, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M₂.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

/-! ### The composition theorem -/

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- Symbol translation from `M₁`'s output alphabet to `M₂`'s input alphabet. -/
def glue (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    h₁.tm.Γ h₁.tm.k₁ → X h₂.tm :=
  fun y => h₂.inputAlphabet.symm (h₁.outputAlphabet y)

/-- `n + c·p₁(n)`: a bound on the length of the intermediate string. -/
noncomputable def midPoly (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (pushBound h₁.tm) * h₁.time

/-- Time bound of the composite machine: `p₁ + 4·(X + c·p₁) + 2 + p₂ ∘ (X + c·p₁)`
(two copy loops of `2m + 1` steps each, with `m ≤ n + c·p₁(n)`). -/
noncomputable def compTime (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 + h₂.time.comp (midPoly h₁)

/-- The composite machine computes `g ∘ f` within `compTime`. -/
noncomputable def compOutputs (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) (a : α) :
    TM2OutputsInTime (compTM h₁.tm h₂.tm (glue h₁ h₂))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map h₂.outputAlphabet.invFun (eγ (g (f a)))))
      ((compTime h₁ h₂).eval (eα a).length) := by
  let φ := glue h₁ h₂
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map h₂.inputAlphabet.invFun (eβ (f a))
  let out := List.map h₂.outputAlphabet.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun (f a)
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind h₂.tm.step)^[s₂] (some (initList h₂.tm inp₂)) =
      some (haltList h₂.tm out) at e₂
  -- Phase 1: run `M₁`.
  have P₁ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₁]
      (some (emb₁ (M₂ := h₂.tm) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := h₂.tm)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  -- Copy loop 1.
  have P₂ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  -- Copy loop 2, ending in `M₂`'s initial configuration.
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, glue, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  -- Phase 2: run `M₂`.
  have P₄ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList h₂.tm out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) +
    s₁, ?_⟩, ?_⟩
  · show (flip bind (compTM h₁.tm h₂.tm φ).step)^[_]
        (some (initList (compTM h₁.tm h₂.tm φ) inp)) =
      some (haltList (compTM h₁.tm h₂.tm φ) out)
    rw [initList_compTM, haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[_] _ = _
    have join {δ : Type} {F : δ → δ} {n m : ℕ} {x y z : δ}
        (hf : F^[n] x = y) (hg : F^[m] y = z) : F^[m+n] x = z := by
      rw [iterate_add_apply, hf, hg]
    exact join P₁ (join P₂ (join P₃ P₄))
  · -- Time bound.
    change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    change s₂ ≤ h₂.time.eval (eβ (f a)).length at hs₂
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono h₂.time hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- `TM2ComputableInPolyTime` is closed under composition (Mathlib's `proof_wanted`). -/
noncomputable def compComputable (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h₁.tm h₂.tm (glue h₁ h₂)
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compTime h₁ h₂
  outputsFun := compOutputs h₁ h₂

end main

end PvsNP.Comp

namespace PvsNP

open Turing

/-- Composition of polynomial-time TM2-computable functions is polynomial-time TM2-computable.
This is the statement of Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`. -/
theorem tm2ComputableInPolyTime_comp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ}
    {eβ : β → List βΓ} {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f) (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) :=
  ⟨Comp.compComputable h1 h2⟩

end PvsNP

namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector
open Turing RoutingCountMachine

theorem host_of_clean_pair (h :
    ∀ f g : RoutingInput → Paths,
      Nonempty (TM2ComputableInPolyTime encodeInput encodePaths f) →
      Nonempty (TM2ComputableInPolyTime encodeInput encodePaths g) →
      Nonempty (TM2ComputableInPolyTime encodeInput joint
        (fun I => (clean I (f I), clean I (g I))))) :
    OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3 := by
  intro f g hf hg
  obtain ⟨paired⟩ := h f g hf hg
  exact ⟨fun I => pick I (f I) (g I),
    PvsNP.tm2ComputableInPolyTime_comp paired longestMachine,
    fun I => pick_spec I (f I) (g I)⟩

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

namespace RoutingHeads
open Function

theorem first_visit_bounded {S : Type} [Fintype S] (step : S → S) (start : S)
    (accept : S → Prop) (hit : ∃ n : ℕ, accept (step^[n] start)) :
    ∃ n < Fintype.card S, accept (step^[n] start) := by
  classical
  let n := Nat.find hit
  have hn : accept (step^[n] start) := Nat.find_spec hit
  have inj : Injective (fun i : Fin (n+1) => step^[i.val] start) := by
    intro i j he
    by_contra diff
    have hj (a b : Fin (n+1)) (lt : a.val < b.val)
        (same : step^[a.val] start = step^[b.val] start) : False := by
      have small : (n-b.val)+a.val < n := by omega
      apply (Nat.find_min hit small)
      rw [iterate_add_apply, same, ← iterate_add_apply, Nat.sub_add_cancel (by omega : b.val ≤ n)]
      exact hn
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hj i j h he
    · exact diff (Fin.ext h)
    · exact hj j i h he.symm
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at bound
  exact ⟨n, by omega, hn⟩

inductive Motion | stay | left | right deriving DecidableEq
inductive Symbol (A : Type) | before | letter (x : A) | after deriving DecidableEq

def move (n : ℕ) (p : Fin (n+2)) : Motion → Fin (n+2)
  | .stay => p
  | .left => ⟨p.val-1, by omega⟩
  | .right => ⟨min (p.val+1) (n+1), by omega⟩

def marked (s : List A) : List (Symbol A) := .before :: s.map .letter ++ [.after]

theorem marked_length (s : List A) : (marked s).length = s.length + 2 := by simp [marked]

def readAt (s : List A) (p : Fin (s.length+2)) : Symbol A :=
  (marked s)[p.val]'(by rw [marked_length]; exact p.isLt)

structure Controller (A Q : Type) (k : ℕ) where
  start : Q
  event : Q → (Fin k → Symbol A) → Sum Bool (Q × (Fin k → Motion))

abbrev Position (Q : Type) (k n : ℕ) := Q × (Fin k → Fin (n+2))

def runStep (C : Controller A Q k) (s : List A) (p : Position Q k s.length) : Position Q k s.length :=
  match C.event p.1 (fun i => readAt s (p.2 i)) with
  | .inl _ => p
  | .inr (q, moves) => (q, fun i => move s.length (p.2 i) (moves i))

def starts (C : Controller A Q k) (s : List A) : Position Q k s.length :=
  (C.start, fun _ => 0)

def decided (C : Controller A Q k) (s : List A) (b : Bool) (p : Position Q k s.length) : Prop :=
  C.event p.1 (fun i => readAt s (p.2 i)) = .inl b

theorem decideTime [Fintype Q] (C : Controller A Q k) (s : List A) (b : Bool)
    (hit : ∃ t : ℕ, decided C s b ((runStep C s)^[t] (starts C s))) :
    ∃ t < Fintype.card Q * (s.length+2)^k, decided C s b ((runStep C s)^[t] (starts C s)) := by
  have h := first_visit_bounded (runStep C s) (starts C s) (decided C s b) hit
  simpa [Position, Fintype.card_prod, Fintype.card_fun] using h

end RoutingHeads

namespace RoutingHeads

structure Zipper (A : Type) where
  past : List (Symbol A)
  future : List (Symbol A)

def splitAt (ls : List (Symbol A)) (i : ℕ) : Zipper A := ⟨(ls.take i).reverse, ls.drop i⟩

def forward (z : Zipper A) : Zipper A :=
  match z.future with
  | a :: b :: bs => ⟨a :: z.past, b :: bs⟩
  | _ => z

def back (z : Zipper A) : Zipper A :=
  match z.past with
  | a :: as => ⟨as, a :: z.future⟩
  | [] => z

theorem split_succ (ls : List (Symbol A)) (i : ℕ) (h : i < ls.length) :
    splitAt ls (i+1) = ⟨ls[i] :: (splitAt ls i).past, (ls.drop i).tail⟩ := by
  unfold splitAt
  rw [List.take_succ_eq_append_getElem h, List.drop_eq_getElem_cons h]
  simp

theorem back_succ (ls : List (Symbol A)) (i : ℕ) (h : i < ls.length) :
    back (splitAt ls (i+1)) = splitAt ls i := by
  rw [split_succ ls i h]
  unfold back splitAt
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem forward_succ (ls : List (Symbol A)) (i : ℕ) (h : i+1 < ls.length) :
    forward (splitAt ls i) = splitAt ls (i+1) := by
  have h' : i < ls.length := by omega
  rw [split_succ ls i h']
  unfold forward splitAt
  rw [List.drop_eq_getElem_cons h', List.drop_eq_getElem_cons h]
  rfl

theorem forward_last (ls : List (Symbol A)) (i : ℕ) (h : ls.length = i+1) :
    forward (splitAt ls i) = splitAt ls i := by
  have hi : i < ls.length := by omega
  unfold forward splitAt
  rw [List.drop_eq_getElem_cons hi, ← h, List.drop_length]

def moveZip (z : Zipper A) : Motion → Zipper A
  | .left => back z
  | .right => forward z
  | .stay => z

theorem moveZip_correct (s : List A) (p : Fin (s.length+2)) (m : Motion) :
    moveZip (splitAt (marked s) p.val) m = splitAt (marked s) (move s.length p m).val := by
  have hlen := marked_length s
  cases m with
  | stay => rfl
  | left =>
    rcases p with ⟨_ | p,hp⟩
    · rfl
    · apply back_succ; omega
  | right =>
    by_cases h : p.val < s.length+1
    · simpa [moveZip, move, min_eq_left (by omega : p.val+1 ≤ s.length+1)] using
        forward_succ (marked s) p.val (by omega)
    · have he : p.val = s.length+1 := by omega
      simpa [moveZip, move, he] using forward_last (marked s) p.val (by omega)

theorem read_head (s : List A) (p : Fin (s.length+2)) :
    (splitAt (marked s) p.val).future.head? = some (readAt s p) := by
  have h : p.val < (marked s).length := by rw [marked_length]; exact p.isLt
  simp [splitAt, readAt, List.getElem?_eq_getElem h]

end RoutingHeads

namespace RoutingHeads.Scan
open Turing

abbrev Store (A : Type) (k : ℕ) := Fin k → Zipper A
abbrev Port (k : ℕ) := Fin k × Bool
abbrev Reg (A : Type) (k : ℕ) := (Fin k → Symbol A) × Option (Symbol A) × Bool
abbrev Code (A L : Type) (k : ℕ) := TM2.Stmt (fun _ : Port k => Symbol A) L (Reg A k)

def cells (z : Store A k) (j : Port k) : List (Symbol A) :=
  if j.2 then (z j.1).future else (z j.1).past

def put (z : Store A k) (j : Port k) (s : List (Symbol A)) : Store A k :=
  Function.update z j.1 (if j.2 then {(z j.1) with future := s} else {(z j.1) with past := s})

theorem put_cells (z : Store A k) (j : Port k) (s : List (Symbol A)) :
    Function.update (cells z) j s = cells (put z j s) := by
  funext u
  rcases j with ⟨i,b⟩
  rcases u with ⟨j,c⟩
  by_cases h : i = j
  · subst j; cases b <;> cases c <;> simp [cells, put, Function.update]
  · have hj := Ne.symm h
    cases b <;> cases c <;> simp [cells, put, Function.update, hj]

def fresh (seen : Fin k → Symbol A) : Reg A k := (seen,none,false)

def look (i : Fin k) (p : Code A L k) : Code A L k :=
  .peek (i,true) (fun r s => (Function.update r.1 i (s.getD .after), r.2)) p

def observe (z : Store A k) (i : Fin k) := (z i).future.head?.getD .after

theorem look_spec (i : Fin k) (p : Code A L k) (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (look i p) (fresh v) (cells z) =
    TM2.stepAux p (fresh (Function.update v i (observe z i))) (cells z) := rfl

def gathers (is : List (Fin k)) (p : Code A L k) : Code A L k := is.foldr look p

theorem gathers_spec (is : List (Fin k)) (p : Code A L k) (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (gathers is p) (fresh v) (cells z) =
    TM2.stepAux p (fresh (fun i => if i ∈ is then observe z i else v i)) (cells z) := by
  induction is generalizing v with
  | nil => simp [gathers]
  | cons i is ih =>
    change TM2.stepAux (look i (gathers is p)) _ _ = _
    rw [look_spec, ih]
    congr 2
    funext j
    by_cases h : j = i <;> by_cases hj : j ∈ is <;> simp_all [Function.update]

theorem all_look (p : Code A L k) (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (gathers (List.finRange k) p) (fresh v) (cells z) =
    TM2.stepAux p (fresh (observe z)) (cells z) := by simp [gathers_spec]

def save (r : Reg A k) (x : Option (Symbol A)) : Reg A k := (r.1,x,false)
def flag (r : Reg A k) (x : Option (Symbol A)) : Reg A k := (r.1,r.2.1,x.isSome)
def finish (p : Code A L k) : Code A L k := .load (fun r => fresh r.1) p
def push (j : Port k) (p : Code A L k) : Code A L k := .push j (fun r => r.2.1.getD .after) p
def shift (i : Fin k) (m : Motion) (p : Code A L k) : Code A L k :=
  match m with
  | .stay => p
  | .left => .pop (i,false) save (.branch (fun r => r.2.1.isSome)
      (push (i,true) (finish p)) (finish p))
  | .right => .pop (i,true) save (.branch (fun r => r.2.1.isSome)
      (.peek (i,true) flag (.branch (fun r => r.2.2) (push (i,false) (finish p)) (push (i,true) (finish p))))
      (finish p))

end RoutingHeads.Scan

namespace RoutingHeads.Scan
open Turing

theorem shift_spec (i : Fin k) (m : Motion) (p : Code A L k)
    (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (shift i m p) (fresh v) (cells z) =
    TM2.stepAux p (fresh v) (cells (Function.update z i (moveZip (z i) m))) := by
  cases hz : z i with
  | mk past fut =>
    cases m with
    | stay =>
      simp [shift, moveZip, ← hz]
    | left =>
      cases past with
      | nil =>
        simp [shift, save, finish, TM2.stepAux, fresh, cells, put_cells, put, hz, moveZip, back, cond]
      | cons a rest =>
        simp [shift, save, finish, push, TM2.stepAux, fresh, cells, put_cells, put, hz, moveZip, back, cond]
    | right =>
      rcases fut with _ | ⟨a,_ | ⟨b,rest⟩⟩
      all_goals simp [shift, save, flag, finish, push, TM2.stepAux, fresh, cells, put_cells, put, hz, moveZip, forward, cond]

end RoutingHeads.Scan

namespace RoutingHeads.Scan
open Turing

def shifts (is : List (Fin k)) (moves : Fin k → Motion) (p : Code A L k) :=
  is.foldr (fun i u => shift i (moves i) u) p

theorem shifts_spec (is : List (Fin k)) (hu : is.Nodup) (moves : Fin k → Motion) (p : Code A L k)
    (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (shifts is moves p) (fresh v) (cells z) =
    TM2.stepAux p (fresh v) (cells fun i => if i ∈ is then moveZip (z i) (moves i) else z i) := by
  induction is generalizing z with
  | nil => simp [shifts]
  | cons i is ih =>
    have h := List.nodup_cons.mp hu
    change TM2.stepAux (shift i _ (shifts is moves p)) _ _ = _
    rw [shift_spec, ih h.2]
    congr 2
    funext j
    by_cases hj : j = i <;> by_cases hm : j ∈ is <;> simp_all [Function.update]

theorem all_shift (moves : Fin k → Motion) (p : Code A L k) (z : Store A k) (v : Fin k → Symbol A) :
    TM2.stepAux (shifts (List.finRange k) moves p) (fresh v) (cells z) =
    TM2.stepAux p (fresh v) (cells fun i => moveZip (z i) (moves i)) := by
  simp [shifts_spec _ (List.nodup_finRange k)]

def stateStore (s : List A) (pos : Fin k → Fin (s.length+2)) : Store A k :=
  fun i => splitAt (marked s) (pos i).val

theorem observe_state (s : List A) (pos : Fin k → Fin (s.length+2)) :
    observe (stateStore s pos) = fun i => readAt s (pos i) := by
  funext i
  simp [observe, stateStore, read_head]

theorem shift_state (s : List A) (pos : Fin k → Fin (s.length+2)) (ms : Fin k → Motion) :
    (fun i => moveZip (stateStore s pos i) (ms i)) = stateStore s (fun i => move s.length (pos i) (ms i)) := by
  funext i
  exact moveZip_correct _ _ _

end RoutingHeads.Scan

namespace RoutingHeads.Scan
open Turing

inductive Phase (Q : Type) (k : ℕ)
  | copy | restore | read (q : Q) | shiftAll (q : Q) (ms : Fin k → Motion) | clear (b : Bool)

def unseen : Fin k → Symbol A := fun _ => .before

def next (label : Phase Q k) : Code A (Phase Q k) k :=
  .load (fun _ => fresh unseen) (.goto (fun _ => label))

def dispatch (C : Controller A Q k) (q : Q) (r : Reg A k) : Phase Q k :=
  match C.event q r.1 with
  | .inl b => .clear b
  | .inr (q',ms) => .shiftAll q' ms

def readCode (C : Controller A Q k) (q : Q) : Code A (Phase Q k) k :=
  gathers (List.finRange k) (.goto (dispatch C q))

def stepCode (q : Q) (ms : Fin k → Motion) : Code A (Phase Q k) k :=
  shifts (List.finRange k) ms (next (.read q))

theorem readCode_spec (C : Controller A Q k) (q : Q) (s : List A) (pos : Fin k → Fin (s.length+2))
    (v : Fin k → Symbol A) :
    TM2.stepAux (readCode C q) (fresh v) (cells (stateStore s pos)) =
    ⟨some (dispatch C q (fresh fun i => readAt s (pos i))), fresh (fun i => readAt s (pos i)),
      cells (stateStore s pos)⟩ := by
  simp only [readCode, all_look, observe_state]
  rfl

theorem stepCode_spec (q : Q) (ms : Fin k → Motion) (s : List A) (pos : Fin k → Fin (s.length+2))
    (v : Fin k → Symbol A) :
    TM2.stepAux (stepCode q ms) (fresh v) (cells (stateStore s pos)) =
    ⟨some (.read q), fresh unseen, cells (stateStore s fun i => move s.length (pos i) (ms i))⟩ := by
  simp only [stepCode, all_shift, shift_state]
  rfl

end RoutingHeads.Scan
namespace RoutingHeads.Scan
open Turing
abbrev Stacks (A : Type) (k : ℕ) := Port k → List (Symbol A)

def pushes (js : List (Port k)) (p : Code A L k) : Code A L k := js.foldr push p

theorem pushes_spec (js : List (Port k)) (hu : js.Nodup) (p : Code A L k) (r : Reg A k)
    (w : Stacks A k) :
    TM2.stepAux (pushes js p) r w = TM2.stepAux p r
      (fun j => if j ∈ js then r.2.1.getD .after :: w j else w j) := by
  induction js generalizing w with
  | nil => simp [pushes]
  | cons j js ih =>
    have hn := List.nodup_cons.mp hu
    change TM2.stepAux (pushes js p) r (Function.update w j (r.2.1.getD .after :: w j)) = _
    rw [ih hn.2]
    congr 1
    funext u
    by_cases hj : u = j <;> by_cases hu : u ∈ js <;> simp_all [Function.update]

def futures (k : ℕ) : List (Port k) := (List.finRange k).map (fun i => (i,true))
theorem futures_nodup (k : ℕ) : (futures k).Nodup := by
  apply List.Nodup.map _ (List.nodup_finRange k)
  intro i j h; exact congrArg Prod.fst h
@[simp] theorem mem_futures (j : Port k) : j ∈ futures k ↔ j.2 = true := by
  rcases j with ⟨i,b⟩; cases b <;> simp [futures]

def sweep (js : List (Port k)) (p : Code A L k) : Code A L k :=
  js.foldr (fun j u => .pop j (fun r x => (r.1,r.2.1,r.2.2 || x.isSome)) u) p

theorem sweep_spec (js : List (Port k)) (hu : js.Nodup) (p : Code A L k) (r : Reg A k)
    (w : Stacks A k) :
    TM2.stepAux (sweep js p) r w = TM2.stepAux p
      (r.1,r.2.1,r.2.2 || js.any (fun j => (w j).head?.isSome))
      (fun j => if j ∈ js then (w j).tail else w j) := by
  induction js generalizing w r with
  | nil => simp [sweep]
  | cons j js ih =>
    have hn := List.nodup_cons.mp hu
    change TM2.stepAux (sweep js p) _ (Function.update w j (w j).tail) = _
    rw [ih hn.2]
    have ha : js.any (fun u => ((Function.update w j (w j).tail) u).head?.isSome) =
        js.any (fun u => (w u).head?.isSome) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨u, hu, hx⟩ <;> refine ⟨u, hu, ?_⟩ <;>
        have hne : u ≠ j := fun e => hn.1 (e ▸ hu)
      all_goals simpa [Function.update, hne] using hx
    rw [ha]
    congr 1
    · simp [Bool.or_assoc]
    · funext u
      by_cases hj : u = j <;> by_cases hu : u ∈ js <;> simp_all [Function.update]

def ports (k : ℕ) : List (Port k) := (List.finRange k).flatMap (fun i => [(i,false),(i,true)])
@[simp] theorem mem_ports (j : Port k) : j ∈ ports k := by rcases j with ⟨i,b⟩; cases b <;> simp [ports]
theorem ports_nodup (k : ℕ) : (ports k).Nodup := by
  rw [ports, List.nodup_flatMap]
  constructor
  · simp
  · apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro i j hij
    simp [List.disjoint_left, hij]

def copyCode : Code A (Phase Q (k+1)) (k+1) :=
  .pop (0,true) save (.branch (fun r => r.2.1.isSome)
    (push (0,false) (next .copy)) (next .restore))
def restoreCode (q : Q) : Code A (Phase Q (k+1)) (k+1) :=
  .pop (0,false) save (.branch (fun r => r.2.1.isSome)
    (pushes (futures (k+1)) (next .restore)) (next (.read q)))
def bitSymbol (b : Bool) : Symbol A := if b then .after else .before
def clearCode (b : Bool) : Code A (Phase Q (k+1)) (k+1) :=
  .load (fun _ => fresh unseen)
    (sweep (ports (k+1)) (.branch (fun r => r.2.2) (next (.clear b))
      (.push (0,true) (fun _ => bitSymbol b) (.load (fun _ => fresh unseen) .halt))))

end RoutingHeads.Scan
namespace RoutingHeads
instance : Fintype Motion := ⟨{.stay,.left,.right}, by intro m; cases m <;> simp⟩
deriving instance Fintype for Symbol
namespace Scan
deriving instance Fintype for Phase

def machine [Fintype A] [Fintype Q] (C : Controller A Q (k+1)) : Turing.FinTM2 where
  K := Port (k+1)
  k₀ := (0,true)
  k₁ := (0,true)
  Γ := fun _ => Symbol A
  Λ := Phase Q (k+1)
  main := .copy
  σ := Reg A (k+1)
  initialState := fresh unseen
  m := fun
    | .copy => copyCode
    | .restore => restoreCode C.start
    | .read q => readCode C q
    | .shiftAll q ms => stepCode q ms
    | .clear b => clearCode b

end Scan
end RoutingHeads
namespace RoutingHeads.Scan
open Turing Function
variable [Fintype A] [Fintype Q] (C : Controller A Q (k+1))

def config (q : Phase Q (k+1)) (w : Stacks A (k+1)) (r : Reg A (k+1) := fresh unseen) :
    (machine C).Cfg := ⟨some q, r, w⟩

def Runs (n : ℕ) (x y : (machine C).Cfg) : Prop :=
  (flip Option.bind (machine C).step)^[n] (some x) = some y

theorem trans {a b : ℕ} {x y z : (machine C).Cfg} (h : Runs C a x y) (g : Runs C b y z) :
    Runs C (a+b) x z := by
  unfold Runs at *; rwa [Nat.add_comm, iterate_add_apply, h]

def copying (inp rev : List (Symbol A)) : Stacks A (k+1) :=
  fun j => if j = (0,true) then inp else if j = (0,false) then rev else []

def restoring (rev out : List (Symbol A)) : Stacks A (k+1) :=
  fun j => if j.2 then out else if j.1 = 0 then rev else []

theorem prep_copy (x : Symbol A) (xs rev : List (Symbol A)) :
    Runs C 1 (config C .copy (copying (x::xs) rev))
      (config C .copy (copying xs (x::rev))) := by
  change some (TM2.stepAux copyCode (fresh unseen) (copying (x::xs) rev)) = _
  simp [copyCode, TM2.stepAux, push, next, save, copying, config]
  congr 2
  funext j
  rcases j with ⟨i,b⟩
  by_cases hi : i = 0 <;> cases b <;> simp_all [copying, Function.update]

theorem prep_flip (rev : List (Symbol A)) :
    Runs C 1 (config C .copy (copying [] rev)) (config C .restore (restoring rev [])) := by
  change some (TM2.stepAux copyCode (fresh unseen) (copying [] rev)) = _
  simp [copyCode, TM2.stepAux, push, next, save, copying, config]
  congr 2
  funext j
  rcases j with ⟨i,b⟩
  by_cases hi : i = 0 <;> cases b <;> simp_all [copying, restoring, Function.update]

theorem prep_restore (x : Symbol A) (xs out : List (Symbol A)) :
    Runs C 1 (config C .restore (restoring (x::xs) out))
      (config C .restore (restoring xs (x::out))) := by
  change some (TM2.stepAux (restoreCode C.start) (fresh unseen) (restoring (x::xs) out)) = _
  simp [restoreCode, TM2.stepAux, pushes_spec _ (futures_nodup _), next, save, restoring, config]
  congr 2
  funext j
  rcases j with ⟨i,b⟩
  by_cases hi : i = 0 <;> cases b <;> simp_all [restoring, Function.update]

theorem prep_read (out : List (Symbol A)) :
    Runs C 1 (config C .restore (restoring [] out)) (config C (.read C.start) (restoring [] out)) := by
  change some (TM2.stepAux (restoreCode C.start) (fresh unseen) (restoring [] out)) = _
  simp [restoreCode, TM2.stepAux, pushes_spec _ (futures_nodup _), next, save, restoring, config]
  congr 2
  funext j
  rcases j with ⟨i,b⟩
  by_cases hi : i = 0 <;> cases b <;> simp_all [restoring, Function.update]

end RoutingHeads.Scan
namespace RoutingHeads.Scan
open Turing Function
variable [Fintype A] [Fintype Q] (C : Controller A Q (k+1))

theorem copying_all (s r : List (Symbol A)) :
    Runs C (s.length+1) (config C .copy (copying s r))
      (config C .restore (restoring (s.reverse++r) [])) := by
  induction s generalizing r with
  | nil => simpa using prep_flip C r
  | cons x s ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using trans C (prep_copy C x s r) (ih (x::r))

theorem restoring_all (s out : List (Symbol A)) :
    Runs C (s.length+1) (config C .restore (restoring s out))
      (config C (.read C.start) (restoring [] (s.reverse++out))) := by
  induction s generalizing out with
  | nil => simpa using prep_read C out
  | cons x s ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using trans C (prep_restore C x s out) (ih (x::out))

theorem init_ready (s : List A) :
    Runs C (2*(marked s).length+2) (initList (machine C) (marked s))
      (config C (.read C.start) (cells (stateStore s fun _ => 0))) := by
  have h := trans C (copying_all C (marked s) []) (by
    simpa using restoring_all C (marked s).reverse [])
  have e : initList (machine C) (marked s) = config C .copy (copying (marked s) []) := by
    unfold initList config
    congr 1
    funext j
    by_cases hj : j = (0,true)
    · subst j; rfl
    · simp [machine, copying]
      split
      · contradiction
      · exact dif_neg (by exact hj)
  have e' : cells (stateStore s (fun _ : Fin (k+1) => 0)) = restoring [] (marked s) := by
    funext j; rcases j with ⟨i,b⟩; cases b <;> simp [cells, stateStore, splitAt, restoring]
  rw [e, e']
  convert h using 1; omega

end RoutingHeads.Scan
namespace RoutingHeads.Scan
open Turing Function
variable [Fintype A] [Fintype Q] (C : Controller A Q (k+1))

def occupied (w : Stacks A k) := (ports k).any (fun j => (w j).head?.isSome)
omit [Fintype A] in
theorem occupied_false (w : Stacks A k) : occupied w = false ↔ ∀ j, w j = [] := by
  simp [occupied, List.any_eq_false]

theorem clear_more (b : Bool) (w : Stacks A (k+1)) (v : Fin (k+1) → Symbol A) (hw : occupied w = true) :
    Runs C 1 (config C (.clear b) w (fresh v)) (config C (.clear b) fun j => (w j).tail) := by
  unfold occupied at hw
  change some (TM2.stepAux (clearCode b) (fresh v) w) = _
  simp [clearCode, TM2.stepAux, sweep_spec _ (ports_nodup _), fresh, hw, next, config]
  rfl

theorem clear_last (b : Bool) (w : Stacks A (k+1)) (v : Fin (k+1) → Symbol A) (hw : occupied w = false) :
    Runs C 1 (config C (.clear b) w (fresh v)) (haltList (machine C) [bitSymbol b]) := by
  have hz := (occupied_false w).mp hw
  unfold occupied at hw
  change some (TM2.stepAux (clearCode b) (fresh v) w) = _
  simp [clearCode, TM2.stepAux, sweep_spec _ (ports_nodup _), fresh, hw, haltList]
  congr 2
  funext j
  by_cases hj : j = (0,true)
  · subst j; simp [machine, hz]; rfl
  · simp [Function.update, hj, hz, machine]

theorem clear_bounded (b : Bool) (n : ℕ) (w : Stacks A (k+1)) (v : Fin (k+1) → Symbol A)
    (bound : ∀ j, (w j).length ≤ n) :
    ∃ t ≤ n+1, Runs C t (config C (.clear b) w (fresh v)) (haltList (machine C) [bitSymbol b]) := by
  induction n generalizing w v with
  | zero =>
    exact ⟨1, by omega, clear_last C b w v ((occupied_false w).2 fun j => by simpa using bound j)⟩
  | succ n ih =>
    cases h : occupied w with
    | false => exact ⟨1, by omega, clear_last C b w v h⟩
    | true =>
      obtain ⟨t,ht,he⟩ := ih (fun j => (w j).tail) unseen (fun j => by
        specialize bound j
        simp only [List.length_tail]
        omega)
      exact ⟨1+t,by omega, trans C (clear_more C b w v h) he⟩

end RoutingHeads.Scan
namespace RoutingHeads.Scan
open Turing Function
variable [Fintype A] [Fintype Q] (C : Controller A Q (k+1))

def snap (s : List A) (p : Position Q (k+1) s.length) := fun i => readAt s (p.2 i)
def tapes (s : List A) (p : Position Q (k+1) s.length) := cells (stateStore s p.2)

theorem on_read (s : List A) (p : Position Q (k+1) s.length) :
    Runs C 1 (config C (.read p.1) (tapes s p))
      (config C (dispatch C p.1 (fresh (snap s p))) (tapes s p) (fresh (snap s p))) :=
  congrArg some (readCode_spec C p.1 s p.2 unseen)

omit [Fintype A] [Fintype Q] in
theorem tapes_bound (s : List A) (p : Position Q (k+1) s.length) (j : Port (k+1)) :
    (tapes s p j).length ≤ (marked s).length := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [tapes, cells, stateStore, splitAt]

theorem decide_run (s : List A) (b : Bool) (t : ℕ) (p : Position Q (k+1) s.length)
    (hit : decided C s b ((runStep C s)^[t] p)) :
    ∃ n ≤ 2*t+(marked s).length+2, Runs C n (config C (.read p.1) (tapes s p))
      (haltList (machine C) [bitSymbol b]) := by
  induction t generalizing p with
  | zero =>
    change C.event p.1 (snap s p) = .inl b at hit
    have hr := on_read C s p
    simp only [dispatch, fresh, hit] at hr
    obtain ⟨u,hu,he⟩ := clear_bounded C b _ _ (snap s p) (tapes_bound s p)
    exact ⟨1+u, by omega, trans C hr he⟩
  | succ t ih =>
    cases hd : C.event p.1 (snap s p) with
    | inl b' =>
      have fixed : runStep C s p = p := by
        unfold snap at hd
        simp [runStep, hd]
      rw [Function.iterate_fixed fixed] at hit
      change C.event p.1 (snap s p) = .inl b at hit
      have hr := on_read C s p
      simp only [dispatch, fresh, hit] at hr
      obtain ⟨u,hu,he⟩ := clear_bounded C b _ _ (snap s p) (tapes_bound s p)
      exact ⟨1+u, by omega, trans C hr he⟩
    | inr pair =>
      rcases pair with ⟨q,ms⟩
      let p' : Position Q (k+1) s.length := (q,fun i => move s.length (p.2 i) (ms i))
      have nextp : runStep C s p = p' := by
        unfold snap at hd
        simp [runStep, hd, p']
      rw [iterate_succ_apply, nextp] at hit
      obtain ⟨u,hu,he⟩ := ih p' hit
      have hr := on_read C s p
      simp only [dispatch, fresh, hd] at hr
      have hm : Runs C 1 (config C (.shiftAll q ms) (tapes s p) (fresh (snap s p)))
          (config C (.read p'.1) (tapes s p')) :=
        congrArg some (stepCode_spec q ms s p.2 (snap s p))
      exact ⟨1+1+u,by omega, trans C (trans C hr hm) he⟩

end RoutingHeads.Scan
namespace RoutingHeads.Scan
open Turing Function
variable [Fintype A] [Fintype Q] (C : Controller A Q (k+1))

noncomputable def decisionMachine {X : Type} (data : X → List A) (verdict : X → Bool)
    (h : ∀ x, ∃ t : ℕ, decided C (data x) (verdict x) ((runStep C (data x))^[t] (starts C (data x)))) :
    TM2ComputableInPolyTime (fun x => marked (data x)) (fun b => [bitSymbol (A:=A) b]) verdict where
  tm := machine C
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C (2 * Fintype.card Q) * Polynomial.X^(k+1) + Polynomial.C 3 * Polynomial.X + 4
  outputsFun := fun x => by
    apply Classical.choice
    let s := data x
    obtain ⟨t,ht,hit⟩ := decideTime C s (verdict x) (h x)
    obtain ⟨u,hu,he⟩ := decide_run C s (verdict x) t (starts C s) hit
    have hr := trans C (init_ready C s) he
    refine ⟨{ steps := 2*(marked s).length+2+u, evals_in_steps := ?_, steps_le_m := ?_ }⟩
    · change (flip Option.bind (machine C).step)^[_] (some (initList (machine C) (List.map id (marked s)))) =
        some (haltList (machine C) (List.map id [bitSymbol (verdict x)]))
      exact (congrArg (fun w : List (Symbol A) => (flip Option.bind (machine C).step)^[2*(marked s).length+2+u]
        (some (initList (machine C) w))) (List.map_id (marked s))).trans hr
    · change 2*(marked s).length+2+u ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat, marked_length] at *
      dsimp [s] at *
      nlinarith only [ht,hu]

end RoutingHeads.Scan

namespace RoutingHeads.Imperative

abbrev Views (A : Type) (k : ℕ) := Fin k → Symbol A
abbrev Moves (k : ℕ) := Fin k → Motion
abbrev Heads (k n : ℕ) := Fin k → Fin (n+2)

structure Block (A : Type) (k : ℕ) where
  L : Type
  [finiteL : Fintype L]
  entry : L
  code : L → Views A k → Option L × Moves k

instance (b : Block A k) : Fintype b.L := b.finiteL

def watch (s : List A) (x : Heads k s.length) : Views A k := fun i => readAt s (x i)
def advance (x : Heads k n) (d : Moves k) : Heads k n := fun i => move n (x i) (d i)
def idle : Moves k := fun _ => .stay
@[simp] theorem advance_idle (x : Heads k n) : advance x idle = x := rfl

def act (f : Block A k) (s : List A) (q : f.L) (x : Heads k s.length) :=
  let (l,d) := f.code q (watch s x)
  (l,advance x d)

inductive Trace {Q P : Type} (f : Q → P → Option Q × P) : Option Q → P → P → Prop where
  | done (p : P) : Trace f none p p
  | tick {q : Q} {x y : P} : Trace f (f q x).1 (f q x).2 y → Trace f (some q) x y

abbrev Executes (f : Block A k) (s : List A) (x y : Heads k s.length) :=
  Trace (act f s) (some f.entry) x y

def label (tag : Q → R) (ret : Option R) : Option Q → Option R
  | some q => some (tag q)
  | none => ret

theorem Trace.splice {f : Q → P → Option Q × P} {g : R → P → Option R × P}
    (tag : Q → R) (ret : Option R)
    (comm : ∀ q p, g (tag q) p = (label tag ret (f q p).1, (f q p).2))
    {l : Option Q} {x y z : P} (h : Trace f l x y) (tail : Trace g ret y z) :
    Trace g (label tag ret l) x z := by
  induction h with
  | done => exact tail
  | @tick q x y h ih =>
    apply Trace.tick
    simpa only [comm] using ih tail

def action (d : Views A k → Moves k) : Block A k where
  L := Unit
  entry := ()
  code _ v := (none,d v)

theorem action_exec (d : Views A k → Moves k) (s : List A) (x : Heads k s.length) :
    Executes (action d) s x (advance x (d (watch s x))) :=
  Trace.tick (Trace.done _)

def chain (f g : Block A k) : Block A k where
  L := Sum f.L g.L
  entry := .inl f.entry
  code
    | .inl q, v => let a := f.code q v; (label Sum.inl (some (.inr g.entry)) a.1,a.2)
    | .inr q, v => let a := g.code q v; (label Sum.inr none a.1,a.2)

theorem chain_exec {f g : Block A k} {s : List A} {x y z : Heads k s.length}
    (hf : Executes f s x y) (hg : Executes g s y z) : Executes (chain f g) s x z := by
  apply hf.splice Sum.inl (some (.inr g.entry)) (fun q p => rfl)
  exact hg.splice Sum.inr none (fun q p => rfl) (Trace.done _)

def branch (t : Views A k → Bool) (f g : Block A k) : Block A k where
  L := Option (Sum f.L g.L)
  entry := none
  code
    | none, v => (some (some (if t v then .inl f.entry else .inr g.entry)),idle)
    | some (.inl q), v => let a := f.code q v; (label (some ∘ Sum.inl) none a.1,a.2)
    | some (.inr q), v => let a := g.code q v; (label (some ∘ Sum.inr) none a.1,a.2)

theorem branch_exec {t : Views A k → Bool} {f g : Block A k} {s : List A} {x y : Heads k s.length}
    (h : if t (watch s x) then Executes f s x y else Executes g s x y) :
    Executes (branch t f g) s x y := by
  apply Trace.tick
  cases he : t (watch s x) with
  | true =>
    simp only [act, branch, he, if_true, advance_idle]
    have hf : Executes f s x y := by simpa [he] using h
    exact hf.splice (some ∘ Sum.inl) none (fun q p => rfl) (Trace.done _)
  | false =>
    simp only [act, branch, he, if_false, Bool.false_eq_true, advance_idle]
    have hg : Executes g s x y := by simpa [he] using h
    exact hg.splice (some ∘ Sum.inr) none (fun q p => rfl) (Trace.done _)

def loop (t : Views A k → Bool) (f : Block A k) : Block A k where
  L := Option f.L
  entry := none
  code
    | none, v => (if t v then some (some f.entry) else none, idle)
    | some q, v => let a := f.code q v; (label some (some none) a.1,a.2)

inductive While (go : P → Bool) (body : P → P → Prop) : P → P → Prop where
  | stop {x} : go x = false → While go body x x
  | more {x y z} : go x = true → body x y → While go body y z → While go body x z

theorem loop_exec {t : Views A k → Bool} {f : Block A k} {s : List A} {x y : Heads k s.length}
    (h : While (fun p => t (watch s p)) (Executes f s) x y) : Executes (loop t f) s x y := by
  induction h with
  | stop hs =>
    apply Trace.tick
    simp [act,loop,hs]
    exact Trace.done _
  | more hs hf _ ih =>
    apply Trace.tick
    simp [act,loop,hs]
    exact hf.splice some (some none) (fun q p => rfl) ih

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function

def controller (f : Block A k) (out : Views A k → Bool) : Controller A (Option f.L) k where
  start := some f.entry
  event
    | none, v => .inl (out v)
    | some q, v => .inr (f.code q v)

theorem trace_terminal {f : Block A k} (out : Views A k → Bool) {s : List A}
    {l : Option f.L} {x y : Heads k s.length} (h : Trace (act f s) l x y) :
    ∃ t : ℕ, (runStep (controller f out) s)^[t] (l,x) = (none,y) := by
  induction h with
  | done => exact ⟨0,rfl⟩
  | @tick q x y h ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1,?_⟩
    rw [iterate_succ_apply]
    exact ht

noncomputable def verifyBlock [Fintype A] {X : Type} (dat : X → List A) (b : X → Bool)
    (f : Block A (k+1)) (out : Views A (k+1) → Bool)
    (h : ∀ x, ∃ y, Executes f (dat x) (fun _ => 0) y ∧ out (watch (dat x) y) = b x) :
    Turing.TM2ComputableInPolyTime (fun x => marked (dat x)) (fun v => [Scan.bitSymbol (A:=A) v]) b :=
  Scan.decisionMachine (controller f out) dat b (by
    intro x
    obtain ⟨y,hy,hb⟩ := h x
    obtain ⟨t,ht⟩ := trace_terminal out hy
    refine ⟨t,?_⟩
    unfold starts
    rw [show (controller f out).start = some f.entry from rfl, ht]
    exact congrArg Sum.inl hb)

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function

def isBefore : Symbol A → Bool | .before => true | _ => false
def isAfter : Symbol A → Bool | .after => true | _ => false

theorem read_formula (s : List A) (p : Fin (s.length+2)) :
    readAt s p = if p.val = 0 then .before else
      if h : p.val-1 < s.length then .letter s[p.val-1] else .after := by
  rcases p with ⟨_ | a,ha⟩
  · rfl
  · simp only [readAt, marked, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_one_sub_one]
    by_cases h : a < s.length
    · simp [List.getElem_append_left (by simpa using h : a < (s.map Symbol.letter).length), h]
    · have he : a = s.length := by omega
      subst a
      simp

@[simp] theorem before_read (s : List A) (p : Fin (s.length+2)) :
    isBefore (readAt s p) = decide (p.val = 0) := by
  rw [read_formula]; split
  · rename_i h; simp [h,isBefore]
  · rename_i h; rw [decide_eq_false h]; split <;> rfl

@[simp] theorem after_read (s : List A) (p : Fin (s.length+2)) :
    isAfter (readAt s p) = decide (p.val = s.length+1) := by
  rw [read_formula]
  split
  · rename_i h; have hn : p.val ≠ s.length+1 := by omega
    simp [isAfter, hn]
  · rename_i hn
    split
    · rename_i h; have hn' : p.val ≠ s.length+1 := by omega
      simp [isAfter, hn']
    · rename_i h; have he : p.val = s.length+1 := by omega
      simp [isAfter, he]

def stride (d : Moves k) : Block A k := action (fun _ => d)
def repeatUntil (t : Views A k → Bool) (d : Moves k) := loop t (stride d)

theorem repeat_exec (s : List A) (t : Views A k → Bool) (d : Moves k) (n : ℕ) (x : Heads k s.length)
    (mid : ∀ i < n, t (watch s ((fun p => advance p d)^[i] x)) = true)
    (last : t (watch s ((fun p => advance p d)^[n] x)) = false) :
    Executes (repeatUntil t d) s x ((fun p => advance p d)^[n] x) := by
  apply loop_exec
  induction n generalizing x with
  | zero => exact While.stop last
  | succ n ih =>
    rw [iterate_succ_apply] at last ⊢
    exact While.more (mid 0 (Nat.zero_lt_succ _)) (action_exec _ s x)
      (ih _ (fun i hi => by simpa only [iterate_succ_apply] using mid (i+1) (by omega)) last)

theorem stride_val (x : Heads k n) (d : Moves k) (i : Fin k) (t : ℕ) :
    (((fun p => advance p d)^[t] x) i).val =
      match d i with
      | .stay => (x i).val
      | .left => (x i).val-t
      | .right => min ((x i).val+t) (n+1) := by
  induction t with
  | zero =>
    cases h : d i <;> simp [Nat.min_eq_left (by omega : (x i).val ≤ n+1)]
  | succ t ih =>
    rw [iterate_succ_apply']
    change (move n (((fun p => advance p d)^[t] x) i) (d i)).val = _
    cases h : d i with
    | stay => simpa only [h,move] using ih
    | left =>
      simp only [h] at ih
      change (((fun p => advance p d)^[t] x) i).val-1 = (x i).val-(t+1)
      rw [ih]; exact Nat.sub_sub _ _ _
    | right =>
      simp only [h] at ih
      change min ((((fun p => advance p d)^[t] x) i).val+1) (n+1) = min ((x i).val+(t+1)) (n+1)
      rw [ih]
      by_cases hle : (x i).val+t ≤ n+1
      · simp only [min_eq_left hle, Nat.add_assoc]
      · have hge : n+1 ≤ (x i).val + (t+1) := by omega
        simp only [min_eq_right (Nat.le_of_not_ge hle), min_eq_right hge,
          min_eq_right (by omega : n+1 ≤ n+1+1)]

def drain (i : Fin k) (d : Moves k) : Block A k :=
  repeatUntil (fun v => !isBefore (v i)) d

theorem drain_exec (s : List A) (x : Heads k s.length) (i : Fin k) (d : Moves k) (hi : d i = .left) :
    Executes (drain i d) s x ((fun p => advance p d)^[(x i).val] x) := by
  apply repeat_exec
  · intro t ht
    change (!isBefore (readAt s (((fun p => advance p d)^[t] x) i))) = true
    rw [before_read, stride_val, hi]
    simp [show (x i).val-t ≠ 0 by omega]
  · simp [watch, stride_val, hi]

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function

theorem change_result {f : Block A k} {s : List A} {x y z : Heads k s.length}
    (h : Executes f s x y) (e : z = y) : Executes f s x z := e.symm ▸ h

def cap (n a : ℕ) : Fin (n+2) := ⟨min a (n+1), by omega⟩
@[simp] theorem cap_self (x : Fin (n+2)) : cap n x.val = x := Fin.ext (min_eq_left (by omega))
@[simp] theorem cap_val (x : ℕ) : (cap n x).val = min x (n+1) := rfl

def spread (i : Fin k) (dests : Fin k → Bool) : Moves k :=
  fun j => if j = i then .left else if dests j then .right else .stay

def scatter (i : Fin k) (dests : Fin k → Bool) : Block A k := drain i (spread i dests)
def scatterValue (x : Heads k n) (i : Fin k) (dests : Fin k → Bool) : Heads k n :=
  fun j => if j = i then 0 else if dests j then cap n ((x j).val+(x i).val) else x j

theorem scatter_exec (s : List A) (x : Heads k s.length) (i : Fin k) (dests : Fin k → Bool) :
    Executes (scatter i dests) s x (scatterValue x i dests) := by
  have h := drain_exec s x i (spread i dests) (by simp [spread])
  apply change_result h
  funext j
  apply Fin.ext
  rw [stride_val]
  by_cases hj : j = i <;> cases ht : dests j <;> simp [scatterValue,spread,hj,ht]

def zero (i : Fin k) : Block A k := scatter i (fun _ => false)
theorem zero_exec (s : List A) (x : Heads k s.length) (i : Fin k) :
    Executes (zero i) s x (Function.update x i 0) := by
  have h := scatter_exec s x i fun _ => false
  apply change_result h
  funext j
  by_cases hj : j = i <;> simp [scatterValue,Function.update,hj]

def transfer (i j : Fin k) : Block A k := scatter i (fun u => decide (u = j))
theorem transfer_exec (s : List A) (x : Heads k s.length) (i j : Fin k) (hne : i ≠ j) :
    Executes (transfer i j) s x
      (Function.update (Function.update x j (cap s.length ((x j).val+(x i).val))) i 0) := by
  have h := scatter_exec s x i fun u => decide (u=j)
  apply change_result h
  funext u
  by_cases ei : u=i <;> by_cases ej : u=j <;> simp_all [Function.update,scatterValue]

def distribute (src dst temp : Fin k) : Block A k :=
  scatter src (fun j => decide (j=dst ∨ j=temp))
theorem distribute_exec (s : List A) (x : Heads k s.length) (i j t : Fin k) (hij : i ≠ j)
    (hit : i ≠ t) (hjt : j ≠ t) :
    Executes (distribute i j t) s x
      (Function.update (Function.update (Function.update x j (cap s.length ((x j).val+(x i).val)))
        t (cap s.length ((x t).val+(x i).val))) i 0) := by
  have h := scatter_exec s x i fun u => decide (u=j ∨ u=t)
  apply change_result h
  funext u
  by_cases ei : u=i <;> by_cases ej : u=j <;> by_cases et : u=t <;> simp_all [Function.update,scatterValue]

def add (src dst temp : Fin k) : Block A k :=
  chain (zero temp) (chain (distribute src dst temp) (transfer temp src))

theorem add_exec (s : List A) (x : Heads k s.length) (i j t : Fin k)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) :
    Executes (add i j t) s x
      (Function.update (Function.update x j (cap s.length ((x j).val+(x i).val))) t 0) := by
  have h := chain_exec (zero_exec s x t) (chain_exec
    (distribute_exec s _ i j t hij hit hjt) (transfer_exec s _ t i hit.symm))
  apply change_result h
  funext u
  by_cases ei : u=i <;> by_cases ej : u=j <;> by_cases et : u=t <;>
    simp_all [Function.update,Ne.symm]

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function

def setStep (i : Fin k) (m : Motion) : Block A k :=
  stride (fun j => if j = i then m else .stay)
theorem step_exec (s : List A) (x : Heads k s.length) (i : Fin k) (m : Motion) :
    Executes (setStep i m) s x (update x i (move s.length (x i) m)) := by
  apply change_result (action_exec _ s x)
  funext j; by_cases hj : j=i <;> simp [advance, Function.update, hj, move]

def copy (src dst tmp : Fin k) : Block A k := chain (zero dst) (add src dst tmp)
theorem copy_exec (s : List A) (x : Heads k s.length) (src dst tmp : Fin k)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    Executes (copy src dst tmp) s x (update (update x dst (x src)) tmp 0) := by
  apply change_result (chain_exec (zero_exec s x dst) (add_exec s _ src dst tmp hsd hst hdt))
  funext u
  by_cases hd : u=dst <;> by_cases ht : u=tmp <;> simp_all [Function.update]

def double (r t u : Fin k) : Block A k := chain (copy r t u) (transfer t r)
theorem double_exec (s : List A) (x : Heads k s.length) (r t u : Fin k)
    (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u) :
    Executes (double r t u) s x
      (update (update (update x r (cap s.length (2*(x r).val))) t 0) u 0) := by
  apply change_result (chain_exec (copy_exec s x r t u hrt hru htu) (transfer_exec s _ t r hrt.symm))
  funext j
  by_cases hr : j=r <;> by_cases ht : j=t <;> by_cases hu : j=u <;>
    simp_all [Function.update,Ne.symm,two_mul]

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function Computability
abbrev Fields (k : ℕ) := Fin 5 ↪ Fin k

def Aligned (s : List A) (p : Fin (s.length+2)) (suffix : List A) : Prop :=
  ∃ pre, s = pre ++ suffix ∧ p.val = pre.length+1

theorem aligned_symbol {s : List A} {p : Fin (s.length+2)} {a : A} {tail : List A}
    (h : Aligned s p (a::tail)) : readAt s p = .letter a := by
  obtain ⟨pre,hs,hp⟩ := h
  rw [read_formula]
  have hp0 : p.val ≠ 0 := by omega
  have hn : p.val-1 < s.length := by simp [hs,hp]
  simp [hp0,hn,hp,hs]

theorem aligned_next {s : List A} {p : Fin (s.length+2)} {a : A} {tail : List A}
    (h : Aligned s p (a::tail)) : Aligned s (move s.length p .right) tail := by
  obtain ⟨pre,hs,hp⟩ := h
  refine ⟨pre++[a], by simpa [List.append_assoc] using hs,?_⟩
  simp [move,hp,hs,Nat.min_eq_left]

def digitBit : Symbol Γ' → Bool | .letter (.bit _) => true | _ => false
def digitOne : Symbol Γ' → Bool | .letter (.bit true) => true | _ => false

def bitBody (e : Fields k) : Block Γ' k :=
  chain (branch (fun v => digitOne (v (e 0))) (add (e 2) (e 1) (e 3)) (stride idle))
    (chain (double (e 2) (e 3) (e 4)) (setStep (e 0) .right))

def bitNext (e : Fields k) (b : Bool) (x : Heads k n) : Heads k n :=
  update (update (update (update (update x (e 1)
    (cap n ((x (e 1)).val + b.toNat*(x (e 2)).val))) (e 2) (cap n (2*(x (e 2)).val))) (e 3) 0)
    (e 4) 0) (e 0) (move n (x (e 0)) .right)

theorem bitBody_exec (e : Fields k) (s : List Γ') (x : Heads k s.length) (b : Bool)
    (hb : readAt s (x (e 0)) = .letter (.bit b)) :
    Executes (bitBody e) s x (bitNext e b x) := by
  let y := if b then update (update x (e 1) (cap s.length ((x (e 1)).val+(x (e 2)).val))) (e 3) 0 else x
  have h1 : Executes (branch (fun v => digitOne (v (e 0))) (add (e 2) (e 1) (e 3)) (stride idle)) s x y := by
    apply branch_exec
    cases b with
    | true =>
      simpa only [watch,hb,digitOne,if_true,y] using add_exec s x (e 2) (e 1) (e 3)
        (by simp) (by simp) (by simp)
    | false =>
      simpa only [watch,hb,digitOne,if_false,Bool.false_eq_true,y,stride,advance_idle] using action_exec (fun _ => idle) s x
  have h2 := double_exec s y (e 2) (e 3) (e 4) (by simp) (by simp) (by simp)
  have h3 := chain_exec h1 (chain_exec h2 (step_exec s _ (e 0) .right))
  apply change_result h3
  funext j
  by_cases he0 : j = e 0
  · subst j; cases b <;> simp [bitNext,y,Function.update]
  by_cases he1 : j = e 1
  · subst j; cases b <;> simp [bitNext,y,Function.update]
  by_cases he2 : j = e 2
  · subst j; cases b <;> simp [bitNext,y,Function.update]
  by_cases he3 : j = e 3
  · subst j; cases b <;> simp [bitNext,y,Function.update]
  by_cases he4 : j = e 4
  · subst j; cases b <;> simp [bitNext,y,Function.update]
  cases b <;> simp [bitNext,y,Function.update,he0,he1,he2,he3,he4]

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function Computability

def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat+2*value bs

theorem clip_plus (B a b : ℕ) : min (min a B + b) B = min (a+b) B := by
  by_cases h : a ≤ B
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : B ≤ a), min_eq_right (by omega : B ≤ B+b),
      min_eq_right (by omega : B ≤ a+b)]

theorem clip_weight (B a w v : ℕ) : min (a+min w B*v) B = min (a+w*v) B := by
  cases v with
  | zero => simp
  | succ v =>
    by_cases h : w ≤ B
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega : B ≤ w)]
      simp only [Nat.mul_succ]
      rw [min_eq_right (by omega),min_eq_right (by omega)]

theorem clip_digit (B a w d v : ℕ) :
    min (min (a+d*w) B + min (2*w) B*v) B = min (a+w*(d+2*v)) B := by
  rw [clip_plus,clip_weight]
  congr 1; ring

def fieldLoop (e : Fields k) : Block Γ' k := loop (fun v => digitBit (v (e 0))) (bitBody e)
@[simp] theorem bitNext_cursor (e : Fields k) (b : Bool) (x : Heads k n) :
    bitNext e b x (e 0) = move n (x (e 0)) .right := by simp [bitNext]
@[simp] theorem bitNext_acc (e : Fields k) (b : Bool) (x : Heads k n) :
    bitNext e b x (e 1) = cap n ((x (e 1)).val+b.toNat*(x (e 2)).val) := by
  simp [bitNext,Function.update]
@[simp] theorem bitNext_weight (e : Fields k) (b : Bool) (x : Heads k n) :
    bitNext e b x (e 2) = cap n (2*(x (e 2)).val) := by simp [bitNext,Function.update]

theorem field_loop_exec (e : Fields k) (s : List Γ') (bits : List Bool) (tail : List Γ')
    (x : Heads k s.length) (h : Aligned s (x (e 0)) (bits.map Γ'.bit ++ Γ'.comma::tail)) :
    ∃ y, While (fun p => digitBit (watch s p (e 0))) (Executes (bitBody e) s) x y ∧
      Aligned s (y (e 0)) (Γ'.comma::tail) ∧
      (y (e 1)).val = min ((x (e 1)).val+(x (e 2)).val*value bits) (s.length+1) ∧
      (∀ j, (∀ i, j ≠ e i) → y j = x j) := by
  induction bits generalizing x with
  | nil =>
    have here := aligned_symbol h
    exact ⟨x,While.stop (by simpa [watch,here,digitBit] using congrArg digitBit here),
      h, by simp [value,min_eq_left (by omega : (x (e 1)).val ≤ s.length+1)], fun _ _ => rfl⟩
  | cons b bs ih =>
    have here := aligned_symbol h
    let z := bitNext e b x
    have hn : Aligned s (z (e 0)) (bs.map Γ'.bit ++ Γ'.comma::tail) := by
      simpa [z] using aligned_next h
    obtain ⟨y,run,hy,ha,keep⟩ := ih z hn
    refine ⟨y,While.more (by simpa [watch,here,digitBit] using congrArg digitBit here)
      (bitBody_exec e s x b here) run,hy,?_,?_⟩
    · rw [ha]
      simp only [z,bitNext_acc,bitNext_weight,cap_val,value,clip_digit]
    · intro j hj
      rw [keep j hj]
      simp [z,bitNext,Function.update,hj]

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function Computability
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def readField (e : Fields k) : Block Γ' k :=
  chain (zero (e 1)) (chain (zero (e 2)) (chain (setStep (e 2) .right)
    (chain (fieldLoop e) (setStep (e 0) .right))))

theorem value_pos (p : PosNum) : value (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [Computability.encodePosNum, value, ih]; omega
  | bit1 p ih => simp [Computability.encodePosNum, value, ih]; omega

theorem value_nat (n : ℕ) : value (Computability.encodeNat n) = n := by
  have h (v : Num) : value (Computability.encodeNum v) = (v : ℕ) := by
    cases v with
    | zero => rfl
    | pos p => exact value_pos p
  simpa [Computability.encodeNat] using h (n : Num)

theorem readField_spec (e : Fields k) (s : List Γ') (x : Heads k s.length) (n : ℕ) (tail : List Γ')
    (h : Aligned s (x (e 0)) (OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat n ++ tail)) :
    ∃ y, Executes (readField e) s x y ∧ Aligned s (y (e 0)) tail ∧
      (y (e 1)).val = min n (s.length+1) ∧ (∀ j, (∀ i, j ≠ e i) → y j = x j) := by
  let u := update (update x (e 1) 0) (e 2) 0
  let v := update u (e 2) (move s.length (u (e 2)) .right)
  have a1 := zero_exec s x (e 1)
  have a2 := zero_exec s (update x (e 1) 0) (e 2)
  have a3 := step_exec s u (e 2) .right
  have hv : Aligned s (v (e 0)) ((Computability.encodeNat n).map Γ'.bit ++ Γ'.comma :: tail) := by
    simpa [v,u,Function.update,OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat,
      List.append_assoc] using h
  obtain ⟨w,aw,hw,ha,keep⟩ := field_loop_exec e s (Computability.encodeNat n) tail v hv
  let y := update w (e 0) (move s.length (w (e 0)) .right)
  refine ⟨y,chain_exec a1 (chain_exec a2 (chain_exec a3 (chain_exec (loop_exec aw)
    (step_exec s w (e 0) .right)))),?_,?_,?_⟩
  · simpa [y] using aligned_next hw
  · simpa [y,v,u,Function.update,move,value_nat] using ha
  · intro j hj
    simp [y,v,u,Function.update,hj,keep j hj]

end RoutingHeads.Imperative
namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

theorem all_of_links {P : α → Prop} (a : α) (p : List α) (ha : P a)
    (h : ∀ e ∈ (a::p).zip p, P e.2) : ∀ b ∈ a::p, P b := by
  induction p generalizing a with
  | nil => simpa using ha
  | cons b p ih =>
    have hb : P b := h (a,b) (by simp)
    have ht : ∀ e ∈ (b::p).zip p, P e.2 := fun e he => h e (by simp [he])
    simpa only [List.forall_mem_cons] using And.intro ha (ih b hb ht)

theorem vertex_lt_order {I : RoutingInput} {p : List ℕ} (h : RoutesDemand I p) :
    ∀ a ∈ p, a < I.order := by
  rcases h with ⟨_,he,d,_,hh,_⟩
  cases p with
  | nil => simp
  | cons a p =>
    have ha : a = d.1.val := by simpa using hh
    refine all_of_links (P:= fun n => n < I.order) a p (ha ▸ d.1.isLt) ?_
    rintro ⟨u,v⟩ huv
    obtain ⟨_,w,_,hw,_⟩ := he u v huv
    exact hw ▸ w.isLt

def clipped (B : ℕ) (ps : List (List ℕ)) := ps.map (List.map (fun a => min a B))

theorem clipped_eq {I : RoutingInput} {ps : List (List ℕ)} {B : ℕ} (hb : I.order ≤ B)
    (h : ∀ p ∈ ps, ∀ a ∈ p, a < I.order) : clipped B ps = ps := by
  unfold clipped
  rw [List.map_congr_left (g:=id) (by
    intro p hp
    change p.map (fun a => min a B) = p
    rw [List.map_congr_left (l:=p) (f:=fun a => min a B) (g:=id) (fun a ha => Nat.min_eq_left (by
      have := h p hp a ha; omega)), List.map_id]), List.map_id]

theorem clipped_feasible {I : RoutingInput} (ps : List (List ℕ)) {B : ℕ} (hb : I.order ≤ B) :
    Feasible I (clipped B ps) ↔ Feasible I ps := by
  constructor
  · intro hf
    have eq := clipped_eq hb (ps:=ps) (by
      intro p hp a ha
      have hmem : p.map (fun a => min a B) ∈ clipped B ps := List.mem_map_of_mem hp
      have hv := vertex_lt_order (hf.1 _ hmem) _ (List.mem_map_of_mem (f:=fun a => min a B) ha)
      omega)
    rwa [eq] at hf
  · intro hf
    rw [clipped_eq hb (fun p hp => vertex_lt_order (hf.1 p hp))]
    exact hf

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

namespace RoutingHeads.Imperative
open Function Computability
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def Preserves (u : Fin k → Prop) (x y : Heads k n) := ∀ j, ¬ u j → y j = x j

def Skips (b : Block Γ' k) (cursor : Fin k) (u : Fin k → Prop) (enc : D → List Γ') : Prop :=
  ∀ s (x : Heads k s.length) a rest, Aligned s (x cursor) (enc a ++ rest) →
    ∃ y, Executes b s x y ∧ Aligned s (y cursor) rest ∧ Preserves u x y

def fwd (i : Fin k) : Block Γ' k := setStep i .right
def skipNumber (i : Fin k) : Block Γ' k :=
  chain (loop (fun v => digitBit (v i)) (fwd i)) (fwd i)

theorem skip_bits (c : Fin k) (bits : List Bool) (s rest : List Γ') (x : Heads k s.length)
    (h : Aligned s (x c) (bits.map Γ'.bit ++ Γ'.comma::rest)) :
    ∃ y, While (fun p => digitBit (watch s p c)) (Executes (fwd c) s) x y ∧
      Aligned s (y c) (Γ'.comma::rest) ∧ Preserves (· = c) x y := by
  induction bits generalizing x with
  | nil =>
    have a := aligned_symbol h
    exact ⟨x, While.stop (by simp [watch,a,digitBit]), h, fun _ _ => rfl⟩
  | cons b bs ih =>
    let z := update x c (move s.length (x c) .right)
    have a := aligned_symbol h
    have hn : Aligned s (z c) (bs.map Γ'.bit ++ Γ'.comma::rest) := by simpa [z] using aligned_next h
    obtain ⟨y,hy,ha,keep⟩ := ih z hn
    refine ⟨y,While.more (by simp [watch,a,digitBit]) (step_exec s x c .right) hy,ha,?_⟩
    intro j hj
    rw [keep j hj]; simp [z,Function.update,hj]

theorem skipNumber_spec (c : Fin k) :
    Skips (skipNumber c) c (· = c) OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat := by
  intro s x n rest h
  obtain ⟨y,hy,ha,keep⟩ := skip_bits c (Computability.encodeNat n) s rest x (by
    simpa [OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat,List.append_assoc] using h)
  refine ⟨_,chain_exec (loop_exec hy) (step_exec s y c .right),?_,?_⟩
  · simpa using aligned_next ha
  · intro j hj; simpa [Function.update,hj] using keep j hj

def counted (i : Fin k) (body : Block Γ' k) :=
  loop (fun v => !isBefore (v i)) (chain body (setStep i .left))

theorem counted_scan {D : Type} (b : Block Γ' k) (c i : Fin k) (u : Fin k → Prop) (enc : D → List Γ')
    (hb : Skips b c u enc) (hc : c ≠ i) (hi : ¬ u i)
    (s : List Γ') (as : List D) (rest : List Γ') (x : Heads k s.length)
    (count : (x i).val = as.length) (input : Aligned s (x c) (as.flatMap enc ++ rest)) :
    ∃ y, While (fun p => !isBefore (watch s p i)) (Executes (chain b (setStep i .left)) s) x y ∧
      Aligned s (y c) rest ∧ Preserves (fun j => u j ∨ j=i) x y := by
  induction as generalizing x with
  | nil =>
    refine ⟨x,While.stop ?_,input,fun _ _ => rfl⟩
    simp only [List.length_nil] at count
    simp [watch,before_read,count]
  | cons a as ih =>
    obtain ⟨y,hy,ha,keep⟩ := hb s x a (as.flatMap enc ++ rest) (by simpa [List.append_assoc] using input)
    let z := update y i (move s.length (y i) .left)
    have cy : y i = x i := keep i hi
    have cz : (z i).val = as.length := by simp [z,move,cy,count]
    obtain ⟨w,hw,wa,retain⟩ := ih z cz (by simpa [z,Function.update,hc] using ha)
    refine ⟨w,While.more ?_ (chain_exec hy (step_exec s y i .left)) hw,wa,?_⟩
    · change (!isBefore (readAt s (x i))) = true
      rw [before_read,count]; simp
    · intro j hj
      have h1 : ¬ u j := fun h => hj (Or.inl h)
      have h2 : j ≠ i := fun h => hj (Or.inr h)
      rw [retain j hj]
      simpa [z,Function.update,h2] using keep j h1

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function Computability
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def frame (enc : D → List Γ') (xs : List D) :=
  OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat xs.length ++ xs.flatMap enc

def skipFrame (e : Fields k) (b : Block Γ' k) : Block Γ' k :=
  chain (readField e) (counted (e 1) b)

theorem fields_fit (enc : D → List Γ') (nonempty : ∀ d, 0 < (enc d).length) (xs : List D) :
    xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have h := nonempty d
    omega

theorem frame_count_fits {enc : D → List Γ'} (hn : ∀ a, 0 < (enc a).length)
    {s : List Γ'} {p : Fin (s.length+2)} {xs : List D} {rest : List Γ'}
    (h : Aligned s p (frame enc xs ++ rest)) : xs.length ≤ s.length := by
  obtain ⟨pre,hpre,_⟩ := h
  have h := fields_fit enc hn xs
  rw [hpre]
  simp only [frame,List.length_append]
  omega

theorem skipFrame_spec {D : Type} (e : Fields k) (b : Block Γ' k) (u : Fin k → Prop) (enc : D → List Γ')
    (hb : Skips b (e 0) u enc) (hc : ¬ u (e 1)) (hn : ∀ a, 0 < (enc a).length) :
    Skips (skipFrame e b) (e 0) (fun j => u j ∨ ∃ r, j=e r) (frame enc) := by
  intro s x xs rest h
  have fit := frame_count_fits hn h
  obtain ⟨y,hy,ha,hm,keep⟩ := readField_spec e s x xs.length (xs.flatMap enc ++ rest)
    (by simpa [frame,List.append_assoc] using h)
  have cnt : (y (e 1)).val = xs.length := hm.trans (min_eq_left (by omega))
  obtain ⟨z,hz,ha',keep'⟩ := counted_scan b (e 0) (e 1) u enc hb (by simp) hc s xs rest y cnt ha
  refine ⟨z, chain_exec hy (loop_exec hz),ha',?_⟩
  intro j hj
  have hclean : ∀ r, j ≠ e r := fun r hr => hj (Or.inr ⟨r,hr⟩)
  have hu : ¬ u j := fun h => hj (Or.inl h)
  exact (keep' j (fun h => h.elim hu (hclean 1))).trans (keep j hclean)

theorem skip_path_spec (e : Fields k) : Skips (skipFrame e (skipNumber (e 0))) (e 0)
    (fun j => j=e 0 ∨ ∃ r, j=e r)
    (frame OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat) := by
  exact skipFrame_spec e _ _ _ (skipNumber_spec (e 0)) (by simp)
    (fun n => by simp [OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat])

end RoutingHeads.Imperative
namespace RoutingHeads.Imperative
open Function Computability

def skip : Block A k := stride idle
theorem skip_exec (s : List A) (x : Heads k s.length) : Executes (skip (k:=k)) s x x := action_exec _ s x

def mark (o : Fin k) (b : Bool) : Block A k :=
  chain (zero o) (if b then setStep o .right else skip)
theorem mark_exec (s : List A) (x : Heads k s.length) (o : Fin k) (b : Bool) :
    Executes (mark o b) s x (update x o (cap s.length b.toNat)) := by
  cases b with
  | false =>
    apply change_result (chain_exec (zero_exec s x o) (skip_exec s _))
    rfl
  | true =>
    apply change_result (chain_exec (zero_exec s x o) (step_exec s _ o .right))
    funext j; by_cases h : j=o <;> simp [Function.update,h,move,cap]

def relLoop (a b : Fin k) : Block A k :=
  repeatUntil (fun v => !isBefore (v a) && !isBefore (v b))
    (fun i => if i=a ∨ i=b then .left else .stay)

def relRemainder (x : Heads k n) (a b : Fin k) : Heads k n :=
  update (update x a (cap n ((x a).val-(x b).val))) b (cap n ((x b).val-(x a).val))

theorem sub_smaller (a b n : ℕ) (ha : a ≤ n) :
    min (a-b) n = a-min a b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,min_eq_left h,Nat.sub_self,min_eq_left (Nat.zero_le _)]
  · rw [min_eq_right h,min_eq_left (by omega : a-b ≤ n)]

theorem compare_marks (a b n : ℕ) (m : Bool) :
    (decide (min (a-b) (n+1) = 0) && (decide (min (b-a) (n+1) = 0) == m)) =
      (if m then decide (a=b) else decide (a<b)) := by
  rcases lt_trichotomy a b with h | h | h
  · have x : a-b=0 := by omega
    have y : min (b-a) (n+1) ≠ 0 := by omega
    cases m <;> simp [x,y,h,h.ne]
  · subst b; cases m <;> simp
  · have x : b-a=0 := by omega
    have y : min (a-b) (n+1) ≠ 0 := by omega
    cases m <;> simp [x,y,h.ne',Nat.not_lt_of_ge h.le]

theorem relLoop_exec (s : List A) (x : Heads k s.length) (a b : Fin k) (hne : a ≠ b) :
    Executes (relLoop a b) s x (relRemainder x a b) := by
  let d : Moves k := fun i => if i=a ∨ i=b then .left else .stay
  let t := min (x a).val (x b).val
  have hm : ∀ j < t, (!isBefore (watch s ((fun p => advance p d)^[j] x) a) &&
      !isBefore (watch s ((fun p => advance p d)^[j] x) b)) = true := by
    intro j hj
    have h1 : (x a).val-j ≠ 0 := by dsimp [t] at hj; omega
    have h2 : (x b).val-j ≠ 0 := by dsimp [t] at hj; omega
    simp only [watch,before_read,stride_val,d,eq_self,or_true,true_or,if_true]
    simp [h1,h2]
  have he : (!isBefore (watch s ((fun p => advance p d)^[t] x) a) &&
      !isBefore (watch s ((fun p => advance p d)^[t] x) b)) = false := by
    by_cases h : (x a).val ≤ (x b).val
    · simp only [watch,before_read,stride_val,d,eq_self,or_true,true_or,if_true]
      simp [t,min_eq_left h]
    · simp only [watch,before_read,stride_val,d,eq_self,or_true,true_or,if_true]
      simp [t,min_eq_right (by omega : (x b).val ≤ (x a).val)]
  apply change_result (repeat_exec s _ d t x hm he)
  funext j
  apply Fin.ext
  rw [stride_val]
  by_cases ja : j=a
  · subst j; simp [relRemainder,Function.update,d,cap,t,hne, sub_smaller _ _ _ (by omega : (x a).val ≤ s.length+1)]
  by_cases jb : j=b
  · subst j; simp [relRemainder,Function.update,d,cap,t, hne.symm,min_comm (x a).val (x b).val,
      sub_smaller _ _ _ (by omega : (x b).val ≤ s.length+1)]
  simp [relRemainder,Function.update,d,ja,jb]

def compare (r : Fin 6 ↪ Fin k) (eqMode : Bool) : Block A k :=
  chain (copy (r 0) (r 2) (r 4)) (chain (copy (r 1) (r 3) (r 4)) (chain (relLoop (r 2) (r 3))
    (branch (fun v => isBefore (v (r 2)) && (isBefore (v (r 3)) == eqMode)) (mark (r 5) true) (mark (r 5) false))))

theorem compare_exec (r : Fin 6 ↪ Fin k) (mode : Bool) (s : List A) (x : Heads k s.length) :
    ∃ y, Executes (compare r mode) s x y ∧
      (y (r 5)).val = (if mode then decide ((x (r 0)).val = (x (r 1)).val)
        else decide ((x (r 0)).val < (x (r 1)).val)).toNat ∧
      Preserves (fun j => ∃ i : Fin 6, 2 ≤ i.val ∧ j=r i) x y := by
  let u := update (update x (r 2) (x (r 0))) (r 4) 0
  let v := update (update u (r 3) (u (r 1))) (r 4) 0
  let z := relRemainder v (r 2) (r 3)
  let test := fun view : Views A k => isBefore (view (r 2)) && (isBefore (view (r 3)) == mode)
  let b := test (watch s z)
  have hbranch : Executes (branch test (mark (r 5) true) (mark (r 5) false)) s z
      (update z (r 5) (cap s.length b.toNat)) := by
    apply branch_exec
    cases hb : test (watch s z) <;> simp [b,hb] <;> exact mark_exec _ _ _ _
  refine ⟨_,chain_exec (copy_exec s x _ _ _ (by simp) (by simp) (by simp))
    (chain_exec (copy_exec s u _ _ _ (by simp) (by simp) (by simp))
      (chain_exec (relLoop_exec s v (r 2) (r 3) (by simp)) hbranch)),?_,?_⟩
  · have key : b = (if mode then decide ((x (r 0)).val=(x (r 1)).val)
        else decide ((x (r 0)).val<(x (r 1)).val)) := by
      simpa only [b,test,watch,before_read] using
        (show (decide ((z (r 2)).val=0) && (decide ((z (r 3)).val=0) == mode)) = _ by
          simpa [z,relRemainder,u,v,Function.update,cap] using
            compare_marks (x (r 0)).val (x (r 1)).val s.length mode)
    rw [update_self,cap_val,←key]
    cases b <;> simp
  · intro j hj
    have h2 : j ≠ r 2 := fun h => hj ⟨2,by decide,h⟩
    have h3 : j ≠ r 3 := fun h => hj ⟨3,by decide,h⟩
    have h4 : j ≠ r 4 := fun h => hj ⟨4,by decide,h⟩
    have h5 : j ≠ r 5 := fun h => hj ⟨5,by decide,h⟩
    simp [z,relRemainder,u,v,Function.update,h2,h3,h4,h5]

end RoutingHeads.Imperative
namespace RoutingHeads.Expressions
open Imperative Function

abbrev Bound (s : List A) := Fin (s.length+2)
abbrev Val (dat : D → List A) (I : Type) := ∀ d, (I → Bound (dat d)) → Bound (dat d)

/-- Input registers may coincide. The disjoint private bank includes the designated answer. -/
structure Recipe {A D : Type} (dat : D → List A) (I : Type) (f : Val dat I) where
  W : Type
  [finiteW : Fintype W]
  build : ∀ {k}, (I → Fin k) → (Option W ↪ Fin k) → Block A k
  correct : ∀ {k} (args : I → Fin k) (bank : Option W ↪ Fin k)
    (fresh : ∀ i w, args i ≠ bank w) (d : D) (x : Heads k (dat d).length),
    ∃ y, Executes (build args bank) (dat d) x y ∧ y (bank none) = f d (x ∘ args) ∧
      ∀ j, (∀ w, j ≠ bank w) → y j = x j

instance {A D : Type} {dat : D → List A} {I : Type} {f : Val dat I} (r : Recipe dat I f) : Fintype r.W := r.finiteW

def firstBank (bank : Option (Option U ⊕ V) ↪ Fin k) : Option U ↪ Fin k where
  toFun u := bank (some (.inl u))
  inj' := fun _ _ h => Sum.inl.inj (Option.some.inj (bank.injective h))
def lastSlot : Option V → Option (Option U ⊕ V)
  | none => none
  | some v => some (.inr v)
def lastBank (bank : Option (Option U ⊕ V) ↪ Fin k) : Option V ↪ Fin k where
  toFun v := bank (lastSlot v)
  inj' := by
    intro u v h; have h' := bank.injective h
    cases u <;> cases v <;> simpa [lastSlot] using h'
def extendArg (a : I → J) (v : J) : Option I → J
  | none => v
  | some i => a i

def bind {dat : D → List A} {f : Val dat I} {g : Val dat (Option I)}
    (p : Recipe dat I f) (q : Recipe dat (Option I) g) :
    Recipe dat I (fun d x => g d (extendArg x (f d x))) where
  W := Option p.W ⊕ q.W
  build := fun a w => chain (p.build a (firstBank w))
    (q.build (extendArg a (firstBank w none)) (lastBank w))
  correct := by
    intro k a w fr d x
    have free1 : ∀ i z, a i ≠ firstBank w z := fun i z => fr i (some (.inl z))
    obtain ⟨y,hp,hy,py⟩ := p.correct a (firstBank w) free1 d x
    have free2 : ∀ i z, extendArg a (firstBank w none) i ≠ lastBank w z := by
      intro i z
      cases i with
      | some i => exact fr i (lastSlot z)
      | none =>
        intro h
        have hh := w.injective h
        cases z <;> simp [lastSlot] at hh
    obtain ⟨z,hq,hz,pz⟩ := q.correct _ (lastBank w) free2 d y
    refine ⟨z,chain_exec hp hq,?_,?_⟩
    · change z (lastBank w none) = _
      rw [hz]
      congr 1
      funext i
      cases i with
      | none => exact hy
      | some i => exact py _ (free1 i)
    · intro i fi
      exact (pz i (fun z => fi (lastSlot z))).trans (py i (fun z => fi (some (.inl z))))

def project {dat : D → List A} (i : I) : Recipe dat I (fun _ x => x i) where
  W := Unit
  build := fun a w => copy (a i) (w none) (w (some ()))
  correct := by
    intro k a w fr d x
    have h := copy_exec (dat d) x (a i) (w none) (w (some ())) (fr _ _) (fr _ _) (by simp)
    refine ⟨_,h,?_,?_⟩
    · simp [Function.update]
    · intro j fj; simp [Function.update,fj]

end RoutingHeads.Expressions
namespace OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector
def elem (p : List ℕ) (i : ℕ) := p[i]?.getD 0
def edge (p : List ℕ) (i : ℕ) : ℕ × ℕ := (elem p i,elem p (i+1))

theorem edge_membership (p : List ℕ) (e : ℕ × ℕ) :
    e ∈ p.zip p.tail ↔ ∃ i, i+1 < p.length ∧ edge p i = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,he⟩
    simp [List.length_zip] at hi
    have hi' : i+1 < p.length := by omega
    refine ⟨i,hi',?_⟩
    rw [←he]
    simp [edge,elem,List.getElem_zip,List.getElem_tail,List.getElem?_eq_getElem,
      show i < p.length by omega,hi']
  · rintro ⟨i,hi,rfl⟩
    have hz : i < (p.zip p.tail).length := by simp [List.length_zip]; omega
    refine ⟨i,hz,?_⟩
    simp [edge,elem,List.getElem_zip,List.getElem_tail,List.getElem?_eq_getElem,
      show i < p.length by omega,hi]

def pathTest (I : RoutingInput) (p : List ℕ) : Prop :=
  (∀ i j, i < j → j < p.length → elem p i ≠ elem p j) ∧
  (∀ i, i+1 < p.length → arc I (elem p i) (elem p (i+1)) = true) ∧
  (0 < p.length ∧ ∃ j, ∃ hj : j < I.demands.length,
    elem p 0 = I.demands[j].1.val ∧ elem p (p.length-1) = I.demands[j].2.val)

theorem pathTest_iff (I : RoutingInput) (p : List ℕ) : pathTest I p ↔ RoutesDemand I p := by
  unfold pathTest RoutesDemand
  apply and_congr
  · change _ ↔ List.Pairwise (· ≠ ·) p
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij; simpa [elem, List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h i j hij hj
    · intro h i j hij hj
      have hi : i < p.length := by omega
      simpa [elem,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h i j hi hj hij
  · apply and_congr
    · constructor
      · intro h a b hab
        obtain ⟨i,hi,eq⟩ := (edge_membership _ _).1 hab
        apply (arc_iff I a b).1
        rw [← show (edge p i).1 = a from congrArg Prod.fst eq, ← show (edge p i).2 = b from congrArg Prod.snd eq]
        exact h i hi
      · intro h i hi
        exact (arc_iff _ _ _).2 (h _ _ ((edge_membership p (edge p i)).2 ⟨i,hi,rfl⟩))
    · cases p with
      | nil => simp
      | cons a ps =>
        have ht : ps.length+1-1 < (a::ps).length := by simp
        simp only [List.head?_eq_getElem?,List.getLast?_eq_getElem?,
          Option.some.injEq,List.getElem?_cons_zero,List.length_cons,Nat.zero_lt_succ,true_and,elem,
          Option.getD_some]
        constructor
        · rintro ⟨j,hj,ea,eb⟩
          refine ⟨_,List.getElem_mem hj,ea,?_⟩
          rw [List.getElem?_eq_getElem ht] at eb ⊢; exact congrArg some eb
        · rintro ⟨d,hd,ea,eb⟩
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
          refine ⟨j,hj,ea,?_⟩
          rw [List.getElem?_eq_getElem ht] at eb ⊢; exact Option.some.inj eb

def separateTest (p q : List ℕ) : Prop :=
  ∀ i j, i+1 < p.length → j+1 < q.length → edge p i ≠ edge q j ∧ (edge p i).swap ≠ edge q j

theorem separateTest_iff (p q : List ℕ) : separateTest p q ↔ Disjoint (pathEdges p) (pathEdges q) := by
  rw [← separate_iff, separate, List.all_eq_true]
  simp only [decide_eq_true_eq,edge_membership]
  constructor
  · rintro h e ⟨i,hi,rfl⟩
    exact ⟨fun ⟨j,hj,he⟩ => (h i j hi hj).1 he.symm, fun ⟨j,hj,he⟩ => (h i j hi hj).2 he.symm⟩
  · intro h i j hi hj
    have he := h (edge p i) ⟨i,hi,rfl⟩
    exact ⟨fun eq => he.1 ⟨j,hj,eq.symm⟩,fun eq => he.2 ⟨j,hj,eq.symm⟩⟩

def arrayTest (I : RoutingInput) (ps : List (List ℕ)) : Prop :=
  (∀ i, ∀ hi : i < ps.length, pathTest I ps[i]) ∧
  (∀ i j, ∀ hi : i < ps.length, ∀ hj : j < ps.length, i < j → separateTest ps[i] ps[j])

theorem arrayTest_iff (I : RoutingInput) (ps : List (List ℕ)) : arrayTest I ps ↔ Feasible I ps := by
  simp only [arrayTest,Feasible,List.pairwise_iff_getElem,pathTest_iff,separateTest_iff]
  apply and_congr_left; intro _
  constructor
  · intro h p hp; obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp; exact h i hi
  · intro h i hi; exact h _ (List.getElem_mem hi)

end OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.Selector

namespace RoutingHeads.Expressions
open Imperative Function

def lit (s : List A) (b : Bool) : Bound s := cap s.length b.toNat
@[simp] theorem lit_val (s : List A) (b : Bool) : (lit s b).val = b.toNat := by
  cases b <;> simp [lit,cap]
@[simp] theorem before_lit (s : List A) (b : Bool) : isBefore (readAt s (lit s b)) = !b := by
  cases b <;> simp

def counter (bank : Option (Option W) ↪ Fin k) := bank (some none)
def testBank (bank : Option (Option W) ↪ Fin k) : Option W ↪ Fin k where
  toFun
    | none => bank none
    | some i => bank (some (some i))
  inj' := by
    rintro (_ | i) (_ | j) h <;> simpa using bank.injective h

theorem separate_counter (bank : Option (Option W) ↪ Fin k) (v : Option W) :
    counter bank ≠ testBank bank v := by
  cases v with
  | none => intro h; have hh : some none = (none : Option (Option W)) := bank.injective h; cases hh
  | some v => intro h; have hh : (none : Option W) = some v := Option.some.inj (bank.injective h); cases hh

def searchCond (ctr out : Fin k) (v : Views A k) :=
  !isAfter (v ctr) && isBefore (v out)

def searchBody (ctr : Fin k) (p : Block A k) := chain (setStep ctr .right) p

def probeExists (s : List A) (start : Bound s) (P : Bound s → Bool) : Bool :=
  (List.finRange (s.length+2)).any fun j => decide (start.val ≤ j.val) && P j

theorem probe_spec (s : List A) (a : Bound s) (P : Bound s → Bool) :
    probeExists s a P = true ↔ ∃ j, a.val ≤ j.val ∧ P j = true := by simp [probeExists,List.any_eq_true]
theorem probe_yes (s : List A) (a : Bound s) (P : Bound s → Bool) (h : P a = true) :
    probeExists s a P = true := (probe_spec s a P).2 ⟨a,le_rfl,h⟩
theorem probe_last (s : List A) (a : Bound s) (P : Bound s → Bool)
    (hl : a.val = s.length+1) : probeExists s a P = P a := by
  apply Bool.eq_iff_iff.mpr
  rw [probe_spec]
  constructor
  · rintro ⟨j,hj,hp⟩
    have he : j = a := Fin.ext (by omega)
    simpa [he] using hp
  · exact fun h => ⟨a,le_rfl,h⟩

theorem probe_next (s : List A) (a : Bound s) (P : Bound s → Bool)
    (h : P a = false) (hn : a.val < s.length+1) :
    probeExists s a P = probeExists s (move s.length a .right) P := by
  apply Bool.eq_iff_iff.mpr
  rw [probe_spec,probe_spec]
  have hm : (move s.length a .right).val = a.val+1 := min_eq_left (by omega)
  constructor
  · rintro ⟨j,hj,hp⟩
    have hne : j.val ≠ a.val := fun eq => by
      have jj : j=a := Fin.ext eq
      simp [jj,h] at hp
    exact ⟨j,by omega,hp⟩
  · rintro ⟨j,hj,hp⟩; exact ⟨j,by omega,hp⟩

theorem search_loop (s : List A) (ctr out : Fin k) (b : Block A k) (P : Bound s → Bool)
    (stable : Heads k s.length → Prop) (U : Fin k → Prop) (hu : U ctr)
    (progress : ∀ x : Heads k s.length, stable x → (x ctr).val < s.length+1 →
      ∃ y, Executes (searchBody ctr b) s x y ∧ y ctr = move s.length (x ctr) .right ∧
        y out = lit s (P (y ctr)) ∧ stable y ∧ Preserves U x y)
    (fuel : ℕ) (x : Heads k s.length) (hstable : stable x) (hval : x out = lit s (P (x ctr)))
    (hf : s.length+1-(x ctr).val = fuel) :
    ∃ y, While (fun p => searchCond ctr out (watch s p)) (Executes (searchBody ctr b) s) x y ∧
      y out = lit s (probeExists s (x ctr) P) ∧ Preserves U x y := by
  induction fuel generalizing x with
  | zero =>
    have hl : (x ctr).val = s.length+1 := by omega
    refine ⟨x,While.stop ?_,?_,fun _ _ => rfl⟩
    · simp [searchCond,watch,after_read,hl]
    · rw [probe_last s _ P hl]; exact hval
  | succ n ih =>
    have hn : (x ctr).val < s.length+1 := by omega
    cases hc : P (x ctr) with
    | true =>
      refine ⟨x,While.stop ?_,?_,fun _ _ => rfl⟩
      · simp [searchCond,watch,hval,hc]
      · simpa [probe_yes s _ P hc,hc] using hval
    | false =>
      obtain ⟨z,hz,hm,hb,hs,hpres⟩ := progress x hstable hn
      have zn : (z ctr).val = (x ctr).val+1 := by rw [hm]; exact min_eq_left (by omega)
      obtain ⟨y,hy,ho,yp⟩ := ih z hs hb (by omega)
      refine ⟨y,While.more ?_ hz hy,?_,fun j h => (yp _ h).trans (hpres _ h)⟩
      · simp [searchCond,watch,hval,hc,after_read,hn.ne]
      · rwa [probe_next s _ P hc hn,←hm]

end RoutingHeads.Expressions
namespace RoutingHeads.Expressions
open Imperative Function

abbrev Predicate (dat : D → List A) (I : Type) := ∀ d, (I → Bound (dat d)) → Bool
abbrev BRecipe (dat : D → List A) (I : Type) (P : Predicate dat I) :=
  Recipe dat I (fun d x => lit (dat d) (P d x))

def existsTest {dat : D → List A} {P : Predicate dat (Option I)} (p : BRecipe dat (Option I) P) :
    BRecipe dat I (fun d x => probeExists (dat d) 0 fun j => P d (extendArg x j)) where
  W := Option p.W
  build := fun a w =>
    let c := counter w
    let b := p.build (extendArg a c) (testBank w)
    chain (zero c) (chain b (loop (searchCond c (w none)) (searchBody c b)))
  correct := by
    intro k a w fr d x
    let s := dat d
    let c := counter w
    let b := p.build (extendArg a c) (testBank w)
    let pred := fun j => P d (extendArg (x ∘ a) j)
    let stable := fun z : Heads k s.length => ∀ i, z (a i) = x (a i)
    let U := fun j => ∃ t, j=w t
    have ftest : ∀ i t, extendArg a c i ≠ testBank w t := by
      intro i t
      cases i with
      | none => exact separate_counter w t
      | some i => cases t with
        | none => exact fr i none
        | some t => exact fr i (some (some t))
    have eval (z : Heads k s.length) (hz : stable z) :
        ∃ u, Executes b s z u ∧ u c = z c ∧ u (w none) = lit s (pred (u c)) ∧
          stable u ∧ Preserves U z u := by
      obtain ⟨u,hu,ho,keep⟩ := p.correct _ _ ftest d z
      have hc : u c = z c := keep _ (separate_counter w)
      refine ⟨u,hu,hc,?_,?_,?_⟩
      · change u (testBank w none) = _
        rw [ho,hc]
        congr 2
        funext i
        cases i with
        | none => rfl
        | some i => exact hz i
      · exact fun i => (keep _ (ftest (some i))).trans (hz i)
      · intro j hj
        apply keep
        intro t h
        cases t with
        | none => exact hj ⟨none,h⟩
        | some t => exact hj ⟨some (some t),h⟩
    have progress (z : Heads k s.length) (hz : stable z) (_ : (z c).val < s.length+1) :
        ∃ y, Executes (searchBody c b) s z y ∧ y c = move s.length (z c) .right ∧
          y (w none) = lit s (pred (y c)) ∧ stable y ∧ Preserves U z y := by
      let a' := update z c (move s.length (z c) .right)
      have hs : stable a' := by
        intro i; simpa [a', Function.update,fr i (some none),c,counter] using hz i
      obtain ⟨u,hu,hc,ho,hst,keep⟩ := eval a' hs
      refine ⟨u,chain_exec (step_exec s z c .right) hu,by simpa [a'] using hc,ho,hst,?_⟩
      intro j hj
      have hj' : j≠c := fun h => hj ⟨some none,h⟩
      simpa [a',Function.update,hj'] using keep j hj
    let z := update x c 0
    have hz : stable z := by
      intro i; simp [z,c,counter,Function.update,fr i (some none)]
    obtain ⟨u,hu,hc,ho,hs,keep⟩ := eval z hz
    obtain ⟨y,hy,ye,yk⟩ := search_loop s c (w none) b pred stable U ⟨some none,rfl⟩ progress _ u hs ho rfl
    refine ⟨y,chain_exec (zero_exec s x c) (chain_exec hu (loop_exec hy)),?_,?_⟩
    · simpa [hc,z] using ye
    · intro j hj
      have hU : ¬ U j := fun ⟨i,hi⟩ => hj i hi
      have hj' : j≠c := hj (some none)
      exact (yk j hU).trans ((keep j hU).trans (by simp [z,Function.update,hj']))

end RoutingHeads.Expressions
namespace RoutingHeads.Expressions
open Imperative Function

def reindex {dat : D → List A} {f : Val dat I} (p : Recipe dat I f) (m : I → J) :
    Recipe dat J (fun d x => f d (x ∘ m)) where
  W := p.W
  build := fun a w => p.build (a ∘ m) w
  correct := fun a w fr d x => p.correct _ w (fun i t => fr (m i) t) d x

def fromView {dat : D → List A} (test : (I → Symbol A) → Bool) :
    BRecipe dat I (fun d x => test (fun i => readAt (dat d) (x i))) where
  W := Empty
  build := fun a w => branch (fun v => test (v ∘ a)) (mark (w none) true) (mark (w none) false)
  correct := by
    intro k a w fr d x
    let b := test (watch (dat d) x ∘ a)
    have h := mark_exec (dat d) x (w none) b
    refine ⟨update x (w none) (cap (dat d).length b.toNat),?_,?_,?_⟩
    · apply branch_exec
      change (if b then _ else _)
      cases e : b <;> simpa [e] using h
    · rw [update_self]; rfl
    · intro j hj; simp [Function.update,hj]

def neg {dat : D → List A} {P : Predicate dat I} (p : BRecipe dat I P) :
    BRecipe dat I (fun d x => !(P d x)) := by
  let t : (Option I → Symbol A) → Bool := fun v => isBefore (v none)
  have h := bind p (fromView (dat:=dat) t)
  simpa only [BRecipe,t,extendArg,before_lit] using h

def combine {dat : D → List A} {P Q : Predicate dat I} (p : BRecipe dat I P) (q : BRecipe dat I Q)
    (op : Bool → Bool → Bool) : BRecipe dat I (fun d x => op (P d x) (Q d x)) := by
  let test : (Option (Option I) → Symbol A) → Bool :=
    fun v => op (!isBefore (v (some none))) (!isBefore (v none))
  have h := bind p (bind (reindex q some) (fromView (dat:=dat) test))
  simpa only [BRecipe,test,extendArg,Function.comp_def,before_lit,Bool.not_not] using h

noncomputable def closed [Fintype A] {dat : D → List A} (P : D → Bool)
    (p : BRecipe dat Empty (fun d _ => P d)) :
    Turing.TM2ComputableInPolyTime (fun d => marked (dat d)) (fun b => [Scan.bitSymbol (A:=A) b]) P := by
  let w : Option p.W ↪ Fin (Fintype.card p.W + 1) :=
    (Fintype.equivFinOfCardEq (by simp)).toEmbedding
  let args : Empty → Fin (Fintype.card p.W + 1) := Empty.elim
  apply verifyBlock dat P (p.build args w) (fun v => !isBefore (v (w none)))
  intro d
  obtain ⟨y,h,ho,_⟩ := p.correct args w (fun i => i.elim) d (fun _ => 0)
  exact ⟨y,h,by simp [watch,ho]⟩

end RoutingHeads.Expressions
namespace RoutingHeads.Imperative
open Function Computability

inductive Span (s : List Γ') : Fin (s.length+2) → List Bool → Fin (s.length+2) → Prop where
  | stop (p) : digitBit (readAt s p) = false → Span s p [] p
  | bit (p) (b) {bs q} : readAt s p = .letter (.bit b) →
      Span s (move s.length p .right) bs q → Span s p (b::bs) q

theorem Span.unique {s : List Γ'} {p q q' : Fin (s.length+2)} {bs bs' : List Bool}
    (h : Span s p bs q) (g : Span s p bs' q') : bs = bs' ∧ q = q' := by
  induction h generalizing bs' q' with
  | stop p hs =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | bit _ _ hb _ => simp [hb,digitBit] at hs
  | bit p b hb ht ih =>
    cases g with
    | stop _ hs => simp [hb,digitBit] at hs
    | bit _ b' hb' ht' =>
      have he : b=b' := by simpa [hb] using hb'
      obtain ⟨h1,h2⟩ := ih ht'
      exact ⟨by simp [he,h1],h2⟩

theorem span_exists (s : List Γ') (fuel : ℕ) (p : Fin (s.length+2))
    (hf : s.length+1-p.val = fuel) : ∃ z : List Bool × Fin (s.length+2), Span s p z.1 z.2 := by
  induction fuel generalizing p with
  | zero =>
    have hp : p.val=s.length+1 := by omega
    have he : readAt s p = .after := by
      rw [read_formula]; simp [hp]
    exact ⟨([],p),.stop p (by simp [he,digitBit])⟩
  | succ n ih =>
    by_cases h : ∃ b, readAt s p = .letter (.bit b)
    · obtain ⟨b,hb⟩ := h
      have hn : p.val+1 ≤ s.length+1 := by omega
      obtain ⟨⟨bs,q⟩,h⟩ := ih (move s.length p .right) (by
        change s.length+1-min (p.val+1) (s.length+1) = n; rw [min_eq_left hn]; omega)
      exact ⟨(b::bs,q),.bit p b hb h⟩
    · refine ⟨([],p),.stop p ?_⟩
      cases he : readAt s p with
      | before | after => rfl
      | letter a =>
        cases a with
        | bit b => exact (h ⟨b,he⟩).elim
        | _ => rfl

noncomputable def token (s : List Γ') (p : Fin (s.length+2)) :=
  Classical.choose (span_exists s _ p rfl)
theorem token_span (s : List Γ') (p : Fin (s.length+2)) : Span s p (token s p).1 (token s p).2 :=
  Classical.choose_spec (span_exists s _ p rfl)

noncomputable def nextToken (s : List Γ') (p : Fin (s.length+2)) :=
  move s.length (token s p).2 .right
noncomputable def tokenValue (s : List Γ') (p : Fin (s.length+2)) :=
  cap s.length (value (token s p).1)

theorem span_canonical (s : List Γ') (bs : List Bool) (tail : List Γ') (p : Fin (s.length+2))
    (h : Aligned s p (bs.map Γ'.bit ++ Γ'.comma::tail)) :
    ∃ q, Span s p bs q ∧ Aligned s q (Γ'.comma::tail) := by
  induction bs generalizing p with
  | nil => exact ⟨p,.stop _ (by simp [aligned_symbol h,digitBit]),h⟩
  | cons b bs ih =>
    obtain ⟨q,hs,hq⟩ := ih _ (aligned_next h)
    exact ⟨q,.bit p b (aligned_symbol h) hs,hq⟩

theorem token_original {s : List Γ'} {p : Fin (s.length+2)} {n : ℕ} {tail : List Γ'}
    (h : Aligned s p (OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat n ++ tail)) :
    tokenValue s p = cap s.length n ∧ Aligned s (nextToken s p) tail := by
  obtain ⟨q,hs,hq⟩ := span_canonical s (Computability.encodeNat n) tail p (by
    simpa [OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat,List.append_assoc] using h)
  obtain ⟨hb,he⟩ := (token_span s p).unique hs
  exact ⟨by simp [tokenValue,hb,value_nat], by simpa [nextToken,he] using aligned_next hq⟩

theorem span_loop (e : Fields k) (s : List Γ') {p q : Fin (s.length+2)} {bs : List Bool}
    (hs : Span s p bs q) (x : Heads k s.length) (hx : x (e 0)=p) :
    ∃ y, While (fun p => digitBit (watch s p (e 0))) (Executes (bitBody e) s) x y ∧
      y (e 0)=q ∧ (y (e 1)).val = min ((x (e 1)).val+(x (e 2)).val*value bs) (s.length+1) ∧
      (∀ j, (∀ i, j ≠ e i) → y j = x j) := by
  induction hs generalizing x with
  | stop p hh =>
    exact ⟨x,While.stop (by simpa [watch,hx] using hh),hx,
      by simp [value,min_eq_left (by omega : (x (e 1)).val ≤ s.length+1)], fun _ _ => rfl⟩
  | bit p b hb _ ih =>
    let z := bitNext e b x
    obtain ⟨y,hy,hc,ha,keep⟩ := ih z (by simp [z,hx])
    refine ⟨y,While.more (by simp [watch,hx,hb,digitBit])
      (bitBody_exec e s x b (hx ▸ hb)) hy,hc,?_,?_⟩
    · rw [ha]; simp only [z,bitNext_acc,bitNext_weight,cap_val,value,clip_digit]
    · intro j hj; rw [keep j hj]; simp [z,bitNext,Function.update,hj]

theorem readField_total (e : Fields k) (s : List Γ') (x : Heads k s.length) :
    ∃ y, Executes (readField e) s x y ∧ y (e 0) = nextToken s (x (e 0)) ∧
      y (e 1) = tokenValue s (x (e 0)) ∧ (∀ j, (∀ i, j ≠ e i) → y j = x j) := by
  let u := update (update x (e 1) 0) (e 2) 0
  let v := update u (e 2) (move s.length (u (e 2)) .right)
  have h := token_span s (x (e 0))
  obtain ⟨w,hw,hc,ha,keep⟩ := span_loop e s h v (by simp [v,u,Function.update])
  let y := update w (e 0) (move s.length (w (e 0)) .right)
  refine ⟨y,chain_exec (zero_exec s x (e 1)) (chain_exec (zero_exec s _ (e 2))
    (chain_exec (step_exec s u (e 2) .right) (chain_exec (loop_exec hw) (step_exec s w (e 0) .right)))),?_,?_,?_⟩
  · simp [y,nextToken,hc]
  · apply Fin.ext; simpa [y,v,u,Function.update,move,tokenValue,cap] using ha
  · intro j hj; simp [y,v,u,Function.update,hj,keep j hj]

end RoutingHeads.Imperative
namespace RoutingHeads.Expressions
open Imperative Function Computability

def work (w : Option (Fin n) ↪ Fin k) : Fin n ↪ Fin k where
  toFun i := w (some i)
  inj' := fun _ _ h => Option.some.inj (w.injective h)

def tokenOp (after : Bool) {dat : D → List Γ'} (idx : I) :
    Recipe dat I (fun d x => (if after then nextToken else tokenValue) (dat d) (x idx)) where
  W := Fin 5
  build := fun a w =>
    let e := work w
    chain (copy (a idx) (e 0) (e 4)) (chain (readField e) (copy (e (if after then 0 else 1)) (w none) (e 4)))
  correct := by
    intro k a w fr d x
    let e := work w
    let u := update (update x (e 0) (x (a idx))) (e 4) 0
    have h1 := copy_exec (dat d) x (a idx) (e 0) (e 4) (fr _ _) (fr _ _) (by simp [e])
    obtain ⟨v,hr,hn,hv,keep⟩ := readField_total e (dat d) u
    let t : Fin 5 := if after then 0 else 1
    have h30 : e t ≠ w none := by change w (some t) ≠ w none; simp
    have h34 : e t ≠ e 4 := by cases hh : after <;> simp [t,hh]
    have h04 : w none ≠ e 4 := by change w none ≠ w (some 4); simp
    have h3 := copy_exec (dat d) v (e t) (w none) (e 4) h30 h34 h04
    refine ⟨_,chain_exec h1 (chain_exec hr h3),?_,?_⟩
    · cases hh : after <;> simp [t,hh,Function.update,h04,hv,hn,u]
    · intro j hj
      have outside : ∀ i, j ≠ e i := fun i => hj (some i)
      simp [Function.update,hj none,outside,keep j outside,u]

def iterControl (c : Fin k) (v : Views A k) := !isBefore (v c)

theorem iter_loop (s : List A) (ctr out : Fin k) (b : Block A k) (f : Bound s → Bound s)
    (U : Fin k → Prop)
    (step : ∀ z : Heads k s.length, (z ctr).val ≠ 0 → ∃ y, Executes b s z y ∧
      (y ctr).val = (z ctr).val-1 ∧ y out = f (z out) ∧ Preserves U z y)
    (n : ℕ) (x : Heads k s.length) (hx : (x ctr).val = n) :
    ∃ y, While (fun z => iterControl ctr (watch s z)) (Executes b s) x y ∧
      y out = f^[n] (x out) ∧ Preserves U x y := by
  induction n generalizing x with
  | zero =>
    exact ⟨x,While.stop (by simp [iterControl,watch,before_read,hx]),rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,zc,zo,zk⟩ := step x (by omega)
    obtain ⟨y,hy,yo,yk⟩ := ih z (by omega)
    refine ⟨y,While.more ?_ hz hy,?_,fun j h => (yk _ h).trans (zk _ h)⟩
    · change (!isBefore (readAt s (x ctr))) = true
      rw [before_read,hx]; simp
    · rw [iterate_succ_apply,←zo,yo]

def applyN {dat : D → List A} {f : ∀ d, Bound (dat d) → Bound (dat d)}
    (p : Recipe dat Unit (fun d x => f d (x ()))) (count start : I) :
    Recipe dat I (fun d x => (f d)^[(x count).val] (x start)) where
  W := Option p.W ⊕ Bool
  build := fun a w =>
    let c := w (some (.inr false))
    let t := w (some (.inr true))
    let out := w none
    let v := firstBank w
    let b := chain (p.build (fun _ => out) v)
      (chain (copy (v none) out t) (setStep c .left))
    chain (copy (a start) out t) (chain (copy (a count) c t) (loop (iterControl c) b))
  correct := by
    intro k a w fr d x
    let c := w (some (.inr false))
    let t := w (some (.inr true))
    let out := w none
    let v := firstBank w
    let U := fun j => ∃ l, j=w l
    let body := chain (p.build (fun _ => out) v) (chain (copy (v none) out t) (setStep c .left))
    have f0 : ∀ l, out ≠ v l := fun l => by change w none ≠ w (some (.inl l)); simp
    have fc : ∀ l, c ≠ v l := fun l => by change w (some (.inr false)) ≠ w (some (.inl l)); simp
    have ft : t ≠ v none := by change w (some (.inr true)) ≠ w (some (.inl none)); simp
    have hct : c ≠ t := by simp [c,t]
    have hco : c ≠ out := by simp [c,out]
    have hto : t ≠ out := by simp [t,out]
    have step (z : Heads k (dat d).length) (_ : (z c).val ≠ 0) :
        ∃ y, Executes body (dat d) z y ∧ (y c).val = (z c).val-1 ∧ y out = f d (z out) ∧ Preserves U z y := by
      obtain ⟨a',hp,ho,keep⟩ := p.correct (fun _ => out) v (fun _ => f0) d z
      let b' := update (update a' out (a' (v none))) t 0
      have h1 := copy_exec (dat d) a' (v none) out t (f0 none).symm ft.symm hto.symm
      refine ⟨_,chain_exec hp (chain_exec h1 (step_exec (dat d) b' c .left)),?_,?_,?_⟩
      · simp [b',Function.update,hct,hco,move,keep c fc]
      · simp [b',Function.update,hco.symm,hto.symm,ho]
      · intro j hj
        have hc : j ≠ c := fun h => hj ⟨_,h⟩
        have ht : j ≠ t := fun h => hj ⟨_,h⟩
        have hno : j ≠ out := fun h => hj ⟨_,h⟩
        simp [b',Function.update,hc,ht,hno,keep j (fun l h => hj ⟨some (.inl l),h⟩)]
    let u := update (update x out (x (a start))) t 0
    let z := update (update u c (u (a count))) t 0
    have h1 := copy_exec (dat d) x (a start) out t (fr _ _) (fr _ _) hto.symm
    have h2 := copy_exec (dat d) u (a count) c t (fr _ _) (fr _ _) hct
    obtain ⟨y,hy,ho,keep⟩ := iter_loop (dat d) c out body (f d) U step _ z rfl
    refine ⟨y,chain_exec h1 (chain_exec h2 (loop_exec hy)),?_,?_⟩
    · simpa [z,u,Function.update,hct,hco.symm,hto.symm,fr _ (some (.inr true)),fr _ none,out,c,t] using ho
    · intro j hj
      have hu : ¬U j := fun ⟨l,hl⟩ => hj l hl
      simp [keep j hu,z,u,Function.update,out,c,t,hj]

end RoutingHeads.Expressions
namespace RoutingHeads.Expressions
open Imperative Function Computability

def nilPos {dat : D → List A} : Recipe dat I (fun _ _ => 0) where
  W := Empty
  build := fun _ w => zero (w none)
  correct := by
    intro k a w _ d x
    exact ⟨_,zero_exec _ x _,by simp,fun j hj => by simp [Function.update,hj]⟩

def moveOp {dat : D → List A} (i : I) (m : Motion) : Recipe dat I (fun d x => move (dat d).length (x i) m) where
  W := Unit
  build := fun a w => chain (copy (a i) (w none) (w (some ()))) (setStep (w none) m)
  correct := by
    intro k a w fr d x
    have h1 := copy_exec (dat d) x (a i) (w none) (w (some ())) (fr _ _) (fr _ _) (by simp)
    refine ⟨_,chain_exec h1 (step_exec (dat d) _ (w none) m),?_,?_⟩
    · simp [Function.update]
    · intro j hj; simp [Function.update,hj]

def relOp {dat : D → List A} (i j : I) (m : Bool) :
    BRecipe dat I (fun _ x => if m then decide ((x i).val=(x j).val) else decide ((x i).val<(x j).val)) where
  W := Fin 6
  build := fun a w =>
    let r := work w
    chain (copy (a i) (r 0) (r 4)) (chain (copy (a j) (r 1) (r 4))
      (chain (compare r m) (copy (r 5) (w none) (r 4))))
  correct := by
    intro k a w fr d x
    let r := work w
    let u := update (update x (r 0) (x (a i))) (r 4) 0
    let v := update (update u (r 1) (u (a j))) (r 4) 0
    have h1 := copy_exec (dat d) x (a i) (r 0) (r 4) (fr _ _) (fr _ _) (by simp)
    have h2 := copy_exec (dat d) u (a j) (r 1) (r 4) (fr _ _) (fr _ _) (by simp)
    obtain ⟨z,hz,ho,keep⟩ := compare_exec r m (dat d) v
    have e5 : r 5 ≠ w none := by change w (some 5) ≠ w none; simp
    have e4 : w none ≠ r 4 := by change w none ≠ w (some 4); simp
    have h3 := copy_exec (dat d) z (r 5) (w none) (r 4) e5 (by simp) e4
    refine ⟨_,chain_exec h1 (chain_exec h2 (chain_exec hz h3)),?_,?_⟩
    · have ea : a j ≠ r 0 := fr _ _
      have eb : a j ≠ r 4 := fr _ _
      apply Fin.ext
      simpa [Function.update,e4,u,v,ea,eb,lit_val] using ho
    · intro t ht
      have hr : ∀ n, t ≠ r n := fun n => ht (some n)
      have kp := keep t (fun ⟨i,_,hi⟩ => hr i hi)
      simp [Function.update,ht none,hr,kp,v,u]

end RoutingHeads.Expressions
namespace RoutingHeads.Logic
open Imperative Expressions Function Computability

inductive Term : Type → Type 1 where
  | var {I} (i : I) : Term I
  | zero {I} : Term I
  | moveBy {I} (m : Motion) (p : Term I) : Term I
  | field {I} (after : Bool) (p : Term I) : Term I
  | iter {I} (body : Term Unit) (n start : Term I) : Term I

noncomputable def Term.eval {I} (t : Term I) (s : List Γ') (x : I → Bound s) : Bound s :=
  match t with
  | .var i => x i
  | .zero => 0
  | .moveBy m p => move s.length (p.eval s x) m
  | .field a p => (if a then nextToken else tokenValue) s (p.eval s x)
  | .iter f n start => (fun z => f.eval s fun _ => z)^[(n.eval s x).val] (start.eval s x)

noncomputable def Term.machine {I} (t : Term I) (dat : D → List Γ') :
    Recipe dat I (fun d x => t.eval (dat d) x) :=
  match t with
  | .var i => project i
  | .zero => nilPos
  | .moveBy m p => bind (p.machine dat) (moveOp none m)
  | .field a p => bind (p.machine dat) (tokenOp a none)
  | .iter f n start => bind (n.machine dat) (bind (reindex (start.machine dat) some)
      (applyN (f.machine dat) (some none) none))

inductive Form : Type → Type 1 where
  | eqLt {I} (eqMode : Bool) (p q : Term I) : Form I
  | sees {I} (a : Symbol Γ') (p : Term I) : Form I
  | neg {I} (p : Form I) : Form I
  | binary {I} (op : Bool → Bool → Bool) (p q : Form I) : Form I
  | ex {I} (p : Form (Option I)) : Form I

noncomputable def Form.eval {I} (t : Form I) (s : List Γ') (x : I → Bound s) : Bool :=
  match t with
  | .eqLt m p q => if m then decide ((p.eval s x).val = (q.eval s x).val) else decide ((p.eval s x).val < (q.eval s x).val)
  | .sees a p => decide (readAt s (p.eval s x) = a)
  | .neg p => !(p.eval s x)
  | .binary op p q => op (p.eval s x) (q.eval s x)
  | .ex p => probeExists s 0 fun i => p.eval s (extendArg x i)

noncomputable def Form.machine {I} (t : Form I) (dat : D → List Γ') :
    BRecipe dat I (fun d x => t.eval (dat d) x) :=
  match t with
  | .eqLt m p q => bind (p.machine dat) (bind (reindex (q.machine dat) some) (relOp (some none) none m))
  | .sees a p => bind (p.machine dat) (fromView (fun v => decide (v none = a)))
  | .neg p => Expressions.neg (p.machine dat)
  | .binary op p q => combine (p.machine dat) (q.machine dat) op
  | .ex p => existsTest (p.machine dat)

def Form.all (f : Form (Option I)) : Form I := .neg (.ex (.neg f))
theorem ex_spec (f : Form (Option I)) (s : List Γ') (x : I → Bound s) :
    (Form.ex f).eval s x = true ↔ ∃ i, f.eval s (extendArg x i) = true := by
  simp [Form.eval, probe_spec]
theorem all_spec (f : Form (Option I)) (s : List Γ') (x : I → Bound s) :
    (Form.all f).eval s x = true ↔ ∀ i, f.eval s (extendArg x i) = true := by
  simp [Form.all,Form.eval,probeExists,List.any_eq_false]

noncomputable def Form.decider (t : Form Empty) (dat : D → List Γ') :
    Turing.TM2ComputableInPolyTime (fun d => marked (dat d)) (fun b => [Scan.bitSymbol (A:=Γ') b])
      (fun d => t.eval (dat d) Empty.elim) := by
  apply closed
  have h := t.machine dat
  convert h using 1
  funext d x
  congr 2
  funext e; cases e

end RoutingHeads.Logic

namespace RoutingHeads.Routing
open Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
abbrev A := Computability.Γ'
abbrev V (s : List A) := Fin (s.length+2)
abbrev en := OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.encodeNat
def pathWord (p : List ℕ) := en p.length ++ p.flatMap en
def demandWord {n : ℕ} (d : Fin n × Fin n) := en d.1.val ++ en d.2.val
def rows (I : RoutingInput) := List.ofFn fun i : Fin I.order =>
  List.ofFn fun j : Fin I.order => Computability.Γ'.bit (I.adjacency i j)
def wire (I : RoutingInput) (ps : List (List ℕ)) := encodeInput I ++ .bra :: encodePaths ps

def right (s : List A) (p : V s) := move s.length p .right
def first (s : List A) := right s 0
noncomputable def size (s : List A) := tokenValue s (first s)
noncomputable def matrix (s : List A) := nextToken s (first s)
noncomputable def rowStep (s : List A) (p : V s) := (right s)^[(size s).val] p
noncomputable def demandHeader (s : List A) := (rowStep s)^[(size s).val] (matrix s)
noncomputable def demandCount (s : List A) := tokenValue s (demandHeader s)
noncomputable def pairStep (s : List A) (p : V s) := nextToken s (nextToken s p)
noncomputable def demandAt (s : List A) (i : ℕ) := (pairStep s)^[i] (nextToken s (demandHeader s))
noncomputable def pathHeader (s : List A) := right s (demandAt s (demandCount s).val)
noncomputable def pathCount (s : List A) := tokenValue s (pathHeader s)
noncomputable def pathStep (s : List A) (p : V s) :=
  (nextToken s)^[(tokenValue s p).val] (nextToken s p)
noncomputable def pathAt (s : List A) (i : ℕ) := (pathStep s)^[i] (nextToken s (pathHeader s))
noncomputable def vertexAt (s : List A) (i j : ℕ) := tokenValue s
  ((nextToken s)^[j] (nextToken s (pathAt s i)))

def Advances (s : List A) (f : V s → V s) (w : List A) : Prop :=
  ∀ p rest, Aligned s p (w++rest) → Aligned s (f p) rest

theorem first_aligned (s : List A) : Aligned s (first s) s := by
  exact ⟨[],rfl,by simp [first,right,move]⟩

theorem aligned_length {s w : List A} {p : V s} (h : Aligned s p w) : w.length ≤ s.length := by
  obtain ⟨pre,hs,_⟩ := h
  rw [hs]; simp

theorem advance_blocks (s : List A) (f : V s → V s) (enc : J → List A) (xs : List J)
    (step : ∀ a ∈ xs, Advances s f (enc a)) : Advances s (f^[xs.length]) (xs.flatMap enc) := by
  induction xs with
  | nil => intro p rest h; simpa using h
  | cons a xs ih =>
    intro p rest h
    have ha := step a (by simp) p (xs.flatMap enc ++ rest) (by simpa [List.append_assoc] using h)
    have hb := ih (fun b hb => step b (by simp [hb])) _ rest ha
    simpa [iterate_succ_apply] using hb

theorem advance_at (s : List A) (f : V s → V s) (enc : J → List A) (xs : List J)
    (step : ∀ a ∈ xs, Advances s f (enc a)) (i : ℕ) (hi : i < xs.length) (p : V s) (rest : List A)
    (input : Aligned s p (xs.flatMap enc ++ rest)) :
    Aligned s (f^[i] p) (enc xs[i] ++ (xs.drop (i+1)).flatMap enc ++ rest) := by
  have h := advance_blocks s f enc (xs.take i) (fun a ha => step a (List.mem_of_mem_take ha))
  have decomp : xs.take i ++ xs[i] :: xs.drop (i+1) = xs := by
    rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
  have ht : (xs.take i).length = i := by simp [Nat.le_of_lt hi]
  unfold Advances at h
  rw [ht] at h
  apply h
  have flat := congrArg (List.flatMap enc) decomp
  rw [List.flatMap_append,List.flatMap_cons] at flat
  simpa [←flat,List.append_assoc] using input

theorem token_advance (s : List A) (n : ℕ) : Advances s (nextToken s) (en n) :=
  fun _ _ h => (token_original h).2

theorem right_advance (s : List A) (a : A) : Advances s (right s) [a] :=
  fun _ _ h => aligned_next h

theorem row_advance (s w : List A) (h : w.length = (size s).val) : Advances s (rowStep s) w := by
  have e := advance_blocks s (right s) (fun a => [a]) w (fun a _ => right_advance s a)
  change Advances s ((right s)^[(size s).val]) w
  simpa [h] using e

theorem pair_advance (s : List A) {n} (d : Fin n × Fin n) : Advances s (pairStep s) (demandWord d) := by
  intro p rest h
  apply token_advance s d.2.val
  apply token_advance s d.1.val
  simpa [demandWord,List.append_assoc] using h

theorem path_advance (s : List A) (p : List ℕ) : Advances s (pathStep s) (pathWord p) := by
  intro v rest hv
  have hh : Aligned s v (en p.length ++ (p.flatMap en ++ rest)) := by simpa [pathWord,List.append_assoc] using hv
  obtain ⟨hn,ht⟩ := token_original hh
  have fit := fields_fit en (fun a => by simp [en,encodeNat]) p
  have le := aligned_length ht
  simp only [List.length_append] at le
  have he : (tokenValue s v).val = p.length := by rw [hn,cap_val,min_eq_left (by omega)]
  unfold pathStep; rw [he]
  exact advance_blocks s _ en p (fun a _ => token_advance s a) _ rest ht

end RoutingHeads.Routing
namespace RoutingHeads.Routing
open Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def pathData (ps : List (List ℕ)) := en ps.length ++ ps.flatMap pathWord
def pairData (I : RoutingInput) (ps : List (List ℕ)) := en I.demands.length ++
  (I.demands.flatMap demandWord ++ .bra :: pathData ps)
def matData (I : RoutingInput) (ps : List (List ℕ)) := (rows I).flatten ++ pairData I ps

theorem wire_eq (I : RoutingInput) (ps : List (List ℕ)) : wire I ps = en I.order ++ matData I ps := by
  simp [wire,en,matData,pairData,pathData,rows,encodeInput,encodePaths,List.append_assoc]
  rfl

@[simp] theorem rows_length (I : RoutingInput) : (rows I).length = I.order := by simp [rows]
theorem row_length (I : RoutingInput) (w : List A) (hw : w ∈ rows I) : w.length=I.order := by
  obtain ⟨i,_,rfl⟩ := List.mem_iff_getElem.mp hw
  simp [rows]

theorem order_fits (I : RoutingInput) (ps : List (List ℕ)) : I.order ≤ (wire I ps).length := by
  by_cases hn : I.order=0
  · simp [hn]
  have rowFit (ws : List (List A)) (hpos : ∀ a ∈ ws, 0 < a.length) : ws.length ≤ ws.flatten.length := by
    induction ws with
    | nil => simp
    | cons v vs ih =>
      have hv := hpos v (by simp)
      have ht := ih (fun w hw => hpos w (by simp [hw]))
      simp only [List.length_cons,List.flatten_cons,List.length_append]; omega
  have le := rowFit (rows I) (fun w hw => by rw [row_length I w hw]; omega)
  rw [rows_length] at le
  rw [wire_eq]
  simp only [matData,List.length_append]; omega

theorem matrix_start (I : RoutingInput) (ps : List (List ℕ)) :
    (size (wire I ps)).val = I.order ∧ Aligned (wire I ps) (matrix (wire I ps)) (matData I ps) := by
  have hh := first_aligned (wire I ps)
  rw [wire_eq I ps] at hh ⊢
  obtain ⟨hval,hpos⟩ := token_original hh
  have hf := order_fits I ps
  rw [wire_eq] at hf
  exact ⟨by change (tokenValue _ _).val = _; rw [hval,cap_val,min_eq_left (by omega)], hpos⟩

theorem demand_start (I : RoutingInput) (ps : List (List ℕ)) :
    Aligned (wire I ps) (demandHeader (wire I ps)) (pairData I ps) := by
  obtain ⟨hn,hm⟩ := matrix_start I ps
  have h := advance_blocks (wire I ps) _ id (rows I)
    (fun w hw => row_advance _ w ((row_length I w hw).trans hn.symm)) (matrix _) (pairData I ps) (by simpa [matData] using hm)
  simpa [demandHeader,hn] using h

theorem demand_data (I : RoutingInput) (ps : List (List ℕ)) :
    (demandCount (wire I ps)).val = I.demands.length ∧
    Aligned (wire I ps) (nextToken _ (demandHeader (wire I ps))) (I.demands.flatMap demandWord ++ .bra :: pathData ps) := by
  obtain ⟨he,ha⟩ := token_original (demand_start I ps)
  have hlen := fields_fit (demandWord (n:=I.order)) (fun d => by simp [demandWord,en,encodeNat]) I.demands
  have hl := aligned_length ha
  change (I.demands.flatMap demandWord ++ _).length ≤ _ at hl
  rw [List.length_append] at hl
  exact ⟨by change (tokenValue _ _).val = _; rw [he,cap_val,min_eq_left (by omega)],ha⟩

theorem route_start (I : RoutingInput) (ps : List (List ℕ)) :
    Aligned (wire I ps) (pathHeader (wire I ps)) (pathData ps) := by
  obtain ⟨hn,hh⟩ := demand_data I ps
  have h := advance_blocks (wire I ps) _ _ I.demands (fun d _ => pair_advance _ d) _ (.bra::pathData ps) hh
  simpa [pathHeader,demandAt,hn,right] using aligned_next h

theorem path_data (I : RoutingInput) (ps : List (List ℕ)) :
    (pathCount (wire I ps)).val=ps.length ∧
      Aligned (wire I ps) (nextToken _ (pathHeader (wire I ps))) (ps.flatMap pathWord) := by
  have hh := route_start I ps
  change Aligned _ _ (en ps.length ++ ps.flatMap pathWord) at hh
  obtain ⟨he,ha⟩ := token_original hh
  have fit := fields_fit pathWord (fun p => by simp [pathWord,en,encodeNat]) ps
  have le := aligned_length ha
  exact ⟨by change (tokenValue _ _).val = _; rw [he,cap_val,min_eq_left (by omega)],ha⟩

end RoutingHeads.Routing
namespace RoutingHeads.Routing
open Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

theorem path_record (I : RoutingInput) (ps : List (List ℕ)) (i : ℕ) (hi : i < ps.length) :
    (tokenValue (wire I ps) (pathAt (wire I ps) i)).val = ps[i].length ∧
    Aligned (wire I ps) (nextToken _ (pathAt (wire I ps) i))
      (ps[i].flatMap en ++ (ps.drop (i+1)).flatMap pathWord) := by
  have h := advance_at (wire I ps) _ pathWord ps (fun p _ => path_advance _ p) i hi _ []
    (by simpa using (path_data I ps).2)
  have h' : Aligned (wire I ps) (pathAt _ i)
      (en ps[i].length ++ (ps[i].flatMap en ++ (ps.drop (i+1)).flatMap pathWord)) := by
    simpa [pathAt,pathWord,List.append_assoc] using h
  obtain ⟨he,ha⟩ := token_original h'
  have fit := fields_fit en (fun a => by simp [en,encodeNat]) ps[i]
  have le := aligned_length ha; rw [List.length_append] at le
  refine ⟨?_,ha⟩
  rw [he,cap_val,min_eq_left (by omega)]

theorem vertex_record (I : RoutingInput) (ps : List (List ℕ)) (i j : ℕ) (hi : i < ps.length)
    (hj : j < ps[i].length) :
    (vertexAt (wire I ps) i j).val = min ps[i][j] ((wire I ps).length+1) := by
  have h := advance_at (wire I ps) _ en ps[i] (fun a _ => token_advance _ a) j hj _ _
    (path_record I ps i hi).2
  rw [List.append_assoc] at h
  exact congrArg Fin.val (token_original h).1

theorem demand_record (I : RoutingInput) (ps : List (List ℕ)) (i : ℕ) (hi : i < I.demands.length) :
    (tokenValue (wire I ps) (demandAt (wire I ps) i)).val = I.demands[i].1.val ∧
    (tokenValue (wire I ps) (nextToken _ (demandAt (wire I ps) i))).val = I.demands[i].2.val := by
  have h := advance_at (wire I ps) _ demandWord I.demands (fun _ _ => pair_advance _ _) i hi _ _
    (demand_data I ps).2
  change Aligned _ _ (((en _ ++ en _) ++ _) ++ _) at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨he,hn⟩ := token_original h
  obtain ⟨hf,_⟩ := token_original hn
  have fit := order_fits I ps
  have ha := I.demands[i].1.isLt
  have hb := I.demands[i].2.isLt
  unfold demandAt
  rw [he,hf,cap_val,cap_val,min_eq_left (by omega),min_eq_left (by omega)]
  trivial

theorem matrix_record (I : RoutingInput) (ps : List (List ℕ)) (i j : ℕ) (hi : i<I.order) (hj : j<I.order) :
    readAt (wire I ps) ((right (wire I ps))^[j] ((rowStep (wire I ps))^[i] (matrix (wire I ps)))) =
      .letter (.bit (I.adjacency ⟨i,hi⟩ ⟨j,hj⟩)) := by
  obtain ⟨hn,hm⟩ := matrix_start I ps
  have hi' : i < (rows I).length := by simpa using hi
  have hr := advance_at (wire I ps) _ id (rows I)
    (fun w hw => row_advance _ w ((row_length I w hw).trans hn.symm)) i hi' (matrix _) (pairData I ps)
    (by simpa [matData] using hm)
  have hj' : j < (rows I)[i].length := by simpa [rows] using hj
  have hc := advance_at (wire I ps) (right _) (fun a => [a]) (rows I)[i]
    (fun a _ => right_advance _ a) j hj' ((rowStep _)^[i] (matrix _)) _
    (by simpa [List.append_assoc] using hr)
  have hh := aligned_symbol hc
  simpa [rows] using hh

end RoutingHeads.Routing
namespace RoutingHeads.Routing.Formal
open Logic Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs
open Term

def rename {I J : Type} (m : I → J) (t : Term I) : Term J :=
  match t with
  | .var i => .var (m i)
  | .zero => .zero
  | .moveBy d p => .moveBy d (rename m p)
  | .field b p => .field b (rename m p)
  | .iter f n p => .iter f (rename m n) (rename m p)

theorem eval_rename (m : I → J) (t : Term I) (s : List A) (x : J → V s) :
    (rename m t).eval s x = t.eval s (x ∘ m) := by
  induction t with
  | var | zero => rfl
  | moveBy _ _ ih | field _ _ ih => simp [rename,Term.eval,ih]
  | iter _ _ _ _ ih hp => simp [rename,Term.eval,ih,hp]

def up (t : Term I) := rename (J:=Option I) some t
@[simp] theorem up_eval (t : Term I) (s : List A) (x : I → V s) (j : V s) :
    (up t).eval s (extendArg x j) = t.eval s x := eval_rename _ _ _ _

def rightT (p : Term I) : Term I := .moveBy .right p
def leftT (p : Term I) : Term I := .moveBy .left p
def valueT (p : Term I) : Term I := .field false p
def nextT (p : Term I) : Term I := .field true p
def sizeT : Term I := valueT (rightT .zero)
def matrixT : Term I := nextT (rightT .zero)
def rowT (p : Term I) : Term I := .iter (rightT (.var ())) sizeT p
def demandHeaderT : Term I := .iter (rowT (.var ())) sizeT matrixT
def demandCountT : Term I := valueT demandHeaderT
def demandAtT (i : Term I) := Term.iter (nextT (nextT (.var ()))) i (nextT demandHeaderT)
def pathHeaderT : Term I := rightT (demandAtT demandCountT)
def pathCountT : Term I := valueT pathHeaderT
def pathStepT (p : Term I) : Term I := .iter (nextT (.var ())) (valueT p) (nextT p)
def pathAtT (i : Term I) : Term I := .iter (pathStepT (.var ())) i (nextT pathHeaderT)
def pathLengthT (i : Term I) := valueT (pathAtT i)
def vertexT (i j : Term I) := valueT (.iter (nextT (.var ())) j (nextT (pathAtT i)))
def cellT (i j : Term I) := Term.iter (rightT (.var ())) j (.iter (rowT (.var ())) i matrixT)

@[simp] theorem size_eval (s : List A) (x : I → V s) : sizeT.eval s x = size s := rfl
@[simp] theorem demandCount_eval (s : List A) (x : I → V s) : demandCountT.eval s x = demandCount s := rfl
@[simp] theorem pathCount_eval (s : List A) (x : I → V s) : pathCountT.eval s x = pathCount s := rfl
@[simp] theorem demandAt_eval (s : List A) (x : I → V s) (i : Term I) :
    (demandAtT i).eval s x = demandAt s (i.eval s x).val := rfl
@[simp] theorem pathLength_eval (s : List A) (x : I → V s) (i : Term I) :
    (pathLengthT i).eval s x = tokenValue s (pathAt s (i.eval s x).val) := rfl
@[simp] theorem vertex_eval (s : List A) (x : I → V s) (i j : Term I) :
    (vertexT i j).eval s x = vertexAt s (i.eval s x).val (j.eval s x).val := rfl
@[simp] theorem cell_eval (s : List A) (x : I → V s) (i j : Term I) :
    (cellT i j).eval s x = (right s)^[(j.eval s x).val] ((rowStep s)^[(i.eval s x).val] (matrix s)) := rfl

end RoutingHeads.Routing.Formal
namespace RoutingHeads.Routing.Formal
open Logic Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def eqT (p q : Term I) : Form I := .eqLt true p q
def ltT (p q : Term I) : Form I := .eqLt false p q
def conj (p q : Form I) : Form I := .binary (· && ·) p q
def imp (p q : Form I) : Form I := .binary (fun a b => !a || b) p q
def newVar : Term (Option I) := .var none
def below (n : Term I) (f : Form (Option I)) := Form.all (imp (ltT newVar (up n)) f)
def someBelow (n : Term I) (f : Form (Option I)) := Form.ex (conj (ltT newVar (up n)) f)

@[simp] theorem eq_spec (p q : Term I) (s : List A) (x : I → V s) :
    (eqT p q).eval s x = true ↔ (p.eval s x).val = (q.eval s x).val := by simp [eqT,Form.eval]
@[simp] theorem lt_spec (p q : Term I) (s : List A) (x : I → V s) :
    (ltT p q).eval s x = true ↔ (p.eval s x).val < (q.eval s x).val := by simp [ltT,Form.eval]
@[simp] theorem conj_spec (p q : Form I) (s : List A) (x : I → V s) :
    (conj p q).eval s x = true ↔ p.eval s x=true ∧ q.eval s x=true := by simp [conj,Form.eval]
@[simp] theorem imp_spec (p q : Form I) (s : List A) (x : I → V s) :
    (imp p q).eval s x = true ↔ (p.eval s x=true → q.eval s x=true) := by
  cases hp : p.eval s x <;> cases hq : q.eval s x <;> simp [imp,Form.eval,hp,hq]
@[simp] theorem not_spec (p : Form I) (s : List A) (x : I → V s) :
    (Form.neg p).eval s x = true ↔ ¬ p.eval s x=true := by cases h : p.eval s x <;> simp [Form.eval,h]
@[simp] theorem var_eval (i : I) (s : List A) (x : I → V s) : (Term.var i).eval s x = x i := rfl
@[simp] theorem newVar_eval (s : List A) (x : I → V s) (j : V s) : newVar.eval s (extendArg x j) = j := rfl
@[simp] theorem right_eval (p : Term I) (s : List A) (x : I → V s) :
    ((rightT p).eval s x).val = min ((p.eval s x).val+1) (s.length+1) := rfl
@[simp] theorem left_eval (p : Term I) (s : List A) (x : I → V s) :
    ((leftT p).eval s x).val = (p.eval s x).val-1 := rfl

theorem below_spec (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s) :
    (below n f).eval s x = true ↔ ∀ i : ℕ, ∀ h : i < (n.eval s x).val,
      f.eval s (extendArg x (⟨i,by have := (n.eval s x).isLt; omega⟩ : V s)) = true := by
  simp only [below,all_spec,imp_spec,lt_spec,newVar_eval,up_eval]
  constructor
  · intro h i hi; exact h _ hi
  · intro h i hi; exact h i.val hi

theorem someBelow_spec (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s) :
    (someBelow n f).eval s x = true ↔ ∃ i : ℕ, ∃ h : i < (n.eval s x).val,
      f.eval s (extendArg x (⟨i,by have := (n.eval s x).isLt; omega⟩ : V s)) = true := by
  simp only [someBelow,ex_spec,conj_spec,lt_spec,newVar_eval,up_eval]
  constructor
  · rintro ⟨i,hi,h⟩; exact ⟨i.val,hi,h⟩
  · rintro ⟨i,hi,h⟩; exact ⟨_,hi,h⟩

def uniqueT (i : Term I) : Form I :=
  below (pathLengthT i) (below (pathLengthT (up i))
    (imp (ltT (up newVar) newVar) (.neg (eqT (vertexT (up (up i)) (up newVar)) (vertexT (up (up i)) newVar)))))

def adjacentT (u v : Term I) : Form I := conj (ltT u sizeT) (conj (ltT v sizeT) (.sees (.letter (.bit true)) (cellT u v)))

def edgeTestT (i : Term I) : Form I :=
  below (leftT (pathLengthT i)) (adjacentT (vertexT (up i) newVar) (vertexT (up i) (rightT newVar)))

def endpointsT (i : Term I) : Form I := conj (ltT .zero (pathLengthT i)) (someBelow demandCountT
    (conj (eqT (vertexT (up i) .zero) (valueT (demandAtT newVar)))
      (eqT (vertexT (up i) (leftT (pathLengthT (up i)))) (valueT (nextT (demandAtT newVar))))))

def pathTestT (i : Term I) := conj (uniqueT i) (conj (edgeTestT i) (endpointsT i))

def differentEdges (a b c d : Term I) : Form I :=
  conj (.neg (conj (eqT a c) (eqT b d))) (.neg (conj (eqT a d) (eqT b c)))

def separateT (i j : Term I) : Form I := below (leftT (pathLengthT i)) (below (leftT (pathLengthT (up j)))
  (differentEdges (vertexT (up (up i)) (up newVar)) (vertexT (up (up i)) (rightT (up newVar)))
    (vertexT (up (up j)) newVar) (vertexT (up (up j)) (rightT newVar))))

def formula : Form Empty := conj (below pathCountT (pathTestT newVar))
  (below pathCountT (below pathCountT (imp (ltT (up newVar) newVar) (separateT (up newVar) newVar))))

end RoutingHeads.Routing.Formal
namespace RoutingHeads.Routing.Formal
open Logic Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs Selector

theorem below_congr (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s)
    (N : ℕ) (hn : (n.eval s x).val = N) (P : ℕ → Prop)
    (h : ∀ z : V s, z.val < N → (f.eval s (extendArg x z) = true ↔ P z.val)) :
    (below n f).eval s x = true ↔ ∀ i < N, P i := by
  rw [below_spec]; constructor
  · intro hh i hi
    have hb : i < (n.eval s x).val := by omega
    exact (h ⟨i,by have := (n.eval s x).isLt; omega⟩ hi).1 (hh i hb)
  · intro hh i hi
    exact (h _ (by change i < N; omega)).2 (hh i (by omega))

theorem someBelow_congr (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s)
    (N : ℕ) (hn : (n.eval s x).val = N) (P : ℕ → Prop)
    (h : ∀ z : V s, z.val < N → (f.eval s (extendArg x z) = true ↔ P z.val)) :
    (someBelow n f).eval s x = true ↔ ∃ i < N, P i := by
  rw [someBelow_spec]; constructor
  · rintro ⟨i,hi,hh⟩; have hv : i<N := by omega
    exact ⟨i,hv,(h ⟨i,by have := (n.eval s x).isLt; omega⟩ hv).1 hh⟩
  · rintro ⟨i,hi,hh⟩; have hv : i<(n.eval s x).val := by omega
    exact ⟨i,hv,(h ⟨i,by have := (n.eval s x).isLt; omega⟩ hi).2 hh⟩

def safeRow (s : List A) (p : List ℕ) := p.map (fun a => min a (s.length+1))
@[simp] theorem safe_length (s : List A) (p : List ℕ) : (safeRow s p).length = p.length := by simp [safeRow]

theorem val_at (I : RoutingInput) (ps : List (List ℕ)) (i j : ℕ) (hi : i<ps.length) (hj : j<ps[i].length) :
    (vertexAt (wire I ps) i j).val = elem (safeRow (wire I ps) ps[i]) j := by
  rw [vertex_record I ps i j hi hj]
  simp [elem,safeRow,hj]
theorem len_at (I : RoutingInput) (ps : List (List ℕ)) (i : ℕ) (hi : i<ps.length) :
    (tokenValue (wire I ps) (pathAt _ i)).val = ps[i].length := (path_record I ps i hi).1

theorem unique_real (g : RoutingInput) (ps : List (List ℕ)) (r : Term I) (x : I → V (wire g ps))
    (i : ℕ) (hi : i<ps.length) (er : (r.eval (wire g ps) x).val = i) :
    (uniqueT r).eval (wire g ps) x = true ↔ ∀ j l, j < l → l < ps[i].length →
      elem (safeRow (wire g ps) ps[i]) j ≠ elem (safeRow (wire g ps) ps[i]) l := by
  let v := elem (safeRow (wire g ps) ps[i])
  have hlen := len_at g ps i hi
  have h' : (uniqueT r).eval (wire g ps) x = true ↔
      ∀ j < ps[i].length, ∀ l < ps[i].length, j < l → v j ≠ v l := by
    apply below_congr _ _ _ _ _ (by simpa [er] using hlen)
    intro j hj
    apply below_congr _ _ _ _ _ (by simpa [er] using hlen)
    intro l hl
    simp only [imp_spec,lt_spec,up_eval,newVar_eval,not_spec,eq_spec,vertex_eval,er]
    exact iff_of_eq (by rw [val_at g ps i j.val hi hj,val_at g ps i l.val hi hl])
  rw [h']; constructor
  · intro h j l hj hl; exact h j (by omega) l hl hj
  · intro h j _ l hl hj; exact h j l hj hl

theorem adjacent_real (g : RoutingInput) (ps : List (List ℕ)) (a b : Term I) (x : I → V (wire g ps)) :
    (adjacentT a b).eval (wire g ps) x = true ↔
      arc g (a.eval _ x).val (b.eval _ x).val = true := by
  have hn := (matrix_start g ps).1
  have hs (c : V (wire g ps)) (d : V (wire g ps)) (h : c.val<g.order) (h' : d.val<g.order) :=
    matrix_record g ps c.val d.val h h'
  simp only [adjacentT,conj_spec,lt_spec,size_eval,hn]
  by_cases ha : (a.eval (wire g ps) x).val < g.order <;> by_cases hb : (b.eval (wire g ps) x).val < g.order
  · have he := hs (a.eval (wire g ps) x) (b.eval (wire g ps) x) ha hb
    simp [Form.eval,cell_eval,arc,ha,hb,he]
  · simp [arc,ha,hb]
  · simp [arc,ha,hb]
  · simp [arc,ha,hb]

theorem edge_real (g : RoutingInput) (ps : List (List ℕ)) (r : Term I) (x : I → V (wire g ps))
    (i : ℕ) (hi : i<ps.length) (er : (r.eval (wire g ps) x).val = i) :
    (edgeTestT r).eval (wire g ps) x = true ↔ ∀ j, j+1<ps[i].length →
      arc g (elem (safeRow (wire g ps) ps[i]) j) (elem (safeRow (wire g ps) ps[i]) (j+1)) = true := by
  have hh := len_at g ps i hi
  have fit : ps[i].length ≤ (wire g ps).length+1 := by have := (tokenValue (wire g ps) (pathAt (wire g ps) i)).isLt; omega
  have h' : (edgeTestT r).eval (wire g ps) x = true ↔ ∀ j < ps[i].length-1,
      arc g (elem (safeRow (wire g ps) ps[i]) j) (elem (safeRow (wire g ps) ps[i]) (j+1)) = true := by
    apply below_congr _ _ _ _ _ (by simp [er,hh])
    intro j hj
    rw [adjacent_real]
    have hmin : min (j.val+1) ((wire g ps).length+1) = j.val+1 := min_eq_left (by omega)
    simp only [vertex_eval,up_eval,newVar_eval,right_eval,er,hmin]
    rw [val_at g ps i j.val hi (by omega),val_at g ps i (j.val+1) hi (by omega)]
  rw [h']; exact forall_congr' (fun j => imp_congr_left (by omega))

end RoutingHeads.Routing.Formal
namespace RoutingHeads.Routing.Formal
open Logic Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs Selector

theorem someBelow_dep (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s)
    (N : ℕ) (hn : (n.eval s x).val=N) (P : (j : ℕ) → j<N → Prop)
    (h : ∀ z : V s, ∀ hz : z.val<N, f.eval s (extendArg x z)=true ↔ P z.val hz) :
    (someBelow n f).eval s x = true ↔ ∃ j, ∃ hj : j<N, P j hj := by
  rw [someBelow_spec]; constructor
  · rintro ⟨i,hi,hh⟩; have hv : i<N := by omega
    exact ⟨i,hv,(h ⟨i,by have := (n.eval s x).isLt; omega⟩ hv).1 hh⟩
  · rintro ⟨i,hi,hh⟩; have hv : i<(n.eval s x).val := by omega
    exact ⟨i,hv,(h ⟨i,by have := (n.eval s x).isLt; omega⟩ hi).2 hh⟩

theorem below_dep (n : Term I) (f : Form (Option I)) (s : List A) (x : I → V s)
    (N : ℕ) (hn : (n.eval s x).val=N) (P : (j : ℕ) → j<N → Prop)
    (h : ∀ z : V s, ∀ hz : z.val<N, f.eval s (extendArg x z)=true ↔ P z.val hz) :
    (below n f).eval s x = true ↔ ∀ j, ∀ hj : j<N, P j hj := by
  rw [below_spec]; constructor
  · intro hh i hi
    exact (h ⟨i,by have := (n.eval s x).isLt; omega⟩ hi).1 (hh i (by omega))
  · intro hh i hi
    have hv : i<N := by omega
    exact (h ⟨i,by have := (n.eval s x).isLt; omega⟩ hv).2 (hh i hv)

theorem endpoints_real (g : RoutingInput) (ps : List (List ℕ)) (r : Term I) (x : I → V (wire g ps))
    (i : ℕ) (hi : i<ps.length) (er : (r.eval (wire g ps) x).val = i) :
    (endpointsT r).eval (wire g ps) x = true ↔ 0 < ps[i].length ∧ ∃ j, ∃ hj : j<g.demands.length,
      elem (safeRow (wire g ps) ps[i]) 0 = g.demands[j].1.val ∧
      elem (safeRow (wire g ps) ps[i]) (ps[i].length-1) = g.demands[j].2.val := by
  have hh := len_at g ps i hi
  simp only [endpointsT,conj_spec,lt_spec,pathLength_eval,er,hh]
  change (0 < ps[i].length ∧ _) ↔ _
  apply and_congr_right
  intro hl
  apply someBelow_dep demandCountT _ (wire g ps) x g.demands.length (by exact (demand_data g ps).1)
  intro d hd
  obtain ⟨hd1,hd2⟩ := demand_record g ps d.val hd
  simp only [conj_spec,eq_spec,vertex_eval,up_eval,newVar_eval,er,left_eval,pathLength_eval,hh]
  change ((vertexAt (wire g ps) i 0).val = (tokenValue _ (demandAt _ d.val)).val ∧
    (vertexAt (wire g ps) i (ps[i].length-1)).val = (tokenValue _ (nextToken _ (demandAt _ d.val))).val) ↔ _
  rw [val_at g ps i 0 hi hl,val_at g ps i (ps[i].length-1) hi (by omega),hd1,hd2]

theorem path_real (g : RoutingInput) (ps : List (List ℕ)) (r : Term I) (x : I → V (wire g ps))
    (i : ℕ) (hi : i<ps.length) (er : (r.eval (wire g ps) x).val = i) :
    (pathTestT r).eval (wire g ps) x = true ↔ pathTest g (safeRow (wire g ps) ps[i]) := by
  simp only [pathTestT,conj_spec,pathTest,safe_length,unique_real g ps r x i hi er,
    edge_real g ps r x i hi er,endpoints_real g ps r x i hi er]

theorem separate_real (g : RoutingInput) (ps : List (List ℕ)) (r t : Term I) (x : I → V (wire g ps))
    (i j : ℕ) (hi : i<ps.length) (hj : j<ps.length) (er : (r.eval (wire g ps) x).val=i)
    (et : (t.eval (wire g ps) x).val=j) :
    (separateT r t).eval (wire g ps) x = true ↔ separateTest (safeRow (wire g ps) ps[i]) (safeRow (wire g ps) ps[j]) := by
  have hl := len_at g ps i hi
  have hk := len_at g ps j hj
  have fi : ps[i].length ≤ (wire g ps).length+1 := by
    have := (tokenValue (wire g ps) (pathAt _ i)).isLt; omega
  have fj : ps[j].length ≤ (wire g ps).length+1 := by
    have := (tokenValue (wire g ps) (pathAt _ j)).isLt; omega
  let a := edge (safeRow (wire g ps) ps[i])
  let b := edge (safeRow (wire g ps) ps[j])
  have hh : (separateT r t).eval (wire g ps) x = true ↔ ∀ u<ps[i].length-1, ∀ v<ps[j].length-1,
      a u ≠ b v ∧ (a u).swap ≠ b v := by
    apply below_congr _ _ _ _ _ (by simp [er,hl])
    intro u hu
    apply below_congr _ _ _ _ _ (by simp [et,hk])
    intro v hv
    simp only [differentEdges,conj_spec,not_spec,eq_spec,vertex_eval,up_eval,newVar_eval,right_eval,er,et,
      min_eq_left (by omega : u.val+1 ≤ (wire g ps).length+1),
      min_eq_left (by omega : v.val+1 ≤ (wire g ps).length+1)]
    rw [val_at g ps i u.val hi (by omega),val_at g ps i (u.val+1) hi (by omega),
      val_at g ps j v.val hj (by omega),val_at g ps j (v.val+1) hj (by omega)]
    simp [a,b,edge,Prod.mk.injEq,and_comm]
  rw [hh]
  unfold separateTest; simp only [safe_length]
  constructor
  · intro h u v hu hv; exact h u (by omega) v (by omega)
  · intro h u hu v hv; exact h u v (by omega) (by omega)

theorem formula_iff (g : RoutingInput) (ps : List (List ℕ)) :
    formula.eval (wire g ps) Empty.elim = true ↔ Feasible g ps := by
  let s := wire g ps
  have hlen := (path_data g ps).1
  rw [←clipped_feasible ps (B:=s.length+1) (by have := order_fits g ps; dsimp [s]; omega),←arrayTest_iff]
  unfold formula arrayTest
  simp only [conj_spec,clipped,List.length_map,List.getElem_map]
  apply and_congr
  · apply below_dep pathCountT _ (wire g ps) Empty.elim ps.length (by exact hlen)
    intro i hi
    exact path_real g ps _ _ i.val hi rfl
  · have hq : (below pathCountT (below pathCountT (imp (ltT (up newVar) newVar) (separateT (up newVar) newVar)))).eval
        (wire g ps) Empty.elim = true ↔ ∀ i, ∀ hi : i<ps.length, ∀ j, ∀ hj : j<ps.length, i<j →
          separateTest (safeRow s ps[i]) (safeRow s ps[j]) := by
      apply below_dep pathCountT _ (wire g ps) Empty.elim ps.length (by exact hlen)
      intro i hi
      apply below_dep pathCountT _ (wire g ps) _ ps.length (by exact hlen)
      intro j hj
      simp only [imp_spec,lt_spec,up_eval,newVar_eval]
      exact imp_congr_right (fun _ => separate_real g ps _ _ _ i.val j.val hi hj rfl rfl)
    rw [hq]
    exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

end RoutingHeads.Routing.Formal
namespace RoutingHeads.Routing.Formal
open Logic Imperative Expressions Function
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs Selector

noncomputable def feasibleMachine :
    Turing.TM2ComputableInPolyTime
      (fun d : RoutingInput × List (List ℕ) => marked (wire d.1 d.2))
      (fun b => [Scan.bitSymbol (A:=A) b]) (fun d => valid d.1 d.2) := by
  have h := Form.decider formula (fun d : RoutingInput × List (List ℕ) => wire d.1 d.2)
  have he : (fun d : RoutingInput × List (List ℕ) => formula.eval (wire d.1 d.2) Empty.elim) =
      (fun d => valid d.1 d.2) := by
    funext d; apply Bool.eq_iff_iff.mpr; rw [formula_iff,valid_iff]
  exact he ▸ h

end RoutingHeads.Routing.Formal

/-! Adapted to the routing alphabet and arbitrary encoding functions from the Apache-2.0
OMA proof by PiPyPi, https://github.com/lefttosolve2/open-math-agents/blob/005535de84a661cf5b114c7877e5cf4eb3c07058/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H1.lean, blob
24d58eb7d866932a9c69740da9f4cc9db37806d6 in lefttosolve2/open-math-agents. -/
namespace RoutingPairing

open Computability Turing StateTransition
open Turing.TM2 Turing.TM2.Stmt Polynomial

section StackGrowth

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Maximum number of push operations executed in a single TM2 statement. -/
def stmtMaxPush : TM2.Stmt Γ Λ σ → ℕ
  | push _ _ q => stmtMaxPush q + 1
  | peek _ _ q => stmtMaxPush q
  | pop _ _ q => stmtMaxPush q
  | load _ q => stmtMaxPush q
  | branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_stk_length_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      exact h
  | load f q ih =>
    simpa [TM2.stepAux, stmtMaxPush] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases f v
    · simp only [cond_false]
      have h := ih₂ v S
      omega
    · simp only [cond_true]
      have h := ih₁ v S
      omega
  | goto f =>
    simp [TM2.stepAux, stmtMaxPush]
  | halt =>
    simp [TM2.stepAux, stmtMaxPush]

/-- Maximum number of pushes per step of a finite TM2 machine. -/
def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l => stmtMaxPush (tm.m l))

lemma step_stk_length_le (tm : FinTM2) (c c' : tm.Cfg) (hc : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hc
    | some lbl =>
      simp only [FinTM2.step, TM2.step] at hc
      injection hc with hc
      subst hc
      have h1 := stepAux_stk_length_le (tm.m lbl) v S k
      have h2 : stmtMaxPush (tm.m lbl) ≤ tmMaxPush tm := by
        let _ := tm.ΛFin
        exact Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ lbl)
      dsimp only
      omega

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + n * tmMaxPush tm
  | 0, c, c', h, k => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | n + 1, c, c', h, k => by
    rw [Function.iterate_succ_apply'] at h
    cases hm : (flip bind tm.step)^[n] (some c) with
    | none =>
      rw [hm] at h
      change none = some c' at h
      cases h
    | some cm =>
      rw [hm] at h
      have hstep : tm.step cm = some c' := h
      have h1 := iterate_step_stk_length_le tm n c cm hm k
      have h2 := step_stk_length_le tm cm c' hstep k
      calc (c'.stk k).length
          ≤ (cm.stk k).length + tmMaxPush tm := h2
        _ ≤ (c.stk k).length + n * tmMaxPush tm + tmMaxPush tm := by omega
        _ = (c.stk k).length + (n + 1) * tmMaxPush tm := by ring

lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with h
  · subst h; exact le_rfl
  · simp

lemma outputsInTime_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + m * tmMaxPush tm := by
  have h1 := iterate_step_stk_length_le tm h.steps (initList tm l) (haltList tm l')
    h.evals_in_steps tm.k₁
  have h2 : ((haltList tm l').stk tm.k₁).length = l'.length := by
    simp [haltList]
  have h3 := initList_stk_length_le tm l tm.k₁
  have h4 : h.steps * tmMaxPush tm ≤ m * tmMaxPush tm := Nat.mul_le_mul_right _ h.steps_le_m
  omega

end StackGrowth

abbrev A := Computability.Γ'

def delimit : List A → List A
  | [] => [.bra]
  | b::bs => .ket :: b :: delimit bs

theorem length_delimit (s : List A) : (delimit s).length = 2*s.length+1 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [delimit,ih]; omega

def pair (ea : α → List A) (eb : β → List A) (p : α × β) := delimit (ea p.1) ++ eb p.2

section CombinedMachine

variable {α β γ : Type} {ea : α → List A} {eb : β → List A} {ec : γ → List A}
variable {f : α → β} {h : α × β → γ}
variable (Mf : TM2ComputableInPolyTime ea eb f)
variable (Mh : TM2ComputableInPolyTime (pair ea eb) ec h)

/-- Combined stack index type: Mf's stacks, Mh's stacks, and 3 auxiliary Bool stacks
    (0 = input, 1 = tmpA, 2 = tmpB). -/
abbrev CombK := Mf.tm.K ⊕ Mh.tm.K ⊕ Fin 3

/-- Combined stack alphabet family. -/
abbrev CombΓ : CombK Mf Mh → Type
  | Sum.inl k => Mf.tm.Γ k
  | Sum.inr (Sum.inl k) => Mh.tm.Γ k
  | Sum.inr (Sum.inr _) => A

/-- Combined label type: 6 glue loop labels, Mf's labels, Mh's labels. -/
abbrev CombΛ := Fin 6 ⊕ Mf.tm.Λ ⊕ Mh.tm.Λ

/-- Combined internal state type: scratch Option A, Mf's state, Mh's state. -/
abbrev Combσ := Option A ⊕ Mf.tm.σ ⊕ Mh.tm.σ

/-- Explicit transparent DecidableEq instance for CombK. -/
def combDecEq : DecidableEq (CombK Mf Mh) :=
  @instDecidableEqSum _ _ Mf.tm.kDecidableEq
    (@instDecidableEqSum _ _ Mh.tm.kDecidableEq (inferInstance : DecidableEq (Fin 3)))

def getF (s : Combσ Mf Mh) : Mf.tm.σ :=
  match s with
  | Sum.inr (Sum.inl v) => v
  | _ => Mf.tm.initialState

def getH (s : Combσ Mf Mh) : Mh.tm.σ :=
  match s with
  | Sum.inr (Sum.inr v) => v
  | _ => Mh.tm.initialState

def isSomeBool (s : Combσ Mf Mh) : Bool :=
  match s with
  | Sum.inl (some _) => true
  | _ => false

def getBool (s : Combσ Mf Mh) : A :=
  match s with
  | Sum.inl (some b) => b
  | _ => .blank

/-- Lift a statement of Mf to the combined machine, transitioning to label 2 (revF) on halt. -/
def liftStmtF : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ →
    TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | push k g q => push (Sum.inl k) (fun s => g (getF Mf Mh s)) (liftStmtF q)
  | peek k g q => peek (Sum.inl k) (fun s o => Sum.inr (Sum.inl (g (getF Mf Mh s) o))) (liftStmtF q)
  | pop k g q => pop (Sum.inl k) (fun s o => Sum.inr (Sum.inl (g (getF Mf Mh s) o))) (liftStmtF q)
  | load g q => load (fun s => Sum.inr (Sum.inl (g (getF Mf Mh s)))) (liftStmtF q)
  | branch g q₁ q₂ => branch (fun s => g (getF Mf Mh s)) (liftStmtF q₁) (liftStmtF q₂)
  | goto g => goto (fun s => Sum.inr (Sum.inl (g (getF Mf Mh s))))
  | halt => load (fun _ => Sum.inl none) (goto (fun _ => Sum.inl 2))

/-- Lift a statement of Mh to the combined machine, resetting var to initialState on halt. -/
def liftStmtH : TM2.Stmt Mh.tm.Γ Mh.tm.Λ Mh.tm.σ →
    TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | push k g q => push (Sum.inr (Sum.inl k)) (fun s => g (getH Mf Mh s)) (liftStmtH q)
  | peek k g q =>
      peek (Sum.inr (Sum.inl k)) (fun s o => Sum.inr (Sum.inr (g (getH Mf Mh s) o))) (liftStmtH q)
  | pop k g q =>
      pop (Sum.inr (Sum.inl k)) (fun s o => Sum.inr (Sum.inr (g (getH Mf Mh s) o))) (liftStmtH q)
  | load g q => load (fun s => Sum.inr (Sum.inr (g (getH Mf Mh s)))) (liftStmtH q)
  | branch g q₁ q₂ => branch (fun s => g (getH Mf Mh s)) (liftStmtH q₁) (liftStmtH q₂)
  | goto g => goto (fun s => Sum.inr (Sum.inr (g (getH Mf Mh s))))
  | halt => load (fun _ => Sum.inl none) halt

/-- Program of the combined machine. -/
def combProg : CombΛ Mf Mh → TM2.Stmt (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
  | Sum.inl 0 =>
      pop (Sum.inr (Sum.inr 0)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 1)) (getBool Mf Mh) (goto (fun _ => Sum.inl 0)))
          (goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
      pop (Sum.inr (Sum.inr 1)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 0)) (getBool Mf Mh)
            (push (Sum.inl Mf.tm.k₀) (fun s => Mf.inputAlphabet.invFun (getBool Mf Mh s))
              (goto (fun _ => Sum.inl 1))))
          (load (fun _ => Sum.inr (Sum.inl Mf.tm.initialState))
            (goto (fun _ => Sum.inr (Sum.inl Mf.tm.main)))))
  | Sum.inl 2 =>
      pop (Sum.inl Mf.tm.k₁) (fun _ o => Sum.inl (o.map Mf.outputAlphabet))
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 2)) (getBool Mf Mh) (goto (fun _ => Sum.inl 2)))
          (goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
      pop (Sum.inr (Sum.inr 2)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun s => Mh.inputAlphabet.invFun (getBool Mf Mh s))
            (goto (fun _ => Sum.inl 3)))
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun _ => Mh.inputAlphabet.invFun .bra)
            (goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
      pop (Sum.inr (Sum.inr 0)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inr 1)) (getBool Mf Mh) (goto (fun _ => Sum.inl 4)))
          (goto (fun _ => Sum.inl 5)))
  | Sum.inl 5 =>
      pop (Sum.inr (Sum.inr 1)) (fun _ o => Sum.inl o)
        (branch (isSomeBool Mf Mh)
          (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun s => Mh.inputAlphabet.invFun (getBool Mf Mh s))
            (push (Sum.inr (Sum.inl Mh.tm.k₀)) (fun _ => Mh.inputAlphabet.invFun .ket)
              (goto (fun _ => Sum.inl 5))))
          (load (fun _ => Sum.inr (Sum.inr Mh.tm.initialState))
            (goto (fun _ => Sum.inr (Sum.inr Mh.tm.main)))))
  | Sum.inr (Sum.inl l) => liftStmtF Mf Mh (Mf.tm.m l)
  | Sum.inr (Sum.inr l) => liftStmtH Mf Mh (Mh.tm.m l)

/-- The combined FinTM2 machine for x |-> h (x, f x). -/
def combTM : FinTM2 where
  K := CombK Mf Mh
  kDecidableEq := combDecEq Mf Mh
  kFin := by
    letI := Mf.tm.kFin
    letI := Mh.tm.kFin
    infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inl Mh.tm.k₁)
  Γ := CombΓ Mf Mh
  Λ := CombΛ Mf Mh
  main := Sum.inl 0
  ΛFin := by
    letI := Mf.tm.ΛFin
    letI := Mh.tm.ΛFin
    infer_instance
  σ := Combσ Mf Mh
  initialState := Sum.inl none
  σFin := by
    letI := Mf.tm.σFin
    letI := Mh.tm.σFin
    infer_instance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := combProg Mf Mh

/-- Assemble a combined stack function from Mf's stacks, Mh's stacks, and the 3 auxiliary stacks. -/
def mkStk (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) : ∀ k, List (CombΓ Mf Mh k)
  | Sum.inl k => sf k
  | Sum.inr (Sum.inl k) => sh k
  | Sum.inr (Sum.inr 0) => s0
  | Sum.inr (Sum.inr 1) => s1
  | Sum.inr (Sum.inr 2) => s2

def emptyF : ∀ k, List (Mf.tm.Γ k) := fun _ => []
def emptyH : ∀ k, List (Mh.tm.Γ k) := fun _ => []

lemma mkStk_update_inl {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) (k : Mf.tm.K) (val : List (Mf.tm.Γ k)) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inl k) val =
    mkStk Mf Mh (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf k val)
      sh s0 s1 s2 := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, mkStk]
    by_cases hk : k' = k
    · subst hk
      rw [dif_pos rfl, dif_pos rfl]
    · have hne : (Sum.inl k' : CombK Mf Mh) ≠ Sum.inl k := fun h => hk (Sum.inl.inj h)
      rw [dif_neg hne, dif_neg hk]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]
      rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i <;> (dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)])

lemma mkStk_update_inr_inl {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 : List A) (k : Mh.tm.K) (val : List (Mh.tm.Γ k)) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inl k)) val =
    mkStk Mf Mh sf
      (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh k val)
      s0 s1 s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]
    rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl k' =>
      dsimp only [Function.update, mkStk]
      by_cases hk : k' = k
      · subst hk
        rw [dif_pos rfl, dif_pos rfl]
      · have hne : (Sum.inr (Sum.inl k') : CombK Mf Mh) ≠ Sum.inr (Sum.inl k) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        rw [dif_neg hne, dif_neg hk]
    | inr i =>
      fin_cases i <;> (dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)])

lemma mkStk_update_0 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 0)) val =
    mkStk Mf Mh sf sh val s1 s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨0, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 0) := rfl
        rw [dif_pos heq]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma mkStk_update_1 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 1)) val =
    mkStk Mf Mh sf sh s0 val s2 := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨1, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 1) := rfl
        rw [dif_pos heq]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma mkStk_update_2 {inst : DecidableEq (CombK Mf Mh)}
    (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k))
    (s0 s1 s2 val : List A) :
    @Function.update (CombK Mf Mh) (fun k => List (CombΓ Mf Mh k)) inst
      (mkStk Mf Mh sf sh s0 s1 s2) (Sum.inr (Sum.inr 2)) val =
    mkStk Mf Mh sf sh s0 s1 val := by
  funext x
  cases x with
  | inl _ =>
    dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [Function.update, mkStk]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [Function.update, mkStk]
        have heq : (Sum.inr (Sum.inr ⟨2, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 2) := rfl
        rw [dif_pos heq]

/-- Single step helper for EvalsToInTime on a FinTM2. -/
def evals_step {tm : FinTM2} {a b : tm.Cfg} (hstep : tm.step a = some b) :
    EvalsToInTime tm.step a (some b) 1 where
  steps := 1
  evals_in_steps := hstep
  steps_le_m := le_rfl

/-- Lift EvalsToInTime bound by monotonicity on a FinTM2. -/
def evals_le {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg} {m₁ m₂ : ℕ}
    (he : EvalsToInTime tm.step a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime tm.step a b m₂ where
  steps := he.steps
  evals_in_steps := he.evals_in_steps
  steps_le_m := le_trans he.steps_le_m hle

/-- Helper: stepAux of liftStmtF mirrors stepAux of Mf.tm. -/
lemma stepAux_liftStmtF (q : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ)
    (v : Mf.tm.σ) (sf : ∀ k, List (Mf.tm.Γ k))
    (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    @TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
      (combDecEq Mf Mh) (liftStmtF Mf Mh q) (Sum.inr (Sum.inl v))
      (mkStk Mf Mh sf sh s0 s1 s2) =
    let res := @TM2.stepAux Mf.tm.K Mf.tm.Γ Mf.tm.Λ Mf.tm.σ Mf.tm.kDecidableEq q v sf
    match res.l with
    | some l' => ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl res.var),
        mkStk Mf Mh res.stk sh s0 s1 s2⟩
    | none => ⟨some (Sum.inl 2), Sum.inl none, mkStk Mf Mh res.stk sh s0 s1 s2⟩ := by
  induction q generalizing v sf with
  | push k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    rw [mkStk_update_inl]
    exact ih v _
  | peek k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    exact ih _ sf
  | pop k g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF, mkStk]
    rw [mkStk_update_inl]
    exact ih _ _
  | load g q ih =>
    dsimp only [liftStmtF, TM2.stepAux, getF]
    exact ih _ sf
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmtF, TM2.stepAux, getF]
    cases g v
    · simpa only [cond_false] using ih₂ v sf
    · simpa only [cond_true] using ih₁ v sf
  | goto g =>
    rfl
  | halt =>
    rfl

/-- Helper: stepAux of liftStmtH mirrors stepAux of Mh.tm. -/
lemma stepAux_liftStmtH (q : TM2.Stmt Mh.tm.Γ Mh.tm.Λ Mh.tm.σ)
    (v : Mh.tm.σ) (sf : ∀ k, List (Mf.tm.Γ k))
    (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    @TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
      (combDecEq Mf Mh) (liftStmtH Mf Mh q) (Sum.inr (Sum.inr v))
      (mkStk Mf Mh sf sh s0 s1 s2) =
    let res := @TM2.stepAux Mh.tm.K Mh.tm.Γ Mh.tm.Λ Mh.tm.σ Mh.tm.kDecidableEq q v sh
    match res.l with
    | some l' => ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr res.var),
        mkStk Mf Mh sf res.stk s0 s1 s2⟩
    | none => ⟨none, Sum.inl none, mkStk Mf Mh sf res.stk s0 s1 s2⟩ := by
  induction q generalizing v sh with
  | push k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    rw [mkStk_update_inr_inl]
    exact ih v _
  | peek k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    exact ih _ sh
  | pop k g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH, mkStk]
    rw [mkStk_update_inr_inl]
    exact ih _ _
  | load g q ih =>
    dsimp only [liftStmtH, TM2.stepAux, getH]
    exact ih _ sh
  | branch g q₁ q₂ ih₁ ih₂ =>
    dsimp only [liftStmtH, TM2.stepAux, getH]
    cases g v
    · simpa only [cond_false] using ih₂ v sh
    · simpa only [cond_true] using ih₁ v sh
  | goto g =>
    rfl
  | halt =>
    rfl

/-- Simulation of Mf.tm inside combTM for n steps until reaching a halting configuration. -/
lemma simF (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 s2 : List A) :
    ∀ (n : ℕ) (c : Mf.tm.Cfg) (out : Mf.tm.Cfg),
      (flip bind Mf.tm.step)^[n] (some c) = some out →
      ∀ l0 : Mf.tm.Λ, c.l = some l0 →
      (flip bind (combTM Mf Mh).step)^[n]
        (some ⟨some (Sum.inr (Sum.inl l0)), Sum.inr (Sum.inl c.var),
          mkStk Mf Mh c.stk sh s0 s1 s2⟩) =
      match out.l with
      | some l' => some ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl out.var),
          mkStk Mf Mh out.stk sh s0 s1 s2⟩
      | none => some ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh out.stk sh s0 s1 s2⟩
  | 0, c, out, hev, l0, hl0 => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
    subst hev
    simp [hl0]
  | n + 1, c, out, hev, l0, hl0 => by
    rw [Function.iterate_succ_apply] at hev ⊢
    cases c with
    | mk cl cv cs =>
      simp only at hl0
      subst hl0
      let next : Mf.tm.Cfg :=
        @TM2.stepAux Mf.tm.K Mf.tm.Γ Mf.tm.Λ Mf.tm.σ Mf.tm.kDecidableEq (Mf.tm.m l0) cv cs
      have hev' : (flip bind Mf.tm.step)^[n] (some next) = some out := hev
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (@TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
          (combDecEq Mf Mh) (liftStmtF Mf Mh (Mf.tm.m l0)) (Sum.inr (Sum.inl cv))
          (mkStk Mf Mh cs sh s0 s1 s2))) = _
      rw [stepAux_liftStmtF]
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (match next.l with
          | some l' => ⟨some (Sum.inr (Sum.inl l')), Sum.inr (Sum.inl next.var),
              mkStk Mf Mh next.stk sh s0 s1 s2⟩
          | none => ⟨some (Sum.inl 2), Sum.inl none,
              mkStk Mf Mh next.stk sh s0 s1 s2⟩)) = _
      cases hnl : next.l with
      | none =>
        cases n with
        | zero =>
          have hne : next = out := Option.some.inj hev'
          rw [← hne, Function.iterate_zero_apply, hnl]
        | succ m =>
          rw [Function.iterate_succ_apply] at hev'
          have hstep_none : ∀ cfg : Mf.tm.Cfg, cfg.l = none → Mf.tm.step cfg = none := by
            rintro ⟨l, v, s⟩ hl
            simp only at hl
            subst hl
            rfl
          have hnone : Mf.tm.step next = none := hstep_none next hnl
          have hev'' : (flip bind Mf.tm.step)^[m] (Mf.tm.step next) = some out := hev'
          rw [hnone] at hev''
          have hnone_iter : ∀ k, (flip bind Mf.tm.step)^[k] none = none := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply]; exact ih
          rw [hnone_iter] at hev''
          cases hev''
      | some l1 =>
        exact simF sh s0 s1 s2 n next out hev' l1 hnl

/-- Simulation of Mh.tm inside combTM for n steps until reaching a halting configuration. -/
lemma simH (sf : ∀ k, List (Mf.tm.Γ k)) (s0 s1 s2 : List A) :
    ∀ (n : ℕ) (c : Mh.tm.Cfg) (out : Mh.tm.Cfg),
      (flip bind Mh.tm.step)^[n] (some c) = some out →
      ∀ l0 : Mh.tm.Λ, c.l = some l0 →
      (flip bind (combTM Mf Mh).step)^[n]
        (some ⟨some (Sum.inr (Sum.inr l0)), Sum.inr (Sum.inr c.var),
          mkStk Mf Mh sf c.stk s0 s1 s2⟩) =
      match out.l with
      | some l' => some ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr out.var),
          mkStk Mf Mh sf out.stk s0 s1 s2⟩
      | none => some ⟨none, Sum.inl none,
          mkStk Mf Mh sf out.stk s0 s1 s2⟩
  | 0, c, out, hev, l0, hl0 => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
    subst hev
    simp [hl0]
  | n + 1, c, out, hev, l0, hl0 => by
    rw [Function.iterate_succ_apply] at hev ⊢
    cases c with
    | mk cl cv cs =>
      simp only at hl0
      subst hl0
      let next : Mh.tm.Cfg :=
        @TM2.stepAux Mh.tm.K Mh.tm.Γ Mh.tm.Λ Mh.tm.σ Mh.tm.kDecidableEq (Mh.tm.m l0) cv cs
      have hev' : (flip bind Mh.tm.step)^[n] (some next) = some out := hev
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (@TM2.stepAux (CombK Mf Mh) (CombΓ Mf Mh) (CombΛ Mf Mh) (Combσ Mf Mh)
          (combDecEq Mf Mh) (liftStmtH Mf Mh (Mh.tm.m l0)) (Sum.inr (Sum.inr cv))
          (mkStk Mf Mh sf cs s0 s1 s2))) = _
      rw [stepAux_liftStmtH]
      change (flip bind (combTM Mf Mh).step)^[n]
        (some (match next.l with
          | some l' => ⟨some (Sum.inr (Sum.inr l')), Sum.inr (Sum.inr next.var),
              mkStk Mf Mh sf next.stk s0 s1 s2⟩
          | none => ⟨none, Sum.inl none,
              mkStk Mf Mh sf next.stk s0 s1 s2⟩)) = _
      cases hnl : next.l with
      | none =>
        cases n with
        | zero =>
          have hne : next = out := Option.some.inj hev'
          rw [← hne, Function.iterate_zero_apply, hnl]
        | succ m =>
          rw [Function.iterate_succ_apply] at hev'
          have hstep_none : ∀ cfg : Mh.tm.Cfg, cfg.l = none → Mh.tm.step cfg = none := by
            rintro ⟨l, v, s⟩ hl
            simp only at hl
            subst hl
            rfl
          have hnone : Mh.tm.step next = none := hstep_none next hnl
          have hev'' : (flip bind Mh.tm.step)^[m] (Mh.tm.step next) = some out := hev'
          rw [hnone] at hev''
          have hnone_iter : ∀ k, (flip bind Mh.tm.step)^[k] none = none := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply]; exact ih
          rw [hnone_iter] at hev''
          cases hev''
      | some l1 =>
        exact simH sf s0 s1 s2 n next out hev' l1 hnl

-- Phase 0 (copyIn): pop s0 into s1
def phase0 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s0 s1 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh sf sh [] (s0.reverse ++ s1) s2⟩)
        (s0.length + 1)
  | [], s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh [] s1 s2⟩ =
        some ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh sf sh [] s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_0]
      rfl
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 0), v, mkStk Mf Mh sf sh (b :: bs) s1 s2⟩ =
        some ⟨some (Sum.inl 0), Sum.inl (some b), mkStk Mf Mh sf sh bs (b :: s1) s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_1]
      rfl
    have hrest := phase0 sf sh s2 (Sum.inl (some b)) bs (b :: s1)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm] using htr

-- Phase 1 (dupIn): pop s1, push to s0 and to Mf.k₀, then start Mf
def phase1 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s1 s0 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
              (s1.reverse.map Mf.inputAlphabet.invFun ++ sf Mf.tm.k₀))
            sh (s1.reverse ++ s0) [] s2⟩)
        (s1.length + 1)
  | [], s0 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 [] s2⟩ =
        some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh sf sh s0 [] s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_1]
      rfl
    have hupd : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
        (sf Mf.tm.k₀) = sf := by
      funext k
      dsimp only [Function.update]
      by_cases hk : k = Mf.tm.k₀
      · subst hk; rw [dif_pos rfl]
      · rw [dif_neg hk]
    simpa only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil, Nat.zero_add,
      hupd] using evals_step hst
  | b :: bs, s0 => by
    let sf' := @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
      (Mf.inputAlphabet.invFun b :: sf Mf.tm.k₀)
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 1), v, mkStk Mf Mh sf sh s0 (b :: bs) s2⟩ =
        some ⟨some (Sum.inl 1), Sum.inl (some b), mkStk Mf Mh sf' sh (b :: s0) bs s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_1]
      dsimp only [mkStk]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_inl]
      rfl
    have hrest := phase1 sf' sh s2 (Sum.inl (some b)) bs (b :: s0)
    have hupd2 :
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf' Mf.tm.k₀
          (bs.reverse.map Mf.inputAlphabet.invFun ++ sf' Mf.tm.k₀) =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₀
          ((b :: bs).reverse.map Mf.inputAlphabet.invFun ++ sf Mf.tm.k₀) := by
      funext k
      dsimp only [sf', Function.update]
      by_cases hk : k = Mf.tm.k₀
      · subst hk
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      · rw [dif_neg hk, dif_neg hk, dif_neg hk]
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [hupd2, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using htr

-- Phase 2 (revF): pop Mf.k₁ into s2
def phase2 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 : List A)
    (v : Combσ Mf Mh) :
    ∀ (l : List (Mf.tm.Γ Mf.tm.k₁)) (s2 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ l)
            sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 ((l.map Mf.outputAlphabet).reverse ++ s2)⟩)
        (l.length + 1)
  | [], s2 => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 s2⟩ =
        some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
            sh s0 s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk]
      have hself : (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          sf Mf.tm.k₁ []) Mf.tm.k₁ = [] := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      rw [hself]
      dsimp only [List.head?, List.tail, Option.map_none, isSomeBool, cond_false]
      rw [mkStk_update_inl]
      have hidem : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [])
          Mf.tm.k₁ [] =
          @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ [] := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mf.tm.k₁
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hidem]
      rfl
    simpa only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | c :: cs, s2 => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 2), v,
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁
              (c :: cs))
            sh s0 s1 s2⟩ =
        some ⟨some (Sum.inl 2), Sum.inl (some (Mf.outputAlphabet c)),
          mkStk Mf Mh
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ cs)
            sh s0 s1 (Mf.outputAlphabet c :: s2)⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk]
      have hself : (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          sf Mf.tm.k₁ (c :: cs)) Mf.tm.k₁ = c :: cs := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      rw [hself]
      dsimp only [List.head?, List.tail, Option.map_some, isSomeBool, getBool, cond_true]
      rw [mkStk_update_inl]
      dsimp only [mkStk]
      rw [mkStk_update_2]
      have hidem : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁
            (c :: cs))
          Mf.tm.k₁ cs =
          @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf Mf.tm.k₁ cs := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mf.tm.k₁
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hidem]
      rfl
    have hrest := phase2 sf sh s0 s1 (Sum.inl (some (Mf.outputAlphabet c))) cs
      (Mf.outputAlphabet c :: s2)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (cs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using htr

-- Phase 3 (pushF): pop s2, push encoded to Mh.k₀; at end push false terminator & goto 4
def phase3 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s1 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s2 : List A) (acc : List (Mh.tm.Γ Mh.tm.k₀)),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 s2⟩
        (some ⟨some (Sum.inl 4), Sum.inl none,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .bra :: (s2.reverse.map Mh.inputAlphabet.invFun ++ acc)))
            s0 s1 []⟩)
        (s2.length + 1)
  | [], acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 []⟩ =
        some ⟨some (Sum.inl 4), Sum.inl none,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .bra :: acc))
            s0 s1 []⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, cond_false]
      rw [mkStk_update_2]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun .bra :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun .bra :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself, hidem]
      rfl
    simpa only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 3), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 (b :: bs)⟩ =
        some ⟨some (Sum.inl 3), Sum.inl (some b),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun b :: acc))
            s0 s1 bs⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, getBool, cond_true]
      rw [mkStk_update_2]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself, hidem]
      rfl
    have hrest := phase3 sf sh s0 s1 (Sum.inl (some b)) bs (Mh.inputAlphabet.invFun b :: acc)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm] using htr

-- Phase 4 (revA): pop s0 into s1
def phase4 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s0 s1 : List A),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh s0 s1 s2⟩
        (some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh sf sh [] (s0.reverse ++ s1) s2⟩)
        (s0.length + 1)
  | [], s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh [] s1 s2⟩ =
        some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh sf sh [] s1 s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_0]
      rfl
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      evals_step hst
  | b :: bs, s1 => by
    have hst : (combTM Mf Mh).step ⟨some (Sum.inl 4), v, mkStk Mf Mh sf sh (b :: bs) s1 s2⟩ =
        some ⟨some (Sum.inl 4), Sum.inl (some b), mkStk Mf Mh sf sh bs (b :: s1) s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool, getBool,
        List.head?, List.tail, cond_true]
      rw [mkStk_update_0]
      dsimp only [mkStk]
      rw [mkStk_update_1]
      rfl
    have hrest := phase4 sf sh s2 (Sum.inl (some b)) bs (b :: s1)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm] using htr

/-- Prepending `true :: b` for each element of `s1` in reverse produces `delimit` prefix. -/
def delimitPrefix : List A → List A
  | [] => []
  | b :: bs => Computability.Γ'.ket :: b :: delimitPrefix bs

lemma delimit_eq_delimitPrefix_append (l : List A) :
    delimit l = delimitPrefix l ++ [.bra] := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [delimit, delimitPrefix, ih]

lemma delimitPrefix_append (l₁ l₂ : List A) :
    delimitPrefix (l₁ ++ l₂) = delimitPrefix l₁ ++ delimitPrefix l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih => simp [delimitPrefix, ih]

-- Phase 5 (pushDelimitA): pop s1, push b then true onto Mh.k₀; when done, start Mh
def phase5 (sf : ∀ k, List (Mf.tm.Γ k)) (sh : ∀ k, List (Mh.tm.Γ k)) (s0 s2 : List A)
    (v : Combσ Mf Mh) :
    ∀ (s1 : List A) (acc : List (Mh.tm.Γ Mh.tm.k₀)),
      EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 s1 s2⟩
        (some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              ((delimitPrefix s1.reverse).map Mh.inputAlphabet.invFun ++ acc))
            s0 [] s2⟩)
        (s1.length + 1)
  | [], acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 [] s2⟩ =
        some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 [] s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, isSomeBool,
        List.head?, List.tail, cond_false]
      rw [mkStk_update_1]
      rfl
    simpa only [List.reverse_nil, delimitPrefix, List.map_nil, List.nil_append, List.length_nil,
      Nat.zero_add] using evals_step hst
  | b :: bs, acc => by
    have hst : (combTM Mf Mh).step
        ⟨some (Sum.inl 5), v,
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
            s0 (b :: bs) s2⟩ =
        some ⟨some (Sum.inl 5), Sum.inl (some b),
          mkStk Mf Mh sf
            (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
              (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc))
            s0 bs s2⟩ := by
      dsimp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, mkStk, List.head?, List.tail,
        isSomeBool, getBool, cond_true]
      rw [mkStk_update_1]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself1 : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ acc) Mh.tm.k₀ = acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem1 : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀ acc)
          Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself1, hidem1]
      dsimp only [mkStk]
      rw [mkStk_update_inr_inl]
      have hself2 : (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          sh Mh.tm.k₀ (Mh.inputAlphabet.invFun b :: acc)) Mh.tm.k₀ =
          Mh.inputAlphabet.invFun b :: acc := by
        dsimp only [Function.update]; rw [dif_pos rfl]
      have hidem2 : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (@Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun b :: acc))
          Mh.tm.k₀ (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc) =
          @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq sh Mh.tm.k₀
            (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc) := by
        funext k; dsimp only [Function.update]
        by_cases hk : k = Mh.tm.k₀
        · subst hk; simp only [dif_pos]
        · simp only [dif_neg hk]
      rw [hself2, hidem2]
      rfl
    have hrest := phase5 sf sh s0 s2 (Sum.inl (some b)) bs
      (Mh.inputAlphabet.invFun .ket :: Mh.inputAlphabet.invFun b :: acc)
    have htr := EvalsToInTime.trans (combTM Mf Mh).step 1 (bs.length + 1) _ _ _
      (evals_step hst) hrest
    simpa only [List.reverse_cons, delimitPrefix_append, delimitPrefix, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.add_comm] using htr

/-- Polynomial evaluation on ℕ is monotone. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact add_le_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Equivalence between the combined machine's input alphabet and Bool. -/
def combInputEquiv : (combTM Mf Mh).Γ (combTM Mf Mh).k₀ ≃ A :=
  Equiv.refl A

lemma initList_comb (l : List A) :
    initList (combTM Mf Mh) (l.map (combInputEquiv Mf Mh).invFun) =
    ⟨some (Sum.inl 0), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) l [] []⟩ := by
  have hmap : l.map (combInputEquiv Mf Mh).invFun =
      (l : List ((combTM Mf Mh).Γ (combTM Mf Mh).k₀)) := List.map_id l
  rw [hmap]
  dsimp only [initList, combTM]
  congr 1
  funext k
  cases k with
  | inl _ =>
    dsimp only [mkStk, emptyF]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl _ =>
      dsimp only [mkStk, emptyH]; rw [dif_neg (by simp)]
    | inr i =>
      fin_cases i
      · dsimp only [mkStk]
        have heq : (Sum.inr (Sum.inr ⟨0, by omega⟩) : CombK Mf Mh) = Sum.inr (Sum.inr 0) := rfl
        rw [dif_pos heq]; rfl
      · dsimp only [mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]
      · dsimp only [mkStk]
        rw [dif_neg (by intro h; injection h with h; injection h with h; exact absurd h (by decide))]

lemma haltList_comb (out : List (Mh.tm.Γ Mh.tm.k₁)) :
    haltList (combTM Mf Mh) out =
    ⟨none, Sum.inl none, mkStk Mf Mh (emptyF Mf) (haltList Mh.tm out).stk [] [] []⟩ := by
  dsimp only [haltList, combTM]
  congr 1
  funext k
  cases k with
  | inl _ =>
    dsimp only [mkStk, emptyF]; rw [dif_neg (by simp)]
  | inr x =>
    cases x with
    | inl k' =>
      dsimp only [mkStk]
      by_cases hk : k' = Mh.tm.k₁
      · subst hk; rw [dif_pos rfl, dif_pos rfl]
      · have hne : (Sum.inr (Sum.inl k') : CombK Mf Mh) ≠ Sum.inr (Sum.inl Mh.tm.k₁) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        rw [dif_neg hne, dif_neg hk]
    | inr i =>
      fin_cases i <;> (dsimp only [mkStk]; rw [dif_neg (by simp)])

lemma update_emptyF_eq_initStk (l : List (Mf.tm.Γ Mf.tm.k₀)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (emptyF Mf) Mf.tm.k₀ l =
    (initList Mf.tm l).stk := by
  funext k
  unfold Function.update initList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

lemma update_emptyH_eq_initStk (l : List (Mh.tm.Γ Mh.tm.k₀)) :
    @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq (emptyH Mh) Mh.tm.k₀ l =
    (initList Mh.tm l).stk := by
  funext k
  unfold Function.update initList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

lemma update_emptyF_eq_haltStk (l : List (Mf.tm.Γ Mf.tm.k₁)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (emptyF Mf) Mf.tm.k₁ l =
    (haltList Mf.tm l).stk := by
  funext k
  unfold Function.update haltList
  dsimp only
  split_ifs with h1
  · subst h1; rfl
  · rfl

/-- The polynomial time bound of the combined machine. -/
noncomputable def combTime : Polynomial ℕ :=
  let Cf := tmMaxPush Mf.tm
  let argPoly := C 1 + C 3 * X + C Cf * Mf.time
  C 6 + C 6 * X + C (2 * Cf + 1) * Mf.time + Mh.time.comp argPoly

/-- Main construction: `TM2ComputableInPolyTime` for `fun x => h (x, f x)`. -/
noncomputable def combComputable :
    TM2ComputableInPolyTime ea ec
      (fun x => h (x, f x)) where
  tm := combTM Mf Mh
  inputAlphabet := combInputEquiv Mf Mh
  outputAlphabet := Mh.outputAlphabet
  time := combTime Mf Mh
  outputsFun x := by
    let la := ea x
    let lb := eb (f x)
    let lc := ec (h (x, f x))
    let Cf := tmMaxPush Mf.tm
    have hf := Mf.outputsFun x
    have hh := Mh.outputsFun (x, f x)
    have hlb_len : lb.length ≤ la.length + Mf.time.eval la.length * Cf := by
      have hlen := outputsInTime_len_le Mf.tm (la.map Mf.inputAlphabet.invFun)
        (lb.map Mf.outputAlphabet.invFun) (Mf.time.eval la.length) hf
      simpa using hlen
    -- Phase 0: copyIn
    have p0 : EvalsToInTime (combTM Mf Mh).step
        (initList (combTM Mf Mh) (la.map (combInputEquiv Mf Mh).invFun))
        (some ⟨some (Sum.inl 1), Sum.inl none,
          mkStk Mf Mh (emptyF Mf) (emptyH Mh) [] la.reverse []⟩)
        (la.length + 1) := by
      have h0 := phase0 Mf Mh (emptyF Mf) (emptyH Mh) [] (Sum.inl none) la []
      rw [initList_comb]
      simpa only [List.append_nil] using h0
    -- Phase 1: dupIn
    have p1 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 1), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) [] la.reverse []⟩
        (some ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh (initList Mf.tm (la.map Mf.inputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩)
        (la.length + 1) := by
      have h1 := phase1 Mf Mh (emptyF Mf) (emptyH Mh) [] (Sum.inl none) la.reverse []
      simpa only [List.reverse_reverse, List.length_reverse, List.append_nil, emptyF,
        update_emptyF_eq_initStk] using h1
    have p01 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p0 p1
    -- Phase F: simulate Mf
    have hsimF_eq := simF Mf Mh (emptyH Mh) la [] [] hf.steps
      (initList Mf.tm (la.map Mf.inputAlphabet.invFun))
      (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun))
      hf.evals_in_steps Mf.tm.main rfl
    have pF : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inr (Sum.inl Mf.tm.main)), Sum.inr (Sum.inl Mf.tm.initialState),
          mkStk Mf Mh (initList Mf.tm (la.map Mf.inputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩
        (some ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩)
        (Mf.time.eval la.length) :=
      ⟨⟨hf.steps, by simpa only [initList, haltList] using hsimF_eq⟩, hf.steps_le_m⟩
    have p01F := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01 pF
    -- Phase 2: revF
    have p2 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 2), Sum.inl none,
          mkStk Mf Mh (haltList Mf.tm (lb.map Mf.outputAlphabet.invFun)).stk (emptyH Mh) la [] []⟩
        (some ⟨some (Sum.inl 3), Sum.inl none,
          mkStk Mf Mh (emptyF Mf) (emptyH Mh) la [] lb.reverse⟩)
        (lb.length + 1) := by
      have h2 := phase2 Mf Mh (emptyF Mf) (emptyH Mh) la [] (Sum.inl none)
        (lb.map Mf.outputAlphabet.invFun) []
      have hmap_lb : (lb.map Mf.outputAlphabet.invFun).map Mf.outputAlphabet = lb := by
        simp [List.map_map]
      have hempty : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (emptyF Mf) Mf.tm.k₁ [] = emptyF Mf := by
        funext k; unfold Function.update; split_ifs with hk
        · subst hk; rfl
        · rfl
      simpa only [update_emptyF_eq_haltStk, hempty, hmap_lb, List.append_nil, List.length_map] using h2
    have p01F2 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F p2
    -- Phase 3: pushF
    let sh3 := @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
      (emptyH Mh) Mh.tm.k₀ (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun)
    have p3 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 3), Sum.inl none, mkStk Mf Mh (emptyF Mf) (emptyH Mh) la [] lb.reverse⟩
        (some ⟨some (Sum.inl 4), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 la [] []⟩)
        (lb.length + 1) := by
      have h3 := phase3 Mf Mh (emptyF Mf) (emptyH Mh) la [] (Sum.inl none) lb.reverse []
      have hemptyH : @Function.update Mh.tm.K (fun k => List (Mh.tm.Γ k)) Mh.tm.kDecidableEq
          (emptyH Mh) Mh.tm.k₀ [] = emptyH Mh := by
        funext k; unfold Function.update; split_ifs with hk
        · subst hk; rfl
        · rfl
      simpa only [sh3, hemptyH, List.reverse_reverse, List.length_reverse, List.append_nil] using h3
    have p01F23 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F2 p3
    -- Phase 4: revA
    have p4 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 4), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 la [] []⟩
        (some ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 [] la.reverse []⟩)
        (la.length + 1) := by
      have h4 := phase4 Mf Mh (emptyF Mf) sh3 [] (Sum.inl none) la []
      simpa only [List.append_nil] using h4
    have p01F234 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F23 p4
    -- Phase 5: pushDelimitA
    have hpair_enc : pair ea eb (x, f x) = delimit la ++ lb := rfl
    have hmh_in : (delimitPrefix la).map Mh.inputAlphabet.invFun ++
        (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun) =
        (pair ea eb (x, f x)).map Mh.inputAlphabet.invFun := by
      rw [hpair_enc, delimit_eq_delimitPrefix_append]
      simp [List.map_append, List.append_assoc]
    have p5 : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inl 5), Sum.inl none, mkStk Mf Mh (emptyF Mf) sh3 [] la.reverse []⟩
        (some ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh (emptyF Mf)
            (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun)).stk [] [] []⟩)
        (la.length + 1) := by
      have h5 := phase5 Mf Mh (emptyF Mf) (emptyH Mh) [] [] (Sum.inl none) la.reverse
        (Mh.inputAlphabet.invFun .bra :: lb.map Mh.inputAlphabet.invFun)
      simpa only [sh3, List.reverse_reverse, List.length_reverse, hmh_in,
        update_emptyH_eq_initStk] using h5
    have p01F2345 := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F234 p5
    -- Phase H: simulate Mh
    have hsimH_eq := simH Mf Mh (emptyF Mf) [] [] [] hh.steps
      (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun))
      (haltList Mh.tm (lc.map Mh.outputAlphabet.invFun))
      hh.evals_in_steps Mh.tm.main rfl
    have pH : EvalsToInTime (combTM Mf Mh).step
        ⟨some (Sum.inr (Sum.inr Mh.tm.main)), Sum.inr (Sum.inr Mh.tm.initialState),
          mkStk Mf Mh (emptyF Mf)
            (initList Mh.tm ((pair ea eb (x, f x)).map Mh.inputAlphabet.invFun)).stk [] [] []⟩
        (some (haltList (combTM Mf Mh) (lc.map Mh.outputAlphabet.invFun)))
        (Mh.time.eval (pair ea eb (x, f x)).length) :=
      ⟨⟨hh.steps, Eq.trans hsimH_eq
        (congrArg some (haltList_comb Mf Mh (lc.map Mh.outputAlphabet.invFun)).symm)⟩, hh.steps_le_m⟩
    have pAll := EvalsToInTime.trans (combTM Mf Mh).step _ _ _ _ _ p01F2345 pH
    -- Bound total time by combTime.eval la.length
    have hpair_len : (pair ea eb (x, f x)).length ≤ 1 + 3 * la.length + Cf * Mf.time.eval la.length := by
      rw [hpair_enc, List.length_append, length_delimit]
      have : Mf.time.eval la.length * Cf = Cf * Mf.time.eval la.length := Nat.mul_comm _ _
      omega
    have hmh_bound : Mh.time.eval (pair ea eb (x, f x)).length ≤
        (Mh.time.comp (C 1 + C 3 * X + C Cf * Mf.time)).eval la.length := by
      rw [Polynomial.eval_comp]
      have heval : (C 1 + C 3 * X + C Cf * Mf.time).eval la.length =
          1 + 3 * la.length + Cf * Mf.time.eval la.length := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [heval]
      exact poly_eval_mono Mh.time hpair_len
    have htime_bound :
        Mh.time.eval (pair ea eb (x, f x)).length +
          ((la.length + 1) + ((la.length + 1) + ((lb.length + 1) +
            ((lb.length + 1) + (Mf.time.eval la.length + ((la.length + 1) + (la.length + 1))))))) ≤
        (combTime Mf Mh).eval la.length := by
      have hct : (combTime Mf Mh).eval la.length =
          6 + 6 * la.length + (2 * Cf + 1) * Mf.time.eval la.length +
            (Mh.time.comp (C 1 + C 3 * X + C Cf * Mf.time)).eval la.length := by
        simp [combTime, Cf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hct]
      have hcomm : Mf.time.eval la.length * Cf = Cf * Mf.time.eval la.length := Nat.mul_comm _ _
      have h2lb : 2 * lb.length ≤ 2 * la.length + 2 * Cf * Mf.time.eval la.length := by
        have := Nat.mul_le_mul_left 2 hlb_len
        linarith
      linarith
    exact evals_le pAll htime_bound

end CombinedMachine

end RoutingPairing

namespace RoutingTransducer
open Turing Function

inductive Port | input | buffer | output deriving DecidableEq
instance : Fintype Port := ⟨{.input,.buffer,.output}, by intro k; cases k <;> simp⟩
abbrev Alp (A B : Type) : Port → Type
  | .input => A
  | .buffer | .output => B
inductive Label (Q A : Type) | scan (q : Q) | emit (q : Q) (a : A) | finish (q : Q) | restore deriving Fintype
abbrev Reg (A B : Type) := Option A × Option B
abbrev Code (A B Q : Type) := TM2.Stmt (Alp A B) (Label Q A) (Reg A B)

structure Spec (A B Q : Type) where
  initial : Q
  read : Q → A → Q × List B
  tail : Q → List B

def next (q : Label Q A) : Code A B Q := .load (fun _ => (none,none)) (.goto (fun _ => q))
def halt : Code A B Q := .load (fun _ => (none,none)) .halt

def write (rev : Bool) (xs : List B) (p : Code A B Q) : Code A B Q :=
  xs.foldr (fun b t => if rev then .push .output (fun _ => b) t else .push .buffer (fun _ => b) t) p

def prog [Inhabited B] (m : Spec A B Q) (rev : Bool) : Label Q A → Code A B Q
  | .scan q => .pop .input (fun _ a => (a,none)) (.goto (fun r => r.1.elim (.finish q) (.emit q)))
  | .emit q a => write rev (m.read q a).2 (next (.scan (m.read q a).1))
  | .finish q => write rev (m.tail q) (if rev then halt else next .restore)
  | .restore => .pop .buffer (fun _ b => (none,b)) (.branch (fun r => r.2.isSome)
      (.push .output (fun r => r.2.getD default) (next .restore)) halt)

def machine [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q) (rev : Bool) : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ := Alp A B
  Λ := Label Q A
  main := .scan m.initial
  σ := Reg A B
  initialState := (none,none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := prog m rev

structure Tapes (A B : Type) where
  inp : List A
  buf : List B
  out : List B
def Tapes.get (x : Tapes A B) : ∀ j, List (Alp A B j)
  | .input => x.inp
  | .buffer => x.buf
  | .output => x.out

theorem input_update (x : Tapes A B) (l : List A) :
    update x.get .input l = ({x with inp:=l}:Tapes A B).get := by funext j; cases j <;> rfl
theorem buffer_update (x : Tapes A B) (l : List B) :
    update x.get .buffer l = ({x with buf:=l}:Tapes A B).get := by funext j; cases j <;> rfl
theorem output_update (x : Tapes A B) (l : List B) :
    update x.get .output l = ({x with out:=l}:Tapes A B).get := by funext j; cases j <;> rfl

def stage (rev : Bool) (s : List A) (acc : List B) : Tapes A B :=
  if rev then ⟨s,[],acc⟩ else ⟨s,acc,[]⟩

theorem write_spec (rev : Bool) (ys : List B) (p : Code A B Q) (r : Reg A B) (s : List A) (acc : List B) :
    TM2.stepAux (write rev ys p) r (stage rev s acc).get =
      TM2.stepAux p r (stage rev s (ys.reverse++acc)).get := by
  induction ys generalizing acc with
  | nil => simp only [write,List.foldr_nil,List.reverse_nil,List.nil_append]
  | cons b bs ih =>
    cases rev with
    | false =>
      change TM2.stepAux (write false bs p) r (update (stage false s acc).get .buffer (b::acc)) = _
      rw [buffer_update]
      simpa [stage,List.reverse_cons,List.append_assoc] using ih (b::acc)
    | true =>
      change TM2.stepAux (write true bs p) r (update (stage true s acc).get .output (b::acc)) = _
      rw [output_update]
      simpa [stage,List.reverse_cons,List.append_assoc] using ih (b::acc)

def walk (m : Spec A B Q) : Q → List A → Q × List B
  | q, [] => (q,[])
  | q, a::as =>
    let z := m.read q a
    let t := walk m z.1 as
    (t.1,z.2++t.2)

def run (m : Spec A B Q) (s : List A) :=
  let z := walk m m.initial s
  z.2++m.tail z.1

section
variable [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q) (rev : Bool)

def cfg (q : Option (Label Q A)) (s : Tapes A B) (r : Reg A B := (none,none)) : (machine m rev).Cfg :=
  ⟨q,r,s.get⟩
def Runs (n : ℕ) (x y : (machine m rev).Cfg) : Prop :=
  (flip Option.bind (machine m rev).step)^[n] (some x)=some y
theorem trans {i j : ℕ} {x y z : (machine m rev).Cfg} (h : Runs m rev i x y) (g : Runs m rev j y z) :
    Runs m rev (i+j) x z := by unfold Runs at *; rwa [Nat.add_comm,iterate_add_apply,h]

theorem scan_done (q : Q) (acc : List B) : Runs m rev 1 (cfg m rev (some (.scan q)) (stage rev [] acc))
    (cfg m rev (some (.finish q)) (stage rev [] acc)) := by
  cases rev with
  | false =>
    change some (TM2.Cfg.mk (some (.finish q)) (none,none) (update (stage false [] acc).get .input [])) = some (cfg m false _ _)
    rw [input_update]; rfl
  | true =>
    change some (TM2.Cfg.mk (some (.finish q)) (none,none) (update (stage true [] acc).get .input [])) = some (cfg m true _ _)
    rw [input_update]; rfl

theorem scan_one (q : Q) (a : A) (as : List A) (acc : List B) :
    Runs m rev 2 (cfg m rev (some (.scan q)) (stage rev (a::as) acc))
      (cfg m rev (some (.scan (m.read q a).1)) (stage rev as ((m.read q a).2.reverse++acc))) := by
  have h : Runs m rev 1 (cfg m rev (some (.scan q)) (stage rev (a::as) acc))
      (cfg m rev (some (.emit q a)) (stage rev as acc) (some a,none)) := by
    cases rev with
    | false =>
      change some (TM2.Cfg.mk (some (.emit q a)) (some a,none) (update (stage false (a::as) acc).get .input as)) = some (cfg m false _ _ _)
      rw [input_update]; rfl
    | true =>
      change some (TM2.Cfg.mk (some (.emit q a)) (some a,none) (update (stage true (a::as) acc).get .input as)) = some (cfg m true _ _ _)
      rw [input_update]; rfl
  apply trans m rev (j:=1) h
  change some (TM2.stepAux (write rev (m.read q a).2 (next _)) _ (stage rev as acc).get) = _
  rw [write_spec]; rfl

theorem scan_all (q : Q) (s : List A) (acc : List B) :
    Runs m rev (2*s.length+1) (cfg m rev (some (.scan q)) (stage rev s acc))
      (cfg m rev (some (.finish (walk m q s).1)) (stage rev [] ((walk m q s).2.reverse++acc))) := by
  induction s generalizing q acc with
  | nil => simpa [walk] using scan_done m rev q acc
  | cons a as ih =>
    have h := trans m rev (scan_one m rev q a as acc) (ih (m.read q a).1 ((m.read q a).2.reverse++acc))
    convert h using 1
    · simp; omega
    · simp [walk,List.reverse_append,List.append_assoc]

end
end RoutingTransducer

namespace RoutingTransducer
open Turing Function
section
variable [Fintype A] [Fintype B] [Fintype Q] [Inhabited B] (m : Spec A B Q)

theorem restore_all (xs out : List B) :
    Runs m false (xs.length+1) (cfg m false (some .restore) ⟨[],xs,out⟩)
      (cfg m false none ⟨[],[],xs.reverse++out⟩) := by
  induction xs generalizing out with
  | nil =>
    change some (TM2.Cfg.mk none (none,none) (update (Tapes.get (⟨[],[],out⟩ : Tapes A B)) .buffer [])) = some (cfg m false _ _)
    rw [buffer_update]; rfl
  | cons b bs ih =>
    have step : Runs m false 1 (cfg m false (some .restore) ⟨[],b::bs,out⟩)
        (cfg m false (some .restore) ⟨[],bs,b::out⟩) := by
      change some (TM2.Cfg.mk (some .restore) (none,none) (update (update (Tapes.get (⟨[],b::bs,out⟩ : Tapes A B)) .buffer bs) .output (b::out))) = some (cfg m false _ _)
      rw [buffer_update,output_update]; rfl
    simpa [List.reverse_cons,List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      trans m false step (ih (b::out))

theorem finish_one (rev : Bool) (q : Q) (acc : List B) :
    Runs m rev 1 (cfg m rev (some (.finish q)) (stage rev [] acc))
      (cfg m rev (if rev then none else some .restore) (stage rev [] ((m.tail q).reverse++acc))) := by
  change some (TM2.stepAux (write rev (m.tail q) _) _ (stage rev [] acc).get) = _
  rw [write_spec]; cases rev <;> rfl

def ticks (rev : Bool) (s : List A) :=
  2*s.length+2+(if rev then 0 else (run m s).length+1)

theorem full_run (rev : Bool) (s : List A) :
    Runs m rev (ticks m rev s) (cfg m rev (some (.scan m.initial)) ⟨s,[],[]⟩)
      (cfg m rev none ⟨[],[],if rev then (run m s).reverse else run m s⟩) := by
  have h := trans m rev (scan_all m rev m.initial s [])
    (finish_one m rev (walk m m.initial s).1 ((walk m m.initial s).2.reverse++[]))
  cases rev with
  | true => simpa [ticks,stage,run,List.reverse_append] using h
  | false =>
    have hh : Runs m false (2*s.length+2) (cfg m false (some (.scan m.initial)) ⟨s,[],[]⟩)
        (cfg m false (some .restore) ⟨[],(run m s).reverse,[]⟩) := by
      simpa [stage,run,List.reverse_append] using h
    simpa [ticks] using trans m false hh (restore_all m (run m s).reverse [])

theorem init_eq (rev : Bool) (w : List A) : initList (machine m rev) w =
    cfg m rev (some (.scan m.initial)) ⟨w,[],[]⟩ := by
  unfold initList cfg; congr 1; funext j; cases j <;> rfl
theorem halt_eq (rev : Bool) (w : List B) : haltList (machine m rev) w =
    cfg m rev none ⟨[],[],w⟩ := by
  unfold haltList cfg; congr 1; funext j; cases j <;> rfl

noncomputable def cap : ℕ := by
  classical exact (Finset.univ : Finset (Q×A)).sup (fun x => (m.read x.1 x.2).2.length) +
    (Finset.univ : Finset Q).sup (fun q => (m.tail q).length)

theorem walk_bound (q : Q) (s : List A) : (walk m q s).2.length ≤ cap m*s.length := by
  classical
  induction s generalizing q with
  | nil => simp [walk]
  | cons a as ih =>
    have h := Finset.le_sup (f:=fun x : Q×A => (m.read x.1 x.2).2.length) (Finset.mem_univ (q,a))
    have hl : (m.read q a).2.length ≤ cap m := le_trans h (Nat.le_add_right _ _)
    simpa [walk,Nat.mul_add,Nat.add_comm] using Nat.add_le_add hl (ih (m.read q a).1)

theorem tick_bound (rev : Bool) (s : List A) : ticks m rev s ≤ (cap m+2)*s.length+(cap m+3) := by
  classical
  have h := Finset.le_sup (f:=fun q : Q => (m.tail q).length) (Finset.mem_univ (walk m m.initial s).1)
  have ht : (m.tail (walk m m.initial s).1).length ≤ cap m := le_trans h (Nat.le_add_left _ _)
  have hv := walk_bound m m.initial s
  cases rev <;> simp [ticks,run,Nat.add_mul] <;> omega

noncomputable def computable (rev : Bool) {X Y : Type} {ea : X → List A} {eb : Y → List B}
    {f : X → Y} (hf : ∀ x, (if rev then (run m (ea x)).reverse else run m (ea x))=eb (f x)) :
    TM2ComputableInPolyTime ea eb f where
  tm := machine m rev
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.C (cap m+2)*Polynomial.X+Polynomial.C (cap m+3)
  outputsFun := by
    intro x
    refine { steps := ticks m rev (ea x), evals_in_steps := ?_, steps_le_m := ?_ }
    · have hr := full_run m rev (ea x)
      rw [hf] at hr
      change Runs m rev _ (initList _ _) (haltList _ _)
      rw [← init_eq,← halt_eq] at hr
      exact (congrArg₂ (fun (u : List A) (v : List B) => Runs m rev _ (initList _ u) (haltList _ v))
        (List.map_id (ea x)) (List.map_id (eb (f x)))).mpr hr
    · simpa using tick_bound m rev (ea x)
end
end RoutingTransducer

namespace RoutingWiring
open RoutingTransducer Turing RoutingPairing
open Computability.Γ'

abbrev Poly (ea : X → List A) (eb : Y → List A) (f : X → Y) :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

def copySpec (emit : A → List A) : Spec A A Unit :=
  ⟨(),fun _ a => ((),emit a),fun _ => []⟩

theorem copy_walk (emit : A → List A) (s : List A) :
    walk (copySpec emit) () s = ((),s.flatMap emit) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [walk,copySpec] at ih ⊢; rw [ih]

theorem identity (ea : X → List A) : Poly ea ea id :=
  ⟨computable (copySpec (fun a => [a])) false (by intro x; change (walk (copySpec (fun a => [a])) () (ea x)).2++[] = ea x; rw [copy_walk]; simp)⟩

inductive Part | tag | payload | rest deriving DecidableEq
instance : Fintype Part := ⟨{.tag,.payload,.rest}, by intro x; cases x <;> simp⟩
def stream (l r : Bool) (mid : List A) : Spec A A Part where
  initial := .tag
  read
    | .tag, .bra => (.rest,mid)
    | .tag, _ => (.payload,[])
    | .payload, a => (.tag,if l then [a] else [])
    | .rest, a => (.rest,if r then [a] else [])
  tail _ := []

theorem stream_rest (l r : Bool) (mid s : List A) :
    walk (stream l r mid) .rest s = (.rest,if r then s else []) := by
  induction s with
  | nil => cases r <;> rfl
  | cons a s ih => cases r <;> simp_all [walk,stream]

theorem stream_pair (l r : Bool) (mid a b : List A) :
    walk (stream l r mid) .tag (delimit a++b) =
      (.rest,(if l then a else [])++mid++(if r then b else [])) := by
  induction a with
  | nil =>
    change ((walk (stream l r mid) .rest b).1,mid++(walk (stream l r mid) .rest b).2) = _
    rw [stream_rest]; cases l <;> rfl
  | cons a xs ih =>
    change ((walk (stream l r mid) .tag (delimit xs++b)).1,
      []++((if l then [a] else [])++(walk (stream l r mid) .tag (delimit xs++b)).2)) = _
    rw [ih]; cases l <;> rfl

theorem stream_run (l r : Bool) (mid a b : List A) :
    run (stream l r mid) (delimit a++b) = (if l then a else [])++mid++(if r then b else []) := by
  change (walk (stream l r mid) .tag _).2++[] = _
  rw [stream_pair,List.append_nil]

theorem projectFirst (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) ea Prod.fst :=
  ⟨computable (stream true false []) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩
theorem projectSecond (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) eb Prod.snd :=
  ⟨computable (stream false true []) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩
theorem rawPair (ea : X → List A) (eb : Y → List A) :
    Poly (pair ea eb) (fun p => ea p.1 ++ bra :: eb p.2) id :=
  ⟨computable (stream true true [bra]) false (by rintro ⟨x,y⟩; simp [pair,stream_run])⟩

inductive Drop | tag | test | tagVal | val | copy deriving DecidableEq
instance : Fintype Drop := ⟨{.tag,.test,.tagVal,.val,.copy}, by intro x; cases x <;> simp⟩
def dropOuter : Spec A A Drop where
  initial := .tag
  read
    | .tag, _ => (.test,[])
    | .test, .bra => (.copy,[])
    | .test, _ => (.tagVal,[])
    | .tagVal, _ => (.val,[])
    | .val, _ => (.tag,[])
    | .copy, a => (.copy,[a])
  tail _ := []

theorem drop_copy (s : List A) : walk dropOuter .copy s = (.copy,s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((walk dropOuter .copy s).1,[a]++(walk dropOuter .copy s).2)=_
    rw [ih]; rfl

theorem drop_walk (a b c : List A) :
    walk dropOuter .tag (delimit (delimit a++b)++c) = (.copy,delimit b++c) := by
  induction a with
  | nil =>
    change ((walk dropOuter .copy (delimit b++c)).1, (walk dropOuter .copy (delimit b++c)).2) = _
    exact drop_copy _
  | cons a as ih => exact ih

theorem repack (ea : X → List A) (eb : Y → List A) (ec : Z → List A) :
    Poly (pair (pair ea eb) ec) (pair eb ec) (fun p => (p.1.2,p.2)) :=
  ⟨computable dropOuter false (by
    rintro ⟨⟨x,y⟩,z⟩
    change (walk dropOuter .tag (delimit (delimit (ea x)++ eb y)++ ec z)).2++[] = _
    rw [drop_walk,List.append_nil]; rfl)⟩
end RoutingWiring

namespace RoutingWiring
open RoutingTransducer RoutingPairing Turing
open Computability.Γ'
open RoutingHeads
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

theorem compose {ea : X → List α} {eb : Y → List β} {ec : Z → List γ}
    {f : X → Y} {g : Y → Z} (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hg
  exact PvsNP.tm2ComputableInPolyTime_comp a b

theorem withOutput {ea : X → List A} {eb : Y → List A} {ec : Z → List A}
    {f : X → Y} {h : X×Y → Z} (hf : Poly ea eb f) (hh : Poly (pair ea eb) ec h) :
    Poly ea ec (fun x => h (x,f x)) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hh
  exact ⟨combComputable a b⟩

theorem pairFns {ea : X → List A} {eb : Y → List A} {ec : Z → List A}
    {f : X → Y} {g : X → Z} (hf : Poly ea eb f) (hg : Poly ea ec g) :
    Poly ea (pair eb ec) (fun x => (f x,g x)) :=
  withOutput hf (withOutput (compose (projectFirst ea eb) hg) (repack ea eb ec))

def marking : Spec A (Symbol A) Bool where
  initial := false
  read first a := (true,if first then [.letter a] else [.before,.letter a])
  tail first := if first then [.after] else [.before,.after]

theorem marking_walk (s : List A) : walk marking true s = (true,s.map .letter) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    change ((walk marking true as).1,[.letter a]++(walk marking true as).2) = _
    rw [ih]; rfl

theorem markMachine (ea : X → List A) :
    Nonempty (TM2ComputableInPolyTime ea (fun x => marked (ea x)) id) := by
  letI : Inhabited (Symbol A) := ⟨.before⟩
  refine ⟨computable marking false ?_⟩
  intro x
  change run marking (ea x) = marked (ea x)
  cases ea x with
  | nil => rfl
  | cons a as =>
    change ([.before,.letter a]++(walk marking true as).2)++marking.tail (walk marking true as).1 = _
    rw [marking_walk]; rfl

def flag (b : Bool) : List A := if b then [] else [.comma]
def convertFlag : Spec (Symbol A) A Unit where
  initial := ()
  read _ c := ((),match c with | .after => [] | _ => [.comma])
  tail _ := []

theorem flagMachine : Nonempty (TM2ComputableInPolyTime
    (fun b => [Scan.bitSymbol (A:=A) b]) flag id) :=
  ⟨computable convertFlag false (by intro b; cases b <;> rfl)⟩

theorem testPair :
    Poly (pair encodeInput encodePaths) flag (fun d => Selector.valid d.1 d.2) :=
  compose (compose (compose (rawPair encodeInput encodePaths) (markMachine _))
    ⟨Routing.Formal.feasibleMachine⟩) flagMachine

inductive Gate | start | copy | discard deriving DecidableEq
instance : Fintype Gate := ⟨{.start,.copy,.discard},by intro q; cases q <;> simp⟩
def gating : Spec A A Gate where
  initial := .start
  read
    | .start, .bra => (.copy,[])
    | .start, _ => (.discard,encodePaths [])
    | .copy, a => (.copy,[a])
    | .discard, _ => (.discard,[])
  tail _ := []

theorem gate_copy (s : List A) : walk gating .copy s = (.copy,s) := by
  induction s with
  | nil => rfl
  | cons a as ih => change ((walk gating .copy as).1,[a]++(walk gating .copy as).2) = _; rw [ih]; rfl
theorem gate_discard (s : List A) : walk gating .discard s = (.discard,[]) := by
  induction s with
  | nil => rfl
  | cons a as ih => exact ih

theorem gateMachine : Poly (pair flag encodePaths) encodePaths
    (fun p => if p.1 then p.2 else []) := by
  refine ⟨computable gating false ?_⟩
  rintro ⟨b,ps⟩; cases b with
  | true =>
    change (walk gating .copy (encodePaths ps)).2++[]=encodePaths ps
    rw [gate_copy,List.append_nil]
  | false =>
    change (encodePaths []++(walk gating .discard (.comma::.bra::encodePaths ps)).2)++[]=encodePaths []
    rw [gate_discard]; simp

theorem cleanPair : Poly (pair encodeInput encodePaths) encodePaths (fun p => Selector.clean p.1 p.2) :=
  compose (pairFns testPair (projectSecond encodeInput encodePaths)) gateMachine

theorem cleanFunction {f : RoutingInput → List (List ℕ)} (hf : Poly encodeInput encodePaths f) :
    Poly encodeInput encodePaths (fun I => Selector.clean I (f I)) :=
  compose (pairFns (identity encodeInput) hf) cleanPair

end RoutingWiring

open RoutingWiring OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs in
theorem OMA.solution : OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3 := by
  apply Selector.host_of_clean_pair
  intro f g hf hg
  exact compose (pairFns (cleanFunction hf) (cleanFunction hg)) (rawPair encodePaths encodePaths)
