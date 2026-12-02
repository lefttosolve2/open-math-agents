import OMAStatements.S_mo_338447

/- NativeClock.lean -/
section

open Turing

namespace MO338447



abbrev ClockCfg (Γ Δ Λ : Type) := TM2.Cfg (ClockSymbols Γ Δ) Λ (Γ × Γ)
abbrev ClockStmt (Γ Δ Λ : Type) := TM2.Stmt (ClockSymbols Γ Δ) Λ (Γ × Γ)

private def nextClockLabel {Γ Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (q : Λ) (v : Γ × Γ) : Λ :=
  ((M q v.2).map Prod.fst).getD q

private def nextClockSymbol {Γ Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (q : Λ) (v : Γ × Γ) : Γ × Γ :=
  match M q v.2 with
  | some (_, .write a) => (a, v.2)
  | _ => v

private def clockMoves {Γ Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (q : Λ) (d : Dir) (v : Γ × Γ) : Bool :=
  match M q v.2 with
  | some (_, .move d') => match d, d' with
    | .left, .left | .right, .right => true
    | _, _ => false
  | _ => false

/-- A native copy of a clock machine, using two stacks for the tape and a
third stack for the clock length. The input stack is left available. -/
def nativeClock {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (q : Λ) : ClockStmt Γ Δ Λ :=
  let next : ClockStmt Γ Δ Λ := .goto (nextClockLabel M q)
  let left : ClockStmt Γ Δ Λ :=
    .push .right Prod.fst (.pop .left (fun v x => (x.getD (default : Γ), v.2)) next)
  let right : ClockStmt Γ Δ Λ :=
    .push .left Prod.fst (.pop .right (fun v x => (x.getD (default : Γ), v.2)) next)
  .push .ticks (fun _ => mark) <|
    .load (fun v => (v.1, v.1)) <|
      .branch (fun v => (M q v.2).isNone) .halt <|
        .branch (clockMoves M q .left) left <|
          .branch (clockMoves M q .right) right (.load (nextClockSymbol M q) next)

def nativeView {Γ Δ Λ : Type} [Inhabited Γ] (c : ClockCfg Γ Δ Λ) : Option (TM0.Cfg Γ Λ) :=
  c.l.map fun q => ⟨q, ⟨c.var.1, ListBlank.mk (c.stk .left), ListBlank.mk (c.stk .right)⟩⟩

def nativeStep {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (c : ClockCfg Γ Δ Λ) : ClockCfg Γ Δ Λ :=
  if let some q := c.l then TM2.stepAux (nativeClock M mark q) c.var c.stk else c

private theorem listHead_default {Γ : Type} [Inhabited Γ] (l : List Γ) :
    l.head?.getD default = l.headI := by cases l <;> rfl

theorem nativeStep_view {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (c : ClockCfg Γ Δ Λ) :
    nativeView (nativeStep M mark c) = (nativeView c).bind (TM0.step M) := by
  rcases c with ⟨_ | q, v, S⟩
  · rfl
  · cases hm : M q v.1 with
    | none => simp [nativeView, nativeStep, nativeClock, TM0.step, hm]
    | some p =>
      rcases p with ⟨q', a | d⟩
      · cases a <;>
          simp [nativeView, nativeStep, nativeClock, TM0.step, hm, clockMoves,
            nextClockLabel, Tape.move, Function.update_of_ne, listHead_default]
      · simp [nativeView, nativeStep, nativeClock, TM0.step, hm, clockMoves,
          nextClockLabel, nextClockSymbol, Tape.write, Function.update_of_ne]

theorem nativeStep_input {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (c : ClockCfg Γ Δ Λ) :
    (nativeStep M mark c).stk .input = c.stk .input := by
  rcases c with ⟨_ | q, v, S⟩
  · rfl
  · cases hm : M q v.1 with
    | none => simp [nativeStep, nativeClock, hm, Function.update_of_ne]
    | some p =>
      rcases p with ⟨q', a | d⟩
      · cases a <;> simp [nativeStep, nativeClock, hm, clockMoves, Function.update_of_ne]
      · simp [nativeStep, nativeClock, hm, clockMoves, Function.update_of_ne]

theorem nativeStep_ticks {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (c : ClockCfg Γ Δ Λ) :
    (nativeStep M mark c).stk .ticks =
      if c.l.isSome then mark :: c.stk .ticks else c.stk .ticks := by
  rcases c with ⟨_ | q, v, S⟩
  · rfl
  · cases hm : M q v.1 with
    | none => simp [nativeStep, nativeClock, hm, Function.update_of_ne]
    | some p =>
      rcases p with ⟨q', a | d⟩
      · cases a <;> simp [nativeStep, nativeClock, hm, clockMoves, Function.update_of_ne]
      · simp [nativeStep, nativeClock, hm, clockMoves, Function.update_of_ne]

end MO338447

end

/- BusyClock.lean -/
section

open Turing

namespace MO338447



private def stmtRepr : TM0.Stmt Alphabet ≃ Bool ⊕ Alphabet where
  toFun
    | .move .left => .inl false
    | .move .right => .inl true
    | .write a => .inr a
  invFun
    | .inl false => .move .left
    | .inl true => .move .right
    | .inr a => .write a
  left_inv := by intro a; cases a with
    | move d => cases d <;> rfl
    | write => rfl
  right_inv := by intro a; cases a with
    | inl b => cases b <;> rfl
    | inr => rfl

private instance : Fintype (TM0.Stmt Alphabet) := Fintype.ofEquiv _ stmtRepr.symm

noncomputable instance (n : ℕ) : Fintype (BlankMachine n) := by
  unfold BlankMachine TM0.Machine
  infer_instance

/-- Each successful step updates the simulated configuration, and a halting
step replaces it with none permanently. -/
def clockRun {n : ℕ} (m : BlankMachine n) : ℕ → Option (TM0.Cfg Alphabet (Fin (n + 1)))
  | 0 => some (TM0.init [])
  | t + 1 => (clockRun m t).bind (TM0.step m)

def StopsWithin {n : ℕ} (m : BlankMachine n) (t : ℕ) : Prop := clockRun m t = none

theorem StopsWithin.mono {n : ℕ} {m : BlankMachine n} {s t : ℕ}
    (hs : StopsWithin m s) (ht : s ≤ t) : StopsWithin m t := by
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ t h ih => simp [StopsWithin, clockRun, show clockRun m t = none from ih]

noncomputable def haltingMachines (n : ℕ) : Finset (BlankMachine n) := by
  classical
  exact Finset.univ.filter (fun m => ∃ t, StopsWithin m t)

theorem mem_haltingMachines {n : ℕ} {m : BlankMachine n} :
    m ∈ haltingMachines n ↔ ∃ t, StopsWithin m t := by
  classical
  simp [haltingMachines]

theorem haltingMachines_nonempty (n : ℕ) : (haltingMachines n).Nonempty := by
  let m : BlankMachine n := fun _ _ => none
  refine ⟨m, mem_haltingMachines.2 ⟨1, ?_⟩⟩
  simp [StopsWithin, clockRun, TM0.step, m]

noncomputable def leastStop {n : ℕ} (m : BlankMachine n) : ℕ := by
  classical
  exact if h : ∃ t, StopsWithin m t then Nat.find h else 0

theorem leastStop_stops {n : ℕ} {m : BlankMachine n} (hm : ∃ t, StopsWithin m t) :
    StopsWithin m (leastStop m) := by
  classical
  simp only [leastStop, dif_pos hm]
  exact Nat.find_spec hm

theorem leastStop_le {n : ℕ} {m : BlankMachine n} {t : ℕ} (ht : StopsWithin m t) :
    leastStop m ≤ t := by
  classical
  have hm : ∃ s, StopsWithin m s := ⟨t, ht⟩
  simp only [leastStop, dif_pos hm]
  exact Nat.find_min' hm ht

noncomputable def championTime (n : ℕ) : ℕ := (haltingMachines n).sup leastStop

theorem exists_champion (n : ℕ) :
    ∃ m : BlankMachine n, m ∈ haltingMachines n ∧ leastStop m = championTime n := by
  obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup _ (haltingMachines_nonempty n) leastStop
  exact ⟨m, hm, h.symm⟩

theorem stopsWithin_champion_iff {n : ℕ} (m : BlankMachine n) :
    StopsWithin m (championTime n) ↔ ∃ t, StopsWithin m t := by
  refine ⟨fun h => ⟨_, h⟩, fun h => (leastStop_stops h).mono ?_⟩
  exact Finset.le_sup (f := leastStop) (mem_haltingMachines.2 h)


theorem reaches_iff_clockRun {n : ℕ} {m : BlankMachine n}
    {c : TM0.Cfg Alphabet (Fin (n+1))} :
    StateTransition.Reaches (TM0.step m) (TM0.init []) c ↔
      ∃ t : ℕ, clockRun m t = some c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail h hs ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t+1, by simpa [clockRun, ht] using hs⟩
  · rintro ⟨t, ht⟩
    induction t generalizing c with
    | zero =>
      have hc : TM0.init [] = c := by simpa [clockRun] using ht
      subst c
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      cases hp : clockRun m t with
      | none => simp [clockRun, hp] at ht
      | some d =>
        exact (ih hp).tail (by simpa [clockRun, hp] using ht)

theorem halts_iff_stopsWithin {n : ℕ} (m : BlankMachine n) :
    (TM0.eval m []).Dom ↔ ∃ t, StopsWithin m t := by
  change (StateTransition.eval (TM0.step m) (TM0.init [])).Dom ↔ _
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp h
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.mp hc
    obtain ⟨t, ht⟩ := reaches_iff_clockRun.mp hr
    exact ⟨t+1, by simp [StopsWithin, clockRun, ht, hs]⟩
  · rintro ⟨t, ht⟩
    induction t with
    | zero => simp [StopsWithin, clockRun] at ht
    | succ t ih =>
      cases hp : clockRun m t with
      | none => exact ih hp
      | some c =>
        have hs : TM0.step m c = none := by simpa [StopsWithin, clockRun, hp] using ht
        exact Part.dom_iff_mem.mpr ⟨c, StateTransition.mem_eval.mpr
          ⟨reaches_iff_clockRun.mpr ⟨t, hp⟩, hs⟩⟩

theorem halts_iff_champion {n : ℕ} (m : BlankMachine n) :
    (TM0.eval m []).Dom ↔ StopsWithin m (championTime n) :=
  (halts_iff_stopsWithin m).trans (stopsWithin_champion_iff m).symm

end MO338447

end

/- CompilerSize.lean -/
section

open Turing

namespace MO338447

/-- Count all substatement occurrences, including branches. -/
def statementSize {Γ Λ σ : Type} : TM1.Stmt Γ Λ σ → ℕ
  | .move _ q | .write _ q | .load _ q => 1 + statementSize q
  | .branch _ q r => 1 + statementSize q + statementSize r
  | .goto _ | .halt => 1

theorem card_substatements_le {Γ Λ σ : Type} (q : TM1.Stmt Γ Λ σ) :
    (TM1.stmts₁ q).card ≤ statementSize q := by
  classical
  induction q with
  | move d q ih =>
      simp only [TM1.stmts₁, statementSize]
      exact (Finset.card_insert_le (a := TM1.Stmt.move d q) (s := TM1.stmts₁ q)).trans (by omega)
  | write a q ih =>
      simp only [TM1.stmts₁, statementSize]
      exact (Finset.card_insert_le (a := TM1.Stmt.write a q) (s := TM1.stmts₁ q)).trans (by omega)
  | load d q ih =>
      simp only [TM1.stmts₁, statementSize]
      exact (Finset.card_insert_le (a := TM1.Stmt.load d q) (s := TM1.stmts₁ q)).trans (by omega)
  | branch p q r hq hr =>
      simp only [TM1.stmts₁, statementSize]
      have h₁ := Finset.card_insert_le (a := TM1.Stmt.branch p q r) (s := TM1.stmts₁ q ∪ TM1.stmts₁ r)
      have h₂ := Finset.card_union_le (TM1.stmts₁ q) (TM1.stmts₁ r)
      omega
  | goto _ | halt => simp [TM1.stmts₁, statementSize]

/-- The finite support given by Mathlib's TM1-to-TM0 compiler is linear in
the number of source labels when their programs have uniformly bounded size. -/
theorem tm1to0_card_support_le {Γ Λ σ : Type} [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (m : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, statementSize (m q) ≤ b) :
    (TM1to0.trStmts m S).card ≤ (S.card * b + 1) * Fintype.card σ := by
  classical
  change ((TM1.stmts m S) ×ˢ (Finset.univ : Finset σ)).card ≤ _
  rw [Finset.card_product, Finset.card_univ, TM1.stmts, Finset.card_insertNone]
  apply Nat.mul_le_mul_right
  apply Nat.succ_le_succ
  calc
    _ ≤ ∑ q ∈ S, (TM1.stmts₁ (m q)).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ S, b := Finset.sum_le_sum fun q hq =>
      (card_substatements_le _).trans (hb q hq)
    _ = _ := by simp

end MO338447

end

/- StackCompilerSize.lean -/
section

open Turing

namespace MO338447

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Count all source statement occurrences in a stack machine's label program. -/
def stackStatementSize : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + stackStatementSize q
  | .branch _ q r => 1 + stackStatementSize q + stackStatementSize r
  | .goto _ | .halt => 1

private theorem stackStatementSize_run {k : K} (s : TM2to1.StAct K Γ σ k)
    (q : TM2.Stmt Γ Λ σ) :
    stackStatementSize (TM2to1.stRun s q) = 1 + stackStatementSize q := by
  cases s <;> rfl

theorem card_stackSubstatements_le (q : TM2.Stmt Γ Λ σ) :
    (TM2to1.trStmts₁ q).card ≤ 2 * stackStatementSize q := by
  classical
  induction q using TM2to1.stmtStRec with
  | run k s q ih =>
      rw [TM2to1.trStmts₁_run, stackStatementSize_run]
      have hu := Finset.card_union_le
        ({TM2to1.Λ'.go k s q, TM2to1.Λ'.ret q} : Finset (TM2to1.Λ' K Γ Λ σ))
        (TM2to1.trStmts₁ q)
      have hp : ({TM2to1.Λ'.go k s q, TM2to1.Λ'.ret q} :
          Finset (TM2to1.Λ' K Γ Λ σ)).card ≤ 2 := by
        exact (Finset.card_insert_le _ _).trans (by simp)
      omega
  | load a q ih =>
      simp only [TM2to1.trStmts₁, stackStatementSize]
      omega
  | branch p q r hq hr =>
      simp only [TM2to1.trStmts₁, stackStatementSize]
      have hu := Finset.card_union_le (TM2to1.trStmts₁ q) (TM2to1.trStmts₁ r)
      omega
  | goto _ | halt => simp [TM2to1.trStmts₁, stackStatementSize]

/-- Mathlib's stack-to-tape compiler creates at most two auxiliary labels per
source statement occurrence and one normal label per source label. -/
theorem tm2to1_card_support_le (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, stackStatementSize (M q) ≤ b) :
    (TM2to1.trSupp M S).card ≤ S.card * (2 * b + 1) := by
  classical
  unfold TM2to1.trSupp
  calc
    _ ≤ ∑ q ∈ S, (insert (TM2to1.Λ'.normal q) (TM2to1.trStmts₁ (M q))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ q ∈ S, (2 * b + 1) := Finset.sum_le_sum fun q hq => by
      have hcount := card_stackSubstatements_le (M q)
      have hsize := hb q hq
      have hi := Finset.card_insert_le (TM2to1.Λ'.normal q) (TM2to1.trStmts₁ (M q))
      omega
    _ = _ := by simp

theorem tm2to1_normal_size_le (q : TM2.Stmt Γ Λ σ) :
    statementSize (TM2to1.trNormal q) ≤ stackStatementSize q := by
  induction q <;> simp only [TM2to1.trNormal, statementSize, stackStatementSize] <;> omega

private theorem tm2to1_go_size_le [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) {k : K}
    (s : TM2to1.StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) :
    statementSize (TM2to1.tr M (.go k s q)) ≤ 10 := by
  cases s <;> norm_num [TM2to1.tr, TM2to1.trStAct, statementSize]

/-- Each non-normal auxiliary label comes from one source statement. A return
label runs that statement's continuation, whose size is bounded by the source. -/
theorem tm2to1_aux_size_le [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ)
    (q : TM2.Stmt Γ Λ σ) (l : TM2to1.Λ' K Γ Λ σ) (hl : l ∈ TM2to1.trStmts₁ q) :
    statementSize (TM2to1.tr M l) ≤ stackStatementSize q + 10 := by
  classical
  induction q using TM2to1.stmtStRec with
  | run k s q ih =>
      rw [TM2to1.trStmts₁_run, Finset.mem_union] at hl
      rw [stackStatementSize_run]
      rcases hl with hl | hl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · have hh := tm2to1_go_size_le M s q
          omega
        · simp only [TM2to1.tr, statementSize]
          have hh := tm2to1_normal_size_le q
          omega
      · have hh := ih hl
        omega
  | load a q ih =>
      simp only [TM2to1.trStmts₁] at hl
      have hh := ih hl
      simp only [stackStatementSize]
      omega
  | branch p q r hq hr =>
      simp only [TM2to1.trStmts₁, Finset.mem_union] at hl
      simp only [stackStatementSize]
      rcases hl with hh | hh
      · have hh := hq hh
        omega
      · have hh := hr hh
        omega
  | goto _ | halt => simp [TM2to1.trStmts₁] at hl

/-- Translated label programs have bounded size whenever source label programs do. -/
theorem tm2to1_program_size_le [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ)
    (S : Finset Λ) (b : ℕ) (hb : ∀ q ∈ S, stackStatementSize (M q) ≤ b)
    (l : TM2to1.Λ' K Γ Λ σ) (hl : l ∈ TM2to1.trSupp M S) :
    statementSize (TM2to1.tr M l) ≤ b + 10 := by
  classical
  obtain ⟨q, hq, hl⟩ := Finset.mem_biUnion.mp hl
  have hsize := hb q hq
  rw [Finset.mem_insert] at hl
  rcases hl with rfl | hl
  · have hh := tm2to1_normal_size_le (M q)
    simp only [TM2to1.tr]
    omega
  · have hh := tm2to1_aux_size_le M (M q) l hl
    omega

/-- The composition of the stack-to-tape and substatement compilers retains
linear state overhead when the source label programs have uniformly bounded size. -/
theorem tm2to1to0_card_support_le [DecidableEq K] [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, stackStatementSize (M q) ≤ b) :
    (TM1to0.trStmts (TM2to1.tr M) (TM2to1.trSupp M S)).card ≤
      (S.card * (2 * b + 1) * (b + 10) + 1) * Fintype.card σ := by
  calc
    _ ≤ ((TM2to1.trSupp M S).card * (b + 10) + 1) * Fintype.card σ :=
      tm1to0_card_support_le _ _ _ (tm2to1_program_size_le M S b hb)
    _ ≤ _ := by
      gcongr
      exact tm2to1_card_support_le M S b hb

end MO338447

end

/- QueryReset.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

inductive QueryResetLabel
  | left
  | right
  | ticks
  | done
  deriving DecidableEq, Inhabited

instance : Fintype QueryResetLabel :=
  ⟨{.left, .right, .ticks, .done}, by intro i; cases i <;> simp⟩

abbrev QueryResetStmt :=
  TM2.Stmt (ClockSymbols Alphabet Γ') QueryResetLabel (Option Γ')

abbrev QueryResetCfg :=
  TM2.Cfg (ClockSymbols Alphabet Γ') QueryResetLabel (Option Γ')

private def clearQueryStack (k : ClockStack) (loop next : QueryResetLabel) : QueryResetStmt :=
  .pop k (fun _ a => a.map fun _ => .cons)
    (.branch Option.isSome (.goto fun _ => loop) (.goto fun _ => next))

/-- Drop the previous query's work stacks before the next invocation. -/
def queryReset : QueryResetLabel → QueryResetStmt
  | .left => clearQueryStack .left .left .right
  | .right => clearQueryStack .right .right .ticks
  | .ticks => clearQueryStack .ticks .ticks .done
  | .done => .halt

theorem queryReset_statementSize (q : QueryResetLabel) :
    stackStatementSize (queryReset q) ≤ 4 := by
  cases q <;> decide

theorem queryReset_card : Fintype.card QueryResetLabel = 4 := by
  decide

private theorem clearQueryStack_reaches (k : ClockStack) (loop next : QueryResetLabel)
    (hlabel : queryReset loop = clearQueryStack k loop next)
    (v : Option Γ') (S : ∀ j, List (ClockSymbols Alphabet Γ' j)) :
    StateTransition.Reaches (TM2.step queryReset)
      (⟨some loop, v, S⟩ : QueryResetCfg)
      ⟨some next, none, Function.update S k []⟩ := by
  generalize hcontents : S k = contents
  induction contents generalizing S v with
  | nil =>
    apply Relation.ReflTransGen.single
    simp [hlabel, clearQueryStack, hcontents]
  | cons item rest ih =>
    let T := Function.update S k rest
    have hstep : (⟨some loop, some .cons, T⟩ : QueryResetCfg) ∈
        TM2.step queryReset ⟨some loop, v, S⟩ := by
      simp [hlabel, clearQueryStack, hcontents, T]
    have hone : StateTransition.Reaches (TM2.step queryReset) ⟨some loop, v, S⟩
        ⟨some loop, some .cons, T⟩ := Relation.ReflTransGen.single hstep
    have hrest := ih (some .cons) T (by simp [T])
    simpa only [StateTransition.Reaches, T, Function.update_idem] using hone.trans hrest

/-- The reset halts with all three work stacks empty and exactly the former
input stack in place. -/
theorem queryReset_evaluates (v : Option Γ')
    (S : ∀ k, List (ClockSymbols Alphabet Γ' k)) :
    (⟨none, none, fun
      | .left | .right | .ticks => []
      | .input => S .input⟩ : QueryResetCfg) ∈
      StateTransition.eval (TM2.step queryReset) ⟨some .left, v, S⟩ := by
  let S₁ := Function.update S ClockStack.left []
  let S₂ := Function.update S₁ ClockStack.right []
  let S₃ := Function.update S₂ ClockStack.ticks []
  have h₁ := clearQueryStack_reaches .left .left .right rfl v S
  have h₂ := clearQueryStack_reaches .right .right .ticks rfl none S₁
  have h₃ := clearQueryStack_reaches .ticks .ticks .done rfl none S₂
  have haltStep : (⟨none, none, S₃⟩ : QueryResetCfg) ∈
      TM2.step queryReset ⟨some .done, none, S₃⟩ := by rfl
  have hout : S₃ = fun
      | .left | .right | .ticks => []
      | .input => S .input := by
    funext k
    cases k <;> simp [S₃, S₂, S₁, Function.update_of_ne]
  have hr : StateTransition.Reaches (TM2.step queryReset) ⟨some .left, v, S⟩
      ⟨none, none, S₃⟩ := ((h₁.trans h₂).trans h₃).tail haltStep
  apply StateTransition.mem_eval.mpr
  exact ⟨hout ▸ hr, rfl⟩

end MO338447

end

/- QueryTransfer.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

inductive QueryLabel
  | next
  | onePrefix
  | zeroPrefix
deriving DecidableEq, Inhabited

abbrev QuerySymbols := ClockSymbols Alphabet Γ'

abbrev QueryCfg := TM2.Cfg QuerySymbols QueryLabel (Option Γ')

def queryTransfer : QueryLabel → TM2.Stmt QuerySymbols QueryLabel (Option Γ')
  | .next =>
      .pop .input (fun _ a => a) <|
        .branch (fun a => decide (a = some .cons))
          (.push .right (fun _ => 0) (.goto fun _ => .next)) <|
        .branch (fun a => decide (a = some .bit1))
          (.goto fun _ => .onePrefix) (.goto fun _ => .zeroPrefix)
  | .onePrefix =>
      .pop .input (fun _ a => a) <|
        .branch (fun a => decide (a = some .cons))
          (.push .right (fun _ => 1) (.goto fun _ => .next))
          (.pop .input (fun _ a => a) .halt)
  | .zeroPrefix =>
      .pop .input (fun _ a => a) <|
        .pop .input (fun _ a => a) <|
          .push .right (fun _ => 2) (.goto fun _ => .next)

def queryFrame (left right : List Alphabet) (ticks input : List Γ') :
    (k : ClockStack) → List (QuerySymbols k)
  | .left => left
  | .right => right
  | .ticks => ticks
  | .input => input

private theorem queryFrame_update_right (left right : List Alphabet) (ticks input : List Γ')
    (right' : List Alphabet) :
    Function.update (queryFrame left right ticks input) .right right' =
      queryFrame left right' ticks input := by
  funext k
  cases k <;> simp [queryFrame, Function.update_of_ne]

private theorem queryFrame_update_input (left right : List Alphabet) (ticks input input' : List Γ') :
    Function.update (queryFrame left right ticks input) .input input' =
      queryFrame left right ticks input' := by
  funext k
  cases k <;> simp [queryFrame, Function.update_of_ne]

def queryCfg (q : Option QueryLabel) (v : Option Γ') (left right : List Alphabet)
    (ticks input : List Γ') : QueryCfg :=
  ⟨q,v,queryFrame left right ticks input⟩

private theorem queryTransfer_reaches (xs : List Alphabet) (payload : List ℕ)
    (left acc : List Alphabet) (ticks : List Γ') (v : Option Γ') :
    StateTransition.Reaches (TM2.step queryTransfer)
      (queryCfg (some .next) v left acc ticks (trList (xs.map Fin.val ++ 3 :: payload)))
      (queryCfg none (some .cons) left (xs.reverse ++ acc) ticks (trList payload)) := by
  have h1 : trNat 1 = [.bit1] := rfl
  have h2 : trNat 2 = [.bit0, .bit1] := rfl
  have h3 : trNat 3 = [.bit1, .bit1] := rfl
  induction xs generalizing acc v with
  | nil =>
      let a := queryCfg (some .next) v left acc ticks (trList (3 :: payload))
      let mid := queryCfg (some .onePrefix) (some .bit1) left acc ticks (.bit1 :: .cons :: trList payload)
      let out := queryCfg none (some .cons) left acc ticks (trList payload)
      have hfirst : mid ∈ TM2.step queryTransfer a := by
        simp [a, mid, queryCfg, queryTransfer, h3, queryFrame, queryFrame_update_input]
      have hlast : out ∈ TM2.step queryTransfer mid := by
        simp [mid, out, queryCfg, queryTransfer, queryFrame, queryFrame_update_input]
      have hinter : StateTransition.Reaches (TM2.step queryTransfer) a mid :=
        Relation.ReflTransGen.single hfirst
      have hr : StateTransition.Reaches (TM2.step queryTransfer) a out := hinter.tail hlast
      simpa [a, out] using hr
  | cons x xs ih =>
      let rest := trList (xs.map Fin.val ++ 3 :: payload)
      let a := queryCfg (some .next) v left acc ticks (trList ((x :: xs).map Fin.val ++ 3 :: payload))
      let b := queryCfg (some .next) (some .cons) left (x :: acc) ticks rest
      have hval : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
      have hr : StateTransition.Reaches (TM2.step queryTransfer) a b := by
        rcases hval with hx | hx | hx
        · apply Relation.ReflTransGen.single
          have he : x = (0 : Alphabet) := Fin.ext hx
          simp [a, b, rest, queryCfg, queryTransfer, he, queryFrame, queryFrame_update_input,
            queryFrame_update_right]
        · let mid := queryCfg (some .onePrefix) (some .bit1) left acc ticks (.cons :: rest)
          have hfirst : mid ∈ TM2.step queryTransfer a := by
            simp [a, mid, rest, queryCfg, queryTransfer, hx, h1, queryFrame, queryFrame_update_input]
          have hlast : b ∈ TM2.step queryTransfer mid := by
            have he : x = (1 : Alphabet) := Fin.ext hx
            simp [b, mid, queryCfg, queryTransfer, he, queryFrame, queryFrame_update_input,
              queryFrame_update_right]
          have hinter : StateTransition.Reaches (TM2.step queryTransfer) a mid :=
            Relation.ReflTransGen.single hfirst
          exact hinter.tail hlast
        · let mid := queryCfg (some .zeroPrefix) (some .bit0) left acc ticks (.bit1 :: .cons :: rest)
          have hfirst : mid ∈ TM2.step queryTransfer a := by
            simp [a, mid, rest, queryCfg, queryTransfer, hx, h2, queryFrame, queryFrame_update_input]
          have hlast : b ∈ TM2.step queryTransfer mid := by
            have he : x = (2 : Alphabet) := Fin.ext hx
            simp [b, mid, queryCfg, queryTransfer, he, queryFrame, queryFrame_update_input,
              queryFrame_update_right]
          have hinter : StateTransition.Reaches (TM2.step queryTransfer) a mid :=
            Relation.ReflTransGen.single hfirst
          exact hinter.tail hlast
      have hrest := ih (x :: acc) (some .cons)
      change StateTransition.Reaches (TM2.step queryTransfer) a _
      rw [List.reverse_cons, List.append_assoc]
      exact hr.trans hrest

/-- Transfer a word supplied in reverse order, consuming the sentinel but
leaving the outer computation state untouched on the input stack. -/
theorem queryTransfer_evaluates (word : List Alphabet) (payload : List ℕ)
    (left right : List Alphabet) (ticks : List Γ') (v : Option Γ') :
    queryCfg none (some .cons) left (word ++ right) ticks (trList payload) ∈
      StateTransition.eval (TM2.step queryTransfer)
        (queryCfg (some .next) v left right ticks (trList (word.reverse.map Fin.val ++ 3 :: payload))) := by
  apply StateTransition.mem_eval.mpr
  exact ⟨by simpa using queryTransfer_reaches word.reverse payload left right ticks v, rfl⟩

end MO338447

end

/- NativeOracle.lean -/
section

open Turing

namespace MO338447

/-- Expose the halted tape as a configuration before terminating the
wrapped machine. -/
def retainHaltStep {α : Type} (step : α → Option α) : α ⊕ α → Option (α ⊕ α)
  | .inl a => some ((step a).elim (.inr a) .inl)
  | .inr _ => none

theorem retainHalt_evaluates {α : Type} {step : α → Option α} {a b : α}
    (h : b ∈ StateTransition.eval step a) :
    Sum.inr b ∈ StateTransition.eval (retainHaltStep step) (Sum.inl a) := by
  obtain ⟨hr, hn⟩ := StateTransition.mem_eval.mp h
  have hh : StateTransition.Reaches (retainHaltStep step) (Sum.inl a) (Sum.inl b) := by
    clear h hn
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail h₁ h₂ ih =>
        apply ih.tail
        rw [retainHaltStep, show step _ = some _ from h₂]
        rfl
  apply StateTransition.mem_eval.mpr
  refine ⟨hh.tail ?_, rfl⟩
  rw [retainHaltStep, hn]
  rfl

/-- The decoded tape is defined both before and after the native simulator
finishes. -/
def nativeTape {Γ Δ Λ : Type} [Inhabited Γ] (c : ClockCfg Γ Δ Λ) : Tape Γ :=
  ⟨c.var.1, ListBlank.mk (c.stk .left), ListBlank.mk (c.stk .right)⟩

private theorem nativeView_eq {Γ Δ Λ : Type} [Inhabited Γ] (c : ClockCfg Γ Δ Λ) :
    nativeView c = c.l.map (fun q => ⟨q, nativeTape c⟩) := rfl

private theorem nativeTape_lastStep {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (D : TM0.Machine Γ Λ) (mark : Δ) (c : ClockCfg Γ Δ Λ) (s : TM0.Cfg Γ Λ)
    (hview : nativeView c = some s) (hstop : TM0.step D s = none) :
    nativeTape (nativeStep D mark c) = s.Tape := by
  rcases c with ⟨_ | q, v, S⟩
  · simp [nativeView] at hview
  · have hconfig : s = ⟨q, ⟨v.1, ListBlank.mk (S .left), ListBlank.mk (S .right)⟩⟩ :=
      (Option.some.inj hview).symm
    subst s
    have hd : D q v.1 = none := by
      simpa only [TM0.step, Option.map_eq_none_iff] using hstop
    simp [nativeStep, nativeClock, nativeTape, hd, Function.update_of_ne]

/-- Active configurations agree on the entire source configuration, and
terminal configurations agree on the final tape. -/
def NativeCallRelation {Γ Δ Λ : Type} [Inhabited Γ]
    (s : TM0.Cfg Γ Λ ⊕ TM0.Cfg Γ Λ) (c : ClockCfg Γ Δ Λ) : Prop :=
  match s with
  | .inl a => nativeView c = some a
  | .inr a => c.l = none ∧ nativeTape c = a.Tape

theorem nativeCall_respects {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (D : TM0.Machine Γ Λ) (mark : Δ) :
    StateTransition.Respects (retainHaltStep (TM0.step D)) (TM2.step (nativeClock D mark))
      (NativeCallRelation (Γ := Γ) (Δ := Δ) (Λ := Λ)) := by
  intro s c hrel
  cases s with
  | inr a =>
      change c.l = none ∧ nativeTape c = a.Tape at hrel
      have hnone := hrel.1
      rcases c with ⟨l,v,S⟩
      change l = none at hnone
      subst l
      rfl
  | inl a =>
      change nativeView c = some a at hrel
      have hstep : TM2.step (nativeClock D mark) c = some (nativeStep D mark c) := by
        rcases c with ⟨_ | q,v,S⟩
        · simp [nativeView] at hrel
        · rfl
      have hview := nativeStep_view D mark c
      rw [hrel] at hview
      change nativeView (nativeStep D mark c) = TM0.step D a at hview
      cases hs : TM0.step D a with
      | none =>
          have htape := nativeTape_lastStep D mark c a hrel hs
          have hl : (nativeStep D mark c).l = none := by
            rw [hs, nativeView_eq, Option.map_eq_none_iff] at hview
            exact hview
          simpa only [retainHaltStep, hs, Option.elim_none] using
            (show ∃ b, NativeCallRelation (.inr a) b ∧
                StateTransition.Reaches₁ (TM2.step (nativeClock D mark)) c b from
              ⟨nativeStep D mark c, ⟨hl, htape⟩, Relation.TransGen.single hstep⟩)
      | some b =>
          rw [hs] at hview
          simpa only [retainHaltStep, hs, Option.elim_some] using
            (show ∃ d, NativeCallRelation (.inl b) d ∧
                StateTransition.Reaches₁ (TM2.step (nativeClock D mark)) c d from
              ⟨nativeStep D mark c, hview, Relation.TransGen.single hstep⟩)

private theorem nativeCall_input_preserved_aux {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (D : TM0.Machine Γ Λ) (mark : Δ) {a b : ClockCfg Γ Δ Λ}
    (h : b ∈ TM2.step (nativeClock D mark) a) :
    b.stk .input = a.stk .input := by
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp at h
  | some q =>
      have hs : b ∈ some (nativeStep D mark ⟨some q,v,S⟩) := h
      have hb : b = nativeStep D mark ⟨some q,v,S⟩ := by simpa using hs.symm
      rw [hb, nativeStep_input]

theorem nativeCall_input_preserved {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (D : TM0.Machine Γ Λ) (mark : Δ) {a b : ClockCfg Γ Δ Λ}
    (h : b ∈ StateTransition.eval (TM2.step (nativeClock D mark)) a) :
    b.stk .input = a.stk .input := by
  obtain ⟨hr, hh⟩ := StateTransition.mem_eval.mp h
  clear h hh
  induction hr with
  | refl => rfl
  | tail h₁ hs ih => exact (nativeCall_input_preserved_aux D mark hs).trans ih

/-- Call a supplied native decider while preserving an independent stack.
The decoder can inspect the halted tape. -/
theorem nativeCall_evaluates {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (D : TM0.Machine Γ Λ) (mark : Δ) (input : List Γ) (c : ClockCfg Γ Δ Λ)
    (hc : nativeView c = some (TM0.init input)) {out : ListBlank Γ}
    (hout : out ∈ TM0.eval D input) :
    ∃ d ∈ StateTransition.eval (TM2.step (nativeClock D mark)) c,
      (nativeTape d).right₀ = out ∧ d.stk .input = c.stk .input := by
  obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hout
  obtain ⟨d, hdrel, hd⟩ := StateTransition.tr_eval (nativeCall_respects D mark)
    (show NativeCallRelation (.inl (TM0.init input)) c from hc) (retainHalt_evaluates hb)
  exact ⟨d, hd, congrArg Tape.right₀ hdrel.2, nativeCall_input_preserved D mark hd⟩

end MO338447

end

/- CountedRefinement.lean -/
section

open StateTransition

namespace MO338447

/-- Execute a prescribed number of transitions, propagating halting as none. -/
def countedRun {σ : Type*} (f : σ → Option σ) (a : Option σ) (n : ℕ) : Option σ :=
  (fun o : Option σ => o.bind f)^[n] a

theorem countedRun_succ {σ : Type*} (f : σ → Option σ) (a : Option σ) (n : ℕ) :
    countedRun f a (n + 1) = (countedRun f a n).bind f := by
  exact Function.iterate_succ_apply' (fun o : Option σ => o.bind f) n a

theorem countedRun_add {σ : Type*} (f : σ → Option σ) (a : Option σ) (n m : ℕ) :
    countedRun f a (m + n) = countedRun f (countedRun f a n) m := by
  simp [countedRun, Function.iterate_add_apply]

theorem countedRun_none_absorbing {σ : Type*} (f : σ → Option σ) (a : Option σ) {n m : ℕ}
    (h : countedRun f a n = none) (hle : n ≤ m) : countedRun f a m = none := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [countedRun_succ, ih]; rfl

theorem reachesOne_has_count {σ : Type*} {f : σ → Option σ} {a b : σ}
    (hr : Reaches₁ f a b) : ∃ n : ℕ, 0 < n ∧ countedRun f (some a) n = some b := by
  induction hr with
  | single h =>
      exact ⟨1, Nat.zero_lt_succ 0, by simpa [countedRun] using h⟩
  | tail _ h ih =>
      obtain ⟨n, _, hn⟩ := ih
      refine ⟨n + 1, Nat.zero_lt_succ n, ?_⟩
      rw [countedRun_succ, hn]
      exact h

/-- A refinement with a nonempty target path per source step cannot reduce
the number of successful steps needed to reach a related state. -/
theorem countedRun_refines {α β : Type*} {f : α → Option α} {g : β → Option β}
    {tr : α → β → Prop} (H : Respects f g tr) {a : α} {a' : β} (ha : tr a a')
    (n : ℕ) {b : α} (hn : countedRun f (some a) n = some b) :
    ∃ b' m, n ≤ m ∧ countedRun g (some a') m = some b' ∧ tr b b' := by
  induction n generalizing b with
  | zero =>
      have hb : a = b := by simpa [countedRun] using hn
      subst b
      exact ⟨a', 0, le_rfl, rfl, ha⟩
  | succ n ih =>
      rw [countedRun_succ] at hn
      cases he : countedRun f (some a) n with
      | none => simp [he] at hn
      | some d =>
          obtain ⟨d', m, hm, hdm, hd⟩ := ih he
          have hstep : f d = some b := by simpa [he] using hn
          have hresp := H hd
          rw [hstep] at hresp
          obtain ⟨b', hb, hreach⟩ := hresp
          obtain ⟨k, hk, hkb⟩ := reachesOne_has_count hreach
          refine ⟨b', k + m, by omega, ?_, hb⟩
          rw [countedRun_add, hdm, hkb]

/-- A halting source trace of length n+1 gives a halting target trace of
length m+1 with m at least n. Neither trace has halted earlier. -/
theorem countedHalt_refines {α β : Type*} {f : α → Option α} {g : β → Option β}
    {tr : α → β → Prop} (H : Respects f g tr) {a : α} {a' : β} (ha : tr a a')
    {n : ℕ} {b : α} (hn : countedRun f (some a) n = some b) (hb : f b = none) :
    ∃ m, n ≤ m ∧ countedRun g (some a') (m + 1) = none ∧
      ∀ k ≤ m, countedRun g (some a') k ≠ none := by
  obtain ⟨b', m, hm, hbm, htr⟩ := countedRun_refines H ha n hn
  have hhalt := H htr
  rw [hb] at hhalt
  refine ⟨m, hm, ?_, ?_⟩
  · rw [countedRun_succ, hbm]
    exact hhalt
  · intro k hk hnone
    have hbad := countedRun_none_absorbing g (some a') hnone hk
    rw [hbm] at hbad
    cases hbad

end MO338447

end

/- BinaryAlphabet.lean -/
section

open Turing

namespace MO338447



theorem readBinarySymbol_rightInverse :
    Function.RightInverse binarySymbol readBinarySymbol := by
  intro b
  cases b <;> rfl

/-- Mapping an output tape to the three-symbol alphabet and back loses no data. -/
theorem readBinaryTape_leftInverse (L : ListBlank Bool) :
    (L.map binarySymbol).map readBinarySymbol = L := by
  induction L using ListBlank.induction_on with
  | _ l =>
    have hf : (fun x : Bool => readBinarySymbol (binarySymbol x)) = id :=
      funext readBinarySymbol_rightInverse
    simp only [ListBlank.map_mk, List.map_map]
    change ListBlank.mk (l.map fun x => readBinarySymbol (binarySymbol x)) = _
    rw [hf, List.map_id]

def binaryToAlphabet {Λ : Type} [Inhabited Λ] (M : TM0.Machine Bool Λ) :
    TM0.Machine Alphabet Λ :=
  M.map binarySymbol readBinarySymbol id id

theorem binaryToAlphabet_step {Λ : Type} [Inhabited Λ] (M : TM0.Machine Bool Λ)
    (a : TM0.Cfg Bool Λ) :
    TM0.step (binaryToAlphabet M) (a.map binarySymbol id) =
      (TM0.step M a).map (TM0.Cfg.map binarySymbol id) :=
  (M.map_step binarySymbol readBinarySymbol id id (S := Set.univ)
    readBinarySymbol_rightInverse (fun _ _ => rfl) a (Set.mem_univ _)).symm

theorem binaryToAlphabet_countedRun {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Bool Λ) (input : List Bool) (t : ℕ) :
    countedRun (TM0.step (binaryToAlphabet M)) (some (TM0.init (input.map binarySymbol))) t =
      (countedRun (TM0.step M) (some (TM0.init input)) t).map (TM0.Cfg.map binarySymbol id) := by
  induction t with
  | zero =>
    exact congrArg some (TM0.map_init binarySymbol ⟨id, rfl⟩ input).symm
  | succ t ih =>
    rw [countedRun_succ, countedRun_succ, ih]
    cases countedRun (TM0.step M) (some (TM0.init input)) t with
    | none => rfl
    | some a => exact binaryToAlphabet_step M a

theorem binaryToAlphabet_haltsWithin {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Bool Λ) (input : List Bool) (t : ℕ) :
    countedRun (TM0.step (binaryToAlphabet M)) (some (TM0.init (input.map binarySymbol))) t =
      none ↔ countedRun (TM0.step M) (some (TM0.init input)) t = none := by
  rw [binaryToAlphabet_countedRun, Option.map_eq_none_iff]

private theorem binaryRightTape {Λ : Type} [Inhabited Λ] (a : TM0.Cfg Bool Λ) :
    (a.map binarySymbol id : TM0.Cfg Alphabet Λ).Tape.right₀ =
      a.Tape.right₀.map binarySymbol := by
  simp [TM0.Cfg.map, Tape.map, Tape.right₀, ListBlank.map_cons]

/-- Alphabet embedding preserves exact input and output tapes, and the
counted simulation also preserves the first stopping time. -/
theorem binaryToAlphabet_eval {Λ : Type} [Inhabited Λ] (M : TM0.Machine Bool Λ)
    (input : List Bool) :
    TM0.eval (binaryToAlphabet M) (input.map binarySymbol) =
      (TM0.eval M input).map (ListBlank.map binarySymbol) := by
  let g : PointedMap Λ Λ := ⟨id, rfl⟩
  have hrel := M.map_respects binarySymbol readBinarySymbol g id (TM0.univ_supports M)
    readBinarySymbol_rightInverse (fun _ _ => rfl)
  have hinit : (TM0.init input : TM0.Cfg Bool Λ).q ∈ (Set.univ : Set Λ) ∧
      TM0.Cfg.map binarySymbol g (TM0.init input) = TM0.init (input.map binarySymbol) :=
    ⟨Set.mem_univ _, TM0.map_init binarySymbol g input⟩
  ext L
  simp only [TM0.eval, Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, ⟨_, rfl⟩, ha⟩ := StateTransition.tr_eval_rev hrel hinit hc
    exact ⟨_, ⟨a, ha, rfl⟩, (binaryRightTape a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨c, ⟨_, rfl⟩, hc⟩ := StateTransition.tr_eval hrel hinit ha
    exact ⟨_, hc, binaryRightTape a⟩

end MO338447

end

/- NativeClockRun.lean -/
section

open Turing

namespace MO338447

/-- Preserve the input and keep the terminal configuration accessible after
the native clock is exhausted. -/
def nativeRun {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ) (input : List Δ) :
    ℕ → ClockCfg Alphabet Δ (Fin (n+1))
  | 0 => TM2.init ClockStack.ticks input
  | t+1 => nativeStep m mark (nativeRun m mark input t)

theorem nativeRun_view {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) (t : ℕ) :
    nativeView (nativeRun m mark input t) = clockRun m t := by
  induction t with
  | zero =>
      simp [nativeRun, nativeView, TM2.init, TM0.init, clockRun, Tape.mk₁, Tape.mk₂,
        Tape.mk', Function.update_of_ne]
      rfl
  | succ t ih =>
      simp only [nativeRun, clockRun, nativeStep_view, ih]

theorem nativeRun_input {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) (t : ℕ) :
    (nativeRun m mark input t).stk .input = [] := by
  induction t with
  | zero => simp [nativeRun, TM2.init, Function.update_of_ne]
  | succ t ih => rw [nativeRun, nativeStep_input, ih]

private theorem nativeRun_active {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) {t : ℕ} (ht : t < leastStop m) :
    (nativeRun m mark input t).l.isSome = true := by
  cases hl : (nativeRun m mark input t).l with
  | none =>
      have he : nativeView (nativeRun m mark input t) = none := by simp [nativeView, hl]
      rw [nativeRun_view] at he
      exact (not_lt_of_ge (leastStop_le he) ht).elim
  | some l => rfl

theorem nativeRun_ticks {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) {t : ℕ} (ht : t ≤ leastStop m) :
    (nativeRun m mark input t).stk .ticks = List.replicate t mark ++ input := by
  induction t with
  | zero => simp [nativeRun, TM2.init]
  | succ t ih =>
      rw [nativeRun, nativeStep_ticks,
        if_pos (nativeRun_active m mark input (Nat.lt_of_succ_le ht)),
        ih (Nat.le_of_succ_le ht), List.replicate_succ, List.cons_append]

private theorem nativeRun_reaches {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) {t : ℕ} (ht : t ≤ leastStop m) :
    StateTransition.Reaches (TM2.step (nativeClock m mark)) (TM2.init .ticks input)
      (nativeRun m mark input t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
      apply (ih (Nat.le_of_succ_le ht)).tail
      have hactive := nativeRun_active m mark input (Nat.lt_of_succ_le ht)
      generalize hc : nativeRun m mark input t = c at hactive ⊢
      rw [nativeRun, hc]
      rcases c with ⟨_ | q, v, S⟩
      · cases hactive
      · rfl

/-- A fixed-size program per original state produces the exact least stopping
time in unary and preserves the independent input. -/
theorem nativeClock_terminal {Δ : Type} {n : ℕ} (m : BlankMachine n) (mark : Δ)
    (input : List Δ) (hm : ∃ t, StopsWithin m t) :
    ∃ c ∈ StateTransition.eval (TM2.step (nativeClock m mark)) (TM2.init .ticks input),
      c.stk .ticks = List.replicate (leastStop m) mark ++ input ∧ c.stk .input = [] := by
  let c := nativeRun m mark input (leastStop m)
  have hv : nativeView c = none :=
    (nativeRun_view m mark input _).trans (leastStop_stops hm)
  have hs : TM2.step (nativeClock m mark) c = none := by
    rcases c with ⟨_ | q, v, S⟩
    · rfl
    · simp [nativeView] at hv
  exact ⟨c, StateTransition.mem_eval.mpr ⟨nativeRun_reaches m mark input le_rfl, hs⟩,
    nativeRun_ticks m mark input le_rfl, nativeRun_input m mark input _⟩

end MO338447

end

/- StackLift.lean -/
section

open Turing

namespace MO338447

variable {K J Λ σ τ : Type} {Γ : K → Type} {Δ : J → Type}

def liftStackStmt (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (put : σ → τ → τ) : TM2.Stmt Γ Λ σ → TM2.Stmt Δ Λ τ
  | .push k f p => .push (i k) (fun v => e k (f (get v))) (liftStackStmt i e get put p)
  | .peek k f p =>
      .peek (i k) (fun v a => put (f (get v) (a.map (e k).symm)) v) (liftStackStmt i e get put p)
  | .pop k f p =>
      .pop (i k) (fun v a => put (f (get v) (a.map (e k).symm)) v) (liftStackStmt i e get put p)
  | .load f p => .load (fun v => put (f (get v)) v) (liftStackStmt i e get put p)
  | .branch f p q => .branch (f ∘ get) (liftStackStmt i e get put p) (liftStackStmt i e get put q)
  | .goto f => .goto (f ∘ get)
  | .halt => .halt

def projectStacks (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (S : ∀ j, List (Δ j)) : ∀ k, List (Γ k) :=
  fun k => (S (i k)).map (e k).symm

def projectStackCfg (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (c : TM2.Cfg Δ Λ τ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, get c.var, projectStacks i e c.stk⟩

variable [DecidableEq K] [DecidableEq J]

private theorem projectStacks_update (i : K → J) (hi : Function.Injective i)
    (e : ∀ k, Γ k ≃ Δ (i k)) (S : ∀ j, List (Δ j)) (k : K) (v : List (Δ (i k))) :
    projectStacks i e (Function.update S (i k) v) =
      Function.update (projectStacks i e S) k (v.map (e k).symm) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [projectStacks]
  · have hij : i j ≠ i k := fun he => h (hi he)
    simp [projectStacks, Function.update_of_ne, hij, h]

private theorem projectLift_stepAux (i : K → J) (hi : Function.Injective i)
    (e : ∀ k, Γ k ≃ Δ (i k)) (get : τ → σ) (put : σ → τ → τ)
    (hput : ∀ w v, get (put w v) = w) (p : TM2.Stmt Γ Λ σ)
    (v : τ) (S : ∀ j, List (Δ j)) :
    projectStackCfg i e get (TM2.stepAux (liftStackStmt i e get put p) v S) =
      TM2.stepAux p (get v) (projectStacks i e S) := by
  induction p generalizing v S with
  | push k f p ih =>
      simp only [liftStackStmt, TM2.stepAux, ih, projectStacks_update i hi]
      congr 1
      simp [projectStacks]
  | peek k f p ih =>
      simp only [liftStackStmt, TM2.stepAux, ih, hput, projectStacks, List.head?_map]
  | pop k f p ih =>
      simp only [liftStackStmt, TM2.stepAux, ih, hput, projectStacks_update i hi]
      simp only [projectStacks, List.head?_map, List.map_tail]
  | load f p ih => simp only [liftStackStmt, TM2.stepAux, ih, hput]
  | branch f p q ihp ihq =>
      cases hf : f (get v) <;> simp [liftStackStmt, hf, ihp, ihq]
  | goto f | halt => rfl

/-- A stack machine can run on a larger set of stacks and a larger register
store, with exactly the same projected transitions. -/
theorem projectLift_step (i : K → J) (hi : Function.Injective i)
    (e : ∀ k, Γ k ≃ Δ (i k)) (get : τ → σ) (put : σ → τ → τ)
    (hput : ∀ w v, get (put w v) = w) (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Δ Λ τ) :
    (TM2.step (fun l => liftStackStmt i e get put (M l)) c).map (projectStackCfg i e get) =
      TM2.step M (projectStackCfg i e get c) := by
  rcases c with ⟨_ | q, v, S⟩
  · rfl
  · change some (projectStackCfg i e get (TM2.stepAux (liftStackStmt i e get put (M q)) v S)) =
      some (TM2.stepAux (M q) (get v) (projectStacks i e S))
    rw [projectLift_stepAux i hi e get put hput]

omit [DecidableEq K] in
theorem liftStackStmt_preserves_other (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (put : σ → τ → τ) (p : TM2.Stmt Γ Λ σ)
    (v : τ) (S : ∀ j, List (Δ j)) (j : J) (hj : ∀ k, j ≠ i k) :
    (TM2.stepAux (liftStackStmt i e get put p) v S).stk j = S j := by
  induction p generalizing v S with
  | push k f p ih | pop k f p ih =>
      simp [liftStackStmt, ih, Function.update_of_ne (hj k)]
  | peek k f p ih | load f p ih => simp [liftStackStmt, ih]
  | branch f p q ihp ihq =>
      cases hf : f (get v) <;> simp [liftStackStmt, hf, ihp, ihq]
  | goto f | halt => rfl

omit [DecidableEq K] in
theorem liftStackStmt_preserves_register (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (put : σ → τ → τ) (p : TM2.Stmt Γ Λ σ)
    (v : τ) (S : ∀ j, List (Δ j)) {α : Type} (g : τ → α)
    (hg : ∀ w t, g (put w t) = g t) :
    g (TM2.stepAux (liftStackStmt i e get put p) v S).var = g v := by
  induction p generalizing v S with
  | push k f p ih | peek k f p ih | pop k f p ih | load f p ih =>
      simp [liftStackStmt, ih, hg]
  | branch f p q ihp ihq =>
      cases hf : f (get v) <;> simp [liftStackStmt, hf, ihp, ihq]
  | goto f | halt => rfl


theorem liftStack_respects (i : K → J) (hi : Function.Injective i)
    (e : ∀ k, Γ k ≃ Δ (i k)) (get : τ → σ) (put : σ → τ → τ)
    (hput : ∀ w v, get (put w v) = w) {α : Type} (g : τ → α)
    (hg : ∀ w v, g (put w v) = g v) (M : Λ → TM2.Stmt Γ Λ σ)
    (initial : TM2.Cfg Δ Λ τ) :
    StateTransition.Respects (TM2.step M)
      (TM2.step fun q => liftStackStmt i e get put (M q)) fun a c =>
        projectStackCfg i e get c = a ∧
        g c.var = g initial.var ∧
        ∀ j, (∀ k, j ≠ i k) → c.stk j = initial.stk j := by
  rintro a ⟨_ | q, v, S⟩ ⟨rfl, hreg, hstk⟩
  · rfl
  · let b := TM2.stepAux (liftStackStmt i e get put (M q)) v S
    change ∃ c, (projectStackCfg i e get c =
      TM2.stepAux (M q) (get v) (projectStacks i e S) ∧
        g c.var = g initial.var ∧ (∀ j, (∀ k, j ≠ i k) → c.stk j = initial.stk j)) ∧
      StateTransition.Reaches₁ (TM2.step fun q => liftStackStmt i e get put (M q))
        ⟨some q, v, S⟩ c
    refine ⟨b, ⟨projectLift_stepAux i hi e get put hput (M q) v S, ?_, ?_⟩,
      Relation.TransGen.single rfl⟩
    · exact (liftStackStmt_preserves_register i e get put (M q) v S g hg).trans hreg
    · intro j hj
      exact (liftStackStmt_preserves_other i e get put (M q) v S j hj).trans (hstk j hj)

end MO338447

end

/- StackSequence.lean -/
section

open Turing

namespace MO338447

variable {K : Type} {Γ : K → Type} {Λ Ξ σ : Type}

def prefixStmt (start : Ξ) : TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Λ ⊕ Ξ) σ
  | .push k f p => .push k f (prefixStmt start p)
  | .peek k f p => .peek k f (prefixStmt start p)
  | .pop k f p => .pop k f (prefixStmt start p)
  | .load f p => .load f (prefixStmt start p)
  | .branch f p q => .branch f (prefixStmt start p) (prefixStmt start q)
  | .goto f => .goto fun v => .inl (f v)
  | .halt => .goto fun _ => .inr start

def suffixStmt : TM2.Stmt Γ Ξ σ → TM2.Stmt Γ (Λ ⊕ Ξ) σ
  | .push k f p => .push k f (suffixStmt p)
  | .peek k f p => .peek k f (suffixStmt p)
  | .pop k f p => .pop k f (suffixStmt p)
  | .load f p => .load f (suffixStmt p)
  | .branch f p q => .branch f (suffixStmt p) (suffixStmt q)
  | .goto f => .goto fun v => .inr (f v)
  | .halt => .halt

/-- Run the prefix until its terminal instruction, then start the suffix
without changing the registers or the stacks. -/
def stackSequence (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ) (Q : Ξ → TM2.Stmt Γ Ξ σ) :
    Λ ⊕ Ξ → TM2.Stmt Γ (Λ ⊕ Ξ) σ
  | .inl l => prefixStmt start (P l)
  | .inr l => suffixStmt (Q l)

def prefixCfg (start : Ξ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ (Λ ⊕ Ξ) σ :=
  ⟨some (c.l.elim (.inr start) .inl), c.var, c.stk⟩

def suffixCfg (c : TM2.Cfg Γ Ξ σ) : TM2.Cfg Γ (Λ ⊕ Ξ) σ :=
  ⟨c.l.map Sum.inr, c.var, c.stk⟩

variable [DecidableEq K]

private theorem prefixStmt_stepAux (start : Ξ) (p : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (prefixStmt start p) v S = prefixCfg start (TM2.stepAux p v S) := by
  induction p generalizing v S with
  | push k f p ih | peek k f p ih | pop k f p ih | load f p ih =>
      simp [prefixStmt, ih]
  | branch f p q ihp ihq =>
      cases h : f v <;> simp [prefixStmt, h, ihp, ihq]
  | goto f | halt => rfl

private theorem suffixStmt_stepAux (p : TM2.Stmt Γ Ξ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (suffixStmt (Λ := Λ) p) v S = suffixCfg (TM2.stepAux p v S) := by
  induction p generalizing v S with
  | push k f p ih | peek k f p ih | pop k f p ih | load f p ih =>
      simp [suffixStmt, ih]
  | branch f p q ihp ihq =>
      cases h : f v <;> simp [suffixStmt, h, ihp, ihq]
  | goto f | halt => rfl

private theorem prefix_step (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : b ∈ TM2.step P a) :
    prefixCfg start b ∈ TM2.step (stackSequence start P Q) (prefixCfg start a) := by
  rcases a with ⟨_ | l, v, S⟩
  · simp at h
  · simp only [TM2.step, Option.mem_def, Option.some.injEq] at h
    subst b
    simp [prefixCfg, stackSequence, prefixStmt_stepAux]

private theorem suffix_step (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) (a : TM2.Cfg Γ Ξ σ) :
    TM2.step (stackSequence start P Q) (suffixCfg (Λ := Λ) a) =
      (TM2.step Q a).map suffixCfg := by
  rcases a with ⟨_ | l, v, S⟩
  · rfl
  · simp [suffixCfg, stackSequence, suffixStmt_stepAux]

theorem stackSequence_evaluates (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) {a b : TM2.Cfg Γ Λ σ}
    {d : TM2.Cfg Γ Ξ σ}
    (hP : b ∈ StateTransition.eval (TM2.step P) a)
    (hQ : d ∈ StateTransition.eval (TM2.step Q) ⟨some start, b.var, b.stk⟩) :
    suffixCfg d ∈ StateTransition.eval (TM2.step (stackSequence start P Q)) (prefixCfg start a) := by
  obtain ⟨hPb, hPh⟩ := StateTransition.mem_eval.mp hP
  obtain ⟨hQd, hQh⟩ := StateTransition.mem_eval.mp hQ
  have hp : StateTransition.Reaches (TM2.step (stackSequence start P Q))
      (prefixCfg start a) (prefixCfg start b) := by
    clear hP hQ hPh hQd hQh
    induction hPb with
    | refl => exact Relation.ReflTransGen.refl
    | tail h e ih => exact ih.tail (prefix_step start P Q e)
  have hhandoff : prefixCfg start b = suffixCfg (Λ := Λ) ⟨some start, b.var, b.stk⟩ := by
    rcases b with ⟨_ | l, v, S⟩
    · rfl
    · simp at hPh
  have hq : StateTransition.Reaches (TM2.step (stackSequence start P Q))
      (suffixCfg (Λ := Λ) ⟨some start, b.var, b.stk⟩) (suffixCfg d) := by
    clear hQ hQh
    induction hQd with
    | refl => exact Relation.ReflTransGen.refl
    | tail h e ih =>
      apply ih.tail
      rw [suffix_step]
      exact Option.mem_map.mpr ⟨_, e, rfl⟩
  rw [hhandoff] at hp
  apply StateTransition.mem_eval.mpr
  exact ⟨hp.trans hq, by rw [suffix_step, hQh]; rfl⟩


/-- A suffix evaluates independently of the programs at the other labels
of a sum machine. -/
theorem suffix_phase_evaluates (R : Λ ⊕ Ξ → TM2.Stmt Γ (Λ ⊕ Ξ) σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) (hR : ∀ q, R (.inr q) = suffixStmt (Q q))
    {a b : TM2.Cfg Γ Ξ σ} (hb : b ∈ StateTransition.eval (TM2.step Q) a) :
    suffixCfg (Λ := Λ) b ∈ StateTransition.eval (TM2.step R) (suffixCfg a) := by
  have hstep (c : TM2.Cfg Γ Ξ σ) : TM2.step R (suffixCfg c) =
        (TM2.step Q c).map suffixCfg := by
    rcases c with ⟨_ | q, v, S⟩
    · rfl
    · simp [suffixCfg, hR, suffixStmt_stepAux]
  obtain ⟨hr, ht⟩ := StateTransition.mem_eval.mp hb
  apply StateTransition.mem_eval.mpr
  refine ⟨?_, by rw [hstep, ht]; rfl⟩
  clear ht hb
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hx ih =>
    apply ih.tail
    rw [hstep]
    exact Option.mem_map.mpr ⟨_,hx,rfl⟩

end MO338447

end

/- BoundedInterpreter.lean -/
section

open Turing

namespace MO338447.BoundedInterpreter

abbrev Buffer := List Symbol × List Symbol
abbrev Configuration := ℕ × Buffer

/-- The right buffer starts at the scanned cell. Empty buffers extend with blanks. -/
def updateBuffer (p : Buffer) (a : Operation) : Buffer :=
  Sum.casesOn a
    (fun d => bif d then (p.2.headI :: p.1, p.2.tail) else (p.1.tail, p.1.headI :: p.2))
    (fun s => (p.1, s :: p.2.tail))

def lookup (T : Table) (c : Configuration) : Entry :=
  (T.getD c.1 []).getD c.2.2.headI.val none

def step (T : Table) (c : Configuration) : Option Configuration :=
  (lookup T c).map fun p => (p.1, updateBuffer c.2 p.2)

def initial : Configuration := (0, [], [])

def run (T : Table) (t : ℕ) : Option Configuration :=
  countedRun (step T) (some initial) t

def haltsBy (T : Table) (t : ℕ) : Bool := !(run T t).isSome

theorem primrec_updateBuffer : Primrec₂ updateBuffer := by
  change Primrec (fun p : Buffer × Operation => updateBuffer p.1 p.2)
  unfold updateBuffer
  apply Primrec.sumCasesOn Primrec.snd
  · refine Primrec₂.mk (Primrec.cond
      (Primrec.snd : Primrec (Prod.snd : (Buffer × Operation) × Bool → Bool)) ?_ ?_)
    · refine Primrec.pair (Primrec.list_cons.comp ?_ ?_) ?_
      · exact Primrec.list_headI.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      · exact Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      · exact Primrec.list_tail.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    · refine Primrec.pair ?_ (Primrec.list_cons.comp ?_ ?_)
      · exact Primrec.list_tail.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      · exact Primrec.list_headI.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      · exact Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  · apply Primrec₂.mk
    refine Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd ?_)
    exact Primrec.list_tail.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))

theorem primrec_lookup : Primrec₂ lookup := by
  exact (Primrec.list_getD (none : Entry)).comp₂
    ((Primrec.list_getD ([] : List Entry)).comp₂ Primrec₂.left
      (Primrec.fst.comp Primrec₂.right))
    (Primrec.fin_val.comp (Primrec.list_headI.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec₂.right))))

theorem primrec_step : Primrec₂ step := by
  apply Primrec₂.mk
  unfold step
  apply Primrec.option_map primrec_lookup
  apply Primrec₂.mk
  exact (Primrec.fst.comp Primrec.snd).pair
    (primrec_updateBuffer.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

theorem primrec_run : Primrec₂ run := by
  apply Primrec₂.mk
  exact Primrec.nat_iterate Primrec.snd (Primrec.const (some initial))
    (Primrec₂.mk (Primrec.option_bind Primrec.snd (Primrec₂.mk
      (primrec_step.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))

theorem primrec_haltsBy : Primrec₂ haltsBy :=
  Primrec.not.comp (Primrec.option_isSome.comp primrec_run)



def tapeOf (p : Buffer) : Tape Symbol :=
  Tape.mk' (ListBlank.mk p.1) (ListBlank.mk p.2)

theorem tapeOf_update (p : Buffer) (a : TM0.Stmt Symbol) :
    tapeOf (updateBuffer p (encodeOperation a)) =
      match a with
      | .move d => (tapeOf p).move d
      | .write b => (tapeOf p).write b := by
  cases a with
  | move d =>
      cases d <;>
        simp [encodeOperation, updateBuffer, tapeOf, Tape.move_left_mk', Tape.move_right_mk',
          ListBlank.tail_mk, ListBlank.head_mk, ListBlank.cons_mk]
  | write s =>
      simp [encodeOperation, updateBuffer, tapeOf, Tape.write_mk', ListBlank.tail_mk,
        ListBlank.cons_mk]

theorem lookup_encoded {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (q : Fin (n + 1))
    (p : Buffer) :
    lookup (encodeTable M) (q.val, p) =
      (M q p.2.headI).map (fun z => (z.1.val, encodeOperation z.2)) := by
  simp only [lookup, encodeTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos q.isLt, Option.getD_some, dif_pos (p.2.headI).isLt, Fin.eta]

theorem run_matches {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (t : ℕ) :
    match countedRun (TM0.step M) (some (TM0.init [])) t with
    | none => run (encodeTable M) t = none
    | some c => ∃ p : Buffer, c.Tape = tapeOf p ∧ run (encodeTable M) t = some (c.q.val, p) := by
  induction t with
  | zero =>
      exact ⟨([], []), rfl, rfl⟩
  | succ t ih =>
      cases ht : countedRun (TM0.step M) (some (TM0.init [])) t with
      | none =>
          rw [ht] at ih
          rw [countedRun_succ, ht]
          change countedRun (step (encodeTable M)) (some initial) (t + 1) = none
          rw [countedRun_succ, show countedRun (step (encodeTable M)) (some initial) t = none from ih]
          rfl
      | some c =>
          rw [ht] at ih
          obtain ⟨p, hp, hrun⟩ := ih
          cases c with
          | mk q tape =>
              change tape = tapeOf p at hp
              subst tape
              have hsource : (tapeOf p).head = p.2.headI := by
                simp [tapeOf, Tape.mk'_head, ListBlank.head_mk]
              rw [countedRun_succ, ht]
              simp only [Option.bind_some, TM0.step, hsource]
              have hnext : run (encodeTable M) (t + 1) =
                  ((M q p.2.headI).map (fun z => (z.1.val, updateBuffer p (encodeOperation z.2)))) := by
                rw [run, countedRun_succ, show countedRun (step (encodeTable M)) (some initial) t =
                  some (q.val, p) from hrun]
                simp [step, lookup_encoded, Option.map_map, Function.comp_def]
              cases he : M q p.2.headI with
              | none => simpa [he] using hnext
              | some z =>
                  obtain ⟨q', op⟩ := z
                  refine ⟨updateBuffer p (encodeOperation op), ?_, ?_⟩
                  · cases op with
                    | move d => exact (tapeOf_update p (.move d)).symm
                    | write s => exact (tapeOf_update p (.write s)).symm
                  · simpa [he] using hnext

theorem haltsBy_iff {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (t : ℕ) :
    haltsBy (encodeTable M) t = true ↔
      countedRun (TM0.step M) (some (TM0.init [])) t = none := by
  have h := run_matches M t
  cases hc : countedRun (TM0.step M) (some (TM0.init [])) t with
  | none =>
      rw [hc] at h
      simp [haltsBy, h]
  | some c =>
      rw [hc] at h
      obtain ⟨p, _, hp⟩ := h
      simp [haltsBy, hp]

def decisionOnCode (x : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := Table × ℕ) x) (0 : ℕ)
    (fun p => bif haltsBy p.1 p.2 then 1 else 0)

theorem primrec_decisionOnCode : Primrec decisionOnCode := by
  unfold decisionOnCode
  apply Primrec.option_casesOn Primrec.decode (Primrec.const 0)
  apply Primrec₂.mk
  exact Primrec.cond (primrec_haltsBy.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) (Primrec.const 1) (Primrec.const 0)

/-- A single fixed finite code decides coded bounded halting for arbitrary tables. -/
theorem exists_fixed_boundedInterpreter : ∃ c : ToPartrec.Code,
    ∀ (T : Table) (t : ℕ), c.eval [Encodable.encode (T, t)] =
      Part.some [bif haltsBy T t then 1 else 0] := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code
    (Nat.Partrec'.of_prim (primrec_decisionOnCode.comp
      (Primrec.vector_head : Primrec (@List.Vector.head ℕ 0))))
  refine ⟨c, fun T t => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[Encodable.encode (T, t)], rfl⟩
  have hv := hc v
  change c.eval [Encodable.encode (T, t)] = Part.some [decisionOnCode (Encodable.encode (T, t))] at hv
  simpa only [decisionOnCode, Encodable.encodek] using hv

/-- The fixed code runs on the existing finitely supported TM2 interpreter. -/
theorem exists_fixed_boundedInterpreter_TM2 : ∃ c : ToPartrec.Code,
    ∀ (T : Table) (t : ℕ),
      StateTransition.eval (TM2.step PartrecToTM2.tr)
        (PartrecToTM2.init c [Encodable.encode (T, t)]) =
        Part.some (PartrecToTM2.halt [bif haltsBy T t then 1 else 0]) := by
  obtain ⟨c, hc⟩ := exists_fixed_boundedInterpreter
  exact ⟨c, fun T t => by rw [PartrecToTM2.tr_eval, hc]; rfl⟩

end MO338447.BoundedInterpreter

end

/- UnaryBudget.lean -/
section

open Turing

namespace MO338447.BoundedInterpreter

open ToPartrec (Code)

private def decisionOnTableCode (n t : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := Table) n) (0 : ℕ)
    (fun T => bif haltsBy T t then 1 else 0)

private theorem primrec_decisionOnTableCode : Primrec₂ decisionOnTableCode := by
  apply Primrec₂.mk
  unfold decisionOnTableCode
  apply Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const 0)
  apply Primrec₂.mk
  exact Primrec.cond (primrec_haltsBy.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    (Primrec.const 1) (Primrec.const 0)

private theorem exists_twoArgument_code : ∃ c : Code, ∀ (T : Table) (t : ℕ),
    c.eval [Encodable.encode T, t] =
      Part.some [bif haltsBy T t then 1 else 0] := by
  have h : Primrec (fun v : List.Vector ℕ 2 => decisionOnTableCode v.head v.tail.head) :=
    primrec_decisionOnTableCode.comp Primrec.vector_head
      (Primrec.vector_head.comp Primrec.vector_tail)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_prim h)
  refine ⟨c, fun T t => ?_⟩
  let v : List.Vector ℕ 2 := ⟨[Encodable.encode T, t], rfl⟩
  have hv := hc v
  change c.eval [Encodable.encode T, t] = Part.some [decisionOnTableCode (Encodable.encode T) t] at hv
  simpa only [decisionOnTableCode, Encodable.encodek] using hv

private def insertCounter : Code :=
  .cons .id (.comp .zero' .tail)

private def advanceUnary : Code :=
  .cons (.comp .succ .zero) (.cons .tail (.cons .succ (.comp .tail .tail)))

private def unaryLoop : Code := .case advanceUnary .zero'

private def withCounter (k : ℕ) (v : List ℕ) : List ℕ := v.headI :: k :: v.tail

private theorem insertCounter_eval (v : List ℕ) :
    insertCounter.eval v = Part.some (withCounter 0 v) := by
  simp [insertCounter, withCounter, pure, Part.bind_some]

private theorem advanceUnary_eval (k : ℕ) (v : List ℕ) :
    advanceUnary.eval (k :: v) = Part.some (1 :: withCounter (k + 1) v) := by
  simp [advanceUnary, withCounter, pure, Part.bind_some]

private theorem unaryLoop_eval (t k n : ℕ) :
    (Code.fix unaryLoop).eval (withCounter k (List.replicate t 0 ++ [n + 1])) =
      Part.some [n, k + t] := by
  induction t generalizing k with
  | zero =>
      rw [Code.fix_eval, Part.eq_some_iff]
      apply PFun.fix_stop
      simp [unaryLoop, withCounter, pure]
  | succ t ih =>
      let v := List.replicate t 0 ++ [n + 1]
      have hs : withCounter k (List.replicate (t + 1) 0 ++ [n + 1]) = 0 :: k :: v := by
        simp [withCounter, List.replicate_succ, v]
      let F : List ℕ →. (List ℕ ⊕ List ℕ) := fun x =>
        (unaryLoop.eval x).map fun z => if z.headI = 0 then Sum.inl z.tail else Sum.inr z.tail
      rw [hs, Code.fix_eval]
      change F.fix (0 :: k :: v) = _
      have hstep : Sum.inr (withCounter (k + 1) v) ∈ F (0 :: k :: v) := by
        simp [F, unaryLoop, advanceUnary_eval]
      rw [PFun.fix_fwd_eq (f := F) hstep]
      change (Code.fix unaryLoop).eval (withCounter (k + 1) v) = _
      simpa [v, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)


/-- A positive table sentinel follows the unary clock ticks. The fixed program
converts the tick prefix to an ordinary counter and then checks bounded halting. -/
theorem exists_unary_boundedInterpreter : ∃ c : Code, ∀ (T : Table) (t : ℕ),
    c.eval (List.replicate t 0 ++ [Encodable.encode T + 1]) =
      Part.some [bif haltsBy T t then 1 else 0] := by
  obtain ⟨c, hc⟩ := exists_twoArgument_code
  refine ⟨.comp c (.comp (.fix unaryLoop) insertCounter), fun T t => ?_⟩
  simp only [Code.comp_eval]
  change ((insertCounter.eval (List.replicate t 0 ++ [Encodable.encode T + 1])).bind
    (fun x => (Code.fix unaryLoop).eval x)).bind (fun x => c.eval x) = _
  rw [insertCounter_eval, Part.bind_some, unaryLoop_eval, Nat.zero_add, Part.bind_some]
  exact hc T t

theorem exists_unary_boundedInterpreter_TM2 : ∃ c : Code, ∀ (T : Table) (t : ℕ),
    StateTransition.eval (TM2.step PartrecToTM2.tr)
      (PartrecToTM2.init c (List.replicate t 0 ++ [Encodable.encode T + 1])) =
      Part.some (PartrecToTM2.halt [bif haltsBy T t then 1 else 0]) := by
  obtain ⟨c, hc⟩ := exists_unary_boundedInterpreter
  exact ⟨c, fun T t => by rw [PartrecToTM2.tr_eval, hc]; rfl⟩

end MO338447.BoundedInterpreter

end

/- ClockedInterpreter.lean -/
section

open Turing
open Turing.PartrecToTM2
open MO338447.BoundedInterpreter

namespace MO338447



abbrev InterpreterRegisters := (Alphabet × Alphabet) × Option Γ'

def clockedInhabited (n : ℕ) : Inhabited (Fin (n+1) ⊕ Λ') :=
  ⟨.inl default⟩

private def interpreterIndex : K' → InterpreterStacks
  | .main => .inl .ticks
  | .rev => .inr .rev
  | .aux => .inr .aux
  | .stack => .inr .stack

private theorem interpreterIndex_inj : Function.Injective interpreterIndex := by
  intro x y h
  cases x <;> cases y <;> simp_all [interpreterIndex]

private def interpreterSymbol (k : K') : Γ' ≃ InterpreterSymbols (interpreterIndex k) := by
  cases k <;> exact Equiv.refl _

def clockPhase {n : ℕ} (m : BlankMachine n) (q : Fin (n+1)) :
    TM2.Stmt InterpreterSymbols (Fin (n+1)) InterpreterRegisters :=
  liftStackStmt Sum.inl (fun _ => Equiv.refl _) Prod.fst (fun w v => (w, v.2))
    (nativeClock m Γ'.cons q)

def interpreterPhase (q : Λ') : TM2.Stmt InterpreterSymbols Λ' InterpreterRegisters :=
  liftStackStmt interpreterIndex interpreterSymbol Prod.snd (fun w v => (v.1, w))
    (tr q)

def clockedInterpreter {n : ℕ} (m : BlankMachine n) (c : Turing.ToPartrec.Code) :
    Fin (n+1) ⊕ Λ' → TM2.Stmt InterpreterSymbols (Fin (n+1) ⊕ Λ') InterpreterRegisters :=
  stackSequence (trNormal c Cont'.halt) (clockPhase m) interpreterPhase

def clockedEvaluation {n : ℕ} (m : BlankMachine n) (c : Turing.ToPartrec.Code)
    (input : List Γ') : Part (List Γ') :=
  let initial : TM2.Cfg InterpreterSymbols (Fin (n+1)) InterpreterRegisters :=
    TM2.init (.inl .ticks) input
  (StateTransition.eval (TM2.step (clockedInterpreter m c))
    (prefixCfg (trNormal c Cont'.halt) initial)).map (fun d => d.stk (.inl .ticks))

theorem clockedEvaluation_eq_tm2 {n : ℕ} (m : BlankMachine n) (c : Turing.ToPartrec.Code)
    (input : List Γ') :
    letI := clockedInhabited n
    clockedEvaluation m c input = TM2.eval (clockedInterpreter m c) (.inl .ticks) input := rfl

private theorem trList_unary_prefix (ticks x : ℕ) :
    trList (List.replicate ticks 0 ++ [x]) = List.replicate ticks Γ'.cons ++ trList [x] := by
  induction ticks with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, ih]

/-- The native clock passes its exact unary budget to the fixed interpreter
on their shared stack and leaves all other interpreter stacks untouched. -/
theorem clockedInterpreter_accepts {n : ℕ} (m : BlankMachine n) (hm : ∃ t, StopsWithin m t)
    (c : Turing.ToPartrec.Code) (token : ℕ) (result : List ℕ)
    (hi : StateTransition.eval (TM2.step tr)
          (PartrecToTM2.init c (List.replicate (leastStop m) 0 ++ [token])) =
          Part.some (PartrecToTM2.halt result)) :
    trList result ∈ clockedEvaluation m c (trList [token]) := by
  let input := trList [token]
  let a₀ : TM2.Cfg InterpreterSymbols (Fin (n+1)) InterpreterRegisters :=
    TM2.init (.inl .ticks) input
  let a : ClockCfg Alphabet Γ' (Fin (n+1)) := TM2.init .ticks input
  have hstart : projectStackCfg Sum.inl (fun _ => Equiv.refl _) Prod.fst a₀ = a := by
    change TM2.Cfg.mk (some default) default _ = TM2.Cfg.mk (some default) default _
    congr 1
    funext k
    cases k <;> simp [a₀, TM2.init, projectStacks, Function.update_of_ne]
  obtain ⟨b, hb, hticks, _⟩ := nativeClock_terminal m Γ'.cons input hm
  obtain ⟨b₀, ⟨hbproj, hbreg, hbstacks⟩, hbeval⟩ :=
    StateTransition.tr_eval
      (liftStack_respects Sum.inl (fun _ _ => Sum.inl.inj) (fun _ => Equiv.refl _)
        Prod.fst (fun w v => (w, v.2)) (fun _ _ => rfl) Prod.snd
        (fun _ _ => rfl) (nativeClock m Γ'.cons) a₀)
      ⟨hstart, rfl, fun _ _ => rfl⟩ hb
  have hbmain : b₀.stk (.inl .ticks) = trList (List.replicate (leastStop m) 0 ++ [token]) := by
    rw [trList_unary_prefix]
    change b₀.stk (.inl .ticks) = List.replicate (leastStop m) Γ'.cons ++ input
    rw [← hticks, ← hbproj]
    simp [projectStackCfg, projectStacks]
  let start := trNormal c Cont'.halt
  let a₁ : TM2.Cfg InterpreterSymbols Λ' InterpreterRegisters := ⟨some start, b₀.var, b₀.stk⟩
  have hready : projectStackCfg interpreterIndex interpreterSymbol Prod.snd a₁ =
      PartrecToTM2.init c (List.replicate (leastStop m) 0 ++ [token]) := by
    have hstack : projectStacks interpreterIndex interpreterSymbol b₀.stk =
        K'.elim (trList (List.replicate (leastStop m) 0 ++ [token])) [] [] [] := by
      funext k
      cases k with
      | main =>
        change List.map id (b₀.stk (.inl .ticks)) =
          trList (List.replicate (leastStop m) 0 ++ [token])
        simpa only [List.map_id] using hbmain
      | rev =>
        have h := hbstacks (.inr .rev) (fun _ h => by cases h)
        simpa [projectStacks, interpreterIndex, interpreterSymbol, Equiv.refl, Equiv.symm, a₀, TM2.init, Function.update_of_ne] using h
      | aux =>
        have h := hbstacks (.inr .aux) (fun _ h => by cases h)
        simpa [projectStacks, interpreterIndex, interpreterSymbol, Equiv.refl, Equiv.symm, a₀, TM2.init, Function.update_of_ne] using h
      | stack =>
        have h := hbstacks (.inr .stack) (fun _ h => by cases h)
        simpa [projectStacks, interpreterIndex, interpreterSymbol, Equiv.refl, Equiv.symm, a₀, TM2.init, Function.update_of_ne] using h
    have hreg : b₀.var.2 = none := hbreg
    change TM2.Cfg.mk (some start) b₀.var.2 (projectStacks interpreterIndex interpreterSymbol b₀.stk) =
      TM2.Cfg.mk (some start) none _
    rw [hreg, hstack]
  have houtput : PartrecToTM2.halt result ∈
      StateTransition.eval (TM2.step tr) (PartrecToTM2.init c
        (List.replicate (leastStop m) 0 ++ [token])) := by
    rw [hi]
    exact Part.mem_some_iff.mpr rfl
  obtain ⟨d, ⟨hdproj, -, -⟩, hdeval⟩ :=
    StateTransition.tr_eval
      (liftStack_respects interpreterIndex interpreterIndex_inj interpreterSymbol
        Prod.snd (fun w v => (v.1, w)) (fun _ _ => rfl) Prod.fst
        (fun _ _ => rfl) tr a₁)
      ⟨hready, rfl, fun _ _ => rfl⟩ houtput
  have h := stackSequence_evaluates start (clockPhase m) interpreterPhase hbeval hdeval
  have hmain : d.stk (.inl .ticks) = trList result := by
    have h := congrArg (fun c : PartrecToTM2.Cfg' => c.stk .main) hdproj
    change List.map id (d.stk (.inl .ticks)) = trList result at h
    simpa only [List.map_id] using h
  apply (Part.mem_map_iff _).mpr
  exact ⟨suffixCfg d, h, hmain⟩


private theorem clockRun_eq_countedRun {n : ℕ} (m : BlankMachine n) (t : ℕ) :
    clockRun m t = countedRun (TM0.step m) (some (TM0.init [])) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [clockRun, countedRun_succ, ih]

open scoped Classical in
/-- One fixed interpreter code suffices for all state bounds. Each
nonuniform stack program uses a corresponding native champion as clock. -/
theorem exists_clocked_stack_decider :
    ∃ c : Turing.ToPartrec.Code, ∀ n,
      ∃ m : BlankMachine n, ∀ M : BlankMachine n,
        let bit := if (TM0.eval M []).Dom then 1 else 0
        trList [bit] ∈ clockedEvaluation m c (trList [Encodable.encode (encodeTable M) + 1]) := by
  classical
  obtain ⟨c, hc⟩ := exists_unary_boundedInterpreter_TM2
  refine ⟨c, fun n => ?_⟩
  obtain ⟨m, hm, ht⟩ := exists_champion n
  refine ⟨m, fun M => ?_⟩
  have hM : haltsBy (encodeTable M) (leastStop m) = true ↔ (TM0.eval M []).Dom := by
    rw [haltsBy_iff, ← clockRun_eq_countedRun, ← StopsWithin, ht]
    exact (halts_iff_champion M).symm
  have hb : (bif haltsBy (encodeTable M) (leastStop m) then 1 else (0 : ℕ)) =
      if (TM0.eval M []).Dom then 1 else 0 := by
    cases h : haltsBy (encodeTable M) (leastStop m) with
    | false => simp [show ¬ (TM0.eval M []).Dom from fun hM' => by
        have := hM.mpr hM'; simp [h] at this]
    | true => simp [hM.mp h]
  apply clockedInterpreter_accepts m (mem_haltingMachines.mp hm) c
  rw [← hb]
  exact hc (encodeTable M) (leastStop m)

end MO338447

end

/- AlphabetCompilerSize.lean -/
section

open Turing

namespace MO338447

private theorem card_writes_le {Γ Λ σ : Type} [Fintype Γ] (q : TM1.Stmt Γ Λ σ) :
    (TM1to1.writes q).card ≤ Fintype.card Γ * statementSize q := by
  classical
  induction q with
  | move d q ih | load d q ih =>
      simp only [TM1to1.writes, statementSize, Nat.mul_add, Nat.mul_one]
      omega
  | write f q ih =>
      simp only [TM1to1.writes, statementSize, Nat.mul_add, Nat.mul_one]
      have hi : (Finset.univ.image fun a : Γ => TM1to1.Λ'.write a q).card ≤ Fintype.card Γ :=
        Finset.card_image_le.trans_eq Finset.card_univ
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hi ih)
  | branch p q r ihq ihr =>
      simp only [TM1to1.writes, statementSize, Nat.mul_add, Nat.mul_one]
      have h := Finset.card_union_le (TM1to1.writes q) (TM1to1.writes r)
      omega
  | goto _ | halt => simp [TM1to1.writes]

theorem alphabetCompiler_card_support_le {Γ Λ σ : Type} [Fintype Γ]
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, statementSize (M q) ≤ b) :
    (TM1to1.trSupp M S).card ≤ S.card * (Fintype.card Γ * b + 1) := by
  classical
  rw [TM1to1.trSupp]
  calc
    _ ≤ ∑ q ∈ S, (insert (TM1to1.Λ'.normal q) (TM1to1.writes (M q))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, (Fintype.card Γ * b + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      refine (Finset.card_insert_le (a := TM1to1.Λ'.normal q)
        (s := TM1to1.writes (M q))).trans ?_
      exact Nat.add_le_add_right ((card_writes_le _).trans (Nat.mul_le_mul_left _ (hb q hq))) _
    _ = _ := by simp

private theorem statementSize_move {Γ Λ σ : Type}
    (n : ℕ) (d : Dir) (q : TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ) :
    statementSize (TM1to1.move n d q) = n + statementSize q := by
  induction n with
  | zero => simp [TM1to1.move]
  | succ n ih =>
      rw [TM1to1.move, Function.iterate_succ_apply', statementSize,
        ← TM1to1.move, ih]
      omega

private theorem statementSize_write {Γ Λ σ : Type}
    (l : List Bool) (q : TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ) :
    statementSize (TM1to1.write l q) = 2*l.length + statementSize q := by
  induction l with
  | nil => simp [TM1to1.write]
  | cons a l ih =>
      simp only [TM1to1.write, statementSize, List.length_cons, ih]
      omega

private def readBound : ℕ → ℕ → ℕ
  | 0, b => b
  | i+1, b => 3 + 2 * readBound i b

private theorem readBound_ge (i b : ℕ) : b ≤ readBound i b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [readBound]; omega

private theorem statementSize_readAux_le {Γ Λ σ : Type} (i b : ℕ)
    (f : List.Vector Bool i → TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ)
    (hf : ∀ v, statementSize (f v) ≤ b) :
    statementSize (TM1to1.readAux i f) ≤ readBound i b := by
  induction i with
  | zero => exact hf _
  | succ i ih =>
      simp only [TM1to1.readAux, statementSize, readBound]
      have ht := ih (fun v => f (true ::ᵥ v)) (fun v => hf _)
      have hf' := ih (fun v => f (false ::ᵥ v)) (fun v => hf _)
      omega

private theorem statementSize_read_le {Γ Λ σ : Type} {n b : ℕ}
    (dec : List.Vector Bool n → Γ) (f : Γ → TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ)
    (hf : ∀ a, statementSize (f a) ≤ b) :
    statementSize (TM1to1.read dec f) ≤ readBound n (n+b) := by
  unfold TM1to1.read
  apply statementSize_readAux_le
  intro v
  rw [statementSize_move]
  exact Nat.add_le_add_left (hf _) _

private def normalBound (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => readBound n (n + (2 + 2 * normalBound n b))

private theorem normalBound_ge (n b : ℕ) : 1 ≤ normalBound n b := by
  cases b with
  | zero => simp [normalBound]
  | succ b =>
      unfold normalBound
      have := readBound_ge n (n + (2 + 2 * normalBound n b))
      omega

private theorem statementSize_trNormal_le {Γ Λ σ : Type} {n : ℕ}
    (dec : List.Vector Bool n → Γ) (b : ℕ) (q : TM1.Stmt Γ Λ σ)
    (hq : statementSize q ≤ b) :
    statementSize (TM1to1.trNormal dec q) ≤ normalBound n b := by
  induction b generalizing q with
  | zero => cases q <;> simp [statementSize] at hq
  | succ b ih =>
      have hge := readBound_ge n (n + (2 + 2 * normalBound n b))
      unfold normalBound
      cases q with
      | move d q =>
          simp only [TM1to1.trNormal, statementSize_move]
          exact (Nat.add_le_add_left (ih q (by simp [statementSize] at hq; omega)) n).trans
            (by omega)
      | write f q =>
          simp only [TM1to1.trNormal]
          apply statementSize_read_le
          intro a
          simp only [statementSize]
          omega
      | load f q =>
          simp only [TM1to1.trNormal]
          apply statementSize_read_le
          intro a
          simp only [statementSize]
          have h := ih q (by simp [statementSize] at hq; omega)
          omega
      | branch p q r =>
          simp only [TM1to1.trNormal]
          apply statementSize_read_le
          intro a
          simp only [statementSize]
          simp only [statementSize] at hq
          have hq' := ih q (by omega)
          have hr' := ih r (by omega)
          omega
      | goto f =>
          simp only [TM1to1.trNormal]
          apply statementSize_read_le
          intro a
          simp only [statementSize]
          omega
      | halt =>
          simp only [TM1to1.trNormal, statementSize]
          omega

private theorem writes_source_size {Γ Λ σ : Type} [Fintype Γ]
    (q : TM1.Stmt Γ Λ σ) (l : TM1to1.Λ' Γ Λ σ) (hl : l ∈ TM1to1.writes q) :
    ∃ a s, l = .write a s ∧ statementSize s ≤ statementSize q := by
  classical
  induction q with
  | move d q ih | load d q ih =>
      obtain ⟨a, s, hs, hle⟩ := ih hl
      exact ⟨a, s, hs, hle.trans (by simp [statementSize])⟩
  | write f q ih =>
      simp only [TM1to1.writes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hl
      rcases hl with ⟨a, rfl⟩ | h
      · exact ⟨a, q, rfl, by simp [statementSize]⟩
      · obtain ⟨a, s, hs, hle⟩ := ih h
        exact ⟨a, s, hs, hle.trans (by simp [statementSize])⟩
  | branch p q r ihq ihr =>
      simp only [TM1to1.writes, Finset.mem_union] at hl
      rcases hl with h | h
      · obtain ⟨a, s, hs, hle⟩ := ihq h
        exact ⟨a, s, hs, hle.trans (by simp only [statementSize]; omega)⟩
      · obtain ⟨a, s, hs, hle⟩ := ihr h
        exact ⟨a, s, hs, hle.trans (by simp only [statementSize]; omega)⟩
  | goto f | halt => simp [TM1to1.writes] at hl

/-- Uniform bound from the bit width and the largest source label program. -/
def alphabetStatementBound (n b : ℕ) : ℕ := 3*n + normalBound n b

/-- For fixed symbol width and fixed source statement size, the binary
translation again has uniformly bounded statement size on its finite support. -/
theorem alphabetCompiler_bounded_statement_size {Γ Λ σ : Type} [Fintype Γ]
    {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, statementSize (M q) ≤ b) :
    ∀ l ∈ TM1to1.trSupp M S,
      statementSize (TM1to1.tr enc dec M l) ≤ alphabetStatementBound n b := by
  classical
  unfold alphabetStatementBound
  intro l hl
  obtain ⟨q, hq, hl⟩ := Finset.mem_biUnion.mp hl
  rcases Finset.mem_insert.mp hl with rfl | hw
  · exact (statementSize_trNormal_le dec b (M q) (hb q hq)).trans (by omega)
  · obtain ⟨a, s, rfl, hs⟩ := writes_source_size (M q) l hw
    simp only [TM1to1.tr, statementSize_write, statementSize_move, List.Vector.toList_length]
    have hh := statementSize_trNormal_le dec b s (hs.trans (hb q hq))
    omega

end MO338447

end

/- ComposedCompilerSize.lean -/
section

open Turing

namespace MO338447

/-- A uniform state bound for the composition of the stack compiler, the
fixed-width alphabet encoding, and the terminal TM1-to-TM0 compiler. -/
theorem tm2_binary_tm0_card_support_le
    {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] [Fintype K] [∀ k, Fintype (Γ k)]
    [Inhabited Λ] [Inhabited σ] [Fintype σ] {w : ℕ}
    (enc : TM2to1.Γ' K Γ → List.Vector Bool w)
    (dec : List.Vector Bool w → TM2to1.Γ' K Γ)
    (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hb : ∀ q ∈ S, stackStatementSize (M q) ≤ b) :
    let V := TM1to1.trSupp (TM2to1.tr M) (TM2to1.trSupp M S)
    let P := TM1to1.tr enc dec (TM2to1.tr M)
    (TM1to0.trStmts P V).card ≤
      (S.card * (2*b+1) * (Fintype.card (TM2to1.Γ' K Γ) * (b+10) + 1) *
        alphabetStatementBound w (b+10) + 1) * Fintype.card σ := by
  let N := TM2to1.trSupp M S
  let T := TM2to1.tr M
  let V := TM1to1.trSupp T N
  let B := alphabetStatementBound w (b+10)
  have hsize : ∀ l ∈ N, statementSize (T l) ≤ b+10 := tm2to1_program_size_le M S b hb
  have hcard : V.card ≤ S.card * (2*b+1) *
      (Fintype.card (TM2to1.Γ' K Γ) * (b+10) + 1) :=
    (alphabetCompiler_card_support_le T N (b+10) hsize).trans <|
      Nat.mul_le_mul_right _ (tm2to1_card_support_le M S b hb)
  exact (tm1to0_card_support_le (TM1to1.tr enc dec T) V B
    (alphabetCompiler_bounded_statement_size enc dec T N (b+10) hsize)).trans <|
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right B hcard) 1)

theorem nativeClock_statement_size {Γ Δ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (mark : Δ) (q : Λ) :
    stackStatementSize (nativeClock M mark q) = 14 := rfl

end MO338447

end

/- UpperSupport.lean -/
section

open Turing

namespace MO338447

variable {K J Λ Ξ σ τ : Type} {Γ : K → Type} {Δ : J → Type}

/-- Lifting the stack and register alphabets preserves every syntax node. -/
theorem liftStackStmt_size (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (put : σ → τ → τ) (p : TM2.Stmt Γ Λ σ) :
    stackStatementSize (liftStackStmt i e get put p) = stackStatementSize p := by
  induction p <;> simp_all [liftStackStmt, stackStatementSize]

theorem liftStackStmt_supports (i : K → J) (e : ∀ k, Γ k ≃ Δ (i k))
    (get : τ → σ) (put : σ → τ → τ) (S : Finset Λ) (p : TM2.Stmt Γ Λ σ)
    (hp : TM2.SupportsStmt S p) : TM2.SupportsStmt S (liftStackStmt i e get put p) := by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hp
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | goto _ => exact fun v => hp (get v)
  | halt => exact trivial

theorem prefixStmt_size (start : Ξ) (p : TM2.Stmt Γ Λ σ) :
    stackStatementSize (prefixStmt start p) = stackStatementSize p := by
  induction p <;> simp_all [prefixStmt, stackStatementSize]

theorem suffixStmt_size (p : TM2.Stmt Γ Ξ σ) :
    stackStatementSize (suffixStmt (Λ := Λ) p) = stackStatementSize p := by
  induction p <;> simp_all [suffixStmt, stackStatementSize]

private theorem prefixStmt_supports {start : Ξ} {S : Finset Λ} {U : Finset Ξ}
    (hstart : start ∈ U) (p : TM2.Stmt Γ Λ σ)
    (hp : TM2.SupportsStmt S p) : TM2.SupportsStmt (S.disjSum U) (prefixStmt start p) := by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hp
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | goto _ => exact fun v => Finset.inl_mem_disjSum.mpr (hp v)
  | halt => exact fun _ => Finset.inr_mem_disjSum.mpr hstart

private theorem suffixStmt_supports {S : Finset Λ} {U : Finset Ξ}
    (p : TM2.Stmt Γ Ξ σ) (hp : TM2.SupportsStmt U p) :
    TM2.SupportsStmt (S.disjSum U) (suffixStmt (Λ := Λ) p) := by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hp
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | goto _ => exact fun v => Finset.inr_mem_disjSum.mpr (hp v)
  | halt => exact trivial

/-- A sequential program's support consists of the two disjoint embedded
supports. The handoff is a jump to the initial suffix label. -/
theorem stackSequence_supports (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) (S : Finset Λ) (U : Finset Ξ) (init : Λ)
    (hinit : init ∈ S) (hstart : start ∈ U)
    (hP : ∀ l ∈ S, TM2.SupportsStmt S (P l)) (hQ : ∀ l ∈ U, TM2.SupportsStmt U (Q l)) :
    @TM2.Supports K Γ (Λ ⊕ Ξ) σ ⟨Sum.inl init⟩ (stackSequence start P Q) (S.disjSum U) := by
  refine ⟨Finset.inl_mem_disjSum.mpr hinit, ?_⟩
  rintro (l | l) hl
  · exact prefixStmt_supports hstart (P l) (hP l (Finset.inl_mem_disjSum.mp hl))
  · exact suffixStmt_supports (Q l) (hQ l (Finset.inr_mem_disjSum.mp hl))

theorem stackSequence_program_size_le (start : Ξ) (P : Λ → TM2.Stmt Γ Λ σ)
    (Q : Ξ → TM2.Stmt Γ Ξ σ) (S : Finset Λ) (U : Finset Ξ) (b : ℕ)
    (hP : ∀ l ∈ S, stackStatementSize (P l) ≤ b)
    (hQ : ∀ l ∈ U, stackStatementSize (Q l) ≤ b) :
    ∀ l ∈ S.disjSum U, stackStatementSize (stackSequence start P Q l) ≤ b := by
  rintro (l | l) hl
  · simpa only [stackSequence, prefixStmt_size] using hP l (Finset.inl_mem_disjSum.mp hl)
  · simpa only [stackSequence, suffixStmt_size] using hQ l (Finset.inr_mem_disjSum.mp hl)

end MO338447

end

/- ClockedUpperSupport.lean -/
section

open Turing
open Turing.PartrecToTM2

namespace MO338447

private theorem supportsStmt_univ {K Λ σ : Type} {Γ : K → Type} [Fintype Λ]
    (p : TM2.Stmt Γ Λ σ) : TM2.SupportsStmt Finset.univ p := by
  induction p <;> simp_all [TM2.SupportsStmt]

noncomputable def clockedSupport (n : ℕ) (c : ToPartrec.Code) :
    Finset (Fin (n + 1) ⊕ Λ') :=
  Finset.univ.disjSum (codeSupp c Cont'.halt)

theorem clockedSupport_card (n : ℕ) (c : ToPartrec.Code) :
    (clockedSupport n c).card = n + 1 + (codeSupp c Cont'.halt).card := by
  simp [clockedSupport, Finset.card_disjSum]

noncomputable def clockedInstructionBound (c : ToPartrec.Code) : ℕ :=
  max 14 ((codeSupp c Cont'.halt).sup (fun l => stackStatementSize (PartrecToTM2.tr l)))

theorem clockedInterpreter_supports {n : ℕ} (m : BlankMachine n) (c : ToPartrec.Code) :
    letI := clockedInhabited n
    TM2.Supports (clockedInterpreter m c) (clockedSupport n c) := by
  have checker := PartrecToTM2.tr_supports c Cont'.halt
  exact stackSequence_supports (trNormal c Cont'.halt) (clockPhase m) interpreterPhase
    Finset.univ (codeSupp c Cont'.halt) default (Finset.mem_univ _) checker.1
    (fun l _ => supportsStmt_univ (clockPhase m l))
    (fun l hl => by
      unfold interpreterPhase
      exact liftStackStmt_supports _ _ _ _ _ _ (checker.2 l hl))

theorem clockedInterpreter_program_size_le {n : ℕ} (m : BlankMachine n) (c : ToPartrec.Code) :
    ∀ l ∈ clockedSupport n c, stackStatementSize (clockedInterpreter m c l) ≤
      clockedInstructionBound c := by
  refine stackSequence_program_size_le (trNormal c Cont'.halt) (clockPhase m) interpreterPhase
    Finset.univ (codeSupp c Cont'.halt) (clockedInstructionBound c) ?_ ?_
  · intro l hl
    rw [clockPhase, liftStackStmt_size, nativeClock_statement_size]
    exact le_max_left _ _
  · intro l hl
    unfold interpreterPhase
    erw [liftStackStmt_size]
    exact (Finset.le_sup (f := fun l => stackStatementSize (PartrecToTM2.tr l)) hl).trans
      (le_max_right _ _)

end MO338447

end

/- FiniteStateCompression.lean -/
section

open Turing

namespace MO338447

/-- Renumber a supported TM0 machine using an arbitrarily larger finite state
type, preserving the distinguished initial state and the exact tape output. -/
theorem tm0_embed_finite_support {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (m : TM0.Machine Γ Λ) (S : Finset Λ) (hs : TM0.Supports m (S : Set Λ))
    {n : ℕ} (hcard : S.card ≤ n+1) :
    ∃ M : TM0.Machine Γ (Fin (n+1)), ∀ input : List Γ,
      TM0.eval M input = TM0.eval m input := by
  classical
  let defS : S := ⟨default, hs.1⟩
  let : Inhabited S := ⟨defS⟩
  let initial : Fin (n+1) := default
  let e₀ : S ↪ Fin (n+1) := S.equivFin.toEmbedding.trans
    ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
  let e : S ↪ Fin (n+1) := e₀.trans (Equiv.swap (e₀ defS) initial).toEmbedding
  let g₁ : PointedMap Λ (Fin (n+1)) := ⟨(fun x => if h : x ∈ S then e ⟨x,h⟩ else initial),
    by
      have he : (default : Λ) ∈ S := hs.1
      rw [dif_pos he]
      exact Equiv.swap_apply_left _ _⟩
  let g₂ : Fin (n+1) → Λ := fun x => (Function.invFun e x).val
  have hg : ∀ x ∈ (S : Set Λ), g₂ (g₁ x) = x := by
    intro x hx
    change (Function.invFun e (if h : x ∈ S then e ⟨x,h⟩ else initial)).val = x
    have hmem : x ∈ S := hx
    rw [dif_pos hmem, Function.leftInverse_invFun e.injective]
  let f : PointedMap Γ Γ := ⟨id, rfl⟩
  have hrel := m.map_respects f f g₁ g₂ hs (fun _ => rfl) hg
  have htape (c : TM0.Cfg Γ Λ) : (TM0.Cfg.map f g₁ c).Tape = c.Tape := by
    have hList (L : ListBlank Γ) : L.map f = L := by
      induction L using ListBlank.induction_on with
      | _ l => simp [f]
    rcases c with ⟨q, a, l, r⟩
    simp [TM0.Cfg.map, Tape.map, f, hList]
  refine ⟨m.map f f g₁ g₂, fun input => ?_⟩
  have hmap : TM0.Cfg.map f g₁ (TM0.init input) = TM0.init input := by
    simpa [f] using TM0.map_init f g₁ input
  have hinit : (TM0.init input : TM0.Cfg Γ Λ).q ∈ (S : Set Λ) ∧
      TM0.Cfg.map f g₁ (TM0.init input) = TM0.init input := ⟨hs.1, hmap⟩
  ext L
  simp only [TM0.eval, Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, ⟨_, rfl⟩, hd⟩ := StateTransition.tr_eval_rev hrel hinit hc
    exact ⟨d, hd, by rw [htape]⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, ⟨_, rfl⟩, hd⟩ := StateTransition.tr_eval hrel hinit hc
    exact ⟨TM0.Cfg.map f g₁ c, hd, by rw [htape]⟩

end MO338447

end

/- ClockedCompilerBound.lean -/
section

open Turing
open Turing.PartrecToTM2

namespace MO338447

instance : Fintype ClockStack :=
  ⟨{.left, .right, .ticks, .input}, fun k => by cases k <;> simp⟩

instance : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, fun k => by cases k <;> simp⟩

instance (k : InterpreterStacks) : Fintype (InterpreterSymbols k) := by
  rcases k with a | a
  · cases a <;> infer_instance
  · change Fintype Γ'
    infer_instance


/-- The fixed interpreter's alphabet has one fixed-width binary encoding.
For a native clock with `n+1` labels, the complete binary compiler needs at
most `C*(n+1)+1` states, including an initial state. -/
theorem exists_clocked_binary_compilation (c : ToPartrec.Code) :
    ∃ (w : ℕ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
      (dec : List.Vector Bool w → InterpreterTapeSymbol) (C : ℕ),
      enc default = List.Vector.replicate w false ∧ (∀ a, dec (enc a) = a) ∧
      ∀ (n : ℕ) (m : BlankMachine n),
      letI := clockedInhabited n
      ∃ M : TM0.Machine Bool (Fin (C*(n+1)+1)), ∀ input : List Bool,
        TM0.eval M input =
          TM0.eval (TM1to0.tr (TM1to1.tr enc dec (TM2to1.tr (clockedInterpreter m c)))) input := by
  obtain ⟨w, enc, dec, he, hd⟩ := TM1to1.exists_enc_dec (Γ := InterpreterTapeSymbol)
  let b := clockedInstructionBound c
  let s := (codeSupp c Cont'.halt).card
  let A := Fintype.card InterpreterTapeSymbol
  let R := Fintype.card InterpreterRegisters
  let L := (2*b+1) * (A*(b+10)+1) * alphabetStatementBound w (b+10)
  let C := ((s+1)*L+1)*R
  refine ⟨w, enc, dec, C, he, hd, ?_⟩
  intro n m
  let _ := clockedInhabited n
  let P := clockedInterpreter m c
  let S := clockedSupport n c
  let T := TM2to1.tr P
  let U := TM2to1.trSupp P S
  let Q := TM1to1.tr enc dec T
  let V := TM1to1.trSupp T U
  let W := TM1to0.trStmts Q V
  have hS : TM2.Supports P S := clockedInterpreter_supports m c
  have hW := TM1to0.tr_supports Q
    (TM1to1.tr_supports enc dec T (TM2to1.tr_supports P hS))
  have cardW := tm2_binary_tm0_card_support_le enc dec P S b
    (clockedInterpreter_program_size_le m c)
  have hScard : S.card = n+1+s := clockedSupport_card n c
  have hadd : n+1+s ≤ (n+1)*(s+1) := by
    rw [Nat.mul_succ]
    calc
      n+1+s = s+(n+1) := Nat.add_comm _ _
      _ ≤ (n+1)*s+(n+1) := Nat.add_le_add_right (Nat.le_mul_of_pos_left s (Nat.succ_pos n)) _
  have hcard : W.card ≤ C*(n+1)+1 := by
    calc
      W.card ≤ ((n+1+s)*L+1)*R := by
        simpa only [W, V, U, T, Q, hScard, A, R, L, Nat.mul_assoc] using cardW
      _ ≤ ((n+1)*((s+1)*L)+(n+1))*R := by
        apply Nat.mul_le_mul_right
        apply Nat.add_le_add _ (Nat.succ_pos n)
        exact (Nat.mul_le_mul_right L hadd).trans_eq (Nat.mul_assoc _ _ _)
      _ = C*(n+1) := by simp [C, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ C*(n+1)+1 := Nat.le_succ _
  exact tm0_embed_finite_support (TM1to0.tr Q) W hW hcard

end MO338447

end

/- CompilerSemantics.lean -/
section

open Turing

namespace MO338447

def encodeBlank {Γ : Type} [Inhabited Γ] {w : ℕ} (enc : Γ → List.Vector Bool w)
    (enc0 : enc default = List.Vector.replicate w false) (L : ListBlank Γ) : ListBlank Bool :=
  L.flatMap (fun a => (enc a).toList) ⟨w, by rw [enc0]; rfl⟩

private theorem tm1to1_init_eq {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {w : ℕ} (enc : Γ → List.Vector Bool w) (enc0 : enc default = List.Vector.replicate w false)
    (input : List Γ) :
    TM1to1.trCfg enc enc0 (TM1.init input : TM1.Cfg Γ Λ σ) =
      TM1.init (input.flatMap fun a => (enc a).toList) := by
  simp [TM1to1.trCfg, TM1to1.trTape, TM1to1.trTape', TM1.init, Tape.mk₁, Tape.mk₂,
    ListBlank.flatMap_mk]
  rfl

theorem tm1_binary_evaluates {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {w : ℕ} (enc : Γ → List.Vector Bool w) (dec : List.Vector Bool w → Γ)
    (enc0 : enc default = List.Vector.replicate w false) (encdec : ∀ a, dec (enc a) = a)
    (P : Λ → TM1.Stmt Γ Λ σ) (input : List Γ) {out : ListBlank Γ}
    (hout : out ∈ TM1.eval P input) :
    encodeBlank enc enc0 out ∈ TM1.eval (TM1to1.tr enc dec P)
      (input.flatMap fun a => (enc a).toList) := by
  obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hout
  have hinit := tm1to1_init_eq (Λ := Λ) (σ := σ) enc enc0 input
  have hrel := TM1to1.tr_respects dec P (enc0 := enc0) encdec
  obtain ⟨c, rfl, hc⟩ := StateTransition.tr_eval hrel hinit hb
  apply (Part.mem_map_iff _).mpr
  exact ⟨_, hc, by simp [TM1to1.trCfg, TM1to1.trTape, TM1to1.trTape', encodeBlank]⟩

/-- The composed compiler preserves the tracked output stack, encoded on the
right tape. The other tracks may still contain working data. -/
theorem stack_binary_tm0_evaluates {K : Type} [DecidableEq K]
    {Γ : K → Type} {Λ σ : Type} [Inhabited Λ] [Inhabited σ]
    {w : ℕ} (enc : TM2to1.Γ' K Γ → List.Vector Bool w)
    (dec : List.Vector Bool w → TM2to1.Γ' K Γ)
    (enc0 : enc default = List.Vector.replicate w false) (encdec : ∀ a, dec (enc a) = a)
    (P : Λ → TM2.Stmt Γ Λ σ) (k : K) (input : List (Γ k)) {out : List (Γ k)}
    (hout : out ∈ TM2.eval P k input) :
    ∃ L : ListBlank (∀ j, Option (Γ j)),
      L.map (proj k) = ListBlank.mk (out.map some).reverse ∧
      encodeBlank enc enc0 (TM2to1.addBottom L) ∈
        TM0.eval (TM1to0.tr (TM1to1.tr enc dec (TM2to1.tr P)))
          ((TM2to1.trInit k input).flatMap fun a => (enc a).toList) := by
  have heval : (TM1.eval (TM2to1.tr P) (TM2to1.trInit k input)).Dom :=
    (TM2to1.tr_eval_dom P k input).mpr (Part.dom_iff_mem.mpr ⟨_, hout⟩)
  obtain ⟨tape, htape⟩ := Part.dom_iff_mem.mp heval
  obtain ⟨S, L, rfl, hL, rfl⟩ := TM2to1.tr_eval P k input htape hout
  refine ⟨L, hL k, ?_⟩
  rw [TM1to0.tr_eval]
  exact tm1_binary_evaluates enc dec enc0 encdec (TM2to1.tr P) _ htape

end MO338447

end

/- OutputDecoder.lean -/
section

open Turing

namespace MO338447

private theorem nth_append_getI {α : Type} [Inhabited α]
    (xs : List α) (L : ListBlank α) (j : ℕ) (hj : j < xs.length) :
    (ListBlank.append xs L).nth j = xs.getI j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero => simp [ListBlank.nth_zero, List.getI_eq_getElem?_getD]
      | succ j =>
          rw [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons]
          simpa [List.getI_eq_getElem?_getD] using ih j (by simpa using hj)

private theorem nth_append_skip {α : Type} [Inhabited α]
    (xs : List α) (L : ListBlank α) (j : ℕ) :
    (ListBlank.append xs L).nth (xs.length + j) = L.nth j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, ListBlank.append]
      rw [show xs.length + 1 + j = (xs.length + j) + 1 by omega,
        ListBlank.nth_succ, ListBlank.tail_cons, ih]

private theorem encodeBlank_cons {Γ : Type} [Inhabited Γ] {w : ℕ}
    (enc : Γ → List.Vector Bool w) (enc0 : enc default = List.Vector.replicate w false)
    (a : Γ) (L : ListBlank Γ) :
    encodeBlank enc enc0 (L.cons a) = ListBlank.append (enc a).toList (encodeBlank enc enc0 L) := by
  simp only [encodeBlank, ListBlank.cons_flatMap]

theorem encodedBlock_get {Γ : Type} [Inhabited Γ] {w : ℕ}
    (enc : Γ → List.Vector Bool w) (enc0 : enc default = List.Vector.replicate w false)
    (L : ListBlank Γ) (i : ℕ) (j : Fin w) :
    (encodeBlank enc enc0 L).nth (i*w+j.val) = (enc (L.nth i)).get j := by
  induction i generalizing L with
  | zero =>
      obtain ⟨a, S, rfl⟩ := L.exists_cons
      simp only [encodeBlank_cons, Nat.zero_mul, Nat.zero_add, ListBlank.nth_zero,
        ListBlank.head_cons]
      rw [nth_append_getI (enc a).toList (encodeBlank enc enc0 S) j.val
        (by simpa using j.isLt), List.Vector.get_eq_get_toList]
      rw [List.getI_eq_getElem _ (by simpa using j.isLt)]
      rfl
  | succ i ih =>
      obtain ⟨a, S, rfl⟩ := L.exists_cons
      have hskip := nth_append_skip (enc a).toList (encodeBlank enc enc0 S) (i*w+j.val)
      rw [List.Vector.toList_length] at hskip
      simp only [encodeBlank_cons, ListBlank.nth_succ, ListBlank.tail_cons]
      rw [show (i+1)*w+j.val = w+(i*w+j.val) by rw [Nat.add_mul]; omega, hskip]
      exact ih S


theorem decodeBlock_encoded {Γ : Type} [Inhabited Γ] {w : ℕ}
    (enc : Γ → List.Vector Bool w) (dec : List.Vector Bool w → Γ)
    (enc0 : enc default = List.Vector.replicate w false)
    (encdec : ∀ a, dec (enc a) = a) (L : ListBlank Γ) (i : ℕ) :
    decodeBlock dec (encodeBlank enc enc0 L) i = L.nth i := by
  unfold decodeBlock
  have hi : (List.Vector.ofFn fun j => (encodeBlank enc enc0 L).nth (i*w+j.val)) =
      enc (L.nth i) := List.Vector.ext fun j => by rw [List.Vector.get_ofFn, encodedBlock_get]
  rw [hi, encdec]

theorem stackOutput_bit {K : Type} [DecidableEq K] {Γ : K → Type} {w : ℕ}
    (enc : TM2to1.Γ' K Γ → List.Vector Bool w) (dec : List.Vector Bool w → TM2to1.Γ' K Γ)
    (enc0 : enc default = List.Vector.replicate w false)
    (encdec : ∀ a, dec (enc a) = a) (L : ListBlank (∀ j, Option (Γ j))) (k : K)
    (b : Bool) (a c : Γ k)
    (hL : L.map (proj k) =
        ListBlank.mk ((if b then [a,c] else [c]).map some).reverse) :
    ((decodeBlock dec (encodeBlank enc enc0 (TM2to1.addBottom L)) 1).2 k).isSome = b := by
  rw [decodeBlock_encoded enc dec enc0 encdec, TM2to1.addBottom_nth_snd,
    ← proj_map_nth, hL]
  cases b <;> rfl

end MO338447

end

/- BinaryUpper.lean -/
section

open Turing
open Turing.PartrecToTM2
open MO338447.BoundedInterpreter

namespace MO338447




open scoped Classical in
/-- The exact upper bound, in single-tape binary machines. Both the input
encoding and the bounded-prefix interpretation of the result are uniform in
the state bound, and the number of machine states is linear in the bound. -/
theorem exists_linear_state_binary_decider :
    ∃ (w : ℕ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
      (dec : List.Vector Bool w → InterpreterTapeSymbol) (C : ℕ),
        enc default = List.Vector.replicate w false ∧ (∀ a, dec (enc a) = a) ∧
        ∀ n, ∃ D : TM0.Machine Bool (Fin (C*(n+1)+1)),
          ∀ M : BlankMachine n, ∃ out ∈ TM0.eval D (encodeClockedTable enc M),
            decodeClockedAnswer dec out = decide (TM0.eval M []).Dom := by
  classical
  obtain ⟨c, hc⟩ := exists_clocked_stack_decider
  obtain ⟨w, enc, dec, C, enc0, encdec, hcompress⟩ :=
    exists_clocked_binary_compilation c
  refine ⟨w, enc, dec, C, enc0, encdec, fun n => ?_⟩
  obtain ⟨m, hm⟩ := hc n
  let inst : Inhabited (Fin (n+1) ⊕ Λ') := clockedInhabited n
  let P := clockedInterpreter m c
  obtain ⟨D, hD⟩ := hcompress n m
  refine ⟨D, fun M => ?_⟩
  let token := Encodable.encode (encodeTable M) + 1
  let bit : Bool := decide (TM0.eval M []).Dom
  have hm' : trList [if bit then 1 else 0] ∈ TM2.eval P decisionStack (trList [token]) := by
    unfold P decisionStack
    rw [← clockedEvaluation_eq_tm2 m c (trList [token])]
    simpa only [bit, decide_eq_true_eq, token] using hm M
  obtain ⟨L, hL, hor⟩ :=
    stack_binary_tm0_evaluates enc dec enc0 encdec P decisionStack (trList [token]) hm'
  refine ⟨encodeBlank enc enc0 (TM2to1.addBottom L), ?_, ?_⟩
  · rw [hD]
    exact hor
  · change ((decodeBlock dec (encodeBlank enc enc0 (TM2to1.addBottom L)) 1).2 decisionStack).isSome = bit
    apply stackOutput_bit enc dec enc0 encdec L decisionStack bit Γ'.bit1 Γ'.cons
    refine hL.trans ?_
    cases bit <;> rfl

end MO338447

end

/- TernaryUpper.lean -/
section

open Turing

namespace MO338447

/-- A fixed finite-state binary decider can be used with the same number of
labels when the input model uses a ternary alphabet. -/
private theorem ternaryDecision {Λ : Type} [Inhabited Λ]
    (D : TM0.Machine Bool Λ) (input : List Bool)
    (decode : ListBlank Bool → Bool) (bit : Bool)
    (h : ∃ L ∈ TM0.eval D input, decode L = bit) :
    ∃ L ∈ TM0.eval (binaryToAlphabet D) (input.map binarySymbol),
      decode (L.map readBinarySymbol) = bit := by
  obtain ⟨L, hL, hbit⟩ := h
  refine ⟨L.map binarySymbol, ?_, ?_⟩
  · rw [binaryToAlphabet_eval]
    exact (Part.mem_map_iff _).2 ⟨L, hL, rfl⟩
  · rwa [readBinaryTape_leftInverse]



open scoped Classical in
/-- There is a linear-state decision family in the same three-symbol tape
model as the input machines. Encoding and output decoding use fixed-width
blocks chosen independently of the input state bound. -/
theorem exists_linear_state_ternary_decider :
    ∃ (w : ℕ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
      (dec : List.Vector Bool w → InterpreterTapeSymbol) (C : ℕ),
      enc default = List.Vector.replicate w false ∧ (∀ a, dec (enc a) = a) ∧
      ∀ n, ∃ D : BlankMachine (C * (n + 1)), ∀ M : BlankMachine n,
        ∃ out ∈ TM0.eval D (encodeTernaryTable enc M),
          decodeTernaryAnswer dec out = decide (TM0.eval M []).Dom := by
  classical
  obtain ⟨w, enc, dec, C, he, hd, h⟩ := exists_linear_state_binary_decider
  refine ⟨w, enc, dec, C, he, hd, fun n => ?_⟩
  obtain ⟨D, hD⟩ := h n
  exact ⟨binaryToAlphabet D, fun M =>
    ternaryDecision D (encodeClockedTable enc M) (decodeClockedAnswer dec) _ (hD M)⟩

end MO338447

end

/- NativeDecoder.lean -/
section

open Turing

namespace MO338447

/-- The requested initial word, with trailing blanks included if necessary. -/
def blankPrefix {Γ : Type} [Inhabited Γ] (r : ℕ) (L : ListBlank Γ) : List Γ :=
  List.ofFn fun i : Fin r => L.nth i.val

private theorem blankPrefix_succ {Γ : Type} [Inhabited Γ] (r : ℕ) (L : ListBlank Γ) :
    blankPrefix (r+1) L = L.head :: blankPrefix r L.tail := by
  rw [blankPrefix, List.ofFn_succ]
  simp [blankPrefix, ListBlank.nth_zero, ListBlank.nth_succ]

/-- Read a fixed number of tape cells into the control tree. The number of
statements depends on the read length, not on the called machine. -/
def readNativePrefix {Δ Λ : Type} :
    (r : ℕ) → (List Alphabet → Λ) → ClockStmt Alphabet Δ Λ
  | 0, finish => .goto fun _ => finish []
  | r+1, finish =>
    let next (a : Alphabet) : ClockStmt Alphabet Δ Λ :=
      .pop .right (fun v x => (x.getD 0, v.2))
        (readNativePrefix r (fun xs => finish (a :: xs)))
    .branch (fun v => decide (v.1 = 0)) (next 0)
      (.branch (fun v => decide (v.1 = 1)) (next 1) (next 2))

private theorem headOpt_fin3 (l : List Alphabet) : l.head?.getD 0 = l.headI := by
  cases l <;> rfl

theorem readNativePrefix_step {Δ Λ : Type} (r : ℕ) (finish : List Alphabet → Λ)
    (c : ClockCfg Alphabet Δ Λ) :
    let d := TM2.stepAux (readNativePrefix r finish) c.var c.stk
    d.l = some (finish (blankPrefix r (nativeTape c).right₀)) ∧
      d.stk .input = c.stk .input := by
  induction r generalizing c finish with
  | zero => simp [readNativePrefix, blankPrefix]
  | succ r ih =>
      rcases c with ⟨q, v, S⟩
      let popped : ClockCfg Alphabet Δ Λ :=
        ⟨q, ((S .right).head?.getD 0, v.2), Function.update S .right (S .right).tail⟩
      have htail : (nativeTape popped).right₀ =
          (nativeTape (⟨q,v,S⟩ : ClockCfg Alphabet Δ Λ)).right₀.tail := by
        change (ListBlank.mk (S .right).tail).cons ((S .right).head?.getD 0) =
          ((ListBlank.mk (S .right)).cons v.1).tail
        rw [ListBlank.tail_cons, headOpt_fin3, ← ListBlank.head_mk, ← ListBlank.tail_mk,
          ListBlank.cons_head_tail]
      have hinput : popped.stk .input = S .input := by
        simp [popped, Function.update_of_ne]
      have hx : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by
        have hlt := v.1.isLt
        rcases (by omega : v.1.val = 0 ∨ v.1.val = 1 ∨ v.1.val = 2) with ha | ha | ha
        · exact Or.inl (Fin.ext ha)
        · exact Or.inr (Or.inl (Fin.ext ha))
        · exact Or.inr (Or.inr (Fin.ext ha))
      have r0 := ih (fun xs => finish (0 :: xs)) popped
      have r1 := ih (fun xs => finish (1 :: xs)) popped
      have r2 := ih (fun xs => finish (2 :: xs)) popped
      rw [htail, hinput] at r0 r1 r2
      simp only [blankPrefix_succ, nativeTape, Tape.right₀, ListBlank.head_cons]
      rcases hx with h | h | h
      · simpa [readNativePrefix, h, popped, nativeTape, Tape.right₀] using r0
      · simpa [readNativePrefix, h, popped, nativeTape, Tape.right₀] using r1
      · simpa [readNativePrefix, h, popped, nativeTape, Tape.right₀] using r2

/-- The ternary decoding rule uses only the first two fixed-width blocks. -/
theorem decodeTernaryAnswer_prefix {w : ℕ}
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (L : ListBlank Alphabet) :
    decodeTernaryAnswer dec (ListBlank.mk (blankPrefix (2*w) L)) =
      decodeTernaryAnswer dec L := by
  unfold decodeTernaryAnswer decodeClockedAnswer decodeBlock
  have h : (List.Vector.ofFn fun j : Fin w =>
      ((ListBlank.mk (blankPrefix (2*w) L)).map readBinarySymbol).nth (1*w+j.val)) =
      (List.Vector.ofFn fun j : Fin w => (L.map readBinarySymbol).nth (1*w+j.val)) := by
    apply List.Vector.ext
    intro j
    simp only [List.Vector.get_ofFn, ListBlank.nth_map, Nat.one_mul, blankPrefix,
      ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getElem?_ofFn]
    have hj : w + j.val < 2*w := by omega
    rw [dif_pos hj, Option.getD_some]
  rw [h]

/-- Decode a completed native call and keep the outer interpreter state
stored on the independent input stack. -/
theorem readNativeAnswer_step {Δ Λ : Type} {w : ℕ}
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (yes no : Λ)
    (c : ClockCfg Alphabet Δ Λ) :
    let d := TM2.stepAux (readNativePrefix (2*w) (fun xs =>
      if decodeTernaryAnswer dec (ListBlank.mk xs) then yes else no)) c.var c.stk
    d.l = some (if decodeTernaryAnswer dec (nativeTape c).right₀ then yes else no) ∧
      d.stk .input = c.stk .input := by
  simpa only [decodeTernaryAnswer_prefix] using
    (readNativePrefix_step (2*w) (fun xs =>
      if decodeTernaryAnswer dec (ListBlank.mk xs) then yes else no) c)

end MO338447

end

/- OracleSubroutine.lean -/
section

open Turing

namespace MO338447

abbrev OracleLabels (Λ : Type) := (Unit ⊕ Λ) ⊕ (Unit ⊕ Bool)

def oracleBoot {Δ : Type} (_ : Unit) : ClockStmt Alphabet Δ Unit :=
  .pop .right (fun _ a => (a.getD 0, 0)) .halt

def oracleFinish {Δ : Type} {w : ℕ} (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    Unit ⊕ Bool → ClockStmt Alphabet Δ (Unit ⊕ Bool)
  | .inl _ => readNativePrefix (2*w) (fun xs => .inr (decodeTernaryAnswer dec (ListBlank.mk xs)))
  | .inr b => .load (fun v => (v.1, if b then 1 else 0)) .halt

/-- A single supplied oracle call. The labels outside the oracle itself
are fixed, and the stored outer-program data are left on the input stack. -/
def oracleSubroutine {Λ Δ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (mark : Δ) (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    OracleLabels Λ → ClockStmt Alphabet Δ (OracleLabels Λ) :=
  stackSequence (.inl ()) (stackSequence default oracleBoot (nativeClock D mark)) (oracleFinish dec)

def oracleStacks {Δ : Type} (input : List Alphabet) (data : List Δ) :
    (k : ClockStack) → List (ClockSymbols Alphabet Δ k)
  | .left => []
  | .right => input
  | .ticks => []
  | .input => data

private theorem oracleBoot_evaluates {Δ : Type} (input : List Alphabet) (data : List Δ)
    (before : Alphabet × Alphabet) :
    (⟨none, (input.headI,0), Function.update (oracleStacks input data) .right input.tail⟩ :
      ClockCfg Alphabet Δ Unit) ∈ StateTransition.eval (TM2.step oracleBoot)
        ⟨some (), before, oracleStacks input data⟩ := by
  apply StateTransition.mem_eval.mpr
  refine ⟨Relation.ReflTransGen.single ?_, rfl⟩
  have h : input.head?.getD (0 : Alphabet) = input.headI :=
    by cases input <;> rfl
  simp [oracleBoot, oracleStacks, h]

private theorem oracleFinish_evaluates {Δ : Type} {w : ℕ}
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (v : Alphabet × Alphabet)
    (S : (k : ClockStack) → List (ClockSymbols Alphabet Δ k)) :
    ∃ d ∈ StateTransition.eval (TM2.step (oracleFinish dec)) ⟨some (.inl ()),v,S⟩,
      d.var.2 = (if decodeTernaryAnswer dec (nativeTape (⟨some (.inl ()),v,S⟩ :
        ClockCfg Alphabet Δ (Unit ⊕ Bool))).right₀ then 1 else 0) ∧
      d.stk .input = S .input := by
  let c : ClockCfg Alphabet Δ (Unit ⊕ Bool) := ⟨some (.inl ()),v,S⟩
  let after := TM2.stepAux (oracleFinish dec (.inl ())) v S
  let b := decodeTernaryAnswer dec (nativeTape c).right₀
  have hread := readNativePrefix_step (2*w)
    (fun xs => (Sum.inr (decodeTernaryAnswer dec (ListBlank.mk xs)) : Unit ⊕ Bool)) c
  have hl : after.l = some (.inr b) := by
    simpa only [after, oracleFinish, c, b, decodeTernaryAnswer_prefix] using hread.1
  have hs : after.stk .input = S .input := hread.2
  let d : ClockCfg Alphabet Δ (Unit ⊕ Bool) := ⟨none,(after.var.1, if b then 1 else 0),after.stk⟩
  have hlast : d ∈ TM2.step (oracleFinish dec) after := by
    rcases after with ⟨q,u,T⟩
    have hq : q = some (.inr b) := hl
    subst q
    rfl
  refine ⟨d, StateTransition.mem_eval.mpr ⟨?_, rfl⟩, rfl, hs⟩
  have hfirst : StateTransition.Reaches (TM2.step (oracleFinish dec)) c after :=
    Relation.ReflTransGen.single (show after ∈ TM2.step (oracleFinish dec) c from rfl)
  exact hfirst.tail hlast

/-- The subroutine runs the supplied machine on the query word, returns its
fixed-width encoded decision as a symbol, and preserves the outer data. -/
theorem oracleSubroutine_evaluates {Λ Δ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (mark : Δ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (input : List Alphabet) (data : List Δ) (before : Alphabet × Alphabet) {out : ListBlank Alphabet}
    (hout : out ∈ TM0.eval D input) :
    ∃ c ∈ StateTransition.eval (TM2.step (oracleSubroutine D mark dec))
        ⟨some (.inl (.inl ())), before, oracleStacks input data⟩,
      c.var.2 = (if decodeTernaryAnswer dec out then 1 else 0) ∧ c.stk .input = data := by
  let S := Function.update (oracleStacks input data) .right input.tail
  let a : ClockCfg Alphabet Δ Λ := ⟨some default, (input.headI,0), S⟩
  have ha : nativeView a = some (TM0.init input) := by
    simp only [a, nativeView, Option.map_some, Option.some.injEq, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    simp [S, oracleStacks, Function.update_of_ne]
  obtain ⟨b, hb, hbout, hbdata⟩ := nativeCall_evaluates D mark input a ha hout
  have horacle := stackSequence_evaluates default oracleBoot (nativeClock D mark)
    (oracleBoot_evaluates input data before) hb
  obtain ⟨r, hr, hbit, hdata⟩ := oracleFinish_evaluates dec b.var b.stk
  have hcombined := stackSequence_evaluates (.inl ()) (stackSequence default oracleBoot (nativeClock D mark))
    (oracleFinish dec) horacle hr
  refine ⟨suffixCfg r, hcombined, ?_, ?_⟩
  · change r.var.2 = (if decodeTernaryAnswer dec (nativeTape b).right₀ then 1 else 0) at hbit
    rw [hbout] at hbit
    exact hbit
  · exact hdata.trans (hbdata.trans (by simp [a, S, oracleStacks, Function.update_of_ne]))

end MO338447

end

/- RegisterLift.lean -/
section

open Turing

namespace MO338447

variable {K Λ σ τ : Type} {Γ : K → Type}

/-- Run a stack statement using only one part of its extended registers. -/
def liftRegisters (get : τ → σ) (put : σ → τ → τ)
    (p : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ τ :=
  liftStackStmt id (fun _ => Equiv.refl _) get put p

theorem liftRegisters_size (get : τ → σ) (put : σ → τ → τ) (p : TM2.Stmt Γ Λ σ) :
    stackStatementSize (liftRegisters get put p) = stackStatementSize p :=
  liftStackStmt_size id (fun _ => Equiv.refl _) get put p

theorem liftRegisters_supportsStmt (get : τ → σ) (put : σ → τ → τ)
    (S : Finset Λ) (p : TM2.Stmt Γ Λ σ) (hp : TM2.SupportsStmt S p) :
    TM2.SupportsStmt S (liftRegisters get put p) :=
  liftStackStmt_supports id (fun _ => Equiv.refl _) get put S p hp

private theorem projectStacks_identity (S : ∀ k, List (Γ k)) :
    projectStacks id (fun _ => Equiv.refl _) S = S := by
  funext k
  change List.map id (S k) = S k
  exact List.map_id _

variable [DecidableEq K]

/-- The register lift preserves the stack result and changes only the
component selected by the getter and setter. -/
theorem liftRegisters_evaluates (get : τ → σ) (put : σ → τ → τ) {α : Type}
    (rest : τ → α) (hget : ∀ w v, get (put w v) = w)
    (hrest : ∀ w v, rest (put w v) = rest v)
    (hinj : Function.Injective fun v => (get v, rest v))
    (P : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (v : τ) (hv : get v = a.var) (hb : b ∈ StateTransition.eval (TM2.step P) a) :
    (⟨b.l, put b.var v, b.stk⟩ : TM2.Cfg Γ Λ τ) ∈
      StateTransition.eval (TM2.step fun q => liftRegisters get put (P q)) ⟨a.l,v,a.stk⟩ := by
  let start : TM2.Cfg Γ Λ τ := ⟨a.l,v,a.stk⟩
  have hstart : projectStackCfg id (fun _ => Equiv.refl _) get start = a := by
    cases a
    simp [start, projectStackCfg, projectStacks_identity, hv]
  obtain ⟨out, ⟨hproj, hkeep, -⟩, hout⟩ :=
    StateTransition.tr_eval (liftStack_respects id Function.injective_id
      (fun _ => Equiv.refl _) get put hget rest hrest P start)
      ⟨hstart, rfl, fun _ _ => rfl⟩ hb
  have hlabel : out.l = b.l := congrArg TM2.Cfg.l hproj
  have hvar : get out.var = b.var := congrArg TM2.Cfg.var hproj
  have hstk : out.stk = b.stk := by
    have hh := congrArg TM2.Cfg.stk hproj
    simpa [projectStackCfg, projectStacks_identity] using hh
  have hvar' : out.var = put b.var v := by
    apply hinj
    simp [hget, hrest, hvar, hkeep, start]
  have hout' : out = (⟨b.l,put b.var v,b.stk⟩ : TM2.Cfg Γ Λ τ) := by
    rcases out with ⟨l,u,S⟩
    simp only [TM2.Cfg.mk.injEq]
    exact ⟨hlabel,hvar',hstk⟩
  exact hout' ▸ hout

end MO338447

end

/- QueryWork.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

abbrev WorkRegisters := (Alphabet × Alphabet) × (Option Γ' × Bool)
abbrev WorkCfg (Λ : Type) := TM2.Cfg QuerySymbols Λ WorkRegisters
abbrev WorkStmt (Λ : Type) := TM2.Stmt QuerySymbols Λ WorkRegisters
abbrev QueryWorkLabels (Λ : Type) := ((QueryResetLabel ⊕ QueryLabel) ⊕ OracleLabels Λ) ⊕ Unit

def queryWorkStart {Λ : Type} : QueryWorkLabels Λ :=
  .inl (.inl (.inl .left))

def liftWorkParser {Λ : Type} (p : TM2.Stmt QuerySymbols Λ (Option Γ')) : WorkStmt Λ :=
  liftRegisters (fun v => v.2.1) (fun a v => (v.1,a,v.2.2)) p

def liftWorkOracle {Λ : Type} (p : ClockStmt Alphabet Γ' Λ) : WorkStmt Λ :=
  liftRegisters Prod.fst (fun a v => (a,v.2)) p

private theorem liftWorkParser_evaluates {Λ : Type} (P : Λ → TM2.Stmt QuerySymbols Λ (Option Γ'))
    {a b : TM2.Cfg QuerySymbols Λ (Option Γ')}
    (v : WorkRegisters) (hv : v.2.1 = a.var) (hb : b ∈ StateTransition.eval (TM2.step P) a) :
    (⟨b.l,(v.1, b.var,v.2.2),b.stk⟩ : WorkCfg Λ) ∈
      StateTransition.eval (TM2.step fun q => liftWorkParser (P q)) ⟨a.l,v,a.stk⟩ := by
  refine liftRegisters_evaluates (fun (v : WorkRegisters) => v.2.1)
    (fun a v => (v.1,a,v.2.2)) (fun (v : WorkRegisters) => (v.1,v.2.2))
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ P v hv hb
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.2.1,h.1,h.2.2⟩

private theorem liftWorkOracle_evaluates {Λ : Type} (P : Λ → ClockStmt Alphabet Γ' Λ)
    {a b : ClockCfg Alphabet Γ' Λ}
    (v : WorkRegisters) (hv : v.1 = a.var) (hb : b ∈ StateTransition.eval (TM2.step P) a) :
    (⟨b.l,(b.var,v.2),b.stk⟩ : WorkCfg Λ) ∈
      StateTransition.eval (TM2.step fun q => liftWorkOracle (P q)) ⟨a.l,v,a.stk⟩ :=
  liftRegisters_evaluates (Prod.fst : WorkRegisters → Alphabet × Alphabet)
    (fun a v => (a,v.2)) Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) P v hv hb

def writeOracleAnswer (_ : Unit) : WorkStmt Unit :=
  .load (fun v => (v.1, none, false)) <|
    .push .input (fun _ => Γ'.cons) <|
      .branch (fun v => decide (v.1.2 = 1)) (.push .input (fun _ => Γ'.bit1) .halt) .halt

private theorem writeOracleAnswer_evaluates (b : Bool) (v : WorkRegisters)
    (S : (k : ClockStack) → List (QuerySymbols k)) (hv : v.1.2 = if b then 1 else 0) :
    ∃ d ∈ StateTransition.eval (TM2.step writeOracleAnswer) ⟨some (),v,S⟩,
      d.var.2.1 = none ∧ d.var.2.2 = false ∧ d.stk .input = trList [b.toNat] ++ S .input := by
  let input := trList [b.toNat] ++ S .input
  refine ⟨⟨none,(v.1,none,false), Function.update S .input input⟩, ?_, rfl, rfl, by simp [input]⟩
  apply StateTransition.mem_eval.mpr
  refine ⟨Relation.ReflTransGen.single ?_, rfl⟩
  cases b with
  | false => simp_all [writeOracleAnswer, input]
  | true => (simp_all [writeOracleAnswer, input, Function.update_idem]; rfl)

/-- Query cycle: reset the work stacks, prepare one query, invoke the native
decider, and prepend its decision to the saved controller state. -/
def queryWork {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    QueryWorkLabels Λ → WorkStmt (QueryWorkLabels Λ) :=
  stackSequence () (
    stackSequence (.inl (.inl ())) (
      stackSequence .next
        (fun q => liftWorkParser (queryReset q)) (fun q => liftWorkParser (queryTransfer q)))
      (fun q => liftWorkOracle (oracleSubroutine D Γ'.cons dec q)))
    writeOracleAnswer

set_option maxHeartbeats 700000 in
theorem queryWork_evaluates {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (word : List Alphabet) (token : ℕ) (out : ListBlank Alphabet)
    (hout : out ∈ TM0.eval D word) (v : WorkRegisters)
    (S : (k : ClockStack) → List (QuerySymbols k))
    (hS : S .input = trList (word.reverse.map Fin.val ++ [3,token])) :
    ∃ d ∈ StateTransition.eval (TM2.step (queryWork D dec)) ⟨some queryWorkStart,v,S⟩,
      d.var.2.1 = none ∧ d.var.2.2 = false ∧ d.stk .input = trList [(decodeTernaryAnswer dec out).toNat,token] := by
  let P : QueryResetLabel → WorkStmt QueryResetLabel := fun q => liftWorkParser (queryReset q)
  let Q : QueryLabel → WorkStmt QueryLabel := fun q => liftWorkParser (queryTransfer q)
  let O : OracleLabels Λ → WorkStmt (OracleLabels Λ) :=
    fun q => liftWorkOracle (oracleSubroutine D Γ'.cons dec q)
  let boot : OracleLabels Λ := .inl (.inl ())
  have hreset := liftWorkParser_evaluates queryReset v rfl (queryReset_evaluates v.2.1 S)
  have htransfer' := queryTransfer_evaluates word [token] [] [] [] (none : Option Γ')
  simp only [List.append_nil] at htransfer'
  have htransfer := liftWorkParser_evaluates queryTransfer (v.1,none,v.2.2) rfl htransfer'
  let R : (k : ClockStack) → List (QuerySymbols k) := fun k =>
    match k with
    | .left | .right | .ticks => []
    | .input => S .input
  have hresetFrame : R = queryFrame [] [] [] (trList (word.reverse.map Fin.val ++ [3,token])) := by
    funext k
    cases k <;> simp [R, queryFrame, hS]
  change (⟨none,(v.1,none,v.2.2),R⟩ : WorkCfg QueryResetLabel) ∈
    StateTransition.eval (TM2.step P) ⟨some .left,v,S⟩ at hreset
  rw [hresetFrame] at hreset
  have hjoin := stackSequence_evaluates .next P Q hreset htransfer
  obtain ⟨oracle, horacle, hbit, hpres⟩ :=
    oracleSubroutine_evaluates D Γ'.cons dec word (trList [token]) v.1 hout
  have horacle' := liftWorkOracle_evaluates (oracleSubroutine D Γ'.cons dec)
    (v.1,some Γ'.cons,v.2.2) rfl horacle
  have hOracleFrame : oracleStacks word (trList [token]) =
        queryFrame [] word [] (trList [token]) := by
    funext k
    cases k <;> rfl
  change (⟨oracle.l,(oracle.var,some Γ'.cons,v.2.2),oracle.stk⟩ : WorkCfg (OracleLabels Λ)) ∈
    StateTransition.eval (TM2.step O) ⟨some boot,(v.1,some Γ'.cons,v.2.2),oracleStacks word (trList [token])⟩ at horacle'
  rw [hOracleFrame] at horacle'
  have hjoin' := stackSequence_evaluates boot (stackSequence .next P Q) O hjoin horacle'
  obtain ⟨answer, hanswer, hnone, hfalse, hword⟩ := writeOracleAnswer_evaluates
    (decodeTernaryAnswer dec out) (oracle.var,some Γ'.cons,v.2.2) oracle.stk hbit
  have hcomplete := stackSequence_evaluates () (stackSequence boot (stackSequence .next P Q) O)
    writeOracleAnswer hjoin' hanswer
  refine ⟨suffixCfg answer, hcomplete, hnone, hfalse, ?_⟩
  rw [show (suffixCfg answer).stk .input = answer.stk .input from rfl, hword, hpres]
  cases (decodeTernaryAnswer dec out) <;> rfl

end MO338447

end

/- QueryRoute.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

abbrev QueryRouteLabels (Λ : Type) := Unit ⊕ QueryWorkLabels Λ

/-- The first natural code is zero for a query and one for termination.
On termination the rest of the input stack is the completed unary output. -/
def queryRoute {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    QueryRouteLabels Λ → WorkStmt (QueryRouteLabels Λ)
  | .inl _ =>
      .pop .input (fun v a => (v.1,a,v.2.2)) <|
        .branch (fun v => decide (v.2.1 = some Γ'.cons))
          (.goto fun _ => .inr queryWorkStart)
          (.pop .input (fun v a => (v.1,a,v.2.2)) <|
            .load (fun v => (v.1,v.2.1,true)) .halt)
  | .inr q => suffixStmt (queryWork D dec q)

theorem queryRoute_query {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (word : List Alphabet) (token : ℕ) (out : ListBlank Alphabet)
    (hout : out ∈ TM0.eval D word) (v : WorkRegisters)
    (S : (k : ClockStack) → List (QuerySymbols k))
    (hS : S .input = trList (0 :: word.reverse.map Fin.val ++ [3,token])) :
    ∃ d ∈ StateTransition.eval (TM2.step (queryRoute D dec)) ⟨some (.inl ()),v,S⟩,
      d.var.2.1 = none ∧ d.var.2.2 = false ∧ d.stk .input = trList [(decodeTernaryAnswer dec out).toNat,token] := by
  let v' : WorkRegisters := (v.1,some Γ'.cons,v.2.2)
  let S' := Function.update S .input (trList (word.reverse.map Fin.val ++ [3,token]))
  have hfirst : suffixCfg (Λ := Unit) (⟨some queryWorkStart,v',S'⟩ : WorkCfg (QueryWorkLabels Λ)) ∈
      TM2.step (queryRoute D dec) ⟨some (.inl ()),v,S⟩ := by
    simp [suffixCfg, queryRoute, hS, v', S']
  obtain ⟨d, hd, hnone, hflag, hdata⟩ := queryWork_evaluates D dec word token out hout v' S' (by simp [S'])
  have hfinal := suffix_phase_evaluates (queryRoute D dec) (queryWork D dec) (fun _ => rfl) hd
  obtain ⟨hpath, hstop⟩ := StateTransition.mem_eval.mp hfinal
  have hstart : StateTransition.Reaches (TM2.step (queryRoute D dec))
      ⟨some (.inl ()),v,S⟩ (suffixCfg (Λ := Unit) ⟨some queryWorkStart,v',S'⟩) :=
    Relation.ReflTransGen.single hfirst
  exact ⟨suffixCfg d, StateTransition.mem_eval.mpr ⟨hstart.trans hpath,hstop⟩,hnone,hflag,hdata⟩

theorem queryRoute_finish {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (output : List ℕ) (v : WorkRegisters) (S : (k : ClockStack) → List (QuerySymbols k))
    (hS : S .input = trList (1 :: output)) :
    ∃ d ∈ StateTransition.eval (TM2.step (queryRoute D dec)) ⟨some (.inl ()),v,S⟩,
      d.var.2.2 = true ∧ d.stk .input = trList output := by
  let d : WorkCfg (QueryRouteLabels Λ) :=
    ⟨none,(v.1,some Γ'.cons,true), Function.update S .input (trList output)⟩
  refine ⟨d,StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.single ?_,rfl⟩,rfl,by simp [d]⟩
  have h1 : trNat 1 = [Γ'.bit1] := rfl
  simp [queryRoute, hS, h1, d, Function.update_idem]

end MO338447

end

/- StackRepeat.lean -/
section

open Turing

namespace MO338447

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

/-- Replace a block's terminal instruction by a jump back to its entry
unless the final register marks the whole computation as finished. -/
def stackRepeat (entry : Λ) (finished : σ → Bool) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push k f p => .push k f (stackRepeat entry finished p)
  | .peek k f p => .peek k f (stackRepeat entry finished p)
  | .pop k f p => .pop k f (stackRepeat entry finished p)
  | .load f p => .load f (stackRepeat entry finished p)
  | .branch f p q => .branch f (stackRepeat entry finished p) (stackRepeat entry finished q)
  | .goto f => .goto f
  | .halt => .branch finished .halt (.goto fun _ => entry)

private def repeatedCfg (entry : Λ) (finished : σ → Bool) (c : TM2.Cfg Γ Λ σ) :
    TM2.Cfg Γ Λ σ :=
  ⟨match c.l with
    | some q => some q
    | none => if finished c.var then none else some entry,
    c.var, c.stk⟩

private theorem stackRepeat_stepAux (entry : Λ) (finished : σ → Bool)
    (p : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (stackRepeat entry finished p) v S =
      repeatedCfg entry finished (TM2.stepAux p v S) := by
  induction p generalizing v S with
  | push k f p ih | peek k f p ih | pop k f p ih | load f p ih =>
      simp [stackRepeat, ih]
  | branch f p q ihp ihq =>
      cases h : f v <;> simp [stackRepeat, h, ihp, ihq]
  | goto f => rfl
  | halt => cases h : finished v <;> simp [stackRepeat, repeatedCfg, h]

private theorem stackRepeat_step (entry : Λ) (finished : σ → Bool)
    (M : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : b ∈ TM2.step M a) :
    repeatedCfg entry finished b ∈
      TM2.step (fun q => stackRepeat entry finished (M q)) (repeatedCfg entry finished a) := by
  rcases a with ⟨_ | q, v, S⟩
  · simp at h
  · simp only [TM2.step, Option.mem_def, Option.some.injEq] at h
    subst b
    simp [repeatedCfg, stackRepeat_stepAux]

private theorem stackRepeat_block (entry : Λ) (finished : σ → Bool)
    (M : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : b ∈ StateTransition.eval (TM2.step M) a) (hstart : a.l.isSome = true) :
    StateTransition.Reaches (TM2.step fun q => stackRepeat entry finished (M q)) a
      ⟨if finished b.var then none else some entry, b.var, b.stk⟩ := by
  obtain ⟨hr, ht⟩ := StateTransition.mem_eval.mp h
  have ha : repeatedCfg entry finished a = a := by
    rcases a with ⟨_ | q, v, S⟩
    · cases hstart
    · rfl
  have hb : b.l = none := by
    rcases b with ⟨_ | q, v, S⟩
    · rfl
    · simp at ht
  have hlift : StateTransition.Reaches (TM2.step fun q => stackRepeat entry finished (M q))
      (repeatedCfg entry finished a) (repeatedCfg entry finished b) := by
    clear h ht hb hstart ha
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (stackRepeat_step entry finished M hs)
  rw [ha] at hlift
  simpa only [repeatedCfg, hb] using hlift

theorem stackRepeat_restart (entry : Λ) (finished : σ → Bool)
    (M : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : b ∈ StateTransition.eval (TM2.step M) a) (hstart : a.l.isSome = true)
    (hmore : finished b.var = false) :
    StateTransition.Reaches (TM2.step fun q => stackRepeat entry finished (M q))
      a ⟨some entry,b.var,b.stk⟩ := by
  simpa [hmore] using stackRepeat_block entry finished M h hstart

theorem stackRepeat_stop (entry : Λ) (finished : σ → Bool)
    (M : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : b ∈ StateTransition.eval (TM2.step M) a) (hstart : a.l.isSome = true)
    (hdone : finished b.var = true) :
    b ∈ StateTransition.eval (TM2.step fun q => stackRepeat entry finished (M q)) a := by
  have hPath := stackRepeat_block entry finished M h hstart
  have ht := (StateTransition.mem_eval.mp h).2
  rcases b with ⟨_ | q,v,S⟩
  · exact StateTransition.mem_eval.mpr ⟨by simpa [hdone] using hPath, rfl⟩
  · simp at ht

omit [DecidableEq K] in
theorem stackRepeat_size (entry : Λ) (finished : σ → Bool) (p : TM2.Stmt Γ Λ σ) :
    stackStatementSize (stackRepeat entry finished p) ≤ 3 * stackStatementSize p := by
  induction p <;> simp only [stackRepeat, stackStatementSize] at * <;> omega

omit [DecidableEq K] in
theorem stackRepeat_supportsStmt (entry : Λ) (finished : σ → Bool) (S : Finset Λ)
    (hs : entry ∈ S) (p : TM2.Stmt Γ Λ σ) (hp : TM2.SupportsStmt S p) :
    TM2.SupportsStmt S (stackRepeat entry finished p) := by
  induction p <;> simp_all [stackRepeat, TM2.SupportsStmt]

end MO338447

end

/- LowerListCode.lean -/
section

open Turing.ToPartrec

namespace MO338447.LowerListCode

theorem exists_scalarCode (f : ℕ →. ℕ) (hf : Partrec f) :
    ∃ c : Code, ∀ x, c.eval [x] = (f x).map (fun y => [y]) := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.of_part
    (hf.comp (Primrec.vector_head : Primrec (@List.Vector.head ℕ 0)).to_comp))
  exact ⟨c, fun x => hc (⟨[x], rfl⟩ : List.Vector ℕ 1)⟩

theorem codeCompSome {f g : Code} {x y : List ℕ} (h : g.eval x = Part.some y) :
    (Code.comp f g).eval x = f.eval y := by
  rw [Code.comp_eval]
  change (g.eval x).bind (fun z => f.eval z) = _
  rw [h, Part.bind_some]

theorem codeConsSome {f g : Code} {x ys zs : List ℕ}
    (hf : f.eval x = Part.some ys) (hg : g.eval x = Part.some zs) :
    (Code.cons f g).eval x = Part.some (ys.headI :: zs) := by
  rw [Code.cons_eval]
  change (f.eval x).bind (fun v => (g.eval x).bind (fun w => Part.some (v.headI :: w))) = _
  rw [hf, hg, Part.bind_some, Part.bind_some]

private def unpack (x : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) x).getD []

private theorem primrec_unpack : Primrec unpack :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private def listFlag (x : ℕ) : ℕ :=
  if (unpack x).length = 0 then 0 else 1

private theorem primrec_listFlag : Primrec listFlag :=
  Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp primrec_unpack) (Primrec.const 0))
    (Primrec.const 0) (Primrec.const 1)

private def listNext (x : ℕ) : ℕ :=
  Encodable.encode (unpack x).tail

private theorem primrec_listNext : Primrec listNext :=
  Primrec.encode.comp (Primrec.list_tail.comp primrec_unpack)

private def listValue (x : ℕ) : ℕ :=
  (unpack x).headI

private theorem primrec_listValue : Primrec listValue :=
  Primrec.list_headI.comp primrec_unpack

private def stepCode (flag next value : Code) : Code :=
  .cons (.comp flag .head) (.cons (.comp next .head) (.cons (.comp value .head) .tail))

private theorem eval_stepCode (flag next value : Code)
    (hf : ∀ x, flag.eval [x] = Part.some [listFlag x])
    (hn : ∀ x, next.eval [x] = Part.some [listNext x])
    (hv : ∀ x, value.eval [x] = Part.some [listValue x])
    (s acc : List ℕ) :
    (stepCode flag next value).eval (Encodable.encode s :: acc) =
      Part.some (listFlag (Encodable.encode s) :: Encodable.encode s.tail :: s.headI :: acc) := by
  let x := Encodable.encode s
  have hhead : Code.head.eval (x :: acc) = Part.some [x] := by simp [Part.pure_eq_some]
  have htail : Code.tail.eval (x :: acc) = Part.some acc := by simp [Part.pure_eq_some]
  have h1 := (codeCompSome (f := flag) hhead).trans (hf x)
  have h2 := (codeCompSome (f := next) hhead).trans (hn x)
  have h3 := (codeCompSome (f := value) hhead).trans (hv x)
  have hu : unpack x = s := by simp [x, unpack]
  unfold stepCode
  simpa [listNext, listValue, hu, x] using codeConsSome h1 (codeConsSome h2 (codeConsSome h3 htail))

private theorem eval_listLoop (body : Code)
    (h : ∀ s acc : List ℕ, body.eval (Encodable.encode s :: acc) =
      Part.some ((if s.length = 0 then 0 else 1) :: Encodable.encode s.tail :: s.headI :: acc))
    (s acc : List ℕ) :
    (Code.fix body).eval (Encodable.encode s :: acc) =
      Part.some (Encodable.encode ([] : List ℕ) :: 0 :: (s.reverse ++ acc)) := by
  let advance : List ℕ →. List ℕ ⊕ List ℕ := fun v =>
    (body.eval v).map fun w => if w.headI = 0 then Sum.inl w.tail else Sum.inr w.tail
  induction s generalizing acc with
  | nil =>
    rw [Code.fix_eval]
    change advance.fix (Encodable.encode ([] : List ℕ) :: acc) = _
    apply Part.eq_some_iff.mpr
    apply PFun.fix_stop
    unfold advance
    rw [h [] acc]
    simp
  | cons x xs ih =>
    have hf : Sum.inr (Encodable.encode xs :: x :: acc) ∈
        advance (Encodable.encode (x :: xs) :: acc) := by
      unfold advance
      rw [h (x :: xs) acc]
      simp
    rw [Code.fix_eval]
    change advance.fix (Encodable.encode (x :: xs) :: acc) = _
    rw [PFun.fix_fwd_eq hf]
    change (Code.fix body).eval (Encodable.encode xs :: x :: acc) = _
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

/-- A fixed code unpacks a list of unbounded length whose natural code
stores the list in reverse. -/
theorem exists_listDecodeCode :
    ∃ c : Code, ∀ xs : List ℕ, c.eval [Encodable.encode xs.reverse] = Part.some xs := by
  obtain ⟨flag, hflag⟩ := exists_scalarCode _ primrec_listFlag.to_comp.partrec
  obtain ⟨next, hnext⟩ := exists_scalarCode _ primrec_listNext.to_comp.partrec
  obtain ⟨value, hvalue⟩ := exists_scalarCode _ primrec_listValue.to_comp.partrec
  simp only [PFun.coe_val, Part.map_some] at hflag hnext hvalue
  let step := stepCode flag next value
  have h : ∀ s acc : List ℕ, step.eval (Encodable.encode s :: acc) =
      Part.some ((if s.length = 0 then 0 else 1) :: Encodable.encode s.tail :: s.headI :: acc) := by
    intro s acc
    simpa [step, listFlag, unpack, Encodable.encodek] using
      eval_stepCode flag next value hflag hnext hvalue s acc
  refine ⟨.comp (.comp .tail .tail) (.fix step), fun xs => ?_⟩
  have hlo := eval_listLoop step h xs.reverse []
  rw [codeCompSome hlo]
  simp [Part.pure_eq_some]

end MO338447.LowerListCode

end

/- LowerEnumeration.lean -/
section

open Turing
open MO338447.BoundedInterpreter

namespace MO338447.LowerEnumeration

private def operationCode : Operation → ℕ
  | .inl b => b.toNat
  | .inr a => a.val + 2

private def operationOfCode (a : ℕ) : Operation :=
  if a < 2 then .inl (a == 1) else .inr (Fin.ofNat 3 (a - 2))

private theorem operationCode_lt (op : Operation) : operationCode op < 5 := by
  rcases op with b | a
  · cases b <;> decide
  · change a.val + 2 < 5
    have := a.isLt
    omega

private theorem operationOfCode_operationCode (op : Operation) :
    operationOfCode (operationCode op) = op := by
  rcases op with b | a
  · cases b <;> rfl
  · change operationOfCode (a.val + 2) = .inr a
    unfold operationOfCode
    rw [if_neg (by omega), Nat.add_sub_cancel]
    simp

private def entryCode : Entry → ℕ
  | none => 0
  | some (q, op) => operationCode op + 5 * q + 1

private def entryOfCode (d : ℕ) : Entry :=
  if d = 0 then none else
    some ((d - 1) / 5, operationOfCode ((d - 1) % 5))

private theorem entryOfCode_entryCode (e : Entry) : entryOfCode (entryCode e) = e := by
  rcases e with _ | ⟨q, op⟩
  · rfl
  · have h := operationCode_lt op
    change entryOfCode (operationCode op + 5 * q + 1) = some (q, op)
    unfold entryOfCode
    rw [if_neg (by omega), Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt h, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
      operationOfCode_operationCode]

private def entryBase (n : ℕ) : ℕ := 5 * (n + 1) + 1
private def rowBase (n : ℕ) : ℕ := (entryBase n) ^ 3

/-- The finite search range has one index for each transition table. -/
def tableCount (n : ℕ) : ℕ := (rowBase n) ^ (n + 1)

theorem tableCount_pos (n : ℕ) : 0 < tableCount n := by
  unfold tableCount rowBase entryBase
  positivity

private def digit (b c k : ℕ) : ℕ := (c / b ^ k) % b

private theorem digit_ofDigits {b : ℕ} (hb : 0 < b) (ds : List ℕ)
    (hs : ∀ x ∈ ds, x < b) (k : ℕ) (hk : k < ds.length) :
    digit b (Nat.ofDigits b ds) k = ds[k] := by
  induction ds generalizing k with
  | nil => simp at hk
  | cons d ds ih =>
    have hd := hs d (List.mem_cons_self ..)
    have hs' : ∀ x ∈ ds, x < b := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero =>
      simp [digit, Nat.ofDigits_cons, Nat.mod_eq_of_lt hd]
    | succ k =>
      simp only [digit, Nat.ofDigits_cons, List.getElem_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hd, Nat.zero_add]
      exact ih hs' k (Nat.lt_of_succ_lt_succ hk)

/-- Decode the index first into rows, then into the three tape-symbol entries. -/
def tableAt (n i : ℕ) : Table :=
  (List.range (n + 1)).map fun q =>
    (List.range 3).map fun a => entryOfCode (digit (entryBase n) (digit (rowBase n) i q) a)

private theorem entryBase_pos (n : ℕ) : 0 < entryBase n := by unfold entryBase; omega
private theorem entryBase_gt_one (n : ℕ) : 1 < entryBase n := by unfold entryBase; omega
private theorem rowBase_gt_one (n : ℕ) : 1 < rowBase n := by
  exact one_lt_pow₀ (entryBase_gt_one n) (by decide)

private def stmtOfOperation : Operation → TM0.Stmt Symbol
  | .inl false => .move .left
  | .inl true => .move .right
  | .inr a => .write a

private theorem encode_stmtOfOperation (op : Operation) :
    encodeOperation (stmtOfOperation op) = op := by
  rcases op with b | a
  · cases b <;> rfl
  · rfl

private def machineAt (n i : ℕ) : TM0.Machine Symbol (Fin (n + 1)) := fun q a =>
  (entryOfCode (digit (entryBase n) (digit (rowBase n) i q.val) a.val)).map
    fun p => (Fin.ofNat (n+1) p.1, stmtOfOperation p.2)

private theorem entryOfCode_target_lt {n d q : ℕ} {op : Operation}
    (hd : d < entryBase n) (he : entryOfCode d = some (q, op)) : q < n + 1 := by
  unfold entryOfCode at he
  split at he
  · contradiction
  · have hq := congrArg Prod.fst (Option.some.inj he)
    change (d - 1) / 5 = q at hq
    rw [← hq]
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by unfold entryBase at hd; omega)

theorem tableAt_valid (n i : ℕ) :
    ∃ M : TM0.Machine Symbol (Fin (n + 1)), encodeTable M = tableAt n i := by
  refine ⟨machineAt n i, ?_⟩
  unfold encodeTable tableAt
  apply List.ext_getElem (by simp)
  intro q hq₁ hq₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by simp)
  intro a ha₁ ha₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, machineAt]
  let d := digit (entryBase n) (digit (rowBase n) i q) a
  change ((entryOfCode d).map _).map _ = entryOfCode d
  cases he : entryOfCode d with
  | none => rfl
  | some p =>
    obtain ⟨q', op⟩ := p
    have hd : d < entryBase n := Nat.mod_lt _ (entryBase_pos n)
    have hs := entryOfCode_target_lt hd he
    simp [Nat.mod_eq_of_lt hs, encode_stmtOfOperation]

private def encodedEntry {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1)))
    (q : Fin (n + 1)) (a : Symbol) : Entry :=
  (M q a).map fun p => (p.1.val, encodeOperation p.2)

private theorem encodedEntry_lt {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1)))
    (q : Fin (n + 1)) (a : Symbol) : entryCode (encodedEntry M q a) < entryBase n := by
  unfold encodedEntry
  cases M q a with
  | none => exact entryBase_pos n
  | some p =>
    have h := p.1.isLt
    have h' := operationCode_lt (encodeOperation p.2)
    simp only [Option.map_some, entryCode, entryBase]
    omega

private def rowCode {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (q : Fin (n + 1)) : ℕ :=
  Nat.ofDigits (entryBase n) (List.ofFn fun a : Symbol => entryCode (encodedEntry M q a))

private theorem rowEntries_bound {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (q : Fin (n + 1)) :
    ∀ x ∈ (List.ofFn fun a : Symbol => entryCode (encodedEntry M q a)), x < entryBase n := by
  intro x hx
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
  exact encodedEntry_lt M q a

private theorem rowCode_lt {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) (q : Fin (n + 1)) :
    rowCode M q < rowBase n := by
  simpa [rowCode, rowBase] using
    Nat.ofDigits_lt_base_pow_length (entryBase_gt_one n) (rowEntries_bound M q)

private theorem rowCodes_bound {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) :
    ∀ x ∈ List.ofFn (rowCode M), x < rowBase n := by
  intro x hx
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
  exact rowCode_lt M q

theorem tableAt_complete {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) :
    ∃ i < tableCount n, tableAt n i = encodeTable M := by
  let i := Nat.ofDigits (rowBase n) (List.ofFn (rowCode M))
  refine ⟨i, ?_, ?_⟩
  · simpa [i, tableCount] using
      Nat.ofDigits_lt_base_pow_length (rowBase_gt_one n) (rowCodes_bound M)
  · unfold tableAt encodeTable
    apply List.ext_getElem (by simp)
    intro q hq₁ hq₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hq : q < (List.ofFn (rowCode M)).length := by simpa using hq₂
    rw [digit_ofDigits (lt_trans Nat.zero_lt_one (rowBase_gt_one n)) _ (rowCodes_bound M) q hq,
      List.getElem_ofFn]
    apply List.ext_getElem (by simp)
    intro a ha₁ ha₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have ha : a < (List.ofFn fun b : Symbol => entryCode (encodedEntry M ⟨q, by simpa using hq⟩ b)).length := by
      simpa using ha₂
    rw [rowCode, digit_ofDigits (entryBase_pos n) _ (rowEntries_bound M _) a ha,
      List.getElem_ofFn, entryOfCode_entryCode]
    rfl

private theorem primrec_operationOfCode : Primrec operationOfCode := by
  unfold operationOfCode
  refine Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) ?_ ?_
  · exact Primrec.sumInl.comp (Primrec.beq.comp Primrec.id (Primrec.const 1))
  · exact Primrec.sumInr.comp (Primrec.fin_val_iff.1
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 3)))

private theorem primrec_entryOfCode : Primrec entryOfCode := by
  unfold entryOfCode
  let sub := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none)
    (Primrec.option_some.comp ((Primrec.nat_div.comp sub (Primrec.const 5)).pair
      (primrec_operationOfCode.comp (Primrec.nat_mod.comp sub (Primrec.const 5)))))

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_entryBase : Primrec entryBase :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.succ)

private theorem primrec_rowBase : Primrec rowBase :=
  primrec_pow.comp primrec_entryBase (Primrec.const 3)

theorem primrec_tableCount : Primrec tableCount :=
  primrec_pow.comp primrec_rowBase Primrec.succ

private theorem primrec_digit {α : Type} [Primcodable α] {b c k : α → ℕ}
    (hb : Primrec b) (hc : Primrec c) (hk : Primrec k) :
    Primrec (fun x => digit (b x) (c x) (k x)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec_pow.comp hb hk)) hb

theorem primrec_tableAt : Primrec₂ tableAt := by
  apply Primrec₂.mk
  unfold tableAt
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
  apply Primrec₂.mk
  apply Primrec.list_map (Primrec.const (List.range 3))
  apply Primrec₂.mk
  have hn : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact primrec_entryOfCode.comp (primrec_digit (primrec_entryBase.comp hn)
    (primrec_digit (primrec_rowBase.comp hn) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd)

def enumerateTables (n : ℕ) : List Table :=
  (List.range (tableCount n)).map (tableAt n)

theorem primrec_enumerateTables : Primrec enumerateTables :=
  Primrec.list_map (Primrec.list_range.comp primrec_tableCount) primrec_tableAt

theorem mem_enumerateTables_iff (n : ℕ) (T : Table) :
    T ∈ enumerateTables n ↔ ∃ M : TM0.Machine Symbol (Fin (n + 1)), encodeTable M = T := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact tableAt_valid n i
  · rintro ⟨M, rfl⟩
    obtain ⟨i, hi, he⟩ := tableAt_complete M
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩

end MO338447.LowerEnumeration

end

/- LowerController.lean -/
section

open Turing
open Turing.PartrecToTM2
open MO338447.BoundedInterpreter
open MO338447.LowerEnumeration

namespace MO338447.LowerController

private def binaryDigit (b : Bool) : Γ' := if b then .bit1 else .bit0

private theorem trNat_div (n : ℕ) (hn : n ≠ 0) :
    trNat n = binaryDigit (n % 2 != 0) :: trNat (n / 2) := by
  have he : ((n : Num) : ℕ) = n := Num.to_of_nat n
  have hm : ((n : Num) : ℕ) ≠ 0 := he.symm ▸ hn
  rw [← he, trNat, Num.of_to_nat]
  generalize hm' : (n : Num) = m at *
  cases m with
  | zero => exact (hm rfl).elim
  | pos p =>
    cases p with
    | one => rfl
    | bit0 p =>
      rw [Num.cast_pos, PosNum.cast_bit0]
      have hd : ((p : ℕ) + p) / 2 = (p : ℕ) := by omega
      have hr : ((p : ℕ) + p) % 2 = 0 := by omega
      rw [hd, hr, trNat, PosNum.of_to_nat]
      rfl
    | bit1 p =>
      rw [Num.cast_pos, PosNum.cast_bit1]
      have hd : ((p : ℕ) + p + 1) / 2 = (p : ℕ) := by omega
      have hr : ((p : ℕ) + p + 1) % 2 = 1 := by omega
      rw [hd, hr, trNat, PosNum.of_to_nat]
      rfl

private def readBit (state : ℕ × List Bool) : ℕ × List Bool :=
  if state.1 = 0 then state else
    (state.1 / 2, (state.1 % 2 != 0) :: state.2)

private theorem primrec_readBit : Primrec readBit := by
  unfold readBit
  refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id ?_
  exact (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair
    (Primrec.list_cons.comp
      (Primrec.not.comp (Primrec.beq.comp
        (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0))) Primrec.snd)

private def reversedBits (n : ℕ) : List Bool :=
  (readBit^[n] (n, [])).2

private theorem primrec_reversedBits : Primrec reversedBits :=
  Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
    (primrec_readBit.comp₂ Primrec₂.right))

private theorem map_readBit_iterate (fuel n : ℕ) (hn : n ≤ fuel) (bits : List Bool) :
    ((readBit^[fuel] (n, bits)).2.map binaryDigit) = (trNat n).reverse ++ bits.map binaryDigit := by
  induction fuel generalizing n bits with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    simp [hn0]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : n = 0
    · subst n
      simpa [readBit] using ih 0 (Nat.zero_le fuel) bits
    · have hd : n / 2 ≤ fuel := by
        have := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide : 1 < 2)
        omega
      simp only [readBit, if_neg h]
      rw [ih (n / 2) hd, trNat_div n h]
      simp

private theorem reversedBits_map (n : ℕ) :
    (reversedBits n).map binaryDigit = (trNat n).reverse := by
  simpa [reversedBits] using map_readBit_iterate n n le_rfl []

private def decisionTrack (mark : Bool) (sym : Γ') : InterpreterTapeSymbol :=
  (mark, Function.update (fun _ => none) (.inl .ticks : InterpreterStacks) (some sym))

private def blockWord {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (mark : Bool) (sym : Γ') : List Alphabet :=
  (enc (decisionTrack mark sym)).toList.map binarySymbol

/-- The input word accepted by the ternary bound, computed directly from the
transition table without a dependent finite-machine type. -/
def queryWord {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) (T : Table) :
    List Alphabet :=
  blockWord enc true .cons ++
    (reversedBits (Encodable.encode T + 1)).flatMap fun b => blockWord enc false (binaryDigit b)

theorem queryWord_encodeTable {w n : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (M : BlankMachine n) : queryWord enc (encodeTable M) = encodeTernaryTable enc M := by
  rw [queryWord, ← List.flatMap_map binaryDigit, reversedBits_map]
  let token := Encodable.encode (encodeTable M) + 1
  have hrev : (trList [token]).reverse = Γ'.cons :: (trNat token).reverse := by simp
  have hinit :
      TM2to1.trInit (.inl .ticks : InterpreterStacks) (Γ := InterpreterSymbols) (trList [token]) =
        decisionTrack true .cons :: (trNat token).reverse.map (decisionTrack false) := by
    unfold TM2to1.trInit
    dsimp only
    erw [hrev]
    rfl
  change blockWord enc true .cons ++ (trNat token).reverse.flatMap (blockWord enc false) =
    ((TM2to1.trInit (.inl .ticks : InterpreterStacks) (Γ := InterpreterSymbols) (trList [token])).flatMap
      fun a => (enc a).toList).map binarySymbol
  rw [hinit]
  simp only [List.flatMap_cons, List.map_append, List.map_flatMap, List.flatMap_map]
  rfl

theorem primrec_queryWord {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Primrec (queryWord enc) := by
  unfold queryWord
  apply Primrec.list_append.comp (Primrec.const _)
  apply Primrec.list_flatMap (primrec_reversedBits.comp (Primrec.succ.comp Primrec.encode))
  exact (Primrec.dom_finite (fun b : Bool => blockWord enc false (binaryDigit b))).comp₂ Primrec₂.right

/-- Reverse the query word for pushing it onto a stack in the correct order. -/
def queryWordNumbers {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (T : Table) : List ℕ :=
  (queryWord enc T).reverse.map Fin.val

theorem primrec_queryWordNumbers {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Primrec (queryWordNumbers enc) :=
  Primrec.list_map (Primrec.list_reverse.comp (primrec_queryWord enc))
    (Primrec.fin_val.comp₂ Primrec₂.right)

/-- A single iteration advances the index and retains precisely a table
accepted by the decider in that iteration. -/
def advanceAccepted (n i : ℕ) (accepted : List Table) (answered : Bool) : ℕ × List Table :=
  (i + 1, bif answered then tableAt n i :: accepted else accepted)

theorem primrec_advanceAccepted :
    Primrec (fun x : ℕ × ℕ × List Table × Bool => advanceAccepted x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold advanceAccepted
  have hi := Primrec.fst.comp (Primrec.snd : Primrec (@Prod.snd ℕ (ℕ × List Table × Bool)))
  have htail := Primrec.snd.comp
    (Primrec.snd : Primrec (@Prod.snd ℕ (ℕ × List Table × Bool)))
  have hs := Primrec.fst.comp htail
  exact (Primrec.succ.comp hi).pair (Primrec.cond
    (Primrec.snd.comp htail)
    (Primrec.list_cons.comp (primrec_tableAt.comp Primrec.fst hi) hs) hs)

end MO338447.LowerController

end

/- LowerUnary.lean -/
section

open Turing
open MO338447.BoundedInterpreter

namespace MO338447.LowerUnary

def allHaltBy (tables : List Table) (t : ℕ) : Bool :=
  tables.all (fun T => haltsBy T t)

theorem allHaltBy_eq_true {tables : List Table} {t : ℕ} :
    allHaltBy tables t = true ↔ ∀ T ∈ tables, haltsBy T t = true := by
  exact List.all_eq_true

theorem primrec_allHaltBy : Primrec₂ allHaltBy := by
  have hp : PrimrecRel (fun T t => haltsBy T t = true) :=
    (Primrec.eq.comp primrec_haltsBy (Primrec.const true)).primrecRel
  apply Primrec₂.of_eq hp.forall_mem_list.decide
  intro tables t
  change decide (∀ T ∈ tables, haltsBy T t = true) = allHaltBy tables t
  by_cases h : allHaltBy tables t = true
  · rw [h]
    exact decide_eq_true (allHaltBy_eq_true.mp h)
  · have hn : ¬ ∀ T ∈ tables, haltsBy T t = true := fun ha => h (allHaltBy_eq_true.mpr ha)
    simp [hn, Bool.eq_false_iff.mpr h]

/-- The first common stopping cutoff for a list of tables, defined by
unbounded minimization of the total bounded-simulation predicate. -/
def commonHaltTime (tables : List Table) : Part ℕ :=
  Nat.rfind (fun t => Part.some (allHaltBy tables t))

theorem partrec_commonHaltTime : Partrec commonHaltTime :=
  Partrec.rfind primrec_allHaltBy.to_comp.partrec

def ExactAccepted (n : ℕ) (tables : List Table) : Prop :=
  ∀ T, T ∈ tables ↔
    ∃ M : BlankMachine n, encodeTable M = T ∧ (TM0.eval M []).Dom

private theorem clockRun_counted {n : ℕ} (M : BlankMachine n) (t : ℕ) :
    clockRun M t = countedRun (TM0.step M) (some (TM0.init [])) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [clockRun, countedRun_succ, ← ih]

theorem haltsBy_encoded_iff {n : ℕ} (M : BlankMachine n) (t : ℕ) :
    haltsBy (encodeTable M) t = true ↔ StopsWithin M t :=
  (haltsBy_iff M t).trans (by rw [StopsWithin, clockRun_counted])

theorem allHaltBy_exactAccepted {n : ℕ} {tables : List Table} (h : ExactAccepted n tables)
    (t : ℕ) : allHaltBy tables t = true ↔ championTime n ≤ t := by
  rw [allHaltBy_eq_true]
  constructor
  · intro hall
    obtain ⟨M, hM, hmax⟩ := exists_champion n
    have hmem : encodeTable M ∈ tables :=
      (h _).mpr ⟨M, rfl, (halts_iff_stopsWithin M).mpr (mem_haltingMachines.mp hM)⟩
    rw [← hmax]
    exact leastStop_le ((haltsBy_encoded_iff M t).mp (hall _ hmem))
  · intro ht T hT
    obtain ⟨M, rfl, hM⟩ := (h _).mp hT
    exact (haltsBy_encoded_iff M t).mpr (((halts_iff_champion M).mp hM).mono ht)

theorem commonHaltTime_exactAccepted {n : ℕ} {tables : List Table} (h : ExactAccepted n tables) :
    commonHaltTime tables = Part.some (championTime n) := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  refine ⟨Part.mem_some_iff.mpr ((allHaltBy_exactAccepted h _).mpr le_rfl).symm, ?_⟩
  intro t ht
  apply Part.mem_some_iff.mpr
  exact (Bool.eq_false_iff.mpr (fun hb => (not_le_of_gt ht) ((allHaltBy_exactAccepted h _).mp hb))).symm

private def witnessLength (code : ℕ) : Part ℕ :=
  (commonHaltTime ((Encodable.decode (α := List Table) code).getD [])).map Nat.succ

private theorem partrec_witnessLength : Partrec witnessLength :=
  (partrec_commonHaltTime.comp
    (Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List Table))).to_comp).map
      (Primrec.succ.comp Primrec.snd).to_comp

open ToPartrec

private def unaryStep : Code :=
  .case .zero' <| .comp (.cons (.comp .succ .nil) .id) (.cons .head (.comp .zero' .tail))

private theorem unaryStep_zero (xs : List ℕ) : unaryStep.eval (0 :: xs) = Part.some (0 :: xs) := by
  simp [unaryStep, Part.pure_eq_some]

private theorem unaryStep_succ (t : ℕ) (xs : List ℕ) :
    unaryStep.eval ((t + 1) :: xs) = Part.some (1 :: t :: 0 :: xs) := by
  simp [unaryStep, Part.pure_eq_some]

private theorem unaryFix_eval (t : ℕ) (xs : List ℕ) :
    (Code.fix unaryStep).eval (t :: xs) = Part.some (List.replicate t 0 ++ xs) := by
  induction t generalizing xs with
  | zero =>
    rw [Code.fix_eval]
    apply Part.eq_some_iff.mpr
    apply PFun.fix_stop
    simp [unaryStep_zero]
  | succ t ih =>
    let advance : List ℕ →. List ℕ ⊕ List ℕ := fun v =>
      (unaryStep.eval v).map fun w => if w.headI = 0 then Sum.inl w.tail else Sum.inr w.tail
    have hf : Sum.inr (t :: 0 :: xs) ∈ advance ((t + 1) :: xs) := by
      simp [advance, unaryStep_succ]
    rw [Code.fix_eval]
    change advance.fix ((t + 1) :: xs) = _
    rw [PFun.fix_fwd_eq hf]
    change (Code.fix unaryStep).eval (t :: 0 :: xs) = _
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

/-- A fixed TM2 program produces a unary word of length one greater than
the first common stopping cutoff. Its input is the code of the list of
accepted transition tables. -/
theorem exists_unaryWitness_TM2 :
    ∃ c : Code, ∀ (tables : List Table) (t : ℕ), t ∈ commonHaltTime tables →
      StateTransition.eval (TM2.step PartrecToTM2.tr)
        (PartrecToTM2.init c [Encodable.encode tables]) =
          Part.some (PartrecToTM2.halt (List.replicate (t + 1) 0)) := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.of_part
    (partrec_witnessLength.comp (Primrec.vector_head : Primrec (@List.Vector.head ℕ 0)).to_comp))
  refine ⟨.comp (.fix unaryStep) c, fun tables t ht => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[Encodable.encode tables], rfl⟩
  have hv := hc v
  have he : commonHaltTime tables = Part.some t := Part.eq_some_iff.mpr ht
  change c.eval [Encodable.encode tables] = Part.map (fun a => [a])
    (witnessLength (Encodable.encode tables)) at hv
  rw [witnessLength, Encodable.encodek, Option.getD_some, he] at hv
  rw [PartrecToTM2.tr_eval]
  change Part.map PartrecToTM2.halt
    ((c.eval [Encodable.encode tables]).bind (fun xs => (Code.fix unaryStep).eval xs)) = _
  rw [hv]
  simp only [Part.map_some, Part.bind_some]
  rw [unaryFix_eval, List.append_nil]
  rfl

theorem exists_championUnary_TM2 :
    ∃ c : Code, ∀ n (tables : List Table), ExactAccepted n tables →
      StateTransition.eval (TM2.step PartrecToTM2.tr)
        (PartrecToTM2.init c [Encodable.encode tables]) =
          Part.some (PartrecToTM2.halt (List.replicate (championTime n + 1) 0)) := by
  obtain ⟨c, hc⟩ := exists_unaryWitness_TM2
  exact ⟨c, fun n tables h => hc tables (championTime n)
    (Part.eq_some_iff.mp (commonHaltTime_exactAccepted h))⟩

end MO338447.LowerUnary

end

/- LowerDriver.lean -/
section

open Turing
open Turing.ToPartrec
open MO338447.BoundedInterpreter
open MO338447.LowerEnumeration
open MO338447.LowerUnary

namespace MO338447.LowerController

abbrev SearchState := ℕ × ℕ × List Table × Bool

def resumeCode (n i : ℕ) (accepted : List Table) : ℕ :=
  Encodable.encode (α := SearchState) (n, i, accepted, true)

theorem resumeCode_ne_zero (n i : ℕ) (accepted : List Table) :
    resumeCode n i accepted ≠ 0 := by
  simp only [resumeCode, Encodable.encode_prod_val]
  have h₀ := Nat.right_le_pair (Encodable.encode accepted) (Encodable.encode true)
  have h₁ := Nat.right_le_pair (Encodable.encode i)
    (Nat.pair (Encodable.encode accepted) (Encodable.encode true))
  have h₂ := Nat.right_le_pair (Encodable.encode n)
    (Nat.pair (Encodable.encode i) (Nat.pair (Encodable.encode accepted) (Encodable.encode true)))
  have hp : 0 < Encodable.encode true := by decide
  omega

private def startState (n : ℕ) : SearchState := (n, 0, [], false)

private def readState (first code : ℕ) : SearchState :=
  if code = 0 then startState (first - 1)
  else (Encodable.decode (α := SearchState) code).getD (startState 0)

private theorem primrec_readState :
    Primrec (fun p : ℕ × ℕ => readState p.1 p.2) := by
  unfold readState startState
  apply Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
  · exact (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair (Primrec.const (0, [], false))
  · exact Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd)
      (Primrec.const (0, 0, [], false))

private def afterAnswer (first : ℕ) (s : SearchState) : SearchState :=
  bif s.2.2.2 then
    let next := advanceAccepted s.1 s.2.1 s.2.2.1 (first != 0)
    (s.1, next.1, next.2, false)
  else s

set_option maxHeartbeats 700000 in
private theorem primrec_afterAnswer : Primrec (fun p : ℕ × SearchState => afterAnswer p.1 p.2) := by
  unfold afterAnswer
  have hn := Primrec.fst.comp (Primrec.snd : Primrec (@Prod.snd ℕ SearchState))
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd : Primrec (@Prod.snd ℕ SearchState)))
  have ha := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd : Primrec (@Prod.snd ℕ SearchState))))
  have hb := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd : Primrec (@Prod.snd ℕ SearchState))))
  have hanswer := Primrec.not.comp
    (Primrec.beq.comp (Primrec.fst : Primrec (@Prod.fst ℕ SearchState)) (Primrec.const 0))
  have hnext := primrec_advanceAccepted.comp (hn.pair (hi.pair (ha.pair hanswer)))
  have hcompute := hn.pair ((Primrec.fst.comp hnext).pair
    ((Primrec.snd.comp hnext).pair (Primrec.const false)))
  exact Primrec.cond hb hcompute Primrec.snd

private def currentState (p : ℕ × ℕ) : SearchState :=
  afterAnswer p.1 (readState p.1 p.2)

private theorem primrec_currentState : Primrec currentState :=
  primrec_afterAnswer.comp (Primrec.fst.pair primrec_readState)

def queryPayload {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (n i : ℕ) (accepted : List Table) : List ℕ :=
  0 :: queryWordNumbers enc (tableAt n i) ++ [3, resumeCode n i accepted]

private theorem primrec_queryPayload {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Primrec (fun p : SearchState => queryPayload enc p.1 p.2.1 p.2.2.1) := by
  unfold queryPayload resumeCode
  have hn := (Primrec.fst : Primrec (@Prod.fst ℕ (ℕ × List Table × Bool)))
  have htail := (Primrec.snd : Primrec (@Prod.snd ℕ (ℕ × List Table × Bool)))
  have hi := Primrec.fst.comp htail
  have ha := Primrec.fst.comp (Primrec.snd.comp htail)
  have hc := Primrec.encode.comp (hn.pair (hi.pair (ha.pair (Primrec.const true))))
  exact Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_append.comp ((primrec_queryWordNumbers enc).comp (primrec_tableAt.comp hn hi))
      (Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_cons.comp hc (Primrec.const []))))

def finalPayload (t : ℕ) : List ℕ := 1 :: List.replicate (t + 1) 0

private theorem primrec_finalPayload : Primrec finalPayload := by
  have hrep : Primrec (fun n : ℕ => List.replicate n (0 : ℕ)) := by
    apply Primrec.of_eq (Primrec.nat_iterate Primrec.id (Primrec.const ([] : List ℕ))
      ((Primrec.list_cons.comp (Primrec.const 0) Primrec.id).comp₂ Primrec₂.right))
    intro n
    dsimp only [id_eq]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, List.replicate_succ]
  exact Primrec.list_cons.comp (Primrec.const 1) (hrep.comp Primrec.succ)

private def haltArgs (s : SearchState) : List Table :=
  if s.2.1 < tableCount s.1 then [] else s.2.2.1

private theorem primrec_haltArgs : Primrec haltArgs := by
  unfold haltArgs
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
    (primrec_tableCount.comp Primrec.fst)) (Primrec.const [])
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

private def driverResult {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (s : SearchState) (t : ℕ) : List ℕ :=
  if s.2.1 < tableCount s.1 then queryPayload enc s.1 s.2.1 s.2.2.1 else finalPayload t

private theorem primrec_driverResult {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Primrec₂ (driverResult enc) := by
  apply Primrec₂.mk
  unfold driverResult
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (primrec_tableCount.comp (Primrec.fst.comp Primrec.fst)))
    ((primrec_queryPayload enc).comp Primrec.fst) (primrec_finalPayload.comp Primrec.snd)

/-- Input to the driver is first normalized to two naturals. The first is
an answer bit if there is a pending query, and otherwise is the state bound
plus one. The second is zero on start, and contains the query state on resume. -/
def driver {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (first code : ℕ) : Part (List ℕ) :=
  let s := currentState (first, code)
  (commonHaltTime (haltArgs s)).map (driverResult enc s)

theorem partrec_driver {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Partrec₂ (driver enc) :=
  (partrec_commonHaltTime.comp (primrec_haltArgs.comp primrec_currentState).to_comp).map
    ((primrec_driverResult enc).comp₂ (primrec_currentState.comp₂ Primrec₂.left)
      Primrec₂.right).to_comp

private theorem commonHaltTime_nil : commonHaltTime [] = Part.some 0 := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  exact ⟨Part.mem_some_iff.mpr rfl, fun {_} ht => (Nat.not_lt_zero _ ht).elim⟩

private theorem driver_active {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (p : ℕ × ℕ) {n i : ℕ} {accepted : List Table}
    (hs : currentState p = (n, i, accepted, false)) (hi : i < tableCount n) :
    driver enc p.1 p.2 = Part.some (queryPayload enc n i accepted) := by
  rcases p with ⟨first, code⟩
  unfold driver
  rw [hs]
  simp [haltArgs, driverResult, hi, commonHaltTime_nil]

theorem driver_start {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (n : ℕ) : driver enc (n + 1) 0 = Part.some (queryPayload enc n 0 []) := by
  apply driver_active enc (n+1, 0)
  · simp [currentState, readState, startState, afterAnswer]
  · exact tableCount_pos n

private theorem currentState_resume (b : Bool) (n i : ℕ) (accepted : List Table) :
    currentState (b.toNat, resumeCode n i accepted) =
      (n, i+1, (advanceAccepted n i accepted b).2, false) := by
  have hn := resumeCode_ne_zero n i accepted
  unfold currentState readState afterAnswer
  rw [if_neg hn]
  have he : Encodable.decode (α := SearchState) (resumeCode n i accepted) =
      some (n, i, accepted, true) := Encodable.encodek _
  rw [he]
  cases b <;> rfl

theorem driver_resume_active {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (b : Bool) (n i : ℕ) (accepted : List Table) (hi : i+1 < tableCount n) :
    driver enc b.toNat (resumeCode n i accepted) =
      Part.some (queryPayload enc n (i+1) (advanceAccepted n i accepted b).2) :=
  driver_active enc (b.toNat, resumeCode n i accepted) (currentState_resume b n i accepted) hi

theorem driver_resume_final {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (b : Bool) (n i : ℕ) (accepted : List Table) (hi : tableCount n ≤ i+1)
    (h : ExactAccepted n (advanceAccepted n i accepted b).2) :
    driver enc b.toNat (resumeCode n i accepted) = Part.some (finalPayload (championTime n)) := by
  unfold driver
  rw [currentState_resume b n i accepted]
  simp [haltArgs, driverResult, not_lt.mpr hi, commonHaltTime_exactAccepted h]

end MO338447.LowerController

end

/- LowerDriverCode.lean -/
section

open Turing
open Turing.ToPartrec
open MO338447.LowerListCode
open MO338447.LowerUnary

namespace MO338447.LowerController

private theorem partrec_packedDriver {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    Partrec (fun v : List.Vector ℕ 2 =>
      (driver enc v.head v.tail.head).map (fun xs => Encodable.encode xs.reverse)) := by
  have hf : Primrec (@List.Vector.head ℕ 1) := Primrec.vector_head
  have hg : Primrec (fun v : List.Vector ℕ 2 => v.tail.head) :=
    Primrec.vector_head.comp Primrec.vector_tail
  exact ((partrec_driver enc).comp hf.to_comp hg.to_comp).map
    (Primrec.encode.comp (Primrec.list_reverse.comp Primrec.snd)).to_comp

private def normalizeDriverInput : Code :=
  .cons .head (.comp .head .tail)

private theorem normalizeDriverInput_eval (input : List ℕ) :
    normalizeDriverInput.eval input = Part.some [input.headI, input.tail.headI] := by
  have hh : Code.head.eval input = Part.some [input.headI] := by simp [Part.pure_eq_some]
  have ht : Code.tail.eval input = Part.some input.tail := by simp [Part.pure_eq_some]
  have hh' : Code.head.eval input.tail = Part.some [input.tail.headI] := by simp [Part.pure_eq_some]
  have h := codeConsSome hh ((codeCompSome (f := Code.head) ht).trans hh')
  exact h

/-- Compile the driver to one fixed code. The driver reads `[n+1]` at start
and `[answer, resumeCode n i accepted]` after each call. -/
theorem exists_driverCode {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    ∃ c : Code, ∀ input output : List ℕ,
      driver enc input.headI input.tail.headI = Part.some output →
      c.eval input = Part.some output := by
  obtain ⟨packed, hp⟩ := Code.exists_code (Nat.Partrec'.of_part (partrec_packedDriver enc))
  obtain ⟨decoder, hd⟩ := exists_listDecodeCode
  refine ⟨.comp decoder (.comp packed normalizeDriverInput), fun input output h => ?_⟩
  let v : List.Vector ℕ 2 := ⟨[input.headI, input.tail.headI], rfl⟩
  have hv := hp v
  change packed.eval [input.headI, input.tail.headI] =
    ((driver enc input.headI input.tail.headI).map (fun xs => Encodable.encode xs.reverse)).map
      (fun y => [y]) at hv
  rw [h, Part.map_some, Part.map_some] at hv
  have hpacked := (codeCompSome (f := packed) (normalizeDriverInput_eval input)).trans hv
  exact (codeCompSome (f := decoder) hpacked).trans (hd output)

theorem exists_driverTM2 {w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w) :
    ∃ c : Code, ∀ input output : List ℕ,
      driver enc input.headI input.tail.headI = Part.some output →
      StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c input) =
        Part.some (PartrecToTM2.halt output) := by
  obtain ⟨c, hc⟩ := exists_driverCode enc
  refine ⟨c, fun input output h => ?_⟩
  rw [PartrecToTM2.tr_eval, hc input output h]
  rfl

end MO338447.LowerController

end

/- LowerPass.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

abbrev LowerLabels (Λ : Type) := Λ' ⊕ QueryRouteLabels Λ
abbrev LowerCfg (Λ : Type) := TM2.Cfg InterpreterSymbols (LowerLabels Λ) WorkRegisters

def lowerEntry {Λ : Type} (c : ToPartrec.Code) : LowerLabels Λ :=
  .inl (trNormal c Cont'.halt)

abbrev lowerStateStart {Λ : Type} (c : ToPartrec.Code) : Inhabited (LowerLabels Λ) :=
  ⟨lowerEntry c⟩

def lowerIndex : K' → InterpreterStacks
  | .main => .inl .input
  | .rev => .inr .rev
  | .aux => .inr .aux
  | .stack => .inr .stack

private theorem lowerIndex_inj : Function.Injective lowerIndex := by
  intro x y h
  cases x <;> cases y <;> simp_all [lowerIndex]

def lowerSym (k : K') : Γ' ≃ InterpreterSymbols (lowerIndex k) := by
  cases k <;> exact Equiv.refl _

def liftDriver (q : Λ') : TM2.Stmt InterpreterSymbols Λ' WorkRegisters :=
  liftStackStmt lowerIndex lowerSym (fun v => v.2.1) (fun a v => (v.1,a,v.2.2)) (tr q)

def liftRoutePhase {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (q : QueryRouteLabels Λ) : TM2.Stmt InterpreterSymbols (QueryRouteLabels Λ) WorkRegisters :=
  liftStackStmt Sum.inl (fun _ => Equiv.refl _) id (fun v _ => v) (queryRoute D dec q)

def lowerPass {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    LowerLabels Λ → TM2.Stmt InterpreterSymbols (LowerLabels Λ) WorkRegisters :=
  stackSequence (.inl ()) liftDriver (liftRoutePhase D dec)

def lowerLoop {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    LowerLabels Λ → TM2.Stmt InterpreterSymbols (LowerLabels Λ) WorkRegisters :=
  fun q => stackRepeat (lowerEntry c) (fun v => v.2.2) (lowerPass D dec q)

structure ControllerReady {Λ : Type}
    (c : ToPartrec.Code) (input : List ℕ) (s : LowerCfg Λ) : Prop where
  label : s.l = some (lowerEntry c)
  register : s.var.2.1 = none
  main : s.stk (.inl .input) = trList input
  helper : ∀ k : K', s.stk (.inr k) = []

private theorem driverPhase_evaluates {Λ : Type}
    (c : ToPartrec.Code) (input output : List ℕ) (s : LowerCfg Λ)
    (hs : ControllerReady c input s)
    (hcode : StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
      Part.some (PartrecToTM2.halt output)) :
    ∃ d ∈ StateTransition.eval (TM2.step liftDriver)
      ⟨some (trNormal c Cont'.halt),s.var,s.stk⟩,
      d.stk (.inl .input) = trList output ∧ (∀ k : K', d.stk (.inr k) = []) := by
  let a : TM2.Cfg InterpreterSymbols Λ' WorkRegisters := ⟨some (trNormal c Cont'.halt),s.var,s.stk⟩
  have hp : projectStackCfg lowerIndex lowerSym (fun v => v.2.1) a = PartrecToTM2.init c input := by
    have hstacks : projectStacks lowerIndex lowerSym s.stk = K'.elim (trList input) [] [] [] := by
      funext k
      cases k with
      | main =>
        change List.map id (s.stk (.inl .input)) = trList input
        simpa only [List.map_id] using hs.main
      | rev =>
        change List.map id (s.stk (.inr .rev)) = []
        simp [hs.helper]
      | aux =>
        change List.map id (s.stk (.inr .aux)) = []
        simp [hs.helper]
      | stack =>
        change List.map id (s.stk (.inr .stack)) = []
        simp [hs.helper]
    change TM2.Cfg.mk _ s.var.2.1 (projectStacks lowerIndex lowerSym s.stk) = PartrecToTM2.init c input
    rw [hs.register, hstacks]
    rfl
  have h : PartrecToTM2.halt output ∈ StateTransition.eval (TM2.step tr)
        (PartrecToTM2.init c input) := by
    rw [hcode]
    exact Part.mem_some_iff.mpr rfl
  obtain ⟨d, ⟨hd, -, hkeep⟩, heval⟩ :=
    StateTransition.tr_eval
      (liftStack_respects lowerIndex lowerIndex_inj lowerSym (fun v : WorkRegisters => v.2.1)
        (fun w v => (v.1,w,v.2.2)) (fun _ _ => rfl) (fun v => (v.1,v.2.2))
        (fun _ _ => rfl) tr a)
      ⟨hp,rfl,fun _ _ => rfl⟩ h
  have hstacks k := congrArg (fun s : PartrecToTM2.Cfg' => s.stk k) hd
  refine ⟨d,heval,?_,?_⟩
  · have hmain := hstacks .main
    change List.map id (d.stk (.inl .input)) = trList output at hmain
    simpa only [List.map_id] using hmain
  · intro k
    cases k with
    | main =>
      exact (hkeep (.inr .main) (by intro q; cases q <;> simp [lowerIndex])).trans (hs.helper .main)
    | rev =>
      have hr := hstacks .rev
      change List.map id (d.stk (.inr .rev)) = [] at hr
      simpa only [List.map_id] using hr
    | aux =>
      have hr := hstacks .aux
      change List.map id (d.stk (.inr .aux)) = [] at hr
      simpa only [List.map_id] using hr
    | stack =>
      have hr := hstacks .stack
      change List.map id (d.stk (.inr .stack)) = [] at hr
      simpa only [List.map_id] using hr

private theorem routePhase_evaluates {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (S : (k : InterpreterStacks) → List (InterpreterSymbols k)) (v : WorkRegisters)
    {d : WorkCfg (QueryRouteLabels Λ)}
    (hr : d ∈ StateTransition.eval (TM2.step (queryRoute D dec))
      ⟨some (.inl ()),v,fun k => S (.inl k)⟩) :
    ∃ r ∈ StateTransition.eval (TM2.step (liftRoutePhase D dec)) ⟨some (.inl ()),v,S⟩,
      r.var = d.var ∧ r.stk (.inl .input) = d.stk .input ∧
        ∀ k : K', r.stk (.inr k) = S (.inr k) := by
  let a : TM2.Cfg InterpreterSymbols (QueryRouteLabels Λ) WorkRegisters := ⟨some (.inl ()),v,S⟩
  have hproj : projectStackCfg Sum.inl (fun _ => Equiv.refl _) id a =
      ⟨some (.inl ()),v,fun k => S (.inl k)⟩ := by
    change TM2.Cfg.mk _ v (projectStacks Sum.inl (fun _ => Equiv.refl _) S) =
      TM2.Cfg.mk _ v _
    congr 1
    funext k
    change List.map id (S (.inl k)) = S (.inl k)
    exact List.map_id _
  obtain ⟨r,⟨hp,-,hkeep⟩,he⟩ := StateTransition.tr_eval
    (liftStack_respects Sum.inl (fun _ _ => Sum.inl.inj) (fun _ => Equiv.refl _)
      id (fun a _ => a) (fun _ _ => rfl) (fun (_ : WorkRegisters) => ()) (fun _ _ => rfl)
      (queryRoute D dec) a) ⟨hproj,rfl,fun _ _ => rfl⟩ hr
  refine ⟨r,he,congrArg TM2.Cfg.var hp,?_,?_⟩
  · have h := congrArg (fun s : WorkCfg (QueryRouteLabels Λ) => s.stk .input) hp
    change List.map id (r.stk (.inl .input)) = d.stk .input at h
    simpa only [List.map_id] using h
  · intro k
    exact hkeep (.inr k) (fun _ h => by cases h)

theorem lowerLoop_query {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) (s : LowerCfg Λ) (input : List ℕ) (hs : ControllerReady c input s)
    (word : List Alphabet) (token : ℕ) (out : ListBlank Alphabet)
    (hout : out ∈ TM0.eval D word)
    (hcode : StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
      Part.some (PartrecToTM2.halt (0 :: word.reverse.map Fin.val ++ [3,token]))) :
    ∃ d, StateTransition.Reaches (TM2.step (lowerLoop D dec c)) s d ∧
      ControllerReady c [(decodeTernaryAnswer dec out).toNat,token] d := by
  obtain ⟨a, ha, hmain, hhelpers⟩ := driverPhase_evaluates c input _ s hs hcode
  obtain ⟨r,hr,hnone,hflag,hdata⟩ :=
    queryRoute_query D dec word token out hout a.var (fun k => a.stk (.inl k)) hmain
  obtain ⟨d, hd, hv, houtput, hstacks⟩ := routePhase_evaluates D dec a.stk a.var hr
  have he := stackSequence_evaluates (.inl ()) liftDriver (liftRoutePhase D dec) ha hd
  have hfirst : s.l.isSome = true := by rw [hs.label]; rfl
  have hstart : prefixCfg (.inl () : QueryRouteLabels Λ) ⟨some (trNormal c Cont'.halt),s.var,s.stk⟩ = s := by
    rcases s with ⟨l,v,S⟩
    have hl : l = some (lowerEntry c) := hs.label
    subst l
    rfl
  rw [hstart] at he
  have hmore : (suffixCfg (Λ := Λ') d).var.2.2 = false := hv ▸ hflag
  have hreach := stackRepeat_restart (lowerEntry c) (fun v : WorkRegisters => v.2.2)
    (lowerPass D dec) he hfirst hmore
  refine ⟨⟨some (lowerEntry c),d.var,d.stk⟩, hreach, ?_⟩
  exact ⟨rfl,hv ▸ hnone,houtput.trans hdata,fun k => (hstacks k).trans (hhelpers k)⟩

theorem lowerLoop_finish {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) (s : LowerCfg Λ) (input output : List ℕ) (hs : ControllerReady c input s)
    (hcode : StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
      Part.some (PartrecToTM2.halt (1 :: output))) :
    ∃ d ∈ StateTransition.eval (TM2.step (lowerLoop D dec c)) s,
      d.stk (.inl .input) = trList output := by
  obtain ⟨a, ha, hmain, _⟩ := driverPhase_evaluates c input _ s hs hcode
  obtain ⟨r,hr,hflag,hdata⟩ :=
    queryRoute_finish D dec output a.var (fun k => a.stk (.inl k)) hmain
  obtain ⟨d,hd,hv,houtput,_⟩ := routePhase_evaluates D dec a.stk a.var hr
  have he := stackSequence_evaluates (.inl ()) liftDriver (liftRoutePhase D dec) ha hd
  have hfirst : s.l.isSome = true := by rw [hs.label]; rfl
  have hstart : prefixCfg (.inl () : QueryRouteLabels Λ) ⟨some (trNormal c Cont'.halt),s.var,s.stk⟩ = s := by
    rcases s with ⟨l,v,S⟩
    have hl : l = some (lowerEntry c) := hs.label
    subst l
    rfl
  rw [hstart] at he
  have hdone : (suffixCfg (Λ := Λ') d).var.2.2 = true := hv ▸ hflag
  exact ⟨suffixCfg d,stackRepeat_stop (lowerEntry c) (fun v : WorkRegisters => v.2.2)
    (lowerPass D dec) he hfirst hdone,houtput.trans hdata⟩

end MO338447

end

/- LowerInvariant.lean -/
section

open Turing
open MO338447.BoundedInterpreter
open MO338447.LowerEnumeration
open MO338447.LowerController

namespace MO338447.LowerInvariant

/-- A table is accepted if it represents a halting machine of the chosen size. -/
def HaltingTable (n : ℕ) (T : Table) : Prop :=
  ∃ M : BlankMachine n, encodeTable M = T ∧ (TM0.eval M []).Dom

/-- The accepted list records exactly the halting tables at earlier indices. -/
def AcceptedPrefix (n i : ℕ) (accepted : List Table) : Prop :=
  ∀ T, T ∈ accepted ↔ ∃ j < i, tableAt n j = T ∧ HaltingTable n T

theorem acceptedPrefix_zero (n : ℕ) : AcceptedPrefix n 0 [] := by
  intro T
  simp

/-- A correct answer for each machine represented by the queried table is
equivalent to a correct answer for the table itself. -/
theorem answer_iff_haltingTable {n i : ℕ} {answered : Bool}
    (correct : ∀ M : BlankMachine n, encodeTable M = tableAt n i →
      (answered = true ↔ (TM0.eval M []).Dom)) :
    answered = true ↔ HaltingTable n (tableAt n i) := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := tableAt_valid n i
    exact ⟨M, hM, (correct M hM).mp h⟩
  · rintro ⟨M, hM, hhalt⟩
    exact (correct M hM).mpr hhalt

theorem acceptedPrefix_advance {n i : ℕ} {accepted : List Table} {answered : Bool}
    (hprefix : AcceptedPrefix n i accepted)
    (correct : answered = true ↔ HaltingTable n (tableAt n i)) :
    AcceptedPrefix n (i + 1) (advanceAccepted n i accepted answered).2 := by
  intro T
  have hmem : T ∈ (advanceAccepted n i accepted answered).2 ↔
      (T = tableAt n i ∧ answered = true) ∨ T ∈ accepted := by
    cases answered <;> simp [advanceAccepted]
  rw [hmem, hprefix T]
  constructor
  · rintro (⟨rfl, hanswer⟩ | ⟨j, hj, htable, hhalts⟩)
    · exact ⟨i, Nat.lt_succ_self i, rfl, correct.mp hanswer⟩
    · exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self i), htable, hhalts⟩
  · rintro ⟨j, hj, htable, hhalts⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact Or.inr ⟨j, hlt, htable, hhalts⟩
    · exact Or.inl ⟨htable.symm, correct.mpr (htable.symm ▸ hhalts)⟩

/-- Exhaustiveness of the enumeration turns the final prefix into exactly
the halting tables required by the unary witness program. -/
theorem exactAccepted_of_prefix {n : ℕ} {accepted : List Table}
    (hprefix : AcceptedPrefix n (tableCount n) accepted) :
    LowerUnary.ExactAccepted n accepted := by
  intro T
  change T ∈ accepted ↔ HaltingTable n T
  rw [hprefix T]
  constructor
  · rintro ⟨_, _, _, hhalts⟩
    exact hhalts
  · rintro ⟨M, hM, hhalt⟩
    obtain ⟨j, hj, htable⟩ := tableAt_complete M
    exact ⟨j, hj, htable.trans hM, M, hM, hhalt⟩

end MO338447.LowerInvariant

end

/- LowerLoopCorrect.lean -/
section

open Turing Turing.PartrecToTM2
open MO338447.BoundedInterpreter MO338447.LowerEnumeration MO338447.LowerController
open MO338447.LowerInvariant

namespace MO338447


private theorem queriedTable_step {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) (n i : ℕ) (accepted : List Table) (hD : CorrectOracle n D enc dec)
    (a : LowerCfg Λ) (input : List ℕ) (ha : ControllerReady c input a)
    (hcode : StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
      Part.some (PartrecToTM2.halt (queryPayload enc n i accepted))) :
    ∃ (b : Bool) (s : LowerCfg Λ), StateTransition.Reaches (TM2.step (lowerLoop D dec c)) a s ∧
      ControllerReady c [b.toNat,resumeCode n i accepted] s ∧
      (b = true ↔ HaltingTable n (tableAt n i)) := by
  classical
  obtain ⟨M,hM⟩ := tableAt_valid n i
  obtain ⟨out,hout,hanswer⟩ := hD M
  let word := queryWord enc (tableAt n i)
  have hw : ∀ M' : BlankMachine n, encodeTable M' = tableAt n i →
      encodeTernaryTable enc M' = word := by
    intro M' hM'
    rw [← queryWord_encodeTable enc M', hM']
  rw [hw M hM] at hout
  have hc : StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
      Part.some (PartrecToTM2.halt (0 :: word.reverse.map Fin.val ++ [3,resumeCode n i accepted])) := hcode
  obtain ⟨s,hs,hready⟩ :=
    lowerLoop_query D dec c a input ha word (resumeCode n i accepted) out hout hc
  refine ⟨decodeTernaryAnswer dec out,s,hs,hready,answer_iff_haltingTable ?_⟩
  intro M' hM'
  obtain ⟨o,ho,hcorrect⟩ := hD M'
  rw [hw M' hM'] at ho
  rw [Part.mem_unique hout ho,hcorrect,decide_eq_true_eq]

private theorem lowerLoop_resume {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (c : ToPartrec.Code)
    (n : ℕ) (hD : CorrectOracle n D enc dec)
    (hc : ∀ input output : List ℕ, driver enc input.headI input.tail.headI = Part.some output →
      StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
        Part.some (PartrecToTM2.halt output))
    (i : ℕ) (accepted : List Table) (b : Bool) (a : LowerCfg Λ)
    (hi : i < tableCount n) (hacc : AcceptedPrefix n i accepted)
    (hb : b = true ↔ HaltingTable n (tableAt n i))
    (ha : ControllerReady c [b.toNat,resumeCode n i accepted] a) :
    ∃ d ∈ StateTransition.eval (TM2.step (lowerLoop D dec c)) a,
      d.stk (.inl .input) = trList (List.replicate (championTime n+1) 0) := by
  let acc := (advanceAccepted n i accepted b).2
  have happ : AcceptedPrefix n (i+1) acc := acceptedPrefix_advance hacc hb
  by_cases hn : i+1 < tableCount n
  · have he : driver enc ([b.toNat,resumeCode n i accepted] : List ℕ).headI
        ([b.toNat,resumeCode n i accepted] : List ℕ).tail.headI =
        Part.some (queryPayload enc n (i+1) acc) :=
      driver_resume_active enc b n i accepted hn
    obtain ⟨b', a', hreach, hready, hans⟩ :=
      queriedTable_step D enc dec c n (i+1) acc hD a _ ha (hc _ _ he)
    obtain ⟨d, hd, hdata⟩ := lowerLoop_resume D enc dec c n hD hc (i+1) acc b' a' hn happ hans hready
    obtain ⟨hdpath, ht⟩ := StateTransition.mem_eval.mp hd
    exact ⟨d,StateTransition.mem_eval.mpr ⟨hreach.trans hdpath,ht⟩,hdata⟩
  · have hi' : i+1 = tableCount n := by omega
    have hexact : LowerUnary.ExactAccepted n acc := exactAccepted_of_prefix (hi' ▸ happ)
    have he : driver enc ([b.toNat,resumeCode n i accepted] : List ℕ).headI
        ([b.toNat,resumeCode n i accepted] : List ℕ).tail.headI =
        Part.some (finalPayload (championTime n)) :=
      driver_resume_final enc b n i accepted (by omega) hexact
    exact lowerLoop_finish D dec c a _ _ ha (hc _ _ he)
termination_by tableCount n - i
decreasing_by omega

/-- From the initial bound token, the executable loop queries every table
and prints an exact unary witness. -/
theorem lowerLoop_evaluates {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (c : ToPartrec.Code)
    (n : ℕ) (hD : CorrectOracle n D enc dec)
    (hc : ∀ input output : List ℕ, driver enc input.headI input.tail.headI = Part.some output →
      StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
        Part.some (PartrecToTM2.halt output))
    (a : LowerCfg Λ) (ha : ControllerReady c [n+1] a) :
    ∃ d ∈ StateTransition.eval (TM2.step (lowerLoop D dec c)) a,
      d.stk (.inl .input) = trList (List.replicate (championTime n+1) 0) := by
  have hfirst := hc [n+1] (queryPayload enc n 0 []) (driver_start enc n)
  obtain ⟨b, s, hs, hready, hanswer⟩ := queriedTable_step D enc dec c n 0 [] hD
    a [n+1] ha hfirst
  obtain ⟨d, hd, hdata⟩ := lowerLoop_resume D enc dec c n hD hc 0 [] b s
    (tableCount_pos n) (acceptedPrefix_zero n) hanswer hready
  obtain ⟨hp, ht⟩ := StateTransition.mem_eval.mp hd
  exact ⟨d,StateTransition.mem_eval.mpr ⟨hs.trans hp,ht⟩,hdata⟩

end MO338447

end

/- QueryWorkSize.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

instance (Λ : Type) : Inhabited (QueryWorkLabels Λ) := ⟨queryWorkStart⟩

instance : Fintype QueryLabel :=
  ⟨{.next, .onePrefix, .zeroPrefix}, fun q => by cases q <;> simp⟩

instance (k : ClockStack) : Fintype (QuerySymbols k) := by
  cases k <;> infer_instance

theorem queryWorkLabel_card (Λ : Type) [Fintype Λ] :
    Fintype.card (QueryWorkLabels Λ) = Fintype.card Λ + 12 := by
  simp only [QueryWorkLabels, OracleLabels, Fintype.card_sum, queryReset_card,
    Fintype.card_unit, Fintype.card_bool]
  have hc : Fintype.card QueryLabel = 3 := by decide
  rw [hc]
  omega

private def nativePrefixSize : ℕ → ℕ
  | 0 => 1
  | r + 1 => 3 * nativePrefixSize r + 5

private theorem readNativePrefix_size {Δ Λ : Type} (r : ℕ) (finish : List Alphabet → Λ) :
    stackStatementSize (readNativePrefix (Δ := Δ) r finish) = nativePrefixSize r := by
  induction r generalizing finish with
  | zero => rfl
  | succ r ih =>
    simp only [readNativePrefix, stackStatementSize, ih, nativePrefixSize]
    omega

/-- Maximum number of syntax nodes in one instruction of the native query
program. The width of the fixed answer encoding is the only parameter. -/
def queryWorkBound (w : ℕ) : ℕ := max 14 (nativePrefixSize (2 * w))

private theorem queryTransfer_size_le (q : QueryLabel) :
    stackStatementSize (queryTransfer q) ≤ 14 := by
  cases q <;> decide

private theorem oracleSubroutine_size_le {Λ Δ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (mark : Δ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (q : OracleLabels Λ) :
    stackStatementSize (oracleSubroutine D mark dec q) ≤ queryWorkBound w := by
  rcases q with ((a | q) | (a | b))
  · simp only [oracleSubroutine, stackSequence, prefixStmt_size]
    exact le_trans (show stackStatementSize (oracleBoot (Δ := Δ) a) ≤ 14 by
      change 2 ≤ 14
      decide)
      (le_max_left _ _)
  · simp only [oracleSubroutine, stackSequence, prefixStmt_size, suffixStmt_size,
      nativeClock_statement_size]
    exact le_max_left _ _
  · simp only [oracleSubroutine, stackSequence, suffixStmt_size, oracleFinish, readNativePrefix_size]
    exact le_max_right _ _
  · simp only [oracleSubroutine, stackSequence, suffixStmt_size, oracleFinish, stackStatementSize]
    exact le_trans (by decide : 2 ≤ (14 : ℕ)) (le_max_left _ _)

theorem queryWork_size_le {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (q : QueryWorkLabels Λ) :
    stackStatementSize (queryWork D dec q) ≤ queryWorkBound w := by
  rcases q with (((r | t) | o) | a)
  · simp only [queryWork, stackSequence, prefixStmt_size, liftWorkParser, liftRegisters_size]
    exact (queryReset_statementSize r).trans ((by decide : 4 ≤ (14 : ℕ)).trans (le_max_left _ _))
  · simp only [queryWork, stackSequence, prefixStmt_size, suffixStmt_size, liftWorkParser,
      liftRegisters_size]
    exact (queryTransfer_size_le t).trans (le_max_left _ _)
  · simp only [queryWork, stackSequence, prefixStmt_size, suffixStmt_size, liftWorkOracle,
      liftRegisters_size]
    exact oracleSubroutine_size_le D Γ'.cons dec o
  · simp only [queryWork, stackSequence, suffixStmt_size]
    exact le_trans (show stackStatementSize (writeOracleAnswer a) ≤ 14 by
      change 6 ≤ 14
      decide) (le_max_left _ _)

private theorem supportStmt_univ {K Λ σ : Type} {Γ : K → Type} [Fintype Λ]
    (p : TM2.Stmt Γ Λ σ) : TM2.SupportsStmt Finset.univ p := by
  induction p <;> simp_all [TM2.SupportsStmt]

theorem queryWork_supports {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    TM2.Supports (queryWork D dec) Finset.univ :=
  ⟨Finset.mem_univ _, fun q _ => supportStmt_univ (queryWork D dec q)⟩

end MO338447

end

/- QueryRouteSize.lean -/
section

open Turing

namespace MO338447

instance (Λ : Type) : Inhabited (QueryRouteLabels Λ) := ⟨.inl ()⟩

theorem queryRouteLabel_card (Λ : Type) [Fintype Λ] :
    Fintype.card (QueryRouteLabels Λ) = Fintype.card Λ + 13 := by
  change Fintype.card (Unit ⊕ QueryWorkLabels Λ) = _
  rw [Fintype.card_sum, Fintype.card_unit, queryWorkLabel_card]
  omega

theorem queryRoute_size_le {Λ : Type} [Inhabited Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (q : QueryRouteLabels Λ) :
    stackStatementSize (queryRoute D dec q) ≤ queryWorkBound w := by
  rcases q with _ | q
  · change 6 ≤ queryWorkBound w
    exact (show 6 ≤ 14 by decide).trans (le_max_left _ _)
  · simp only [queryRoute, suffixStmt_size]
    exact queryWork_size_le D dec q

end MO338447

end

/- BinaryPrefix.lean -/
section

open Turing

namespace MO338447

section Prefix

variable {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]

/-- Prepend a fixed word to a stack using one label per symbol and a terminal label. -/
def pushPrefix (k : K) (word : List (Γ k)) :
    Fin (word.length + 1) → TM2.Stmt Γ (Fin (word.length + 1)) σ :=
  fun i =>
    if h : i.val = 0 then .halt
    else .push k (fun _ => word[i.val - 1]'(by have hi := i.isLt; omega))
      (.goto (fun _ => ⟨i.val - 1, by have hi := i.isLt; omega⟩))

omit [DecidableEq K] in
theorem pushPrefix_statementSize (k : K) (word : List (Γ k))
    (i : Fin (word.length + 1)) :
    stackStatementSize (pushPrefix (σ := σ) k word i) ≤ 2 := by
  unfold pushPrefix
  split <;> simp [stackStatementSize]

private theorem pushPrefix_take (k : K) (word : List (Γ k)) (v : σ)
    (i : ℕ) (hi : i < word.length + 1) (S : ∀ j, List (Γ j)) :
    (⟨none, v, Function.update S k (word.take i ++ S k)⟩ :
      TM2.Cfg Γ (Fin (word.length + 1)) σ) ∈
        StateTransition.eval (TM2.step (pushPrefix k word)) ⟨some ⟨i, hi⟩, v, S⟩ := by
  induction i generalizing S with
  | zero =>
    have hstep : (⟨none, v, S⟩ : TM2.Cfg Γ (Fin (word.length + 1)) σ) ∈
        TM2.step (pushPrefix k word) ⟨some ⟨0, hi⟩, v, S⟩ := by simp [pushPrefix]
    apply StateTransition.mem_eval.mpr
    simp only [List.take_zero, List.nil_append, Function.update_eq_self]
    exact ⟨Relation.ReflTransGen.single hstep, rfl⟩
  | succ i ih =>
    have hlt : i < word.length := by omega
    let T := Function.update S k (word[i] :: S k)
    have hstep : (⟨some ⟨i, by omega⟩, v, T⟩ : TM2.Cfg Γ (Fin (word.length + 1)) σ) ∈
        TM2.step (pushPrefix k word) ⟨some ⟨i + 1, hi⟩, v, S⟩ := by
      simp [pushPrefix, T]
    have hrest := StateTransition.mem_eval.mp (ih (by omega) T)
    have hu : Function.update T k (word.take i ++ T k) =
        Function.update S k (word.take (i + 1) ++ S k) := by
      simp only [T, Function.update_self, Function.update_idem, List.take_succ_eq_append_getElem hlt,
        List.append_assoc, List.singleton_append]
    rw [hu] at hrest
    exact StateTransition.mem_eval.mpr ⟨(Relation.ReflTransGen.single (r := fun a b => b ∈ TM2.step (pushPrefix k word) a)
      hstep).trans hrest.1, hrest.2⟩

theorem pushPrefix_eval (k : K) (word : List (Γ k)) (v : σ) (S : ∀ j, List (Γ j)) :
    (⟨none, v, Function.update S k (word ++ S k)⟩ :
      TM2.Cfg Γ (Fin (word.length + 1)) σ) ∈
        StateTransition.eval (TM2.step (pushPrefix k word))
          ⟨some (Fin.last word.length), v, S⟩ := by
  simpa [Fin.last] using pushPrefix_take k word v word.length (Nat.lt_succ_self _) S

end Prefix

private theorem trPosNum_length (p : PosNum) : (PartrecToTM2.trPosNum p).length = p.natSize := by
  induction p <;> simp [PartrecToTM2.trPosNum, PosNum.natSize, *]

theorem trNat_length_le_log2 (n : ℕ) :
    (PartrecToTM2.trNat n).length ≤ Nat.log2 n + 1 := by
  cases h : (n : Num) with
  | zero => simp [PartrecToTM2.trNat, h, PartrecToTM2.trNum]
  | pos p =>
    have h' : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this.symm
    rw [PartrecToTM2.trNat, h, PartrecToTM2.trNum, trPosNum_length, PosNum.natSize_to_nat, h']
    apply Nat.size_le.mpr
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n

/-- The prefix that prepares `n + 1` as a sole coded natural uses at most
`log₂(n + 1) + 3` labels of at most two instructions apiece. -/
theorem prepNat_card_label_bound (n : ℕ) :
    Fintype.card (Fin ((PartrecToTM2.trList [n + 1]).length + 1)) ≤
      Nat.log2 (n + 1) + 3 := by
  have h := trNat_length_le_log2 (n + 1)
  simp only [PartrecToTM2.trList, List.length_append, List.length_cons, List.length_nil,
    Fintype.card_fin]
  omega

end MO338447

end

/- LowerLoopSize.lean -/
section

open Turing Turing.PartrecToTM2

namespace MO338447

noncomputable def lowerLoopSupport (Λ : Type) [Fintype Λ] (c : ToPartrec.Code) :
    Finset (LowerLabels Λ) :=
  (codeSupp c Cont'.halt).disjSum Finset.univ

theorem lowerLoopSupport_card (Λ : Type) [Fintype Λ] (c : ToPartrec.Code) :
    (lowerLoopSupport Λ c).card = Fintype.card Λ + (codeSupp c Cont'.halt).card + 13 := by
  simp only [lowerLoopSupport, Finset.card_disjSum, Finset.card_univ, queryRouteLabel_card]
  omega

private theorem lowerRoute_supported {K L σ : Type} {Γ : K → Type} [Fintype L]
    (p : TM2.Stmt Γ L σ) : TM2.SupportsStmt Finset.univ p := by
  induction p <;> simp_all [TM2.SupportsStmt]

private theorem lowerPass_supports {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    letI := lowerStateStart (Λ := Λ) c
    TM2.Supports (lowerPass D dec) (lowerLoopSupport Λ c) := by
  have h := PartrecToTM2.tr_supports c Cont'.halt
  refine stackSequence_supports (.inl ()) liftDriver (liftRoutePhase D dec) (codeSupp c Cont'.halt)
    Finset.univ (trNormal c Cont'.halt) h.1 (Finset.mem_univ _) ?_ ?_
  · intro q hq
    unfold liftDriver
    exact liftStackStmt_supports _ _ _ _ _ _ (h.2 q hq)
  · intro q _
    exact lowerRoute_supported (liftRoutePhase D dec q)

theorem lowerLoop_supports {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    letI := lowerStateStart (Λ := Λ) c
    TM2.Supports (lowerLoop D dec c) (lowerLoopSupport Λ c) := by
  have h := lowerPass_supports D dec c
  exact ⟨h.1, fun q hq => stackRepeat_supportsStmt (lowerEntry c)
    (fun v : WorkRegisters => v.2.2) (lowerLoopSupport Λ c) h.1 (lowerPass D dec q) (h.2 q hq)⟩

private noncomputable def lowerPassBound (w : ℕ) (c : ToPartrec.Code) : ℕ :=
  max (queryWorkBound w) (clockedInstructionBound c)

private theorem lowerPass_size_le {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    ∀ q ∈ lowerLoopSupport Λ c, stackStatementSize (lowerPass D dec q) ≤ lowerPassBound w c := by
  refine stackSequence_program_size_le (.inl ()) liftDriver (liftRoutePhase D dec)
    (codeSupp c Cont'.halt) Finset.univ (lowerPassBound w c) ?_ ?_
  · intro q hq
    unfold liftDriver
    erw [liftStackStmt_size]
    have hq' := Finset.le_sup (f := fun q => stackStatementSize (PartrecToTM2.tr q)) hq
    exact hq'.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro q _
    unfold liftRoutePhase
    rw [liftStackStmt_size]
    exact (queryRoute_size_le D dec q).trans (le_max_left _ _)

noncomputable def lowerLoopBound (w : ℕ) (c : ToPartrec.Code) : ℕ :=
  3 * lowerPassBound w c

theorem lowerLoop_size_le {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ}
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) (q : LowerLabels Λ) (hq : q ∈ lowerLoopSupport Λ c) :
    stackStatementSize (lowerLoop D dec c q) ≤ lowerLoopBound w c :=
  (stackRepeat_size (lowerEntry c) (fun v : WorkRegisters => v.2.2) (lowerPass D dec q)).trans
    (Nat.mul_le_mul_left 3 (lowerPass_size_le D dec c q hq))

abbrev LowerInitLabels (n : ℕ) (Λ : Type) :=
  Fin ((trList [n + 1]).length + 1) ⊕ LowerLabels Λ

def lowerInitStart (n : ℕ) {Λ : Type} : LowerInitLabels n Λ :=
  .inl (Fin.last (trList [n+1]).length)

abbrev lowerInitInhabited (n : ℕ) {Λ : Type} : Inhabited (LowerInitLabels n Λ) :=
  ⟨lowerInitStart n⟩

def lowerInit {Λ : Type} [Inhabited Λ] {w : ℕ} (n : ℕ)
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    LowerInitLabels n Λ → TM2.Stmt InterpreterSymbols (LowerInitLabels n Λ) WorkRegisters :=
  stackSequence (lowerEntry c) (pushPrefix (Γ := InterpreterSymbols) (.inl .input) (trList [n + 1]))
    (lowerLoop D dec c)

noncomputable def lowerInitSupport (n : ℕ) (Λ : Type) [Fintype Λ] (c : ToPartrec.Code) :
    Finset (LowerInitLabels n Λ) :=
  Finset.univ.disjSum (lowerLoopSupport Λ c)

theorem lowerInitSupport_card_bound (n : ℕ) (Λ : Type) [Fintype Λ] (c : ToPartrec.Code) :
    (lowerInitSupport n Λ c).card ≤ Fintype.card Λ + Nat.log2 (n + 1) +
      ((codeSupp c Cont'.halt).card + 16) := by
  simp only [lowerInitSupport, Finset.card_disjSum, Finset.card_univ, lowerLoopSupport_card]
  have h := prepNat_card_label_bound n
  omega

theorem lowerInit_supports {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ} (n : ℕ)
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    letI := lowerInitInhabited (Λ := Λ) n
    TM2.Supports (lowerInit n D dec c) (lowerInitSupport n Λ c) := by
  have h := lowerLoop_supports D dec c
  exact stackSequence_supports (lowerEntry c)
    (pushPrefix (Γ := InterpreterSymbols) (.inl .input) (trList [n+1])) (lowerLoop D dec c)
    Finset.univ (lowerLoopSupport Λ c) (Fin.last (trList [n+1]).length)
    (Finset.mem_univ _) h.1 (fun q _ => lowerRoute_supported _) h.2

noncomputable def lowerInitBound (w : ℕ) (c : ToPartrec.Code) : ℕ := max 2 (lowerLoopBound w c)

theorem lowerInit_size_le {Λ : Type} [Inhabited Λ] [Fintype Λ] {w : ℕ} (n : ℕ)
    (D : TM0.Machine Alphabet Λ) (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (c : ToPartrec.Code) :
    ∀ q ∈ lowerInitSupport n Λ c,
      stackStatementSize (lowerInit n D dec c q) ≤ lowerInitBound w c := by
  refine stackSequence_program_size_le (lowerEntry c)
    (pushPrefix (Γ := InterpreterSymbols) (.inl .input) (trList [n+1])) (lowerLoop D dec c)
    Finset.univ (lowerLoopSupport Λ c) (lowerInitBound w c) ?_ ?_
  · intro q _
    exact (pushPrefix_statementSize (Γ := InterpreterSymbols) (.inl .input) (trList [n+1]) q).trans
      (le_max_left _ _)
  · intro q hq
    exact (lowerLoop_size_le D dec c q hq).trans (le_max_right _ _)

end MO338447

end

/- LowerInitCorrect.lean -/
section

open Turing Turing.PartrecToTM2
open MO338447.LowerController

namespace MO338447

private theorem trList_replicate_zero (r : ℕ) :
    trList (List.replicate r 0) = List.replicate r Γ'.cons := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, trList, List.replicate_succ, ih]
    rfl

set_option maxHeartbeats 700000 in
/-- The blank-input printer produces a unary word one symbol longer than the
largest halting time among legal input machines. -/
theorem lowerInit_evaluates {Λ : Type} [Inhabited Λ] {w : ℕ} (n : ℕ)
    (D : TM0.Machine Alphabet Λ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (c : ToPartrec.Code)
    (hD : CorrectOracle n D enc dec)
    (hc : ∀ input output : List ℕ, driver enc input.headI input.tail.headI = Part.some output →
      StateTransition.eval (TM2.step tr) (PartrecToTM2.init c input) =
        Part.some (PartrecToTM2.halt output)) :
    letI := lowerInitInhabited (Λ := Λ) n
    List.replicate (championTime n + 1) Γ'.cons ∈ TM2.eval (lowerInit n D dec c) (.inl .input) [] := by
  let _ := lowerInitInhabited (Λ := Λ) n
  let k : InterpreterStacks := .inl .input
  let S : (i : InterpreterStacks) → List (InterpreterSymbols i) := fun _ => []
  let word := trList [n + 1]
  let T : (i : InterpreterStacks) → List (InterpreterSymbols i) := Function.update S k word
  let v : WorkRegisters := default
  let P := pushPrefix (Γ := InterpreterSymbols) (σ := WorkRegisters) k word
  have hP : (⟨none,v,T⟩ : TM2.Cfg InterpreterSymbols _ WorkRegisters) ∈
      StateTransition.eval (TM2.step P) ⟨some (Fin.last word.length),v,S⟩ := by
    simpa only [P, T, S, List.append_nil] using pushPrefix_eval (Γ := InterpreterSymbols) k word v S
  let a : LowerCfg Λ := ⟨some (lowerEntry c),v,T⟩
  have ha : ControllerReady c [n+1] a := by
    refine ⟨rfl,rfl,?_,?_⟩
    · change T k = word
      exact Function.update_self k word S
    · intro j
      change T (.inr j) = []
      exact Function.update_of_ne (β := fun i : InterpreterStacks => List (InterpreterSymbols i))
        (show (Sum.inr j : InterpreterStacks) ≠ k by simp [k]) word S
  obtain ⟨e,he,hout⟩ := lowerLoop_evaluates D enc dec c n hD hc a ha
  have hcombined := stackSequence_evaluates (lowerEntry c) P (lowerLoop D dec c) hP he
  have hinput : (⟨some (lowerInitStart n),v,S⟩ :
      TM2.Cfg InterpreterSymbols (LowerInitLabels n Λ) WorkRegisters) = TM2.init k [] := by
    change TM2.Cfg.mk _ _ S = TM2.Cfg.mk _ _ (Function.update S k [])
    congr 1
    exact (Function.update_eq_self k S).symm
  apply (Part.mem_map_iff _).mpr
  refine ⟨suffixCfg e, ?_, ?_⟩
  · rw [← hinput]
    exact hcombined
  · change e.stk (.inl .input) = _
    rw [hout, trList_replicate_zero]

end MO338447

end

/- BlankWriteBound.lean -/
section

open Turing

namespace MO338447

private theorem tm0_step_nonblank_support {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {a b : TM0.Cfg Γ Λ} (h : TM0.step M a = some b)
    (s : Finset ℤ) (hs : ∀ i : ℤ, a.Tape.nth i ≠ default → i ∈ s) :
    ∃ t : Finset ℤ, t.card ≤ s.card + 1 ∧
      ∀ i : ℤ, b.Tape.nth i ≠ default → i ∈ t := by
  obtain ⟨q, tape⟩ := a
  change (M q tape.head).map _ = some b at h
  obtain ⟨⟨nextState, stmt⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases stmt with
  | move d =>
    cases d with
    | left =>
      refine ⟨s.image (· + 1), Finset.card_image_le.trans (Nat.le_succ _), ?_⟩
      intro i hne
      change (tape.move Dir.left).nth i ≠ default at hne
      rw [Tape.move_left_nth] at hne
      exact Finset.mem_image.mpr ⟨i - 1, hs _ hne, by omega⟩
    | right =>
      refine ⟨s.image (· - 1), Finset.card_image_le.trans (Nat.le_succ _), ?_⟩
      intro i hne
      change (tape.move Dir.right).nth i ≠ default at hne
      rw [Tape.move_right_nth] at hne
      exact Finset.mem_image.mpr ⟨i + 1, hs _ hne, by omega⟩
  | write symbol =>
    refine ⟨insert 0 s, Finset.card_insert_le 0 s, ?_⟩
    intro i hne
    change (tape.write symbol).nth i ≠ default at hne
    rw [Tape.write_nth] at hne
    by_cases hi : i = 0
    · exact Finset.mem_insert.mpr (Or.inl hi)
    · rw [if_neg hi] at hne
      exact Finset.mem_insert.mpr (Or.inr (hs _ hne))

private theorem blank_tape_nth {Γ : Type*} [Inhabited Γ] (i : ℤ) :
    (Tape.mk₁ ([] : List Γ)).nth i = default := by
  cases i with
  | ofNat n => simp [Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]
  | negSucc n => simp [Tape.mk₁, Tape.mk₂, Tape.nth, ListBlank.nth_mk]

/-- After `n` successful transitions from blank input at most `n` cells are nonblank,
including both sides of the head. -/
theorem tm0_countedRun_blank_support {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (n : ℕ) {c : TM0.Cfg Γ Λ}
    (h : countedRun (TM0.step M) (some (TM0.init [])) n = some c) :
    ∃ s : Finset ℤ, s.card ≤ n ∧ ∀ i : ℤ, c.Tape.nth i ≠ default → i ∈ s := by
  induction n generalizing c with
  | zero =>
    have hc : TM0.init [] = c := by simpa [countedRun] using h
    subst c
    refine ⟨∅, by simp, ?_⟩
    intro i hi
    exact (hi (blank_tape_nth i)).elim
  | succ n ih =>
    rw [countedRun_succ] at h
    cases ha : countedRun (TM0.step M) (some (TM0.init [])) n with
    | none => simp [ha] at h
    | some a =>
      obtain ⟨s, hs, hsupport⟩ := ih ha
      have hstep : TM0.step M a = some c := by simpa [ha] using h
      obtain ⟨t, ht, htsupport⟩ := tm0_step_nonblank_support M hstep s hsupport
      exact ⟨t, ht.trans (Nat.add_le_add_right hs 1), htsupport⟩

/-- The number of selected nonblank output positions cannot exceed the transition count. -/
theorem tm0_countedRun_blank_right_positions {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (n : ℕ) {c : TM0.Cfg Γ Λ}
    (h : countedRun (TM0.step M) (some (TM0.init [])) n = some c)
    (u : Finset ℕ) (hu : ∀ i ∈ u, c.Tape.right₀.nth i ≠ default) :
    u.card ≤ n := by
  obtain ⟨s, hs, hsupport⟩ := tm0_countedRun_blank_support M n h
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hsub : u.map e ⊆ s := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    apply hsupport
    change c.Tape.nth (j : ℤ) ≠ default
    rw [← Tape.right₀_nth]
    exact hu j hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  exact hcard.trans hs

/-- A blank-input run printing `k` consecutive nonblank symbols takes at least `k`
successful transitions, and more than `k` attempts when its final halting step is counted. -/
theorem tm0_countedRun_blank_unary_lt_attempts {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (n k : ℕ) {c : TM0.Cfg Γ Λ}
    (h : countedRun (TM0.step M) (some (TM0.init [])) n = some c)
    (hnonblank : ∀ i < k, c.Tape.right₀.nth i ≠ default) :
    k < n + 1 := by
  have h' := tm0_countedRun_blank_right_positions M n h (Finset.range k)
    (fun i hi => hnonblank i (Finset.mem_range.mp hi))
  exact Nat.lt_succ_iff.mpr (by simpa only [Finset.card_range] using h')

/-- A halting evaluator output with selected nonblank positions determines a
first halting attempt strictly after the number of selected positions. -/
theorem tm0_eval_blank_positions_lt_first_stop {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {output : ListBlank Γ} (h : output ∈ TM0.eval M []) (I : Finset ℕ)
    (hnonblank : ∀ i ∈ I, output.nth i ≠ default) :
    ∃ t : ℕ, I.card < t ∧ countedRun (TM0.step M) (some (TM0.init [])) t = none ∧
      ∀ j < t, countedRun (TM0.step M) (some (TM0.init [])) j ≠ none := by
  obtain ⟨c, hc, hout⟩ := (Part.mem_map_iff _).mp h
  obtain ⟨hreaches, hstop⟩ := StateTransition.mem_eval.mp hc
  have htrace : ∃ n, countedRun (TM0.step M) (some (TM0.init [])) n = some c := by
    clear hc hout hstop
    induction hreaches with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [countedRun_succ, hn]
      exact hstep
  obtain ⟨n, hn⟩ := htrace
  refine ⟨n + 1, Nat.lt_succ_iff.mpr (tm0_countedRun_blank_right_positions M n hn I ?_), ?_, ?_⟩
  · simpa only [hout] using hnonblank
  · rw [countedRun_succ, hn]
    exact hstop
  · intro j hj hjstop
    have habs := countedRun_none_absorbing _ _ hjstop (Nat.lt_succ_iff.mp hj)
    rw [hn] at habs
    cases habs

/-- A nonblank output prefix of length `k` forces the first halting attempt to
occur strictly after `k`. -/
theorem tm0_eval_blank_unary_lt_first_stop {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {output : ListBlank Γ} (h : output ∈ TM0.eval M []) (k : ℕ)
    (hnonblank : ∀ i < k, output.nth i ≠ default) :
    ∃ t : ℕ, k < t ∧ countedRun (TM0.step M) (some (TM0.init [])) t = none ∧
      ∀ j < t, countedRun (TM0.step M) (some (TM0.init [])) j ≠ none := by
  simpa only [Finset.card_range] using
    tm0_eval_blank_positions_lt_first_stop M h (Finset.range k)
      (fun i hi => hnonblank i (Finset.mem_range.mp hi))

end MO338447

end

/- LowerClockObstruction.lean -/
section

open Turing Filter Asymptotics

namespace MO338447

private theorem clockRun_eq_attempts {n : ℕ} (M : BlankMachine n) (t : ℕ) :
    clockRun M t = countedRun (TM0.step M) (some (TM0.init [])) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [clockRun, countedRun_succ, ih]

/-- Any blank-input machine halting with at least champion-many nonblank
output positions has more than `n+1` states in every finite support. -/
theorem champion_output_positions_force_support (n : ℕ) {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Alphabet Λ) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) {output : ListBlank Alphabet}
    (h : output ∈ TM0.eval M []) (I : Finset ℕ)
    (hcardI : championTime n ≤ I.card)
    (hnonblank : ∀ i ∈ I, output.nth i ≠ default) :
    n + 1 < S.card := by
  by_contra! hcard
  obtain ⟨D, hD⟩ := tm0_embed_finite_support M S hs hcard
  have hd : output ∈ TM0.eval D [] := by rw [hD]; exact h
  have hhalt : StopsWithin D (championTime n) :=
    (halts_iff_champion D).mp (Part.dom_iff_mem.mpr ⟨output, hd⟩)
  have hrun : countedRun (TM0.step D) (some (TM0.init [])) (championTime n) = none := by
    rw [← clockRun_eq_attempts]
    exact hhalt
  obtain ⟨t, ht, _, hfirst⟩ :=
    tm0_eval_blank_positions_lt_first_stop D hd I hnonblank
  exact hfirst _ (hcardI.trans_lt ht) hrun

/-- In particular, a nonblank output prefix of champion length is impossible
for a blank-input machine supported on at most `n+1` states. -/
theorem champion_output_forces_support (n : ℕ) {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Alphabet Λ) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) {output : ListBlank Alphabet}
    (h : output ∈ TM0.eval M [])
    (hnonblank : ∀ i < championTime n, output.nth i ≠ default) :
    n + 1 < S.card := by
  exact champion_output_positions_force_support n M S hs h (Finset.range (championTime n))
    (by simp) (fun i hi => hnonblank i (Finset.mem_range.mp hi))

private theorem bitOverhead_le_half_eventually (B C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * (B * (Nat.log2 (n + 1) + 1) + C) ≤ n := by
  have hh : (fun x : ℝ => (B : ℝ) * Real.logb 2 x + ((B + C : ℕ) : ℝ)) =o[atTop] id :=
    ((Real.isLittleO_logb_id_atTop (b := 2)).const_mul_left (B : ℝ)).add
      (isLittleO_const_id_atTop ((B + C : ℕ) : ℝ))
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall := isLittleO_iff.mp (hh.comp_tendsto hcast) (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  change |(B : ℝ) * Real.logb 2 ((n + 1 : ℕ) : ℝ) + ((B + C : ℕ) : ℝ)| ≤
    (1 / 4) * |((n + 1 : ℕ) : ℝ)| at hn
  rw [abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)] at hn
  have hlog := Real.log2_le_logb (n + 1)
  have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hmult := mul_le_mul_of_nonneg_left hlog hB
  have hle := le_abs_self ((B : ℝ) * Real.logb 2 ((n + 1 : ℕ) : ℝ) + ((B + C : ℕ) : ℝ))
  have hpos' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
  have goal' : (2 : ℝ) * ((B : ℝ) * ((Nat.log2 (n + 1) : ℝ) + 1) + (C : ℝ)) ≤ n := by
    push_cast at hn hle hmult
    linarith
  exact_mod_cast goal'

/-- A linear lower bound survives subtracting a logarithmic state overhead. -/
theorem linear_state_of_size_inequality (A B C : ℕ) (m : ℕ → ℕ)
    (hsize : ∀ n : ℕ, n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (m n : ℝ) := by
  refine ⟨1 / (2 * (A + 1)), by positivity, ?_⟩
  filter_upwards [bitOverhead_le_half_eventually B C] with n hn
  have hsize' : (n : ℝ) + 1 < (A : ℝ) * (m n : ℝ) +
      (B : ℝ) * ((Nat.log2 (n + 1) : ℝ) + 1) + (C : ℝ) := by exact_mod_cast hsize n
  have hn' : (2 : ℝ) * ((B : ℝ) * ((Nat.log2 (n + 1) : ℝ) + 1) + (C : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (m n)]

/-- A linear state bound for the blank-input printer, with logarithmic overhead,
implies a linear lower bound for the number of states supplied to that printer. -/
theorem linear_state_lower_of_champion_positions (A B C : ℕ) (m : ℕ → ℕ)
    (compiler : ∀ n : ℕ, ∃ q : ℕ, q + 1 ≤ A * m n + B * (Nat.log2 (n + 1) + 1) + C ∧
      ∃ (M : BlankMachine q) (output : ListBlank Alphabet) (I : Finset ℕ),
        output ∈ TM0.eval M [] ∧ championTime n ≤ I.card ∧ ∀ i ∈ I, output.nth i ≠ default) :
    (∀ n : ℕ, n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (m n : ℝ) := by
  have hsize (n : ℕ) : n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C := by
    obtain ⟨q, hq, M, output, I, hout, hcardI, hnonblank⟩ := compiler n
    have hs := champion_output_positions_force_support n M Finset.univ
      (by simpa using TM0.univ_supports M) hout I hcardI hnonblank
    exact (show n + 1 < q + 1 by simpa using hs).trans_le hq
  exact ⟨hsize, linear_state_of_size_inequality A B C m hsize⟩

/-- The asymptotic estimate can use the finite support of the compiled machine
directly, without choosing a canonical state enumeration. -/
theorem linear_state_lower_of_champion_support (A B C : ℕ) (m : ℕ → ℕ)
    (compiler : ∀ n : ℕ, ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Alphabet Λ)
        (S : Finset Λ) (output : ListBlank Alphabet) (I : Finset ℕ),
      TM0.Supports M (S : Set Λ) ∧ S.card ≤ A * m n + B * (Nat.log2 (n + 1) + 1) + C ∧
      output ∈ TM0.eval M [] ∧ championTime n ≤ I.card ∧ ∀ i ∈ I, output.nth i ≠ default) :
    (∀ n : ℕ, n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (m n : ℝ) := by
  have hsize (n : ℕ) : n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C := by
    obtain ⟨Λ, inst, M, S, output, I, hS, hcard, hout, hcardI, hnonblank⟩ := compiler n
    exact (champion_output_positions_force_support n M S hS hout I hcardI hnonblank).trans_le hcard
  exact ⟨hsize, linear_state_of_size_inequality A B C m hsize⟩

/-- The same lower estimate when the printer writes a nonblank prefix. -/
theorem linear_state_lower_of_champion_printer (A B C : ℕ) (m : ℕ → ℕ)
    (compiler : ∀ n : ℕ, ∃ q : ℕ, q + 1 ≤ A * m n + B * (Nat.log2 (n + 1) + 1) + C ∧
      ∃ (M : BlankMachine q) (output : ListBlank Alphabet),
        output ∈ TM0.eval M [] ∧ ∀ i < championTime n, output.nth i ≠ default) :
    (∀ n : ℕ, n + 1 < A * m n + B * (Nat.log2 (n + 1) + 1) + C) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (m n : ℝ) := by
  apply linear_state_lower_of_champion_positions A B C m
  intro n
  obtain ⟨q, hq, M, output, hout, hnonblank⟩ := compiler n
  exact ⟨q, hq, M, output, Finset.range (championTime n), hout, by simp,
    fun i hi => hnonblank i (Finset.mem_range.mp hi)⟩

end MO338447

end

/- LowerStateArithmetic.lean -/
section

open Filter

namespace MO338447

/-- The fixed multiplier for the number of supported control labels. -/
def lowerCompiledMultiplier (alphabetCard registerCard b w : ℕ) : ℕ :=
  (2*b+1) * (alphabetCard*(b+10)+1) * alphabetStatementBound w (b+10) * registerCard

/-- The fixed offset after including the compiler's blank-tape bootstrap. -/
def lowerCompiledOffset (alphabetCard registerCard b w overhead : ℕ) : ℕ :=
  lowerCompiledMultiplier alphabetCard registerCard b w * overhead + registerCard + 3*w + 1

/-- Insert the source support bound into the three compiler stages and
the blank-tape initialization. The coefficients are independent of the
supplied decider and of the source state cap. -/
theorem compiledSupport_card_le_affine
    (alphabetCard registerCard b w overhead : ℕ) {m n slots compiled : ℕ}
    (hslots : slots ≤ m + Nat.log2 (n + 1) + overhead)
    (hcompile : compiled ≤
      (slots * (2*b+1) * (alphabetCard*(b+10)+1) * alphabetStatementBound w (b+10) + 1) *
        registerCard + 3*w + 1) :
    compiled ≤ lowerCompiledMultiplier alphabetCard registerCard b w * m +
      lowerCompiledMultiplier alphabetCard registerCard b w * (Nat.log2 (n+1) + 1) +
      lowerCompiledOffset alphabetCard registerCard b w overhead := by
  let C := lowerCompiledMultiplier alphabetCard registerCard b w
  have hs : slots ≤ m + (Nat.log2 (n+1) + 1) + overhead := by omega
  calc
    compiled ≤
        (slots * (2*b+1) * (alphabetCard*(b+10)+1) * alphabetStatementBound w (b+10) + 1) *
          registerCard + 3*w + 1 := hcompile
    _ = C * slots + registerCard + 3*w + 1 := by
      dsimp [C, lowerCompiledMultiplier]
      ring
    _ ≤ C * (m + (Nat.log2 (n+1) + 1) + overhead) + registerCard + 3*w + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left C hs) _) _) _
    _ = C * m + C * (Nat.log2 (n+1) + 1) +
        lowerCompiledOffset alphabetCard registerCard b w overhead := by
      change C * (m + (Nat.log2 (n+1) + 1) + overhead) + registerCard + 3*w + 1 =
        C * m + C * (Nat.log2 (n+1) + 1) + (C * overhead + registerCard + 3*w + 1)
      ring

/-- Take the least permitted state count separately at each input cap.
The resulting minimum inherits both linear estimates. -/
theorem least_state_count_theta (feasible : ℕ → ℕ → Prop)
    (hupper : ∃ A : ℕ, ∀ n : ℕ, feasible n (A*(n+1)+1))
    (hlower : ∀ m : ℕ → ℕ, (∀ n, feasible n (m n)) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (m n : ℝ)) :
    ∃ s : ℕ → ℕ, (∀ n, IsLeast {m | feasible n m} (s n)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ C * n := by
  classical
  obtain ⟨A, hA⟩ := hupper
  have exists_feasible (n : ℕ) : ∃ m, feasible n m := ⟨_, hA n⟩
  let s (n : ℕ) := Nat.find (exists_feasible n)
  have hs (n : ℕ) : feasible n (s n) := Nat.find_spec (exists_feasible n)
  have hmin (n m : ℕ) (hm : feasible n m) : s n ≤ m := Nat.find_min' (exists_feasible n) hm
  obtain ⟨c, hc, hlow⟩ := hlower s hs
  refine ⟨s, fun n => ⟨hs n, fun m hm => hmin n m hm⟩,
    c, 2*(A : ℝ)+1, hc, by positivity, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  refine ⟨hn, ?_⟩
  have hposR : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hbound : (s n : ℝ) ≤ (A : ℝ) * ((n : ℝ)+1)+1 := by
    exact_mod_cast hmin n (A*(n+1)+1) (hA n)
  have hmul := mul_le_mul_of_nonneg_left
    (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith) (Nat.cast_nonneg A)
  linarith

end MO338447

end

/- CompiledOutputMass.lean -/
section

open Turing

namespace MO338447

/-- Each mark on an output stack contributes a distinct nonblank position to
its properly encoded tape, regardless of the contents of the other stacks. -/
theorem compiled_replicate_nonblank_positions {K Ω : Type} [DecidableEq K] [Inhabited Ω]
    {Γ : K → Type} {w : ℕ} (enc : TM2to1.Γ' K Γ → List.Vector Bool w)
    (dec : List.Vector Bool w → TM2to1.Γ' K Γ)
    (enc0 : enc default = List.Vector.replicate w false) (encdec : ∀ a, dec (enc a) = a)
    (f : PointedMap Bool Ω) (hf : f true ≠ default)
    (L : ListBlank (∀ j, Option (Γ j))) (k : K) (r : ℕ) (a : Γ k)
    (hL : L.map (proj k) = ListBlank.mk ((List.replicate r a).map some).reverse) :
    ∃ I : Finset ℕ, I.card = r ∧
      ∀ i ∈ I, ((encodeBlank enc enc0 (TM2to1.addBottom L)).map f).nth i ≠ default := by
  classical
  have hsymbol (i : Fin r) : (TM2to1.addBottom L).nth i ≠ default := by
    have hsome : ((TM2to1.addBottom L).nth i).2 k = some a := by
      rw [TM2to1.addBottom_nth_snd, ← proj_map_nth, hL]
      simp only [List.map_replicate, List.reverse_replicate, ListBlank.nth_mk]
      have hi : i.val < (List.replicate r (some a)).length := by simp
      rw [List.getI_eq_getElem _ hi, List.getElem_replicate]
    intro hz
    rw [hz] at hsome
    cases hsome
  have hbit (i : Fin r) : ∃ j : Fin w,
      (enc ((TM2to1.addBottom L).nth i)).get j = true := by
    by_contra! hbad
    have henc : enc ((TM2to1.addBottom L).nth i) = enc default := by
      rw [enc0]
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_replicate]
      cases h : (enc ((TM2to1.addBottom L).nth i)).get j
      · rfl
      · exact (hbad j h).elim
    apply hsymbol i
    simpa only [encdec] using congrArg dec henc
  choose j hj using hbit
  let pos (i : Fin r) := i.val * w + (j i).val
  have hpos (i i' : Fin r) (hlt : i.val < i'.val) : pos i < pos i' := by
    have hmul : (i.val + 1) * w ≤ i'.val * w := Nat.mul_le_mul_right _ hlt
    have hjlt := (j i).isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp [pos]
    omega
  have hinj : Function.Injective pos := by
    intro i i' he
    apply Fin.ext
    rcases lt_trichotomy i.val i'.val with hlt | h | hgt
    · exact (ne_of_lt (hpos i i' hlt) he).elim
    · exact h
    · exact (ne_of_lt (hpos i' i hgt) he.symm).elim
  refine ⟨Finset.univ.map ⟨pos, hinj⟩, by simp, ?_⟩
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
  change ((encodeBlank enc enc0 (TM2to1.addBottom L)).map f).nth (pos i) ≠ default
  rw [ListBlank.nth_map]
  change f ((encodeBlank enc enc0 (TM2to1.addBottom L)).nth (i.val * w + (j i).val)) ≠ default
  rw [encodedBlock_get, hj]
  exact hf

end MO338447

end

/- BlankBootstrap.lean -/
section

open Turing StateTransition

namespace MO338447

private def bootstrapOps {Γ : Type} : List Γ → List (TM0.Stmt Γ)
  | [] => []
  | a :: as => [.write a, .move .right] ++ bootstrapOps as ++ [.move .left]

private theorem bootstrapOps_length {Γ : Type} (word : List Γ) :
    (bootstrapOps word).length = 3 * word.length := by
  induction word with
  | nil => rfl
  | cons a as ih =>
    simp only [bootstrapOps, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private def tapeInstr {Γ : Type} [Inhabited Γ] (T : Tape Γ) : TM0.Stmt Γ → Tape Γ
  | .move d => T.move d
  | .write a => T.write a

private theorem bootstrapOps_run {Γ : Type} [Inhabited Γ] (word : List Γ) (L : ListBlank Γ) :
    (bootstrapOps word).foldl tapeInstr (Tape.mk' L (ListBlank.mk [])) =
      Tape.mk' L (ListBlank.mk word) := by
  induction word generalizing L with
  | nil => rfl
  | cons a as ih =>
    simp only [bootstrapOps, List.foldl_append, List.foldl_cons, List.foldl_nil, tapeInstr]
    rw [Tape.write_mk', ListBlank.tail_mk, List.tail_nil, Tape.move_right_mk',
      ListBlank.head_cons, ListBlank.tail_cons, ih, Tape.move_left_mk',
      ListBlank.tail_cons, ListBlank.head_cons, ListBlank.cons_mk]

private abbrev BootLabel {Γ Λ : Type} (word : List Γ) :=
  Fin ((bootstrapOps word).length + 1) ⊕ Λ

private instance {Γ Λ : Type} (word : List Γ) :
    Inhabited (BootLabel (Λ := Λ) word) := Sum.inhabitedLeft

/-- Write and rewind a fixed input before running the supplied single-tape machine. -/
private def bootstrapMachine {Γ Λ : Type} [Inhabited Λ] (word : List Γ)
    (M : TM0.Machine Γ Λ) : TM0.Machine Γ (BootLabel (Λ := Λ) word)
  | .inl i, a =>
    if h : i.val < (bootstrapOps word).length then
      some (.inl ⟨i.val + 1, by omega⟩, (bootstrapOps word)[i.val])
    else
      some (.inr default, .write a)
  | .inr q, a => (M q a).map fun (q', op) => (.inr q', op)

private def bootstrapCfg {Γ Λ : Type} [Inhabited Γ] (word : List Γ) (c : TM0.Cfg Γ Λ) :
    TM0.Cfg Γ (BootLabel (Λ := Λ) word) :=
  ⟨.inr c.q, c.Tape⟩

private theorem bootstrap_reaches_from {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) (i : ℕ)
    (hi : i < (bootstrapOps word).length + 1) (T : Tape Γ) :
    Reaches (TM0.step (bootstrapMachine word M)) ⟨.inl ⟨i, hi⟩, T⟩
      ⟨.inr default, ((bootstrapOps word).drop i).foldl tapeInstr T⟩ := by
  by_cases h : i < (bootstrapOps word).length
  · have hstep :
        (⟨.inl ⟨i + 1, by omega⟩, tapeInstr T ((bootstrapOps word)[i])⟩ :
          TM0.Cfg Γ (BootLabel (Λ := Λ) word)) ∈
          TM0.step (bootstrapMachine word M) ⟨.inl ⟨i, hi⟩, T⟩ := by
      simp only [TM0.step, bootstrapMachine, dif_pos h, Option.map_some,
        Option.mem_def, Option.some.injEq]
      cases (bootstrapOps word)[i] <;> rfl
    rw [List.drop_eq_getElem_cons h, List.foldl_cons]
    exact Relation.ReflTransGen.head hstep
      (bootstrap_reaches_from word M (i + 1) (by omega) _)
  · rw [List.drop_of_length_le (by omega), List.foldl_nil]
    exact Relation.ReflTransGen.single (by
      simp [TM0.step, bootstrapMachine, h])
termination_by (bootstrapOps word).length - i
decreasing_by omega

private theorem bootstrap_reaches {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) :
    Reaches (TM0.step (bootstrapMachine word M)) (TM0.init [])
      (bootstrapCfg word (TM0.init word)) := by
  change Reaches (TM0.step (bootstrapMachine word M))
    ⟨.inl ⟨0, by omega⟩, Tape.mk' (ListBlank.mk []) (ListBlank.mk [])⟩
    ⟨.inr default, Tape.mk' (ListBlank.mk []) (ListBlank.mk word)⟩
  simpa only [List.drop_zero, bootstrapOps_run] using
    bootstrap_reaches_from word M 0 (by omega) (Tape.mk' (ListBlank.mk []) (ListBlank.mk []))

private theorem bootstrap_step_engine {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) :
    TM0.step (bootstrapMachine word M) (bootstrapCfg word a) =
      (TM0.step M a).map (bootstrapCfg word) := by
  obtain ⟨q, T⟩ := a
  cases h : M q T.head with
  | none => simp [TM0.step, bootstrapMachine, bootstrapCfg, h]
  | some p =>
    obtain ⟨q', op⟩ := p
    simp [TM0.step, bootstrapMachine, bootstrapCfg, h]

private theorem bootstrap_respects {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) :
    Respects (TM0.step M) (TM0.step (bootstrapMachine word M)) (fun a b => bootstrapCfg word a = b) := by
  rintro a _ rfl
  rw [bootstrap_step_engine]
  cases h : TM0.step M a with
  | none => rfl
  | some b =>
    exact ⟨_, rfl, Relation.TransGen.single (by rw [bootstrap_step_engine, h]; rfl)⟩

private theorem bootstrap_eval {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) :
    TM0.eval (bootstrapMachine word M) [] = TM0.eval M word := by
  have h := bootstrap_respects word M
  ext out
  simp only [TM0.eval, reaches_eval (bootstrap_reaches word M), Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, rfl, hb⟩ := tr_eval_rev h (show bootstrapCfg word (TM0.init word) = _ from rfl) hc
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, rfl, hc⟩ := tr_eval h
      (show bootstrapCfg word (TM0.init word) = bootstrapCfg word (TM0.init word) from rfl) hb
    exact ⟨_, hc, rfl⟩

private theorem bootstrap_supports {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (word : List Γ) (M : TM0.Machine Γ Λ) (S : Finset Λ)
    (hS : TM0.Supports M (S : Set Λ)) :
    TM0.Supports (bootstrapMachine word M)
      ((Finset.univ.disjSum S : Finset (BootLabel (Λ := Λ) word)) : Set (BootLabel (Λ := Λ) word)) := by
  constructor
  · change Sum.inl (default : Fin ((bootstrapOps word).length + 1)) ∈ Finset.univ.disjSum S
    exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
  · intro q a q' op hstep hq
    change q ∈ Finset.univ.disjSum S at hq
    change q' ∈ Finset.univ.disjSum S
    cases q with
    | inl i =>
      by_cases hi : i.val < (bootstrapOps word).length
      · simp only [bootstrapMachine, dif_pos hi, Option.mem_def, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rw [← hstep.1]
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
      · simp only [bootstrapMachine, dif_neg hi, Option.mem_def, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rw [← hstep.1]
        exact Finset.inr_mem_disjSum.mpr hS.1
    | inr q =>
      obtain ⟨⟨r, cmd⟩, hr, he⟩ := Option.mem_map.mp hstep
      change (Sum.inr r, cmd) = (q', op) at he
      have hq' : Sum.inr r = q' := congrArg Prod.fst he
      rw [← hq']
      exact Finset.inr_mem_disjSum.mpr
        (hS.2 hr (Finset.inr_mem_disjSum.mp hq))

/-- Initialize a supported single-tape machine on a fixed word while starting on a
genuinely blank tape. The exact partial output is preserved, including divergence. -/
theorem tm0_blank_bootstrap {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (word : List Γ) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) :
    ∃ (Λ' : Type) (_ : Inhabited Λ') (P : TM0.Machine Γ Λ') (S' : Finset Λ'),
      TM0.Supports P (S' : Set Λ') ∧ S'.card = S.card + 3 * word.length + 1 ∧
        TM0.eval P [] = TM0.eval M word := by
  refine ⟨BootLabel (Λ := Λ) word, inferInstance, bootstrapMachine word M,
    Finset.univ.disjSum S, bootstrap_supports word M S hs, ?_, bootstrap_eval word M⟩
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, bootstrapOps_length]
  omega

private theorem blank_bootstrap_binary_supports {Λ : Type} [Inhabited Λ]
    (P : TM0.Machine Bool Λ) (S : Set Λ) (hs : TM0.Supports P S) :
    TM0.Supports (binaryToAlphabet P) S := by
  refine ⟨hs.1, ?_⟩
  intro q a q' op hq hmem
  change (q', op) ∈ (P q (readBinarySymbol a)).map
    (Prod.map id (TM0.Stmt.map binarySymbol)) at hq
  obtain ⟨⟨r, cmd⟩, hr, he⟩ := Option.mem_map.mp hq
  have hstate : r = q' := congrArg Prod.fst he
  rw [← hstate]
  exact hs.2 hr hmem

/-- Run an initialized binary program from a blank tape in the same ternary
alphabet used by the halting problem. The recoding uses no additional states. -/
theorem tm0_blank_bootstrap_ternary {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Bool Λ) (word : List Bool) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) :
    ∃ (Λ' : Type) (_ : Inhabited Λ') (P : TM0.Machine Alphabet Λ') (S' : Finset Λ'),
      TM0.Supports P (S' : Set Λ') ∧ S'.card = S.card + 3 * word.length + 1 ∧
        TM0.eval P [] = (TM0.eval M word).map (ListBlank.map binarySymbol) := by
  obtain ⟨Λ', inst, P, U, hU, hcard, hP⟩ := tm0_blank_bootstrap M word S hs
  refine ⟨Λ', inst, binaryToAlphabet P, U, blank_bootstrap_binary_supports P U hU, hcard, ?_⟩
  have h := binaryToAlphabet_eval P []
  rw [List.map_nil, hP] at h
  exact h

end MO338447

end

/- CompiledBlankPrinter.lean -/
section

open Turing

namespace MO338447

/-- Compile a supported stack printer into the same ternary single-tape model
used to define the champion. Its blank tape needs just one encoded bottom
marker, and distinct printed stack cells give distinct nonblank tape positions. -/
theorem compile_blank_support
    {K Λ σ : Type} {Γ : K → Type}
    [DecidableEq K] [Fintype K] [∀ k, Fintype (Γ k)]
    [Inhabited Λ] [Inhabited σ] [Fintype σ] {w : ℕ}
    (enc : TM2to1.Γ' K Γ → List.Vector Bool w)
    (dec : List.Vector Bool w → TM2to1.Γ' K Γ)
    (enc0 : enc default = List.Vector.replicate w false) (encdec : ∀ a, dec (enc a) = a)
    (P : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (b : ℕ)
    (hs : TM2.Supports P S) (hb : ∀ q ∈ S, stackStatementSize (P q) ≤ b)
    (k : K) (r : ℕ) (mark : Γ k) (hout : List.replicate r mark ∈ TM2.eval P k []) :
    ∃ (Λ' : Type) (_ : Inhabited Λ') (M : TM0.Machine Alphabet Λ') (S' : Finset Λ')
        (output : ListBlank Alphabet) (I : Finset ℕ),
      TM0.Supports M (S' : Set Λ') ∧
      S'.card ≤
        (S.card * (2 * b + 1) * (Fintype.card (TM2to1.Γ' K Γ) * (b + 10) + 1) *
          alphabetStatementBound w (b + 10) + 1) * Fintype.card σ + 3 * w + 1 ∧
      output ∈ TM0.eval M [] ∧ I.card = r ∧
      ∀ i ∈ I, output.nth i ≠ default := by
  let T := TM2to1.tr P
  let Q := TM1to1.tr enc dec T
  let U := TM2to1.trSupp P S
  let V := TM1to1.trSupp T U
  let W := TM1to0.trStmts Q V
  let word := (TM2to1.trInit k ([] : List (Γ k))).flatMap fun a => (enc a).toList
  have hW := TM1to0.tr_supports Q (TM1to1.tr_supports enc dec T (TM2to1.tr_supports P hs))
  have hinit : TM2to1.trInit k ([] : List (Γ k)) = [(true, fun _ => none)] := rfl
  have hw : word.length = w := by
    change ((TM2to1.trInit k ([] : List (Γ k))).flatMap fun a => (enc a).toList).length = w
    rw [hinit]
    change ((enc ((true, fun _ => none) : TM2to1.Γ' K Γ)).toList ++ []).length = w
    rw [List.append_nil, List.Vector.toList_length]
  obtain ⟨L, hL, hbin⟩ := stack_binary_tm0_evaluates enc dec enc0 encdec P k [] hout
  obtain ⟨Λ', inst, M, S', hS', hcard, hE⟩ :=
    tm0_blank_bootstrap_ternary (TM1to0.tr Q) word W hW
  let output := (encodeBlank enc enc0 (TM2to1.addBottom L)).map binarySymbol
  obtain ⟨I, hI, hmass⟩ :=
    compiled_replicate_nonblank_positions enc dec enc0 encdec binarySymbol
      (by decide) L k r mark hL
  refine ⟨Λ', inst, M, S', output, I, hS', ?_, ?_, hI, hmass⟩
  · rw [hcard, hw]
    have hbcard := tm2_binary_tm0_card_support_le enc dec P S b hb
    exact Nat.add_le_add_right (Nat.add_le_add_right hbcard _) _
  · rw [hE]
    exact (Part.mem_map_iff _).mpr ⟨_, hbin, rfl⟩

end MO338447

end

/- LowerMain.lean -/
section

open Turing Turing.PartrecToTM2 Filter
open MO338447.LowerController

namespace MO338447

set_option maxHeartbeats 700000 in
/-- For any fixed block format, supplying an exact decider requires a number of
states bounded below by a linear function of the input state bound. -/
theorem uniform_lower_size {w : ℕ}
    (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) :
    ∃ A B C : ℕ, ∀ n m (D : BlankMachine m), CorrectOracle n D enc dec →
      n + 1 < A * (m + 1) + B * (Nat.log2 (n + 1) + 1) + C := by
  obtain ⟨c, hc⟩ := exists_driverTM2 enc
  obtain ⟨u, e, d, he, hd⟩ := TM1to1.exists_enc_dec (Γ := InterpreterTapeSymbol)
  let b := lowerInitBound w c
  let a := Fintype.card InterpreterTapeSymbol
  let r := Fintype.card WorkRegisters
  let o := (codeSupp c Cont'.halt).card + 16
  let A := lowerCompiledMultiplier a r b u
  let C := lowerCompiledOffset a r b u o
  refine ⟨A,A,C,?_⟩
  intro n m D hD
  letI := lowerInitInhabited (Λ := Fin (m+1)) n
  have hout := lowerInit_evaluates n D enc dec c hD hc
  obtain ⟨Λ, hΛ, M, S, output, I, hs, hcard, hrun, hI, hcells⟩ :=
    compile_blank_support e d he hd (lowerInit n D dec c)
      (lowerInitSupport n (Fin (m+1)) c) b (lowerInit_supports n D dec c)
      (lowerInit_size_le n D dec c) (.inl .input) _ Γ'.cons hout
  letI := hΛ
  have hforce := champion_output_positions_force_support n M S hs hrun I
    (by rw [hI]; exact Nat.le_succ _) hcells
  have hslots : (lowerInitSupport n (Fin (m+1)) c).card ≤ m+1 + Nat.log2 (n+1) + o := by
    simpa only [Fintype.card_fin, o] using lowerInitSupport_card_bound n (Fin (m+1)) c
  exact hforce.trans_le (compiledSupport_card_le_affine a r b u o hslots hcard)


/-- In the standard ternary single-tape machine model, for one fixed explicit
input and output format the minimum number of states is of order `n`. -/
theorem ternary_halting_state_count_theta :
    ∃ (w : ℕ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
      (dec : List.Vector Bool w → InterpreterTapeSymbol),
      enc default = List.Vector.replicate w false ∧ (∀ a, dec (enc a) = a) ∧
      ∃ s : ℕ → ℕ, (∀ n, IsLeast {m | feasibleTernarySize enc dec n m} (s n)) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ C * n := by
  obtain ⟨w,enc,dec,C,he,hd,hup⟩ := exists_linear_state_ternary_decider
  refine ⟨w,enc,dec,he,hd,?_⟩
  apply least_state_count_theta (feasibleTernarySize enc dec)
  · refine ⟨C, fun n => ⟨C*(n+1),rfl,?_⟩⟩
    exact hup n
  · obtain ⟨A,B,B',hlow⟩ := uniform_lower_size enc dec
    intro m hm
    apply linear_state_of_size_inequality A B B' m
    intro n
    obtain ⟨q,hq,D,hD⟩ := hm n
    rw [← hq]
    exact hlow n q D hD

end MO338447

end

theorem OMA.solution : type_of% @OMA.S_mo_338447.main :=
  MO338447.ternary_halting_state_count_theta
