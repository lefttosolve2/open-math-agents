import OMAReductions.R_Erdos78_erdos_78_R3
import Mathlib

/-!
# Polynomial-time parity of two bit strings

The machine prepares both encoded inputs, runs two copies of the given machine, and
scans the output stacks together, toggling a bit whenever both payload bits are true.
-/

namespace OMA.Proof_Erdos78_R3_H2

open BitstringEncoding Computability ComplexityTheory StateTransition Turing

private def oneStep {α : Type} {step : α → Option α} {a b : α}
    (h : step a = some b) : EvalsToInTime step a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def thenRun {α : Type} {step : α → Option α} {a b c : α} {m n : ℕ}
    (h₁ : EvalsToInTime step a (some b) m) (h₂ : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (n + m) :=
  EvalsToInTime.trans step m n a b (some c) h₁ h₂

private def extendTime {α : Type} {step : α → Option α} {a b : α} {m n : ℕ}
    (h : EvalsToInTime step a (some b) m) (hle : m ≤ n) : EvalsToInTime step a (some b) n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private lemma mono_eval (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

-- A per-stack version of the push bound in proofs/Erdos78.erdos_78.R1.H2.lean.
private def pushes {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private lemma step_stack_length {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) (i : K) :
    ((TM2.stepAux q v s).stk i).length ≤ (s i).length + pushes q := by
  induction q generalizing v s with
  | push k f q ih =>
    have h := ih v (Function.update s k (f v :: s k))
    by_cases e : i = k
    · subst i
      simp only [Function.update_self, List.length_cons] at h
      simp only [TM2.stepAux, pushes]
      omega
    · rw [Function.update_of_ne e] at h
      simp only [TM2.stepAux, pushes]
      omega
  | peek k f q ih => exact ih (f v (s k).head?) s
  | pop k f q ih =>
    have h := ih (f v (s k).head?) (Function.update s k (s k).tail)
    simp only [TM2.stepAux, pushes]
    by_cases e : i = k
    · subst i
      rw [Function.update_self] at h
      have htail : (s k).tail.length ≤ (s k).length := by cases s k <;> simp
      omega
    · rwa [Function.update_of_ne e] at h
  | load f q ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases e : f v
    · simpa only [TM2.stepAux, pushes, e, Bool.cond_false] using
        (ihr v s).trans (Nat.add_le_add_left (le_max_right (pushes q) (pushes r)) _)
    · simpa only [TM2.stepAux, pushes, e, Bool.cond_true] using
        (ihq v s).trans (Nat.add_le_add_left (le_max_left (pushes q) (pushes r)) _)
  | goto => simp [pushes]
  | halt => simp [pushes]

private def pushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => pushes (tm.m l)

private lemma stack_length_le (tm : FinTM2) (i : tm.K) (n : ℕ) (a b : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some a) = some b) :
    (b.stk i).length ≤ (a.stk i).length + pushBound tm * n := by
  induction n generalizing b with
  | zero =>
    have : a = b := Option.some.inj h
    subst b
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (flip bind tm.step)^[n] (some a) with
    | none =>
      rw [he] at h
      cases h
    | some c =>
      have hc := ih c he
      rw [he] at h
      change tm.step c = some b at h
      rcases c with ⟨l, v, s⟩
      cases l with
      | none => cases h
      | some l =>
        change some (TM2.stepAux (tm.m l) v s) = some b at h
        have := Option.some.inj h
        subst b
        have hstep := step_stack_length (tm.m l) v s i
        have hp : pushes (tm.m l) ≤ pushBound tm := by
          let _ := tm.ΛFin
          exact Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)
        rw [Nat.mul_succ]
        change (s i).length ≤ _ at hc
        omega

private lemma output_length_le {tm : FinTM2} {input : List (tm.Γ tm.k₀)}
    {output : List (tm.Γ tm.k₁)} {n : ℕ} (h : TM2OutputsInTime tm input (some output) n) :
    output.length ≤ input.length + pushBound tm * n := by
  have hl := stack_length_le tm tm.k₁ h.steps (initList tm input) (haltList tm output)
    h.evals_in_steps
  have hi (k : tm.K) : ((initList tm input).stk k).length ≤ input.length := by
    by_cases e : k = tm.k₀
    · subst k
      simp [initList]
    · simp [initList, e]
  simp only [haltList] at hl
  exact hl.trans (Nat.add_le_add (hi _) (Nat.mul_le_mul_left _ h.steps_le_m))

private abbrev Witness (f : List Bool × ℕ → List Bool) :=
  TM2ComputableInPolyTime (bitEncode (α := List Bool × ℕ)) (bitEncode (α := List Bool)) f

private inductive Phase
  | copyCommon | first | second | restore : Bool → Phase | parity
  deriving DecidableEq, Fintype

-- The outer stacks store the input and the two reversed arguments.
private abbrev Key (tm : FinTM2) := Option Bool ⊕ (Bool × tm.K)

private abbrev Alphabet (tm : FinTM2) : Key tm → Type
  | .inl _ => Bool
  | .inr p => tm.Γ p.2

private abbrev Label (tm : FinTM2) := Phase ⊕ (Bool × tm.Λ)
private abbrev State (tm : FinTM2) := tm.σ × Bool × Option Bool × Option Bool
private abbrev Stmt (tm : FinTM2) := TM2.Stmt (Alphabet tm) (Label tm) (State tm)

private def initial (tm : FinTM2) (parity : Bool) : State tm :=
  (tm.initialState, parity, none, none)

private def runLabel (tm : FinTM2) (b : Bool) : Label tm := .inr (b, tm.main)

private def afterRun (tm : FinTM2) (b : Bool) : Label tm :=
  if b then .inl .parity else runLabel tm true

-- The simulation lifts statements as in proofs/Erdos78.erdos_78.variants.li.R1.H2.lean.
private def liftStmt (tm : FinTM2) (b : Bool) : tm.Stmt → Stmt tm
  | .push k f q => .push (.inr (b, k)) (fun v => f v.1) (liftStmt tm b q)
  | .peek k f q => .peek (.inr (b, k)) (fun v o => (f v.1 o, v.2)) (liftStmt tm b q)
  | .pop k f q => .pop (.inr (b, k)) (fun v o => (f v.1 o, v.2)) (liftStmt tm b q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt tm b q)
  | .branch f q r => .branch (fun v => f v.1) (liftStmt tm b q) (liftStmt tm b r)
  | .goto f => .goto fun v => .inr (b, f v.1)
  | .halt => .goto fun _ => afterRun tm b

private def popA {tm : FinTM2} (k : Key tm) (decode : Alphabet tm k → Bool) (q : Stmt tm) :
    Stmt tm :=
  .pop k (fun v o => (v.1, v.2.1, o.map decode, v.2.2.2)) q

private def popB {tm : FinTM2} (k : Key tm) (decode : Alphabet tm k → Bool) (q : Stmt tm) :
    Stmt tm :=
  .pop k (fun v o => (v.1, v.2.1, v.2.2.1, o.map decode)) q

private def discard {tm : FinTM2} (k : Key tm) (q : Stmt tm) : Stmt tm :=
  .pop k (fun v _ => v) q

private def jump {tm : FinTM2} (l : Label tm) : Stmt tm :=
  .load (fun v => (v.1, v.2.1, none, none)) (.goto fun _ => l)

private def pushBoth {tm : FinTM2} (bit : State tm → Bool) (q : Stmt tm) : Stmt tm :=
  .push (.inl (some false)) bit (.push (.inl (some true)) bit q)

private def afterRestore (tm : FinTM2) (b : Bool) : Label tm :=
  if b then runLabel tm false else .inl (.restore true)

private def outerProgram {f : List Bool × ℕ → List Bool} (M : Witness f) :
    Phase → Stmt M.tm
  | .copyCommon =>
      popA (.inl none) id <| .branch (fun v => v.2.2.1.getD false)
        (popA (.inl none) id <| pushBoth (fun _ => true) <|
          pushBoth (fun v => v.2.2.1.getD false) <| jump (.inl .copyCommon))
        (pushBoth (fun _ => false) <| jump (.inl .first))
  | .first =>
      popA (.inl none) id <| .branch (fun v => v.2.2.1.getD false)
        (popA (.inl none) id <| .push (.inl (some false)) (fun v => v.2.2.1.getD false) <|
          jump (.inl .first))
        (jump (.inl .second))
  | .second =>
      popA (.inl none) id <| .branch (fun v => v.2.2.1.isSome)
        (.push (.inl (some true)) (fun v => v.2.2.1.getD false) <| jump (.inl .second))
        (jump (.inl (.restore false)))
  | .restore b =>
      popA (.inl (some b)) id <| .branch (fun v => v.2.2.1.isSome)
        (.push (.inr (b, M.tm.k₀)) (fun v => M.inputAlphabet.symm (v.2.2.1.getD false)) <|
          jump (.inl (.restore b)))
        (jump (afterRestore M.tm b))
  | .parity =>
      let a := Sum.inr (false, M.tm.k₁)
      let b := Sum.inr (true, M.tm.k₁)
      popA a M.outputAlphabet <| popB b M.outputAlphabet <|
        .branch (fun v => v.2.2.1.isSome || v.2.2.2.isSome)
          (popA a M.outputAlphabet <| popB b M.outputAlphabet <| discard a <| discard b <|
            .load (fun v => (v.1, v.2.1 ^^ (v.2.2.1.getD false && v.2.2.2.getD false), none, none))
              (.goto fun _ => .inl .parity))
          (.push (.inl none) (fun v => v.2.1) <| .load (fun _ => initial M.tm false) .halt)

private def program {f : List Bool × ℕ → List Bool} (M : Witness f) :
    Label M.tm → Stmt M.tm
  | .inl p => outerProgram M p
  | .inr (b, l) => liftStmt M.tm b (M.tm.m l)

private abbrev machine {f : List Bool × ℕ → List Bool} (M : Witness f) : FinTM2 :=
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  letI := M.tm.σFin
  { K := Key M.tm
    k₀ := .inl none
    k₁ := .inl none
    Γ := Alphabet M.tm
    Λ := Label M.tm
    main := .inl .copyCommon
    σ := State M.tm
    initialState := initial M.tm false
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := program M }

private abbrev Store (tm : FinTM2) := ∀ k, List (tm.Γ k)

private def layout {tm : FinTM2} (i a b : List Bool) (s t : Store tm) :
    ∀ k, List (Alphabet tm k)
  | .inl none => i
  | .inl (some false) => a
  | .inl (some true) => b
  | .inr (false, k) => s k
  | .inr (true, k) => t k

private def config {f : List Bool × ℕ → List Bool} (M : Witness f)
    (l : Option (Label M.tm)) (p : Bool) (i a b : List Bool) (s t : Store M.tm) :
    (machine M).Cfg :=
  ⟨l, initial M.tm p, layout i a b s t⟩

private def empty {tm : FinTM2} : Store tm := fun _ => []

@[simp] private lemma update_input {tm : FinTM2} (i a b j : List Bool) (s t : Store tm) :
    Function.update (layout i a b s t) (.inl none) j = layout j a b s t := by
  funext k
  rcases k with ((_ | (_ | _)) | ⟨_ | _, k⟩) <;> simp [layout, Function.update]

@[simp] private lemma update_first {tm : FinTM2} (i a b j : List Bool) (s t : Store tm) :
    Function.update (layout i a b s t) (.inl (some false)) j = layout i j b s t := by
  funext k
  rcases k with ((_ | (_ | _)) | ⟨_ | _, k⟩) <;> simp [layout, Function.update]

@[simp] private lemma update_second {tm : FinTM2} (i a b j : List Bool) (s t : Store tm) :
    Function.update (layout i a b s t) (.inl (some true)) j = layout i a j s t := by
  funext k
  rcases k with ((_ | (_ | _)) | ⟨_ | _, k⟩) <;> simp [layout, Function.update]

@[simp] private lemma update_left {tm : FinTM2} (i a b : List Bool) (s t : Store tm)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (layout i a b s t) (.inr (false, k)) l =
      layout i a b (Function.update s k l) t := by
  funext j
  rcases j with ((_ | (_ | _)) | ⟨_ | _, j⟩)
  any_goals solve | simp [layout, Function.update]
  by_cases h : j = k
  · subst j
    simp [layout, Function.update]
  · simp [layout, Function.update, h]

@[simp] private lemma update_right {tm : FinTM2} (i a b : List Bool) (s t : Store tm)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (layout i a b s t) (.inr (true, k)) l =
      layout i a b s (Function.update t k l) := by
  funext j
  rcases j with ((_ | (_ | _)) | ⟨_ | _, j⟩)
  any_goals solve | simp [layout, Function.update]
  by_cases h : j = k
  · subst j
    simp [layout, Function.update]
  · simp [layout, Function.update, h]

private def contents (tm : FinTM2) (k : tm.K) (l : List (tm.Γ k)) : Store tm :=
  Function.update empty k l

@[simp] private lemma contents_self (tm : FinTM2) (k : tm.K) (l : List (tm.Γ k)) :
    contents tm k l k = l :=
  Function.update_self ..

@[simp] private lemma update_contents (tm : FinTM2) (k : tm.K)
    (l l' : List (tm.Γ k)) :
    Function.update (contents tm k l) k l' = contents tm k l' :=
  Function.update_idem ..

@[simp] private lemma contents_nil (tm : FinTM2) (k : tm.K) :
    contents tm k [] = empty :=
  Function.update_eq_self _ _

private lemma init_contents (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk = contents tm tm.k₀ l := by
  funext k
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, contents, h, empty]

private lemma halt_contents (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk = contents tm tm.k₁ l := by
  funext k
  by_cases h : k = tm.k₁
  · subst k
    simp [haltList]
  · simp [haltList, contents, h, empty]

section Machine

variable {f : List Bool × ℕ → List Bool} (M : Witness f)

private lemma start_config (l : List Bool) :
    initList (machine M) l = config M (some (.inl .copyCommon)) false l [] [] empty empty := by
  refine congrArg (fun s => (⟨some (.inl .copyCommon), initial M.tm false, s⟩ :
    (machine M).Cfg)) ?_
  funext k
  rcases k with ((_ | (_ | _)) | ⟨_ | _, k⟩) <;>
    simp [machine, layout, empty]

private lemma end_config (l : List Bool) :
    haltList (machine M) l = config M none false l [] [] empty empty := by
  refine congrArg (fun s => (⟨none, initial M.tm false, s⟩ : (machine M).Cfg)) ?_
  funext k
  rcases k with ((_ | (_ | _)) | ⟨_ | _, k⟩) <;>
    simp [machine, layout, empty]

private lemma outer_step (q : Phase) (p : Bool) (i a b : List Bool) (s t : Store M.tm) :
    (machine M).step (config M (some (.inl q)) p i a b s t) =
      some (TM2.stepAux (outerProgram M q) (initial M.tm p) (layout i a b s t)) :=
  rfl

private abbrev buffering (q : Phase) (i a b : List Bool) :=
  config M (some (.inl q)) false i a b empty empty

private def readPrefix (xs rest a b : List Bool) :
    EvalsToInTime (machine M).step (buffering M .copyCommon (delimit xs ++ rest) a b)
      (some (buffering M .first rest ((delimit xs).reverse ++ a) ((delimit xs).reverse ++ b)))
      (xs.length + 1) := by
  induction xs generalizing a b with
  | nil =>
    apply oneStep
    rw [outer_step]
    simp [outerProgram, popA, pushBoth, jump, config, initial, layout, delimit]
    rfl
  | cons x xs ih =>
    have h : (machine M).step (buffering M .copyCommon (delimit (x :: xs) ++ rest) a b) =
        some (buffering M .copyCommon (delimit xs ++ rest) (x :: true :: a) (x :: true :: b)) := by
      rw [outer_step]
      simp [outerProgram, popA, pushBoth, jump, config, initial, layout, delimit]
      rfl
    simpa [delimit, List.reverse_cons, List.append_assoc] using
      thenRun (oneStep h) (ih (x :: true :: a) (x :: true :: b))

private def readFirst (u rest a b : List Bool) :
    EvalsToInTime (machine M).step (buffering M .first (delimit u ++ rest) a b)
      (some (buffering M .second rest (u.reverse ++ a) b)) (u.length + 1) := by
  induction u generalizing a with
  | nil =>
    apply oneStep
    rw [outer_step]
    simp [outerProgram, popA, jump, config, initial, layout, delimit]
    rfl
  | cons x u ih =>
    have h : (machine M).step (buffering M .first (delimit (x :: u) ++ rest) a b) =
        some (buffering M .first (delimit u ++ rest) (x :: a) b) := by
      rw [outer_step]
      simp [outerProgram, popA, jump, config, initial, layout, delimit]
      rfl
    simpa [List.reverse_cons, List.append_assoc] using thenRun (oneStep h) (ih (x :: a))

private def readSecond (v a b : List Bool) :
    EvalsToInTime (machine M).step (buffering M .second v a b)
      (some (buffering M (.restore false) [] a (v.reverse ++ b))) (v.length + 1) := by
  induction v generalizing b with
  | nil =>
    apply oneStep
    rw [outer_step]
    simp [outerProgram, popA, jump, config, initial, layout]
    rfl
  | cons x v ih =>
    have h : (machine M).step (buffering M .second (x :: v) a b) =
        some (buffering M .second v a (x :: b)) := by
      rw [outer_step]
      simp [outerProgram, popA, jump, config, initial, layout]
      rfl
    simpa [List.reverse_cons, List.append_assoc] using thenRun (oneStep h) (ih (x :: b))

private def restoring (l : Label M.tm) (b : Bool) (src other : List Bool)
    (acc : List (M.tm.Γ M.tm.k₀)) (s : Store M.tm) : (machine M).Cfg :=
  if b then config M (some l) false [] other src s (contents M.tm M.tm.k₀ acc)
  else config M (some l) false [] src other (contents M.tm M.tm.k₀ acc) s

private def restore (b : Bool) (src other : List Bool) (acc : List (M.tm.Γ M.tm.k₀))
    (s : Store M.tm) :
    EvalsToInTime (machine M).step (restoring M (.inl (.restore b)) b src other acc s)
      (some (restoring M (afterRestore M.tm b) b [] other
        (src.reverse.map M.inputAlphabet.symm ++ acc) s)) (src.length + 1) := by
  induction src generalizing acc with
  | nil =>
    apply oneStep
    cases b <;>
      simp only [restoring, Bool.false_eq_true, if_false, if_true, outer_step] <;>
      simp [outerProgram, popA, jump, config, initial, layout] <;> rfl
  | cons x src ih =>
    have h : (machine M).step (restoring M (.inl (.restore b)) b (x :: src) other acc s) =
        some (restoring M (.inl (.restore b)) b src other (M.inputAlphabet.symm x :: acc) s) := by
      cases b <;>
        simp only [restoring, Bool.false_eq_true, if_false, if_true, outer_step] <;>
        simp [outerProgram, popA, jump, config, initial, layout] <;> rfl
    simpa [List.reverse_cons, List.append_assoc] using
      thenRun (oneStep h) (ih (M.inputAlphabet.symm x :: acc))

private def frame {tm : FinTM2} (b : Bool) (active other : Store tm) :
    ∀ k, List (Alphabet tm k) :=
  if b then layout [] [] [] other active else layout [] [] [] active other

@[simp] private lemma frame_active {tm : FinTM2} (b : Bool) (s t : Store tm) (k : tm.K) :
    frame b s t (.inr (b, k)) = s k := by
  cases b <;> rfl

@[simp] private lemma update_frame {tm : FinTM2} (b : Bool) (s t : Store tm)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (frame b s t) (.inr (b, k)) l = frame b (Function.update s k l) t := by
  cases b <;> simp [frame]

private def liftConfig (b : Bool) (other : Store M.tm) (c : M.tm.Cfg) : (machine M).Cfg :=
  ⟨some (c.l.elim (afterRun M.tm b) (fun l => .inr (b, l))), (c.var, false, none, none),
    frame b c.stk other⟩

private lemma lift_stepAux (b : Bool) (other : Store M.tm) (q : M.tm.Stmt)
    (v : M.tm.σ) (s : Store M.tm) :
    TM2.stepAux (liftStmt M.tm b q) (v, false, none, none) (frame b s other) =
      liftConfig M b other (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, frame_active, update_frame]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, frame_active]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, frame_active, update_frame]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ihr _ _
    · exact ihq _ _
  | goto => rfl
  | halt => rfl

private lemma lift_step (b : Bool) (other : Store M.tm) {a c : M.tm.Cfg}
    (h : M.tm.step a = some c) :
    (machine M).step (liftConfig M b other a) = some (liftConfig M b other c) := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (M.tm.m l) v s) = some c at h
    have := Option.some.inj h
    subst c
    exact congrArg some (lift_stepAux M b other (M.tm.m l) v s)

private lemma lift_iterate (b : Bool) (other : Store M.tm) (n : ℕ) {a c : M.tm.Cfg}
    (h : (flip bind M.tm.step)^[n] (some a) = some c) :
    (flip bind (machine M).step)^[n] (some (liftConfig M b other a)) =
      some (liftConfig M b other c) := by
  induction n generalizing c with
  | zero =>
    have := Option.some.inj h
    subst c
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases e : (flip bind M.tm.step)^[n] (some a) with
    | none =>
      rw [e] at h
      cases h
    | some d =>
      rw [e] at h
      rw [ih e]
      exact lift_step M b other h

private def invoke (b : Bool) (other : Store M.tm) {n : ℕ}
    {i : List (M.tm.Γ M.tm.k₀)} {o : List (M.tm.Γ M.tm.k₁)}
    (h : TM2OutputsInTime M.tm i (some o) n) :
    EvalsToInTime (machine M).step
      ⟨some (runLabel M.tm b), initial M.tm false, frame b (contents M.tm M.tm.k₀ i) other⟩
      (some ⟨some (afterRun M.tm b), initial M.tm false,
        frame b (contents M.tm M.tm.k₁ o) other⟩) n := by
  have hr := lift_iterate M b other h.steps h.evals_in_steps
  simp only [liftConfig, init_contents, halt_contents] at hr
  exact ⟨⟨h.steps, hr⟩, h.steps_le_m⟩

private def pairedParity (a b : List Bool) : Bool :=
  (List.zipWith (· && ·) a b).count true % 2 == 1

@[simp] private lemma pairedParity_nil_left (b : List Bool) : pairedParity [] b = false := by
  simp [pairedParity]

@[simp] private lemma pairedParity_nil_right (a : List Bool) : pairedParity a [] = false := by
  simp [pairedParity]

private lemma parity_succ (n : ℕ) : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
  by_cases h : n % 2 = 1
  · have hs : (n + 1) % 2 ≠ 1 := by omega
    simp [h, hs]
  · have hs : (n + 1) % 2 = 1 := by omega
    simp [h, hs]

private lemma pairedParity_cons (x y : Bool) (a b : List Bool) :
    pairedParity (x :: a) (y :: b) = ((x && y) ^^ pairedParity a b) := by
  cases x <;> cases y <;> simp [pairedParity, parity_succ]

private lemma parity_tail (a b : List Bool) (p : Bool) :
    (p ^^ pairedParity a b) =
      ((p ^^ (a.headD false && b.headD false)) ^^ pairedParity a.tail b.tail) := by
  cases a <;> cases b <;> simp [pairedParity_cons]

private def encodedOutput (a : List Bool) : List (M.tm.Γ M.tm.k₁) :=
  (bitEncode a).map M.outputAlphabet.symm

@[simp] private lemma encodedOutput_nil : encodedOutput M [] = [] := rfl

@[simp] private lemma encodedOutput_cons (x : Bool) (a : List Bool) :
    encodedOutput M (x :: a) = M.outputAlphabet.symm true :: M.outputAlphabet.symm x ::
      M.outputAlphabet.symm false :: encodedOutput M a :=
  rfl

@[simp] private lemma empty_apply (tm : FinTM2) (k : tm.K) :
    empty (tm := tm) k = [] :=
  rfl

@[simp] private lemma update_empty (tm : FinTM2) (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (empty (tm := tm)) k l = contents tm k l :=
  rfl

private def scanning (a b : List Bool) (p : Bool) : (machine M).Cfg :=
  config M (some (.inl .parity)) p [] [] []
    (contents M.tm M.tm.k₁ (encodedOutput M a)) (contents M.tm M.tm.k₁ (encodedOutput M b))

private lemma scan_done (p : Bool) :
    (machine M).step (scanning M [] [] p) = some (config M none false [p] [] [] empty empty) := by
  unfold scanning
  rw [outer_step]
  simp [outerProgram, popA, popB, initial, layout, config]
  rfl

private lemma scan_next (a b : List Bool) (p : Bool) (h : a ≠ [] ∨ b ≠ []) :
    (machine M).step (scanning M a b p) =
      some (scanning M a.tail b.tail (p ^^ (a.headD false && b.headD false))) := by
  unfold scanning
  rw [outer_step]
  cases a <;> cases b <;>
    simp_all [outerProgram, popA, popB, discard, initial, layout, config] <;> rfl

private lemma shorter_tails (a b : List Bool) (h : a ≠ [] ∨ b ≠ []) :
    a.tail.length + b.tail.length < a.length + b.length := by
  cases a <;> cases b <;> simp_all
  all_goals omega

private def scan (a b : List Bool) (p : Bool) :
    EvalsToInTime (machine M).step (scanning M a b p)
      (some (config M none false [p ^^ pairedParity a b] [] [] empty empty))
      (a.length + b.length + 1) := by
  by_cases h : a = [] ∧ b = []
  · obtain ⟨rfl, rfl⟩ := h
    simpa using oneStep (scan_done M p)
  · have hne := not_and_or.mp h
    have hstep := oneStep (scan_next M a b p hne)
    have htail := scan a.tail b.tail (p ^^ (a.headD false && b.headD false))
    have hrun := thenRun hstep htail
    rw [← parity_tail a b p] at hrun
    exact extendTime hrun (by have := shorter_tails a b hne; omega)
termination_by a.length + b.length
decreasing_by exact shorter_tails a b hne

private def prepare (x u v : List Bool) :
    EvalsToInTime (machine M).step (initList (machine M) (delimit x ++ (delimit u ++ v)))
      (some (config M (some (runLabel M.tm false)) false [] [] []
        (contents M.tm M.tm.k₀ ((delimit x ++ u).map M.inputAlphabet.symm))
        (contents M.tm M.tm.k₀ ((delimit x ++ v).map M.inputAlphabet.symm))))
      (5 * ((delimit x ++ (delimit u ++ v)).length + 1)) := by
  let d := delimit x
  let a := u.reverse ++ d.reverse
  let b := v.reverse ++ d.reverse
  have hprefix := readPrefix M x (delimit u ++ v) [] []
  simp only [List.append_nil] at hprefix
  have hfirst := readFirst M u v d.reverse d.reverse
  have hsecond := readSecond M v a d.reverse
  have ha : a.reverse = d ++ u := by simp [a, List.reverse_append]
  have hb : b.reverse = d ++ v := by simp [b, List.reverse_append]
  have hrestore₁ := restore M false a b [] empty
  have hrestore₂ := restore M true b [] []
    (contents M.tm M.tm.k₀ ((d ++ u).map M.inputAlphabet.symm))
  simp only [restoring, Bool.false_eq_true, if_false, if_true, contents_nil, ha, hb,
    List.append_nil] at hrestore₁ hrestore₂
  have hrun := thenRun (thenRun (thenRun (thenRun hprefix hfirst) hsecond) hrestore₁) hrestore₂
  rw [start_config]
  refine extendTime hrun ?_
  simp only [a, b, d, List.length_append, List.length_reverse, length_delimit]
  omega

private lemma encodedOutput_length (a : List Bool) :
    (encodedOutput M a).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [encodedOutput_cons, List.length_cons, ih]
    omega

private lemma outputBits_le (x : List Bool × ℕ) {n : ℕ} (h : (bitEncode x).length ≤ n) :
    (f x).length ≤ n + pushBound M.tm * M.time.eval n := by
  have ho := output_length_le (M.outputsFun x)
  change (encodedOutput M (f x)).length ≤
    ((bitEncode x).map M.inputAlphabet.symm).length +
      pushBound M.tm * M.time.eval (bitEncode x).length at ho
  simp only [encodedOutput_length, List.length_map] at ho
  have ht := Nat.mul_le_mul_left (pushBound M.tm) (mono_eval M.time h)
  omega

private noncomputable def pairComputer :
    TM2ComputableInPolyTime (bitEncode (α := List Bool × ℕ × ℕ)) (bitEncode (α := Bool))
      (fun p => pairedParity (f (p.1, p.2.1)) (f (p.1, p.2.2))) where
  tm := machine M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 7 * Polynomial.X + Polynomial.C 6 +
    Polynomial.C 2 * (Polynomial.C (pushBound M.tm + 1) * M.time)
  outputsFun p := by
    rcases p with ⟨s, u, v⟩
    let x := bitEncode s
    let a := bitEncode u
    let b := bitEncode v
    let input := delimit x ++ (delimit a ++ b)
    let n := input.length
    let arg₁ := delimit x ++ a
    let arg₂ := delimit x ++ b
    let out₁ := f (s, u)
    let out₂ := f (s, v)
    have hlen₁ : arg₁.length ≤ n := by
      simp only [arg₁, n, input, List.length_append, length_delimit]
      omega
    have hlen₂ : arg₂.length ≤ n := by
      simp only [arg₂, n, input, List.length_append, length_delimit]
      omega
    have ht₁ := mono_eval M.time hlen₁
    have ht₂ := mono_eval M.time hlen₂
    have ho₁ := outputBits_le M (s, u) hlen₁
    have ho₂ := outputBits_le M (s, v) hlen₂
    have hprep := prepare M x a b
    have hcall₁ := invoke M false (contents M.tm M.tm.k₀ (arg₂.map M.inputAlphabet.symm))
      (M.outputsFun (s, u))
    have hcall₂ := invoke M true (contents M.tm M.tm.k₁ (encodedOutput M out₁))
      (M.outputsFun (s, v))
    have hscan := scan M out₁ out₂ false
    simp only [Bool.false_xor] at hscan
    have hrun := thenRun (thenRun (thenRun hprep hcall₁) hcall₂) hscan
    change EvalsToInTime (machine M).step (initList (machine M) (input.map id))
      (some (haltList (machine M) ([pairedParity out₁ out₂].map id))) _
    rw [List.map_id, List.map_id, end_config]
    refine extendTime hrun ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Nat.add_mul, one_mul]
    change out₁.length + out₂.length + 1 +
      (M.time.eval arg₂.length + (M.time.eval arg₁.length + 5 * (n + 1))) ≤
      7 * n + 6 + 2 * (pushBound M.tm * M.time.eval n + M.time.eval n)
    change out₁.length ≤ n + pushBound M.tm * M.time.eval n at ho₁
    change out₂.length ≤ n + pushBound M.tm * M.time.eval n at ho₂
    omega

end Machine

end OMA.Proof_Erdos78_R3_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R3.H2 := by
  intro f ⟨M⟩
  exact ⟨OMA.Proof_Erdos78_R3_H2.pairComputer M⟩
