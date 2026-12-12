import Mathlib

/-!
# State complexity of bounded blank-tape halting

Source: https://mathoverflow.net/questions/338447/halting-problem-for-bounded-length-programs
Credit: @treybeathard-jpg

For each size bound, the decider is chosen separately and takes as input the
description of any machine with at most that many states. The described machine
runs on a blank, two-sided binary tape. We use Mathlib's TM0 machine model.
A designated halt configuration of the decider supplies its Boolean answer.

The decider has a fixed finite tape alphabet, with a marked input track and
a binary work track. The alphabet is independent of the size bound. Allowing
such a fixed alphabet has only constant-factor state overhead compared with
a binary-tape implementation under fixed block encoding.

The two assertions say that the minimum state count is of order n, which in
particular rules out the proposed exponential lower bound.
-/

namespace OMA.S_mo_338447

open Turing

/-- The low bits of a target state. Width exceeds log₂ of any valid label. -/
def stateCode {n : ℕ} (q : Fin n) : List Bool :=
  List.ofFn (fun i : Fin (Nat.log 2 n + 1) => q.val.testBit i.val)

def stepCode {n : ℕ} : Option (Fin n × TM0.Stmt Bool) → List Bool
  | none => List.replicate (Nat.log 2 n + 1) false ++ [false, false, false]
  | some (q, .move .left) => stateCode q ++ [true, false, false]
  | some (q, .move .right) => stateCode q ++ [true, false, true]
  | some (q, .write b) => stateCode q ++ [true, true, b]

def rowCode {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) (q : Fin n) : List Bool :=
  stepCode (M q false) ++ stepCode (M q true)

/-- Mark every bit with a preceding one and add a final one so that two blank
symbols in a row unambiguously signal the outside of the occupied block. -/
def markBits : List Bool → List Bool
  | [] => [true]
  | b :: l => true :: b :: markBits l

def encode (n : ℕ) [NeZero n] (M : TM0.Machine Bool (Fin n)) : List Bool :=
  markBits (List.replicate n true ++ false :: (List.ofFn (rowCode M)).flatten)

def StopsBy {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) (N : ℕ) : Prop :=
  ((fun x : Option (TM0.Cfg Bool (Fin n)) => x.bind (TM0.step M))^[N]
    (some (TM0.init []))).isNone = true

def Halts {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) : Prop :=
  (TM0.eval M []).Dom


abbrev InputTrack := Option (Option Bool)

def markedInput (w : List Bool) : List (InputTrack × Bool) :=
  (some none, false) :: w.map (fun b => (some (some b), false))

def Answers {Q : Type} [Inhabited Q] (D : TM0.Machine (InputTrack × Bool) Q)
    (T : Tape (InputTrack × Bool)) (A : Prop) : Prop :=
  ∃ c ∈ StateTransition.eval (TM0.step D) ⟨default, T⟩, (c.Tape.head.2 = true ↔ A)

def DecidesUpTo {Q : Type} [Inhabited Q] (D : TM0.Machine (InputTrack × Bool) Q)
    (n : ℕ) : Prop :=
  ∀ (k : ℕ) [NeZero k], k ≤ n → ∀ M : TM0.Machine Bool (Fin k),
    Answers D (Tape.mk₁ (markedInput (encode k M))) (Halts M)

def LinearUpper : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ (Q : Type) (hq : Fintype Q) (hqi : Inhabited Q)
      (D : @TM0.Machine (InputTrack × Bool) Q hqi),
      @Fintype.card Q hq ≤ C * n ∧ DecidesUpTo D n

def LinearLower : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n ≥ N,
    ∀ (Q : Type) [Fintype Q] [Inhabited Q] (D : TM0.Machine (InputTrack × Bool) Q),
      DecidesUpTo D n → n ≤ C * Fintype.card Q


/-! Descriptions of the tape interfaces used in the machine construction. -/

def secondTrack (Γ : Type*) [Inhabited Γ] : PointedMap (Γ × Bool) Bool :=
  ⟨Prod.snd, rfl⟩

def printerAction {Γ : Type*} (x : Γ) : TM0.Stmt Bool → TM0.Stmt (Γ × Bool)
  | .move d => .move d
  | .write b => .write (x, b)

/-- Run a printer on the second track, then start the evaluator on the resulting tape. -/
def trackProgram {Γ PS US : Type*} [Inhabited PS] [Inhabited US]
    (P : TM0.Machine Bool PS) (U : TM0.Machine (Γ × Bool) US) :
    TM0.Machine (Γ × Bool) (US ⊕ PS) :=
  fun q a => match q with
    | .inr p => match P p a.2 with
      | none => some (.inl default, .write a)
      | some (p', act) => some (.inr p', printerAction a.1 act)
    | .inl u => (U u a).map fun (u', act) => (.inl u', act)

/-- The first tracks agree in absolute coordinates up to a shift of the head. -/
def FirstTrackShift {Γ : Type*} [Inhabited Γ] (T₀ T₁ : Tape (Γ × Bool)) : Prop :=
  ∃ k : ℤ, ∀ i : ℤ, (T₁.nth i).1 = (T₀.nth (i + k)).1

def liftEvaluator {Γ PS US : Type*} [Inhabited Γ] (c : TM0.Cfg (Γ × Bool) US) :
    TM0.Cfg (Γ × Bool) (US ⊕ PS) := ⟨Sum.inl c.q, c.Tape⟩

/-- A blank binary tape is used to print a bit string. Only an integer shift
from the canonical finite block is allowed at the end. -/
def PrintedWord (w : List Bool) (T : Tape Bool) : Prop :=
  ∃ d : ℤ, ∀ j : ℤ, T.nth j = (Tape.mk₁ w).nth (j + d)

/-- The fixed evaluator reads the two shifted marked codes, runs the clock to
count its stopping time, and checks whether the input halts within that budget. -/
def InterpretsClock {Q : Type} [Inhabited Q] (U : TM0.Machine (InputTrack × Bool) Q) : Prop :=
  ∀ {n k : ℕ} [NeZero n] [NeZero k]
    (B : TM0.Machine Bool (Fin n)) (M : TM0.Machine Bool (Fin k))
    (N : ℕ) (T : Tape (InputTrack × Bool)), StopsBy B N →
    (∀ j < N, ¬ StopsBy B j) →
    FirstTrackShift (Tape.mk₁ (markedInput (encode k M))) T →
    PrintedWord (encode n B) (T.map (secondTrack InputTrack)) →
    Answers U T (StopsBy M N)

def padMachine {k n : ℕ} [NeZero k] [NeZero n] (hkn : k ≤ n)
    (M : TM0.Machine Bool (Fin k)) : TM0.Machine Bool (Fin n) :=
  fun q a => if h : q.val < k then
      (M ⟨q.val,h⟩ a).map fun (p, act) => (Fin.castLE hkn p, act)
    else none

def padConfig {k n : ℕ} (hkn : k ≤ n) (c : TM0.Cfg Bool (Fin k)) :
    TM0.Cfg Bool (Fin n) := ⟨Fin.castLE hkn c.q, c.Tape⟩

theorem main : LinearUpper ∧ LinearLower := by
  sorry

end OMA.S_mo_338447
