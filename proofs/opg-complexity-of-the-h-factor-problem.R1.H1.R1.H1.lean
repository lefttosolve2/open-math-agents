import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1

-- Credit: @dywsy21

/-!
## A polynomial-time CNF to tripartite graph transducer

The program uses a finite collection of stacks. The compiler below represents
control flow by the finitely many continuations of a structured program. A
bound on its big-step cost gives a polynomial bound on TM2 execution, including
the final halt with all work stacks empty.

To build programs compositionally, P records a computation in a register
context with a fresh destination. The bounded iteration lemma gives access to
a loop index and an accumulator. It requires a polynomial length bound for
the accumulator and a uniform polynomial-time update on reachable inputs.

List lengths are bounded by the number of remaining symbols. Only these
lengths and indices are decoded to unary. Variable identifiers stay binary.
To test a cycle edge we count occurrences of the same variable that precede
each endpoint, reducing the successor rank to zero at the last occurrence.
Finally, two nested vertex enumerations emit the full row-major matrix.
-/
namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Turing

abbrev W := List Alphabet
abbrev Mem := ℕ → W
abbrev put (s : Mem) (i : ℕ) (w : W) : Mem := Function.update s i w

/-- A structured program on word stacks. A push may read a stack top. -/
inductive Cmd where
  | skip
  | pop (i : ℕ)
  | push (i j : ℕ) (f : Option Alphabet → Alphabet)
  | seq (a b : Cmd)
  | test (i : ℕ) (p : Option Alphabet → Bool) (a b : Cmd)
  | loop (i : ℕ) (p : Option Alphabet → Bool) (body : Cmd)

/-- Big-step semantics with an upper bound on execution time. -/
inductive Run : Cmd → Mem → Mem → ℕ → Prop where
  | skip {s} : Run .skip s s 1
  | pop {s : Mem} {i} : Run (.pop i) s (put s i (s i).tail) 1
  | push {s : Mem} {i j} {f : Option Alphabet → Alphabet} :
      Run (.push i j f) s (put s i (f (s j).head? :: s i)) 1
  | seq {s t u a b n m} : Run a s t n → Run b t u m → Run (.seq a b) s u (n + m)
  | yes {i} {p : Option Alphabet → Bool} {a b} {s t : Mem} {n} :
      p (s i).head? = true → Run a s t n → Run (.test i p a b) s t (n + 1)
  | no {i} {p : Option Alphabet → Bool} {a b} {s t : Mem} {n} :
      p (s i).head? = false → Run b s t n → Run (.test i p a b) s t (n + 1)
  | stop {i} {p : Option Alphabet → Bool} {a} {s : Mem} :
      p (s i).head? = false → Run (.loop i p a) s s 1
  | more {i} {p : Option Alphabet → Bool} {a} {s t u : Mem} {n m} :
      p (s i).head? = true → Run a s t n → Run (.loop i p a) t u m →
        Run (.loop i p a) s u (n + 1 + m)
  | mono {a s t n m} : Run a s t n → n ≤ m → Run a s t m

abbrev single (w : W) : Mem := put (fun _ => []) 0 w

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem Turing

namespace StackCompiler

/-- The pending commands at each program point, including the continuation.
    A loop reuses its own entry point at the end of the body. -/
def sites : Cmd → List Cmd → List (List Cmd)
  | .seq a b, k => (.seq a b :: k) :: (sites a (b :: k) ++ sites b k)
  | .test i p a b, k => (.test i p a b :: k) :: (sites a k ++ sites b k)
  | .loop i p a, k => (.loop i p a :: k) :: sites a (.loop i p a :: k)
  | c, k => [c :: k]

/-- The largest stack index in the program. -/
def width : Cmd → ℕ
  | .skip => 0
  | .pop i => i
  | .push i j _ => max i j
  | .seq a b => max (width a) (width b)
  | .test i _ a b => max i (max (width a) (width b))
  | .loop i _ a => max i (width a)

variable (r : Cmd)

def addresses : List (List Cmd) := [] :: sites r []

abbrev Label := {k // k ∈ addresses r}
abbrev Reg := Fin (width r + 1)
abbrev Instr := TM2.Stmt (fun _ : Reg r => Alphabet) (Label r) (Option Alphabet)
abbrev Config := TM2.Cfg (fun _ : Reg r => Alphabet) (Label r) (Option Alphabet)

def reg (i : ℕ) : Reg r := ⟨i % (width r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
def storeAt (s : Mem) (i : Reg r) : W := s i.val

lemma reg_val {i : ℕ} (hi : i ≤ width r) : (reg r i).val = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)

lemma storeAt_reg (s : Mem) {i : ℕ} (hi : i ≤ width r) : storeAt r s (reg r i) = s i := by
  unfold storeAt
  rw [reg_val r hi]

lemma storeAt_put (s : Mem) {i : ℕ} (hi : i ≤ width r) (w : W) :
    Function.update (storeAt r s) (reg r i) w = storeAt r (put s i w) := by
  funext j
  simp only [Function.update_apply, Fin.ext_iff, reg_val r hi, storeAt, put]

/-- A strict step bound leaves one step for exiting the program. -/
def Within {A : Type} (f : A → Option A) (a b : A) (n : ℕ) : Prop :=
  ∃ j : ℕ, j < n ∧ (flip bind f)^[j] (some a) = some b

section Paths
variable {A : Type} {f : A → Option A} {a b c d : A} {n m : ℕ}

lemma Within.one (h : f a = some b) : Within f a b 2 := ⟨1, by decide, h⟩

lemma Within.mono (h : Within f a b n) (hn : n ≤ m) : Within f a b m := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j, hj.trans_le hn, e⟩

lemma Within.before (h : f a = some b) (h₁ : Within f b c n) :
    Within f a c (n+1) := by
  obtain ⟨j,hj,e⟩ := h₁
  refine ⟨j+1, Nat.succ_lt_succ hj, ?_⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from h, e]

lemma Within.two (h : f a = some b) (h₁ : Within f b c n) (h₂ : Within f c d m) :
    Within f a d (n+m) := by
  obtain ⟨j,hj,ej⟩ := h₁
  obtain ⟨k,hk,ek⟩ := h₂
  refine ⟨k+j+1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from h,
    Function.iterate_add_apply, ej, ek]

end Paths

variable [DecidableEq Cmd]

def dest (k : List Cmd) : Label r :=
  if h : k ∈ addresses r then ⟨k,h⟩ else ⟨[], List.mem_cons_self⟩

lemma dest_val {k : List Cmd} (hk : k ∈ addresses r) : (dest r k).val = k := by
  simp [dest, hk]

def jump (k : List Cmd) : Instr r := .load (fun _ => none) (.goto fun _ => dest r k)

def code : List Cmd → Instr r
  | [] => .halt
  | .skip :: k => jump r k
  | .pop i :: k => .pop (reg r i) (fun _ _ => none) (jump r k)
  | .push i j f :: k => .peek (reg r j) (fun _ a => a) (.push (reg r i) f (jump r k))
  | .seq a b :: k => jump r (a :: b :: k)
  | .test i p a b :: k => .peek (reg r i) (fun _ x => x)
      (.branch p (jump r (a :: k)) (jump r (b :: k)))
  | .loop i p a :: k => .peek (reg r i) (fun _ x => x)
      (.branch p (jump r (a :: .loop i p a :: k)) (jump r k))

def program (l : Label r) : Instr r := code r l.val
def cfg (k : List Cmd) (s : Mem) : Config r := ⟨some (dest r k), none, storeAt r s⟩

lemma fetch {k : List Cmd} (hk : k ∈ addresses r) (s : Mem) :
    TM2.step (program r) (cfg r k s) = some (TM2.stepAux (code r k) none (storeAt r s)) := by
  change some (TM2.stepAux (code r (dest r k).val) none (storeAt r s)) = _
  rw [dest_val r hk]

/-- Every command costs one TM2 step except for sequence, where the extra
    dispatch step is paid for by the strict bounds of the two subprograms. -/
lemma simulate {a : Cmd} {s t : Mem} {n : ℕ} (h : Run a s t n)
    (hw : width a ≤ width r) (k : List Cmd) (hs : sites a k ⊆ addresses r) :
    Within (TM2.step (program r)) (cfg r (a :: k) s) (cfg r k t) (n+n) := by
  induction h generalizing k with
  | skip =>
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    rfl
  | @pop s i =>
    change i ≤ width r at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    change some (⟨some (dest r k), none, Function.update (storeAt r s) (reg r i)
      (storeAt r s (reg r i)).tail⟩ : Config r) = _
    rw [storeAt_reg r s hw, storeAt_put r s hw]
    rfl
  | @push s i j f =>
    simp only [width, max_le_iff] at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    change some (⟨some (dest r k), none, Function.update (storeAt r s) (reg r i)
      (f (storeAt r s (reg r j)).head? :: storeAt r s (reg r i))⟩ : Config r) = _
    rw [storeAt_reg r s hw.1, storeAt_reg r s hw.2, storeAt_put r s hw.1]
    rfl
  | @seq s t u a b n m _ _ ih₁ ih₂ =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    have h₁ := ih₁ hw.1 (b :: k) hs.2.1
    have h₂ := ih₂ hw.2 k hs.2.2
    refine (Within.two ?_ h₁ h₂).mono (by omega)
    rw [fetch r hs.1]
    rfl
  | @yes i p a b s t n he _ ih =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    refine (Within.before ?_ (ih hw.2.1 k hs.2.1)).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_true]
    rfl
  | @no i p a b s t n he _ ih =>
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset, List.append_subset] at hs
    refine (Within.before ?_ (ih hw.2.2 k hs.2.2)).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_false]
    rfl
  | @stop i p a s he =>
    simp only [width, max_le_iff] at hw
    apply Within.one
    rw [fetch r (hs List.mem_cons_self)]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_false]
    rfl
  | @more i p a s t u n m he _ _ ih₁ ih₂ =>
    have h₂ := ih₂ hw k hs
    simp only [width, max_le_iff] at hw
    simp only [sites, List.cons_subset] at hs
    have h₁ := ih₁ hw.2 (.loop i p a :: k) hs.2
    refine (Within.two ?_ h₁ h₂).mono (by omega)
    rw [fetch r hs.1]
    simp only [code, TM2.stepAux, storeAt_reg r s hw.1, he, cond_true]
    rfl
  | mono _ hn ih => exact (ih hw k hs).mono (Nat.add_le_add hn hn)

variable [Fintype (Label r)]

def machine : FinTM2 where
  K := Reg r
  k₀ := 0
  k₁ := 0
  Γ _ := Alphabet
  Λ := Label r
  main := dest r [r]
  σ := Option Alphabet
  initialState := none
  m := program r

lemma stack_init (w : W) :
    (initList (machine r) w : Config r).stk = storeAt r (single w) := by
  refine funext (fun j : Reg r => ?_)
  by_cases hj : j = 0
  · subst j
    simp [initList, machine, storeAt, single, put]
    rfl
  · have hv : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [initList, machine, storeAt, single, put, hj, hv]

lemma initial (w : W) :
    (initList (machine r) w : Config r) = cfg r [r] (single w) :=
  congrArg (fun s => (⟨some (dest r [r]), none, s⟩ : Config r)) (stack_init r w)

lemma final_step (w : W) :
    TM2.step (program r) (cfg r [] (single w)) = some (haltList (machine r) w) := by
  rw [fetch r (k := []) List.mem_cons_self]
  exact congrArg (fun s => some (⟨none, none, s⟩ : Config r)) (stack_init r w).symm

lemma outputs {w v : W} {n : ℕ} (h : Run r (single w) (single v) n) :
    Nonempty (TM2OutputsInTime (machine r) w (some v) (n+n)) := by
  obtain ⟨j,hj,he⟩ := simulate r h le_rfl [] (List.subset_cons_self _ _)
  refine ⟨{ steps := j+1, steps_le_m := hj, evals_in_steps := ?_ }⟩
  change (flip bind (TM2.step (program r)))^[j+1] (some (initList (machine r) w : Config r)) =
    some (haltList (machine r) v)
  rw [Function.iterate_succ_apply', initial, he]
  exact final_step r v

end StackCompiler

open StackCompiler

lemma compile {X Y : Type} (ea : X → W) (eb : Y → W) (f : X → Y) (c : Cmd) (p : Polynomial ℕ)
    (h : ∀ x, Run c (single (ea x)) (single (eb (f x))) (p.eval (ea x).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let : Fintype (Label c) := (addresses c).finite_toSet.fintype
  refine ⟨{ tm := machine c
            inputAlphabet := Equiv.refl _
            outputAlphabet := Equiv.refl _
            time := p+p
            outputsFun := fun x => ?_ }⟩
  change TM2OutputsInTime (machine c) (@List.map Alphabet Alphabet id (ea x))
    (some (@List.map Alphabet Alphabet id (eb (f x))))
    ((p+p).eval (ea x).length)
  rw [List.map_id, List.map_id, Polynomial.eval_add]
  exact Classical.choice (outputs c (h x))

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function

/-- No command can increase a particular stack's height by more than its cost. -/
lemma Run.height {a s t n} (h : Run a s t n) (k : ℕ) :
    (t k).length ≤ (s k).length + n := by
  induction h with
  | skip | stop => omega
  | @pop s i =>
    by_cases hk : k = i
    · subst k
      simp [put]
      omega
    · simp [put, update_of_ne hk]
  | @push s i j f =>
    by_cases hk : k = i
    · subst k
      simp [put]
    · simp [put, update_of_ne hk]
  | seq | yes | no | more | mono => omega

def clear (i : ℕ) : Cmd := .loop i Option.isSome (.pop i)

def pour (i j : ℕ) (f : Alphabet → Alphabet := id) : Cmd :=
  .loop i Option.isSome (.seq (.push j i (fun a => f (a.getD .blank))) (.pop i))

def splitTo (i j k : ℕ) : Cmd :=
  .loop i Option.isSome (.seq (.push j i (fun a => a.getD .blank))
    (.seq (.push k i (fun a => a.getD .blank)) (.pop i)))

lemma run_clear (s : Mem) (i : ℕ) : Run (clear i) s (put s i []) (2 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    rw [show put s i [] = s by rw [← he]; exact update_eq_self i s]
    exact .stop (by simp [he])
  | cons c l ih =>
    have h : Run (.pop i) s (put s i l) 1 := by
      simpa [he] using (Run.pop (s := s) (i := i))
    have h' := ih (put s i l) (by simp [put])
    rw [show put (put s i l) i [] = put s i [] from update_idem _ _ _] at h'
    exact (Run.more (by simp [he]) h h').mono (by simp; omega)

lemma run_pour (s : Mem) {i j : ℕ} (hij : i ≠ j) (f : Alphabet → Alphabet := id) :
    Run (pour i j f) s (put (put s j ((List.map f (s i)).reverse ++ s j)) i [])
      (3 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    simpa [pour, put, show update s i [] = s by rw [← he]; exact update_eq_self i s] using (Run.stop (i := i) (s := s) (p := Option.isSome)
      (a := Cmd.seq (.push j i (fun a => f (a.getD .blank))) (.pop i)) (by simp [he]))
  | cons c l ih =>
    let t := put s j (f c :: s j)
    have h₁ : Run (.push j i (fun a => f (a.getD .blank))) s t 1 := by
      simpa [he, t] using (Run.push (s := s) (i := j) (j := i)
        (f := fun a => f (a.getD .blank)))
    have h₂ : Run (.pop i) t (put t i l) 1 := by
      simpa [t, put, update_of_ne hij, he] using (Run.pop (s := t) (i := i))
    have h₃ := ih (put t i l) (by simp [put])
    have h₄ := Run.more (by simp [he]) (h₁.seq h₂) h₃
    simpa [pour, put, t, update_of_ne hij.symm, update_comm hij,
      Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h₄

lemma run_split (s : Mem) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Run (splitTo i j k) s
      (put (put (put s j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k)) i [])
      (4 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    simpa [splitTo, put, show update s i [] = s by rw [← he]; exact update_eq_self i s] using (Run.stop (i := i) (s := s) (p := Option.isSome)
      (a := Cmd.seq (.push j i (fun a => a.getD .blank))
        (.seq (.push k i (fun a => a.getD .blank)) (.pop i))) (by simp [he]))
  | cons c l ih =>
    let t := put s j (c :: s j)
    let u := put t k (c :: s k)
    have h₁ : Run (.push j i (fun a => a.getD .blank)) s t 1 := by
      simpa [he, t] using (Run.push (s := s) (i := j) (j := i)
        (f := fun a => a.getD .blank))
    have h₂ : Run (.push k i (fun a => a.getD .blank)) t u 1 := by
      simpa [u, t, put, update_of_ne hij, update_of_ne hjk.symm, he]
        using (Run.push (s := t) (i := k) (j := i) (f := fun a => a.getD .blank))
    have h₃ : Run (.pop i) u (put u i l) 1 := by
      simpa [u, t, put, update_of_ne hik, update_of_ne hij, he] using (Run.pop (s := u) (i := i))
    have h₄ := ih (put u i l) (by simp [put])
    have h₅ := Run.more (by simp [he]) (h₁.seq (h₂.seq h₃)) h₄
    simpa [splitTo, put, u, t, update_of_ne hij.symm, update_of_ne hik.symm, update_of_ne hjk,
      update_of_ne hjk.symm, update_comm hij, update_comm hik, update_comm hjk.symm,
      Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h₅

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function Polynomial

/-- The index type records semantic inputs and any invariants on them.
Only the registers below depth are readable as variables. -/
structure Ctx (A : Type) where
  size : A → ℕ
  depth : ℕ
  regs : A → Mem

variable {A D E : Type} {c : Ctx A} {d : Ctx D} {e : Ctx E}

def Fits (c : Ctx A) (x : A) (s : Mem) := ∀ i, i < c.depth → s i = c.regs x i

def Fresh (s : Mem) (k : ℕ) := ∀ i, k ≤ i → s i = []

lemma Fits.put {x : A} {s : Mem} {k : ℕ} (h : Fits c x s) (hk : c.depth ≤ k) (w : W) :
    Fits c x (HFactorTM.put s k w) := by
  intro i hi
  rw [HFactorTM.put, update_of_ne (by omega : i ≠ k)]
  exact h i hi

lemma Fresh.put {s : Mem} {k : ℕ} (h : Fresh s k) (w : W) :
    Fresh (HFactorTM.put s k w) (k+1) := by
  intro i hi
  rw [HFactorTM.put, update_of_ne (by omega : i ≠ k)]
  exact h i (by omega)

/-- A projection from a larger register context, with no change to the size parameter. -/
structure Extends (c : Ctx A) (d : Ctx D) (π : D → A) : Prop where
  size : ∀ y, d.size y = c.size (π y)
  depth : c.depth ≤ d.depth
  regs : ∀ y i, i < c.depth → d.regs y i = c.regs (π y) i

lemma Extends.trans {π : D → A} {ρ : E → D} (h : Extends c d π) (g : Extends d e ρ) :
    Extends c e (fun z => π (ρ z)) :=
  ⟨fun z => (g.size z).trans (h.size _), h.depth.trans g.depth,
    fun z i hi => (g.regs z i (hi.trans_le h.depth)).trans (h.regs _ _ hi)⟩

lemma Extends.fits {π : D → A} (h : Extends c d π) {y s} (hs : Fits d y s) :
    Fits c (π y) s :=
  fun i hi => (hs i (hi.trans_le h.depth)).trans (h.regs y i hi)

/-- Polynomial-time computation into a fresh register. Everything else is restored.
The output address may be chosen after any number of other local variables. -/
def P (c : Ctx A) (f : A → W) : Prop :=
  ∀ k, c.depth ≤ k → ∃ (a : Cmd) (p : Polynomial ℕ),
    ∀ x s, Fits c x s → Fresh s k →
      Run a s (put s k (f x)) (p.eval (c.size x))

def Bdd (c : Ctx A) (n : A → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, n x ≤ p.eval (c.size x)

variable {f g : A → W} {m n : A → ℕ}

lemma P.pull {π : D → A} (h : P c f) (u : Extends c d π) : P d (fun y => f (π y)) := by
  intro k hk
  obtain ⟨a,p,hp⟩ := h k (u.depth.trans hk)
  exact ⟨a,p,fun y s hs ht => by rw [u.size]; exact hp _ s (u.fits hs) ht⟩

lemma P.congr (h : P c f) (he : ∀ x, f x = g x) : P c g := (funext he : f = g) ▸ h

lemma P.bound (h : P c f) : Bdd c (fun x => (f x).length) := by
  obtain ⟨a,p,hp⟩ := h c.depth le_rfl
  refine ⟨p, fun x => ?_⟩
  let s := fun i => if i < c.depth then c.regs x i else []
  have hf : Fits c x s := fun i hi => if_pos hi
  have he : Fresh s c.depth := fun i hi => if_neg (not_lt.mpr hi)
  simpa [put, he c.depth le_rfl] using (hp x s hf he).height c.depth

lemma P.read (i : ℕ) (hi : i < c.depth)
    (hb : Bdd c (fun x => (c.regs x i).length)) :
    P c (fun x => c.regs x i) := by
  obtain ⟨p,hp⟩ := hb
  intro k hk
  have hik : i ≠ k := by omega
  have hit : i ≠ k+1 := by omega
  have htk : k+1 ≠ k := by omega
  refine ⟨.seq (pour i (k+1)) (splitTo (k+1) i k), C 7 * p + C 2, fun x s hs ht => ?_⟩
  have hi' := hs i hi
  have hk' := ht k le_rfl
  have ht' := ht (k+1) (by omega)
  let t := put (put s (k+1) (s i).reverse) i []
  have h₁ : Run (pour i (k+1)) s t (3 * (s i).length + 1) := by
    simpa [t, ht'] using run_pour s hit
  have h₂ : Run (splitTo (k+1) i k) t (put s k (s i)) (4 * (s i).length + 1) := by
    have h := run_split t hit.symm htk hik
    have hti : t i = [] := by simp [t, put]
    have htt : t (k+1) = (s i).reverse := by simp [t, put, update_of_ne hit.symm]
    have htk' : t k = [] := by
      simp [t, put, update_of_ne hik.symm, hk']
    simp only [hti, htt, htk', List.reverse_reverse, List.append_nil, List.length_reverse] at h
    have hr : put (put (put t i (s i)) k (s i)) (k+1) [] = put s k (s i) := by
      funext j
      by_cases hj : j = k + 1
      · subst j
        simp [put, ht']
      by_cases hl : j = k
      · subst j
        simp [put]
      by_cases hm : j = i
      · subst j
        simp [put, update_of_ne hik, update_of_ne hit]
      simp [t, put, update_of_ne hj, update_of_ne hl, update_of_ne hm]
    rwa [hr] at h
  dsimp only
  rw [← hi']
  apply (h₁.seq h₂).mono
  simp only [eval_add, eval_mul, eval_C]
  rw [hi']
  have := hp x
  dsimp only at this
  omega

lemma P.nil : P c (fun _ => []) := by
  intro k hk
  refine ⟨.skip, 1, fun x s hs ht => ?_⟩
  rw [eval_one, show put s k [] = s by rw [← ht k le_rfl]; exact update_eq_self k s]
  exact .skip

lemma P.cons (h : P c f) (b : Alphabet) : P c (fun x => b :: f x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := h k hk
  refine ⟨.seq a (.push k k (fun _ => b)), p+1, fun x s hs ht => ?_⟩
  rw [eval_add, eval_one]
  simpa [put] using (ha x s hs ht).seq (Run.push (i := k) (j := k) (f := fun _ => b))

lemma P.const (w : W) : P c (fun _ => w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact ih.cons a

lemma P.tail (h : P c f) : P c (fun x => (f x).tail) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := h k hk
  refine ⟨.seq a (.pop k), p+1, fun x s hs ht => ?_⟩
  rw [eval_add, eval_one]
  simpa [put] using (ha x s hs ht).seq (Run.pop (i := k))

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function Polynomial

variable {A : Type} {c : Ctx A} {f g u : A → W}

lemma reset {s : Mem} {i : ℕ} (h : s i = []) : update s i [] = s := by
  rw [← h]
  exact update_eq_self i s

lemma P.revApp (hf : P c f) (hg : P c g) (r : Alphabet → Alphabet) :
    P c (fun x => ((f x).map r).reverse ++ g x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hg k hk
  obtain ⟨b,q,hb⟩ := hf (k+1) (by omega)
  obtain ⟨z,hz⟩ := hf.bound
  refine ⟨.seq a (.seq b (pour (k+1) k r)), p + (q + (C 3 * z + 1)), fun x s hs ht => ?_⟩
  have h₁ := ha x s hs ht
  have h₂ := hb x (put s k (g x)) (hs.put hk _) (ht.put _)
  have hd : k+1 ≠ k := by omega
  have h₃ := run_pour (put (put s k (g x)) (k+1) (f x)) hd r
  simp only [put, update_self, update_of_ne hd.symm] at h₃
  rw [update_comm hd _ _ (update s k (g x)), update_idem, update_idem,
    reset (ht.put (((f x).map r).reverse ++ g x) (k+1) le_rfl)] at h₃
  exact (h₁.seq (h₂.seq h₃)).mono (by
    simp only [eval_add, eval_mul, eval_C, eval_one]
    have := hz x
    dsimp only at this
    omega)

lemma P.revMap (hf : P c f) (r : Alphabet → Alphabet) :
    P c (fun x => ((f x).map r).reverse) :=
  (hf.revApp P.nil r).congr fun _ => List.append_nil _

lemma P.reverse (hf : P c f) : P c (fun x => (f x).reverse) :=
  (hf.revMap id).congr fun x => by rw [List.map_id]

lemma P.append (hf : P c f) (hg : P c g) : P c (fun x => f x ++ g x) :=
  (hf.reverse.revApp hg id).congr fun x => by simp

lemma P.choose (hu : P c u) (r : Option Alphabet → Bool) (hf : P c f) (hg : P c g) :
    P c (fun x => if r (u x).head? then f x else g x) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hu k hk
  obtain ⟨b,q,hb⟩ := hf k hk
  obtain ⟨d,t,hd⟩ := hg k hk
  obtain ⟨z,hz⟩ := hu.bound
  refine ⟨.seq a (.test k r (.seq (clear k) b) (.seq (clear k) d)),
    p + (C 2*z + 1 + q + t + 1), fun x s hs ht => ?_⟩
  have h₁ := ha x s hs ht
  have h₂ := run_clear (put s k (u x)) k
  simp only [put, update_self, update_idem, reset (ht k le_rfl)] at h₂
  have hh : (put s k (u x)) k = u x := update_self ..
  have hlen := hz x
  dsimp only at hlen
  simp only [eval_add, eval_mul, eval_C, eval_one]
  cases he : r (u x).head? with
  | false =>
    rw [if_neg (by decide : ¬false = true)]
    exact (h₁.seq (.no (by rw [hh]; exact he) (h₂.seq (hd x s hs ht)))).mono (by omega)
  | true =>
    rw [if_pos rfl]
    exact (h₁.seq (.yes (by rw [hh]; exact he) (h₂.seq (hb x s hs ht)))).mono (by omega)

def trim (i : ℕ) (r : Alphabet → Bool) : Cmd :=
  .loop i (fun a => a.any r) (.pop i)

lemma run_trim (s : Mem) (i : ℕ) (r : Alphabet → Bool) :
    Run (trim i r) s (put s i ((s i).dropWhile r)) (2*(s i).length+1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    rw [List.dropWhile_nil, put, reset he]
    exact .stop (by simp [he])
  | cons c l ih =>
    cases h : r c with
    | false =>
      rw [List.dropWhile_cons_of_neg (by simp [h])]
      rw [show put s i (c::l) = s by rw [← he]; exact update_eq_self i s]
      exact (Run.stop (by simp [he, h])).mono (by omega)
    | true =>
      rw [List.dropWhile_cons_of_pos h]
      have h₁ : Run (.pop i) s (put s i l) 1 := by
        simpa [he] using (Run.pop (s := s) (i := i))
      have h₂ := ih (put s i l) (by simp [put])
      rw [put, put, update_idem] at h₂
      exact (Run.more (by simp [he, h]) h₁ h₂).mono (by simp; omega)

lemma P.dropWhile (hf : P c f) (r : Alphabet → Bool) :
    P c (fun x => (f x).dropWhile r) := by
  intro k hk
  obtain ⟨a,p,ha⟩ := hf k hk
  obtain ⟨z,hz⟩ := hf.bound
  refine ⟨.seq a (trim k r), p+(C 2*z+1), fun x s hs ht => ?_⟩
  have h := run_trim (put s k (f x)) k r
  simp only [put, update_self, update_idem] at h
  exact ((ha x s hs ht).seq h).mono (by
    simp only [eval_add, eval_mul, eval_C, eval_one]
    have := hz x
    dsimp only at this
    omega)

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function Polynomial

def unary (n : ℕ) : W := List.replicate n .blank

@[simp] lemma unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

lemma unary_succ (n : ℕ) : unary (n+1) = .blank :: unary n := List.replicate_succ

def NumP {A : Type} (c : Ctx A) (n : A → ℕ) := P c (fun x => unary (n x))
def BitP {A : Type} (c : Ctx A) (b : A → Bool) := P c (fun x => [.bit (b x)])

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {n m : A → ℕ} {b : A → Bool} {f g : A → W}

lemma NumP.pull (h : NumP c n) (u : Extends c d π) : NumP d (fun y => n (π y)) :=
  P.pull (f := fun x => unary (n x)) h u

lemma BitP.pull (h : BitP c b) (u : Extends c d π) : BitP d (fun y => b (π y)) :=
  P.pull h u

lemma NumP.bound (h : NumP c n) : Bdd c n := by
  simpa only [unary_length] using P.bound h

lemma NumP.const (k : ℕ) : NumP c (fun _ => k) := P.const _

lemma BitP.const (b : Bool) : BitP c (fun _ => b) := P.const _

lemma NumP.succ (h : NumP c n) : NumP c (fun x => n x + 1) :=
  (P.cons h .blank).congr fun _ => (unary_succ _).symm

lemma NumP.add (hn : NumP c n) (hm : NumP c m) : NumP c (fun x => n x + m x) :=
  (P.append hn hm).congr fun _ => (List.replicate_add ..).symm

lemma P.replicate (hf : P c f) (v : Alphabet) : P c (fun x => List.replicate (f x).length v) :=
  (hf.revMap fun _ => v).congr fun x => by simp [List.map_const']

lemma P.len (hf : P c f) : NumP c (fun x => (f x).length) := hf.replicate .blank

lemma P.readAs (i : ℕ) (hi : i < c.depth) (he : ∀ x, c.regs x i = f x)
    (hb : Bdd c (fun x => (f x).length)) : P c f := by
  have h : (fun x => c.regs x i) = f := funext he
  rw [← h] at hb ⊢
  exact P.read i hi hb

/-- Replace stack i with the reversed contents of a fresh result stack j. -/
def replaceAt (i j : ℕ) : Cmd := .seq (clear i) (pour j i)

lemma run_replace (s : Mem) {i j : ℕ} (h : i ≠ j) (hj : s j = []) (w : W) :
    Run (replaceAt i j) (put s j w.reverse) (put s i w)
      (2 * (s i).length + 1 + (3 * w.length + 1)) := by
  have a := run_clear (put s j w.reverse) i
  have d := run_pour (put (put s j w.reverse) i []) h.symm
  simp only [put, update_of_ne h, update_of_ne h.symm, update_self, update_idem, List.map_id,
    List.reverse_reverse, List.append_nil, List.length_reverse] at a d
  rw [update_comm h _ _ (update s j w.reverse), update_idem, reset hj] at d
  exact a.seq d

lemma run_counted (i n b : ℕ) (body : Cmd) (u : ℕ → Mem)
    (hc : ∀ j, j ≤ n → u j i = unary (n-j))
    (hs : ∀ j, j < n → Run body (u j) (u (j+1)) b) :
    Run (.loop i Option.isSome body) (u 0) (u n) (n * (b+1) + 1) := by
  suffices ∀ l j, j + l = n →
      Run (.loop i Option.isSome body) (u j) (u n) (l * (b+1) + 1) from
    this n 0 (by omega)
  intro l
  induction l with
  | zero =>
    intro j hj
    rw [show j = n by omega, zero_mul, zero_add]
    exact .stop (by rw [hc n le_rfl, Nat.sub_self]; rfl)
  | succ l ih =>
    intro j hj
    have h : (u j i).head?.isSome = true := by
      rw [hc j (by omega), show n - j = l+1 by omega, unary_succ]
      rfl
    exact (Run.more h (hs j (by omega)) (ih (j+1) (by omega))).mono
      (by rw [Nat.succ_mul]; omega)

/-- One iteration has access to a word accumulator, a countdown and its index. -/
def frame (s : Mem) (k t j : ℕ) (w : W) : Mem :=
  put (put (put s k w) (k+1) (unary (t-j))) (k+2) (unary j)

lemma frame_val (s : Mem) (k t j : ℕ) (w : W) : frame s k t j w k = w := by
  simp [frame, put]

lemma frame_count (s : Mem) (k t j : ℕ) (w : W) :
    frame s k t j w (k+1) = unary (t-j) := by
  simp [frame, put]

lemma frame_index (s : Mem) (k t j : ℕ) (w : W) :
    frame s k t j w (k+2) = unary j := by
  simp [frame, put]

lemma frame_fresh {s : Mem} {k : ℕ} (h : Fresh s k) (t j : ℕ) (w : W) :
    Fresh (frame s k t j w) (k+3) :=
  ((h.put w).put _).put _

lemma frame_start {s : Mem} {k : ℕ} (h : Fresh s k) (t : ℕ) (w : W) :
    frame s k t 0 w = put (put s k w) (k+1) (unary t) := by
  apply reset
  simp [put, h (k+2) (by omega)]

lemma frame_end {s : Mem} {k : ℕ} (h : Fresh s k) (t : ℕ) (w : W) :
    Run (clear (k+2)) (frame s k t t w) (put s k w) (2*t+1) := by
  have hc := run_clear (frame s k t t w) (k+2)
  rw [frame_index, unary_length, frame, Nat.sub_self, show unary 0 = [] from rfl] at hc
  have h₁ : (put s k w) (k+1) = [] := h.put w _ le_rfl
  have h₂ : (put s k w) (k+2) = [] := h.put w _ (by omega)
  simp only [put, update_idem, reset h₁, reset h₂] at hc
  simpa only [frame, Nat.sub_self, show unary 0 = [] from rfl, put, reset h₁] using hc

def advance (k : ℕ) : Cmd :=
  .seq (.pop (k+1)) (.push (k+2) (k+2) (fun _ => .blank))

lemma run_advance (s : Mem) (k t j : ℕ) (hj : j < t) (w v : W) :
    Run (advance k) (put (frame s k t j w) k v) (frame s k t (j+1) v) 2 := by
  have a := Run.pop (s := put (frame s k t j w) k v) (i := k+1)
  have hh : (put (frame s k t j w) k v) (k+1) = unary (t-j) := by
    rw [put, update_of_ne (by omega : k+1 ≠ k), frame_count]
  rw [hh, show t-j = t-(j+1)+1 by omega, unary_succ, List.tail_cons] at a
  have b := a.seq (Run.push (i := k+2) (j := k+2) (f := fun _ => Computability.Γ'.blank))
  have hh' : put (put (frame s k t j w) k v) (k+1) (unary (t-(j+1))) (k+2) = unary j := by
    simp [put, frame]
  rw [hh', ← unary_succ] at b
  have e : put (put (put (frame s k t j w) k v) (k+1) (unary (t-(j+1)))) (k+2)
      (unary (j+1)) = frame s k t (j+1) v := by
    funext i
    by_cases h₀ : i = k
    · subst i; simp [frame, put]
    by_cases h₁ : i = k+1
    · subst i; simp [frame, put]
    by_cases h₂ : i = k+2
    · subst i; simp [frame, put]
    simp [frame, put, update_of_ne h₀, update_of_ne h₁, update_of_ne h₂]
  rw [e] at b
  exact b

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function Polynomial

variable {A : Type} {c : Ctx A} {n : A → ℕ}

/-- Use exactly the reachable loop contexts as the parameter space for the body. -/
abbrev Stage (c : Ctx A) (k : ℕ) (n : A → ℕ) :=
  Σ x : A, Fin (n x) × {s : Mem // Fits c x s ∧ Fresh s k}

def stageCtx (c : Ctx A) (k : ℕ) (n : A → ℕ) (F : A → ℕ → W) : Ctx (Stage c k n) where
  depth := k+3
  size y := c.size y.1
  regs y := frame y.2.2.val k (n y.1) y.2.1.val (F y.1 y.2.1.val)

lemma stageExt (k : ℕ) (hk : c.depth ≤ k) (n : A → ℕ) (F : A → ℕ → W) :
    Extends c (stageCtx c k n F) (fun y => y.1) := by
  refine ⟨fun _ => rfl, hk.trans (Nat.le_add_right _ _), fun y i hi => ?_⟩
  exact (((y.2.2.property.1.put hk _).put (show c.depth ≤ k+1 by omega) _).put
    (show c.depth ≤ k+2 by omega) _) i hi

/-- Bounded iteration. The state may depend on the input in an arbitrary
way, provided it has polynomial length and the update is computable on
every valid iteration. The body can also read the original context. -/
lemma P.iterate (hn : NumP c n) (F : A → ℕ → W)
    (init : P c (fun x => F x 0))
    (hb : ∃ z : Polynomial ℕ, ∀ x j, j < n x → (F x j).length ≤ z.eval (c.size x))
    (step : ∀ {D : Type} {d : Ctx D} {π : D → A}, Extends c d π →
      ∀ i : D → ℕ, (∀ y, i y < n (π y)) → NumP d i → P d (fun y => F (π y) (i y)) →
      P d (fun y => F (π y) (i y+1))) :
    P c (fun x => F x (n x)) := by
  intro k hk
  obtain ⟨z,hz⟩ := hb
  obtain ⟨l,hl⟩ := hn.bound
  let d := stageCtx c k n F
  let i : Stage c k n → ℕ := fun y => y.2.1.val
  have hi : NumP d i := by
    refine P.readAs (k+2) (Nat.lt_succ_self _) (fun y => frame_index ..) ⟨l, fun y => ?_⟩
    simp only [unary_length]
    exact y.2.1.isLt.le.trans (hl y.1)
  have hprev : P d (fun y => F y.1 (i y)) := by
    refine P.readAs k (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (fun y => frame_val ..)
      ⟨z, fun y => hz _ _ y.2.1.isLt⟩
  have next := step (stageExt k hk n F) i (fun y => y.2.1.isLt) hi hprev
  obtain ⟨body,q,hq⟩ := next.reverse (k+3) le_rfl
  obtain ⟨a,p,ha⟩ := init k hk
  obtain ⟨b,r,hr⟩ := hn (k+1) (by omega)
  let updateBody := Cmd.seq body (.seq (replaceAt k (k+3)) (advance k))
  let cost : Polynomial ℕ := q + (C 2*z + 1 + (C 3*q + 1) + C 2)
  refine ⟨.seq a (.seq b (.seq (.loop (k+1) Option.isSome updateBody) (clear (k+2)))),
    p + (r + (l * (cost+1) + 1 + (C 2*l + 1))), fun x s hs ht => ?_⟩
  let u := fun j => frame s k (n x) j (F x j)
  have hu (j : ℕ) (hj : j < n x) :
      Run updateBody (u j) (u (j+1)) (cost.eval (c.size x)) := by
    let y : Stage c k n := ⟨x, ⟨j, hj⟩, ⟨s, hs, ht⟩⟩
    have h₁ : Run body (u j) (put (u j) (k+3) (F x (j+1)).reverse) (q.eval (c.size x)) :=
      hq y (u j) (fun _ _ => rfl) (frame_fresh ht _ _ _)
    have hlen := h₁.height (k+3)
    have hnil : u j (k+3) = [] := frame_fresh ht _ _ _ _ le_rfl
    simp only [put, update_self, List.length_reverse, hnil, List.length_nil, zero_add] at hlen
    have h₂ := run_replace (u j) (by omega : k ≠ k+3) hnil (F x (j+1))
    have h₃ := run_advance s k (n x) j hj (F x j) (F x (j+1))
    have huv : u j k = F x j := frame_val ..
    rw [huv] at h₂
    exact (h₁.seq (h₂.seq h₃)).mono (by
      simp only [cost, eval_add, eval_mul, eval_one, eval_C]
      have := hz x j hj
      omega)
  have hloop := run_counted (k+1) (n x) (cost.eval (c.size x)) updateBody u
    (fun _ _ => frame_count ..) hu
  have h₁ := ha x s hs ht
  have h₂ := hr x (put s k (F x 0)) (hs.put hk _) (ht.put _)
  have h₃ := frame_end ht (n x) (F x (n x))
  rw [← frame_start ht] at h₂
  apply (h₁.seq (h₂.seq (hloop.seq h₃))).mono
  simp only [eval_add, eval_mul, eval_one, eval_C]
  have hmul := Nat.mul_le_mul_right ((cost.eval (c.size x))+1) (hl x)
  have := hl x
  omega

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Function Polynomial

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {n m : A → ℕ} {f g : A → W}

lemma P.drop (hf : P c f) (hn : NumP c n) :
    P c (fun x => (f x).drop (n x)) := by
  obtain ⟨p,hp⟩ := hf.bound
  refine P.iterate hn (fun x i => (f x).drop i)
    (hf.congr fun x => List.drop_zero.symm) ⟨p, ?_⟩ ?_
  · intro x j _
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans (hp x)
  · intro D d π u i hi hnum h
    exact h.tail.congr fun _ => List.tail_drop

lemma NumP.sub (hn : NumP c n) (hm : NumP c m) : NumP c (fun x => n x - m x) :=
  (P.drop hn hm).congr fun _ => List.drop_replicate

lemma P.takeWhile (hf : P c f) (p : Alphabet → Bool) :
    P c (fun x => (f x).takeWhile p) := by
  refine (hf.reverse.drop (hf.dropWhile p).len).reverse.congr fun x => ?_
  have h := List.takeWhile_append_dropWhile (p := p) (l := f x)
  conv => lhs; arg 1; arg 2; rw [← h, List.reverse_append]
  rw [List.drop_left' List.length_reverse, List.reverse_reverse]

lemma flat_length_bound {E : Type} (l : List E) (f : E → W) (b : ℕ)
    (h : ∀ e, (f e).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih (h x)

/-- Giving the index of an element its own input stack provides a uniform
polynomial bound, even when the list is empty on some inputs. -/
def indexCtx (c : Ctx A) (n : A → ℕ) : Ctx (Σ x : A, Fin (n x)) where
  size y := c.size y.1
  depth := c.depth + 1
  regs y := put (c.regs y.1) c.depth (unary y.2.val)

lemma index_ext (c : Ctx A) (n : A → ℕ) :
    Extends c (indexCtx c n) (fun y => y.1) :=
  ⟨fun _ => rfl, Nat.le_succ _, fun _ _ h => update_of_ne h.ne _ _⟩

lemma index_known (hn : NumP c n) :
    NumP (indexCtx c n) (fun y => y.2.val) := by
  obtain ⟨p,hp⟩ := hn.bound
  refine P.readAs c.depth (Nat.lt_succ_self _) (fun _ => update_self ..) ⟨p, fun y => ?_⟩
  simp only [unary_length]
  exact y.2.isLt.le.trans (hp y.1)

/-- Concatenate a polynomial-time family of words, in increasing index order. -/
lemma P.flatFin (hn : NumP c n) (v : ∀ x, Fin (n x) → W)
    (hv : ∀ {E : Type} {e : Ctx E} {ρ : E → A}, Extends c e ρ →
      ∀ i : ∀ y, Fin (n (ρ y)), NumP e (fun y => (i y).val) →
      P e (fun y => v (ρ y) (i y))) :
    P c (fun x => (List.finRange (n x)).flatMap (v x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  obtain ⟨q,hq⟩ := (hv (index_ext c n) (fun y => y.2) (index_known hn)).bound
  let F := fun x j => ((List.finRange (n x)).take j).flatMap (v x)
  have h : P c (fun x => F x (n x)) := by
    refine P.iterate hn F (P.nil.congr fun x => by simp [F]) ⟨p*q, ?_⟩ ?_
    · intro x j hj
      rw [eval_mul]
      apply (flat_length_bound _ _ (q.eval (c.size x)) (fun i => hq ⟨x,i⟩)).trans
      apply Nat.mul_le_mul_right
      rw [List.length_take]
      exact (min_le_left ..).trans (hj.le.trans (hp x))
    · intro E e ρ u i hi hi' hpre
      refine (hpre.append (hv u (fun y => ⟨i y, hi y⟩) hi')).congr fun y => ?_
      have hlt : i y < (List.finRange (n (ρ y))).length := by simpa using hi y
      unfold F
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_singleton]
      simp
  refine h.congr fun x => ?_
  unfold F
  rw [List.take_of_length_le (by simp)]

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem

variable {A : Type} {c : Ctx A} {f g : A → W} {b t u : A → Bool} {n m : A → ℕ}

lemma BitP.congr (h : BitP c b) (he : ∀ x, b x = t x) : BitP c t := (funext he : b = t) ▸ h

lemma NumP.congr (h : NumP c n) (he : ∀ x, n x = m x) : NumP c m := (funext he : n = m) ▸ h

lemma P.test (hf : P c f) (r : Option Alphabet → Bool) :
    BitP c (fun x => r (f x).head?) := by
  refine (hf.choose r (P.const [.bit true]) (P.const [.bit false])).congr fun x => ?_
  dsimp only
  cases r (f x).head? <;> rfl

lemma BitP.choose (hb : BitP c b) (hf : P c f) (hg : P c g) :
    P c (fun x => if b x then f x else g x) := by
  refine (P.choose hb (fun a => a == some (.bit true)) hf hg).congr fun x => ?_
  cases b x <;> rfl

lemma BitP.branch (hb : BitP c b) (ht : BitP c t) (hu : BitP c u) :
    BitP c (fun x => if b x then t x else u x) := by
  refine (hb.choose ht hu).congr fun x => ?_
  dsimp only
  cases b x <;> rfl

lemma BitP.select (hb : BitP c b) (hn : NumP c n) (hm : NumP c m) :
    NumP c (fun x => if b x then n x else m x) := by
  refine (hb.choose hn hm).congr fun x => ?_
  dsimp only
  cases b x <;> rfl

lemma BitP.and (hb : BitP c b) (ht : BitP c t) : BitP c (fun x => b x && t x) :=
  (hb.branch ht (.const false)).congr fun x => by cases b x <;> rfl

lemma BitP.or (hb : BitP c b) (ht : BitP c t) : BitP c (fun x => b x || t x) :=
  (hb.branch (.const true) ht).congr fun x => by cases b x <;> rfl

lemma BitP.not (hb : BitP c b) : BitP c (fun x => !(b x)) :=
  (hb.branch (.const false) (.const true)).congr fun x => by cases b x <;> rfl

lemma BitP.eq (hb : BitP c b) (ht : BitP c t) : BitP c (fun x => b x == t x) :=
  (hb.branch ht ht.not).congr fun x => by cases b x <;> cases t x <;> rfl

lemma P.empty (hf : P c f) : BitP c (fun x => (f x).isEmpty) :=
  (hf.test Option.isNone).congr fun x => by cases f x <;> rfl

lemma NumP.le (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => decide (n x ≤ m x)) := by
  refine (P.empty (hn.sub hm)).congr fun x => ?_
  rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, unary_length, decide_eq_true_eq]
  exact Nat.sub_eq_zero_iff_le

lemma NumP.lt (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => decide (n x < m x)) :=
  hn.succ.le hm

lemma NumP.eq (hn : NumP c n) (hm : NumP c m) : BitP c (fun x => n x == m x) := by
  refine ((hn.le hm).and (hm.le hn)).congr fun x => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
  omega

lemma P.headEq (hf : P c f) (hg : P c g) :
    BitP c (fun x => (f x).head? == (g x).head?) := by
  have aux (l : List (Option Alphabet)) :
      BitP c (fun x => if (f x).head? ∈ l then (f x).head? == (g x).head? else false) := by
    induction l with
    | nil => simpa using (BitP.const (c := c) false)
    | cons a l ih =>
      refine ((hf.test (fun o => o == a)).branch (hg.test (fun o => a == o)) ih).congr
        fun x => ?_
      by_cases he : (f x).head? = a
      · simp [he]
      · simp [he]
  simpa using aux Finset.univ.toList

/-- Equality tests compare symbols, including an explicit end-of-word case.
Variable names can therefore be kept in their original binary representation. -/
lemma P.eq (hf : P c f) (hg : P c g) : BitP c (fun x => f x == g x) := by
  let len := fun x => (f x).length + (g x).length
  let mismatch := fun x (i : Fin (len x)) =>
    if (f x)[i.val]? == (g x)[i.val]? then ([] : W) else [.blank]
  have chk : P c (fun x => (List.finRange (len x)).flatMap (mismatch x)) := by
    refine P.flatFin (hf.len.add hg.len) mismatch ?_
    intro D d π e i hi
    have h := ((hf.pull e).drop hi).headEq ((hg.pull e).drop hi)
    exact (h.choose .nil (P.const [.blank])).congr fun y => by simp only [List.head?_drop, mismatch]
  refine chk.empty.congr fun x => ?_
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.flatMap_eq_nil_iff, beq_iff_eq]
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    by_cases hj : j < len x
    · have he := h ⟨j,hj⟩ (by simp)
      simpa [mismatch] using he
    · unfold len at hj
      rw [List.getElem?_eq_none (by omega : (f x).length ≤ j),
        List.getElem?_eq_none (by omega : (g x).length ≤ j)]
  · intro he i _
    simp [mismatch, he]

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem

def bits (n : ℕ) : W := (Computability.encodeNat n).map Computability.Γ'.bit

def oneBit (a : Alphabet) : Bool := a == .bit true

/-- The binary digits are least significant first. A carry runs through the
initial ones, turning each to zero, then replaces the next digit by one. -/
lemma bits_succ (n : ℕ) : bits (n+1) =
    List.replicate ((bits n).takeWhile oneBit).length (Computability.Γ'.bit false) ++
    [Computability.Γ'.bit true] ++ ((bits n).dropWhile oneBit).tail := by
  unfold bits Computability.encodeNat
  rw [Nat.cast_add_one, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih => exact congrArg (List.cons (Computability.Γ'.bit false)) ih

lemma bits_length (n : ℕ) : (bits n).length ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    have hl := congrArg List.length
      (List.takeWhile_append_dropWhile (p := oneBit) (l := bits n))
    rw [List.length_append] at hl
    rw [bits_succ, List.length_append, List.length_append, List.length_replicate,
      List.length_singleton, List.length_tail]
    omega

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Polynomial

lemma bits_injective : Function.Injective bits :=
  Computability.encodingNatΓ'.encode_injective

variable {A : Type} {c : Ctx A} {n m : A → ℕ} {r : A → W}

/-- Generate the binary expansion by repeated carries. Only list lengths
and the graph order are ever supplied as unary inputs. -/
lemma NumP.digits (hn : NumP c n) : P c (fun x => bits (n x)) := by
  obtain ⟨z,hz⟩ := hn.bound
  refine P.iterate hn (fun _ j => bits j) P.nil
    ⟨z, fun x j hj => (bits_length j).trans (hj.le.trans (hz x))⟩ ?_
  intro D d π e i hi hi' h
  refine (((h.takeWhile oneBit).replicate (.bit false) |>.append
    (P.const [.bit true])).append (h.dropWhile oneBit).tail).congr fun y => ?_
  exact (bits_succ (i y)).symm

lemma NumP.encode (hn : NumP c n) : P c (fun x => encodeNat (n x)) :=
  hn.digits.append (P.const [.comma])

/-- Bounded decoding does not convert a long variable name to unary.
It searches only up to a certified bound on a list length. -/
lemma read_bounded (h : P c (fun x => bits (n x))) (hm : NumP c m)
    (hbound : ∀ x, n x ≤ m x) : NumP c n := by
  obtain ⟨p,hp⟩ := hm.bound
  let F := fun x j => unary (min j (n x))
  have a : P c (fun x => F x (m x)) := by
    refine P.iterate hm F (P.nil.congr fun x => by simp [F, unary]) ⟨p, ?_⟩ ?_
    · intro x j hj
      rw [show F x j = unary (min j (n x)) from rfl, unary_length]
      exact (min_le_left ..).trans (hj.le.trans (hp x))
    · intro D d π e i hi hi' hprev
      have hv : NumP d (fun y => min (i y) (n (π y))) := hprev
      have he := hv.digits.eq (h.pull e)
      apply (he.select hv hv.succ).congr
      intro y
      simp only [beq_iff_eq, bits_injective.eq_iff]
      split <;> omega
  exact a.congr fun x => by simp [F, min_eq_right (hbound x)]

def digit (a : Alphabet) : Bool := !(a == .comma)

lemma scan_digits (u : List Bool) (w : W) :
    ((u.map Computability.Γ'.bit ++ [Computability.Γ'.comma]) ++ w).takeWhile digit = u.map Computability.Γ'.bit ∧
    (((u.map Computability.Γ'.bit ++ [Computability.Γ'.comma]) ++ w).dropWhile digit).tail = w := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u ih =>
    have ht : digit (.bit a) = true := rfl
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons_of_pos ht,
      List.dropWhile_cons_of_pos ht]
    exact ⟨congrArg (List.cons (Computability.Γ'.bit a)) ih.1, ih.2⟩

lemma P.field (h : P c (fun x => encodeNat (n x) ++ r x)) :
    P c (fun x => bits (n x)) :=
  (h.takeWhile digit).congr fun x => (scan_digits (Computability.encodeNat (n x)) (r x)).1

lemma P.after (h : P c (fun x => encodeNat (n x) ++ r x)) : P c r :=
  (h.dropWhile digit).tail.congr fun x => (scan_digits (Computability.encodeNat (n x)) (r x)).2

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem

/-- A record encoding that always consumes at least one symbol, together
with a polynomial-time operation for skipping one valid record. -/
structure Skippable {E : Type} (enc : E → W) : Prop where
  pos : ∀ a, 0 < (enc a).length
  skip : ∀ {A : Type} {c : Ctx A} (v : A → E) (r : A → W),
    P c (fun x => enc (v x) ++ r x) → P c r

variable {A E : Type} {c : Ctx A} {enc : E → W} {v : A → E}
    {xs : A → List E} {r : A → W} {n : A → ℕ}

/-- The symbols after an item are unconstrained. This allows random access
to records without first copying them into a delimited working format. -/
def Starts (c : Ctx A) (enc : E → W) (v : A → E) :=
  ∃ r : A → W, P c (fun x => enc (v x) ++ r x)

lemma Starts.whole (h : P c (fun x => enc (v x))) : Starts c enc v :=
  ⟨fun _ => [], h.congr fun _ => (List.append_nil _).symm⟩

lemma Starts.pull {D : Type} {d : Ctx D} {π : D → A}
    (h : Starts c enc v) (u : Extends c d π) : Starts d enc (fun y => v (π y)) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨fun y => r (π y), hr.pull u⟩

lemma Skippable.size (h : Skippable enc) (l : List E) : l.length ≤ (l.flatMap enc).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons, List.flatMap_cons, List.length_append]
    have := h.pos a
    omega

lemma list_head (h : P c (fun x => encodeList enc (xs x) ++ r x)) :
    P c (fun x => encodeNat (xs x).length ++ ((xs x).flatMap enc ++ r x)) :=
  h.congr fun _ => List.append_assoc ..

lemma Starts.len (h : Starts c (encodeList enc) xs) (hs : Skippable enc) :
    NumP c (fun x => (xs x).length) := by
  obtain ⟨r, hr⟩ := h
  have hh := list_head hr
  refine read_bounded hh.field hh.after.len (fun x => ?_)
  rw [List.length_append]
  exact (hs.size _).trans (Nat.le_add_right ..)

def restAt (enc : E → W) (l : List E) (r : W) (j : ℕ) : W :=
  (l.drop j).flatMap enc ++ r

lemma restAt_succ (enc : E → W) (l : List E) (r : W) (j : ℕ) (hj : j < l.length) :
    restAt enc l r j = enc (l.get ⟨j,hj⟩) ++ restAt enc l r (j+1) := by
  unfold restAt
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, List.append_assoc]
  rfl

lemma restAt_le (enc : E → W) (l : List E) (r : W) (j : ℕ) :
    (restAt enc l r j).length ≤ (l.flatMap enc ++ r).length := by
  have e : (l.take j).flatMap enc ++ restAt enc l r j = l.flatMap enc ++ r := by
    rw [restAt, ← List.append_assoc, ← List.flatMap_append, List.take_append_drop]
  rw [← e, List.length_append]
  exact Nat.le_add_left ..

lemma Skippable.drop (hs : Skippable enc)
    (h : P c (fun x => (xs x).flatMap enc ++ r x))
    (hn : NumP c n) (hle : ∀ x, n x ≤ (xs x).length) :
    P c (fun x => restAt enc (xs x) (r x) (n x)) := by
  obtain ⟨p,hp⟩ := h.bound
  refine P.iterate hn (fun x => restAt enc (xs x) (r x))
    (h.congr fun x => by simp [restAt])
    ⟨p, fun x j _ => (restAt_le _ _ _ j).trans (hp x)⟩ ?_
  intro D d π u i hi hi' hcur
  have hlt (y) := (hi y).trans_le (hle (π y))
  refine hs.skip (fun y => (xs (π y)).get ⟨i y, hlt y⟩) _ ?_
  exact hcur.congr fun y => restAt_succ _ _ _ _ (hlt y)

lemma encodeNat_pos (n : ℕ) : 0 < (encodeNat n).length := by
  simp [encodeNat]

lemma Skippable.list (hs : Skippable enc) : Skippable (encodeList enc) := by
  constructor
  · intro l
    rw [encodeList, List.length_append]
    exact (encodeNat_pos _).trans_le (Nat.le_add_right ..)
  · intro D d l r h
    have hn := Starts.len (c := d) (xs := l) (enc := enc) ⟨r,h⟩ hs
    exact (hs.drop (list_head h).after hn (fun _ => le_rfl)).congr fun x => by simp [restAt]

lemma Starts.get (h : Starts c (encodeList enc) xs) (hs : Skippable enc)
    (i : ∀ x, Fin (xs x).length) (hi : NumP c (fun x => (i x).val)) :
    Starts c enc (fun x => (xs x).get (i x)) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun x => restAt enc (xs x) (r x) ((i x).val+1), ?_⟩
  exact (hs.drop (list_head hr).after hi (fun x => (i x).isLt.le)).congr
    fun x => restAt_succ _ _ _ _ (i x).isLt

def litCode (a : ℕ × Bool) : W := encodeNat a.1 ++ [.bit a.2]

lemma lit_skip : Skippable litCode := by
  constructor
  · intro a
    simp [litCode]
  · intro D d l r h
    have h' : P d (fun x => encodeNat (l x).1 ++ (.bit (l x).2 :: r x)) :=
      h.congr fun x => List.append_assoc ..
    exact h'.after.tail

lemma Starts.variableName {l : A → ℕ × Bool} (h : Starts c litCode l) :
    P c (fun x => bits (l x).1) := by
  obtain ⟨r,hr⟩ := h
  have h' : P c (fun x => encodeNat (l x).1 ++ (.bit (l x).2 :: r x)) :=
    hr.congr fun x => List.append_assoc ..
  exact h'.field

lemma Starts.sign {l : A → ℕ × Bool} (h : Starts c litCode l) :
    BitP c (fun x => (l x).2) := by
  obtain ⟨r,hr⟩ := h
  have h' : P c (fun x => encodeNat (l x).1 ++ (.bit (l x).2 :: r x)) :=
    hr.congr fun x => List.append_assoc ..
  refine (h'.after.test (fun a => a == some (.bit true))).congr fun x => ?_
  cases (l x).2 <;> rfl

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem

abbrev Cl (φ : CNF) := Fin φ.length
abbrev Occ (φ : CNF) := Σ c : Cl φ, Fin (φ.get c).length

def lit {φ : CNF} (i : Occ φ) : ℕ × Bool := (φ.get i.1).get i.2

def occs (φ : CNF) : List (Occ φ) :=
  (List.finRange φ.length).flatMap fun c =>
    (List.finRange (φ.get c).length).map fun i => ⟨c, i⟩

def before {φ : CNF} (i j : Occ φ) : Bool :=
  decide (i.1.val < j.1.val) ||
    (i.1.val == j.1.val && decide (i.2.val < j.2.val))

def peers {φ : CNF} (i : Occ φ) : List (Occ φ) :=
  (occs φ).filter fun j => (lit j).1 == (lit i).1

def cyclic {φ : CNF} (i : Occ φ) : Occ φ := (peers i).formPerm i

def numBefore {φ : CNF} (i j : Occ φ) : ℕ :=
  ((peers i).filter fun k => before k j).length

def follows {φ : CNF} (i j : Occ φ) : Bool :=
  ((lit j).1 == (lit i).1) &&
    (numBefore i j == if numBefore i i + 1 == (peers i).length then 0 else numBefore i i + 1)

inductive Vtx (φ : CNF) where
  | lv (i : Occ φ)
  | lk (c : Cl φ)
  | lf (i : Occ φ)
  | rv (i : Occ φ)
  | rk (c : Cl φ)
  | rf (i : Occ φ)
  | tok (i : Occ φ) (b : Bool)
  | extra (c : Cl φ)

open Vtx

def vertices (φ : CNF) : List (Vtx φ) :=
  let cs := List.finRange φ.length
  let xs := occs φ
  xs.map lv ++ cs.map lk ++ xs.map lf ++ xs.map rv ++ cs.map rk ++ xs.map rf ++
    xs.map (fun i => tok i false) ++ xs.map (fun i => tok i true) ++ cs.map extra

def ahead {φ : CNF} : Vtx φ → Vtx φ → Bool
  | lv _, rv _ => true
  | lv i, tok j _ => i == j
  | rv j, tok i b => if b then j == i else j == cyclic i
  | lk c, rk d => c == d
  | lk c, tok i b => i.1 == c && (lit i).2 == b
  | rk _, tok _ _ | rk _, extra _ => true
  | lf i, rf j => i == j
  | lf _, tok _ _ | lf _, extra _ | rf _, tok _ _ | rf _, extra _ => true
  | _, _ => false

def adjBit {φ : CNF} (u v : Vtx φ) : Bool := ahead u v || ahead v u

def matrixWord (φ : CNF) : W :=
  encodeNat (vertices φ).length ++
  (vertices φ).flatMap fun u =>
    (vertices φ).map fun v => Computability.Γ'.bit (adjBit u v)

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Turing Vtx

lemma occs_mem {φ : CNF} (i : Occ φ) : i ∈ occs φ := by
  refine List.mem_flatMap.mpr ⟨i.1, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

lemma occs_ordered (φ : CNF) :
    (occs φ).Pairwise (fun i j => before i j = true) := by
  rw [occs, List.pairwise_flatMap]
  constructor
  · intro c _
    rw [List.pairwise_map, ← List.ofFn_id, List.pairwise_ofFn]
    intro i j hij
    simp [before, show i.val < j.val from hij]
  · rw [← List.ofFn_id, List.pairwise_ofFn]
    intro c d hcd x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    simp [before, show c.val < d.val from hcd]

lemma occs_nodup (φ : CNF) : (occs φ).Nodup := by
  apply (occs_ordered φ).imp
  intro i j h he
  subst j
  simp [before] at h

lemma before_rank {φ : CNF} (xs : List (Occ φ))
    (hs : xs.Pairwise (fun i j => before i j = true)) (k : ℕ) (hk : k < xs.length) :
    (xs.filter (fun x => before x xs[k])).length = k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, List.filter_eq_nil_iff.mpr ?_]
      · rfl
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [before]
      have hab := ha b hb
      simp [before] at hab ⊢
      omega
    | succ k =>
      have hlt : k < xs.length := Nat.lt_of_succ_lt_succ hk
      rw [List.getElem_cons_succ, List.filter_cons_of_pos (p := fun x => before x xs[k])
        (ha _ (List.getElem_mem hlt)),
        List.length_cons, ih hl k hlt]

/-- Filtered ranks implement the permutation, including a last-to-first edge. -/
lemma follows_eq {φ : CNF} (i j : Occ φ) : follows i j = (j == cyclic i) := by
  have hm (k : Occ φ) : k ∈ peers i ↔ (lit k).1 = (lit i).1 := by
    simp [peers, occs_mem]
  have hi := (hm i).mpr rfl
  have hd : (peers i).Nodup := (occs_nodup φ).filter _
  have ho : (peers i).Pairwise (fun a b => before a b = true) := (occs_ordered φ).filter _
  rw [Bool.eq_iff_iff]
  simp only [follows, Bool.and_eq_true, beq_iff_eq]
  by_cases h : (lit j).1 = (lit i).1
  · obtain ⟨m, hm', em⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨n, hn, en⟩ := List.mem_iff_getElem.mp ((hm j).mpr h)
    have hi' := before_rank _ ho m hm'
    have hj' := before_rank _ ho n hn
    rw [em] at hi'
    rw [en] at hj'
    have he : j = cyclic i ↔ n = (m + 1) % (peers i).length := by
      calc
        j = cyclic i ↔ (peers i)[n] = (peers i).formPerm (peers i)[m] := by
          rw [en, em]; rfl
        _ ↔ n = (m + 1) % (peers i).length := by
          rw [List.formPerm_apply_getElem _ hd, hd.getElem_inj_iff]
    simp only [h, true_and, numBefore, hi', hj', he]
    by_cases hw : m + 1 = (peers i).length
    · rw [if_pos hw, hw, Nat.mod_self]
    · rw [if_neg hw, Nat.mod_eq_of_lt (by omega)]
  · have hn : j ≠ cyclic i := by
      rintro rfl
      exact h ((hm _).mp (List.formPerm_apply_mem_of_mem hi))
    simp [h, hn]

abbrev Side (φ : CNF) := (Occ φ ⊕ Cl φ) ⊕ Occ φ
abbrev Tokens (φ : CNF) := (Occ φ × Bool) ⊕ Cl φ
abbrev Blocks (φ : CNF) := Side φ ⊕ Side φ ⊕ Tokens φ

/-- Relabel the three parts with constructor names for computing matrix entries. -/
def asVertex (φ : CNF) : Blocks φ ≃ Vtx φ where
  toFun
    | .inl (.inl (.inl i)) => lv i
    | .inl (.inl (.inr c)) => lk c
    | .inl (.inr i) => lf i
    | .inr (.inl (.inl (.inl i))) => rv i
    | .inr (.inl (.inl (.inr c))) => rk c
    | .inr (.inl (.inr i)) => rf i
    | .inr (.inr (.inl (i,b))) => tok i b
    | .inr (.inr (.inr c)) => extra c
  invFun
    | lv i => .inl (.inl (.inl i))
    | lk c => .inl (.inl (.inr c))
    | lf i => .inl (.inr i)
    | rv i => .inr (.inl (.inl (.inl i)))
    | rk c => .inr (.inl (.inl (.inr c)))
    | rf i => .inr (.inl (.inr i))
    | tok i b => .inr (.inr (.inl (i,b)))
    | extra c => .inr (.inr (.inr c))
  left_inv := by
    rintro (((i|c)|i)|((i|c)|i)|(⟨i,b⟩|c)) <;> rfl
  right_inv := by intro v; cases v <;> rfl

lemma vertices_mem {φ : CNF} (v : Vtx φ) : v ∈ vertices φ := by
  cases v with
  | tok i b => cases b <;> simp [vertices, occs_mem]
  | _ => simp [vertices, occs_mem]

lemma index_vertices (φ : CNF) :
    ∃ e : Blocks φ ≃ Fin (vertices φ).length,
      ∀ x, (vertices φ).get (e x) = asVertex φ x := by
  let g := (asVertex φ).symm ∘ (vertices φ).get
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (vertices_mem (asVertex φ x))
    exact ⟨i, by simp only [g, Function.comp_apply, hi, Equiv.symm_apply_apply]⟩
  have hoc : Function.Bijective (occs φ).get :=
    ⟨(occs_nodup φ).injective_get, fun i => List.mem_iff_get.mp (occs_mem i)⟩
  have hsize := Fintype.card_of_bijective hoc
  rw [Fintype.card_fin] at hsize
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, ?_⟩
    simp only [vertices, List.length_append, List.length_map, List.length_finRange,
      Blocks, Side, Tokens, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Cl, Fintype.card_fin]
    omega
  let e := Equiv.ofBijective g hg
  refine ⟨e.symm, fun x => (asVertex φ).symm.injective ?_⟩
  rw [Equiv.symm_apply_apply]
  exact e.apply_symm_apply x

def graphOf (φ : CNF) : GraphInput where
  order := (vertices φ).length
  adjacency i j := adjBit ((vertices φ).get i) ((vertices φ).get j)
  symmetric _ _ := Bool.or_comm _ _
  loopless i := by
    cases (vertices φ).get i <;> simp [adjBit, ahead]

lemma graph_word (φ : CNF) : encodeGraph (graphOf φ) = matrixWord φ := by
  let row := fun u : Vtx φ => (vertices φ).map fun v => Computability.Γ'.bit (adjBit u v)
  have he (u : Vtx φ) :
      (List.ofFn fun j : Fin (vertices φ).length =>
        Computability.Γ'.bit (adjBit u ((vertices φ).get j))) = row u :=
    List.ofFn_getElem_eq_map (vertices φ) (fun v => Computability.Γ'.bit (adjBit u v))
  unfold encodeGraph matrixWord
  simp only [graphOf, he, List.flatMap_def]
  exact congrArg (fun z : List W => encodeNat (vertices φ).length ++ z.flatten)
    (List.ofFn_getElem_eq_map (vertices φ) row)

set_option maxHeartbeats 800000 in
lemma graphFinish
    (h : ∀ f : CNF → GraphInput, (∀ φ, encodeGraph (f φ) = matrixWord φ) →
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph f)) :
    OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1.H1 := by
  refine ⟨graphOf, h graphOf graph_word, fun φ => ?_⟩
  obtain ⟨e₀, he⟩ := index_vertices φ
  let e : Blocks φ ≃ Fin (graphOf φ).order := e₀
  have ha (x y : Blocks φ) : (graphOf φ).graph.Adj (e x) (e y) ↔
      adjBit (asVertex φ x) (asVertex φ y) = true := by
    change adjBit ((vertices φ).get (e₀ x)) ((vertices φ).get (e₀ y)) = true ↔ _
    rw [he, he]
  refine ⟨occs φ, e, occs_nodup φ, fun i => occs_mem i,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ha]
  · rintro ((i|c)|i) ((j|d)|j) <;> exact Bool.false_ne_true
  · rintro ((i|c)|i) ((j|d)|j) <;> exact Bool.false_ne_true
  · rintro (⟨i,b⟩|c) (⟨j,a⟩|d) <;> exact Bool.false_ne_true
  · rintro i ((j|c)|j) <;> simp [asVertex, adjBit, ahead]
  · rintro i (⟨j,b⟩|c) <;> simp [asVertex, adjBit, ahead]
    exact eq_comm
  · rintro j (⟨i,b⟩|c)
    · cases b <;> simp [asVertex, adjBit, ahead, cyclic, peers, lit]
      rfl
    · simp [asVertex, adjBit, ahead]
  · rintro c ((j|d)|j) <;> simp [asVertex, adjBit, ahead]
    exact eq_comm
  · rintro c (⟨i,b⟩|d)
    · change (i.1 == c && (lit i).2 == b || false) = true ↔
        ∃ j : Occ φ, j.1 = c ∧ (Sum.inl (i,b) : Tokens φ) = .inl (j,(lit j).2)
      simp only [Bool.or_false, Bool.and_eq_true, beq_iff_eq, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · exact fun ⟨hc, hb⟩ => ⟨i, hc, rfl, hb.symm⟩
      · rintro ⟨j, hc, rfl, rfl⟩
        exact ⟨hc, rfl⟩
    · simp [asVertex, adjBit, ahead]
  · rintro c (⟨i,b⟩|d) <;> rfl
  · rintro i ((j|c)|j) <;> simp [asVertex, adjBit, ahead]
    exact eq_comm
  · rintro i (⟨j,b⟩|d) <;> rfl
  · rintro i (⟨j,b⟩|d) <;> rfl

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem

abbrev Input {A : Type} (c : Ctx A) (φ : A → CNF) :=
  Starts c (encodeList (encodeList litCode)) φ

/-- Both coordinates of a dependent occurrence index are stored in unary. -/
structure OccP {A : Type} (c : Ctx A) (φ : A → CNF) (i : ∀ x, Occ (φ x)) : Prop where
  cl : NumP c (fun x => (i x).1.val)
  pos : NumP c (fun x => (i x).2.val)

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {φ : A → CNF} {i j : ∀ x, Occ (φ x)}

lemma OccP.pull (h : OccP c φ i) (u : Extends c d π) :
    OccP d (fun y => φ (π y)) (fun y => i (π y)) :=
  ⟨h.cl.pull u, h.pos.pull u⟩

lemma OccP.record (h : OccP c φ i) (hφ : Input c φ) :
    Starts c litCode (fun x => lit (i x)) :=
  (hφ.get lit_skip.list (fun x => (i x).1) h.cl).get lit_skip (fun x => (i x).2) h.pos

lemma OccP.same (hi : OccP c φ i) (hj : OccP c φ j) (hφ : Input c φ) :
    BitP c (fun x => (lit (i x)).1 == (lit (j x)).1) := by
  refine ((hi.record hφ).variableName.eq (hj.record hφ).variableName).congr fun x => ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, bits_injective.eq_iff]

lemma same_pos {φ : CNF} (i j : Occ φ) :
    i.1.val = j.1.val ∧ i.2.val = j.2.val ↔ i = j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  constructor
  · rintro ⟨h,k⟩
    obtain rfl : a = c := Fin.ext h
    obtain rfl : b = d := Fin.ext k
    rfl
  · rintro e
    cases e
    exact ⟨rfl,rfl⟩

lemma OccP.eq (hi : OccP c φ i) (hj : OccP c φ j) : BitP c (fun x => i x == j x) := by
  refine ((hi.cl.eq hj.cl).and (hi.pos.eq hj.pos)).congr fun x => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, same_pos]

lemma OccP.earlier (hi : OccP c φ i) (hj : OccP c φ j) :
    BitP c (fun x => before (i x) (j x)) :=
  (hi.cl.lt hj.cl).or ((hi.cl.eq hj.cl).and (hi.pos.lt hj.pos))

lemma P.flatOccs (hφ : Input c φ) (v : ∀ x, Occ (φ x) → W)
    (hv : ∀ {E : Type} {e : Ctx E} {ρ : E → A}, Extends c e ρ →
      ∀ l : ∀ y, Occ (φ (ρ y)), OccP e (fun y => φ (ρ y)) l →
      P e (fun y => v (ρ y) (l y))) :
    P c (fun x => (occs (φ x)).flatMap (v x)) := by
  let row := fun x (a : Cl (φ x)) =>
    (List.finRange ((φ x).get a).length).flatMap fun b => v x ⟨a,b⟩
  have h : P c (fun x => (List.finRange (φ x).length).flatMap (row x)) := by
    refine P.flatFin (hφ.len lit_skip.list) row ?_
    intro E e ρ hρ a ha
    have hc := (hφ.pull hρ).get lit_skip.list a ha
    refine P.flatFin (hc.len lit_skip) (fun y b => v (ρ y) ⟨a y,b⟩) ?_
    intro Y u τ hτ b hb
    exact hv (hρ.trans hτ) (fun y => ⟨a (τ y), b y⟩) ⟨ha.pull hτ,hb⟩
  refine h.congr fun x => ?_
  simp only [occs, row, List.flatMap_assoc, List.flatMap_map]

lemma filter_tally {E : Type} (l : List E) (p : E → Bool) :
    (l.flatMap fun i => if p i then ([.blank] : W) else []).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp [h, ih]

lemma count_occs (hφ : Input c φ) (p : ∀ x, Occ (φ x) → Bool)
    (hp : ∀ {E : Type} {e : Ctx E} {ρ : E → A}, Extends c e ρ →
      ∀ l : ∀ y, Occ (φ (ρ y)), OccP e (fun y => φ (ρ y)) l →
      BitP e (fun y => p (ρ y) (l y))) :
    NumP c (fun x => ((occs (φ x)).filter (p x)).length) := by
  have h := P.flatOccs hφ (fun x a => if p x a then ([.blank] : W) else [])
    (fun u l hl => (hp u l hl).choose (P.const [.blank]) P.nil)
  exact h.len.congr fun _ => filter_tally _ _

lemma OccP.total (hi : OccP c φ i) (hφ : Input c φ) :
    NumP c (fun x => (peers (i x)).length) :=
  count_occs hφ (fun x a => (lit a).1 == (lit (i x)).1)
    (fun u _ h => h.same (hi.pull u) (hφ.pull u))

lemma OccP.rank (hi : OccP c φ i) (hj : OccP c φ j) (hφ : Input c φ) :
    NumP c (fun x => numBefore (i x) (j x)) := by
  have h := count_occs hφ (fun x a => ((lit a).1 == (lit (i x)).1) && before a (j x))
    (fun u _ h => (h.same (hi.pull u) (hφ.pull u)).and (h.earlier (hj.pull u)))
  exact h.congr fun x => by simp only [numBefore, peers, List.filter_filter, Bool.and_comm]

lemma OccP.cycleEq (hi : OccP c φ i) (hj : OccP c φ j) (hφ : Input c φ) :
    BitP c (fun x => j x == cyclic (i x)) := by
  let r := (hi.rank hi hφ).succ
  have h : BitP c (fun x => follows (i x) (j x)) :=
    (hj.same hi hφ).and ((hi.rank hj hφ).eq
      ((r.eq (hi.total hφ)).select (.const 0) r))
  exact h.congr fun _ => follows_eq _ _

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Vtx

/-- Each vertex block is generated separately, so its constructor is
known in the code and only its indices and token bit need computing. -/
inductive VtxP {A : Type} (c : Ctx A) (φ : A → CNF) : (∀ x, Vtx (φ x)) → Prop where
  | lv {i} : OccP c φ i → VtxP c φ (fun x => Vtx.lv (i x))
  | lk {a : ∀ x, Cl (φ x)} : NumP c (fun x => (a x).val) → VtxP c φ (fun x => Vtx.lk (a x))
  | lf {i} : OccP c φ i → VtxP c φ (fun x => Vtx.lf (i x))
  | rv {i} : OccP c φ i → VtxP c φ (fun x => Vtx.rv (i x))
  | rk {a : ∀ x, Cl (φ x)} : NumP c (fun x => (a x).val) → VtxP c φ (fun x => Vtx.rk (a x))
  | rf {i} : OccP c φ i → VtxP c φ (fun x => Vtx.rf (i x))
  | tok {i b} : OccP c φ i → BitP c b → VtxP c φ (fun x => Vtx.tok (i x) (b x))
  | extra {a : ∀ x, Cl (φ x)} : NumP c (fun x => (a x).val) → VtxP c φ (fun x => Vtx.extra (a x))

variable {A D : Type} {c : Ctx A} {d : Ctx D} {π : D → A}
    {φ : A → CNF} {v w : ∀ x, Vtx (φ x)}

lemma VtxP.pull (h : VtxP c φ v) (u : Extends c d π) :
    VtxP d (fun y => φ (π y)) (fun y => v (π y)) := by
  cases h with
  | lv hi => exact .lv (hi.pull u)
  | lk ha => exact .lk (ha.pull u)
  | lf hi => exact .lf (hi.pull u)
  | rv hi => exact .rv (hi.pull u)
  | rk ha => exact .rk (ha.pull u)
  | rf hi => exact .rf (hi.pull u)
  | tok hi hb => exact .tok (hi.pull u) (hb.pull u)
  | extra ha => exact .extra (ha.pull u)

lemma finBit {n : A → ℕ} {i j : ∀ x, Fin (n x)}
    (hi : NumP c (fun x => (i x).val)) (hj : NumP c (fun x => (j x).val)) :
    BitP c (fun x => i x == j x) :=
  (hi.eq hj).congr fun x => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.ext_iff]

set_option maxHeartbeats 800000 in
lemma VtxP.forward (hv : VtxP c φ v) (hw : VtxP c φ w) (hφ : Input c φ) :
    BitP c (fun x => ahead (v x) (w x)) := by
  cases hv <;> cases hw <;> simp only [ahead] <;> try exact BitP.const _
  · rename_i hi _ _ hj hb
    exact hi.eq hj
  · rename_i hi _ hj
    exact finBit hi hj
  · rename_i hi _ _ hj hb
    exact (finBit hj.cl hi).and ((hj.record hφ).sign.eq hb)
  · rename_i hi _ hj
    exact hi.eq hj
  · rename_i hj _ _ hi hb
    exact hb.branch (hj.eq hi) (hi.cycleEq hj hφ)

lemma VtxP.adj (hv : VtxP c φ v) (hw : VtxP c φ w) (hφ : Input c φ) :
    BitP c (fun x => adjBit (v x) (w x)) :=
  (hv.forward hw hφ).or (hw.forward hv hφ)

lemma P.flatVertices (hφ : Input c φ) (f : ∀ x, Vtx (φ x) → W)
    (hf : ∀ {E : Type} {e : Ctx E} {ρ : E → A}, Extends c e ρ →
      ∀ a : ∀ y, Vtx (φ (ρ y)), VtxP e (fun y => φ (ρ y)) a →
      P e (fun y => f (ρ y) (a y))) :
    P c (fun x => (vertices (φ x)).flatMap (f x)) := by
  simp only [vertices, List.flatMap_append, List.flatMap_map]
  repeat' apply P.append
  all_goals first | apply P.flatOccs hφ | apply P.flatFin (hφ.len lit_skip.list)
  all_goals intro E e ρ hρ a ha
  · exact hf hρ _ (.lv ha)
  · exact hf hρ _ (.lk ha)
  · exact hf hρ _ (.lf ha)
  · exact hf hρ _ (.rv ha)
  · exact hf hρ _ (.rk ha)
  · exact hf hρ _ (.rf ha)
  · exact hf hρ _ (.tok ha (.const false))
  · exact hf hρ _ (.tok ha (.const true))
  · exact hf hρ _ (.extra ha)

lemma matrix_poly (hφ : Input c φ) : P c (fun x => matrixWord (φ x)) := by
  have hn : NumP c (fun x => (vertices (φ x)).length) := by
    have hu := P.flatVertices hφ (fun _ _ => ([.blank] : W)) (fun _ _ _ => P.const _)
    refine hu.len.congr fun x => ?_
    rw [← List.map_eq_flatMap, List.length_map]
  refine hn.encode.append (P.flatVertices hφ
    (fun x u => (vertices (φ x)).map fun v => Computability.Γ'.bit (adjBit u v)) ?_)
  intro E e ρ hρ a ha
  simp only [List.map_eq_flatMap]
  refine P.flatVertices (hφ.pull hρ)
    (fun y b => [Computability.Γ'.bit (adjBit (a y) b)]) ?_
  intro Y z τ hτ b hb
  exact (ha.pull hτ).adj hb (hφ.pull (hρ.trans hτ))

end HFactorTM

namespace HFactorTM
open OMA.S_opg_complexity_of_the_h_factor_problem
open Turing Polynomial

def start {A : Type} (ea : A → W) : Ctx A where
  size x := (ea x).length
  depth := 1
  regs x := single (ea x)

lemma input_known {A : Type} (ea : A → W) : P (start ea) ea := by
  refine P.readAs 0 Nat.zero_lt_one (fun x => by simp [start, single, put])
    ⟨X, fun x => ?_⟩
  rw [eval_X]
  exact le_rfl

lemma run_output {A : Type} {ea f : A → W} (hf : P (start ea) f) :
    ∃ (a : Cmd) (p : Polynomial ℕ),
      ∀ x, Run a (single (ea x)) (single (f x)) (p.eval (ea x).length) := by
  obtain ⟨a,p,ha⟩ := hf.reverse 1 le_rfl
  obtain ⟨q,hq⟩ := hf.bound
  refine ⟨.seq a (replaceAt 0 1), p + (C 2*X + 1 + (C 3*q + 1)), fun x => ?_⟩
  have hs : Fresh (single (ea x)) 1 := by
    intro i hi
    simp [single, put, Function.update_of_ne (by omega : i ≠ 0)]
  have h₁ := ha x (single (ea x)) (fun _ _ => rfl) hs
  have h₂ := run_replace (single (ea x)) (by decide : 0 ≠ 1) (hs _ le_rfl) (f x)
  rw [show single (ea x) 0 = ea x from Function.update_self ..,
    show put (single (ea x)) 0 (f x) = single (f x) from Function.update_idem ..] at h₂
  apply (h₁.seq h₂).mono
  have h : (f x).length ≤ q.eval (ea x).length := hq x
  simp only [start, eval_add, eval_mul, eval_C, eval_X, eval_one]
  omega

end HFactorTM

open HFactorTM OMA.S_opg_complexity_of_the_h_factor_problem

theorem OMA.solution : OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1.H1 := by
  apply graphFinish
  intro f hf
  have hφ : Input (start encodeCNF) (fun φ => φ) := Starts.whole (input_known encodeCNF)
  obtain ⟨a,p,hp⟩ := run_output (matrix_poly hφ)
  exact HFactorTM.compile encodeCNF encodeGraph f a p (fun φ => by rw [hf]; exact hp φ)
