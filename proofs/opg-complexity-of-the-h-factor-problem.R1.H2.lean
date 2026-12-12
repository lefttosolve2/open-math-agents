import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1

-- Credit: @dywsy21
/-!
## Dense multipartite factors

Write a and b for the two smallest parts. The reduction works for any
fixed real density strictly below the critical threshold.

* HFactorTM compiles bounded stack programs to TM2. The compiler, the
  polynomial operations and the occurrence-cycle computations come from
  our CNF to tripartite graph reduction (PR 268758).
* DensePacking.cnf_match encodes CNF as three-dimensional matching.
  Each candidate triple has a+b pins. On each pin a private leaf forces
  the a anchors into its row. The remaining seat can take a socket or an
  external vertex. Freed sockets must fill a whole row of their own,
  forcing all pins of the triple to make the same choice.
* DensePacking.Bottle adds the complete multipartite padding of Kühn
  and Osthus (SODA 2006, Theorem 3.1). A weighted count separates the
  rows lying over input bicliques from the rows paid for by the bottle.
* DensePacking.Scan enumerates sums and products without repetitions.
  All triples are enumerated, with access to external vertices enabled
  exactly for admissible triples. The final machine writes the graph
  order and both dimensions of the adjacency matrix in enumeration order.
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

namespace DensePacking
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM

/- The following occurrence-matching argument is due to @Eloitor in the
clique branch. Here we use its three-dimensional matching directly. -/

/-- Extend an injection on the first summand by filling its complement. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-complexity-of-the-h-factor-problem.R1.H1.R1.lean#L225-L236 (via LTS Wiki)
lemma fill_tokens {A D T : Type} [Fintype A] [Fintype D] [Fintype T]
    (hc : Fintype.card (A ⊕ D) = Fintype.card T)
    (f : A → T) (hi : Function.Injective f) :
    ∃ u : (A ⊕ D) ≃ T, ∀ x, u (.inl x) = f x := by
  classical
  let e := Equiv.ofInjective f hi
  have he : Fintype.card (Set.range f) = Fintype.card A := (Fintype.card_congr e).symm
  have hd : Fintype.card D = Fintype.card (↥(Set.range f)ᶜ) := by
    rw [Fintype.card_compl_set, he, ← hc, Fintype.card_sum]
    omega
  exact ⟨(Equiv.sumCongr e (Fintype.equivOfCardEq hd)).trans
    (Equiv.Set.sumCompl (Set.range f)), fun _ => rfl⟩

/- Pick the edge corresponding to the assignment at each occurrence.
It consumes the opposite token. Every clause can take a different free
token because each occurrence belongs to just one clause. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-complexity-of-the-h-factor-problem.R1.H1.R1.lean#L252-L304 (via LTS Wiki)
lemma matching_of_assignment {I C : Type}
    (lit : I → ℕ × Bool) (cl : I → C) (σ : Equiv.Perm I)
    (hσ : ∀ i j, (∃ n : ℕ, (σ^[n]) i = j) ↔ (lit i).1 = (lit j).1)
    (tri : ((I ⊕ C) ⊕ I) → ((I ⊕ C) ⊕ I) → ((I × Bool) ⊕ C) → Prop)
    (hv : ∀ i j t, tri (.inl (.inl i)) j t ↔
      ∃ b : Bool, j = .inl (.inl (if b then σ i else i)) ∧ t = .inl (i,!b))
    (hc : ∀ c j t, tri (.inl (.inr c)) j t ↔
      j = .inl (.inr c) ∧ ∃ i, cl i = c ∧ t = .inl (i,(lit i).2))
    (hf : ∀ i j t, tri (.inr i) j t ↔ j = .inr i)
    [Fintype I] [Fintype C] (v : ℕ → Bool)
    (hs : ∀ c, ∃ i, cl i = c ∧ v (lit i).1 = (lit i).2) :
    ∃ (r : Equiv.Perm ((I ⊕ C) ⊕ I)) (u : ((I ⊕ C) ⊕ I) ≃ ((I × Bool) ⊕ C)),
      ∀ i, tri i (r i) (u i) := by
  choose w hw htrue using hs
  let val := fun i => v (lit i).1
  let next := fun i => if val i then σ i else i
  have hval (i) : val (σ i) = val i := by
    have := (hσ i (σ i)).mp ⟨1, rfl⟩
    exact congrArg v this.symm
  have hkeep (i) : val (next i) = val i := by
    unfold next
    split <;> simp [hval]
  have hn : Function.Injective next := by
    intro i j he
    have heq : val i = val j := (hkeep i).symm.trans ((congrArg val he).trans (hkeep j))
    unfold next at he
    rw [heq] at he
    split at he
    · exact σ.injective he
    · exact he
  let p := Equiv.ofBijective next ⟨hn, Finite.surjective_of_injective hn⟩
  let r := Equiv.sumCongr (Equiv.sumCongr p (Equiv.refl C)) (Equiv.refl I)
  let f : (I ⊕ C) → ((I × Bool) ⊕ C) :=
    Sum.elim (fun i => .inl (i,!val i)) (fun c => .inl (w c,(lit (w c)).2))
  have hdis (i : I) (c : C) : f (.inl i) ≠ f (.inr c) := by
    intro he
    have he' : (i,!val i) = (w c,(lit (w c)).2) := Sum.inl.inj he
    have hbad := (Prod.mk.inj he').2
    rw [(Prod.mk.inj he').1] at hbad
    have hgood : val (w c) = (lit (w c)).2 := htrue c
    rw [hgood] at hbad
    cases heq : (lit (w c)).2 <;> simp [heq] at hbad
  have hi : Function.Injective f := by
    rintro (i | c) (j | d) he
    · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj he)).1
    · exact (hdis i d he).elim
    · exact (hdis j c he.symm).elim
    · apply congrArg Sum.inr
      have hw' : w c = w d := (Prod.mk.inj (Sum.inl.inj he)).1
      exact (hw c).symm.trans ((congrArg cl hw').trans (hw d))
  have hncard : Fintype.card ((I ⊕ C) ⊕ I) = Fintype.card ((I × Bool) ⊕ C) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨u, hu⟩ := fill_tokens hncard f hi
  refine ⟨r, u, ?_⟩
  rintro ((i | c) | i)
  · rw [hv, hu]
    exact ⟨val i, rfl, rfl⟩
  · rw [hc, hu]
    exact ⟨rfl, w c, hw c, rfl⟩
  · exact (hf _ _ _).mpr rfl

/- Injectivity of the right-hand matching propagates every true choice
around the entire variable cycle. Injectivity on tokens then rules out a
clause using a token already consumed by a variable. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-complexity-of-the-h-factor-problem.R1.H1.R1.lean#L309-L347 (via LTS Wiki)
lemma assignment_of_matching {I C : Type}
    (lit : I → ℕ × Bool) (cl : I → C) (σ : Equiv.Perm I)
    (hσ : ∀ i j, (∃ n : ℕ, (σ^[n]) i = j) ↔ (lit i).1 = (lit j).1)
    (tri : ((I ⊕ C) ⊕ I) → ((I ⊕ C) ⊕ I) → ((I × Bool) ⊕ C) → Prop)
    (hv : ∀ i j t, tri (.inl (.inl i)) j t ↔
      ∃ b : Bool, j = .inl (.inl (if b then σ i else i)) ∧ t = .inl (i,!b))
    (hc : ∀ c j t, tri (.inl (.inr c)) j t ↔
      j = .inl (.inr c) ∧ ∃ i, cl i = c ∧ t = .inl (i,(lit i).2))
    (r : Equiv.Perm ((I ⊕ C) ⊕ I))
    (u : ((I ⊕ C) ⊕ I) ≃ ((I × Bool) ⊕ C)) (h : ∀ i, tri i (r i) (u i)) :
    ∃ v : ℕ → Bool, ∀ c, ∃ i, cl i = c ∧ v (lit i).1 = (lit i).2 := by
  classical
  have hvar (i : I) := (hv i _ _).mp (h (.inl (.inl i)))
  choose b hr hu using hvar
  have hprop (i : I) (hi : b i = true) : b (σ i) = true := by
    by_contra hfalse
    have he : r (.inl (.inl i)) = r (.inl (.inl (σ i))) := by
      rw [hr i, hr (σ i), if_pos hi, if_neg hfalse]
    have he' : i = σ i := Sum.inl.inj (Sum.inl.inj (r.injective he))
    exact hfalse (he' ▸ hi)
  have hall (i : I) (hi : b i = true) (n : ℕ) : b ((σ^[n]) i) = true := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hprop _ ih
  let v : ℕ → Bool := fun x => decide (∃ i, (lit i).1 = x ∧ b i = true)
  have hvb (i : I) : v (lit i).1 = b i := by
    apply Bool.eq_iff_iff.mpr
    simp only [v, decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj,hb⟩
      obtain ⟨n, hn⟩ := (hσ j i).mpr hj
      exact hn ▸ hall j hb n
    · exact fun hb => ⟨i,rfl,hb⟩
  refine ⟨v, fun c => ?_⟩
  obtain ⟨_,i,hic,ht⟩ := (hc c _ _).mp (h (.inl (.inr c)))
  refine ⟨i,hic,?_⟩
  rw [hvb]
  have hne : (lit i).2 ≠ !b i := by
    intro he
    rw [he] at ht
    have heq := u.injective (ht.trans (hu i).symm)
    cases Sum.inl.inj heq
  cases hbi : b i <;> cases hli : (lit i).2 <;> simp_all only [Bool.not_true,
    Bool.not_false, ne_eq, not_true_eq_false]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-complexity-of-the-h-factor-problem.R1.H1.R1.lean#L350-L367 (via LTS Wiki)
lemma sat_by_occurrence (φ : CNF) :
    let I := Σ c : Fin φ.length, Fin (φ.get c).length
    let lit := fun i : I => (φ.get i.1).get i.2
    Satisfiable φ ↔ ∃ v : ℕ → Bool, ∀ c : Fin φ.length,
      ∃ i : I, i.1 = c ∧ v (lit i).1 = (lit i).2 := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v, fun c => ?_⟩
    obtain ⟨l,hl,he⟩ := hv _ (φ.get_mem c)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    exact ⟨⟨c,j⟩,rfl,he⟩
  · rintro ⟨v,hv⟩
    refine ⟨v, fun clause h => ?_⟩
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp h
    obtain ⟨⟨d,j⟩,hd,he⟩ := hv c
    change d = c at hd
    subst c
    exact ⟨_, (φ.get d).get_mem j, he⟩

/-- Cycling the filtered lists gives a permutation. Two occurrences are in
the same orbit exactly when they refer to the same variable. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-complexity-of-the-h-factor-problem.R1.H1.R1.lean#L371-L420 (via LTS Wiki)
lemma variable_cycles {I : Type} [DecidableEq I] [Fintype I] (x : I → ℕ)
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    ∃ σ : Equiv.Perm I,
      (∀ i, σ i = (xs.filter fun j => x j == x i).formPerm i) ∧
      ∀ i j, (∃ n : ℕ, (σ^[n]) i = j) ↔ x i = x j := by
  let l := fun a => xs.filter fun j => x j == a
  let s := fun i => (l (x i)).formPerm i
  have hm (i : I) (a : ℕ) : i ∈ l a ↔ x i = a := by
    simp [l, hall i]
  have hx (i) : x (s i) = x i :=
    (hm _ _).mp (List.formPerm_apply_mem_of_mem ((hm i (x i)).mpr rfl))
  have hi : Function.Injective s := by
    intro i j h
    have he := (hx i).symm.trans ((congrArg x h).trans (hx j))
    unfold s at h
    rw [he] at h
    exact (l (x j)).formPerm.injective h
  let σ : Equiv.Perm I := Equiv.ofBijective s ⟨hi, Finite.surjective_of_injective hi⟩
  have hiter (n : ℕ) (i : I) : x ((σ^[n]) i) = x i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hx _).trans ih
  have hpow (n : ℕ) (i : I) :
      (σ^[n]) i = ((l (x i)).formPerm ^ n) i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
      change (l (x ((σ^[n]) i))).formPerm ((σ^[n]) i) = _
      rw [hiter, ih]
  refine ⟨σ, fun _ => rfl, fun i j => ?_⟩
  constructor
  · rintro ⟨n,rfl⟩
    exact (hiter n i).symm
  · intro he
    let ys := l (x i)
    have hnd : ys.Nodup := hn.filter _
    obtain ⟨p,hp,hpi⟩ := List.mem_iff_getElem.mp (show i ∈ ys from (hm _ _).mpr rfl)
    obtain ⟨q,hq,hqj⟩ := List.mem_iff_getElem.mp (show j ∈ ys from (hm _ _).mpr he.symm)
    refine ⟨ys.length - p + q, ?_⟩
    rw [hpow]
    change (ys.formPerm ^ (ys.length - p + q)) i = j
    rw [← hpi, List.formPerm_pow_apply_getElem ys hnd]
    have heq : (p + (ys.length - p + q)) % ys.length = q := by
      rw [show p + (ys.length - p + q) = q + ys.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    simp only [heq]
    exact hqj

abbrev Triple (X : Type) := X × X × X

def Perfect {X : Type} (good : Triple X → Bool) : Prop :=
  ∃ r u : Equiv.Perm X, ∀ i, good (i, r i, u i) = true

/-- The two copies of the occurrences label the negative and positive tokens. -/
def token (φ : CNF) : Side φ ≃ Tokens φ where
  toFun
    | .inl (.inl i) => .inl (i,false)
    | .inl (.inr c) => .inr c
    | .inr i => .inl (i,true)
  invFun
    | .inl (i,false) => .inl (.inl i)
    | .inl (i,true) => .inr i
    | .inr c => .inl (.inr c)
  left_inv := by rintro ((i|c)|i) <;> rfl
  right_inv := by rintro (⟨i,b⟩|c) <;> [cases b <;> rfl; rfl]

def admissible {φ : CNF} : Side φ → Side φ → Tokens φ → Bool
  | .inl (.inl i), .inl (.inl j), .inl (k,b) =>
      k == i && if b then j == i else j == cyclic i
  | .inl (.inr c), .inl (.inr d), .inl (i,b) =>
      d == c && i.1 == c && b == (lit i).2
  | .inr i, .inr j, _ => j == i
  | _, _, _ => false

def good (φ : CNF) (d : Triple (Side φ)) : Bool :=
  admissible d.1 d.2.1 (token φ d.2.2)

lemma variable_match {φ : CNF} (i : Occ φ) (j : Side φ) (t : Tokens φ) :
    admissible (.inl (.inl i)) j t = true ↔
      ∃ b : Bool, j = .inl (.inl (if b then cyclic i else i)) ∧ t = .inl (i,!b) := by
  rcases j with ((j|c)|j) <;> rcases t with (⟨k,b⟩|c') <;>
    simp [admissible, Bool.exists_bool]
  cases b <;> simp [and_comm]

lemma clause_match {φ : CNF} (c : Cl φ) (j : Side φ) (t : Tokens φ) :
    admissible (.inl (.inr c)) j t = true ↔
      j = .inl (.inr c) ∧ ∃ i : Occ φ, i.1 = c ∧ t = .inl (i,(lit i).2) := by
  rcases j with ((j|d)|j) <;> rcases t with (⟨k,b⟩|c') <;>
    simp only [admissible, Bool.and_eq_true, beq_iff_eq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, and_false, false_and, exists_false,
      iff_self, and_assoc, and_congr_right_iff]
  intro hj
  constructor
  · rintro ⟨hk,hb⟩
    exact ⟨k,hk,rfl,hb⟩
  · rintro ⟨i,hi,rfl,hb⟩
    exact ⟨hi,hb⟩

lemma filler_match {φ : CNF} (i : Occ φ) (j : Side φ) (t : Tokens φ) :
    admissible (.inr i) j t = true ↔ j = .inr i := by
  rcases j with ((j|d)|j) <;> cases t <;> simp [admissible]

lemma cnf_match (φ : CNF) : Satisfiable φ ↔ Perfect (good φ) := by
  let cl : Occ φ → Cl φ := fun i => i.1
  let tri : Side φ → Side φ → Tokens φ → Prop := fun i j t => admissible i j t = true
  obtain ⟨σ,hs,hσ⟩ := variable_cycles (fun i : Occ φ => (lit i).1) (occs φ)
    (occs_nodup φ) (fun i => occs_mem i)
  have hv : ∀ i j t, tri (.inl (.inl i)) j t ↔
      ∃ b : Bool, j = .inl (.inl (if b then σ i else i)) ∧ t = .inl (i,!b) := by
    intro i j t
    rw [hs]
    exact variable_match i j t
  refine (sat_by_occurrence φ).trans ?_
  constructor
  · rintro ⟨v,hv'⟩
    obtain ⟨r,u,hu⟩ := matching_of_assignment lit cl σ hσ tri hv clause_match filler_match v hv'
    refine ⟨r,u.trans (token φ).symm,fun i => ?_⟩
    simp only [good, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hu i
  · rintro ⟨r,u,hu⟩
    exact assignment_of_matching lit cl σ hσ tri hv clause_match r (u.trans (token φ)) hu

end DensePacking

namespace DensePacking

/-- Rows indexed by R, with a fixed number of seats on each side. -/
def Tiled {R A B : Type} (g : R × (A ⊕ B) → R × (A ⊕ B) → Bool) : Prop :=
  ∃ e : Equiv.Perm (R × (A ⊕ B)), ∀ j a b, g (e (j,.inl a)) (e (j,.inr b)) = true

/-- A row of an array contains exactly one vertex per seat. -/
def row {R K : Type} (e : Equiv.Perm (R × K)) (v : R × K) : R := (e.symm v).1

@[simp] lemma row_apply {R K : Type} (e : Equiv.Perm (R × K)) (j : R) (s : K) :
    row e (e (j,s)) = j := by simp [row]

lemma row_full {K Y : Type} [Finite K] (f g : K → Y)
    (hf : Function.Injective f)
    (h : ∀ i, ∃ k, f i = g k) : ∀ k, ∃ i, f i = g k := by
  choose p hp using h
  have hi : Function.Injective p := by
    intro i j he
    exact hf ((hp i).trans (by rw [he, ← hp j]))
  intro k
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hi k
  exact ⟨i,hp i⟩

/-- A pin has an anchor for each vertex on the small side and a leaf
for each vertex on the large side. One distinguished leaf is a socket.
All the other leaves are private to the pin. -/
structure Shape (A B : Type) where
  a₀ : A
  b₀ : B
  b₁ : B
  diff : b₁ ≠ b₀
  emb : A ↪ B

abbrev Pin (X A B : Type) := Triple X × (A ⊕ B)
abbrev Group (X A B : Type) := X ⊕ Pin X A B
abbrev Site (X A B : Type) := Group X A B × (A ⊕ B)

namespace Shape

variable {X A B : Type} [DecidableEq B] (P : Shape A B)

def pick (d : Triple X) : A ⊕ B → X
  | .inl _ => d.1
  | .inr b => if b = P.b₀ then d.2.1 else d.2.2

def port (p : Pin X A B) : Site X A B := (.inl (P.pick p.1 p.2), p.2)
def anchor (p : Pin X A B) (a : A) : Site X A B := (.inr p,.inl a)
def leaf (p : Pin X A B) (b : B) : Site X A B := (.inr p,.inr b)
def socket (p : Pin X A B) := leaf p P.b₀

lemma pick_surj (l r : Equiv.Perm X) (s : A ⊕ B) (x : X) :
    ∃ i, P.pick (i,l i,r i) s = x := by
  cases s with
  | inl => exact ⟨x,rfl⟩
  | inr b =>
    by_cases h : b = P.b₀
    · exact ⟨l.symm x,by simp [pick,h]⟩
    · exact ⟨r.symm x,by simp [pick,h]⟩

variable [DecidableEq X] [DecidableEq A] (g : Triple X → Bool)

/-- The only edges between different pins are those of the socket clique
of each triple. Only admissible triples have access to the external ports. -/
def arc : Site X A B → Site X A B → Bool
  | (.inr p,.inl _), (.inr q,.inr _) => decide (p = q)
  | (.inr p,.inl _), (.inl x,s) => g p.1 && decide (P.pick p.1 p.2 = x) && decide (p.2 = s)
  | (.inr p,.inr b), (.inr q,.inr c) =>
    decide (b = P.b₀) && decide (c = P.b₀) && decide (p.1 = q.1) && decide (p.2 ≠ q.2)
  | _, _ => false

def base (x y : Site X A B) : Bool := P.arc g x y || P.arc g y x

lemma base_symm (x y : Site X A B) : P.base g x y = P.base g y x :=
  Bool.or_comm _ _

lemma base_irrefl (x : Site X A B) : P.base g x x = false := by
  rcases x with ⟨x|p,a|b⟩ <;> simp [base,arc]

lemma own (p : Pin X A B) (a : A) (b : B) :
    P.base g (anchor p a) (leaf p b) = true := by simp [base,arc,anchor,leaf]

lemma access (p : Pin X A B) (a : A) (h : g p.1 = true) :
    P.base g (anchor p a) (P.port p) = true := by simp [base,arc,anchor,port,h]

lemma socket_link (d : Triple X) (i j : A ⊕ B) (h : i ≠ j) :
    P.base g (P.socket (d,i)) (P.socket (d,j)) = true := by
  simp [base,arc,socket,leaf,h]

/-- For a chosen triple each pin replaces its socket by its port.
All its sockets form one further row. -/
lemma tile_of_perfect [Fintype X] [Fintype A] [Fintype B] (h : Perfect g) :
    Tiled (P.base g) := by
  obtain ⟨l,r,hg⟩ := h
  let d : X → Triple X := fun i => (i,l i,r i)
  let f : Site X A B → Site X A B
    | (.inl i,s) => P.socket (d i,s)
    | (.inr p,.inl a) => anchor p a
    | (.inr p,.inr b) =>
        if b = P.b₀ ∧ d p.1.1 = p.1 then P.port p else leaf p b
  have hf : Function.Surjective f := by
    rintro ⟨x|p,s⟩
    · obtain ⟨i,hi⟩ := P.pick_surj l r s x
      refine ⟨P.socket (d i,s),?_⟩
      change (if P.b₀ = P.b₀ ∧ d i = d i then P.port (d i,s) else _) = _
      rw [if_pos ⟨rfl,rfl⟩]
      exact Prod.ext (congrArg Sum.inl hi) rfl
    · cases s with
      | inl a => exact ⟨anchor p a,rfl⟩
      | inr b =>
        by_cases he : b = P.b₀ ∧ d p.1.1 = p.1
        · refine ⟨(.inl p.1.1,p.2),?_⟩
          change P.socket (d p.1.1,p.2) = _
          rw [he.2,he.1]
          rfl
        · exact ⟨leaf p b,if_neg he⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,rfl⟩),?_⟩
  rintro (x|p) a b
  · exact P.socket_link g (d x) (.inl a) (.inr b) (by simp)
  · change P.base g (anchor p a)
      (if b = P.b₀ ∧ d p.1.1 = p.1 then P.port p else leaf p b) = true
    split
    · rename_i h
      exact P.access g p a (by rw [← h.2]; exact hg _)
    · exact P.own g p a b

end Shape
end DensePacking

namespace DensePacking
open Shape

variable {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]

structure Layout (P : Shape A B) (g : Triple X → Bool) where
  e : Equiv.Perm (Site X A B)
  adj : ∀ j a b, P.base g (e (j,.inl a)) (e (j,.inr b)) = true

namespace Layout
variable {P : Shape A B} {g : Triple X → Bool} (L : Layout P g)

lemma path (x y : Site X A B) (h : row L.e x = row L.e y) :
    P.base g x y = true ∨
    ∃ z, row L.e z = row L.e x ∧ P.base g x z = true ∧ P.base g z y = true := by
  obtain ⟨⟨i,a⟩,rfl⟩ := L.e.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := L.e.surjective y
  simp only [row_apply] at h
  subst j
  cases a with
  | inl a =>
    cases b with
    | inl b => exact .inr ⟨L.e (i,.inr P.b₀),by simp, L.adj _ _ _,
        (P.base_symm g _ _).trans (L.adj i b P.b₀)⟩
    | inr b => exact .inl (L.adj _ _ _)
  | inr a =>
    cases b with
    | inl b => exact .inl ((P.base_symm g _ _).trans (L.adj i b a))
    | inr b => exact .inr ⟨L.e (i,.inl P.a₀),by simp,
        (P.base_symm g _ _).trans (L.adj i P.a₀ a), L.adj _ _ _⟩

lemma neighbours (x : Site X A B) :
    ∃ f : A → Site X A B, Function.Injective f ∧
      ∀ i, row L.e (f i) = row L.e x ∧ P.base g x (f i) = true := by
  obtain ⟨⟨j,a|b⟩,rfl⟩ := L.e.surjective x
  · refine ⟨fun i => L.e (j,.inr (P.emb i)), fun i k he => ?_, fun i => ⟨by simp,L.adj _ _ _⟩⟩
    exact P.emb.injective (Sum.inr.inj (Prod.mk.inj (L.e.injective he)).2)
  · refine ⟨fun i => L.e (j,.inl i), fun i k he => ?_, fun i =>
      ⟨by simp,(P.base_symm g _ _).trans (L.adj j i b)⟩⟩
    exact Sum.inl.inj (Prod.mk.inj (L.e.injective he)).2

def line (p : Pin X A B) := row L.e (anchor p P.a₀)

lemma private_adj (p : Pin X A B) (b : B) (hb : b ≠ P.b₀) (x : Site X A B)
    (h : P.base g (leaf p b) x = true) : ∃ a, x = anchor p a := by
  rcases x with ⟨x|q,a|c⟩ <;> simp [base,arc,leaf,hb] at h
  · exact ⟨a,by rw [h]; rfl⟩

lemma anchor_adj (p : Pin X A B) (a : A) (x : Site X A B)
    (h : P.base g (anchor p a) x = true) :
    (∃ b, x = leaf p b) ∨ (g p.1 = true ∧ x = P.port p) := by
  rcases x with ⟨x|q,c|b⟩ <;> simp [base,arc,anchor] at h
  · exact .inr ⟨h.1.1, Prod.ext (congrArg Sum.inl h.1.2.symm) h.2.symm⟩
  · exact .inr ⟨h.1.1, Prod.ext (congrArg Sum.inl h.1.2.symm) h.2.symm⟩
  · exact .inl ⟨b,by rw [h]; rfl⟩

lemma socket_adj (p : Pin X A B) (x : Site X A B)
    (h : P.base g (P.socket p) x = true) :
    (∃ a, x = anchor p a) ∨ ∃ i, x = P.socket (p.1,i) := by
  rcases x with ⟨x|q,a|c⟩ <;> simp [base,arc,socket,leaf] at h
  · exact .inl ⟨a,by rw [h]; rfl⟩
  · rcases h with ⟨⟨hc,he⟩,_⟩ | ⟨⟨hc,he⟩,_⟩
    · exact .inr ⟨q.2,by rw [hc,he]; rfl⟩
    · exact .inr ⟨q.2,by rw [hc,← he]; rfl⟩

lemma external_adj (x : X) (s : A ⊕ B) (v : Site X A B)
    (h : P.base g (.inl x,s) v = true) :
    ∃ p a, v = anchor p a ∧ g p.1 = true ∧ (.inl x,s) = P.port p := by
  rcases v with ⟨y|p,a|b⟩ <;> simp [base,arc] at h
  exact ⟨p,a,rfl,h.1.1,Prod.ext (congrArg Sum.inl h.1.2.symm) h.2.symm⟩

variable [Fintype A]

/-- A private leaf has only as many neighbours as the smaller side.
Every one of them must be in its row. -/
lemma forced (p : Pin X A B) (b : B) (hb : b ≠ P.b₀) (a : A) :
    row L.e (anchor p a) = row L.e (leaf p b) := by
  obtain ⟨f,hi,hf⟩ := L.neighbours (leaf p b)
  obtain ⟨i,he⟩ := row_full f (anchor p) hi
    (fun i => private_adj p b hb _ (hf i).2) a
  rw [← he]
  exact (hf i).1

lemma pin_anchor (p : Pin X A B) (a : A) : row L.e (anchor p a) = L.line p :=
  (L.forced p P.b₁ P.diff a).trans (L.forced p P.b₁ P.diff P.a₀).symm

lemma pin_private (p : Pin X A B) (b : B) (h : b ≠ P.b₀) :
    row L.e (leaf p b) = L.line p := (L.forced p b h P.a₀).symm

lemma on_line (p : Pin X A B) (x : Site X A B) (h : row L.e x = L.line p) :
    (∃ s, x = (.inr p,s)) ∨ g p.1 = true ∧ x = P.port p := by
  have he := L.pin_private p P.b₁ P.diff
  rcases L.path _ _ (he.trans h.symm) with ha|⟨y,_,hy,hx⟩
  · obtain ⟨a,rfl⟩ := private_adj p P.b₁ P.diff x ha
    exact .inl ⟨.inl a,rfl⟩
  · obtain ⟨a,rfl⟩ := private_adj p P.b₁ P.diff y hy
    rcases anchor_adj p a x hx with ⟨b,rfl⟩|hh
    · exact .inl ⟨.inr b,rfl⟩
    · exact .inr hh

end Layout
end DensePacking

namespace DensePacking
open Shape

namespace Layout
variable {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]
    {P : Shape A B} {g : Triple X → Bool} (L : Layout P g)

/-- Active pins give up the distinguished socket to a separate row. -/
def Active (p : Pin X A B) := row L.e (P.socket p) ≠ L.line p

lemma row_iff (j : Group X A B) (x : Site X A B) :
    row L.e x = j ↔ ∃ s, x = L.e (j,s) := by
  constructor
  · intro h
    exact ⟨(L.e.symm x).2,by rw [← h]; exact (L.e.apply_symm_apply x).symm⟩
  · rintro ⟨s,rfl⟩
    simp

lemma inj_row (j : Group X A B) :
    Function.Injective (fun s => L.e (j,s)) := fun _ _ h => (Prod.mk.inj (L.e.injective h)).2

variable [Fintype A]

lemma line_unique (p q : Pin X A B) (h : L.line p = L.line q) : p = q := by
  rcases L.on_line q (anchor p P.a₀) h with ⟨s,he⟩|⟨_,he⟩
  · exact Sum.inr.inj (Prod.mk.inj he).1
  · cases he

lemma no_anchor (p : Pin X A B) (h : L.Active p) (q : Pin X A B) (a : A) :
    row L.e (anchor q a) ≠ row L.e (P.socket p) := by
  intro he
  have hq := he.symm.trans (L.pin_anchor q a)
  rcases L.on_line q (P.socket p) hq with ⟨s,hx⟩|⟨_,hx⟩
  · obtain rfl : p = q := Sum.inr.inj (Prod.mk.inj hx).1
    exact h hq
  · cases hx

lemma free_row (p : Pin X A B) (hp : L.Active p) (y : Site X A B)
    (hy : row L.e y = row L.e (P.socket p)) : ∃ i, y = P.socket (p.1,i) := by
  rcases L.path _ _ hy.symm with h|⟨z,hz,hz',hy'⟩
  · rcases socket_adj p y h with ⟨a,rfl⟩|h'
    · exact (L.no_anchor p hp p a hy).elim
    · exact h'
  · rcases socket_adj p z hz' with ⟨a,rfl⟩|⟨i,rfl⟩
    · exact (L.no_anchor p hp p a hz).elim
    · rcases socket_adj (p.1,i) y hy' with ⟨a,rfl⟩|h'
      · exact (L.no_anchor p hp _ a hy).elim
      · exact h'

variable [Fintype B]

/-- A socket outside its pin meets only other sockets of the same triple.
There are exactly enough such sockets to fill a row, so all pins of a
triple are activated together. -/
lemma together (p : Pin X A B) (hp : L.Active p) (s : A ⊕ B) :
    L.Active (p.1,s) := by
  let j := row L.e (P.socket p)
  obtain ⟨i,hi⟩ := row_full (fun i => L.e (j,i)) (fun k => P.socket (p.1,k)) (L.inj_row j)
    (fun i => L.free_row p hp _ (row_apply _ _ _)) s
  intro hs
  apply L.no_anchor p hp (p.1,s) P.a₀
  change L.line (p.1,s) = j
  rw [← hs,← hi,row_apply]

/-- The only way to use an external port is to displace the socket. -/
lemma active_of_port (p : Pin X A B) (h : row L.e (P.port p) = L.line p) : L.Active p := by
  intro hs
  have filled (s : A ⊕ B) : row L.e (.inr p,s) = L.line p := by
    cases s with
    | inl a => exact L.pin_anchor p a
    | inr b =>
      by_cases hb : b = P.b₀
      · subst b
        exact hs
      · exact L.pin_private p b hb
  obtain ⟨i,hi⟩ := (L.row_iff _ _).mp h
  obtain ⟨s,he⟩ := row_full (fun s : A ⊕ B => ((.inr p,s) : Site X A B))
    (fun s => L.e (L.line p,s)) (fun _ _ h => (Prod.mk.inj h).2)
    (fun s => (L.row_iff _ _).mp (filled s)) i
  cases (he.trans hi.symm)

lemma port_of_active (p : Pin X A B) (h : L.Active p) :
    g p.1 = true ∧ row L.e (P.port p) = L.line p := by
  by_contra hc
  have only_own (s : A ⊕ B) : ∃ t, L.e (L.line p,s) = (.inr p,t) := by
    rcases L.on_line p _ (row_apply _ (L.line p) s) with hh|⟨hg,he⟩
    · exact hh
    · exact (hc ⟨hg,by rw [← he,row_apply]⟩).elim
  obtain ⟨i,hi⟩ := row_full (fun s => L.e (L.line p,s)) (fun s => (.inr p,s) : A ⊕ B → Site X A B)
    (L.inj_row _) only_own (.inr P.b₀)
  apply h
  exact (L.row_iff _ _).mpr ⟨i,hi.symm⟩

def Chosen (d : Triple X) := L.Active (d,.inl P.a₀)

lemma serves (s : A ⊕ B) (x : X) : ∃ d, L.Chosen d ∧ P.pick d s = x := by
  obtain ⟨f,_,hf⟩ := L.neighbours (.inl x,s)
  obtain ⟨p,a,he,_,hp⟩ := external_adj _ _ _ (hf P.a₀).2
  have hr : row L.e (P.port p) = L.line p := by
    rw [← hp,← (hf P.a₀).1,he,L.pin_anchor]
  refine ⟨p.1,L.together p (L.active_of_port p hr) _,?_⟩
  have hs := (Prod.mk.inj hp).2
  change s = p.2 at hs
  rw [hs]
  exact (Sum.inl.inj (Prod.mk.inj hp).1).symm

lemma unique (s : A ⊕ B) (d e : Triple X) (hd : L.Chosen d) (he : L.Chosen e)
    (hs : P.pick d s = P.pick e s) : d = e := by
  have hd' := (L.port_of_active (d,s) (L.together _ hd s)).2
  have he' := (L.port_of_active (e,s) (L.together _ he s)).2
  have hp : P.port (d,s) = P.port (e,s) := Prod.ext (congrArg Sum.inl hs) rfl
  exact (Prod.mk.inj (L.line_unique _ _ (hd'.symm.trans (by rw [hp,he'])))).1

lemma matching [Fintype X] (L : Layout P g) : Perfect g := by
  choose d hd hx using L.serves (.inl P.a₀)
  have h1 (x : X) : (d x).1 = x := hx x
  have hi (s : A ⊕ B) : Function.Injective (fun x => P.pick (d x) s) := by
    intro x y he
    have h := L.unique s _ _ (hd x) (hd y) he
    exact (h1 x).symm.trans ((congrArg Prod.fst h).trans (h1 y))
  let perm (s : A ⊕ B) := Equiv.ofBijective _ ⟨hi s,Finite.surjective_of_injective (hi s)⟩
  refine ⟨perm (.inr P.b₀),perm (.inr P.b₁),fun x => ?_⟩
  have hgood : g (d x) = true := (L.port_of_active _ (hd x)).1
  change g (x,P.pick (d x) (.inr P.b₀),P.pick (d x) (.inr P.b₁)) = true
  simp only [pick,if_neg P.diff]
  exact (congrArg g (show (x,(d x).2.1,(d x).2.2) = d x from
    Prod.ext (h1 x).symm rfl)).trans hgood

end Layout

lemma base_iff {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]
    [Fintype X] [Fintype A] [Fintype B] (P : Shape A B) (g : Triple X → Bool) :
    Perfect g ↔ Tiled (P.base g) := by
  refine ⟨P.tile_of_perfect g,?_⟩
  rintro ⟨e,he⟩
  exact (Layout.mk (P := P) (g := g) e he).matching

end DensePacking

namespace DensePacking
namespace Bottle

/- We use the bottle construction of Kühn and Osthus, Critical chromatic
number and the complexity of perfect packings in graphs, Theorem 3.1.
R indexes rows in the input, D indexes copies of the bottle. -/

variable {r : ℕ} (s : Fin (r+2) → ℕ)

abbrev V := Σ i, Fin (s i)
abbrev K := Fin (s 0) ⊕ Fin (s 1)
abbrev Tail := Σ i : Fin r, Fin (s i.succ.succ)
abbrev Pad := Fin (r+1) × V s
abbrev Y (R D : Type) := (R × K s) ⊕ (R × Tail s) ⊕ (D × Pad s)
abbrev J (r : ℕ) (R D : Type) := R ⊕ D × Fin (r+1)

def into : K s ⊕ Tail s → V s
  | .inl (.inl a) => ⟨0,a⟩
  | .inl (.inr b) => ⟨1,b⟩
  | .inr t => ⟨t.1.succ.succ,t.2⟩

lemma card_v : Fintype.card (V s) = ∑ i, s i := by simp [V]
lemma card_k : Fintype.card (K s) = s 0 + s 1 := by simp [K]
lemma card_split : Fintype.card (V s) = Fintype.card (K s) + Fintype.card (Tail s) := by
  rw [card_v,card_k,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [Tail,add_assoc]

lemma into_bij : Function.Bijective (into s) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by rw [Fintype.card_sum,card_split]⟩
  rintro ⟨i,x⟩
  induction i using Fin.cases with
  | zero => exact ⟨.inl (.inl x),rfl⟩
  | succ i =>
    induction i using Fin.cases with
    | zero => exact ⟨.inl (.inr x),rfl⟩
    | succ j => exact ⟨.inr ⟨j,x⟩,rfl⟩

/-- Rotate the nonzero classes through all shifts so every large
column has the same size even for very unequal parts. -/
def rot (d : Fin (r+1)) : Fin (r+2) → Fin (r+2) :=
  Fin.cases 0 (fun j => (d+j).succ)

@[simp] lemma rot_zero (d : Fin (r+1)) : rot d 0 = 0 := rfl
@[simp] lemma rot_succ (d j : Fin (r+1)) : rot d j.succ = (d+j).succ := rfl

lemma rot_inj (d : Fin (r+1)) : Function.Injective (rot d) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  exact fun h => ((Fin.succ_ne_zero _) h.symm).elim

variable {R D : Type}

def col : Y s R D → Fin (r+2)
  | .inl _ => 1
  | .inr (.inl (_,t)) => t.1.succ.succ
  | .inr (.inr (_,(d,v))) => rot d v.1

def edge (g : R × K s → R × K s → Bool) (x y : Y s R D) : Bool :=
  match x,y with
  | .inl a,.inl b => g a b
  | _,_ => decide (col s x ≠ col s y)

lemma edge_symm (g : R × K s → R × K s → Bool) (hg : ∀ x y, g x y = g y x)
    (x y : Y s R D) : edge s g x y = edge s g y x := by
  cases x <;> cases y
  · exact hg _ _
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [edge,decide_eq_true_eq]
    exact ne_comm

lemma edge_irrefl (g : R × K s → R × K s → Bool) (hg : ∀ x, g x x = false)
    (x : Y s R D) : edge s g x x = false := by
  cases x <;> simp [edge,hg]

lemma other_col (g : R × K s → R × K s → Bool) (x y : Y s R D)
    (h : col s x ≠ col s y) : edge s g x y = true := by
  cases x <;> cases y
  · exact (h rfl).elim
  all_goals exact decide_eq_true h

lemma same_col (g : R × K s → R × K s → Bool) (x y : Y s R D)
    (h : edge s g x y = true) (hc : col s x = col s y) :
    (∃ a, x = .inl a) ∧ (∃ b, y = .inl b) := by
  cases x <;> cases y
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  all_goals exact (of_decide_eq_true h hc).elim

variable [Fintype R] [Fintype D]

lemma card_y : Fintype.card (Y s R D) = Fintype.card (J r R D) * Fintype.card (V s) := by
  simp only [Y,J,Pad,Fintype.card_sum,Fintype.card_prod,card_split]
  ring

def Packed (g : R × K s → R × K s → Bool) (D : Type) :=
  ∃ e : J r R D × V s ≃ Y s R D,
    ∀ i u v, u.1 ≠ v.1 → edge s g (e (i,u)) (e (i,v)) = true

lemma forward (g : R × K s → R × K s → Bool) (hs : ∀ x y, g x y = g y x)
    (h : Tiled g) : Packed s g D := by
  obtain ⟨e,he⟩ := h
  let part := Equiv.ofBijective (into s) (into_bij s)
  let f : J r R D × V s → Y s R D
    | (.inl i,v) => match part.symm v with
      | .inl u => .inl (e (i,u))
      | .inr t => .inr (.inl (i,t))
    | (.inr (d,k),v) => .inr (.inr (d,k,v))
  have hf (i : R) (x : K s ⊕ Tail s) :
      f (.inl i,part x) = Sum.elim (fun u => .inl (e (i,u)))
        (fun t => .inr (.inl (i,t))) x := by
    simp only [f,Equiv.symm_apply_apply]
    cases x <;> rfl
  have surj : Function.Surjective f := by
    rintro (x|⟨i,t⟩|⟨d,k,v⟩)
    · obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
      exact ⟨(.inl i,part (.inl u)),hf i (.inl u)⟩
    · exact ⟨(.inl i,part (.inr t)),hf i (.inr t)⟩
    · exact ⟨(.inr (d,k),v),rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,by rw [Fintype.card_prod,card_y]⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  have htail (j : Fin r) : (1 : Fin (r+2)) ≠ j.succ.succ := by
    rw [← Fin.succ_zero_eq_one,ne_eq,Fin.succ_inj]
    exact j.succ_ne_zero.symm
  rintro (i|⟨d,k⟩) u v huv
  · obtain ⟨x,rfl⟩ := part.surjective u
    obtain ⟨y,rfl⟩ := part.surjective v
    change edge s g (f (.inl i,part x)) (f (.inl i,part y)) = true
    rw [hf,hf]
    rcases x with ((a|b)|t) <;> rcases y with ((c|l)|w)
    · exact (huv rfl).elim
    · exact he _ _ _
    · exact other_col s g _ _ (htail w.1)
    · exact (hs _ _).trans (he i c b)
    · exact (huv rfl).elim
    · exact other_col s g _ _ (htail w.1)
    · exact other_col s g _ _ (htail t.1).symm
    · exact other_col s g _ _ (htail t.1).symm
    · exact other_col s g _ _ huv
  · exact other_col s g _ _ (fun hh => huv (rot_inj k hh))

end Bottle
end DensePacking

namespace DensePacking
namespace Bottle

open Finset

/-- If a family of seats meets its lower weight bound with equality,
it exhausts the entire support and each chosen seat attains the bound. -/
lemma charge {U T : Type} [Fintype U] [Fintype T] (w : T → ℕ) (k : ℕ)
    (f : U → T) (hi : Function.Injective f) (h : ∀ i, k ≤ w (f i)) :
    Fintype.card U * k ≤ ∑ v, w v ∧
      ((∑ v, w v) = Fintype.card U * k →
        (∀ i, w (f i) = k) ∧ ∀ v, 0 < w v → ∃ i, f i = v) := by
  classical
  let F := univ.image f
  let b (v : T) := if v ∈ F then k else 0
  have hb (v : T) : b v ≤ w v := by
    unfold b
    split
    · rename_i hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact h _
    · exact Nat.zero_le _
  have ht : ∑ v, b v = Fintype.card U * k := by
    unfold b
    rw [← sum_filter]
    have hu : univ.filter (fun x => x ∈ F) = F := by ext; simp
    rw [hu,sum_const,smul_eq_mul,card_image_of_injective _ hi,card_univ]
  refine ⟨ht ▸ (sum_le_sum (s := univ) (fun v _ => hb v)),fun he => ?_⟩
  have eq (v) := (sum_eq_sum_iff_of_le (s := univ) (fun v _ => hb v)).mp
    (ht.trans he.symm) v (mem_univ _)
  constructor
  · intro i
    rw [← eq]
    exact if_pos (mem_image_of_mem _ (mem_univ _))
  · intro v hv
    rw [← eq] at hv
    by_contra hf
    have hn : v ∉ F := fun h => by
      obtain ⟨i,_,e⟩ := mem_image.mp h
      exact hf ⟨i,e⟩
    simp [b,hn] at hv

variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : Type}

/-- Assign a+b to each vertex in the smallest column, a to each vertex
of the original graph, and zero to all other vertices. -/
def weight : Y s R D → ℕ
  | .inl _ => s 0
  | .inr (.inl _) => 0
  | .inr (.inr (_,_,v)) => if v.1 = 0 then s 0 + s 1 else 0

def target := s 0 * (s 0 + s 1)

lemma small_weight (y : Y s R D) (h : col s y = 0) :
    weight s y = s 0 + s 1 := by
  rcases y with (x|⟨i,t⟩|⟨d,k,v⟩)
  · exact (one_ne_zero h).elim
  · exact (Fin.succ_ne_zero t.1.succ h).elim
  · exact if_pos (rot_inj k (h.trans (rot_zero k).symm))

lemma total_weight [Fintype R] [Fintype D] :
    ∑ x : Y s R D, weight s x = Fintype.card (J r R D) * target s := by
  have hw (d : D) (i : Fin (r+1)) :
      ∑ v : V s, weight s (R := R) (.inr (.inr (d,i,v))) = target s := by
    rw [Fintype.sum_sigma,Fin.sum_univ_succ]
    simp [weight,target]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Pad,Fintype.sum_prod_type,hw]
  simp only [weight,Finset.sum_const,card_univ,smul_eq_mul,
    mul_zero,zero_add,J,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  simp [target]
  ring

/-- Only r independent columns have indices at least two. Each of them
meets at most one class of H, so at least two classes avoid them all. -/
lemma two_parts (g : R × K s → R × K s → Bool) (f : V s → Y s R D)
    (hf : ∀ u v, u.1 ≠ v.1 → edge s g (f u) (f v) = true) :
    ∃ i j : Fin (r+2), i < j ∧
      (∀ a, col s (f ⟨i,a⟩) = 0 ∨ col s (f ⟨i,a⟩) = 1) ∧
      (∀ b, col s (f ⟨j,b⟩) = 0 ∨ col s (f ⟨j,b⟩) = 1) := by
  classical
  have mark (k : Fin r) : ∃ i, ∀ u, col s (f u) = k.succ.succ → u.1 = i := by
    by_cases h : ∃ v, col s (f v) = k.succ.succ
    · obtain ⟨v,hv⟩ := h
      refine ⟨v.1,fun u hu => ?_⟩
      by_contra hne
      obtain ⟨⟨x,hx⟩,_⟩ := same_col s g _ _ (hf u v hne) (hu.trans hv.symm)
      rw [hx] at hu
      have hh : (1 : Fin (r+2)) = k.succ.succ := hu
      rw [← Fin.succ_zero_eq_one,Fin.succ_inj] at hh
      exact k.succ_ne_zero hh.symm
    · exact ⟨0,fun v hv => (h ⟨v,hv⟩).elim⟩
  choose m hm using mark
  let S := (univ.image m)ᶜ
  have hc : 1 < S.card := by
    have bound : (univ.image m).card ≤ r := card_image_le.trans (by simp)
    unfold S
    rw [card_compl,Fintype.card_fin]
    omega
  have avoid (i) (hi : i ∈ S) (a : Fin (s i)) :
      col s (f ⟨i,a⟩) = 0 ∨ col s (f ⟨i,a⟩) = 1 := by
    generalize he : col s (f ⟨i,a⟩) = c
    induction c using Fin.cases with
    | zero => exact Or.inl rfl
    | succ c =>
      induction c using Fin.cases with
      | zero => exact Or.inr rfl
      | succ k =>
        exact ((mem_compl.mp hi) (mem_image.mpr ⟨k,mem_univ _,(hm k _ he).symm⟩)).elim
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hc
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,avoid i hi,avoid j hj⟩
  · exact ⟨j,i,h,avoid j hj,avoid i hi⟩

end Bottle
end DensePacking

namespace DensePacking
namespace Bottle
variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : Type}

def Meets (f : V s → Y s R D) : Prop := ∃ v x, f v = .inl x

def Extract (f : V s → Y s R D) : Prop :=
  ∃ l : K s → V s, Function.Injective l ∧
    (∀ a b, (l (.inl a)).1 ≠ (l (.inr b)).1) ∧
    (∀ k, ∃ x, f (l k) = .inl x) ∧
    ∀ v x, f v = .inl x → ∃ k, l k = v

lemma two_inj {i j : Fin (r+2)} (hij : i < j) (hi : s 0 ≤ s i) (hj : s 1 ≤ s j) :
    ∃ l : K s → V s, Function.Injective l ∧
      (∀ a, (l (.inl a)).1 = i) ∧ (∀ b, (l (.inr b)).1 = j) := by
  let l : K s → V s := Sum.elim (fun a => ⟨i,Fin.castLE hi a⟩) (fun b => ⟨j,Fin.castLE hj b⟩)
  refine ⟨l,?_,fun _ => rfl,fun _ => rfl⟩
  rintro (a|b) (c|d) he
  · exact congrArg Sum.inl (Fin.castLE_injective hi (eq_of_heq (Sigma.mk.inj he).2))
  · exact (hij.ne (Sigma.mk.inj he).1).elim
  · exact (hij.ne (Sigma.mk.inj he).1.symm).elim
  · exact congrArg Sum.inr (Fin.castLE_injective hj (eq_of_heq (Sigma.mk.inj he).2))

lemma scarce (hp : ∀ i, 0 < s i) (g : R × K s → R × K s → Bool)
    (f : V s → Y s R D) (hf : ∀ u v, u.1 ≠ v.1 → edge s g (f u) (f v) = true)
    (i j : Fin (r+2)) (hne : i ≠ j)
    (hi : ∀ a, col s (f ⟨i,a⟩) = 0 ∨ col s (f ⟨i,a⟩) = 1)
    (hj : ∀ b, col s (f ⟨j,b⟩) = 0 ∨ col s (f ⟨j,b⟩) = 1)
    (hn : ¬ ∀ b, col s (f ⟨j,b⟩) = 0) (u : V s) (hu : u.1 = i) :
    s 0 ≤ weight s (f u) ∧ (weight s (f u) = s 0 → ∃ x, f u = .inl x) := by
  obtain ⟨b,hb⟩ := not_forall.mp hn
  have he := (hj b).resolve_left hb
  rcases u with ⟨k,a⟩
  change k = i at hu
  subst k
  rcases hi a with h|h
  · rw [small_weight s _ h]
    have := hp 1
    constructor
    · omega
    · intro he'
      omega
  · obtain ⟨⟨x,hx⟩,_⟩ := same_col s g _ _ (hf ⟨i,a⟩ ⟨j,b⟩ hne) (h.trans he.symm)
    rw [hx]
    exact ⟨le_rfl,fun _ => ⟨x,rfl⟩⟩

/-- Every copy costs at least a(a+b). A full class in the small column
already pays this amount. Otherwise two different classes are confined
to that column and the original graph. Each contributes at least a per
vertex, with equality possible only in the original graph. -/
lemma local_bound (hp : ∀ i, 0 < s i) (hm : Monotone s)
    (g : R × K s → R × K s → Bool) (f : V s → Y s R D)
    (hf : ∀ u v, u.1 ≠ v.1 → edge s g (f u) (f v) = true) :
    target s ≤ ∑ v, weight s (f v) ∧
      ((∑ v, weight s (f v)) = target s → Meets s f → Extract s f) := by
  by_cases h : ∃ i, ∀ a, col s (f ⟨i,a⟩) = 0
  · obtain ⟨i,hi⟩ := h
    have hle : s 0 ≤ s i := hm (Fin.zero_le _)
    let l : Fin (s 0) → V s := fun a => ⟨i,Fin.castLE hle a⟩
    have hinj : Function.Injective l :=
      fun _ _ he => Fin.castLE_injective hle (eq_of_heq (Sigma.mk.inj he).2)
    have hw (a) : weight s (f (l a)) = s 0 + s 1 := small_weight s _ (hi _)
    have hq := charge (fun v => weight s (f v)) _ l hinj (fun a => (hw a).ge)
    rw [Fintype.card_fin] at hq
    refine ⟨hq.1,?_⟩
    rintro he ⟨v,x,hv⟩
    obtain ⟨a,rfl⟩ := (hq.2 he).2 v (by rw [hv]; exact hp 0)
    have hw' := hw a
    rw [hv] at hw'
    change s 0 = s 0 + s 1 at hw'
    have := hp 1
    omega
  · obtain ⟨i,j,hij,hi,hj⟩ := two_parts s g f hf
    have h0 : s 0 ≤ s i := hm (Fin.zero_le i)
    have h1 : s 1 ≤ s j := hm (by
      rw [Fin.le_def,Fin.val_one]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le i.val) hij))
    obtain ⟨l,hinj,hl,hr⟩ := two_inj s hij h0 h1
    have hw (k : K s) : s 0 ≤ weight s (f (l k)) ∧
        (weight s (f (l k)) = s 0 → ∃ x, f (l k) = .inl x) := by
      cases k with
      | inl a => exact scarce s hp g f hf i j hij.ne hi hj (fun hh => h ⟨j,hh⟩) _ (hl a)
      | inr b => exact scarce s hp g f hf j i hij.ne.symm hj hi (fun hh => h ⟨i,hh⟩) _ (hr b)
    have hq := charge (fun v => weight s (f v)) _ l hinj (fun k => (hw k).1)
    rw [card_k,mul_comm (s 0 + s 1)] at hq
    refine ⟨hq.1,fun he _ => ⟨l,hinj,fun a b => ?_,fun k => (hw k).2 ((hq.2 he).1 k),
      fun v x hv => (hq.2 he).2 v (by rw [hv]; exact hp 0)⟩⟩
    rw [hl,hr]
    exact hij.ne

end Bottle
end DensePacking

namespace DensePacking.Bottle

variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : Type} [Fintype R] [Fintype D]

/-- Equality of the total weight forces equality in every single copy.
The rows meeting the input then partition it into complete bicliques. -/
lemma backward (hp : ∀ i, 0 < s i) (hm : Monotone s)
    (g : R × K s → R × K s → Bool) (h : Packed s g D) : Tiled g := by
  classical
  obtain ⟨e,he⟩ := h
  let f : J r R D → V s → Y s R D := fun j v => e (j,v)
  let w := fun i => ∑ v, weight s (f i v)
  have hlocal (i) := local_bound s hp hm g (f i) (he i)
  have hsum : ∑ _i : J r R D, target s = ∑ i, w i := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← total_weight s,← e.sum_comp,
      Fintype.sum_prod_type]
  have heq (i) : w i = target s :=
    ((Finset.sum_eq_sum_iff_of_le (fun i _ => (hlocal i).1)).mp hsum i (Finset.mem_univ _)).symm
  let Z := {i // Meets s (f i)}
  have hcap (i : Z) := (hlocal i.val).2 (heq _) i.property
  choose l hi hparts hseat hfull using hcap
  choose x hx using hseat
  let t : Z × K s → R × K s := fun p => x p.1 p.2
  have ht : Function.Bijective t := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      change x i a = x j b at h
      have h' : e (i.val,l i a) = e (j.val,l j b) :=
        (hx i a).trans ((congrArg Sum.inl h).trans (hx j b).symm)
      obtain rfl : i = j := Subtype.ext (Prod.mk.inj (e.injective h')).1
      exact Prod.ext rfl (hi i (Prod.mk.inj (e.injective h')).2)
    · intro y
      obtain ⟨⟨i,v⟩,hy⟩ := e.surjective (.inl y)
      let j : Z := ⟨i,v,y,hy⟩
      obtain ⟨k,hk⟩ := hfull j v y hy
      exact ⟨(j,k),Sum.inl.inj ((hx j k).symm.trans (by rw [hk]; exact hy))⟩
  have hc : Fintype.card Z = Fintype.card R := by
    have hcards := Fintype.card_of_bijective ht
    rw [Fintype.card_prod,Fintype.card_prod] at hcards
    exact Nat.eq_of_mul_eq_mul_right (by rw [card_k]; exact Nat.add_pos_left (hp 0) _) hcards
  let z : R ≃ Z := Fintype.equivOfCardEq hc.symm
  refine ⟨(Equiv.prodCongr z (Equiv.refl (K s))).trans (Equiv.ofBijective t ht),fun i a b => ?_⟩
  have h := he (z i).val _ _ (hparts (z i) a b)
  change edge s g (f (z i).val _) (f (z i).val _) = true at h
  rw [hx,hx] at h
  exact h

end DensePacking.Bottle

namespace DensePacking.Bottle
open OMA.S_opg_complexity_of_the_h_factor_problem
open Finset

variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : Type} [Fintype D]

def large := ∑ i : Fin (r+1), s i.succ
def volume := (r+1) * Fintype.card (V s)

lemma split_size : Fintype.card (V s) = s 0 + large s := by
  rw [card_v,Fin.sum_univ_succ]; rfl

lemma volume_ge : large s ≤ volume s := by
  unfold volume
  rw [split_size]
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

lemma pad_card : Fintype.card (Pad s) = volume s := by
  rw [Fintype.card_prod,Fintype.card_fin]; rfl

/-- Each nonzero class contributes exactly once to each large column. -/
lemma column_bound (hm : Monotone s) (c : Fin (r+2)) :
    (∑ p : Pad s, if rot p.1 p.2.1 = c then (1 : ℕ) else 0) ≤ large s := by
  induction c using Fin.cases with
  | zero =>
    have bound : (r+1) * s 0 ≤ large s := by
      have h := sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin (r+1)))) =>
        hm (Fin.zero_le i.succ))
      simpa [large] using h
    rw [Fintype.sum_prod_type]
    have hz (i : Fin (r+1)) :
        (∑ v : V s, if rot i v.1 = 0 then (1 : ℕ) else 0) = s 0 := by
      rw [Fintype.sum_sigma,Fin.sum_univ_succ]
      simp
    simpa only [hz,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (show (∑ _ : Fin (r+1), s 0) ≤ large s from by simpa using bound)
  | succ k =>
    have hu (j : Fin (r+1)) :
        (∑ i : Fin (r+1), if rot i j.succ = k.succ then (1 : ℕ) else 0) = 1 := by
      simp only [rot_succ,Fin.succ_inj,← eq_sub_iff_add_eq]
      simp
    rw [Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_sigma,Fin.sum_univ_succ]
    simp only [rot_zero,Ne.symm (Fin.succ_ne_zero k),ite_false,sum_const_zero,zero_add,hu,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact le_rfl

lemma available (hm : Monotone s) (c : Fin (r+2)) :
    volume s - large s ≤ Fintype.card {p : Pad s // rot p.1 p.2.1 ≠ c} := by
  have h := column_bound s hm c
  rw [Finset.sum_boole,Nat.cast_id] at h
  change _ ≤ Fintype.card {p : Pad s // ¬rot p.1 p.2.1 = c}
  rw [Fintype.card_subtype_compl,Fintype.card_subtype,pad_card]
  exact Nat.sub_le_sub_left h _

lemma min_neighbours (hm : Monotone s) (g : R × K s → R × K s → Bool)
    {G : GraphInput} (e : Y s R D ≃ Fin G.order)
    (he : ∀ x y, G.graph.Adj (e x) (e y) ↔ edge s g x y = true) (v : Fin G.order) :
    Fintype.card D * (volume s - large s) ≤ (G.graph.neighborSet v).ncard := by
  obtain ⟨x,rfl⟩ := e.surjective v
  let Q := {p : Pad s // rot p.1 p.2.1 ≠ col s x}
  let f : D × Q → Fin G.order := fun p => e (.inr (.inr (p.1,p.2.val)))
  have hf : Function.Injective f := by
    rintro ⟨d,p⟩ ⟨d',p'⟩ h
    have eq := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (e.injective h)))
    exact Prod.ext eq.1 (Subtype.ext eq.2)
  have hr : Set.range f ⊆ G.graph.neighborSet (e x) := by
    rintro _ ⟨⟨d,p⟩,rfl⟩
    exact (he _ _).mpr (other_col s g _ _ p.property.symm)
  have hh := Set.ncard_le_ncard hr
  rw [Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,Fintype.card_prod] at hh
  exact le_trans (Nat.mul_le_mul_left _ (available s hm _)) hh

end DensePacking.Bottle

namespace DensePacking.Bottle
open OMA.S_opg_complexity_of_the_h_factor_problem

variable {r : ℕ} (s : Fin (r+2) → ℕ)

lemma v_pos (hp : ∀ i, 0 < s i) : 0 < Fintype.card (V s) := by
  rw [split_size]
  exact Nat.add_pos_left (hp 0) _

/-- The degree fraction of the bottle is exactly the critical threshold. -/
lemma critical (hp : ∀ i, 0 < s i) :
    1 - (criticalChromaticNumber s)⁻¹ =
      ((volume s - large s : ℕ) : ℝ) / volume s := by
  have hv := v_pos s hp
  have hpos : (0 : ℝ) < volume s := by unfold volume; positivity
  have he : (large s : ℝ) = (Fintype.card (V s) : ℝ) - s 0 := by
    rw [split_size,Nat.cast_add]
    ring
  rw [Nat.cast_sub (volume_ge s),sub_div,div_self hpos.ne',he]
  unfold criticalChromaticNumber
  rw [← card_v]
  simp only [inv_div,volume,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

lemma enough_padding {q : ℝ} {h v d : ℕ} (hq : 0 < q) (hv : 0 < v)
    (ht : q < (d : ℝ) / v) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ,
      q * ((k*h + ((k+1)*m)*v : ℕ) : ℝ) ≤ ((((k+1)*m)*d : ℕ) : ℝ) := by
  have hgap : 0 < (d : ℝ) - q * v := sub_pos.mpr
    ((lt_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < v)).mp ht)
  obtain ⟨m,hm⟩ := exists_nat_gt (q*h / ((d : ℝ) - q*v))
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,by exact_mod_cast hm',fun k => ?_⟩
  have hk : (k : ℝ) * (q*h) ≤ ((k : ℝ)+1) * (q*h) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hgap).mp hm).le
    (show 0 ≤ (k : ℝ) + 1 by positivity)
  push_cast
  linarith only [hk,hb]

abbrev Copies (m : ℕ) (R : Type) := (R ⊕ Unit) × Fin m

lemma scale (hp : ∀ i, 0 < s i) (q : ℝ) (hq : 0 < q)
    (ht : q < 1 - (criticalChromaticNumber s)⁻¹) :
    ∃ m : ℕ, 0 < m ∧ ∀ (R : Type) [Fintype R],
      q * (Fintype.card (Y s R (Copies m R)) : ℝ) ≤
        ((Fintype.card (Copies m R) * (volume s - large s) : ℕ) : ℝ) := by
  rw [critical s hp] at ht
  have hv := v_pos s hp
  obtain ⟨m,hm,h⟩ := enough_padding (h := Fintype.card (V s)) hq
    (by unfold volume; positivity : 0 < volume s) ht
  refine ⟨m,hm,fun R _ => ?_⟩
  have he : Fintype.card (Y s R (Copies m R)) = Fintype.card R * Fintype.card (V s) +
      ((Fintype.card R+1)*m)*volume s := by
    rw [card_y]
    simp only [J,Copies,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
      Fintype.card_fin,volume]
    ring
  rw [he]
  simpa only [Copies,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin] using h (Fintype.card R)

lemma order_pos (hp : ∀ i, 0 < s i) {m : ℕ} (hm : 0 < m) (R : Type) [Fintype R] :
    0 < Fintype.card (Y s R (Copies m R)) := by
  have := v_pos s hp
  rw [card_y]
  simp only [J,Copies,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  positivity

end DensePacking.Bottle

namespace DensePacking
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM

/-- A complete enumeration of a type depending on the formula. A key
specifies what information on the current element the program has while
enumerating. We can concatenate any family of words computable from it. -/
structure Scan (T : CNF → Type) where
  xs : ∀ φ, List (T φ)
  nd : ∀ φ, (xs φ).Nodup
  mem : ∀ φ v, v ∈ xs φ
  key : ∀ {A : Type}, Ctx A → (φ : A → CNF) → (∀ x, T (φ x)) → Prop
  pull : ∀ {A D : Type} {c : Ctx A} {d : Ctx D} {ρ : D → A} {φ : A → CNF}
    {v : ∀ x, T (φ x)}, key c φ v → Extends c d ρ →
      key d (fun y => φ (ρ y)) (fun y => v (ρ y))
  emit : ∀ {A : Type} {c : Ctx A} {φ : A → CNF}, Input c φ →
    ∀ f : ∀ x, T (φ x) → W,
    (∀ {D : Type} {d : Ctx D} {ρ : D → A}, Extends c d ρ →
      ∀ v : ∀ y, T (φ (ρ y)), key d (fun y => φ (ρ y)) v →
      P d (fun y => f (ρ y) (v y))) →
    P c (fun x => (xs (φ x)).flatMap (f x))

namespace Scan

variable {T U : CNF → Type} (L : Scan T) (M : Scan U)

inductive Alt {A : Type} (c : Ctx A) (φ : A → CNF) :
    (∀ x, T (φ x) ⊕ U (φ x)) → Prop where
  | left {v} : L.key c φ v → Alt c φ (fun x => .inl (v x))
  | right {v} : M.key c φ v → Alt c φ (fun x => .inr (v x))

def add : Scan (fun φ => T φ ⊕ U φ) where
  xs φ := (L.xs φ).map Sum.inl ++ (M.xs φ).map Sum.inr
  nd φ := by
    refine List.nodup_append'.mpr ⟨(L.nd φ).map Sum.inl_injective,
      (M.nd φ).map Sum.inr_injective,?_⟩
    intro v hv hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,_,h⟩ := List.mem_map.mp hw
    cases h
  mem φ v := by cases v <;> simp [L.mem,M.mem]
  key := Alt L M
  pull := by
    intro A D c d ρ φ v hv hρ
    cases hv with
    | left h => exact .left (L.pull h hρ)
    | right h => exact .right (M.pull h hρ)
  emit := by
    intro A c φ hφ f hf
    simp only [List.flatMap_append,List.flatMap_map]
    refine P.append (L.emit hφ (fun x a => f x (.inl a)) ?_)
      (M.emit hφ (fun x a => f x (.inr a)) ?_)
    · exact fun hρ _ h => hf hρ _ (.left h)
    · exact fun hρ _ h => hf hρ _ (.right h)

def mul : Scan (fun φ => T φ × U φ) where
  xs φ := (L.xs φ).product (M.xs φ)
  nd φ := (L.nd φ).product (M.nd φ)
  mem φ v := List.mem_product.mpr ⟨L.mem _ _,M.mem _ _⟩
  key c φ v := L.key c φ (fun x => (v x).1) ∧ M.key c φ (fun x => (v x).2)
  pull h hρ := ⟨L.pull h.1 hρ,M.pull h.2 hρ⟩
  emit := by
    intro A c φ hφ f hf
    let body := fun x (a : T (φ x)) => (M.xs (φ x)).flatMap (fun b => f x (a,b))
    have hb : P c (fun x => (L.xs (φ x)).flatMap (body x)) := by
      refine L.emit hφ body ?_
      intro D d ρ hρ v hv
      refine M.emit (hφ.pull hρ) (fun y b => f (ρ y) (v y,b)) ?_
      intro E e τ hτ w hw
      exact hf (hρ.trans hτ) (fun z => (v (τ z),w z)) ⟨L.pull hv hτ,hw⟩
    refine hb.congr fun x => ?_
    simp only [List.product,List.flatMap_assoc,List.flatMap_map,body]

/-- The fixed index sets depend only on the pattern and density.
Their loops can be unrolled, so their keys are constant. -/
def fixed {X : Type} [Fintype X] (e : X ≃ Fin (Fintype.card X)) : Scan (fun _ => X) where
  xs _ := List.ofFn e.symm
  nd _ := List.nodup_ofFn_ofInjective e.symm.injective
  mem _ v := List.mem_ofFn.mpr ⟨e v,e.symm_apply_apply v⟩
  key _ _ v := ∃ i, v = fun _ => i
  pull := by
    rintro A D c d ρ φ v ⟨i,rfl⟩ _
    exact ⟨i,rfl⟩
  emit := by
    intro A c φ hφ f hf
    have h (i : X) : P c (fun x => f x i) :=
      hf (ρ := id) ⟨fun _ => rfl,le_rfl,fun _ _ _ => rfl⟩ (fun _ => i) ⟨i,rfl⟩
    have all (l : List X) : P c (fun x => l.flatMap (f x)) := by
      induction l with
      | nil => exact P.nil
      | cons i l ih => exact (h i).append ih
    exact all _

def occurrences : Scan Occ where
  xs := occs
  nd := occs_nodup
  mem _ i := occs_mem i
  key := OccP
  pull h u := h.pull u
  emit hφ f hf := P.flatOccs hφ f hf

def clauses : Scan Cl where
  xs φ := List.finRange φ.length
  nd _ := List.nodup_finRange _
  mem _ i := List.mem_finRange i
  key c _ v := NumP c (fun x => (v x).val)
  pull h u := h.pull u
  emit hφ f hf := P.flatFin (hφ.len lit_skip.list) f hf

def side : Scan Side := (occurrences.add clauses).add occurrences
def triples : Scan (fun φ => Triple (Side φ)) := side.mul (side.mul side)

end Scan
end DensePacking

namespace DensePacking.Scan
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM Turing
variable {T : CNF → Type} (L : Scan T) (g : ∀ φ, T φ → T φ → Bool)

def Eval : Prop :=
  ∀ {A : Type} {c : Ctx A} {φ : A → CNF} {u v : ∀ x, T (φ x)},
    Input c φ → L.key c φ u → L.key c φ v → BitP c (fun x => g (φ x) (u x) (v x))

def matrix (φ : CNF) : W :=
  encodeNat (L.xs φ).length ++
  (L.xs φ).flatMap fun u => (L.xs φ).map fun v => Computability.Γ'.bit (g φ u v)

lemma matrix_poly (hg : L.Eval g) {A : Type} {c : Ctx A} {φ : A → CNF} (hφ : Input c φ) :
    P c (fun x => L.matrix g (φ x)) := by
  have hn : NumP c (fun x => (L.xs (φ x)).length) := by
    have hu := L.emit hφ (fun _ _ => ([.blank] : W)) (fun _ _ _ => P.const _)
    refine hu.len.congr fun x => ?_
    rw [← List.map_eq_flatMap,List.length_map]
  refine hn.encode.append (L.emit hφ
    (fun x u => (L.xs (φ x)).map fun v => Computability.Γ'.bit (g (φ x) u v)) ?_)
  intro E e ρ hρ a ha
  simp only [List.map_eq_flatMap]
  refine L.emit (hφ.pull hρ) (fun y b => [Computability.Γ'.bit (g (φ (ρ y)) (a y) b)]) ?_
  intro Y z τ hτ b hb
  exact hg (hφ.pull (hρ.trans hτ)) (L.pull ha hτ) hb

/-- Number vertices in enumeration order and emit the full row-major
matrix, including both copies of each undirected edge. -/
lemma realize (hs : ∀ φ x y, g φ x y = g φ y x) (hr : ∀ φ x, g φ x x = false)
    (hg : L.Eval g) :
    ∃ reduce : CNF → GraphInput,
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph reduce) ∧
        ∀ φ, ∃ e : T φ ≃ Fin (reduce φ).order, ∀ x y,
          (reduce φ).graph.Adj (e x) (e y) ↔ g φ x y = true := by
  let G : CNF → GraphInput := fun φ =>
    { order := (L.xs φ).length
      adjacency := fun i j => g φ ((L.xs φ).get i) ((L.xs φ).get j)
      symmetric := fun i j => hs φ _ _
      loopless := fun i => by simp [hr] }
  have encode (φ) : encodeGraph (G φ) = L.matrix g φ := by
    let output := fun u : T φ => (L.xs φ).map fun v => Computability.Γ'.bit (g φ u v)
    have he (u : T φ) : (List.ofFn fun j : Fin (L.xs φ).length =>
        Computability.Γ'.bit (g φ u ((L.xs φ).get j))) = output u :=
      List.ofFn_getElem_eq_map (L.xs φ) (fun v => Computability.Γ'.bit (g φ u v))
    unfold encodeGraph matrix
    simp only [G,he,List.flatMap_def]
    exact congrArg (fun z : List W => encodeNat (L.xs φ).length ++ z.flatten)
      (List.ofFn_getElem_eq_map (L.xs φ) output)
  refine ⟨G,?_,fun φ => ?_⟩
  · have hφ : Input (start encodeCNF) (fun φ => φ) := Starts.whole (input_known encodeCNF)
    obtain ⟨a,p,hp⟩ := run_output (L.matrix_poly g hg hφ)
    exact HFactorTM.compile encodeCNF encodeGraph G a p (fun φ => by rw [encode]; exact hp φ)
  · have hb : Function.Bijective (L.xs φ).get :=
      ⟨(L.nd φ).injective_get,fun v => List.mem_iff_get.mp (L.mem φ v)⟩
    let e := Equiv.ofBijective _ hb
    refine ⟨e.symm,fun x y => ?_⟩
    change g φ (e (e.symm x)) (e (e.symm y)) = true ↔ _
    rw [e.apply_symm_apply,e.apply_symm_apply]

end DensePacking.Scan

namespace DensePacking
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM

lemma Scan.split_key {T U : CNF → Type} (L : Scan T) (M : Scan U)
    {A : Type} {c : Ctx A} {φ : A → CNF} {v : ∀ x, T (φ x) ⊕ U (φ x)}
    (h : Scan.Alt L M c φ v) :
    (∃ a, L.key c φ a ∧ v = fun x => Sum.inl (a x)) ∨
    (∃ b, M.key c φ b ∧ v = fun x => Sum.inr (b x)) := by
  cases h with
  | left h => exact .inl ⟨_,h,rfl⟩
  | right h => exact .inr ⟨_,h,rfl⟩

lemma Scan.split_fixed {T : CNF → Type} (L : Scan T) {U : Type} [Fintype U]
    (e : U ≃ Fin (Fintype.card U))
    {A : Type} {c : Ctx A} {φ : A → CNF} {v : ∀ x, T (φ x) × U}
    (h : (L.mul (Scan.fixed e)).key c φ v) :
    ∃ a i, L.key c φ a ∧ v = fun x => (a x,i) := by
  obtain ⟨i,he⟩ := h.2
  exact ⟨_,i,h.1,funext fun x => Prod.ext rfl (congrFun he x)⟩

/-- A name in one of the three copies of the matching instance. -/
inductive Name {A : Type} (c : Ctx A) (φ : A → CNF) : (∀ x, Side (φ x)) → Prop where
  | var {i} : OccP c φ i → Name c φ (fun x => .inl (.inl (i x)))
  | clause {i : ∀ x, Cl (φ x)} : NumP c (fun x => (i x).val) → Name c φ (fun x => .inl (.inr (i x)))
  | filler {i} : OccP c φ i → Name c φ (fun x => .inr (i x))

variable {A : Type} {c : Ctx A} {φ : A → CNF} {u v w : ∀ x, Side (φ x)}

lemma Name.of_key (h : Scan.side.key c φ v) : Name c φ v := by
  rcases (Scan.occurrences.add Scan.clauses).split_key Scan.occurrences h with
    ⟨a,ha,rfl⟩|⟨i,hi,rfl⟩
  · rcases Scan.occurrences.split_key Scan.clauses ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .var hi
    · exact .clause hi
  · exact .filler hi

lemma finBit {n : A → ℕ} {i j : ∀ x, Fin (n x)}
    (hi : NumP c (fun x => (i x).val)) (hj : NumP c (fun x => (j x).val)) :
    BitP c (fun x => i x == j x) :=
  (hi.eq hj).congr fun x => by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,Fin.ext_iff]

lemma Name.test (hu : Name c φ u) (hv : Name c φ v) :
    BitP c (fun x => decide (u x = v x)) := by
  cases hu <;> cases hv <;> simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;>
    try exact BitP.const _
  · rename_i hi _ hj
    exact (hi.eq hj).congr fun x => by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  · rename_i hi _ hj
    exact (finBit hi hj).congr fun x => by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  · rename_i hi _ hj
    exact (hi.eq hj).congr fun x => by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

lemma Name.check (hu : Name c φ u) (hv : Name c φ v) (hw : Name c φ w) (hφ : Input c φ) :
    BitP c (fun x => admissible (u x) (v x) (token (φ x) (w x))) := by
  cases hu <;> cases hv <;> cases hw <;> try exact BitP.const _
  · rename_i hi _ hj _ hk
    exact (hk.eq hi).and (hi.cycleEq hj hφ)
  · rename_i hi _ hj _ hk
    exact (hk.eq hi).and (hj.eq hi)
  · rename_i hi _ hj _ hk
    exact ((finBit hj hi).and (finBit hk.cl hi)).and
      ((BitP.const false).eq (hk.record hφ).sign)
  · rename_i hi _ hj _ hk
    exact ((finBit hj hi).and (finBit hk.cl hi)).and
      ((BitP.const true).eq (hk.record hφ).sign)
  all_goals
    rename_i hi _ hj _ hk
    exact hj.eq hi

structure TripleKey (c : Ctx A) (φ : A → CNF) (d : ∀ x, Triple (Side (φ x))) : Prop where
  one : Name c φ (fun x => (d x).1)
  two : Name c φ (fun x => (d x).2.1)
  three : Name c φ (fun x => (d x).2.2)

variable {d e : ∀ x, Triple (Side (φ x))}

lemma TripleKey.of_key (h : Scan.triples.key c φ d) : TripleKey c φ d :=
  ⟨.of_key h.1,.of_key h.2.1,.of_key h.2.2⟩

lemma TripleKey.check (h : TripleKey c φ d) (hφ : Input c φ) :
    BitP c (fun x => good (φ x) (d x)) := h.one.check h.two h.three hφ

lemma TripleKey.test (hd : TripleKey c φ d) (he : TripleKey c φ e) :
    BitP c (fun x => decide (d x = e x)) := by
  refine ((hd.one.test he.one).and ((hd.two.test he.two).and (hd.three.test he.three))).congr ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff]

lemma TripleKey.pick {B C : Type} [DecidableEq C] (hd : TripleKey c φ d)
    (Q : Shape B C) (s : B ⊕ C) : Name c φ (fun x => Q.pick (d x) s) := by
  cases s with
  | inl b => exact hd.one
  | inr b =>
    by_cases hb : b = Q.b₀
    · simpa only [Shape.pick,if_pos hb] using hd.two
    · simpa only [Shape.pick,if_neg hb] using hd.three

end DensePacking

namespace DensePacking
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM

abbrev Numbering (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)

/-- On a block of the enumeration the slot and seat are fixed.
Only indices in the matching instance depend on the input. -/
inductive Position {A : Type} (B C : Type) (c : Ctx A) (φ : A → CNF) :
    (∀ x, Site (Side (φ x)) B C) → Prop where
  | ext {v} (s : B ⊕ C) : Name c φ v →
      Position B C c φ (fun x => (.inl (v x),s))
  | pin {d} (s t : B ⊕ C) : TripleKey c φ d →
      Position B C c φ (fun x => (.inr (d x,s),t))

variable {A B C : Type} {c : Ctx A} {φ : A → CNF}
    {u v : ∀ x, Site (Side (φ x)) B C}

def blocks (B C : Type) [Fintype B] [Fintype C] (n : Numbering (B ⊕ C)) :
    Scan (fun φ => Group (Side φ) B C) :=
  Scan.side.add (Scan.triples.mul (Scan.fixed n))

lemma Position.of_key [Fintype B] [Fintype C] (n : Numbering (B ⊕ C))
    (h : ((blocks B C n).mul (Scan.fixed n)).key c φ v) : Position B C c φ v := by
  obtain ⟨i,s,hi,rfl⟩ := (blocks B C n).split_fixed n h
  rcases Scan.side.split_key (Scan.triples.mul (Scan.fixed n)) hi with
    ⟨v,hv,rfl⟩ | ⟨p,hp,rfl⟩
  · exact .ext s (.of_key hv)
  · obtain ⟨d,t,hd,rfl⟩ := Scan.triples.split_fixed n hp
    exact .pin t s (.of_key hd)

variable [DecidableEq B] [DecidableEq C]

lemma Position.arc (hu : Position B C c φ u) (hv : Position B C c φ v)
    (Q : Shape B C) (hφ : Input c φ) :
    BitP c (fun x => Q.arc (good (φ x)) (u x) (v x)) := by
  cases hu with
  | ext s h => exact BitP.const false
  | pin i t hd =>
    cases hv with
    | ext s hx =>
      cases t with
      | inr => exact BitP.const false
      | inl => exact ((hd.check hφ).and ((hd.pick Q i).test hx)).and (.const (decide (i = s)))
    | pin j u he =>
      cases t with
      | inr b =>
        cases u with
        | inl => exact BitP.const false
        | inr a =>
          exact (((BitP.const (decide (b = Q.b₀))).and (.const (decide (a = Q.b₀)))).and
            (hd.test he)).and (.const (decide (i ≠ j)))
      | inl =>
        cases u with
        | inl => exact BitP.const false
        | inr =>
          refine ((hd.test he).and (.const (decide (i = j)))).congr ?_
          intro x
          rw [Bool.eq_iff_iff]
          simp only [Shape.arc,Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]

lemma compute_base [Fintype B] [Fintype C] (n : Numbering (B ⊕ C)) (Q : Shape B C) :
    ((blocks B C n).mul (Scan.fixed n)).Eval (fun φ => Q.base (good φ)) := by
  intro A c φ u v hφ hu hv
  have hu' := Position.of_key n hu
  have hv' := Position.of_key n hv
  exact (hu'.arc hv' Q hφ).or (hv'.arc hu' Q hφ)

end DensePacking

namespace DensePacking.Bottle
open OMA.S_opg_complexity_of_the_h_factor_problem HFactorTM

variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : CNF → Type}
    (L : Scan R) (M : Scan D) (n : Numbering (K s)) (t : Numbering (Tail s))
    (p : Numbering (Pad s))

/-- When at least one endpoint is new, adjacency depends only on the
two column numbers. These are fixed on each block of the enumeration. -/
lemma new_col {A : Type} {c : Ctx A} {φ : A → CNF}
    {v : ∀ x, (R (φ x) × Tail s) ⊕ (D (φ x) × Pad s)}
    (hv : ((L.mul (Scan.fixed t)).add (M.mul (Scan.fixed p))).key c φ v) :
    ∃ i, ∀ x, col s (.inr (v x)) = i := by
  rcases (L.mul (Scan.fixed t)).split_key (M.mul (Scan.fixed p)) hv with
    ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · obtain ⟨a,b,_,rfl⟩ := L.split_fixed t hu
    exact ⟨b.1.succ.succ,fun _ => rfl⟩
  · obtain ⟨a,b,_,rfl⟩ := M.split_fixed p hu
    exact ⟨rot b.1 b.2.1,fun _ => rfl⟩

lemma compute_edge (g : ∀ φ, R φ × K s → R φ × K s → Bool)
    (hg : (L.mul (Scan.fixed n)).Eval g) :
    ((L.mul (Scan.fixed n)).add
      ((L.mul (Scan.fixed t)).add (M.mul (Scan.fixed p)))).Eval
        (fun φ => edge s (D := D φ) (g φ)) := by
  intro A c φ u v hφ hu hv
  let old := L.mul (Scan.fixed n)
  let rest := (L.mul (Scan.fixed t)).add (M.mul (Scan.fixed p))
  rcases old.split_key rest hu with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases old.split_key rest hv with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
  · exact hg hφ ha hb
  · obtain ⟨j,hj⟩ := new_col s L M t p hb
    refine (BitP.const (decide (1 ≠ j))).congr fun x => ?_
    rw [← hj x]; rfl
  · obtain ⟨i,hi⟩ := new_col s L M t p ha
    refine (BitP.const (decide (i ≠ 1))).congr fun x => ?_
    rw [← hi x]; rfl
  · obtain ⟨i,hi⟩ := new_col s L M t p ha
    obtain ⟨j,hj⟩ := new_col s L M t p hb
    refine (BitP.const (decide (i ≠ j))).congr fun x => ?_
    simp only [edge,hi,hj]

abbrev Index (φ : CNF) := Group (Side φ) (Fin (s 0)) (Fin (s 1))

lemma generate (Q : Shape (Fin (s 0)) (Fin (s 1))) (m : ℕ) :
    ∃ reduce : CNF → GraphInput,
      Nonempty (Turing.TM2ComputableInPolyTime encodeCNF encodeGraph reduce) ∧
        ∀ φ, ∃ e : Y s (Index s φ) (Copies m (Index s φ)) ≃ Fin (reduce φ).order,
          ∀ x y, (reduce φ).graph.Adj (e x) (e y) ↔
            edge s (Q.base (good φ)) x y = true := by
  let n := Fintype.equivFin (K s)
  let L := blocks (Fin (s 0)) (Fin (s 1)) n
  let M := (L.add (Scan.fixed (Fintype.equivFin Unit))).mul (Scan.fixed (Fintype.equivFin (Fin m)))
  let t := Fintype.equivFin (Tail s)
  let p := Fintype.equivFin (Pad s)
  let T := (L.mul (Scan.fixed n)).add ((L.mul (Scan.fixed t)).add (M.mul (Scan.fixed p)))
  exact T.realize (fun φ => edge s (Q.base (good φ)))
    (fun φ => edge_symm s _ (Q.base_symm (good φ)))
    (fun φ => edge_irrefl s _ (Q.base_irrefl (good φ)))
    (compute_edge s L M n t p (fun φ => Q.base (good φ)) (compute_base n Q))

end DensePacking.Bottle

namespace DensePacking.Bottle
open OMA.S_opg_complexity_of_the_h_factor_problem

variable {r : ℕ} (s : Fin (r+2) → ℕ) {R D : Type} [Fintype R] [Fintype D]

lemma packed_iff (hp : ∀ i, 0 < s i) (g : R × K s → R × K s → Bool) {G : GraphInput}
    (e : Y s R D ≃ Fin G.order)
    (he : ∀ x y, G.graph.Adj (e x) (e y) ↔ edge s g x y = true) :
    Packed s g D ↔
      HasFactor (SimpleGraph.completeMultipartiteGraph fun i => Fin (s i)) G := by
  constructor
  · rintro ⟨b,hb⟩
    let z := (Fintype.equivFin (J r R D)).symm
    refine ⟨_,(Equiv.prodCongr z (Equiv.refl (V s))).trans (b.trans e),?_⟩
    intro i u v huv
    exact (he _ _).mpr (hb (z i) u v huv)
  · rintro ⟨t,b,hb⟩
    have hc : Fintype.card (J r R D) = Fintype.card (Fin t) := by
      have h := Fintype.card_congr (b.trans e.symm)
      rw [Fintype.card_prod,card_y] at h
      exact Nat.eq_of_mul_eq_mul_right (v_pos s hp) h.symm
    let z := Fintype.equivOfCardEq hc
    refine ⟨(Equiv.prodCongr z (Equiv.refl (V s))).trans (b.trans e.symm),?_⟩
    intro i u v huv
    change edge s g (e.symm (b (z i,u))) (e.symm (b (z i,v))) = true
    rw [← he,e.apply_symm_apply,e.apply_symm_apply]
    exact hb (z i) u v huv

lemma hardness (hp : ∀ i, 0 < s i) (hm : Monotone s) (hb : 2 ≤ s 1)
    (q : ℝ) (hq : 0 < q) (ht : q < 1 - (criticalChromaticNumber s)⁻¹) :
    DenseFactorNPHard (SimpleGraph.completeMultipartiteGraph fun i => Fin (s i)) q := by
  have hab : s 0 ≤ s 1 := hm (Fin.zero_le _)
  let Q : Shape (Fin (s 0)) (Fin (s 1)) :=
    { a₀ := ⟨0,hp 0⟩
      b₀ := ⟨0,hp 1⟩
      b₁ := ⟨1,hb⟩
      diff := fun h => Nat.one_ne_zero (congrArg Fin.val h)
      emb := ⟨Fin.castLE hab,Fin.castLE_injective hab⟩ }
  obtain ⟨m,hm',hscale⟩ := scale s hp q hq ht
  obtain ⟨reduce,hpoly,hgraph⟩ := generate s Q m
  refine ⟨reduce,hpoly,fun φ => ?_⟩
  obtain ⟨e,he⟩ := hgraph φ
  let _ : Fintype (Index s φ) := inferInstance
  let _ : Fintype (Copies m (Index s φ)) := inferInstance
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin] at hcard
  refine ⟨hcard ▸ order_pos s hp hm' (Index s φ),fun v => ?_,?_⟩
  · have h := hscale (Index s φ)
    rw [hcard] at h
    exact h.trans (Nat.cast_le.mpr (min_neighbours s hm _ e he v))
  · refine (cnf_match φ).trans ((base_iff Q (good φ)).trans
      (Iff.trans ?_ (packed_iff s hp _ e he)))
    exact ⟨forward s _ (Q.base_symm _),backward s hp hm _⟩

end DensePacking.Bottle

theorem OMA.solution : OMA.R_opg_complexity_of_the_h_factor_problem_R1.H2 := by
  intro r s hp hm hb q hq ht
  exact DensePacking.Bottle.hardness s hp hm hb q (by exact_mod_cast hq) ht
