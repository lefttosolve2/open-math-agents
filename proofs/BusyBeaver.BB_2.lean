import FormalConjectures.Wikipedia.BusyBeaver

/-!
Problem: Busy Beaver — BB 2 (shorter proof)
Upstream: formal-conjectures FormalConjectures/Wikipedia/BusyBeaver.lean:79 (declaration BusyBeaver.BB_2)
Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @ldy985)
--
This version uses the same abstract tape interpretation with a uniform seven-step
budget. A machine still alive then would stay in a closed set forever. The finite
calculation checks this invariant for every Boolean transition table.
-/

open Turing BusyBeaver Machine

namespace OMA

abbrev Code := Option (Option Bool × Stmt Bool)
abbrev Side := Option (Bool × Bool)
abbrev ACfg := Option Bool × Side × Bool × Side

variable (E : Bool → Bool → Code)

/-- The side of a blank tape: first cell blank, rest blank. -/
def bl : Side := some (false, true)
def push (w : Bool) (s : Side) : Side := some (w, s == bl)
def pop : Side → List (Bool × Side)
  | some (b, t) => [(b, cond t bl none)]
  | _ => [(false, none), (true, none)]

/-- One abstract step: `none` when the configuration halts, else the possible successors. -/
def astep : ACfg → Option (List ACfg)
  | (some q, L, h, R) => (E q h).map fun
    | (q', ⟨w, .right⟩) => (pop R).map fun p => (q', push w L, p)
    | (q', ⟨w, .left⟩) => (pop L).map fun p => (q', p.2, p.1, push w R)
  | _ => none

def a0 : ACfg := (some false, bl, false, bl)

/-- Untrusted search for a closed list of budgeted abstract configurations. -/
def bfs : ℕ → List (ℕ × ACfg) → List (ℕ × ACfg) → List (ℕ × ACfg)
  | n + 1, (k, c) :: t, S =>
    let N := (((astep E c).getD []).map ((k - 1, ·))).filter (!S.contains ·)
    bfs n (N ++ t) (N ++ S)
  | _, _, S => S

def states := (7, a0) :: bfs E 30 [(7, a0)] []

/-- The reachable pairs form a closed invariant. Every halting pair has time left. -/
def verified : Bool :=
  let S := states E
  S.all fun (k, c) =>
    (astep E c).elim (0 < k) fun l => l.all fun x => S.contains (k - 1, x)

local instance : Fintype Dir := ⟨{.left,.right}, by rintro (_|_) <;> simp⟩
deriving instance Fintype for Turing.BusyBeaver.Stmt

set_option maxHeartbeats 5000000 in
lemma valid : verified E := by
  have tables : ∀ a b c d : Code, verified (fun q x => cond q (cond x d c) (cond x b a)) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      as_aux_lemma => decide +kernel
  convert tables (E false false) (E false true) (E true false) (E true true) using 1
  congr 1
  funext q x
  cases q <;> cases x <;> rfl

lemma ex (α : Type) [Fintype α] [Inhabited α] (h : Fintype.card α = 2) : ∃ e : α ≃ Bool, e default = false :=
  ⟨(Fintype.equivOfCardEq (h.trans rfl)).trans (Equiv.swap _ false), Equiv.swap_apply_left _ _⟩

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {eΓ : Γ ≃ Bool} {eΛ : Λ ≃ Bool}

def gam (eΓ : Γ ≃ Bool) : Side → ListBlank Γ → Prop
  | some (b, t), l => eΓ l.head = b ∧ (t → l.tail = default)
  | _, _ => True

def gamC (eΓ : Γ ≃ Bool) (eΛ : Λ ≃ Bool) (a : ACfg) (c : Cfg Γ Λ) : Prop :=
  c.q.map eΛ = a.1 ∧ gam eΓ a.2.1 c.tape.left ∧ eΓ c.tape.head = a.2.2.1 ∧ gam eΓ a.2.2.2 c.tape.right

/-- The candidate's table read through the two equivalences. -/
def conj (eΓ : Γ ≃ Bool) (eΛ : Λ ≃ Bool) (M : Machine Γ Λ) (q a : Bool) : Code :=
  (M (eΛ.symm q) (eΓ.symm a)).map fun p => (p.1.map eΛ, ⟨eΓ p.2.1, p.2.2⟩)

variable (hΓ : eΓ default = false)
include hΓ

lemma gp {s : Side} {l : ListBlank Γ} (a : Γ) (h : gam eΓ s l) : gam eΓ (push (eΓ a) s) (l.cons a) := by
  refine ⟨by simp, fun e => ?_⟩
  obtain rfl : s = bl := by simpa [push] using e
  rw [ListBlank.tail_cons, ← ListBlank.cons_head_tail l, eΓ.injective (h.1.trans hΓ.symm), h.2 rfl]
  exact ListBlank.cons_head_tail default

lemma gq {s : Side} {l : ListBlank Γ} (h : gam eΓ s l) : ∃ p ∈ pop s, eΓ l.head = p.1 ∧ gam eΓ p.2 l.tail := by
  rcases s with _ | ⟨b, _ | _⟩
  · exact ⟨(eΓ l.head, none), by cases eΓ l.head <;> simp [pop], rfl, trivial⟩
  · exact ⟨(b, none), by simp [pop], h.1, trivial⟩
  · exact ⟨(b, bl), by simp [pop], h.1, by rw [h.2 rfl]; exact ⟨hΓ, fun _ => rfl⟩⟩

/-- Soundness of one abstract step. -/
lemma sound (M : Machine Γ Λ) (a : ACfg) (c : Cfg Γ Λ) (h : gamC eΓ eΛ a c) :
    (astep (conj eΓ eΛ M) a).elim (M.step c = none) fun l => ∃ c', M.step c = some c' ∧ ∃ a' ∈ l, gamC eΓ eΛ a' c' := by
  obtain ⟨_, L, _, R⟩ := a
  obtain ⟨_ | q, T⟩ := c
  · obtain ⟨⟨⟩, -⟩ := h; rfl
  obtain ⟨⟨⟩, hL, rfl, hR⟩ := h
  rcases hM : M q T.head with _ | ⟨q', w, _ | _⟩
  · simp [astep, conj, hM, Machine.step]
  all_goals simp only [astep, conj, Option.map_some, Equiv.symm_apply_apply, hM, Option.elim, step]
  · obtain ⟨p, hp, h1, h2⟩ := gq hΓ hL
    exact ⟨_, rfl, _, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, h2, h1, gp hΓ w hR⟩
  · obtain ⟨p, hp, h1, h2⟩ := gq hΓ hR
    exact ⟨_, rfl, _, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, gp hΓ w hL, h1, h2⟩

/-- If the machine survives seven transitions, every later run still has a
concrete configuration represented in the checked set. -/
lemma alive (M : Machine Γ Λ) (hΛ : eΛ default = false)
    (still : M.multiStep (init []) 7 ≠ none) (n : ℕ) :
    ∃ c a, M.multiStep (init []) n = some c ∧
      (7-n,a) ∈ states (conj eΓ eΛ M) ∧ gamC eΓ eΛ a c := by
  have cert := valid (conj eΓ eΛ M)
  simp only [verified, List.all_eq_true] at cert
  induction n with
  | zero => exact ⟨_,a0,rfl,List.mem_cons_self,congrArg some hΛ,⟨hΓ,fun _ => rfl⟩,hΓ,hΓ,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨c,a,run,mem,rel⟩ := ih
    have next := sound hΓ M a c rel
    have closed := cert _ mem
    rw [multiStep_succ,run,Option.bind_some]
    rcases e : astep (conj eΓ eΛ M) a with _ | l <;>
      simp only [e, Option.elim, List.all_eq_true, List.contains_iff_mem] at next closed
    · exact (still (multiStep_eq_none_mono (by rw [multiStep_succ,run,Option.bind_some,next])
        (by simp at closed; omega : n+1≤7))).elim
    · obtain ⟨c',step,a',ha,hr⟩ := next
      exact ⟨c',a',step,closed _ ha,hr⟩

/-- The champion 1RB1LB_1LA1RZ, with A = `false` and B = `true`. -/
def cm : Machine Bool Bool := fun q a => some (if q && a then none else some !q, ⟨true, cond (q == a) .right .left⟩)

end OMA

theorem OMA.solution : type_of% @BusyBeaver.BB_2 := by
  refine IsGreatest.csSup_eq ⟨⟨⟨Bool, Bool, _, rfl, ⟨false⟩, _, rfl, ⟨false⟩, cm,
    (isHalting_iff_exists_haltsAt _).2 ⟨6, rfl⟩⟩, haltingNumber_def cm 6 ⟨_, rfl⟩ rfl⟩, ?_⟩
  rintro _ ⟨C, hC⟩
  obtain ⟨eΓ, hΓ⟩ := ex _ C.Γ_card
  obtain ⟨eΛ, hΛ⟩ := ex _ C.Λ_card
  obtain ⟨n, h⟩ := (isHalting_iff_exists_haltsAt _).1 C.M_isHalting
  rw [← ENat.natCast_le_natCast, ← hC]
  refine sInf_le ⟨6,?_,rfl⟩
  unfold HaltsAfter
  by_contra still
  obtain ⟨_,_,run,_⟩ := alive hΓ C.M hΛ still (n+1)
  rw [h] at run
  contradiction
