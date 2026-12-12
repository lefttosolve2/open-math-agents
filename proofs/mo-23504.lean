import OMAStatements.S_mo_23504

/-!
# A hidden conflict forces linearly many clause probes

Each block uses three variables x, y, z. In the marked block all four
assignments to x,y are forbidden. In every other block we replace the
clause forbidding (true,true) by a clause forbidding (false,false) on
x,z. This keeps all four clauses distinct and admits the all-true assignment.
-/

open OMA.S_mo_23504

namespace HiddenConflict

variable {n : Nat}

def block (i : Slot n) : Clause (Var n) :=
  ⟨(i.1, none), (i.1, some true), i.2.1, i.2.2⟩

def neutral (i : Slot n) : Clause (Var n) :=
  if i.2.1 = true ∧ i.2.2 = true then
    ⟨(i.1, none), (i.1, some false), false, false⟩
  else block i

def instanceAt (j : Fin n) (i : Slot n) : Clause (Var n) :=
  if i.1 = j then block i else neutral i

lemma proper (j : Fin n) (i : Slot n) :
    (instanceAt j i).x ≠ (instanceAt j i).y := by
  unfold instanceAt neutral
  split_ifs <;> simp [block]

lemma marked (j : Fin n) (a b : Bool) :
    instanceAt j (j, a, b) = ⟨(j, none), (j, some true), a, b⟩ := by
  simp [instanceAt, block]

lemma noModel (j : Fin n) : Unsat (instanceAt j) := by
  rintro ⟨f, hf⟩
  specialize hf (j, f (j, none), f (j, some true))
  rw [marked] at hf
  simp [Allows] at hf

/-- Every value has local support before branching, even in the marked block. -/
lemma initialStable (j : Fin n) : Stable (instanceAt j) full full := by
  refine ⟨fun _ _ h => h, fun _ => ⟨true, trivial⟩, ?_⟩
  intro i
  constructor
  · intro u _
    exact ⟨!(instanceAt j i).b, trivial, Or.inr (by simp)⟩
  · intro v _
    exact ⟨!(instanceAt j i).a, trivial, Or.inl (by simp)⟩

/-- Fixing x in the marked block destroys support for both values of y. -/
lemma closes (j : Fin n) (a : Bool) :
    Refutes (instanceAt j) (fixAt full (j, none) a) .leaf := by
  rw [Refutes]
  rintro ⟨E, hsub, hne, hs⟩
  obtain ⟨b, hb⟩ := hne (j, some true)
  specialize hs (j, a, b)
  rw [marked] at hs
  obtain ⟨u, hu, hok⟩ := hs.2 b hb
  have he : u = a := (hsub (j, none) u hu).2 rfl
  simp [Allows, he] at hok

def witness (j : Fin n) : Tree (Var n) :=
  .split (j, none) .leaf .leaf

lemma positive (t : Tree (Var n)) : 1 ≤ nodes t := by
  cases t <;> simp only [nodes] <;> omega

lemma minimumTree (j : Fin n) : Optimal (instanceAt j) (witness j) := by
  constructor
  · rw [witness, Refutes]
    exact ⟨fun _ => ⟨full, initialStable j, trivial⟩, closes j false, closes j true⟩
  · intro u hu
    change 3 ≤ nodes u
    cases u with
    | leaf =>
      rw [Refutes] at hu
      exact (hu ⟨full, initialStable j⟩).elim
    | split x l r =>
      rw [nodes]
      have := positive l
      have := positive r
      omega

/-- Fix every unmarked variable to true, leaving the marked block free. -/
def remaining (j : Fin n) : Dom (Var n) :=
  fun x a => x.1 = j ∨ a = true

lemma away (j : Fin n) (x : Var n) (hx : x.1 ≠ j) :
    Stable (instanceAt j) (fixAt full x true) (remaining j) := by
  refine ⟨?_, fun _ => ⟨true, Or.inr rfl⟩, ?_⟩
  · intro y a ha
    refine ⟨trivial, ?_⟩
    intro h
    subst y
    exact ha.resolve_left hx
  · intro i
    by_cases hi : i.1 = j
    · rw [instanceAt, if_pos hi]
      constructor
      · intro u _
        exact ⟨!i.2.2, Or.inl hi, Or.inr (by simp [block])⟩
      · intro v _
        exact ⟨!i.2.1, Or.inl hi, Or.inl (by simp [block])⟩
    · rw [instanceAt, if_neg hi]
      have hl : (neutral i).x.1 = i.1 := by
        unfold neutral
        split <;> rfl
      have hr : (neutral i).y.1 = i.1 := by
        unfold neutral
        split <;> rfl
      have good : Allows (neutral i) true true := by
        obtain ⟨k, a, b⟩ := i
        cases a <;> cases b <;> simp [Allows, neutral, block]
      constructor
      · intro u hu
        have e := hu.resolve_left (hl ▸ hi : (neutral i).x.1 ≠ j)
        exact ⟨true, Or.inr rfl, e.symm ▸ good⟩
      · intro v hv
        have e := hv.resolve_left (hr ▸ hi : (neutral i).y.1 ≠ j)
        exact ⟨true, Or.inr rfl, e.symm ▸ good⟩

/-- A fixed answer tree can work for at most one hidden block. -/
def guess : Tree (Var n) → Finset (Fin n)
  | .leaf => ∅
  | .split x _ _ => {x.1}

lemma guessBound (t : Tree (Var n)) : (guess t).card ≤ 1 := by
  cases t <;> simp [guess]

lemma mustGuess (j : Fin n) (t : Tree (Var n)) (ht : Optimal (instanceAt j) t) :
    j ∈ guess t := by
  have hs := ht.2 _ (minimumTree j).1
  have h := ht.1
  cases t with
  | leaf =>
    rw [Refutes] at h
    exact (h ⟨full, initialStable j⟩).elim
  | split x l r =>
    rw [Refutes] at h
    have hright := h.2.2
    have hl := positive l
    change nodes (.split x l r) ≤ 3 at hs
    rw [nodes] at hs
    cases r with
    | leaf =>
      rw [Refutes] at hright
      have he : x.1 = j := by
        by_contra hn
        exact hright ⟨remaining j, away j x hn⟩
      simp [guess, he]
    | split y a b =>
      rw [nodes] at hs
      have ha := positive a
      have hb := positive b
      omega

/-- Follow only the all-neutral transcript. A read can add at most its own
block to the success set of the continuation on the neutral response. -/
lemma probeBound {q : Nat} (A : Algorithm (Slot n) (Var n) q) :
    ∃ T : Finset (Fin n), T.card ≤ q + 1 ∧
      ∀ j, Optimal (instanceAt j) (run (instanceAt j) A) → j ∈ T := by
  induction A with
  | @output q t =>
    refine ⟨guess t, (guessBound t).trans (by omega), ?_⟩
    intro j hj
    rw [run] at hj
    exact mustGuess j t hj
  | @read q i next ih =>
    obtain ⟨T, hc, hT⟩ := ih (neutral i)
    refine ⟨insert i.1 T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    intro j hj
    by_cases e : i.1 = j
    · exact Finset.mem_insert.mpr (Or.inl e.symm)
    · have same : instanceAt j i = neutral i := if_neg e
      rw [run, same] at hj
      exact Finset.mem_insert.mpr (Or.inr (hT j hj))

end HiddenConflict

open HiddenConflict

theorem OMA.solution : type_of% @OMA.S_mo_23504.main := by
  intro n
  refine ⟨instanceAt, fun j => ⟨proper j, noModel j, witness j, minimumTree j, rfl⟩, ?_⟩
  intro q A
  obtain ⟨T, hcard, hsucc⟩ := probeBound A
  refine ⟨T, hcard, hsucc, ?_⟩
  intro h
  by_contra noFailure
  have hall : ∀ j, j ∈ T := by
    intro j
    apply hsucc
    by_contra hn
    exact noFailure ⟨j, hn⟩
  rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at hcard
  omega
