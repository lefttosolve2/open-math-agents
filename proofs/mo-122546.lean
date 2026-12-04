import OMAStatements.S_mo_122546
import Mathlib

def opus37_B : NFA Unit Bool where
  step b _ := if b then ∅ else Set.univ
  start := Set.univ
  accept := {true}

def opus37_A : NFA Unit Unit where
  step _ _ := Set.univ
  start := Set.univ
  accept := Set.univ

theorem opus37_evalFrom_univ (x : List Unit) : opus37_B.evalFrom Set.univ x = Set.univ := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [NFA.evalFrom_cons]
    have : opus37_B.stepSet Set.univ a = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      rw [NFA.mem_stepSet]
      exact ⟨false, Set.mem_univ _, by simp [opus37_B]⟩
    rw [this, ih]

theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  refine ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, opus37_A, opus37_B, ?_, ?_⟩
  · intro x _
    refine ⟨true, rfl, ?_⟩
    show true ∈ opus37_B.evalFrom opus37_B.start x
    rw [show opus37_B.start = Set.univ from rfl, opus37_evalFrom_univ]
    exact Set.mem_univ _
  · intro h
    obtain ⟨r, h0, hstep, hacc⟩ := h (fun _ => ()) ⟨fun _ => (), Set.mem_univ _,
      fun _ => Set.mem_univ _, fun N => ⟨N, le_rfl, Set.mem_univ _⟩⟩
    have hfalse : ∀ n, r n = false := by
      intro n
      have := hstep n
      cases hr : r n with
      | false => rfl
      | true =>
        rw [hr] at this
        simp [opus37_B] at this
    obtain ⟨n, -, hn⟩ := hacc 0
    rw [hfalse n] at hn
    simp [opus37_B] at hn
