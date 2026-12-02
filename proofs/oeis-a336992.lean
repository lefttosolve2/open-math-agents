import OMAStatements.S_oeis_a336992

-- Problem: A336992: The number of gaps in the sets A(n), where A(0) is the empty set and A(n+1) is the union of A(n) and the Collatz orbit of the smal
-- Upstream: formal-conjectures statements/oeis-a336992.lean:0 (declaration OMA.S_oeis_a336992.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a336992 in
private lemma addOrbit_succ (f m : ℕ) (s : List ℕ) :
    addOrbit (f + 1) m s = bif s.contains m then s else addOrbit f (T m) (m :: s) :=
  rfl

open OMA.S_oeis_a336992 in
private lemma addOrbit_step_false (f m m' : ℕ) (s : List ℕ)
    (hc : s.contains m = false) (hT : T m = m') :
    addOrbit (f + 1) m s = addOrbit f m' (m :: s) := by
  rw [addOrbit_succ, hc, hT]
  rfl

open OMA.S_oeis_a336992 in
private lemma addOrbit_step_true (f m : ℕ) (s : List ℕ)
    (hc : s.contains m = true) :
    addOrbit (f + 1) m s = s := by
  rw [addOrbit_succ, hc]
  rfl

open OMA.S_oeis_a336992 in
private lemma A_zero : A 0 = [] :=
  rfl

open OMA.S_oeis_a336992 in
private lemma A_succ (n : ℕ) :
    A (n + 1) = addOrbit 10000 (missing ((A n).length + 1) 0 (A n)) (A n) :=
  rfl

open OMA.S_oeis_a336992 in
private lemma a_eq (n : ℕ) :
    a n = (A n).countP (fun x => !(A n).contains (x + 1)) - 1 :=
  rfl

open OMA.S_oeis_a336992 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336992.main := by
  have h1 : A 1 = [0] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, A_succ, A_zero,
      show missing (([] : List ℕ).length + 1) 0 [] = 0 from rfl,
      show (10000 : ℕ) = 9999 + 1 from rfl,
      addOrbit_step_false 9999 0 0 [] rfl rfl,
      show (9999 : ℕ) = 9998 + 1 from rfl,
      addOrbit_step_true 9998 0 [0] rfl]
  have h2 : A 2 = [2, 4, 1, 0] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, A_succ, h1,
      show missing (([0] : List ℕ).length + 1) 0 [0] = 1 from rfl,
      show (10000 : ℕ) = 9999 + 1 from rfl,
      addOrbit_step_false 9999 1 4 [0] rfl rfl,
      show (9999 : ℕ) = 9998 + 1 from rfl,
      addOrbit_step_false 9998 4 2 [1, 0] rfl rfl,
      show (9998 : ℕ) = 9997 + 1 from rfl,
      addOrbit_step_false 9997 2 1 [4, 1, 0] rfl rfl,
      show (9997 : ℕ) = 9996 + 1 from rfl,
      addOrbit_step_true 9996 1 [2, 4, 1, 0] rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq, A_zero]
    rfl
  · rw [a_eq, h1]
    rfl
  · rw [a_eq, h2]
    rfl
