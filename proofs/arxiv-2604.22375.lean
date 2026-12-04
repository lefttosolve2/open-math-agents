import OMAStatements.S_arxiv_2604_22375

-- Problem: Visibly Pushdown Languages in Groups
-- Upstream: formal-conjectures statements/arxiv-2604.22375.lean:0 (declaration OMA.S_arxiv_2604_22375.main)
-- Credit: @Rul1an (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Anisimov's theorem: the word problem of a group, over a generating alphabet,
-- is a regular language exactly when the group is finite.
-- Finite group: the Cayley automaton (states are group elements, reading s multiplies by s,
-- start 1, accept 1) recognises the word problem.
-- Regular word problem: pick a word for every group element. If two such words lead the
-- automaton to the same state, appending a word for the inverse of the second element
-- shows the two elements are equal, so the group injects into the finite state set.

namespace OMA.Anisimov

variable {G : Type} [Group G] {S : Set G}

lemma word_append (x y : List S) :
    FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (x ++ y)) =
      FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) *
        FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList y) := by
  rw [FreeMonoid.ofList_append, map_mul]

lemma word_cons (a : S) (x : List S) :
    FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (a :: x)) =
      (a : G) * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) := by
  rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]

-- The Cayley automaton of G over the alphabet S.
def cayleyDFA (S : Set G) : DFA S G where
  step g s := g * (s : G)
  start := 1
  accept := {1}

lemma cayleyDFA_evalFrom (g : G) (x : List S) :
    (cayleyDFA S).evalFrom g x = g * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) := by
  induction x generalizing g with
  | nil => simp [DFA.evalFrom_nil]
  | cons a x ih =>
    rw [DFA.evalFrom_cons, ih, word_cons]
    simp [cayleyDFA, mul_assoc]

lemma regular_of_finite [Finite G] :
    Language.IsRegular {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  refine ⟨G, inferInstance, cayleyDFA S, ?_⟩
  ext w
  rw [DFA.mem_accepts]
  show (cayleyDFA S).evalFrom 1 w ∈ ({1} : Set G) ↔ _
  rw [cayleyDFA_evalFrom, one_mul]
  rfl

lemma finite_of_regular
    (hsurj : Function.Surjective (FreeMonoid.lift ((↑) : S → G)))
    (hreg : Language.IsRegular {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1}) :
    Finite G := by
  obtain ⟨σ, hσ, M, hM⟩ := hreg
  have hword : ∀ g : G, ∃ w : List S,
      FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = g := by
    intro g
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨FreeMonoid.toList x, by rwa [FreeMonoid.ofList_toList]⟩
  choose c hc using hword
  have hmem : ∀ w : List S,
      w ∈ M.accepts ↔ FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1 := by
    intro w
    rw [hM]
    rfl
  have heval : ∀ x y : List S, M.eval (x ++ y) = M.evalFrom (M.eval x) y := fun x y =>
    M.evalFrom_of_append M.start x y
  refine Finite.of_injective (fun g => M.eval (c g)) ?_
  intro g h hgh
  have key : ∀ k : G, c k ++ c h⁻¹ ∈ M.accepts ↔ k * h⁻¹ = 1 := by
    intro k
    rw [hmem, word_append, hc, hc]
  have h1 : c h ++ c h⁻¹ ∈ M.accepts := (key h).2 (mul_inv_cancel h)
  have h2 : c g ++ c h⁻¹ ∈ M.accepts := by
    rw [DFA.mem_accepts, heval] at h1 ⊢
    have hgh' : M.eval (c g) = M.eval (c h) := hgh
    rw [hgh']
    exact h1
  exact mul_inv_eq_one.mp ((key g).1 h2)

end OMA.Anisimov

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hsurj
  refine ⟨OMA.Anisimov.finite_of_regular hsurj, fun hfin => ?_⟩
  haveI := hfin
  exact OMA.Anisimov.regular_of_finite
