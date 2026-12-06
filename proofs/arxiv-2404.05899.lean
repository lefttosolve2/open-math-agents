import OMAStatements.S_arxiv_2404_05899

open OMA.S_arxiv_2404_05899

private def absTerm {C : Type} : Term C Unit → Term C Empty
  | .const a => .app .k (.const a)
  | .var _ => .app (.app .s .k) .k
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (absTerm t)) (absTerm u)

private lemma absTerm_eval {C : Type} (t : Term C Unit) (A : Type) (M : Applicative A)
    (c : C → A) (x : A) :
    M.app ((absTerm t).eval M.app M.k M.s c Empty.elim) x =
      t.eval M.app M.k M.s c (fun _ => x) := by
  induction t with
  | const a => exact M.k_rule (c a) x
  | var u =>
    simp only [absTerm, Term.eval]
    rw [M.s_rule M.k M.k x, M.k_rule x (M.app M.k x)]
  | k => exact M.k_rule M.k x
  | s => exact M.k_rule M.s x
  | app t u iht ihu =>
    simp only [absTerm, Term.eval]
    rw [M.s_rule, iht, ihu]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  refine ⟨?_, ?_⟩
  · intro C t
    exact ⟨absTerm t, fun A M c x => absTerm_eval t A M c x⟩
  · let iTerm : Term Empty Unit := .app (.app .s .k) .k
    let wTerm : Term Empty Unit :=
      .app (.app .s (.app .k (.var ()))) (.app (.app .s iTerm) iTerm)
    let r : Term Empty Empty := absTerm (.app wTerm wTerm)
    refine ⟨r, fun A M f => ?_⟩
    dsimp only
    rw [absTerm_eval (.app wTerm wTerm) A M Empty.elim f]
    simp only [Term.eval, wTerm, iTerm]
    set u : A := M.app (M.app M.s (M.app M.k f)) (M.app (M.app M.s (M.app (M.app M.s M.k) M.k)) (M.app (M.app M.s M.k) M.k))
    calc
      M.app u u = M.app (M.app (M.app M.k f) u)
          (M.app (M.app (M.app M.s (M.app (M.app M.s M.k) M.k)) (M.app (M.app M.s M.k) M.k)) u) := by
        dsimp [u]
        exact M.s_rule _ _ _
      _ = M.app f (M.app (M.app (M.app (M.app M.s M.k) M.k) u)
          (M.app (M.app (M.app M.s M.k) M.k) u)) := by
        rw [M.k_rule, M.s_rule]
      _ = M.app f (M.app u u) := by
        have hI : M.app (M.app (M.app M.s M.k) M.k) u = u := by
          rw [M.s_rule, M.k_rule]
        rw [hI]
