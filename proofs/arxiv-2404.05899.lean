import OMAStatements.S_arxiv_2404_05899

open OMA.S_arxiv_2404_05899

private def identityTerm {C V : Type*} : Term C V :=
  .app (.app .s .k) .k

private def abstract {C : Type*} : Term C Unit → Term C Empty
  | .const a => .app .k (.const a)
  | .var _ => identityTerm
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (abstract t)) (abstract u)

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    refine ⟨abstract t, ?_⟩
    intro A M c x
    induction t with
    | const a => exact M.k_rule (c a) x
    | var v => simp [abstract, identityTerm, Term.eval, M.s_rule, M.k_rule]
    | k => exact M.k_rule M.k x
    | s => exact M.k_rule M.s x
    | app t u iht ihu =>
      simp only [abstract, Term.eval, M.s_rule]
      exact congrArg₂ M.app iht ihu
  · let d : Term Empty Empty := .app (.app .s identityTerm) identityTerm
    let g : Term Empty Empty := .app (.app .s (.app (.app .s (.app .k .s)) .k)) (.app .k d)
    refine ⟨.app (.app .s g) g, ?_⟩
    intro A M f
    let v := g.eval M.app M.k M.s Empty.elim Empty.elim
    let w := d.eval M.app M.k M.s Empty.elim Empty.elim
    have hw (x : A) : M.app w x = M.app x x := by
      simp [w, d, identityTerm, Term.eval, M.s_rule, M.k_rule]
    have hv : M.app v f = M.app (M.app M.s (M.app M.k f)) w := by
      simp [v, g, w, Term.eval, M.s_rule, M.k_rule]
    change M.app (M.app (M.app M.s v) v) f =
      M.app f (M.app (M.app (M.app M.s v) v) f)
    rw [M.s_rule]
    conv_lhs =>
      rw [hv, M.s_rule, M.k_rule, hw]
    rw [hv]
