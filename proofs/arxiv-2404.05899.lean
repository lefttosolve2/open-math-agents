import OMAStatements.S_arxiv_2404_05899

open OMA.S_arxiv_2404_05899

namespace OMA.X_arxiv_2404_05899

private def identity {C V : Type} : Term C V := .app (.app .s .k) .k

private def abstract {C : Type} : Term C Unit → Term C Empty
  | .const c => .app .k (.const c)
  | .var _ => identity
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (abstract t)) (abstract u)

private theorem abstract_spec {C A : Type} (M : Applicative A) (c : C → A)
    (t : Term C Unit) (x : A) :
    M.app ((abstract t).eval M.app M.k M.s c Empty.elim) x =
      t.eval M.app M.k M.s c (fun _ => x) := by
  induction t with
  | const => simp [abstract,Term.eval,M.k_rule]
  | var => simp [abstract,identity,Term.eval,M.s_rule,M.k_rule]
  | k => simp [abstract,Term.eval,M.k_rule]
  | s => simp [abstract,Term.eval,M.k_rule]
  | app t u ht hu => simp [abstract,Term.eval,M.s_rule,ht,hu]

end OMA.X_arxiv_2404_05899

open OMA.X_arxiv_2404_05899

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    exact ⟨abstract t,fun _ M c x => abstract_spec M c t x⟩
  · let u : Term Empty Unit := .app (.app .s (.app .k (.var ())))
      (.app (.app .s identity) identity)
    refine ⟨abstract (.app u u),?_⟩
    intro A M f
    dsimp only
    rw [abstract_spec]
    let v := u.eval M.app M.k M.s Empty.elim (fun _ => f)
    change M.app v v = M.app f (M.app v v)
    have hv (x : A) : M.app v x = M.app f (M.app x x) := by
      simp [v,u,identity,Term.eval,M.s_rule,M.k_rule]
    exact hv v
