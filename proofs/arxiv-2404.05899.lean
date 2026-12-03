import OMAStatements.S_arxiv_2404_05899

namespace OMAAux2404

open OMA.S_arxiv_2404_05899

def rename {C V W : Type} (f : V → W) : Term C V → Term C W
  | .const a => .const a
  | .var x => .var (f x)
  | .k => .k
  | .s => .s
  | .app t u => .app (rename f t) (rename f u)

theorem eval_rename {C V W A : Type} (op : A → A → A) (k s : A) (c : C → A) (v : W → A)
    (f : V → W) (t : Term C V) :
    (rename f t).eval op k s c v = t.eval op k s c (v ∘ f) := by
  induction t with
  | const a => rfl
  | var x => rfl
  | k => rfl
  | s => rfl
  | app t u iht ihu => simp only [rename, Term.eval, iht, ihu]

def abs {C V : Type} : Term C (Option V) → Term C V
  | .const a => .app .k (.const a)
  | .var none => .app (.app .s .k) .k
  | .var (some x) => .app .k (.var x)
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (abs t)) (abs u)

theorem eval_abs {C V A : Type} (M : Applicative A) (c : C → A) (v : V → A)
    (t : Term C (Option V)) (x : A) :
    M.app ((abs t).eval M.app M.k M.s c v) x =
      t.eval M.app M.k M.s c (fun o => Option.elim o x v) := by
  induction t with
  | const a => simp only [abs, Term.eval, M.k_rule]
  | var o =>
    cases o with
    | none => simp only [abs, Term.eval, M.s_rule, M.k_rule, Option.elim]
    | some y => simp only [abs, Term.eval, M.k_rule, Option.elim]
  | k => simp only [abs, Term.eval, M.k_rule]
  | s => simp only [abs, Term.eval, M.k_rule]
  | app t u iht ihu => simp only [abs, Term.eval, M.s_rule, iht, ihu]

end OMAAux2404

open OMA.S_arxiv_2404_05899 OMAAux2404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  refine ⟨fun C t => ⟨abs (rename (fun _ => (none : Option Empty)) t), fun A M c x => ?_⟩, ?_⟩
  · rw [eval_abs, eval_rename]
    rfl
  · -- Turing's fixed point combinator
    let t2 : Term Empty (Option (Option Empty)) :=
      .app (.var none) (.app (.app (.var (some none)) (.var (some none))) (.var none))
    let A' : Term Empty Empty := abs (abs t2)
    refine ⟨.app A' A', fun A M f => ?_⟩
    have key : ∀ a b : A, M.app (M.app (A'.eval M.app M.k M.s Empty.elim Empty.elim) a) b =
        M.app b (M.app (M.app a a) b) := by
      intro a b
      simp only [A']
      rw [eval_abs, eval_abs]
      rfl
    show M.app (M.app (A'.eval M.app M.k M.s Empty.elim Empty.elim)
        (A'.eval M.app M.k M.s Empty.elim Empty.elim)) f =
      M.app f (M.app (M.app (A'.eval M.app M.k M.s Empty.elim Empty.elim)
        (A'.eval M.app M.k M.s Empty.elim Empty.elim)) f)
    conv_lhs => rw [key]
