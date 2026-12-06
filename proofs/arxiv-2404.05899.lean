import OMAStatements.S_arxiv_2404_05899

open OMA.S_arxiv_2404_05899

private def absTerm {C : Type} : Term C Unit → Term C Empty
  | .const a => .app .k (.const a)
  | .var _ => .app (.app .s .k) .k
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t₁ t₂ => .app (.app .s (absTerm t₁)) (absTerm t₂)

private theorem absTerm_eval {C A : Type} (M : Applicative A) (c : C → A) (x : A)
    (t : Term C Unit) :
    M.app ((absTerm t).eval M.app M.k M.s c Empty.elim) x =
      t.eval M.app M.k M.s c (fun _ => x) := by
  induction t with
  | const a => exact M.k_rule (c a) x
  | var _ =>
    change M.app (M.app (M.app M.s M.k) M.k) x = x
    rw [M.s_rule, M.k_rule]
  | k => exact M.k_rule M.k x
  | s => exact M.k_rule M.s x
  | app t₁ t₂ ih₁ ih₂ =>
    change M.app (M.app (M.app M.s ((absTerm t₁).eval M.app M.k M.s c Empty.elim))
      ((absTerm t₂).eval M.app M.k M.s c Empty.elim)) x =
      M.app (t₁.eval M.app M.k M.s c (fun _ => x)) (t₂.eval M.app M.k M.s c (fun _ => x))
    rw [M.s_rule, ih₁, ih₂]

private def constUnitToVar : Term Unit Empty → Term Empty Unit
  | .const _ => .var ()
  | .var e => Empty.elim e
  | .k => .k
  | .s => .s
  | .app t₁ t₂ => .app (constUnitToVar t₁) (constUnitToVar t₂)

private theorem constUnitToVar_eval {A : Type} (M : Applicative A) (f : A)
    (t : Term Unit Empty) :
    (constUnitToVar t).eval M.app M.k M.s Empty.elim (fun _ => f) =
      t.eval M.app M.k M.s (fun _ => f) Empty.elim := by
  induction t with
  | const _ => rfl
  | var e => exact Empty.elim e
  | k => rfl
  | s => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    change M.app ((constUnitToVar t₁).eval M.app M.k M.s Empty.elim (fun _ => f))
      ((constUnitToVar t₂).eval M.app M.k M.s Empty.elim (fun _ => f)) =
      M.app (t₁.eval M.app M.k M.s (fun _ => f) Empty.elim)
        (t₂.eval M.app M.k M.s (fun _ => f) Empty.elim)
    rw [ih₁, ih₂]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    exact ⟨absTerm t, fun A M c x => absTerm_eval M c x t⟩
  · let t₁ : Term Unit Unit := .app (.const ()) (.app (.var ()) (.var ()))
    let t₂ : Term Empty Unit := constUnitToVar (absTerm t₁)
    let r : Term Empty Empty := absTerm (.app t₂ t₂)
    refine ⟨r, fun A M f => ?_⟩
    dsimp only
    rw [absTerm_eval]
    change M.app (t₂.eval M.app M.k M.s Empty.elim (fun _ => f))
      (t₂.eval M.app M.k M.s Empty.elim (fun _ => f)) =
      M.app f (M.app (t₂.eval M.app M.k M.s Empty.elim (fun _ => f))
        (t₂.eval M.app M.k M.s Empty.elim (fun _ => f)))
    have ht₂ : t₂.eval M.app M.k M.s Empty.elim (fun _ => f) =
        (absTerm t₁).eval M.app M.k M.s (fun _ => f) Empty.elim :=
      constUnitToVar_eval M f (absTerm t₁)
    rw [ht₂]
    exact absTerm_eval M (fun _ => f) ((absTerm t₁).eval M.app M.k M.s (fun _ => f) Empty.elim) t₁
