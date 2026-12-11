import OMAStatements.S_arxiv_2404_05899
import Mathlib

open OMA.S_arxiv_2404_05899 in
def OMA.abs2404 {C : Type} : Term C Unit → Term C Empty
  | .const a => .app .k (.const a)
  | .var _ => .app (.app .s .k) .k
  | .k => .app .k .k
  | .s => .app .k .s
  | .app t u => .app (.app .s (OMA.abs2404 t)) (OMA.abs2404 u)

open OMA.S_arxiv_2404_05899 in
def OMA.conv2404 : Term Unit Empty → Term Empty Unit
  | .const _ => .var ()
  | .var e => e.elim
  | .k => .k
  | .s => .s
  | .app t u => .app (OMA.conv2404 t) (OMA.conv2404 u)

open OMA.S_arxiv_2404_05899 in
theorem OMA.abs_spec2404 {C A : Type} (M : Applicative A) (c : C → A) (x : A) (t : Term C Unit) :
    M.app ((OMA.abs2404 t).eval M.app M.k M.s c Empty.elim) x =
      t.eval M.app M.k M.s c (fun _ => x) := by
  induction t <;> simp_all only [OMA.abs2404, Term.eval, M.k_rule, M.s_rule]

open OMA.S_arxiv_2404_05899 in
theorem OMA.conv_spec2404 {A : Type} (M : Applicative A) (w : A) (t : Term Unit Empty) :
    (OMA.conv2404 t).eval M.app M.k M.s Empty.elim (fun _ => w) =
      t.eval M.app M.k M.s (fun _ => w) Empty.elim := by
  induction t <;> simp_all only [OMA.conv2404, Term.eval] <;> exact Empty.elim (by assumption)

open OMA.S_arxiv_2404_05899 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  refine ⟨fun C t => ⟨OMA.abs2404 t, fun A M c x => OMA.abs_spec2404 M c x t⟩, ?_⟩
  let t1 : Term Unit Unit := .app (.var ()) (.app (.app (.const ()) (.const ())) (.var ()))
  let W : Term Empty Empty := OMA.abs2404 (OMA.conv2404 (OMA.abs2404 t1))
  have hW : ∀ (A : Type) (M : Applicative A) (w f : A),
      M.app (M.app (W.eval M.app M.k M.s Empty.elim Empty.elim) w) f = M.app f (M.app (M.app w w) f) := by
    intro A M w f
    dsimp only [W]
    rw [OMA.abs_spec2404, OMA.conv_spec2404, OMA.abs_spec2404] <;> rfl
  exact ⟨.app W W, fun A M f => hW A M _ f⟩
