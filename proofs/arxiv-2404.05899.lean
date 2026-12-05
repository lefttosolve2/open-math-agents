import OMAStatements.S_arxiv_2404_05899
import Mathlib

/-!
Bracket abstraction: a constant or a combinator `a` is abstracted to `K a`, the variable to
`S K K`, and an application `t u` to `S [t] [u]`; the S and K equations give the required
identity by induction on the term.

Fixed points: write `I = S K K` and `M = S I I`, so `M a = a a`. Take
`r = S (K M) (S (S (K S) K) (K M))`. Then `r f = M W` with `W = S (K f) M`, and
`M W = W W = (K f W) (M W) = f (M W)`, so `y = r f` satisfies `y = f y`.
-/

open OMA.S_arxiv_2404_05899 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := by
  constructor
  · intro C t
    induction t with
    | const a => exact ⟨Term.app Term.k (Term.const a), fun A M c x => M.k_rule _ _⟩
    | var v =>
      refine ⟨Term.app (Term.app Term.s Term.k) Term.k, fun A M c x => ?_⟩
      show M.app (M.app (M.app M.s M.k) M.k) x = x
      rw [M.s_rule, M.k_rule]
    | k => exact ⟨Term.app Term.k Term.k, fun A M c x => M.k_rule _ _⟩
    | s => exact ⟨Term.app Term.k Term.s, fun A M c x => M.k_rule _ _⟩
    | app t1 t2 ih1 ih2 =>
      obtain ⟨u1, h1⟩ := ih1
      obtain ⟨u2, h2⟩ := ih2
      refine ⟨Term.app (Term.app Term.s u1) u2, fun A M c x => ?_⟩
      show M.app (M.app (M.app M.s (u1.eval M.app M.k M.s c Empty.elim))
          (u2.eval M.app M.k M.s c Empty.elim)) x =
        M.app (t1.eval M.app M.k M.s c (fun _ => x)) (t2.eval M.app M.k M.s c (fun _ => x))
      rw [M.s_rule, h1 A M c x, h2 A M c x]
  · refine ⟨Term.app
      (Term.app Term.s (Term.app Term.k
        (Term.app (Term.app Term.s (Term.app (Term.app Term.s Term.k) Term.k))
          (Term.app (Term.app Term.s Term.k) Term.k))))
      (Term.app (Term.app Term.s (Term.app (Term.app Term.s (Term.app Term.k Term.s)) Term.k))
        (Term.app Term.k
          (Term.app (Term.app Term.s (Term.app (Term.app Term.s Term.k) Term.k))
            (Term.app (Term.app Term.s Term.k) Term.k)))), ?_⟩
    intro A M f
    obtain ⟨Mm, hMm, hM⟩ : ∃ Mm : A,
        Mm = M.app (M.app M.s (M.app (M.app M.s M.k) M.k)) (M.app (M.app M.s M.k) M.k) ∧
          ∀ a : A, M.app Mm a = M.app a a := by
      refine ⟨_, rfl, fun a => ?_⟩
      rw [M.s_rule, M.s_rule, M.k_rule]
    have hr : M.app (M.app (M.app M.s (M.app M.k Mm))
        (M.app (M.app M.s (M.app (M.app M.s (M.app M.k M.s)) M.k)) (M.app M.k Mm))) f =
        M.app Mm (M.app (M.app M.s (M.app M.k f)) Mm) := by
      rw [M.s_rule, M.k_rule, M.s_rule, M.k_rule, M.s_rule, M.k_rule]
    have hW : M.app (M.app (M.app M.s (M.app M.k f)) Mm) (M.app (M.app M.s (M.app M.k f)) Mm) =
        M.app f (M.app Mm (M.app (M.app M.s (M.app M.k f)) Mm)) := by
      rw [M.s_rule, M.k_rule]
    simp only [Term.eval]
    rw [← hMm, hr]
    conv_lhs => rw [hM, hW]
