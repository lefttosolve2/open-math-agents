import OMAStatements.S_mo_408148
import Mathlib

theorem OMA.mo408148_eq {R : Type} [Subsingleton R] (m n m' n' : ℕ)
    (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin m') (Fin n') R) (hm : m = m') (hn : n = n') :
    (OMA.S_mo_408148.Mat.mk m n X) = OMA.S_mo_408148.Mat.mk m' n' Y := by
  subst hm hn
  congr 1
  exact Subsingleton.elim X Y

def OMA.mo408148_e {R : Type} [Zero R] (X : OMA.S_mo_408148.Mat R) : R :=
  if h : 0 < X.rows ∧ 0 < X.cols then X.entries ⟨0, h.1⟩ ⟨0, h.2⟩ else 0

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    have h1 := congrArg OMA.mo408148_e (h ⟨1, 1, fun _ _ => 1⟩ ⟨0, 1, fun i => i.elim0⟩)
    have e1 : (1 : R) = 0 := h1
    exact one_ne_zero e1
  · intro hs A B
    exact OMA.mo408148_eq _ _ _ _ _ _ (Nat.add_comm _ _) (Nat.add_comm _ _)
