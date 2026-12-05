import OMAStatements.S_arxiv_2404_05899
import Mathlib

namespace Ax240405899

open OMA.S_arxiv_2404_05899

theorem abstraction (C : Type) (t : Term C Unit) : ∃ u : Term C Empty,
    ∀ (A : Type) (M : Applicative A) (c : C → A) (x : A),
      M.app (u.eval M.app M.k M.s c Empty.elim) x =
        t.eval M.app M.k M.s c (fun _ => x) := by
  induction t with
  | const a =>
    refine ⟨.app .k (.const a), fun A M c x => ?_⟩
    simp only [Term.eval]
    exact M.k_rule _ _
  | var v =>
    refine ⟨.app (.app .s .k) .k, fun A M c x => ?_⟩
    simp only [Term.eval]
    rw [M.s_rule, M.k_rule]
  | k =>
    refine ⟨.app .k .k, fun A M c x => ?_⟩
    simp only [Term.eval]
    exact M.k_rule _ _
  | s =>
    refine ⟨.app .k .s, fun A M c x => ?_⟩
    simp only [Term.eval]
    exact M.k_rule _ _
  | app t1 t2 ih1 ih2 =>
    obtain ⟨u1, h1⟩ := ih1
    obtain ⟨u2, h2⟩ := ih2
    refine ⟨.app (.app .s u1) u2, fun A M c x => ?_⟩
    simp only [Term.eval]
    rw [M.s_rule, h1 A M c x, h2 A M c x]

def tI : Term Empty Empty := .app (.app .s .k) .k

def tSII : Term Empty Empty := .app (.app .s tI) tI

def tW : Term Empty Empty := .app (.app .s (.app (.app .s (.app .k .s)) .k)) (.app .k tSII)

def tR : Term Empty Empty := .app (.app .s tW) tW

theorem fixedPoint (A : Type) (M : Applicative A) (f : A) :
    M.app (tR.eval M.app M.k M.s Empty.elim Empty.elim) f =
      M.app f (M.app (tR.eval M.app M.k M.s Empty.elim Empty.elim) f) := by
  have hI : ∀ a, M.app (M.app (M.app M.s M.k) M.k) a = a := by
    intro a
    rw [M.s_rule, M.k_rule]
  obtain ⟨i, hi⟩ : ∃ i, i = M.app (M.app M.s M.k) M.k := ⟨_, rfl⟩
  have hI' : ∀ a, M.app i a = a := by
    intro a
    rw [hi]
    exact hI a
  obtain ⟨sii, hsii⟩ : ∃ sii, sii = M.app (M.app M.s i) i := ⟨_, rfl⟩
  have hS : ∀ a, M.app sii a = M.app a a := by
    intro a
    rw [hsii, M.s_rule, hI']
  obtain ⟨w, hw⟩ : ∃ w, w = M.app (M.app M.s (M.app (M.app M.s (M.app M.k M.s)) M.k))
      (M.app M.k sii) := ⟨_, rfl⟩
  have hW : ∀ g, M.app w g = M.app (M.app M.s (M.app M.k g)) sii := by
    intro g
    rw [hw, M.s_rule, M.s_rule, M.k_rule, M.k_rule]
  have hV : ∀ g a, M.app (M.app (M.app M.s (M.app M.k g)) sii) a = M.app g (M.app a a) := by
    intro g a
    rw [M.s_rule, M.k_rule, hS]
  have hR : tR.eval M.app M.k M.s Empty.elim Empty.elim = M.app (M.app M.s w) w := by
    simp only [tR, tW, tSII, tI, Term.eval]
    rw [hw, hsii, hi]
  rw [hR, M.s_rule, hW]
  exact hV f _

end Ax240405899

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05899.main := ⟨Ax240405899.abstraction, ⟨Ax240405899.tR, fun A M f => Ax240405899.fixedPoint A M f⟩⟩
