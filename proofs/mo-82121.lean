import OMAStatements.S_mo_82121
import Mathlib
open OMA.S_mo_82121

namespace OMA.S_mo_82121.Sol

theorem lg_adj {V : Type*} {G : SimpleGraph V} (e f : G.edgeSet) (v : V) (h : e ≠ f)
    (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) : G.lineGraph.Adj e f := by
  have h' : (e : Sym2 V) ≠ f := fun x => h (Subtype.ext x)
  simp only [SimpleGraph.lineGraph, SimpleGraph.fromRel_adj]
  first
  | exact ⟨h, v, he, hf⟩
  | exact ⟨h, Or.inl ⟨h', v, he, hf⟩⟩
  | exact ⟨h, Or.inl ⟨v, he, hf⟩⟩
  | exact ⟨h, Or.inl ⟨h', ⟨v, he, hf⟩⟩⟩

theorem lg_reach {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ (e f : G.edgeSet), u ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → G.lineGraph.Reachable e f := by
  induction p with
  | nil =>
    intro e f he hf
    by_cases h : e = f
    · subst h; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      exact lg_adj _ _ _ h he hf
  | @cons a b c hadj p ih =>
    intro e f he hf
    have hg : s(a, b) ∈ G.edgeSet := hadj
    have r := ih ⟨s(a,b), hg⟩ f (by simp) hf
    by_cases h : e = (⟨s(a,b), hg⟩ : G.edgeSet)
    · subst h; exact r
    · refine SimpleGraph.Reachable.trans ?_ r
      apply SimpleGraph.Adj.reachable
      exact lg_adj _ _ a h he (by simp)

theorem lg_conn {V : Type*} {G : SimpleGraph V} (h : G.Connected) (hne : Nonempty G.edgeSet) :
    G.lineGraph.Connected := by
  haveI := hne
  refine ⟨fun e f => ?_⟩
  obtain ⟨e, he⟩ := e
  obtain ⟨f, hf⟩ := f
  induction e using Sym2.ind with | _ x y =>
  induction f using Sym2.ind with | _ a b =>
  obtain ⟨p⟩ := h.preconnected x a
  exact lg_reach p ⟨s(x,y), he⟩ ⟨s(a,b), hf⟩ (by simp) (by simp)

theorem key : ∀ (k : ℕ) (V : Type u) [Finite V] (T : SimpleGraph V), T.IsTree →
    Nat.card V = k + 1 → HasRegularVine k T := by
  intro k
  induction k with
  | zero => intro V _ T hT _; exact trivial
  | succ k ih =>
    intro V _ T hT hc
    have hcard : Nat.card T.edgeSet + 1 = Nat.card V := by
      haveI := Fintype.ofFinite V
      classical
      have := hT.card_edgeFinset
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← this]
      simp [SimpleGraph.edgeFinset]
    cases k with
    | zero => exact hT
    | succ k =>
      have hpos : Nonempty T.edgeSet := by
        have : 0 < Nat.card T.edgeSet := by omega
        exact (Nat.card_pos_iff.mp this).1
      obtain ⟨U, hU, hUt⟩ := (lg_conn hT.1 hpos).exists_isTree_le
      refine ⟨hT, U, hU, ih _ U hUt ?_⟩
      omega

end OMA.S_mo_82121.Sol

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T hT
  apply OMA.S_mo_82121.Sol.key
  · exact hT
  · cases n with
    | zero => exact absurd hT.1.nonempty (by rw [not_nonempty_iff]; exact inferInstance)
    | succ n => simp
