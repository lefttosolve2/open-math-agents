import OMAStatements.S_mo_448115
import Mathlib

-- A perfect matching m of G gives one of G'': u is matched to the dart (u, m u), and on an edge
-- not in m the two darts are matched to each other. Conversely the partner of u in G'' is a
-- dart (u, v), and v is the partner of u in G.

namespace OMA.Proof_mo_448115

open OMA.S_mo_448115 SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem inl_partner (m : PerfectMatchings (doubleSubdivision G)) (u : V) :
    ∃ d : G.Dart, m.1 (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
  have h := (m.2 (Sum.inl u)).1
  rcases hx : m.1 (Sum.inl u) with v | d
  · rw [hx] at h
    exact h.elim
  · rw [hx] at h
    exact ⟨d, rfl, h⟩

theorem inr_partner (m : PerfectMatchings (doubleSubdivision G)) (d : G.Dart) :
    m.1 (Sum.inr d) = Sum.inl d.fst ∨ m.1 (Sum.inr d) = Sum.inr d.symm := by
  have h := (m.2 (Sum.inr d)).1
  rcases hx : m.1 (Sum.inr d) with v | e
  · rw [hx] at h
    left
    change d.fst = v at h
    rw [h]
  · rw [hx] at h
    right
    change e = d.symm at h
    rw [h]

def getSnd : V ⊕ G.Dart → V → V
  | Sum.inl _, u => u
  | Sum.inr d, _ => d.snd

def bwd (m : PerfectMatchings (doubleSubdivision G)) : V → V :=
  fun u => getSnd (m.1 (Sum.inl u)) u

theorem bwd_eq (m : PerfectMatchings (doubleSubdivision G)) (u : V) (d : G.Dart)
    (hd : m.1 (Sum.inl u) = Sum.inr d) : bwd m u = d.snd := by
  simp only [bwd, hd, getSnd]

theorem invol (m : PerfectMatchings (doubleSubdivision G)) {x y : V ⊕ G.Dart}
    (h : m.1 x = y) : m.1 y = x := by
  rw [← h]; exact (m.2 x).2

theorem bwd_valid (m : PerfectMatchings (doubleSubdivision G)) (u : V) :
    G.Adj u (bwd m u) ∧ bwd m (bwd m u) = u := by
  obtain ⟨d, hd, hdu⟩ := inl_partner m u
  rw [bwd_eq m u d hd]
  subst hdu
  refine ⟨d.adj, ?_⟩
  have h1 : m.1 (Sum.inr d) = Sum.inl d.fst := invol m hd
  have h2 : m.1 (Sum.inr d.symm) = Sum.inl d.snd := by
    rcases inr_partner m d.symm with h | h
    · rw [h]; rfl
    · rw [Dart.symm_symm] at h
      have := invol m h
      rw [h1] at this
      exact absurd this (by simp)
  have h3 : m.1 (Sum.inl d.snd) = Sum.inr d.symm := invol m h2
  rw [bwd_eq m d.snd d.symm h3]
  rfl

open Classical in
noncomputable def fwd (m : PerfectMatchings G) : V ⊕ G.Dart → V ⊕ G.Dart
  | Sum.inl u => Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩
  | Sum.inr d => if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

theorem fwd_valid (m : PerfectMatchings G) (w : V ⊕ G.Dart) :
    (doubleSubdivision G).Adj w (fwd m w) ∧ fwd m (fwd m w) = w := by
  rcases w with u | d
  · refine ⟨rfl, ?_⟩
    simp [fwd]
  · by_cases h : m.1 d.fst = d.snd
    · simp only [fwd, if_pos h]
      refine ⟨rfl, ?_⟩
      congr 1
      ext <;> simp [h]
    · simp only [fwd, if_neg h]
      refine ⟨rfl, ?_⟩
      have h' : ¬ m.1 d.snd = d.fst := by
        intro e
        apply h
        rw [← e]
        exact (m.2 d.snd).2
      show fwd m (Sum.inr d.symm) = Sum.inr d
      have h'' : ¬ m.1 d.symm.fst = d.symm.snd := h'
      simp only [fwd, if_neg h'', Dart.symm_symm]

theorem bwd_fwd (m : PerfectMatchings G) : bwd ⟨fwd m, fwd_valid m⟩ = m.1 := by
  funext u
  rfl

theorem fwd_bwd (m : PerfectMatchings (doubleSubdivision G)) :
    fwd ⟨bwd m, bwd_valid m⟩ = m.1 := by
  funext x
  rcases x with u | d
  · obtain ⟨d, hd, hdu⟩ := inl_partner m u
    rw [hd]
    simp only [fwd]
    congr 1
    ext
    · exact hdu.symm
    · exact bwd_eq m u d hd
  · rcases inr_partner m d with h | h
    · have h' := invol m h
      have hb : bwd m d.fst = d.snd := bwd_eq m d.fst d h'
      simp only [fwd, hb, if_pos, h]
    · have hb : ¬ bwd m d.fst = d.snd := by
        obtain ⟨e, he, hef⟩ := inl_partner m d.fst
        rw [bwd_eq m d.fst e he]
        intro hes
        have hed : e = d := by
          ext
          · exact hef
          · exact hes
        rw [hed] at he
        have := invol m he
        rw [h] at this
        exact absurd this (by simp)
      simp only [fwd]
      rw [if_neg hb, h]

noncomputable def equiv : PerfectMatchings (doubleSubdivision G) ≃ PerfectMatchings G where
  toFun m := ⟨bwd m, bwd_valid m⟩
  invFun m := ⟨fwd m, fwd_valid m⟩
  left_inv m := Subtype.ext (fwd_bwd m)
  right_inv m := Subtype.ext (bwd_fwd m)

theorem main_proof : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nat.card (PerfectMatchings (doubleSubdivision G)) = Nat.card (PerfectMatchings G) := by
  intro V _ G
  exact Nat.card_congr equiv

end OMA.Proof_mo_448115

open OMA.Proof_mo_448115 in
theorem OMA.solution : type_of% @OMA.S_mo_448115.main := main_proof
