import OMAStatements.S_mo_448115
import Mathlib

namespace OMA.P_mo_448115

open OMA.S_mo_448115

open Classical in
/-- The partner map of the double subdivision built from a partner map of `G`. -/
noncomputable def fwd {V : Type} (G : SimpleGraph V) (m : V → V) (hm : ∀ u, G.Adj u (m u)) :
    V ⊕ G.Dart → V ⊕ G.Dart
  | Sum.inl u => Sum.inr ⟨(u, m u), hm u⟩
  | Sum.inr d => if m d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

theorem fwd_inl {V : Type} (G : SimpleGraph V) (m : V → V) (hm : ∀ u, G.Adj u (m u)) (u : V) :
    fwd G m hm (Sum.inl u) = Sum.inr ⟨(u, m u), hm u⟩ := rfl

theorem fwd_inr_pos {V : Type} (G : SimpleGraph V) (m : V → V) (hm : ∀ u, G.Adj u (m u))
    (d : G.Dart) (h : m d.fst = d.snd) : fwd G m hm (Sum.inr d) = Sum.inl d.fst := by
  simp only [fwd]
  exact if_pos h

theorem fwd_inr_neg {V : Type} (G : SimpleGraph V) (m : V → V) (hm : ∀ u, G.Adj u (m u))
    (d : G.Dart) (h : ¬ m d.fst = d.snd) : fwd G m hm (Sum.inr d) = Sum.inr d.symm := by
  simp only [fwd]
  exact if_neg h

theorem adj_inl_inr {V : Type} (G : SimpleGraph V) (u : V) (d : G.Dart) :
    (doubleSubdivision G).Adj (Sum.inl u) (Sum.inr d) ↔ d.fst = u := Iff.rfl

theorem adj_inr_inl {V : Type} (G : SimpleGraph V) (d : G.Dart) (u : V) :
    (doubleSubdivision G).Adj (Sum.inr d) (Sum.inl u) ↔ d.fst = u := Iff.rfl

theorem adj_inr_inr {V : Type} (G : SimpleGraph V) (d e : G.Dart) :
    (doubleSubdivision G).Adj (Sum.inr d) (Sum.inr e) ↔ e = d.symm := Iff.rfl

theorem adj_inl_inl {V : Type} (G : SimpleGraph V) (u v : V) :
    ¬ (doubleSubdivision G).Adj (Sum.inl u) (Sum.inl v) := fun h => h

theorem fwd_pm {V : Type} (G : SimpleGraph V) (m : V → V)
    (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) :
    ∀ w, (doubleSubdivision G).Adj w (fwd G m (fun u => (hm u).1) w) ∧
      fwd G m (fun u => (hm u).1) (fwd G m (fun u => (hm u).1) w) = w := by
  rintro (u | d)
  · refine ⟨?_, ?_⟩
    · rw [fwd_inl]
      exact (adj_inl_inr G _ _).2 rfl
    · rw [fwd_inl]
      exact fwd_inr_pos G m _ _ rfl
  · by_cases h : m d.fst = d.snd
    · rw [fwd_inr_pos G m _ d h]
      refine ⟨(adj_inr_inl G _ _).2 rfl, ?_⟩
      rw [fwd_inl]
      exact congrArg Sum.inr (SimpleGraph.Dart.ext _ _ (Prod.ext rfl h))
    · rw [fwd_inr_neg G m _ d h]
      refine ⟨(adj_inr_inr G _ _).2 rfl, ?_⟩
      have h2 : ¬ m d.symm.fst = d.symm.snd := by
        intro h3
        have h4 : m d.snd = d.fst := h3
        have h5 := (hm d.snd).2
        rw [h4] at h5
        exact h h5
      rw [fwd_inr_neg G m _ d.symm h2, SimpleGraph.Dart.symm_symm]

/-- The map from perfect matchings of `G` to perfect matchings of the double subdivision. -/
noncomputable def F {V : Type} (G : SimpleGraph V) (m : PerfectMatchings G) :
    PerfectMatchings (doubleSubdivision G) :=
  (⟨fwd G m.1 (fun u => (m.2 u).1), fwd_pm G m.1 m.2⟩ :
    {f : V ⊕ G.Dart → V ⊕ G.Dart // ∀ w, (doubleSubdivision G).Adj w (f w) ∧ f (f w) = w})

theorem F_apply {V : Type} (G : SimpleGraph V) (m : PerfectMatchings G) (w : V ⊕ G.Dart) :
    (F G m).1 w = fwd G m.1 (fun u => (m.2 u).1) w := rfl

theorem F_inj {V : Type} (G : SimpleGraph V) : Function.Injective (F G) := by
  intro m m' h
  apply Subtype.ext
  funext u
  have h1 : (F G m).1 (Sum.inl u) = (F G m').1 (Sum.inl u) := by rw [h]
  have h2 : (Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩ : V ⊕ G.Dart) =
      Sum.inr ⟨(u, m'.1 u), (m'.2 u).1⟩ := h1
  have h3 := Sum.inr.inj h2
  exact congrArg (fun d : G.Dart => d.snd) h3

theorem F_surj {V : Type} (G : SimpleGraph V) : Function.Surjective (F G) := by
  intro M
  have hM : ∀ w, (doubleSubdivision G).Adj w (M.1 w) ∧ M.1 (M.1 w) = w := M.2
  have h1 : ∀ u : V, ∃ d : G.Dart, M.1 (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
    intro u
    have ha := (hM (Sum.inl u)).1
    cases hc : M.1 (Sum.inl u) with
    | inl v =>
      rw [hc] at ha
      exact absurd ha (adj_inl_inl G u v)
    | inr d =>
      rw [hc] at ha
      exact ⟨d, rfl, (adj_inl_inr G u d).1 ha⟩
  choose D hD using h1
  have h2 : ∀ d : G.Dart,
      M.1 (Sum.inr d) = Sum.inl d.fst ∨ M.1 (Sum.inr d) = Sum.inr d.symm := by
    intro d
    have ha := (hM (Sum.inr d)).1
    cases hc : M.1 (Sum.inr d) with
    | inl u =>
      rw [hc] at ha
      left
      rw [(adj_inr_inl G d u).1 ha]
    | inr e =>
      rw [hc] at ha
      right
      rw [(adj_inr_inr G d e).1 ha]
  have h3 : ∀ u : V, M.1 (Sum.inr (D u)) = Sum.inl u := by
    intro u
    have h := (hM (Sum.inl u)).2
    rw [(hD u).1] at h
    exact h
  have hadj : ∀ u, G.Adj u (D u).snd := by
    intro u
    have h := (D u).adj
    rw [(hD u).2] at h
    exact h
  have hinv : ∀ u, (D (D u).snd).snd = u := by
    intro u
    rcases h2 (D u).symm with h | h
    · have h' : M.1 (Sum.inr (D u).symm) = Sum.inl (D u).snd := h
      have h5 := (hM (Sum.inr (D u).symm)).2
      rw [h', (hD (D u).snd).1] at h5
      have h6 : D (D u).snd = (D u).symm := Sum.inr.inj h5
      rw [h6]
      exact (hD u).2
    · have h5 := (hM (Sum.inr (D u).symm)).2
      rw [h, SimpleGraph.Dart.symm_symm, h3 u] at h5
      exact absurd h5 Sum.inl_ne_inr
  obtain ⟨m0, hm0⟩ : ∃ m0 : PerfectMatchings G, ∀ u, m0.1 u = (D u).snd :=
    ⟨(⟨fun u => (D u).snd, fun u => ⟨hadj u, hinv u⟩⟩ :
      {m : V → V // ∀ w, G.Adj w (m w) ∧ m (m w) = w}), fun u => rfl⟩
  refine ⟨m0, ?_⟩
  apply Subtype.ext
  funext w
  rcases w with u | d
  · show fwd G m0.1 (fun u => (m0.2 u).1) (Sum.inl u) = M.1 (Sum.inl u)
    rw [fwd_inl, (hD u).1]
    exact congrArg Sum.inr (SimpleGraph.Dart.ext _ _ (Prod.ext (hD u).2.symm (hm0 u)))
  · show fwd G m0.1 (fun u => (m0.2 u).1) (Sum.inr d) = M.1 (Sum.inr d)
    rcases h2 d with h | h
    · have h5 := (hM (Sum.inr d)).2
      rw [h, (hD d.fst).1] at h5
      have h6 : D d.fst = d := Sum.inr.inj h5
      have h7 : m0.1 d.fst = d.snd := by rw [hm0, h6]
      rw [h]
      exact fwd_inr_pos G _ _ d h7
    · have hne : ¬ m0.1 d.fst = d.snd := by
        intro h7
        rw [hm0] at h7
        have h6 : D d.fst = d := SimpleGraph.Dart.ext _ _ (Prod.ext (hD d.fst).2 h7)
        have h8 := h3 d.fst
        rw [h6, h] at h8
        exact absurd h8 Sum.inr_ne_inl
      rw [h]
      exact fwd_inr_neg G _ _ d hne

end OMA.P_mo_448115

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  exact (Nat.card_eq_of_bijective (OMA.P_mo_448115.F G)
    ⟨OMA.P_mo_448115.F_inj G, OMA.P_mo_448115.F_surj G⟩).symm
