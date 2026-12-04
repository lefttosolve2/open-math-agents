import OMAStatements.S_mo_448115
import Mathlib

theorem ds_adj_iff {V : Type} (G : SimpleGraph V) (x y : V ⊕ G.Dart) :
    (OMA.S_mo_448115.doubleSubdivision G).Adj x y ↔ OMA.S_mo_448115.SubAdj G x y := Iff.rfl

theorem ds_inl {V : Type} {G : SimpleGraph V} {m : V ⊕ G.Dart → V ⊕ G.Dart}
    (hm : ∀ w, (OMA.S_mo_448115.doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (u : V) :
    ∃ d : G.Dart, m (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
  have h1 := (hm (Sum.inl u)).1
  rw [ds_adj_iff] at h1
  cases hx : m (Sum.inl u) with
  | inl v => rw [hx] at h1; simp [OMA.S_mo_448115.SubAdj] at h1
  | inr d => rw [hx] at h1; exact ⟨d, rfl, by simpa [OMA.S_mo_448115.SubAdj] using h1⟩

theorem ds_inr {V : Type} {G : SimpleGraph V} {m : V ⊕ G.Dart → V ⊕ G.Dart}
    (hm : ∀ w, (OMA.S_mo_448115.doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (d : G.Dart) :
    m (Sum.inr d) = Sum.inl d.fst ∨ m (Sum.inr d) = Sum.inr d.symm := by
  have h1 := (hm (Sum.inr d)).1
  rw [ds_adj_iff] at h1
  cases hx : m (Sum.inr d) with
  | inl v => rw [hx] at h1; left; simp [OMA.S_mo_448115.SubAdj] at h1; rw [h1]
  | inr e => rw [hx] at h1; right; simp [OMA.S_mo_448115.SubAdj] at h1; rw [h1]

theorem ds_partner {V : Type} {G : SimpleGraph V} {m : V ⊕ G.Dart → V ⊕ G.Dart}
    (hm : ∀ w, (OMA.S_mo_448115.doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) {u : V}
    {d : G.Dart} (hd : m (Sum.inl u) = Sum.inr d) : m (Sum.inl d.snd) = Sum.inr d.symm := by
  have h2 : m (Sum.inr d) = Sum.inl u := by rw [← hd]; exact (hm _).2
  rcases ds_inr hm d.symm with h | h
  · have : d.symm.fst = d.snd := by simp
    rw [this] at h
    rw [← h]; exact (hm _).2
  · have h3 : m (Sum.inr d) = Sum.inr d.symm := by
      have := (hm (Sum.inr d.symm)).2
      rw [h] at this
      simpa using this
    rw [h2] at h3
    exact absurd h3 (by simp)

noncomputable def dsFwd {V : Type} (G : SimpleGraph V) (m : V ⊕ G.Dart → V ⊕ G.Dart) (u : V) : V :=
  Sum.elim (fun v => v) (fun d => d.snd) (m (Sum.inl u))

open Classical in
noncomputable def dsBack {V : Type} (G : SimpleGraph V) (M : V → V) (hM : ∀ u, G.Adj u (M u)) :
    V ⊕ G.Dart → V ⊕ G.Dart
  | Sum.inl u => Sum.inr ⟨(u, M u), hM u⟩
  | Sum.inr d => if M d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

theorem dsFwd_eq {V : Type} {G : SimpleGraph V} {m : V ⊕ G.Dart → V ⊕ G.Dart} {u : V}
    {d : G.Dart} (hd : m (Sum.inl u) = Sum.inr d) : dsFwd G m u = d.snd := by
  simp [dsFwd, hd]

theorem dsFwd_ok {V : Type} {G : SimpleGraph V} {m : V ⊕ G.Dart → V ⊕ G.Dart}
    (hm : ∀ w, (OMA.S_mo_448115.doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (u : V) :
    G.Adj u (dsFwd G m u) ∧ dsFwd G m (dsFwd G m u) = u := by
  obtain ⟨d, hd, hdu⟩ := ds_inl hm u
  rw [dsFwd_eq hd]
  refine ⟨by rw [← hdu]; exact d.adj, ?_⟩
  rw [dsFwd_eq (ds_partner hm hd)]
  simpa using hdu

theorem dsBack_ok {V : Type} {G : SimpleGraph V} (M : V → V)
    (hM : ∀ u, G.Adj u (M u) ∧ M (M u) = u) (w : V ⊕ G.Dart) :
    (OMA.S_mo_448115.doubleSubdivision G).Adj w (dsBack G M (fun u => (hM u).1) w) ∧
      dsBack G M (fun u => (hM u).1) (dsBack G M (fun u => (hM u).1) w) = w := by
  rw [ds_adj_iff]
  cases w with
  | inl u =>
    refine ⟨by simp [dsBack, OMA.S_mo_448115.SubAdj], ?_⟩
    simp [dsBack]
  | inr d =>
    by_cases h : M d.fst = d.snd
    · have e : dsBack G M (fun u => (hM u).1) (Sum.inr d) = Sum.inl d.fst := by
        simp [dsBack, h]
      rw [e]
      refine ⟨by simp [OMA.S_mo_448115.SubAdj], ?_⟩
      simp only [dsBack]
      congr 1
      apply SimpleGraph.Dart.ext
      simp [h]
    · have e : dsBack G M (fun u => (hM u).1) (Sum.inr d) = Sum.inr d.symm := by
        simp [dsBack, h]
      rw [e]
      refine ⟨by simp [OMA.S_mo_448115.SubAdj], ?_⟩
      have h' : ¬ M d.snd = d.fst := by
        intro h2; apply h; rw [← h2, (hM _).2]
      simp [dsBack, h']

noncomputable def dsEquiv {V : Type} (G : SimpleGraph V) :
    {m : V ⊕ G.Dart → V ⊕ G.Dart //
      ∀ w, (OMA.S_mo_448115.doubleSubdivision G).Adj w (m w) ∧ m (m w) = w} ≃
    {M : V → V // ∀ u, G.Adj u (M u) ∧ M (M u) = u} where
  toFun m := ⟨dsFwd G m.1, dsFwd_ok m.2⟩
  invFun M := ⟨dsBack G M.1 (fun u => (M.2 u).1), dsBack_ok M.1 M.2⟩
  left_inv m := by
    obtain ⟨m, hm⟩ := m
    apply Subtype.ext
    funext w
    cases w with
    | inl u =>
      obtain ⟨d, hd, hdu⟩ := ds_inl hm u
      subst hdu
      simp only [dsBack]
      rw [hd]
      congr 1
      apply SimpleGraph.Dart.ext
      show (d.toProd.1, dsFwd G m d.toProd.1) = d.toProd
      rw [dsFwd_eq hd]
    | inr d =>
      by_cases h : dsFwd G m d.fst = d.snd
      · simp only [dsBack, h, if_true]
        obtain ⟨d', hd', hdu'⟩ := ds_inl hm d.fst
        rw [dsFwd_eq hd'] at h
        have : d' = d := (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext hdu' h)
        subst this
        rw [← hd']; exact ((hm _).2).symm
      · simp only [dsBack, h, if_false]
        rcases ds_inr hm d with h2 | h2
        · exfalso; apply h
          have : m (Sum.inl d.fst) = Sum.inr d := by rw [← h2]; exact (hm _).2
          rw [dsFwd_eq this]
        · exact h2.symm
  right_inv M := by
    obtain ⟨M, hM⟩ := M
    apply Subtype.ext
    funext u
    simp [dsFwd, dsBack]

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  exact Nat.card_congr (dsEquiv G)
