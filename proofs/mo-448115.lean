import OMAStatements.S_mo_448115

namespace OMA.X_mo_448115
open OMA.S_mo_448115 SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem adj_inl (u : V) (x : V ⊕ G.Dart) (h : (doubleSubdivision G).Adj (Sum.inl u) x) :
    ∃ d : G.Dart, x = Sum.inr d ∧ d.fst = u := by
  rcases x with v | d
  · exact absurd h (by simp [doubleSubdivision, SubAdj])
  · exact ⟨d, rfl, h⟩

theorem adj_inr (d : G.Dart) (x : V ⊕ G.Dart) (h : (doubleSubdivision G).Adj (Sum.inr d) x) :
    x = Sum.inl d.fst ∨ x = Sum.inr d.symm := by
  rcases x with v | e
  · left; have : d.fst = v := h; rw [this]
  · right; have : e = d.symm := h; rw [this]

theorem symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl
theorem symm_snd (d : G.Dart) : d.symm.snd = d.fst := rfl

def fwd (M : PerfectMatchings (doubleSubdivision G)) (u : V) : V :=
  Sum.elim (fun _ => u) (fun d : G.Dart => d.snd) (M.1 (Sum.inl u))

theorem fwd_spec (M : PerfectMatchings (doubleSubdivision G)) (u : V) :
    ∃ d : G.Dart, M.1 (Sum.inl u) = Sum.inr d ∧ d.fst = u ∧ fwd M u = d.snd := by
  obtain ⟨d, hd, hf⟩ := adj_inl u _ (M.2 (Sum.inl u)).1
  exact ⟨d, hd, hf, by simp [fwd, hd]⟩

theorem fwd_valid (M : PerfectMatchings (doubleSubdivision G)) :
    ∀ u, G.Adj u (fwd M u) ∧ fwd M (fwd M u) = u := by
  intro u
  obtain ⟨d, hd, hf, hs⟩ := fwd_spec M u
  refine ⟨?_, ?_⟩
  · rw [hs, ← hf]; exact d.adj
  · have hMd : M.1 (Sum.inr d) = Sum.inl u := by
      have := (M.2 (Sum.inl u)).2
      rw [hd] at this; exact this
    rcases adj_inr d.symm _ (M.2 (Sum.inr d.symm)).1 with h1 | h1
    · have hv : M.1 (Sum.inl d.snd) = Sum.inr d.symm := by
        have := (M.2 (Sum.inr d.symm)).2
        rw [h1, symm_fst] at this; exact this
      obtain ⟨e, he, _, hs'⟩ := fwd_spec M d.snd
      rw [hv] at he
      have hed : e = d.symm := (Sum.inr_injective he).symm
      rw [hs, hs', hed, symm_snd, hf]
    · exfalso
      have h2 := (M.2 (Sum.inr d.symm)).2
      rw [h1, SimpleGraph.Dart.symm_symm, hMd] at h2
      exact Sum.inl_ne_inr h2

noncomputable def bwdMap (m : PerfectMatchings G) : V ⊕ G.Dart → V ⊕ G.Dart := by
  classical
  exact fun w => match w with
    | Sum.inl u => Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩
    | Sum.inr d => if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

theorem bwd_inl (m : PerfectMatchings G) (u : V) :
    bwdMap m (Sum.inl u) = Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩ := rfl

theorem bwd_inr_pos (m : PerfectMatchings G) (d : G.Dart) (h : m.1 d.fst = d.snd) :
    bwdMap m (Sum.inr d) = Sum.inl d.fst := by
  simp [bwdMap, h]

theorem bwd_inr_neg (m : PerfectMatchings G) (d : G.Dart) (h : ¬ m.1 d.fst = d.snd) :
    bwdMap m (Sum.inr d) = Sum.inr d.symm := by
  simp [bwdMap, h]

theorem bwd_valid (m : PerfectMatchings G) :
    ∀ w, (doubleSubdivision G).Adj w (bwdMap m w) ∧ bwdMap m (bwdMap m w) = w := by
  intro w
  rcases w with u | d
  · refine ⟨rfl, ?_⟩
    rw [bwd_inl, bwd_inr_pos m _ rfl]
  · by_cases h : m.1 d.fst = d.snd
    · rw [bwd_inr_pos m d h]
      refine ⟨rfl, ?_⟩
      rw [bwd_inl]
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl h
    · rw [bwd_inr_neg m d h]
      refine ⟨rfl, ?_⟩
      have h' : ¬ m.1 d.symm.fst = d.symm.snd := by
        rw [symm_fst, symm_snd]
        intro h2; apply h
        rw [← h2, (m.2 d.snd).2]
      rw [bwd_inr_neg m _ h', SimpleGraph.Dart.symm_symm]

def fwdPM (M : PerfectMatchings (doubleSubdivision G)) : PerfectMatchings G := ⟨fwd M, fwd_valid M⟩
noncomputable def bwdPM (m : PerfectMatchings G) : PerfectMatchings (doubleSubdivision G) :=
  ⟨bwdMap m, bwd_valid m⟩
theorem fwdPM_val (M : PerfectMatchings (doubleSubdivision G)) (u : V) : (fwdPM M).1 u = fwd M u := rfl

noncomputable def eqv : PerfectMatchings (doubleSubdivision G) ≃ PerfectMatchings G where
  toFun M := fwdPM M
  invFun m := bwdPM m
  left_inv M := by
    apply Subtype.ext
    funext w
    rcases w with u | d
    · show bwdMap (fwdPM M) (Sum.inl u) = M.1 (Sum.inl u)
      obtain ⟨d, hd, hf, hs⟩ := fwd_spec M u
      rw [bwd_inl, hd]
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext hf.symm hs
    · show bwdMap (fwdPM M) (Sum.inr d) = M.1 (Sum.inr d)
      by_cases h : fwd M d.fst = d.snd
      · rw [bwd_inr_pos (fwdPM M) d h]
        obtain ⟨e, he, hf, hs⟩ := fwd_spec M d.fst
        have hed : e = d := by
          apply SimpleGraph.Dart.ext; exact Prod.ext hf (by rw [← hs, h])
        rw [hed] at he
        have := (M.2 (Sum.inl d.fst)).2
        rw [he] at this; exact this.symm
      · rw [bwd_inr_neg (fwdPM M) d h]
        rcases adj_inr d _ (M.2 (Sum.inr d)).1 with h1 | h1
        · exfalso; apply h
          have h2 := (M.2 (Sum.inr d)).2
          rw [h1] at h2
          obtain ⟨e, he, _, hs⟩ := fwd_spec M d.fst
          rw [h2] at he
          rw [hs, ← Sum.inr_injective he]
        · exact h1.symm
  right_inv m := by
    apply Subtype.ext
    funext u
    show fwd (bwdPM m) u = m.1 u
    simp [fwd, bwdPM, bwd_inl]

theorem X_main : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nat.card (PerfectMatchings (doubleSubdivision G)) = Nat.card (PerfectMatchings G) :=
  fun _ _ _ => Nat.card_congr eqv

end OMA.X_mo_448115

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := OMA.X_mo_448115.X_main
