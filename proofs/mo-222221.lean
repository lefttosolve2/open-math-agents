import OMAStatements.S_mo_222221
import Mathlib

/-!
Multiplicativity together with unramifiedness of the two vertical extensions gives
`eTop x = eBot (rRight x)`; the existential equivalence follows from the surjectivity of
`rRight` and the commuting square.  The Galois statements are obtained by transporting a
place of the top-right field along an element of the group moving one place of the fibre
to another.  The explicit example is a finite check, and the tower statement is the same
transport argument after two inductions showing that the iterated projections commute with
restriction and with the group action.
-/

open OMA.S_mo_222221 in
theorem OMA.solution : type_of% @OMA.S_mo_222221.main := by
  have e1 : ∀ (S : ConstExtStep) (x : S.PlaceTopUp), S.eTop x = S.eBot (S.rRight x) := by
    intro S x
    have h := S.mult x
    rw [S.unramLeft, S.unramRight, one_mul, mul_one] at h
    exact h
  have p1 : ∀ (S : ConstExtStep) (P : S.PlaceBot),
      RamifiesBot S P ↔ ∃ P', S.rLeft P' = P ∧ RamifiesTop S P' := by
    intro S P
    unfold RamifiesBot RamifiesTop
    constructor
    · rintro ⟨P1, hP1, he⟩
      obtain ⟨x, hx⟩ := S.surjRight P1
      refine ⟨S.rTop x, ?_, x, rfl, ?_⟩
      · rw [← S.comm, hx, hP1]
      · rw [e1, hx]
        exact he
    · rintro ⟨P', hP', x, hx, he⟩
      refine ⟨S.rRight x, ?_, ?_⟩
      · rw [S.comm, hx, hP']
      · rw [← e1]
        exact he
  have p2 : ∀ (S : ConstExtStep) (G : GaloisStepAction S) (P' Q' : S.PlaceTop),
      S.rLeft P' = S.rLeft Q' → ∀ e : Nat,
        (∃ x, S.rTop x = P' ∧ S.eTop x = e) → (∃ y, S.rTop y = Q' ∧ S.eTop y = e) := by
    rintro S G P' Q' h e ⟨x, hx, he⟩
    obtain ⟨σ, hσ⟩ := G.trans_fiber P' Q' h
    exact ⟨G.actTopUp σ x, by rw [G.equiv_rTop, hx, hσ], by rw [G.pres_eTop, he]⟩
  refine ⟨fun S => ⟨e1 S, p1 S⟩,
    fun S G P' Q' h e => ⟨p2 S G P' Q' h e, p2 S G Q' P' h.symm e⟩, ?_, ?_, ?_⟩
  · intro S G P
    refine ⟨?_, ?_⟩
    · constructor
      · intro hP P' hP'
        obtain ⟨Q', hQ', x, hx, he⟩ := (p1 S P).1 hP
        obtain ⟨y, hy, hey⟩ := p2 S G Q' P' (hQ'.trans hP'.symm) (S.eTop x) ⟨x, hx, rfl⟩
        exact (⟨y, hy, by rw [hey]; exact he⟩ : ∃ z, S.rTop z = P' ∧ 1 < S.eTop z)
      · intro h
        obtain ⟨P', hP'⟩ := S.surjLeft P
        exact (p1 S P).2 ⟨P', hP', h P' hP'⟩
    · intro P1 _ hP1 he1 _ _ Q hQ
      obtain ⟨x, hx⟩ := S.surjRight P1
      obtain ⟨σ, hσ⟩ := G.trans_fiber (S.rTop x) Q (by rw [← S.comm, hx, hP1, hQ])
      refine ⟨G.actTopUp σ x, by rw [G.equiv_rTop, hσ], by rw [G.equiv_rRight, hx], ?_⟩
      rw [G.pres_eTop, e1, hx]
      exact he1
  · refine ⟨(⟨true, rfl, by decide⟩ :
        ∃ b : Bool, nonGaloisStep.rBot b = () ∧ 1 < nonGaloisStep.eBot b),
      (⟨true, rfl, by decide⟩ :
        ∃ b : Bool, nonGaloisStep.rTop b = true ∧ 1 < nonGaloisStep.eTop b), rfl, ?_⟩
    intro h
    obtain ⟨b, hb, h1⟩ := (h : ∃ b : Bool, b = false ∧ 1 < (if b then 2 else 1))
    subst hb
    exact absurd h1 (by decide)
  · intro T P
    have eT : ∀ i (x : T.PlaceTop (i + 1)), T.eTop i x = T.eBot i (T.rLevel (i + 1) x) := by
      intro i x
      have h := T.mult i x
      rw [T.unramLevel, T.unramLevel, one_mul, mul_one] at h
      exact h
    have hproj : ∀ i (x : T.PlaceTop i),
        T.rLevel 0 (projTop T i x) = projBot T i (T.rLevel i x) := by
      intro i
      induction i with
      | zero =>
        intro x
        rfl
      | succ i ih =>
        intro x
        show T.rLevel 0 (projTop T i (T.stepTop i x)) =
          projBot T i (T.stepBot i (T.rLevel (i + 1) x))
        rw [ih, T.commStep]
    have hact : ∀ i (σ : T.Gamma) (x : T.PlaceTop i),
        projTop T i (T.actTop i σ x) = T.actTop 0 σ (projTop T i x) := by
      intro i
      induction i with
      | zero =>
        intro σ x
        rfl
      | succ i ih =>
        intro σ x
        show projTop T i (T.stepTop i (T.actTop (i + 1) σ x)) =
          T.actTop 0 σ (projTop T i (T.stepTop i x))
        rw [T.equiv_stepTop, ih]
    constructor
    · rintro ⟨i, y, hy, he⟩ P' hP'
      obtain ⟨x, hx⟩ := T.surjLevel (i + 1) y
      obtain ⟨σ, hσ⟩ := T.trans_base (projTop T (i + 1) x) P' (by rw [hproj, hx, hy, hP'])
      exact (⟨i, T.actTop (i + 1) σ x, by rw [hact, hσ],
        by rw [T.pres_eTop, eT, hx]; exact he⟩ :
        ∃ (i : Nat) (z : T.PlaceTop (i + 1)), projTop T (i + 1) z = P' ∧ 1 < T.eTop i z)
    · intro h
      obtain ⟨P', hP'⟩ := T.surjLevel 0 P
      obtain ⟨i, x, hx, he⟩ := h P' hP'
      exact (⟨i, T.rLevel (i + 1) x, by rw [← hproj, hx, hP'], by rw [← eT]; exact he⟩ :
        ∃ (i : Nat) (z : T.PlaceBot (i + 1)), projBot T (i + 1) z = P ∧ 1 < T.eBot i z)
