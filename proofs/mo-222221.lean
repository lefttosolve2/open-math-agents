-- Upstream: statements/mo-222221.lean (declaration OMA.S_mo_222221.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_222221
import Mathlib

open OMA.S_mo_222221

theorem OMA.solution : type_of% @OMA.S_mo_222221.main := by
  have hE : ∀ (S : ConstExtStep) (P'_1 : S.PlaceTopUp), S.eTop P'_1 = S.eBot (S.rRight P'_1) := by
    intro S P'_1
    have h := S.mult P'_1
    rw [S.unramLeft, S.unramRight, one_mul, mul_one] at h
    exact h
  have hR : ∀ (S : ConstExtStep) (P : S.PlaceBot),
      RamifiesBot S P ↔ ∃ P', S.rLeft P' = P ∧ RamifiesTop S P' := by
    intro S P
    constructor
    · rintro ⟨P_1, hP, he⟩
      obtain ⟨P'_1, hr⟩ := S.surjRight P_1
      refine ⟨S.rTop P'_1, ?_, P'_1, rfl, ?_⟩
      · rw [← S.comm, hr, hP]
      · rw [hE, hr]; exact he
    · rintro ⟨P', hP', P'_1, hr, he⟩
      refine ⟨S.rRight P'_1, ?_, ?_⟩
      · rw [S.comm, hr, hP']
      · rw [← hE]; exact he
  have hG : ∀ (S : ConstExtStep) (G : GaloisStepAction S) (P' Q' : S.PlaceTop),
      S.rLeft P' = S.rLeft Q' → ∀ e : Nat,
        (∃ P'_1, S.rTop P'_1 = P' ∧ S.eTop P'_1 = e) →
        (∃ Q'_1, S.rTop Q'_1 = Q' ∧ S.eTop Q'_1 = e) := by
    intro S G P' Q' h e ⟨P'_1, hr, he⟩
    obtain ⟨σ, hσ⟩ := G.trans_fiber P' Q' h
    refine ⟨G.actTopUp σ P'_1, ?_, ?_⟩
    · rw [G.equiv_rTop, hr, hσ]
    · rw [G.pres_eTop, he]
  have hGT : ∀ (S : ConstExtStep) (G : GaloisStepAction S) (P' Q' : S.PlaceTop),
      S.rLeft P' = S.rLeft Q' → RamifiesTop S P' → RamifiesTop S Q' := by
    intro S G P' Q' h ⟨P'_1, hr, he⟩
    obtain ⟨Q'_1, hq, he'⟩ := hG S G P' Q' h (S.eTop P'_1) ⟨P'_1, hr, rfl⟩
    exact ⟨Q'_1, hq, by rw [he']; exact he⟩
  refine ⟨fun S => ⟨hE S, hR S⟩, ?_, ?_, ?_, ?_⟩
  · intro S G P' Q' h e
    exact ⟨hG S G P' Q' h e, hG S G Q' P' h.symm e⟩
  · intro S G P
    refine ⟨⟨fun hP P' hP' => ?_, fun h => ?_⟩, ?_⟩
    · obtain ⟨P'0, h0, hr0⟩ := (hR S P).mp hP
      exact hGT S G P'0 P' (by rw [h0, hP']) hr0
    · obtain ⟨P', hP'⟩ := S.surjLeft P
      exact (hR S P).mpr ⟨P', hP', h P' hP'⟩
    · intro P_1 P_2 h1 he1 _ _ Q hQ
      obtain ⟨P'_1, hr⟩ := S.surjRight P_1
      obtain ⟨σ, hσ⟩ := G.trans_fiber (S.rTop P'_1) Q (by rw [← S.comm, hr, h1, hQ])
      refine ⟨G.actTopUp σ P'_1, ?_, ?_, ?_⟩
      · rw [G.equiv_rTop, hσ]
      · rw [G.equiv_rRight, hr]
      · rw [G.pres_eTop, hE, hr]; exact he1
  · refine ⟨⟨true, rfl, by decide⟩, ⟨true, rfl, by decide⟩, rfl, ?_⟩
    rintro ⟨b, hb, he⟩
    change b = false at hb
    subst hb
    exact absurd he (by decide)
  · intro T P
    have hproj : ∀ i (P' : T.PlaceTop i), projBot T i (T.rLevel i P') = T.rLevel 0 (projTop T i P') := by
      intro i
      induction i with
      | zero => intro P'; rfl
      | succ i ih =>
        intro P'
        simp only [projBot, projTop]
        rw [T.commStep, ih]
    have hact : ∀ i σ (P' : T.PlaceTop i), projTop T i (T.actTop i σ P') = T.actTop 0 σ (projTop T i P') := by
      intro i
      induction i with
      | zero => intro σ P'; rfl
      | succ i ih =>
        intro σ P'
        simp only [projTop]
        rw [T.equiv_stepTop, ih]
    have hEt : ∀ i (P' : T.PlaceTop (i + 1)), T.eTop i P' = T.eBot i (T.rLevel (i + 1) P') := by
      intro i P'
      have h := T.mult i P'
      rw [T.unramLevel, T.unramLevel, one_mul, mul_one] at h
      exact h
    constructor
    · rintro ⟨i, Pn, hp, he⟩ P' hP'
      obtain ⟨Q, hQ⟩ := T.surjLevel (i + 1) Pn
      obtain ⟨σ, hσ⟩ := T.trans_base (projTop T (i + 1) Q) P' (by rw [← hproj, hQ, hp, hP'])
      refine ⟨i, T.actTop (i + 1) σ Q, ?_, ?_⟩
      · rw [hact, hσ]
      · rw [T.pres_eTop, hEt, hQ]; exact he
    · intro h
      obtain ⟨P', hP'⟩ := T.surjLevel 0 P
      obtain ⟨i, Qn, hq, he⟩ := h P' hP'
      refine ⟨i, T.rLevel (i + 1) Qn, ?_, ?_⟩
      · rw [hproj, hq, hP']
      · rw [← hEt]; exact he
