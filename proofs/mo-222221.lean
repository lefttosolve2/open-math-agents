import OMAStatements.S_mo_222221

open OMA.S_mo_222221

namespace OMA.P_mo_222221

theorem stepIndex (S : ConstExtStep) (A : S.PlaceTopUp) :
    S.eTop A = S.eBot (S.rRight A) := by
  simpa only [S.unramLeft, S.unramRight, Nat.one_mul, Nat.mul_one] using S.mult A

theorem restrictRamification (S : ConstExtStep) (Q : S.PlaceTop)
    (h : RamifiesTop S Q) : RamifiesBot S (S.rLeft Q) := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨S.rRight A, ?_, ?_⟩
  · rw [S.comm, hA]
  · rwa [stepIndex S A] at he

theorem transport (S : ConstExtStep) (G : GaloisStepAction S)
    (A : S.PlaceTopUp) (Q : S.PlaceTop) (h : S.rLeft (S.rTop A) = S.rLeft Q) :
    ∃ B, S.rTop B = Q ∧ S.rRight B = S.rRight A ∧ S.eTop B = S.eTop A := by
  obtain ⟨g, hg⟩ := G.trans_fiber (S.rTop A) Q h
  exact ⟨G.actTopUp g A, (G.equiv_rTop g A).trans hg,
    G.equiv_rRight g A, G.pres_eTop g A⟩

theorem liftAbove (S : ConstExtStep) (G : GaloisStepAction S)
    (B : S.PlaceBotUp) (Q : S.PlaceTop) (h : S.rBot B = S.rLeft Q) :
    ∃ A, S.rTop A = Q ∧ S.rRight A = B ∧ S.eTop A = S.eBot B := by
  obtain ⟨A, hA⟩ := S.surjRight B
  have hf : S.rLeft (S.rTop A) = S.rLeft Q := by
    rw [← S.comm, hA, h]
  obtain ⟨C, hC, hr, he⟩ := transport S G A Q hf
  exact ⟨C, hC, hr.trans hA, he.trans ((stepIndex S A).trans (congrArg S.eBot hA))⟩

theorem projRestrict (T : ConstExtTower) :
    ∀ i (A : T.PlaceTop i), projBot T i (T.rLevel i A) = T.rLevel 0 (projTop T i A)
  | 0, _ => rfl
  | i + 1, A => by
    change projBot T i (T.stepBot i (T.rLevel (i + 1) A)) =
      T.rLevel 0 (projTop T i (T.stepTop i A))
    rw [T.commStep]
    exact projRestrict T i (T.stepTop i A)

theorem projAction (T : ConstExtTower) (g : T.Gamma) :
    ∀ i (A : T.PlaceTop i), projTop T i (T.actTop i g A) = T.actTop 0 g (projTop T i A)
  | 0, _ => rfl
  | i + 1, A => by
    change projTop T i (T.stepTop i (T.actTop (i + 1) g A)) =
      T.actTop 0 g (projTop T i (T.stepTop i A))
    rw [T.equiv_stepTop]
    exact projAction T g i (T.stepTop i A)

theorem towerIndex (T : ConstExtTower) (i : Nat) (A : T.PlaceTop (i + 1)) :
    T.eTop i A = T.eBot i (T.rLevel (i + 1) A) := by
  simpa only [T.unramLevel, Nat.one_mul, Nat.mul_one] using T.mult i A

end OMA.P_mo_222221

open OMA.P_mo_222221

theorem OMA.solution : type_of% @OMA.S_mo_222221.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    refine ⟨stepIndex S, ?_⟩
    intro P
    constructor
    · rintro ⟨B, hB, he⟩
      obtain ⟨A, hA⟩ := S.surjRight B
      refine ⟨S.rTop A, ?_, A, rfl, ?_⟩
      · rw [← S.comm, hA, hB]
      · rwa [stepIndex S A, hA]
    · rintro ⟨Q, hQ, h⟩
      rw [← hQ]
      exact restrictRamification S Q h
  · intro S G P Q h e
    have transfer (U V : S.PlaceTop) (hf : S.rLeft U = S.rLeft V) :
        (∃ A, S.rTop A = U ∧ S.eTop A = e) →
        (∃ A, S.rTop A = V ∧ S.eTop A = e) := by
      rintro ⟨A, hA, he⟩
      obtain ⟨B, hB, _, hi⟩ := transport S G A V (by rwa [hA])
      exact ⟨B, hB, hi.trans he⟩
    exact ⟨transfer P Q h, transfer Q P h.symm⟩
  · intro S G P
    constructor
    · constructor
      · rintro ⟨B, hB, he⟩ Q hQ
        obtain ⟨A, hA, _, hi⟩ := liftAbove S G B Q (hB.trans hQ.symm)
        exact ⟨A, hA, hi.symm ▸ he⟩
      · intro h
        obtain ⟨Q, hQ⟩ := S.surjLeft P
        rw [← hQ]
        exact restrictRamification S Q (h Q hQ)
    · intro B _ hB he _ _ Q hQ
      obtain ⟨A, hA, hr, hi⟩ := liftAbove S G B Q (hB.trans hQ.symm)
      exact ⟨A, hA, hr, hi.symm ▸ he⟩
  · refine ⟨⟨true, rfl, by decide⟩, ⟨true, rfl, by decide⟩, rfl, ?_⟩
    rintro ⟨b, hb, he⟩
    change b = false at hb
    subst b
    exact (by decide : ¬ (1 < 1)) he
  · intro T P
    constructor
    · rintro ⟨i, B, hB, he⟩ Q hQ
      obtain ⟨A, hA⟩ := T.surjLevel (i + 1) B
      have hf : T.rLevel 0 (projTop T (i + 1) A) = T.rLevel 0 Q := by
        rw [← projRestrict, hA, hB, hQ]
      obtain ⟨g, hg⟩ := T.trans_base _ Q hf
      refine ⟨i, T.actTop (i + 1) g A, ?_, ?_⟩
      · rw [projAction, hg]
      · rwa [T.pres_eTop, towerIndex T i A, hA]
    · intro h
      obtain ⟨Q, hQ⟩ := T.surjLevel 0 P
      obtain ⟨i, A, hA, he⟩ := h Q hQ
      refine ⟨i, T.rLevel (i + 1) A, ?_, ?_⟩
      · rw [projRestrict, hA, hQ]
      · rwa [towerIndex T i A] at he
