import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-! On heavy line five the selected medium row has exactly two compatible exterior mates. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

open Finset
open scoped Classical

open private Rows Points HasLayout Valid layout markedMiddle representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

private def rep (i : Fin 14) : Fin 50 := ⟨14 + i.val, by omega⟩

private def anchor (i : Fin 14) : Fin 37 := ([17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 17, 17, 17, 17] : List (Fin 37))[i.val]!
private def firstMate (i : Fin 14) : Fin 37 := ([30, 30, 30, 30, 28, 30, 27, 29, 29, 27, 30, 28, 30, 28] : List (Fin 37))[i.val]!
private def secondMate (i : Fin 14) : Fin 37 := ([31, 31, 31, 31, 29, 31, 31, 32, 32, 31, 31, 29, 31, 29] : List (Fin 37))[i.val]!


private abbrev Model := Rows → Points → Bool

private abbrev Medium (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def exteriorJoin (M : Model) (rows : Equiv.Perm (Fin 6))
    (middle : Equiv.Perm (Fin 37)) (a : Fin 6) (b c : Fin 37) : Prop :=
  ∃ q : Fin 92, M (.inl (rows a)) (.inr q) = true ∧
    Medium M (middle.symm b) (.inr q) = true ∧
    Medium M (middle.symm c) (.inr q) = true

private theorem mate {M : Model} (v : Valid M)
    (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37))
    (hm : ∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true)
    (ht : ∀ b, markedMiddle M b = (representativeRow (rep i) (middle b)).map move.toEmbedding)
    (away : ∀ p ∈ representativeRow (rep i) b, a ∉ layout p) :
    ∃ c, c ≠ b ∧ (∀ p ∈ representativeRow (rep i) c, a ∉ layout p) ∧
      Disjoint (representativeRow (rep i) b) (representativeRow (rep i) c) ∧
      exteriorJoin M rows middle a b c := by
  have mediumAt (d : Fin 37) (p : Fin 19) :
      Medium M (middle.symm d) (.inl (move p)) = true ↔ p ∈ representativeRow (rep i) d := by
    calc
      _ ↔ move p ∈ markedMiddle M (middle.symm d) := by simp [markedMiddle]
      _ ↔ _ := by rw [ht]; simp
  obtain ⟨x, ⟨hxH, hxB⟩, only⟩ :=
    v.2.2.1 (.inl (rows a)) (.inr (.inl (middle.symm b))) (by simp)
  have extpt : ∃ q : Fin 92, x = .inr q := by
    cases x with
    | inr q => exact ⟨q, rfl⟩
    | inl z =>
        let p := move.symm z
        have eq : move p = z := move.apply_symm_apply z
        exact (away p ((mediumAt b p).mp (eq ▸ hxB)) ((hm p a).mpr (eq ▸ hxH))).elim
  obtain ⟨q, rfl⟩ := extpt
  let A := univ.filter fun d : Fin 6 => M (.inl d) (.inr q) = true
  let B := univ.filter fun d : Fin 37 => Medium M d (.inr q) = true
  have hA : 1 ≤ A.card := card_pos.mpr ⟨rows a, mem_filter.mpr ⟨mem_univ _, hxH⟩⟩
  have hb : middle.symm b ∈ B := mem_filter.mpr ⟨mem_univ _, hxB⟩
  have hbpos : 1 ≤ B.card := card_pos.mpr ⟨_, hb⟩
  have balance : B.card + 2 * A.card = 4 := v.2.2.2.2.2.2.2.2 q
  have size : B.card = 2 := by omega
  have other : ∃ d ∈ B, d ≠ middle.symm b := by
    by_contra! h
    have incl : B ⊆ {middle.symm b} := by
      intro d hd
      exact mem_singleton.mpr (h d hd)
    have bound := card_le_card incl
    simp [size] at bound
  obtain ⟨d, hd, hdb⟩ := other
  let c := middle d
  have hc : Medium M (middle.symm c) (.inr q) = true := by
    simpa [c] using (mem_filter.mp hd).2
  have ne : c ≠ b := by
    intro eq
    exact hdb (by simpa [c] using congrArg middle.symm eq)
  refine ⟨c, ne, ?_, ?_, q, hxH, hxB, hc⟩
  · intro p hp ha
    obtain ⟨_, _, u⟩ := v.2.2.1 (.inl (rows a)) (.inr (.inl (middle.symm c))) (by simp)
    have eq := (u _ ⟨(hm p a).mp ha, (mediumAt c p).mpr hp⟩).trans
      (u _ ⟨hxH, hc⟩).symm
    cases eq
  · apply disjoint_left.mpr
    intro p hp hp'
    have linesNe : (Sum.inr (Sum.inl (middle.symm b)) : Rows) ≠
        Sum.inr (Sum.inl (middle.symm c)) := by
      intro eq
      exact ne (middle.symm.injective (Sum.inl.inj (Sum.inr.inj eq))).symm
    obtain ⟨_, _, u⟩ := v.2.2.1 _ _ linesNe
    have eq := (u _ ⟨(mediumAt b p).mpr hp, (mediumAt c p).mpr hp'⟩).trans
      (u _ ⟨hxB, hc⟩).symm
    cases eq

set_option maxHeartbeats 1000000 in
private theorem anchorAway : ∀ (i : Fin 14) (p : Fin 19),
    p ∈ representativeRow (rep i) (anchor i) → (5 : Fin 6) ∉ layout p := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem candidateMates : ∀ (i : Fin 14) (c : Fin 37),
    c ≠ anchor i →
    (∀ p : Fin 19, p ∈ representativeRow (rep i) c → (5 : Fin 6) ∉ layout p) →
    Disjoint (representativeRow (rep i) (anchor i)) (representativeRow (rep i) c) →
    c = firstMate i ∨ c = secondMate i := by
  decide +kernel

def H1 : Prop :=
  ∀ (M : Rows → Points → Bool) (i : Fin 14), HasLayout M →
  ∀ (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37)),
    (∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true) →
    (∀ b, markedMiddle M b = (representativeRow (rep i) (middle b)).map move.toEmbedding) →
    let J (b c : Fin 37) := ∃ q : Fin 92, M (.inl (rows 0)) (.inr q) = true ∧
      M (.inr (.inl (middle.symm b))) (.inr q) = true ∧
      M (.inr (.inl (middle.symm c))) (.inr q) = true
    let d : Fin 37 × Fin 37 × Fin 37 × Fin 37 :=
      if i.val = 1 then (13,20,14,24) else
      if i.val ∈ ([4,5,12,13] : List Nat) then (13,26,24,32) else
      if i.val ∈ ([7,11] : List Nat) then (14,30,22,24) else
      if i.val ∈ ([8,9] : List Nat) then (13,22,20,30) else (14,32,20,26)
    ¬ J d.1 d.2.1 ∨ ¬ J d.2.2.1 d.2.2.2 →
    exteriorJoin M rows middle 5 (anchor i) (firstMate i) → False

def H2 : Prop :=
  ∀ (M : Rows → Points → Bool) (i : Fin 14), HasLayout M →
  ∀ (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37)),
    (∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true) →
    (∀ b, markedMiddle M b = (representativeRow (rep i) (middle b)).map move.toEmbedding) →
    let J (b c : Fin 37) := ∃ q : Fin 92, M (.inl (rows 0)) (.inr q) = true ∧
      M (.inr (.inl (middle.symm b))) (.inr q) = true ∧
      M (.inr (.inl (middle.symm c))) (.inr q) = true
    let d : Fin 37 × Fin 37 × Fin 37 × Fin 37 :=
      if i.val = 1 then (13,20,14,24) else
      if i.val ∈ ([4,5,12,13] : List Nat) then (13,26,24,32) else
      if i.val ∈ ([7,11] : List Nat) then (14,30,22,24) else
      if i.val ∈ ([8,9] : List Nat) then (13,22,20,30) else (14,32,20,26)
    ¬ J d.1 d.2.1 ∨ ¬ J d.2.2.1 d.2.2.2 →
    exteriorJoin M rows middle 5 (anchor i) (secondMate i) → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 M i hLayout move rows middle hm ht J d missing
  obtain ⟨c, ne, away, disj, joint⟩ :=
    mate hLayout.1 move rows middle hm ht (anchorAway i)
  rcases candidateMates i c ne away disj with eq | eq
  · exact h1 M i hLayout move rows middle hm ht missing (eq ▸ joint)
  · exact h2 M i hLayout move rows middle hm ht missing (eq ▸ joint)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
