import OMAStatements.S_mo_265995
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

open OMA.S_mo_265995

namespace OMA.P_mo_265995

abbrev picGroup (H : HyperellipticG2) : AddCommGroup H.Pic :=
  letI : Add H.Pic := ⟨H.add⟩
  letI : Neg H.Pic := ⟨H.neg⟩
  letI : Zero H.Pic := ⟨H.zero⟩
  { AddGroup.ofLeftAxioms H.add_assoc H.zero_add
      (fun a => (H.add_comm _ _).trans (H.add_neg a)) with
    add_comm := H.add_comm }

theorem degreeIota (H : HyperellipticG2) (P : H.Pt) : H.deg (iota H P) = 0 := by
  simp [iota, H.deg_add, H.deg_neg, H.deg_cls]

theorem iotaInfty (H : HyperellipticG2) : iota H H.infty = H.zero :=
  H.add_neg _

theorem pair (H : HyperellipticG2) (P Q : H.Pt) :
    deg2Shift H P Q = H.add (pullTranslateClass H P Q) (H.neg (canonicalClass H)) := by
  letI := picGroup H
  change (H.cls P + -H.cls H.infty) + (H.cls Q + -H.cls H.infty) =
    (H.cls P + H.cls Q) + -(H.cls H.infty + H.cls H.infty)
  abel

theorem symmIota (H : HyperellipticG2) (P : H.Pt) : H.neg (iota H P) = iota H (H.τ P) := by
  letI := picGroup H
  have h : deg2Shift H P (H.τ P) = H.zero := by
    rw [pair, show pullTranslateClass H P (H.τ P) = canonicalClass H from H.hyper_rel P,
      H.add_neg]
  change iota H P + iota H (H.τ P) = 0 at h
  change -iota H P = iota H (H.τ P)
  calc
    -iota H P = -iota H P + (iota H P + iota H (H.τ P)) := by rw [h, add_zero]
    _ = iota H (H.τ P) := by abel

theorem translate (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) (hq : Q₁ ≠ H.τ Q₂)
    (P : H.Pt) : InTranslateTheta H (deg2Shift H Q₁ Q₂) (iota H P) ↔
      P = Q₁ ∨ P = Q₂ := by
  letI := picGroup H
  change (∃ R, iota H P = iota H R + (iota H Q₁ + iota H Q₂)) ↔ _
  constructor
  · rintro ⟨R, he⟩
    have hp : deg2Shift H P (H.τ R) = deg2Shift H Q₁ Q₂ := by
      change iota H P + iota H (H.τ R) = iota H Q₁ + iota H Q₂
      rw [← symmIota, he]
      change (iota H R + (iota H Q₁ + iota H Q₂)) + -iota H R = _
      abel
    rw [pair, pair] at hp
    change pullTranslateClass H P (H.τ R) + -canonicalClass H =
      pullTranslateClass H Q₁ Q₂ + -canonicalClass H at hp
    rcases H.deg2_unique P (H.τ R) Q₁ Q₂ hq (add_right_cancel hp) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (he | he)
    · subst P
      refine ⟨H.τ Q₂, ?_⟩
      rw [← symmIota]
      change iota H Q₁ = -iota H Q₂ + (iota H Q₁ + iota H Q₂)
      abel
    · subst P
      refine ⟨H.τ Q₁, ?_⟩
      rw [← symmIota]
      change iota H Q₂ = -iota H Q₁ + (iota H Q₁ + iota H Q₂)
      abel

theorem singleShift (H : HyperellipticG2) (P : H.Pt) :
    deg2Shift H P H.infty = iota H P := by
  rw [deg2Shift, iotaInfty, H.add_comm, H.zero_add]

theorem classDegree (H : HyperellipticG2) (P Q : H.Pt) :
    H.deg (pullTranslateClass H P Q) = 2 := by
  simp [pullTranslateClass, H.deg_add, H.deg_cls]

theorem classSum (H : HyperellipticG2) (P Q : H.Pt) :
    H.add (pullTranslateClass H P Q) (pullTranslateClass H (H.τ P) (H.τ Q)) =
      H.add (canonicalClass H) (canonicalClass H) := by
  letI := picGroup H
  calc
    _ = H.add (H.add (H.cls P) (H.cls (H.τ P))) (H.add (H.cls Q) (H.cls (H.τ Q))) := by
      change (H.cls P + H.cls Q) + (H.cls (H.τ P) + H.cls (H.τ Q)) =
        (H.cls P + H.cls (H.τ P)) + (H.cls Q + H.cls (H.τ Q))
      abel
    _ = _ := by rw [H.hyper_rel P, H.hyper_rel Q]; rfl

end OMA.P_mo_265995

open OMA.P_mo_265995

theorem OMA.solution : type_of% @OMA.S_mo_265995.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    letI := picGroup H
    refine ⟨degreeIota H, iotaInfty H, ?_, symmIota H, ?_⟩
    · intro P Q he
      change H.cls P + -H.cls H.infty = H.cls Q + -H.cls H.infty at he
      exact H.cls_inj P Q (add_right_cancel he)
    · intro x
      change InTheta H x ↔ InTheta H (-x)
      constructor
      · rintro ⟨P, rfl⟩
        exact ⟨H.τ P, symmIota H P⟩
      · rintro ⟨P, hp⟩
        refine ⟨H.τ P, ?_⟩
        rw [← symmIota]
        exact (neg_neg x).symm.trans (congrArg Neg.neg hp)
  · intro H Q₁ Q₂ hq
    letI := picGroup H
    change H.deg (deg2Shift H Q₁ Q₂) = 0 ∧ _
    have hn : H.neg (deg2Shift H Q₁ Q₂) = deg2Shift H (H.τ Q₁) (H.τ Q₂) := by
      change -(iota H Q₁ + iota H Q₂) = H.add (iota H (H.τ Q₁)) (iota H (H.τ Q₂))
      rw [← symmIota, ← symmIota]
      change -(iota H Q₁ + iota H Q₂) = -iota H Q₁ + -iota H Q₂
      abel
    refine ⟨by simp [deg2Shift, H.deg_add, degreeIota], ?_, hn, translate H Q₁ Q₂ hq, ?_, ?_⟩
    · intro hz
      rw [pair] at hz
      change pullTranslateClass H Q₁ Q₂ + -canonicalClass H = 0 at hz
      have hc : pullTranslateClass H Q₁ Q₂ = canonicalClass H := by
        have hj := H.add_neg (canonicalClass H)
        change canonicalClass H + -canonicalClass H = 0 at hj
        exact add_right_cancel (hz.trans hj.symm)
      rcases H.deg2_unique H.infty H.infty Q₁ Q₂ hq hc.symm with hi | hi
      · exact hq (by rw [← hi.1, ← hi.2, H.τ_infty])
      · exact hq (by rw [← hi.1, ← hi.2, H.τ_infty])
    · rw [hn]
      exact translate H _ _ (fun he => hq (by
        simpa only [H.τ_invol] using congrArg H.τ he))
    · intro Q hQ
      have ht : H.τ Q ≠ H.infty := fun he => hQ (by
        simpa only [H.τ_invol, H.τ_infty] using congrArg H.τ he)
      exact ⟨fun P => singleShift H Q ▸ translate H Q H.infty
        (by simpa only [H.τ_infty] using hQ) P,
        fun P => (symmIota H Q).symm ▸ (singleShift H (H.τ Q) ▸
          translate H (H.τ Q) H.infty (by simpa only [H.τ_infty] using ht) P)⟩
  · intro H P Q
    letI := picGroup H
    refine ⟨classDegree H P Q, classDegree H _ _, classSum H P Q, ?_⟩
    intro D hd
    rw [classSum] at hd
    have hg := congrArg H.deg hd
    rw [H.deg_add, H.deg_add] at hg
    have hc : H.deg (canonicalClass H) = 2 := classDegree H H.infty H.infty
    refine ⟨by omega, ?_⟩
    change D + D = canonicalClass H + canonicalClass H at hd
    change (D + -canonicalClass H) + (D + -canonicalClass H) = 0
    calc
      _ = (D + D) + -(canonicalClass H + canonicalClass H) := by abel
      _ = 0 := by rw [hd, add_neg_cancel]
  · refine ⟨by intros; omega, ?_, by intros; constructor <;> omega⟩
    exact fun H => ⟨classDegree H H.infty H.infty, fun P Q => (classSum H P Q).symm⟩
