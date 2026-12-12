import OMAStatements.S_mo_265995
import Mathlib

/-!
The Picard data of the structure is an abelian group, so a local AddCommGroup
instance is installed and every statement is restated additively.  The hyperelliptic
relation gives cls (tau P) = 2 cls infty - cls P, and the intersection statements
reduce to the uniqueness axiom for non-canonical effective divisors of degree 2.
-/

open OMA.S_mo_265995 in
theorem OMA.solution : type_of% @OMA.S_mo_265995.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    let _ : AddCommGroup H.Pic :=
      { add := H.add, zero := H.zero, neg := H.neg
        add_assoc := H.add_assoc
        zero_add := H.zero_add
        add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a)
        add_comm := H.add_comm
        neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
            nsmul := fun n a => Nat.rec H.zero (fun _ r => H.add r a) n,
            nsmul_zero := fun _ => rfl,
            nsmul_succ := fun _ _ => rfl,
            sub := fun a b => H.add a (H.neg b),
            sub_eq_add_neg := fun _ _ => rfl,
            zsmul := fun z a => Int.rec (fun n => Nat.rec H.zero (fun _ r => H.add r a) n)
              (fun n => H.neg (Nat.rec H.zero (fun _ r => H.add r a) (n + 1))) z,
            zsmul_zero' := fun _ => rfl,
            zsmul_succ' := fun _ _ => rfl,
            zsmul_neg' := fun _ _ => rfl }
    have dadd : ∀ a b : H.Pic, H.deg (a + b) = H.deg a + H.deg b := H.deg_add
    have dneg : ∀ a : H.Pic, H.deg (-a) = -H.deg a := H.deg_neg
    have hyp : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
    have tauEq : ∀ P, H.cls (H.τ P) = H.cls H.infty + H.cls H.infty + -H.cls P := by
      intro P
      rw [← hyp P]
      abel
    have P1a : ∀ P, H.deg (H.cls P + -H.cls H.infty) = 0 := by
      intro P
      have h1 := dadd (H.cls P) (-H.cls H.infty)
      have h2 := dneg (H.cls H.infty)
      have h3 := H.deg_cls P
      have h4 := H.deg_cls H.infty
      linarith
    have P1b : H.cls H.infty + -H.cls H.infty = 0 := add_neg_cancel _
    have P1c : ∀ P₁ P₂, H.cls P₁ + -H.cls H.infty = H.cls P₂ + -H.cls H.infty → P₁ = P₂ :=
      fun P₁ P₂ h => H.cls_inj _ _ (add_right_cancel h)
    have P1d : ∀ P, -(H.cls P + -H.cls H.infty) = H.cls (H.τ P) + -H.cls H.infty := by
      intro P
      rw [tauEq P]
      abel
    have P1e : ∀ x : H.Pic, InTheta H x ↔ InTheta H (H.neg x) := by
      intro x
      constructor
      · rintro ⟨R, hR⟩
        refine ⟨H.τ R, ?_⟩
        have hR' : x = H.cls R + -H.cls H.infty := hR
        have h2 : -x = H.cls (H.τ R) + -H.cls H.infty := by
          rw [hR']
          exact P1d R
        exact h2
      · rintro ⟨R, hR⟩
        refine ⟨H.τ R, ?_⟩
        have hR' : -x = H.cls R + -H.cls H.infty := hR
        have h2 : x = -(H.cls R + -H.cls H.infty) := by
          rw [← hR', neg_neg]
        exact h2.trans (P1d R)
    exact ⟨P1a, P1b, P1c, P1d, P1e⟩
  · intro H Q₁ Q₂ hQ a
    let _ : AddCommGroup H.Pic :=
      { add := H.add, zero := H.zero, neg := H.neg
        add_assoc := H.add_assoc
        zero_add := H.zero_add
        add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a)
        add_comm := H.add_comm
        neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
            nsmul := fun n a => Nat.rec H.zero (fun _ r => H.add r a) n,
            nsmul_zero := fun _ => rfl,
            nsmul_succ := fun _ _ => rfl,
            sub := fun a b => H.add a (H.neg b),
            sub_eq_add_neg := fun _ _ => rfl,
            zsmul := fun z a => Int.rec (fun n => Nat.rec H.zero (fun _ r => H.add r a) n)
              (fun n => H.neg (Nat.rec H.zero (fun _ r => H.add r a) (n + 1))) z,
            zsmul_zero' := fun _ => rfl,
            zsmul_succ' := fun _ _ => rfl,
            zsmul_neg' := fun _ _ => rfl }
    have dadd : ∀ a b : H.Pic, H.deg (a + b) = H.deg a + H.deg b := H.deg_add
    have dneg : ∀ a : H.Pic, H.deg (-a) = -H.deg a := H.deg_neg
    have hyp : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
    have d2u : ∀ P₁ P₂ Q₁ Q₂ : H.Pt, Q₁ ≠ H.τ Q₂ →
        H.cls P₁ + H.cls P₂ = H.cls Q₁ + H.cls Q₂ →
        (P₁ = Q₁ ∧ P₂ = Q₂) ∨ (P₁ = Q₂ ∧ P₂ = Q₁) := H.deg2_unique
    have tauEq : ∀ P, H.cls (H.τ P) = H.cls H.infty + H.cls H.infty + -H.cls P := by
      intro P
      rw [← hyp P]
      abel
    have P1a : ∀ P, H.deg (H.cls P + -H.cls H.infty) = 0 := by
      intro P
      have h1 := dadd (H.cls P) (-H.cls H.infty)
      have h2 := dneg (H.cls H.infty)
      have h3 := H.deg_cls P
      have h4 := H.deg_cls H.infty
      linarith
    have P1d : ∀ P, -(H.cls P + -H.cls H.infty) = H.cls (H.τ P) + -H.cls H.infty := by
      intro P
      rw [tauEq P]
      abel
    have tr : ∀ R₁ R₂ : H.Pt, R₁ ≠ H.τ R₂ → ∀ P : H.Pt,
        (∃ R : H.Pt, H.cls P + -H.cls H.infty = (H.cls R + -H.cls H.infty) +
          ((H.cls R₁ + -H.cls H.infty) + (H.cls R₂ + -H.cls H.infty))) ↔
        P = R₁ ∨ P = R₂ := by
      intro R₁ R₂ hR P
      constructor
      · rintro ⟨R, hRR⟩
        have e : H.cls P = (H.cls P + -H.cls H.infty) + H.cls H.infty := by abel
        have h1 : H.cls P + H.cls (H.τ R) = H.cls R₁ + H.cls R₂ := by
          rw [tauEq R, e, hRR]
          abel
        rcases d2u P (H.τ R) R₁ R₂ hR h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · refine ⟨H.τ R₂, ?_⟩
          rw [h, tauEq R₂]
          abel
        · refine ⟨H.τ R₁, ?_⟩
          rw [h, tauEq R₁]
          abel
    have P2a : H.deg ((H.cls Q₁ + -H.cls H.infty) + (H.cls Q₂ + -H.cls H.infty)) = 0 := by
      have h1 := dadd (H.cls Q₁ + -H.cls H.infty) (H.cls Q₂ + -H.cls H.infty)
      have h2 := P1a Q₁
      have h3 := P1a Q₂
      linarith
    have P2b : (H.cls Q₁ + -H.cls H.infty) + (H.cls Q₂ + -H.cls H.infty) ≠ 0 := by
      intro h
      have h' : H.cls Q₁ + H.cls Q₂ =
          ((H.cls Q₁ + -H.cls H.infty) + (H.cls Q₂ + -H.cls H.infty)) +
            (H.cls H.infty + H.cls H.infty) := by abel
      have h2 : H.cls Q₁ + H.cls Q₂ = H.cls H.infty + H.cls H.infty := by
        rw [h', h, zero_add]
      have h3 : H.cls (H.τ Q₂) + H.cls Q₂ = H.cls Q₁ + H.cls Q₂ := by
        rw [h2, ← hyp Q₂]
        abel
      exact hQ (H.cls_inj _ _ (add_right_cancel h3).symm)
    have P2c : -((H.cls Q₁ + -H.cls H.infty) + (H.cls Q₂ + -H.cls H.infty)) =
        (H.cls (H.τ Q₁) + -H.cls H.infty) + (H.cls (H.τ Q₂) + -H.cls H.infty) := by
      rw [tauEq Q₁, tauEq Q₂]
      abel
    have hQ' : H.τ Q₁ ≠ H.τ (H.τ Q₂) := by
      intro h
      rw [H.τ_invol] at h
      apply hQ
      rw [← h, H.τ_invol]
    have P2e : ∀ P : H.Pt,
        (∃ R : H.Pt, H.cls P + -H.cls H.infty = (H.cls R + -H.cls H.infty) +
          -((H.cls Q₁ + -H.cls H.infty) + (H.cls Q₂ + -H.cls H.infty))) ↔
        P = H.τ Q₁ ∨ P = H.τ Q₂ := by
      intro P
      rw [P2c]
      exact tr (H.τ Q₁) (H.τ Q₂) hQ' P
    have P2f : ∀ Q : H.Pt, Q ≠ H.infty →
        (∀ P : H.Pt, (∃ R : H.Pt, H.cls P + -H.cls H.infty =
            (H.cls R + -H.cls H.infty) + (H.cls Q + -H.cls H.infty)) ↔
          P = Q ∨ P = H.infty) ∧
        (∀ P : H.Pt, (∃ R : H.Pt, H.cls P + -H.cls H.infty =
            (H.cls R + -H.cls H.infty) + -(H.cls Q + -H.cls H.infty)) ↔
          P = H.τ Q ∨ P = H.infty) := by
      intro Q hQi
      have hQ1 : Q ≠ H.τ H.infty := by
        rw [H.τ_infty]
        exact hQi
      have hQ2 : H.τ Q ≠ H.τ H.infty := by
        rw [H.τ_infty]
        intro h
        apply hQi
        have h' := congrArg H.τ h
        rw [H.τ_invol, H.τ_infty] at h'
        exact h'
      have e1 : (H.cls Q + -H.cls H.infty) + (H.cls H.infty + -H.cls H.infty) =
          H.cls Q + -H.cls H.infty := by abel
      have e2 : (H.cls (H.τ Q) + -H.cls H.infty) + (H.cls H.infty + -H.cls H.infty) =
          -(H.cls Q + -H.cls H.infty) := by
        rw [P1d Q]
        abel
      constructor
      · intro P
        have t := tr Q H.infty hQ1 P
        rw [e1] at t
        exact t
      · intro P
        have t := tr (H.τ Q) H.infty hQ2 P
        rw [e2] at t
        exact t
    exact ⟨P2a, P2b, P2c, tr Q₁ Q₂ hQ, P2e, P2f⟩
  · intro H Q₁ Q₂
    let _ : AddCommGroup H.Pic :=
      { add := H.add, zero := H.zero, neg := H.neg
        add_assoc := H.add_assoc
        zero_add := H.zero_add
        add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a)
        add_comm := H.add_comm
        neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
            nsmul := fun n a => Nat.rec H.zero (fun _ r => H.add r a) n,
            nsmul_zero := fun _ => rfl,
            nsmul_succ := fun _ _ => rfl,
            sub := fun a b => H.add a (H.neg b),
            sub_eq_add_neg := fun _ _ => rfl,
            zsmul := fun z a => Int.rec (fun n => Nat.rec H.zero (fun _ r => H.add r a) n)
              (fun n => H.neg (Nat.rec H.zero (fun _ r => H.add r a) (n + 1))) z,
            zsmul_zero' := fun _ => rfl,
            zsmul_succ' := fun _ _ => rfl,
            zsmul_neg' := fun _ _ => rfl }
    have dadd : ∀ a b : H.Pic, H.deg (a + b) = H.deg a + H.deg b := H.deg_add
    have hyp : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
    have tauEq : ∀ P, H.cls (H.τ P) = H.cls H.infty + H.cls H.infty + -H.cls P := by
      intro P
      rw [← hyp P]
      abel
    have P3a : H.deg (H.cls Q₁ + H.cls Q₂) = 2 := by
      have h1 := dadd (H.cls Q₁) (H.cls Q₂)
      have h2 := H.deg_cls Q₁
      have h3 := H.deg_cls Q₂
      linarith
    have P3b : H.deg (H.cls (H.τ Q₁) + H.cls (H.τ Q₂)) = 2 := by
      have h1 := dadd (H.cls (H.τ Q₁)) (H.cls (H.τ Q₂))
      have h2 := H.deg_cls (H.τ Q₁)
      have h3 := H.deg_cls (H.τ Q₂)
      linarith
    have P3c : (H.cls Q₁ + H.cls Q₂) + (H.cls (H.τ Q₁) + H.cls (H.τ Q₂)) =
        (H.cls H.infty + H.cls H.infty) + (H.cls H.infty + H.cls H.infty) := by
      rw [tauEq Q₁, tauEq Q₂]
      abel
    have P3d : ∀ D : H.Pic,
        D + D = (H.cls Q₁ + H.cls Q₂) + (H.cls (H.τ Q₁) + H.cls (H.τ Q₂)) →
        H.deg D = 2 ∧
        (D + -(H.cls H.infty + H.cls H.infty)) + (D + -(H.cls H.infty + H.cls H.infty)) = 0 := by
      intro D hD
      rw [P3c] at hD
      constructor
      · have h1 := dadd D D
        rw [hD] at h1
        have h2 := dadd (H.cls H.infty + H.cls H.infty) (H.cls H.infty + H.cls H.infty)
        have h3 := dadd (H.cls H.infty) (H.cls H.infty)
        have h4 := H.deg_cls H.infty
        linarith
      · have e : (D + -(H.cls H.infty + H.cls H.infty)) +
            (D + -(H.cls H.infty + H.cls H.infty)) =
            (D + D) + -((H.cls H.infty + H.cls H.infty) + (H.cls H.infty + H.cls H.infty)) := by
          abel
        rw [e, hD, add_neg_cancel]
    exact ⟨P3a, P3b, P3c, P3d⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k t h1 h2
      omega
    · intro H
      let _ : AddCommGroup H.Pic :=
        { add := H.add, zero := H.zero, neg := H.neg
          add_assoc := H.add_assoc
          zero_add := H.zero_add
          add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a)
          add_comm := H.add_comm
          neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
            nsmul := fun n a => Nat.rec H.zero (fun _ r => H.add r a) n,
            nsmul_zero := fun _ => rfl,
            nsmul_succ := fun _ _ => rfl,
            sub := fun a b => H.add a (H.neg b),
            sub_eq_add_neg := fun _ _ => rfl,
            zsmul := fun z a => Int.rec (fun n => Nat.rec H.zero (fun _ r => H.add r a) n)
              (fun n => H.neg (Nat.rec H.zero (fun _ r => H.add r a) (n + 1))) z,
            zsmul_zero' := fun _ => rfl,
            zsmul_succ' := fun _ _ => rfl,
            zsmul_neg' := fun _ _ => rfl }
      have dadd : ∀ a b : H.Pic, H.deg (a + b) = H.deg a + H.deg b := H.deg_add
      have hyp : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
      have tauEq : ∀ P, H.cls (H.τ P) = H.cls H.infty + H.cls H.infty + -H.cls P := by
        intro P
        rw [← hyp P]
        abel
      have P4a : H.deg (H.cls H.infty + H.cls H.infty) = 2 := by
        have h1 := dadd (H.cls H.infty) (H.cls H.infty)
        have h2 := H.deg_cls H.infty
        linarith
      have P4b : ∀ Q₁ Q₂ : H.Pt,
          (H.cls H.infty + H.cls H.infty) + (H.cls H.infty + H.cls H.infty) =
          (H.cls Q₁ + H.cls Q₂) + (H.cls (H.τ Q₁) + H.cls (H.τ Q₂)) := by
        intro Q₁ Q₂
        rw [tauEq Q₁, tauEq Q₂]
        abel
      exact ⟨P4a, P4b⟩
    · intro d l k h1 h2
      exact ⟨fun h => by omega, fun h => by omega⟩
