import OMAStatements.S_mo_265995

namespace OMA.P_mo_265995

open OMA.S_mo_265995

private theorem add_zero (H : HyperellipticG2) (a : H.Pic) :
    H.add a H.zero = a := by
  rw [H.add_comm, H.zero_add]

private theorem neg_add (H : HyperellipticG2) (a : H.Pic) :
    H.add (H.neg a) a = H.zero := by
  rw [H.add_comm, H.add_neg]

private theorem add_right_cancel (H : HyperellipticG2) {a b c : H.Pic}
    (h : H.add a c = H.add b c) : a = b := by
  have h1 : H.add (H.add a c) (H.neg c) = H.add (H.add b c) (H.neg c) :=
    congrArg (fun x => H.add x (H.neg c)) h
  rw [H.add_assoc, H.add_assoc, H.add_neg, add_zero, add_zero] at h1
  exact h1

private theorem add_left_cancel (H : HyperellipticG2) {a b c : H.Pic}
    (h : H.add c a = H.add c b) : a = b := by
  rw [H.add_comm c a, H.add_comm c b] at h
  exact add_right_cancel H h

private theorem neg_eq_of_add_eq_zero (H : HyperellipticG2) {a b : H.Pic}
    (h : H.add a b = H.zero) : H.neg a = b := by
  apply add_left_cancel H (c := a)
  rw [H.add_neg, h]

private theorem neg_neg (H : HyperellipticG2) (a : H.Pic) :
    H.neg (H.neg a) = a :=
  neg_eq_of_add_eq_zero H (neg_add H a)

private theorem add_four_swap (H : HyperellipticG2) (a b c d : H.Pic) :
    H.add (H.add a b) (H.add c d) = H.add (H.add a c) (H.add b d) := by
  rw [H.add_assoc, ← H.add_assoc b c d, H.add_comm b c, H.add_assoc c b d, ← H.add_assoc]

private theorem neg_add_distrib (H : HyperellipticG2) (a b : H.Pic) :
    H.neg (H.add a b) = H.add (H.neg a) (H.neg b) := by
  apply neg_eq_of_add_eq_zero H
  rw [add_four_swap, H.add_neg, H.add_neg, H.zero_add]

private theorem deg_iota (H : HyperellipticG2) (P : H.Pt) :
    H.deg (iota H P) = 0 := by
  unfold iota
  rw [H.deg_add, H.deg_neg, H.deg_cls, H.deg_cls]
  ring

private theorem iota_infty (H : HyperellipticG2) :
    iota H H.infty = H.zero := by
  unfold iota
  exact H.add_neg (H.cls H.infty)

private theorem iota_inj (H : HyperellipticG2) {P₁ P₂ : H.Pt}
    (h : iota H P₁ = iota H P₂) : P₁ = P₂ := by
  unfold iota at h
  exact H.cls_inj P₁ P₂ (add_right_cancel H h)

private theorem deg2Shift_eq (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    deg2Shift H Q₁ Q₂ =
      H.add (H.add (H.cls Q₁) (H.cls Q₂)) (H.neg (canonicalClass H)) := by
  unfold deg2Shift iota canonicalClass
  rw [add_four_swap, ← neg_add_distrib]

private theorem neg_iota (H : HyperellipticG2) (P : H.Pt) :
    H.neg (iota H P) = iota H (H.τ P) := by
  apply neg_eq_of_add_eq_zero H
  change deg2Shift H P (H.τ P) = H.zero
  rw [deg2Shift_eq, H.hyper_rel P]
  exact H.add_neg (canonicalClass H)

private theorem deg2Shift_eq_iff (H : HyperellipticG2) (P₁ P₂ Q₁ Q₂ : H.Pt) :
    deg2Shift H P₁ P₂ = deg2Shift H Q₁ Q₂ ↔
      H.add (H.cls P₁) (H.cls P₂) = H.add (H.cls Q₁) (H.cls Q₂) := by
  constructor
  · intro h
    rw [deg2Shift_eq, deg2Shift_eq] at h
    exact add_right_cancel H h
  · intro h
    rw [deg2Shift_eq, deg2Shift_eq, h]

private theorem iota_eq_add_deg2Shift_iff (H : HyperellipticG2) (P R Q₁ Q₂ : H.Pt) :
    iota H P = H.add (iota H R) (deg2Shift H Q₁ Q₂) ↔
      H.add (H.cls P) (H.cls (H.τ R)) = H.add (H.cls Q₁) (H.cls Q₂) := by
  rw [← deg2Shift_eq_iff]
  unfold deg2Shift
  constructor
  · intro h
    have h1 : H.add (iota H P) (H.neg (iota H R)) =
        H.add (H.add (iota H R) (H.add (iota H Q₁) (iota H Q₂))) (H.neg (iota H R)) :=
      congrArg (fun x => H.add x (H.neg (iota H R))) h
    rw [H.add_comm (iota H R), H.add_assoc, H.add_neg, add_zero, neg_iota] at h1
    exact h1
  · intro h
    have h1 : H.add (H.add (iota H P) (iota H (H.τ R))) (iota H R) =
        H.add (H.add (iota H Q₁) (iota H Q₂)) (iota H R) :=
      congrArg (fun x => H.add x (iota H R)) h
    rw [H.add_assoc, ← neg_iota, neg_add, add_zero, H.add_comm _ (iota H R)] at h1
    exact h1

private theorem mem_translate_deg2Shift_iff (H : HyperellipticG2) {Q₁ Q₂ : H.Pt}
    (hQ : Q₁ ≠ H.τ Q₂) (P : H.Pt) :
    InTranslateTheta H (deg2Shift H Q₁ Q₂) (iota H P) ↔ P = Q₁ ∨ P = Q₂ := by
  constructor
  · rintro ⟨R, hR⟩
    rw [iota_eq_add_deg2Shift_iff] at hR
    rcases H.deg2_unique P (H.τ R) Q₁ Q₂ hQ hR with ⟨hP, _⟩ | ⟨hP, _⟩
    · exact Or.inl hP
    · exact Or.inr hP
  · rintro (rfl | rfl)
    · refine ⟨H.τ Q₂, ?_⟩
      rw [iota_eq_add_deg2Shift_iff, H.τ_invol]
    · refine ⟨H.τ Q₁, ?_⟩
      rw [iota_eq_add_deg2Shift_iff, H.τ_invol, H.add_comm]

private theorem deg2Shift_ne_zero (H : HyperellipticG2) {Q₁ Q₂ : H.Pt}
    (hQ : Q₁ ≠ H.τ Q₂) : deg2Shift H Q₁ Q₂ ≠ H.zero := by
  intro h
  rw [deg2Shift_eq] at h
  have h1 : H.add (H.add (H.add (H.cls Q₁) (H.cls Q₂)) (H.neg (canonicalClass H)))
      (canonicalClass H) = H.add H.zero (canonicalClass H) :=
    congrArg (fun x => H.add x (canonicalClass H)) h
  rw [H.add_assoc, neg_add, add_zero, H.zero_add] at h1
  have h2 : H.add (H.cls Q₁) (H.cls Q₂) = H.add (H.cls (H.τ Q₂)) (H.cls Q₂) := by
    rw [h1]
    unfold canonicalClass
    rw [← H.hyper_rel Q₂, H.add_comm]
  exact hQ (H.cls_inj Q₁ (H.τ Q₂) (add_right_cancel H h2))

private theorem pullTranslate_sum (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) =
      H.add (canonicalClass H) (canonicalClass H) := by
  unfold pullTranslateClass canonicalClass
  rw [add_four_swap, H.hyper_rel Q₁, H.hyper_rel Q₂]

private theorem part1_proof : Part1 := by
  intro H
  refine ⟨deg_iota H, iota_infty H, fun _ _ h => iota_inj H h, neg_iota H, ?_⟩
  intro x
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨H.τ R, neg_iota H R⟩
  · rintro ⟨R, hR⟩
    refine ⟨H.τ R, ?_⟩
    calc
      x = H.neg (H.neg x) := (neg_neg H x).symm
      _ = H.neg (iota H R) := congrArg H.neg hR
      _ = iota H (H.τ R) := neg_iota H R

private theorem part2_proof : Part2 := by
  intro H Q₁ Q₂ hQ
  have hdeg : H.deg (deg2Shift H Q₁ Q₂) = 0 := by
    unfold deg2Shift
    rw [H.deg_add, deg_iota, deg_iota]
    rfl
  have hneg : H.neg (deg2Shift H Q₁ Q₂) = deg2Shift H (H.τ Q₁) (H.τ Q₂) := by
    unfold deg2Shift
    rw [neg_add_distrib, neg_iota, neg_iota]
  have hτQ : H.τ Q₁ ≠ H.τ (H.τ Q₂) := by
    intro h
    rw [H.τ_invol] at h
    apply hQ
    calc
      Q₁ = H.τ (H.τ Q₁) := (H.τ_invol Q₁).symm
      _ = H.τ Q₂ := congrArg H.τ h
  refine ⟨hdeg, deg2Shift_ne_zero H hQ, hneg, mem_translate_deg2Shift_iff H hQ, ?_, ?_⟩
  · intro P
    rw [hneg]
    exact mem_translate_deg2Shift_iff H hτQ P
  · intro Q hQinf
    have hQτinf : Q ≠ H.τ H.infty := by
      rw [H.τ_infty]
      exact hQinf
    have hshift : deg2Shift H Q H.infty = iota H Q := by
      unfold deg2Shift
      rw [iota_infty, add_zero]
    have hτQτinf : H.τ Q ≠ H.τ H.infty := by
      rw [H.τ_infty]
      intro h
      apply hQinf
      calc
        Q = H.τ (H.τ Q) := (H.τ_invol Q).symm
        _ = H.τ H.infty := congrArg H.τ h
        _ = H.infty := H.τ_infty
    have hshift_neg : deg2Shift H (H.τ Q) H.infty = H.neg (iota H Q) := by
      unfold deg2Shift
      rw [iota_infty, add_zero, neg_iota]
    constructor
    · intro P
      rw [← hshift]
      exact mem_translate_deg2Shift_iff H hQτinf P
    · intro P
      rw [← hshift_neg]
      exact mem_translate_deg2Shift_iff H hτQτinf P

private theorem part3_proof : Part3 := by
  intro H Q₁ Q₂
  have hdeg1 : H.deg (pullTranslateClass H Q₁ Q₂) = 2 := by
    unfold pullTranslateClass
    rw [H.deg_add, H.deg_cls, H.deg_cls]
    rfl
  have hdeg2 : H.deg (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) = 2 := by
    unfold pullTranslateClass
    rw [H.deg_add, H.deg_cls, H.deg_cls]
    rfl
  have hsum := pullTranslate_sum H Q₁ Q₂
  refine ⟨hdeg1, hdeg2, hsum, ?_⟩
  intro D hD
  have hDD : H.add D D = H.add (canonicalClass H) (canonicalClass H) := hD.trans hsum
  have hdegK : H.deg (canonicalClass H) = 2 := by
    unfold canonicalClass
    rw [H.deg_add, H.deg_cls]
    rfl
  constructor
  · have hdegDD : H.deg (H.add D D) = H.deg (H.add (canonicalClass H) (canonicalClass H)) :=
      congrArg H.deg hDD
    rw [H.deg_add, H.deg_add, hdegK] at hdegDD
    omega
  · rw [add_four_swap, hDD, ← neg_add_distrib]
    exact H.add_neg (H.add (canonicalClass H) (canonicalClass H))

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro kJDotTheta thetaSq h1 h2
    omega
  · intro H
    refine ⟨?_, fun Q₁ Q₂ => (pullTranslate_sum H Q₁ Q₂).symm⟩
    unfold canonicalClass
    rw [H.deg_add, H.deg_cls]
    rfl
  · intro degD ellD ellKsubD h1 h2
    constructor <;> intro h3 <;> omega

end OMA.P_mo_265995

theorem OMA.solution : type_of% @OMA.S_mo_265995.main :=
  ⟨OMA.P_mo_265995.part1_proof,
   OMA.P_mo_265995.part2_proof,
   OMA.P_mo_265995.part3_proof,
   OMA.P_mo_265995.part4_proof⟩
