import OMAStatements.S_mo_140065

namespace MO140065Proof

open OMA.S_mo_140065

lemma rightMul_mk (H : Subgroup G) (x g : G) :
    rightMul H g (Quotient.mk (QuotientGroup.rightRel H) x) =
      Quotient.mk (QuotientGroup.rightRel H) (x * g) :=
  rfl

lemma rightMul_one (H : Subgroup G) (c : RightCosets H) :
    rightMul H 1 c = c := by
  refine Quotient.inductionOn c fun x => ?_
  change Quotient.mk (QuotientGroup.rightRel H) (x * 1) = _
  simp

lemma rightMul_mul (H : Subgroup G) (a b : G) (c : RightCosets H) :
    rightMul H (a * b) c = rightMul H b (rightMul H a c) := by
  refine Quotient.inductionOn c fun x => ?_
  change Quotient.mk (QuotientGroup.rightRel H) (x * (a * b)) =
    Quotient.mk (QuotientGroup.rightRel H) ((x * a) * b)
  rw [mul_assoc]

lemma smul_rightMul_all (H : Subgroup G) (K : Type) [Group K] [MulAction K (RightCosets H)]
    (hcomm : ∀ g ∈ ({g₁, g₁⁻¹, g₂, g₂⁻¹} : Set G), ∀ (k : K) (c : RightCosets H),
      k • rightMul H g c = rightMul H g (k • c))
    (g : G) (k : K) (c : RightCosets H) :
    k • rightMul H g c = rightMul H g (k • c) := by
  induction g using FreeGroup.induction_on generalizing k c with
  | C1 => simp [rightMul_one]
  | of i =>
      fin_cases i
      · exact hcomm g₁ (by simp) k c
      · exact hcomm g₂ (by simp) k c
  | inv_of i _ =>
      fin_cases i
      · exact hcomm g₁⁻¹ (by simp) k c
      · exact hcomm g₂⁻¹ (by simp) k c
  | mul x y ihx ihy =>
      rw [rightMul_mul, ihy, ihx, ← rightMul_mul]

lemma forward (H : Subgroup G) (hyes : AnswerIsYes H) : H.Normal := by
  rcases hyes with ⟨K, _, _, htrans, hcomm⟩
  refine ⟨fun h hh g => ?_⟩
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K
    (Quotient.mk (QuotientGroup.rightRel H) (1 : G))
    (Quotient.mk (QuotientGroup.rightRel H) g)
  have h1h : Quotient.mk (QuotientGroup.rightRel H) (1 : G) =
      Quotient.mk (QuotientGroup.rightRel H) h :=
    Quotient.sound ((QuotientGroup.rightRel_apply).mpr (by simpa using hh))
  have hgh : Quotient.mk (QuotientGroup.rightRel H) g =
      Quotient.mk (QuotientGroup.rightRel H) (g * h) := by
    calc Quotient.mk (QuotientGroup.rightRel H) g
        = k • Quotient.mk (QuotientGroup.rightRel H) (1 : G) := hk.symm
      _ = k • rightMul H h (Quotient.mk (QuotientGroup.rightRel H) (1 : G)) := by
          rw [rightMul_mk, one_mul, ← h1h]
      _ = rightMul H h (k • Quotient.mk (QuotientGroup.rightRel H) (1 : G)) :=
          smul_rightMul_all H K hcomm h k _
      _ = Quotient.mk (QuotientGroup.rightRel H) (g * h) := by
          rw [hk, rightMul_mk]
  have hrel := (QuotientGroup.rightRel_apply).mp (Quotient.exact hgh)
  simpa [mul_assoc] using hrel

lemma backward (H : Subgroup G) (hN : H.Normal) : AnswerIsYes H := by
  let inst : MulAction G (RightCosets H) :=
    { smul := fun k => Quotient.map' (fun x => k * x) fun a b hab => by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        have hc := hN.conj_mem (b * a⁻¹) hab k
        simpa [mul_inv_rev, mul_assoc] using hc
      one_smul := fun c => Quotient.inductionOn c fun x => by
        change Quotient.mk (QuotientGroup.rightRel H) (1 * x) = _
        simp
      mul_smul := fun k₁ k₂ c => Quotient.inductionOn c fun x => by
        change Quotient.mk (QuotientGroup.rightRel H) ((k₁ * k₂) * x) =
          Quotient.mk (QuotientGroup.rightRel H) (k₁ * (k₂ * x))
        rw [mul_assoc] }
  refine ⟨G, inferInstance, inst,
    @MulAction.IsPretransitive.mk G (RightCosets H) inst.toSMul ?_, fun g _ k c => ?_⟩
  · intro c₁ c₂
    refine Quotient.inductionOn₂ c₁ c₂ fun x₁ x₂ => ⟨x₂ * x₁⁻¹, ?_⟩
    change Quotient.mk (QuotientGroup.rightRel H) ((x₂ * x₁⁻¹) * x₁) = _
    simp
  · refine Quotient.inductionOn c fun x => ?_
    change Quotient.mk (QuotientGroup.rightRel H) (k * (x * g)) =
      Quotient.mk (QuotientGroup.rightRel H) ((k * x) * g)
    rw [mul_assoc]

end MO140065Proof

theorem OMA.solution : type_of% @OMA.S_mo_140065.main := by
  intro H
  exact ⟨MO140065Proof.forward H, MO140065Proof.backward H⟩
