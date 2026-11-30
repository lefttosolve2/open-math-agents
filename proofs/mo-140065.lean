import OMAStatements.S_mo_140065

-- Problem: Commuting graph automorphisms for Schreier graphs
-- Upstream: formal-conjectures statements/mo-140065.lean:0 (declaration OMA.S_mo_140065.main)
-- Credit: @mrarat76 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_140065

lemma OMA.rightMul_mk (H : Subgroup G) (x g : G) :
    rightMul H g (Quotient.mk (QuotientGroup.rightRel H) x) =
      Quotient.mk (QuotientGroup.rightRel H) (x * g) := rfl

lemma OMA.rightMul_mul (H : Subgroup G) (a b : G) (c : RightCosets H) :
    rightMul H (a * b) c = rightMul H b (rightMul H a c) := by
  induction c using Quotient.inductionOn with
  | h x => simp only [OMA.rightMul_mk, mul_assoc]

lemma OMA.rightMul_one (H : Subgroup G) (c : RightCosets H) : rightMul H 1 c = c := by
  induction c using Quotient.inductionOn with
  | h x => simp only [OMA.rightMul_mk, mul_one]

lemma OMA.comm_all (H : Subgroup G) (K : Type) [Group K] [MulAction K (RightCosets H)]
    (h : ∀ g ∈ ({g₁, g₁⁻¹, g₂, g₂⁻¹} : Set G), ∀ (k : K) (c : RightCosets H),
      k • rightMul H g c = rightMul H g (k • c)) :
    ∀ g : G, ∀ (k : K) (c : RightCosets H), k • rightMul H g c = rightMul H g (k • c) := by
  intro g
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro k c
    rw [OMA.rightMul_one, OMA.rightMul_one]
  | of x =>
    fin_cases x
    · exact h _ (by simp [g₁])
    · exact h _ (by simp [g₂])
  | inv_of x =>
    fin_cases x
    · exact h _ (by simp [g₁])
    · exact h _ (by simp [g₂])
  | mul a b ha hb =>
    intro k c
    rw [OMA.rightMul_mul, hb, ha, OMA.rightMul_mul]

theorem OMA.solution : type_of% @OMA.S_mo_140065.main := by
  intro H
  constructor
  · rintro ⟨K, _, _, htr, hcomm⟩
    have hall := OMA.comm_all H K hcomm
    refine ⟨fun n hn a => ?_⟩
    obtain ⟨k, hk⟩ := htr.exists_smul_eq (Quotient.mk (QuotientGroup.rightRel H) 1)
      (Quotient.mk (QuotientGroup.rightRel H) a)
    have h1 : ∀ x : G, k • Quotient.mk (QuotientGroup.rightRel H) x =
        Quotient.mk (QuotientGroup.rightRel H) (a * x) := by
      intro x
      have : Quotient.mk (QuotientGroup.rightRel H) x =
          rightMul H x (Quotient.mk (QuotientGroup.rightRel H) 1) := by
        rw [OMA.rightMul_mk, one_mul]
      rw [this, hall, hk, OMA.rightMul_mk]
    have h2 : Quotient.mk (QuotientGroup.rightRel H) (1 : G) =
        Quotient.mk (QuotientGroup.rightRel H) n := by
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using hn))
    have h3 := congrArg (fun c => k • c) h2
    simp only [h1, mul_one] at h3
    have h4 := QuotientGroup.rightRel_apply.mp (Quotient.exact h3)
    simpa [mul_assoc] using h4
  · intro hN
    let inst : MulAction G (RightCosets H) :=
      { smul := fun k => Quotient.map' (fun x => k * x) (fun x y hxy => by
          have := hN.conj_mem _ (QuotientGroup.rightRel_apply.mp hxy) k
          exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using this))
        one_smul := fun c => by
          induction c using Quotient.inductionOn with
          | h x => exact congrArg _ (one_mul x)
        mul_smul := fun a b c => by
          induction c using Quotient.inductionOn with
          | h x => exact congrArg _ (mul_assoc a b x) }
    refine ⟨G, inferInstance, inst, ?_, ?_⟩
    · refine ⟨fun c d => ?_⟩
      induction c using Quotient.inductionOn with
      | h x =>
      induction d using Quotient.inductionOn with
      | h y => exact ⟨y * x⁻¹, by
          show Quotient.mk _ (y * x⁻¹ * x) = _
          rw [inv_mul_cancel_right]⟩
    · intro g _ k c
      induction c using Quotient.inductionOn with
      | h x => exact congrArg _ (mul_assoc k x g).symm
