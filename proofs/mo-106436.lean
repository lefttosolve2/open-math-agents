import OMAStatements.S_mo_106436

open OMA.S_mo_106436

private def Good (M : CrossedModule) : Prop :=
  (∀ a b : M.pi1, a * b = b * a) ∧ (∀ (q : M.pi1) (x : M.pi2), M.pi1Act q x = x)

private lemma pi2Map_pi1Act {M N : CrossedModule} (φ : Hom M N) (q : M.pi1) (x : M.pi2) :
    φ.pi2Map (M.pi1Act q x) = N.pi1Act (φ.pi1Map q) (φ.pi2Map x) := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    ext
    exact φ.act_comm a x.1

private lemma good_of_quasiAbelian {Q : CrossedModule} (hQ : IsQuasiAbelian Q) : Good Q := by
  refine ⟨?_, ?_⟩
  · intro a b
    obtain ⟨a₀, rfl⟩ := hQ.2.2 a
    obtain ⟨b₀, rfl⟩ := hQ.2.2 b
    rw [← map_mul, ← map_mul]
    congr 1
    induction a₀ using QuotientGroup.induction_on with
    | H g₁ =>
      induction b₀ using QuotientGroup.induction_on with
      | H g₂ =>
        change QuotientGroup.mk (g₁ * g₂) = QuotientGroup.mk (g₂ * g₁)
        have hcomm : g₁ * g₂ = g₂ * g₁ := Subtype.ext (Subgroup.mem_center_iff.mp g₁.2.1 g₂.1).symm
        rw [hcomm]
  · intro q x
    obtain ⟨x₀, hx₀⟩ := hQ.1.2 x
    induction q using QuotientGroup.induction_on with
    | H g =>
      ext
      have hx : x₀.1.1 = x.1 := congrArg (fun z : Q.pi2 => z.1) hx₀
      change Q.act g x.1 = x.1
      rw [← hx]
      exact x₀.1.2 g

private lemma good_iff_of_quasiIso {M N : CrossedModule} {φ : Hom M N} (hφ : IsQuasiIso φ) :
    Good M ↔ Good N := by
  constructor
  · rintro ⟨hab, hact⟩
    refine ⟨?_, ?_⟩
    · intro a b
      obtain ⟨a₀, rfl⟩ := hφ.2.2 a
      obtain ⟨b₀, rfl⟩ := hφ.2.2 b
      rw [← map_mul, ← map_mul, hab a₀ b₀]
    · intro q x
      obtain ⟨q₀, rfl⟩ := hφ.2.2 q
      obtain ⟨x₀, rfl⟩ := hφ.1.2 x
      rw [← pi2Map_pi1Act, hact q₀ x₀]
  · rintro ⟨hab, hact⟩
    refine ⟨?_, ?_⟩
    · intro a b
      apply hφ.2.1
      rw [map_mul, map_mul, hab]
    · intro q x
      apply hφ.1.1
      rw [pi2Map_pi1Act, hact]

theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  intro M Q hRel hQ
  have hGood : Good M ↔ Good Q := by
    clear hQ
    induction hRel with
    | rel _ _ h => obtain ⟨φ, hφ⟩ := h; exact good_iff_of_quasiIso hφ
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hGood.mpr (good_of_quasiAbelian hQ)
