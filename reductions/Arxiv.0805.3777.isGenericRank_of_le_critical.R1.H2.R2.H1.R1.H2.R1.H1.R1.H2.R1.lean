import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-! Split the four exact boundary inputs without altering their raw complex
Border predicates. H1 and H2 preserve the existing b10 and b28 targets byte for
byte; H3 and H4 expose the b9 and b15 certificates as separate proof obligations.
This reduction itself does not supply any boundary certificate. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ X : Fin 7 → Fin 7 → ℂ, ∃ Y Z : Fin 7 → (Fin 2 ⊕ Fin 10) → ℂ,
    ∃ x : Fin 28 → Fin 7 → ℂ, ∃ y z : Fin 28 → Fin 10 → ℂ,
      ∀ T : Fin 7 → (Fin 2 ⊕ Fin 10) → (Fin 2 ⊕ Fin 10) → ℂ,
      ∃ U : Fin 7 → Fin 7 → ℂ, ∃ V W : Fin 7 → (Fin 2 ⊕ Fin 10) → ℂ,
      ∃ v w : Fin 28 → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

def H2 : Prop :=
  ∃ X : Fin 7 → Fin 7 → ℂ, ∃ Y Z : Fin 7 → (Fin 2 ⊕ Fin 28) → ℂ,
    ∃ x : Fin 90 → Fin 7 → ℂ, ∃ y z : Fin 90 → Fin 28 → ℂ,
      ∀ T : Fin 7 → (Fin 2 ⊕ Fin 28) → (Fin 2 ⊕ Fin 28) → ℂ,
      ∃ U : Fin 7 → Fin 7 → ℂ, ∃ V W : Fin 7 → (Fin 2 ⊕ Fin 28) → ℂ,
      ∃ v w : Fin 90 → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

def H3 : Prop :=
  ∃ X : Fin 7 → Fin 7 → ℂ, ∃ Y Z : Fin 7 → (Fin 2 ⊕ Fin 9) → ℂ,
    ∃ x : Fin 25 → Fin 7 → ℂ, ∃ y z : Fin 25 → Fin 9 → ℂ,
      ∀ T : Fin 7 → (Fin 2 ⊕ Fin 9) → (Fin 2 ⊕ Fin 9) → ℂ,
      ∃ U : Fin 7 → Fin 7 → ℂ, ∃ V W : Fin 7 → (Fin 2 ⊕ Fin 9) → ℂ,
      ∃ v w : Fin 25 → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

def H4 : Prop :=
  ∃ X : Fin 7 → Fin 7 → ℂ, ∃ Y Z : Fin 7 → (Fin 2 ⊕ Fin 15) → ℂ,
    ∃ x : Fin 45 → Fin 7 → ℂ, ∃ y z : Fin 45 → Fin 15 → ℂ,
      ∀ T : Fin 7 → (Fin 2 ⊕ Fin 15) → (Fin 2 ⊕ Fin 15) → ℂ,
      ∃ U : Fin 7 → Fin 7 → ℂ, ∃ V W : Fin 7 → (Fin 2 ⊕ Fin 15) → ℂ,
      ∃ v w : Fin 45 → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h10 h28 h9 h15 d r h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact h10
  · rcases h with ⟨rfl, rfl⟩
    exact h28
  · rcases h with ⟨rfl, rfl⟩
    exact h9
  · rcases h with ⟨rfl, rfl⟩
    exact h15

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
