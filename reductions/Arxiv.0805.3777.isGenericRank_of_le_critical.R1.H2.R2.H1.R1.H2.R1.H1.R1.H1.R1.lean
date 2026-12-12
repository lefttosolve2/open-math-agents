import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Separate the four remaining square seeds of the seven-family reduction.
Each child states one exact complex tangent-spanning witness. The proof
reconstructs the parent's finite seed packet by its four membership cases.
No child is asserted as proved by this reduction.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ x : Fin 19 → Fin 7 → ℂ, ∃ y : Fin 19 → Fin 7 → ℂ, ∃ z : Fin 19 → Fin 7 → ℂ,
      ∀ T : Fin 7 → Fin 7 → Fin 7 → ℂ, ∃ u : Fin 19 → Fin 7 → ℂ, ∃ v : Fin 19 → Fin 7 → ℂ,
        ∃ w : Fin 19 → Fin 7 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H2 : Prop :=
  ∃ x : Fin 22 → Fin 7 → ℂ, ∃ y : Fin 22 → Fin 8 → ℂ, ∃ z : Fin 22 → Fin 8 → ℂ,
      ∀ T : Fin 7 → Fin 8 → Fin 8 → ℂ, ∃ u : Fin 22 → Fin 7 → ℂ, ∃ v : Fin 22 → Fin 8 → ℂ,
        ∃ w : Fin 22 → Fin 8 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H3 : Prop :=
  ∃ x : Fin 25 → Fin 7 → ℂ, ∃ y : Fin 25 → Fin 9 → ℂ, ∃ z : Fin 25 → Fin 9 → ℂ,
      ∀ T : Fin 7 → Fin 9 → Fin 9 → ℂ, ∃ u : Fin 25 → Fin 7 → ℂ, ∃ v : Fin 25 → Fin 9 → ℂ,
        ∃ w : Fin 25 → Fin 9 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H4 : Prop :=
  ∃ x : Fin 28 → Fin 7 → ℂ, ∃ y : Fin 28 → Fin 10 → ℂ, ∃ z : Fin 28 → Fin 10 → ℂ,
      ∀ T : Fin 7 → Fin 10 → Fin 10 → ℂ, ∃ u : Fin 28 → Fin 7 → ℂ, ∃ v : Fin 28 → Fin 10 → ℂ,
        ∃ w : Fin 28 → Fin 10 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 m r hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
