import OMAStatements.S_mse_2494916
open OMA.S_mse_2494916
namespace OMAAux_S_mse_2494916

theorem main_aux : ∀ (g : P) (hg : Equiv.Perm.sign g = 1),
    ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧
      a*b*a⁻¹*b⁻¹ = g  := by
  have key : ∀ g : P, Equiv.Perm.sign g = 1 → ∃ c : P,
      g * c = c * 1 ∨ g * c = c * (c[1,4] * c[2,3]) ∨ g * c = c * (c[2,4,3]) ∨ g * c = c * (c[0,2,3,4,1]) := by
    set_option maxRecDepth 100000 in decide
  have comm : ∀ r : P, (∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧ a*b*a⁻¹*b⁻¹ = r) →
      ∀ g c : P, g * c = c * r → ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧ a*b*a⁻¹*b⁻¹ = g := by
    rintro r ⟨a, b, ha, hb, hab⟩ g c h
    refine ⟨c * a * c⁻¹, c * b * c⁻¹, ?_, ?_, ?_⟩
    · simp [ha]
    · simp [hb]
    · have hg : g = c * r * c⁻¹ := by rw [← h]; group
      rw [hg, ← hab]; group
  intro g hg
  obtain ⟨c, h | h | h | h⟩ := key g hg
  · exact comm 1 ⟨1, 1, by simp, by simp, by group⟩ g c h
  · refine comm _ ⟨c[2,3,4], c[1,2] * c[3,4], ?_, ?_, ?_⟩ g c h <;> decide
  · refine comm _ ⟨c[2,3,4], c[0,1] * c[3,4], ?_, ?_, ?_⟩ g c h <;> decide
  · refine comm _ ⟨c[2,3,4], c[0,2] * c[1,3], ?_, ?_, ?_⟩ g c h <;> decide
end OMAAux_S_mse_2494916

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by exact @OMAAux_S_mse_2494916.main_aux
