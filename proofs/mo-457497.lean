import OMAStatements.S_mo_457497

namespace OMA.P_mo_457497
open OMA.S_mo_457497

theorem solution : (∀ s : Finset (Fin 2 → Bool), valid s → s.card ≤ 2) ∧
    ∃ s : Finset (Fin 2 → Bool), valid s ∧ s.card = 2 := by
  refine ⟨?_, {fun _ => false, ![true, false]}, ?_, by decide⟩
  · intro s hs
    by_contra hgt
    have h3 : 3 ≤ s.card := by omega
    have hnot : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → distance u v = 1 := by
      intro u hu v hv huv
      have := hs u hu v hv huv
      omega
    have hmem : ∀ a b c : Fin 2 → Bool, a ≠ b → b ≠ c → a ≠ c →
        distance a b = 1 → distance b c = 1 → distance a c ≠ 1 := by
      decide
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at ht3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht3
    have ha : a ∈ s := hts (by simp)
    have hb : b ∈ s := hts (by simp)
    have hc : c ∈ s := hts (by simp)
    exact hmem a b c hab hbc hac (hnot a ha b hb hab) (hnot b hb c hc hbc) (hnot a ha c hc hac)
  · intro u hu v hv huv
    fin_cases hu <;> fin_cases hv <;> first | exact absurd rfl huv | decide

end OMA.P_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := OMA.P_mo_457497.solution
