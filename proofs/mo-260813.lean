import OMAStatements.S_mo_260813

namespace OMA.P_mo_260813

open OMA.S_mo_260813

theorem disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, hm1, hm2, h1, h2⟩
  have hall : ∀ (a : Fin 31) (b : Fin 40),
      let k := a.val * 40 + b.val
      1 ≤ k → k < 1213 →
      ¬ (245 * (245 * k % 1213) ≤ 1213 ∧ 245 * (1188 * k % 1213) ≤ 1213) := by
    decide
  have hspec := hall ⟨m / 40, by omega⟩ ⟨m % 40, by omega⟩
  have hk : (m / 40) * 40 + (m % 40) = m := by omega
  dsimp only at hspec
  rw [hk] at hspec
  exact hspec hm1 hm2 ⟨h1, h2⟩

end OMA.P_mo_260813

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) :=
  OMA.P_mo_260813.disproof
