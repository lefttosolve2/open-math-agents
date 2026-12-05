import OMAStatements.S_mo_248770
open OMA.S_mo_248770
namespace OMAAux_S_mo_248770

theorem main_aux :
    (∀ c : ℝ, Convex ℝ {p : ℝ × ℝ | c ≤ p.1 ∧ p.2 = 4 * p.1}) ∧
    (∀ l : ℝ, 0 < l → 0 < (Real.pi / l) ^ 2 ∧
      (2 * Real.pi / l) ^ 2 = 4 * (Real.pi / l) ^ 2)  := by
  constructor
  · intro c p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hp1 ha
      have h2 := mul_le_mul_of_nonneg_left hq1 hb
      have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp2, hq2]
      ring
  · intro l hl
    have := Real.pi_pos
    exact ⟨by positivity, by ring⟩
end OMAAux_S_mo_248770

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by exact @OMAAux_S_mo_248770.main_aux
