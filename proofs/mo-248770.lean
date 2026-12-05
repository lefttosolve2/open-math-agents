import OMAStatements.S_mo_248770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by

  refine ⟨?_, ?_⟩
  · intro c p hp q hq a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    constructor
    · have e : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      have h1 := mul_le_mul_of_nonneg_left hp.1 ha
      have h2 := mul_le_mul_of_nonneg_left hq.1 hb
      linarith
    · rw [hp.2, hq.2]; ring
  · intro l hl
    have hπ := Real.pi_pos
    refine ⟨by positivity, by ring⟩
