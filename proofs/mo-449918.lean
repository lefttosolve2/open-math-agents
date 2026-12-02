import OMAStatements.S_mo_449918
import Mathlib

theorem OMA.aux_449918 (a1 a2 b1 b2 c1 c2 p1 p2 : ℝ)
    (h : ∀ s t : ℝ, p1 = a1 + s * (b1 - a1) + t * (c1 - a1) →
      p2 = a2 + s * (b2 - a2) + t * (c2 - a2) → s + t ≤ s ^ 2 + s * t + t ^ 2) :
    ¬ OMA.S_mo_449918.InSteiner (a1, a2) (b1, b2) (c1, c2) (p1, p2) := by
  rintro ⟨s, t, hP, hlt⟩
  have h1 := congrArg Prod.fst hP
  have h2 := congrArg Prod.snd hP
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at h1 h2
  exact absurd hlt (not_lt.mpr (h s t h1 h2))

theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  constructor
  all_goals
    intro t ht t' ht' P hP
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      rcases hP with rfl | rfl | rfl <;>
      · apply OMA.aux_449918
        intro s t h1 h2
        nlinarith [congrArg (· * s) h1, congrArg (· * t) h1, congrArg (· * s) h2,
          congrArg (· * t) h2, h1, h2]
