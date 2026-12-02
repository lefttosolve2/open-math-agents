import OMAStatements.S_mo_449918
import Mathlib

open OMA.S_mo_449918 in
theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  unfold RelaxedDelaunay InSteiner
  constructor <;>
  · intro t ht t' ht' P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
    rintro ⟨s, u, hPeq, hlt⟩
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      rcases hP with rfl | rfl | rfl <;>
      · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hPeq
        obtain ⟨h1, h2⟩ := hPeq
        norm_num at h1 h2
        nlinarith [sq_nonneg (s - u), sq_nonneg (s + u), sq_nonneg s, sq_nonneg u]
