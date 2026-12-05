import OMAStatements.S_mo_434831
import Mathlib

private lemma signed_abs (x : ℝ) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e*x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg (lt_of_not_ge h)]⟩

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |v i|) Finset.univ_nonempty
    obtain ⟨e, he, hx⟩ := signed_abs (v i)
    refine ⟨i, e, he, ?_⟩
    rw [hx]
    exact ⟨abs_nonneg _, hv i, fun j => hi j (Finset.mem_univ j)⟩
  · intro i j hi hj
    by_contra h
    exact (asymm (hi j (Ne.symm h))) (hj i h)
