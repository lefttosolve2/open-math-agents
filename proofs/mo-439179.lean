import OMAStatements.S_mo_439179

namespace OMA.P_mo_439179

open OMA.S_mo_439179

theorem solution : ∀ (X : Type) [Fintype X] [MetricSpace X] (f : X → ℝ),
    (∀ x, 0 < f x) → ∃ r : X → ℝ,
      (∀ x, 0 < r x ∧ Metric.ball x (r x) = {x}) ∧
      (∑ x, (Metric.diam (Metric.ball x (r x))) ^ (f x)) = 0 := by
  classical
  intro X _ _ f hf
  have hex : ∀ x : X, ∃ rx : ℝ, 0 < rx ∧ Metric.ball x rx = {x} := by
    intro x
    let S : Finset X := Finset.univ.erase x
    by_cases hS : S.Nonempty
    · obtain ⟨y, hyS, hymin⟩ := S.exists_min_image (fun z => dist z x) hS
      have hne : y ≠ x := (Finset.mem_erase.mp hyS).1
      have hpos : 0 < dist y x := dist_pos.mpr hne
      refine ⟨dist y x, hpos, ?_⟩
      ext z
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro hz
        by_contra hzx
        have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩
        have hle := hymin z hzS
        linarith
      · rintro rfl
        simpa using hpos
    · refine ⟨1, one_pos, ?_⟩
      ext z
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro _
        by_contra hzx
        exact hS ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
      · rintro rfl
        simp
  choose r hr using hex
  refine ⟨r, hr, ?_⟩
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (hf x).ne']

end OMA.P_mo_439179

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := OMA.P_mo_439179.solution
