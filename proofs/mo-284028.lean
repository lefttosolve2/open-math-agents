import OMAStatements.S_mo_284028

open OMA.S_mo_284028

namespace OMA.P_mo_284028

theorem ordEq (m : M) (i : Fin 5) :
    ord m i = m 0 * ray i 0 + m 1 * ray i 1 + m 2 * ray i 2 := by
  simp [ord, Fin.sum_univ_three]

theorem e0 (m : M) : ord m 0 = m 0 := by
  rw [ordEq, show ray 0 0 = 1 from by first | rfl | decide,
    show ray 0 1 = 0 from by first | rfl | decide,
    show ray 0 2 = 0 from by first | rfl | decide]
  ring

theorem e1 (m : M) : ord m 1 = m 1 := by
  rw [ordEq, show ray 1 0 = 0 from by first | rfl | decide,
    show ray 1 1 = 1 from by first | rfl | decide,
    show ray 1 2 = 0 from by first | rfl | decide]
  ring

theorem e2 (m : M) : ord m 2 = m 2 := by
  rw [ordEq, show ray 2 0 = 0 from by first | rfl | decide,
    show ray 2 1 = 0 from by first | rfl | decide,
    show ray 2 2 = 1 from by first | rfl | decide]
  ring

theorem e3 (m : M) : ord m 3 = m 0 + m 1 + m 2 * 2 := by
  rw [ordEq, show ray 3 0 = 1 from by first | rfl | decide,
    show ray 3 1 = 1 from by first | rfl | decide,
    show ray 3 2 = 2 from by first | rfl | decide]
  ring

theorem e4 (m : M) : ord m 4 = m 0 + m 1 + m 2 := by
  rw [ordEq, show ray 4 0 = 1 from by first | rfl | decide,
    show ray 4 1 = 1 from by first | rfl | decide,
    show ray 4 2 = 1 from by first | rfl | decide]
  ring

theorem relK : relativeK = ![0,0,0,3,2] := by
  funext i
  fin_cases i
  · show ord ![1,1,1] 0 - 1 = 0
    rw [e0]; first | rfl | decide | simp
  · show ord ![1,1,1] 1 - 1 = 0
    rw [e1]; first | rfl | decide | simp
  · show ord ![1,1,1] 2 - 1 = 0
    rw [e2]; first | rfl | decide | simp
  · show ord ![1,1,1] 3 - 1 = 3
    rw [e3]; first | rfl | decide | simp
  · show ord ![1,1,1] 4 - 1 = 2
    rw [e4]; first | rfl | decide | simp

theorem cart (m : M) (a b c : Fin 5)
    (ha : ord m a = relativeK a) (hb : ord m b = relativeK b) (hc : ord m c = relativeK c) :
    ∃ m : M, ∀ i ∈ [a, b, c], ord m i = relativeK i := by
  refine ⟨m, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.mem_nil_iff, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

end OMA.P_mo_284028

open OMA.P_mo_284028

theorem OMA.solution : type_of% @OMA.S_mo_284028.main := by
  refine ⟨⟨![0,0,1], ?_, ?_, ?_⟩, ?_, relK, ?_⟩
  · rw [e0]; first | rfl | decide | simp
  · rw [e1]; first | rfl | decide | simp
  · rw [e3]; first | rfl | decide | simp
  · intro m h0 h1 h3
    rw [e0] at h0
    rw [e1] at h1
    rw [e3] at h3
    have h4 : ord m 4 = 1 := by rw [e4]; omega
    rw [h4]
    norm_num
  · intro c hc
    simp only [charts, List.mem_cons, List.mem_nil_iff, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · refine cart ![0,3,0] 0 2 3 ?_ ?_ ?_
      · rw [e0, relK]; first | rfl | decide | simp
      · rw [e2, relK]; first | rfl | decide | simp
      · rw [e3, relK]; first | rfl | decide | simp
    · refine cart ![3,0,0] 1 2 3 ?_ ?_ ?_
      · rw [e1, relK]; first | rfl | decide | simp
      · rw [e2, relK]; first | rfl | decide | simp
      · rw [e3, relK]; first | rfl | decide | simp
    · refine cart ![0,0,2] 0 1 4 ?_ ?_ ?_
      · rw [e0, relK]; first | rfl | decide | simp
      · rw [e1, relK]; first | rfl | decide | simp
      · rw [e4, relK]; first | rfl | decide | simp
    · refine cart ![0,1,1] 0 3 4 ?_ ?_ ?_
      · rw [e0, relK]; first | rfl | decide | simp
      · rw [e3, relK]; first | rfl | decide | simp
      · rw [e4, relK]; first | rfl | decide | simp
    · refine cart ![1,0,1] 1 3 4 ?_ ?_ ?_
      · rw [e1, relK]; first | rfl | decide | simp
      · rw [e3, relK]; first | rfl | decide | simp
      · rw [e4, relK]; first | rfl | decide | simp
