import OMAStatements.S_mo_377520

open OMA.S_mo_377520

theorem OMA.solution : type_of% @OMA.S_mo_377520.main := by
  constructor
  · intro E _ _ j g hj hg P h v hv hjv
    have hz : j v = 0 := hg (j v) (h v hv (j v) hjv)
    have hn : -v = 0 := (hj v).symm.trans (by rw [hz, map_zero])
    simpa using hn
  · let u : V := ![1, 0, 0, 0]
    let v : V := ![0, 1, 1, 0]
    let P : Submodule ℝ V := Submodule.span ℝ {u, v}
    have hu : u ∈ P := Submodule.subset_span (by simp)
    have hv : v ∈ P := Submodule.subset_span (by simp)
    have hind : LinearIndependent ℝ ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      rw [Fin.sum_univ_two] at ha
      have h₀ := congrFun ha (0 : Fin 4)
      have h₂ := congrFun ha (2 : Fin 4)
      change a 0 * 1 + a 1 * 0 = 0 at h₀
      change a 0 * 0 + a 1 * 1 = 0 at h₂
      fin_cases i
      · simpa using h₀
      · simpa using h₂
    refine ⟨P, ⟨u, v, hind, rfl⟩, ?_, ?_⟩
    · let Q : Submodule ℝ V :=
        { carrier := {w | w 3 = 0 ∧ w 1 = w 2}
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy
            change x 3 = 0 ∧ x 1 = x 2 at hx
            change y 3 = 0 ∧ y 1 = y 2 at hy
            change x 3 + y 3 = 0 ∧ x 1 + y 1 = x 2 + y 2
            simp [hx.1, hy.1, hx.2, hy.2]
          smul_mem' := by
            intro a x hx
            change x 3 = 0 ∧ x 1 = x 2 at hx
            change a * x 3 = 0 ∧ a * x 1 = a * x 2
            simp [hx.1, hx.2] }
      have hPQ : P ≤ Q := by
        apply Submodule.span_le.mpr
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · change (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
          exact ⟨rfl, rfl⟩
        · change (0 : ℝ) = 0 ∧ (1 : ℝ) = 1
          exact ⟨rfl, rfl⟩
      intro w hw hjw
      have h := hPQ hw
      have hj := hPQ hjw
      change w 3 = 0 ∧ w 1 = w 2 at h
      change w 2 = 0 ∧ w 0 = -w 3 at hj
      have h₀ : w 0 = 0 := by simpa [h.1] using hj.2
      have h₁ : w 1 = 0 := h.2.trans hj.1
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact hj.1
      · exact h.1
    · intro h
      have he := h u hu v hv
      norm_num [metric, J, u, v, Fin.sum_univ_succ] at he
      change (1 : ℝ) + -0 = 0 at he
      norm_num at he
