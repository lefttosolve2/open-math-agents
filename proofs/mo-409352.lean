import OMAStatements.S_mo_409352

-- Proof of mo-409352
-- Credit: @AndreaCicca

theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨1, ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1))),
    isClosed_singleton.isOpen_compl, ?_⟩
  rintro ⟨r, hr, herode, _⟩
  let M : Set (EuclideanSpace ℝ (Fin 1)) := {(0 : EuclideanSpace ℝ (Fin 1))}ᶜ
  have hinf : OMA.S_mo_409352.inflate r M = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    by_cases hy : y = 0
    · subst hy
      let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => r / 2)
      have hx_ne : x ≠ 0 := by
        intro h0
        have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
        dsimp [x] at hval
        linarith
      have hdist : dist (0 : EuclideanSpace ℝ (Fin 1)) x ≤ r := by
        rw [dist_zero_left, EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin 1, ‖x i‖ ^ 2 = (r / 2) ^ 2 := by
          simp [x, abs_of_pos hr]
        rw [hsum, Real.sqrt_sq (by linarith)]
        linarith
      exact Set.mem_iUnion₂.mpr ⟨x, hx_ne, hdist⟩
    · exact Set.mem_iUnion₂.mpr ⟨y, hy, by simp [hr.le]⟩
  have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ OMA.S_mo_409352.erode r (OMA.S_mo_409352.inflate r M) := by
    rw [hinf]
    simp [OMA.S_mo_409352.erode]
  rw [herode] at hmem
  exact hmem rfl
