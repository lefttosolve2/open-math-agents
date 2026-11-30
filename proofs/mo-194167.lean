import OMAStatements.S_mo_194167

-- Problem: On a variant of Eidelheit's theorem
-- Upstream: formal-conjectures statements/mo-194167.lean:0 (declaration OMA.S_mo_194167.main)
-- Credit: @faddat (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Function

theorem OMA.solution : type_of% @OMA.S_mo_194167.main := by
  intro 𝕜 X Y _ _ _ _ _ _ _ h
  obtain ⟨A, -, e, he⟩ := h
  let Ecl : (X →L[𝕜] X) →L[𝕜] (Y →L[𝕜] Y) :=
    { toFun := fun a => ((e a : A) : Y →L[𝕜] Y)
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl
      cont := continuous_subtype_val.comp e.continuous }
  have hmul : ∀ a b, Ecl (a * b) = Ecl a * Ecl b := fun a b => by
    show ((e (a * b) : A) : Y →L[𝕜] Y) = _
    rw [he]; rfl
  have hinj : ∀ a, Ecl a = 0 → a = 0 := fun a ha => by
    have h0 : e a = 0 := Subtype.ext ha
    exact (map_eq_zero_iff e e.injective).1 h0
  have key : ∃ (T : X →L[𝕜] Y) (K : NNReal), ∀ x, ‖x‖ ≤ K * ‖T x‖ := by
    by_cases hX : ∃ x0 : X, x0 ≠ 0
    · obtain ⟨x0, hx0⟩ := hX
      have hx0n : ‖x0‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector 𝕜 x0 hx0n
      let φ0 : X →L[𝕜] 𝕜 := ((‖x0‖ : 𝕜)⁻¹) • g
      have hφ0 : φ0 x0 = 1 := by
        show ((‖x0‖ : 𝕜)⁻¹) • g x0 = 1
        rw [hgx, smul_eq_mul, inv_mul_cancel₀]
        exact_mod_cast hx0n
      let P : X →L[𝕜] X := φ0.smulRight x0
      have hPP : P * P = P := by
        ext z
        show φ0 (φ0 z • x0) • x0 = φ0 z • x0
        rw [map_smul, hφ0, smul_eq_mul, mul_one]
      have hP0 : P ≠ 0 := fun h => hx0 (by
        have h2 : P x0 = 0 := by rw [h]; rfl
        have h3 : P x0 = φ0 x0 • x0 := rfl
        rw [h3, hφ0, one_smul] at h2
        exact h2)
      let Q : Y →L[𝕜] Y := Ecl P
      have hQQ : Q * Q = Q := by
        show Ecl P * Ecl P = Ecl P
        rw [← hmul, hPP]
      have hQ0 : Q ≠ 0 := fun h => hP0 (hinj P h)
      obtain ⟨y1, hy1⟩ : ∃ y1, Q y1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hQ0 (ContinuousLinearMap.ext hcon)
      let y0 : Y := Q y1
      have hQy0 : Q y0 = y0 := by
        show (Q * Q) y1 = Q y1
        rw [hQQ]
      let T : X →L[𝕜] Y :=
        (ContinuousLinearMap.apply 𝕜 Y y0).comp
          (Ecl.comp (ContinuousLinearMap.smulRightL 𝕜 X X φ0))
      have hT : ∀ x, T x = Ecl (φ0.smulRight x) y0 := fun x => rfl
      let G : (X →L[𝕜] 𝕜) →L[𝕜] (Y →L[𝕜] Y) :=
        Ecl.comp ((ContinuousLinearMap.smulRightL 𝕜 X X).flip x0)
      have hG : ∀ φ, G φ = Ecl (φ.smulRight x0) := fun φ => rfl
      have hrel : ∀ (φ : X →L[𝕜] 𝕜) (x : X), G φ (T x) = φ x • y0 := by
        intro φ x
        have h1 : φ.smulRight x0 * φ0.smulRight x = φ x • P := by
          ext z
          show φ (φ0 z • x) • x0 = φ x • (φ0 z • x0)
          rw [map_smul, smul_eq_mul, smul_smul, mul_comm]
        have h2 : G φ (T x) = (Ecl (φ.smulRight x0) * Ecl (φ0.smulRight x)) y0 := rfl
        rw [h2, ← hmul, h1, map_smul]
        show φ x • Q y0 = φ x • y0
        rw [hQy0]
      have hy0 : 0 < ‖y0‖ := norm_pos_iff.2 hy1
      refine ⟨T, ⟨‖G‖ / ‖y0‖, by positivity⟩, fun x => ?_⟩
      by_cases hx : x = 0
      · subst hx
        rw [norm_zero]
        exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
      obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
      have h1 : ‖x‖ * ‖y0‖ ≤ ‖G‖ * ‖T x‖ := by
        calc ‖x‖ * ‖y0‖ = ‖φ x • y0‖ := by rw [norm_smul, hφx]; simp
          _ = ‖G φ (T x)‖ := by rw [hrel]
          _ ≤ ‖G φ‖ * ‖T x‖ := (G φ).le_opNorm _
          _ ≤ (‖G‖ * ‖φ‖) * ‖T x‖ := by gcongr; exact G.le_opNorm φ
          _ = ‖G‖ * ‖T x‖ := by rw [hφ1, mul_one]
      show ‖x‖ ≤ (‖G‖ / ‖y0‖) * ‖T x‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hy0]
      exact h1
    · push Not at hX
      exact ⟨0, 0, fun x => by rw [hX x]; simp⟩
  obtain ⟨T, K, hK⟩ := key
  have hanti := T.antilipschitz_of_bound hK
  have hclosed : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  refine ⟨LinearMap.range (T : X →ₗ[𝕜] Y), ?_, ⟨T.equivRange hanti.injective hclosed⟩⟩
  have hr : ((LinearMap.range (T : X →ₗ[𝕜] Y) : Submodule 𝕜 Y) : Set Y) = Set.range T := by
    ext y
    simp
  rw [hr]
  exact hclosed
