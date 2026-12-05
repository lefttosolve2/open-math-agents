import OMAStatements.S_mo_422099
import Mathlib

/-!
Take the three points 0, ε, 2ε and A, B, D the corresponding variables. The covariance gives
E[A^2] = E[B^2] = E[D^2] = E[AB] = E[BD] = c = log (δ / ε) and E[AD] = log (δ / min (2ε) δ) < c.
Then 0 ≤ E[(A - 2B + D)^2] = 2 (E[AD] - c) < 0, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422099.main := by
  intro ε δ hε hεδ Ω _ P _ ⟨X, hX, hcov⟩
  have hδ : 0 < δ := hε.trans hεδ
  obtain ⟨s0, hs0⟩ : ∃ s : Set.Ici (0 : ℝ), (s : ℝ) = 0 := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : Set.Ici (0 : ℝ), (s : ℝ) = ε := ⟨⟨ε, Set.mem_Ici.mpr hε.le⟩, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : Set.Ici (0 : ℝ), (s : ℝ) = 2 * ε :=
    ⟨⟨2 * ε, Set.mem_Ici.mpr (by linarith)⟩, rfl⟩
  have hdiag : ∀ s, ∫ ω, X s ω * X s ω ∂P = Real.log (δ / ε) := by
    intro s
    rw [hcov, sub_self, abs_zero, min_eq_left hδ.le, max_eq_left hε.le]
  have h01 : ∫ ω, X s0 ω * X s1 ω ∂P = Real.log (δ / ε) := by
    rw [hcov, hs1, hs0, sub_zero, abs_of_pos hε, min_eq_left hεδ.le, max_self]
  have h12 : ∫ ω, X s1 ω * X s2 ω ∂P = Real.log (δ / ε) := by
    rw [hcov, hs2, hs1, show 2 * ε - ε = ε by ring, abs_of_pos hε, min_eq_left hεδ.le, max_self]
  have hm : ε < min (2 * ε) δ := lt_min (by linarith) hεδ
  have h02 : ∫ ω, X s0 ω * X s2 ω ∂P < Real.log (δ / ε) := by
    rw [hcov, hs2, hs0, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε), max_eq_right hm.le]
    exact Real.log_lt_log (div_pos hδ (hε.trans hm)) (div_lt_div_of_pos_left hδ hε hm)
  have iAA : MeasureTheory.Integrable (fun ω => X s0 ω * X s0 ω) P := (hX s0).integrable_mul (hX s0)
  have iBB : MeasureTheory.Integrable (fun ω => X s1 ω * X s1 ω) P := (hX s1).integrable_mul (hX s1)
  have iDD : MeasureTheory.Integrable (fun ω => X s2 ω * X s2 ω) P := (hX s2).integrable_mul (hX s2)
  have iAB : MeasureTheory.Integrable (fun ω => X s0 ω * X s1 ω) P := (hX s0).integrable_mul (hX s1)
  have iBD : MeasureTheory.Integrable (fun ω => X s1 ω * X s2 ω) P := (hX s1).integrable_mul (hX s2)
  have iAD : MeasureTheory.Integrable (fun ω => X s0 ω * X s2 ω) P := (hX s0).integrable_mul (hX s2)
  have g1 : MeasureTheory.Integrable
      (fun ω => X s0 ω * X s0 ω + 4 * (X s1 ω * X s1 ω)) P := iAA.add (iBB.const_mul 4)
  have g2 : MeasureTheory.Integrable
      (fun ω => X s0 ω * X s0 ω + 4 * (X s1 ω * X s1 ω) + X s2 ω * X s2 ω) P := g1.add iDD
  have g3 : MeasureTheory.Integrable
      (fun ω => X s0 ω * X s0 ω + 4 * (X s1 ω * X s1 ω) + X s2 ω * X s2 ω
        - 4 * (X s0 ω * X s1 ω)) P := g2.sub (iAB.const_mul 4)
  have g4 : MeasureTheory.Integrable
      (fun ω => X s0 ω * X s0 ω + 4 * (X s1 ω * X s1 ω) + X s2 ω * X s2 ω
        - 4 * (X s0 ω * X s1 ω) - 4 * (X s1 ω * X s2 ω)) P := g3.sub (iBD.const_mul 4)
  have e : (fun ω => (X s0 ω - 2 * X s1 ω + X s2 ω) ^ 2) = fun ω =>
      X s0 ω * X s0 ω + 4 * (X s1 ω * X s1 ω) + X s2 ω * X s2 ω
        - 4 * (X s0 ω * X s1 ω) - 4 * (X s1 ω * X s2 ω) + 2 * (X s0 ω * X s2 ω) := by
    funext ω
    ring
  have key : ∫ ω, (X s0 ω - 2 * X s1 ω + X s2 ω) ^ 2 ∂P =
      ∫ ω, X s0 ω * X s0 ω ∂P + 4 * ∫ ω, X s1 ω * X s1 ω ∂P + ∫ ω, X s2 ω * X s2 ω ∂P
        - 4 * ∫ ω, X s0 ω * X s1 ω ∂P - 4 * ∫ ω, X s1 ω * X s2 ω ∂P
        + 2 * ∫ ω, X s0 ω * X s2 ω ∂P := by
    rw [e, MeasureTheory.integral_add g4 (iAD.const_mul 2),
      MeasureTheory.integral_sub g3 (iBD.const_mul 4),
      MeasureTheory.integral_sub g2 (iAB.const_mul 4), MeasureTheory.integral_add g1 iDD,
      MeasureTheory.integral_add iAA (iBB.const_mul 4), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  have hnn : 0 ≤ ∫ ω, (X s0 ω - 2 * X s1 ω + X s2 ω) ^ 2 ∂P :=
    MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)
  have a0 := hdiag s0
  have a1 := hdiag s1
  have a2 := hdiag s2
  linarith
