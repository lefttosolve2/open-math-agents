import OMAStatements.S_mo_477574
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open OMA.S_mo_477574
namespace OMAAux_S_mo_477574

theorem main_aux : ∃ P : PMF (SimpleGraph (Fin 4)),
    (∃ G H, G ≠ H ∧ G ∈ P.support ∧ H ∈ P.support) ∧
    ∀ v, P.map (graphDegree · v) = PMF.pure 1 ∧
      poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < (P.map (graphDegree · v)) 1  := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3))
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b => (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3))
  have ne : G ≠ H := by
    intro h
    have g : G.Adj 0 1 := ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    rw [h] at g
    have : ¬ ((((0 : Fin 4) = 0 ∧ (1 : Fin 4) = 2) ∨ ((0 : Fin 4) = 1 ∧ (1 : Fin 4) = 3)) ∨
        (((1 : Fin 4) = 0 ∧ (0 : Fin 4) = 2) ∨ ((1 : Fin 4) = 1 ∧ (0 : Fin 4) = 3))) := by decide
    exact this g.2
  have deg : ∀ (K : SimpleGraph (Fin 4)), (∀ v, ∃ w, ∀ u, K.Adj v u ↔ u = w) → ∀ v, graphDegree K v = 1 := by
    intro K h v
    obtain ⟨w, hw⟩ := h v
    have : K.neighborSet v = {w} := Set.ext fun u => hw u
    unfold graphDegree
    rw [this]
    simp
  have dG : ∀ v, graphDegree G v = 1 := by
    refine deg G fun v => ?_
    have key : ∀ v : Fin 4, ∃ w : Fin 4, ∀ u : Fin 4,
        (v ≠ u ∧ (((v = 0 ∧ u = 1) ∨ (v = 2 ∧ u = 3)) ∨ ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)))) ↔ u = w := by decide
    exact key v
  have dH : ∀ v, graphDegree H v = 1 := by
    refine deg H fun v => ?_
    have key : ∀ v : Fin 4, ∃ w : Fin 4, ∀ u : Fin 4,
        (v ≠ u ∧ (((v = 0 ∧ u = 2) ∨ (v = 1 ∧ u = 3)) ∨ ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3)))) ↔ u = w := by decide
    exact key v
  let P : PMF (SimpleGraph (Fin 4)) := (PMF.uniformOfFinset {G, H} (Finset.insert_nonempty _ _))
  have supp : ∀ K, K ∈ P.support ↔ K = G ∨ K = H := by
    intro K
    simp [P]
  refine ⟨P, ⟨G, H, ne, (supp G).mpr (Or.inl rfl), (supp H).mpr (Or.inr rfl)⟩, fun v => ?_⟩
  have map : P.map (graphDegree · v) = PMF.pure 1 := by
    have : P.map (graphDegree · v) = P.map (Function.const _ 1) := by
      ext n
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun K => ?_
      by_cases hK : K ∈ P.support
      · have : graphDegree K v = Function.const (SimpleGraph (Fin 4)) 1 K := by
          rcases (supp K).mp hK with rfl | rfl
          · exact dG v
          · exact dH v
        simp only [this]
        congr
      · rw [(PMF.apply_eq_zero_iff P K).mpr hK]
        simp only [ite_self]
    rw [this, PMF.map_const]
  refine ⟨map, ?_⟩
  rw [map, PMF.pure_apply, if_pos rfl]
  have pois : ProbabilityTheory.poissonMeasure 1 {1} < 1 / 2 := by
    rw [ProbabilityTheory.poissonMeasure_singleton]
    have e : Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ 1 / (Nat.factorial 1 : ℝ) = Real.exp (-1) := by simp
    have lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) two_pos]
      have := Real.exp_one_gt_d9
      linarith
    have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [this, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    simpa using lt
  calc ProbabilityTheory.poissonMeasure 1 {1} + 1 / 2 < 1 / 2 + 1 / 2 :=
        ENNReal.add_lt_add_right (by simp) pois
    _ = 1 := ENNReal.add_halves 1
end OMAAux_S_mo_477574

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by exact @OMAAux_S_mo_477574.main_aux
