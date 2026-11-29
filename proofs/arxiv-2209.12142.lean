import OMAStatements.S_arxiv_2209_12142

open OMA.S_arxiv_2209_12142
open Matrix MeasureTheory Set

namespace StrategyCounterexample

private def followerEdges : List (Vertex 6 × Vertex 6) :=
  [(1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4)]

private def adjacent (v w : Vertex 6) : Prop :=
  v ≠ w ∧ (v = 0 ∨ w = 0 ∨ (v, w) ∈ followerEdges ∨ (w, v) ∈ followerEdges)

private def graph : SimpleGraph (Vertex 6) where
  Adj := adjacent
  symm := ⟨by
    intro v w
    simp only [adjacent, ne_comm]
    tauto⟩
  loopless := ⟨by intro v; simp [adjacent]⟩

private def game : Game 6 where
  graph := graph
  regulatorAdjacent i := ⟨Ne.symm (Fin.succ_ne_zero i), Or.inl rfl⟩
  input := fun _ => 1
  running := fun _ => 0
  terminal := fun _ => 0
  runningSymm := fun _ => by simp
  terminalSymm := fun _ => by simp
  horizon := 1
  horizonPos := by norm_num

private def B : Fin 6 → Vertex 6 → ℝ :=
  ![![1, 1, 1, 0, 1, 1, 1], ![1, 1, 1, 1, 0, 1, 0], ![1, 0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 1, 1, 0, 0], ![1, 1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0, 1]]

private lemma agentInput_eq (i : Fin 6) (v : Vertex 6) : game.agentInput i v = B i v := by
  fin_cases i <;> fin_cases v <;>
    norm_num [Game.agentInput, game, graph, adjacent, followerEdges, B, Fin.ext_iff, Fin.succ]

private def rowSums : Vertex 6 → ℕ := ![26, 22, 19, 13, 14, 15, 9]

private lemma strategy_sum (v : Vertex 6) : ∑ j, game.strategy v j = rowSums v := by
  simp only [Game.strategy, agentInput_eq]
  fin_cases v <;> norm_num [rowSums, B, Fin.sum_univ_succ]

private lemma no_obstruction : ¬ game.obstruction := by
  classical
  rintro ⟨p, hp, v, w, hne, hvw, _⟩
  let : Fintype (Quotient p) := Fintype.ofFinite _
  have hf (j : Vertex 6) (hj : j ∈ Finset.univ) :
      Quotient.mk p j ∈ (Finset.univ : Finset (Quotient p)) := Finset.mem_univ _
  have hsum (z : Vertex 6) :
      (∑ q : Quotient p, ∑ j, if Quotient.mk p j = q then game.strategy z j else 0) =
      ∑ j, game.strategy z j := by
    simpa only [Finset.sum_filter] using
      Finset.sum_fiberwise_of_maps_to hf (fun j => game.strategy z j)
  have h : ∑ j, game.strategy v j = ∑ j, game.strategy w j := by
    rw [← hsum v, ← hsum w]
    exact Finset.sum_congr rfl (fun q _ => hp v w hvw q)
  rw [strategy_sum, strategy_sum] at h
  have hinj : Function.Injective rowSums := by decide
  exact hne (hinj (Nat.cast_inj.mp h))

private def obstructionVector : Vertex 6 → ℝ := ![-1, 1, 1, 0, 0, -1, 0]

private lemma annihilate_agent (i : Fin 6) :
    ∑ v, obstructionVector v * game.agentInput i v = 0 := by
  simp only [agentInput_eq]
  fin_cases i <;> norm_num [obstructionVector, B, Fin.sum_univ_succ]

private lemma annihilate_regulator : ∑ v, obstructionVector v * game.input v = 0 := by
  norm_num [obstructionVector, game, Fin.sum_univ_succ]

private lemma uncontrollable : ¬ game.controllable := by
  let target : State 6 := fun v => if v = 0 then 1 else 0
  intro h
  obtain ⟨u, a, x, _, hx0, hx1, _, hd, _⟩ := h 0 target
  let L (t : ℝ) : ℝ := ∑ v, obstructionVector v * x t v
  have dL (t : ℝ) (ht : t ∈ Icc 0 game.horizon) :
      HasDerivWithinAt L (L t) (Icc 0 game.horizon) t := by
    have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Vertex 6)))
      (fun v _ => (hd t ht v).const_mul (obstructionVector v))
    have ha : (∑ v : Vertex 6, obstructionVector v *
        (∑ i : Fin 6, game.agentInput i v * a t i)) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, annihilate_agent]
    have hu : ∑ v : Vertex 6, obstructionVector v * (game.input v * u t) = 0 := by
      simp [← mul_assoc, ← Finset.sum_mul, annihilate_regulator]
    have hpointwise : (∑ v : Vertex 6, fun s => obstructionVector v * x s v) = L := by
      funext s
      simp [L, Finset.sum_apply]
    rw [hpointwise] at hsum
    simpa only [L, mul_add, Finset.sum_add_distrib, ha, hu, add_zero] using hsum
  let F (t : ℝ) : ℝ := Real.exp (-t) * L t
  have dF (t : ℝ) (ht : t ∈ Icc 0 game.horizon) :
      HasDerivWithinAt F 0 (Icc 0 game.horizon) t := by
    have de : HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t))
        (Icc 0 game.horizon) t := by
      simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt (s := Icc 0 game.horizon)
    have d := de.mul (dL t ht)
    rw [show (-Real.exp (-t)) * L t + Real.exp (-t) * L t = 0 by ring] at d
    exact d
  have hc := constant_of_derivWithin_zero
    (fun t ht => (dF t ht).differentiableWithinAt)
    (fun t ht => (dF t (mem_Icc_of_Ico ht)).derivWithin
      (uniqueDiffOn_Icc game.horizonPos _ (mem_Icc_of_Ico ht)))
    game.horizon (right_mem_Icc.mpr game.horizonPos.le)
  have hL0 : L 0 = 0 := by simp [L, hx0]
  have hL1 : L game.horizon = -1 := by
    simp [L, hx1, target, mul_ite, obstructionVector]
  simp only [F, hL0, hL1, mul_zero, mul_neg, mul_one, neg_eq_zero] at hc
  exact (Real.exp_ne_zero _) hc

private lemma assumption : game.assumptionOne := by
  constructor
  · intro i
    refine ⟨fun _ => 0, ?_, ?_⟩
    · ext v w
      fin_cases v <;> fin_cases w <;> rfl
    · intro t ht
      refine ⟨by simp, fun v w => ?_⟩
      simpa [game] using (hasDerivWithinAt_const t (Icc 0 game.horizon) (0 : ℝ))
  · intro initial u hu
    let clamp (t : ℝ) : ℝ := max 0 (min t game.horizon)
    have hclamp : ∀ t : ℝ, clamp t ∈ Icc 0 game.horizon := fun t =>
      ⟨le_max_left _ _, max_le game.horizonPos.le (min_le_right _ _)⟩
    have heq (t : ℝ) (ht : t ∈ Icc 0 game.horizon) : clamp t = t := by
      simp only [clamp, min_eq_left ht.2, max_eq_right ht.1]
    let f (t : ℝ) : ℝ := Real.exp (-t) * u (clamp t)
    have hf : Continuous f :=
      (Real.continuous_exp.comp continuous_neg).mul
        (hu.comp_continuous (by unfold clamp; fun_prop) hclamp)
    let x (t : ℝ) (v : Vertex 6) :=
      Real.exp t * (initial v + ∫ s in 0..t, f s)
    refine ⟨fun _ _ => 0, x, by ext v; simp [x], ?_, ?_, ?_⟩
    · intro i
      exact continuousOn_const
    · intro t ht v
      have dI := intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 t) hf.stronglyMeasurable.stronglyMeasurableAtFilter
        hf.continuousAt
      have d := (Real.hasDerivAt_exp t).mul (dI.const_add (initial v))
      have hterm : Real.exp t * f t = u t := by
        change Real.exp t * (Real.exp (-t) * u (clamp t)) = u t
        rw [heq t ht]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have dd : HasDerivWithinAt (fun s => x s v) (x t v + u t)
          (Icc 0 game.horizon) t := by
        simpa only [x, hterm, Pi.mul_def] using d.hasDerivWithinAt (s := Icc 0 game.horizon)
      simpa only [mul_zero, Finset.sum_const_zero, add_zero,
        show game.input v = 1 by rfl, one_mul] using dd
    · intro i b y _ _ _ _
      have hterminal (z : State 6) : game.terminalExtended i *ᵥ z = 0 := by
        have hz : game.terminalExtended i = 0 := by
          ext v w
          fin_cases v <;> fin_cases w <;> rfl
        rw [hz, Matrix.zero_mulVec]
      simp only [Game.cost, hterminal, dotProduct_zero, add_zero]
      simp only [show game.running i = 0 by rfl, Matrix.zero_mulVec, dotProduct_zero,
        zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), intervalIntegral.integral_zero, zero_div]
      exact div_nonneg
        (intervalIntegral.integral_nonneg_of_forall game.horizonPos.le (fun t => sq_nonneg _))
        (by norm_num)

end StrategyCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142.main) := by
  intro h
  exact StrategyCounterexample.no_obstruction
    (h 6 StrategyCounterexample.game StrategyCounterexample.assumption
      StrategyCounterexample.uncontrollable)
