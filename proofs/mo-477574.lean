import OMAStatements.S_mo_477574
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.P_mo_477574

/-- The perfect matching `{0,1},{2,3}`. -/
def G1 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.val / 2 = b.val / 2

/-- The perfect matching `{0,2},{1,3}`. -/
def G2 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.val % 2 = b.val % 2

lemma deg_G1 (v : Fin 4) : OMA.S_mo_477574.graphDegree G1 v = 1 := by
  unfold OMA.S_mo_477574.graphDegree
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one]
  fin_cases v
  · exact ⟨1, by ext w; fin_cases w <;> simp [G1, SimpleGraph.fromRel_adj]⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp [G1, SimpleGraph.fromRel_adj]⟩
  · exact ⟨3, by ext w; fin_cases w <;> simp [G1, SimpleGraph.fromRel_adj]⟩
  · exact ⟨2, by ext w; fin_cases w <;> simp [G1, SimpleGraph.fromRel_adj]⟩

lemma deg_G2 (v : Fin 4) : OMA.S_mo_477574.graphDegree G2 v = 1 := by
  unfold OMA.S_mo_477574.graphDegree
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one]
  fin_cases v
  · exact ⟨2, by ext w; fin_cases w <;> simp [G2, SimpleGraph.fromRel_adj]⟩
  · exact ⟨3, by ext w; fin_cases w <;> simp [G2, SimpleGraph.fromRel_adj]⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp [G2, SimpleGraph.fromRel_adj]⟩
  · exact ⟨1, by ext w; fin_cases w <;> simp [G2, SimpleGraph.fromRel_adj]⟩

lemma G1_ne_G2 : G1 ≠ G2 := by
  intro h
  have : G1.Adj 0 1 := by simp [G1, SimpleGraph.fromRel_adj]
  rw [h] at this
  simp [G2, SimpleGraph.fromRel_adj] at this

def g : Bool → SimpleGraph (Fin 4) := fun b => if b then G1 else G2

lemma poisson_lt : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  rw [poissonMeasure_singleton]
  have he : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h1 : ENNReal.ofReal (Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ 1 / (Nat.factorial 1))
      < 1 / 2 := by
    simp only [NNReal.coe_one, pow_one, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (by simp)]
    simpa using he
  calc _ < (1 / 2 : ℝ≥0∞) + 1 / 2 := by
        exact ENNReal.add_lt_add_right (by simp) h1
    _ = 1 := ENNReal.add_halves 1

end OMA.P_mo_477574

open OMA.P_mo_477574 in
theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  refine ⟨(PMF.uniformOfFintype Bool).map g, ⟨G1, G2, G1_ne_G2, ?_, ?_⟩, fun v => ?_⟩
  · rw [PMF.support_map]; exact ⟨true, by simp, rfl⟩
  · rw [PMF.support_map]; exact ⟨false, by simp, rfl⟩
  have hc : (fun G => OMA.S_mo_477574.graphDegree G v) ∘ g = Function.const Bool 1 := by
    funext b; cases b
    · exact deg_G2 v
    · exact deg_G1 v
  have hm : ((PMF.uniformOfFintype Bool).map g).map (fun G => OMA.S_mo_477574.graphDegree G v)
      = PMF.pure 1 := by
    rw [PMF.map_comp, hc, PMF.map_const]
  refine ⟨hm, ?_⟩
  rw [hm, PMF.pure_apply_self]
  exact poisson_lt
