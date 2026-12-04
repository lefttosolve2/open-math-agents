import OMAStatements.S_mo_477574

open OMA.S_mo_477574 MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  let partner (b : Bool) : Fin 4 → Fin 4 := if b then ![1,0,3,2] else ![2,3,0,1]
  have invol (b : Bool) (v : Fin 4) : partner b (partner b v) = v := by
    cases b <;> fin_cases v <;> decide
  have noneq (b : Bool) (v : Fin 4) : v ≠ partner b v := by
    cases b <;> fin_cases v <;> decide
  let graph (b : Bool) : SimpleGraph (Fin 4) := {
    Adj := fun v w => w = partner b v
    symm := ⟨by rintro v w rfl; exact (invol b v).symm⟩
    loopless := ⟨fun v => noneq b v⟩ }
  have hne : graph true ≠ graph false := by
    intro h
    have hh : (graph true).Adj 0 1 := rfl
    rw [h] at hh
    change (1 : Fin 4) = 2 at hh
    exact (by decide : (1 : Fin 4) ≠ 2) hh
  have deg (b : Bool) (v : Fin 4) : graphDegree (graph b) v = 1 := by
    have he : (graph b).neighborSet v = ({partner b v} : Set (Fin 4)) := rfl
    simp [graphDegree, he, Nat.card_eq_fintype_card]
  let B : PMF Bool := PMF.ofFintype (fun _ => (1/2 : ℝ≥0∞)) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  let P := B.map graph
  have hs (b : Bool) : graph b ∈ P.support := by
    exact (PMF.mem_support_map_iff graph B _).mpr ⟨b, by simp [B, PMF.mem_support_iff],rfl⟩
  refine ⟨P, ⟨graph true, graph false, hne, hs true, hs false⟩, ?_⟩
  intro v
  have he : P.map (graphDegree · v) = PMF.pure 1 := by
    change (B.map graph).map (graphDegree · v) = _
    rw [PMF.map_comp]
    have h : (graphDegree · v) ∘ graph = Function.const Bool 1 := funext (fun b => deg b v)
    rw [h, PMF.map_const]
  refine ⟨he, ?_⟩
  rw [he, PMF.pure_apply_self, poissonMeasure_singleton]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    convert Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0) using 1 <;> norm_num
  have hinv : Real.exp (-1) < (1/2 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp
  have hh : ENNReal.ofReal (Real.exp (-1)) < (1/2 : ℝ≥0∞) := by
    have he := ENNReal.ofReal_lt_ofReal_iff (p := Real.exp (-1)) (by norm_num : (0:ℝ) < 1/2)
    simpa using he.mpr hinv
  norm_num only [NNReal.coe_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
  calc
    _ < (1/2 : ℝ≥0∞) + 1/2 := ENNReal.add_lt_add_right (by norm_num) hh
    _ = 1 := ENNReal.add_halves 1
