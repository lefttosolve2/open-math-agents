import OMAStatements.S_mo_477574
import Mathlib

namespace OMA.Sol477574

open OMA.S_mo_477574

def G₁ : SimpleGraph (Fin 4) where
  Adj a b := a.val + b.val = 3
  symm := ⟨fun a b h => by
    have h' : a.val + b.val = 3 := h
    show b.val + a.val = 3
    omega⟩
  loopless := ⟨fun a h => by
    have h' : a.val + a.val = 3 := h
    omega⟩

def G₂ : SimpleGraph (Fin 4) where
  Adj a b := b = a + 2
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma deg1 (v : Fin 4) : graphDegree G₁ v = 1 := by
  have h : G₁.neighborSet v = {Fin.rev v} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, G₁, Set.mem_singleton_iff]
    revert v x
    decide
  unfold graphDegree
  rw [h]
  simp

lemma deg2 (v : Fin 4) : graphDegree G₂ v = 1 := by
  have h : G₂.neighborSet v = {v + 2} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, G₂, Set.mem_singleton_iff]
  unfold graphDegree
  rw [h]
  simp

lemma exp_bound : ENNReal.ofReal (Real.exp (-1)) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hreal : Real.exp (-1) < 2⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) h2
  refine (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_nonneg _) (by simp)).2 ?_
  simpa using hreal

end OMA.Sol477574

open OMA.Sol477574 OMA.S_mo_477574

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  refine ⟨PMF.map (fun b : Bool => if b then G₁ else G₂) (PMF.uniformOfFintype Bool),
    ⟨G₁, G₂, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h' := congrArg (fun G => G.Adj 0 3) h
    simp only [G₁, G₂] at h'
    revert h'
    decide
  · rw [PMF.mem_support_map_iff]
    exact ⟨true, by simp, rfl⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨false, by simp, rfl⟩
  · intro v
    have hmap : (PMF.map (fun b : Bool => if b then G₁ else G₂)
        (PMF.uniformOfFintype Bool)).map (graphDegree · v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have hc : ((graphDegree · v) ∘ fun b : Bool => if b then G₁ else G₂)
          = Function.const Bool 1 := by
        funext b
        cases b <;> simp [deg1, deg2]
      rw [hc, PMF.map_const]
    refine ⟨hmap, ?_⟩
    rw [hmap, PMF.pure_apply_self, ProbabilityTheory.poissonMeasure_singleton]
    have hb := exp_bound
    have he : ENNReal.ofReal (Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ 1
        / ((Nat.factorial 1 : ℕ) : ℝ)) = ENNReal.ofReal (Real.exp (-1)) := by
      simp
    rw [he]
    calc ENNReal.ofReal (Real.exp (-1)) + 1 / 2 < 1 / 2 + 1 / 2 :=
          ENNReal.add_lt_add_right (by simp) hb
      _ = 1 := by
          rw [one_div]
          exact ENNReal.inv_two_add_inv_two
