import OMAStatements.S_mo_477574

/-!
# Proof of MathOverflow 477574

We take `P` to be the uniform distribution on two distinct 1-regular graphs on `Fin 4`:
the perfect matching `0 ~ 1, 2 ~ 3` and the perfect matching `0 ~ 2, 1 ~ 3`.
Under `P`, every vertex deterministically has degree `1`, so `P.map (graphDegree · v) = PMF.pure 1`,
whereas `poissonMeasure 1 {1} = ENNReal.ofReal (Real.exp (-1)) < 1 / 2`, giving
`poissonMeasure 1 {1} + 1 / 2 < 1 = (P.map (graphDegree · v)) 1`.
-/

namespace OMA.S_mo_477574_proof

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open OMA.S_mo_477574

private def G₀ : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private def G₁ : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private lemma G₀_ne_G₁ : G₀ ≠ G₁ := by
  intro h
  have hadj : G₀.Adj 0 1 ↔ G₁.Adj 0 1 := by rw [h]
  simp [G₀, G₁] at hadj

private lemma deg_eq_one_of_mate (G : SimpleGraph (Fin 4)) (v m : Fin 4)
    (hm : G.Adj v m) (huniq : ∀ u, G.Adj v u → u = m) :
    graphDegree G v = 1 := by
  rw [graphDegree, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x₁ x₂ => Subtype.ext ((huniq x₁.1 x₁.2).trans (huniq x₂.1 x₂.2).symm)⟩, ⟨⟨m, hm⟩⟩⟩

private lemma G₀_deg (v : Fin 4) : graphDegree G₀ v = 1 := by
  fin_cases v
  · exact deg_eq_one_of_mate G₀ 0 1 (by simp [G₀]) (fun u hu => by fin_cases u <;> simp [G₀] at hu ⊢)
  · exact deg_eq_one_of_mate G₀ 1 0 (by simp [G₀]) (fun u hu => by fin_cases u <;> simp [G₀] at hu ⊢)
  · exact deg_eq_one_of_mate G₀ 2 3 (by simp [G₀]) (fun u hu => by fin_cases u <;> simp [G₀] at hu ⊢)
  · exact deg_eq_one_of_mate G₀ 3 2 (by simp [G₀]) (fun u hu => by fin_cases u <;> simp [G₀] at hu ⊢)

private lemma G₁_deg (v : Fin 4) : graphDegree G₁ v = 1 := by
  fin_cases v
  · exact deg_eq_one_of_mate G₁ 0 2 (by simp [G₁]) (fun u hu => by fin_cases u <;> simp [G₁] at hu ⊢)
  · exact deg_eq_one_of_mate G₁ 1 3 (by simp [G₁]) (fun u hu => by fin_cases u <;> simp [G₁] at hu ⊢)
  · exact deg_eq_one_of_mate G₁ 2 0 (by simp [G₁]) (fun u hu => by fin_cases u <;> simp [G₁] at hu ⊢)
  · exact deg_eq_one_of_mate G₁ 3 1 (by simp [G₁]) (fun u hu => by fin_cases u <;> simp [G₁] at hu ⊢)

private noncomputable def coinPMF : PMF Bool :=
  ⟨fun _ => (2⁻¹ : ℝ≥0∞), by
    have hsum : ∑ _ : Bool, (2⁻¹ : ℝ≥0∞) = 1 := by
      simpa [Fintype.sum_bool] using ENNReal.mul_inv_cancel (by simp) (by simp)
    rw [← hsum]
    exact hasSum_fintype (fun _ : Bool => (2⁻¹ : ℝ≥0∞))⟩

private noncomputable def pairPMF : PMF (SimpleGraph (Fin 4)) :=
  PMF.map (fun b => if b then G₀ else G₁) coinPMF

private lemma main_proof : type_of% @OMA.S_mo_477574.main := by
  refine ⟨pairPMF, ?_, ?_⟩
  · refine ⟨G₀, G₁, G₀_ne_G₁, ?_, ?_⟩
    · rw [pairPMF, PMF.support_map]
      refine ⟨true, ?_, rfl⟩
      change (2⁻¹ : ℝ≥0∞) ≠ 0
      exact ENNReal.inv_ne_zero.mpr (by simp)
    · rw [pairPMF, PMF.support_map]
      refine ⟨false, ?_, rfl⟩
      change (2⁻¹ : ℝ≥0∞) ≠ 0
      exact ENNReal.inv_ne_zero.mpr (by simp)
  · intro v
    have hmap : pairPMF.map (graphDegree · v) = PMF.pure 1 := by
      rw [pairPMF, PMF.map_comp]
      ext n
      rw [PMF.map_apply, PMF.pure_apply]
      have hconst : ∀ b : Bool, graphDegree (if b then G₀ else G₁) v = 1 := by
        intro b
        cases b
        · exact G₁_deg v
        · exact G₀_deg v
      simp_rw [Function.comp_apply, hconst]
      by_cases hn : n = 1
      · subst hn
        simp [coinPMF]
        exact ENNReal.inv_two_add_inv_two
      · simp [hn]
    refine ⟨hmap, ?_⟩
    rw [hmap, PMF.pure_apply, if_pos rfl]
    have hpois : poissonMeasure 1 {1} = ENNReal.ofReal (Real.exp (-1)) := by
      rw [poissonMeasure, Measure.sum_apply _ (MeasurableSet.singleton 1)]
      have hsingle : ∀ n ≠ 1,
          (ENNReal.ofReal (Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ n /
            (n.factorial : ℝ)) • Measure.dirac n) {1} = 0 := by
        intro n hn
        simp [Measure.dirac_apply' _ (MeasurableSet.singleton 1), hn]
      rw [tsum_eq_single 1 hsingle]
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton 1)]
    rw [hpois]
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hexp1)
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      simp only [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have hlt_half : ENNReal.ofReal (Real.exp (-1)) < (1 / 2 : ℝ≥0∞) := by
      rw [← hhalf, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      exact hexp_lt
    have hsum_lt : ENNReal.ofReal (Real.exp (-1)) + (1 / 2 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) + 1 / 2 :=
      ENNReal.add_lt_add_right (by norm_num) hlt_half
    simpa [ENNReal.inv_two_add_inv_two] using hsum_lt

end OMA.S_mo_477574_proof

open OMA.S_mo_477574_proof in
theorem OMA.solution : type_of% @OMA.S_mo_477574.main := main_proof
