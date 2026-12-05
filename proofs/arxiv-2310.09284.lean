import OMAStatements.S_arxiv_2310_09284

open OMA.S_arxiv_2310_09284

namespace OMA.P_arxiv_2310_09284
open MeasureTheory

instance berFin (u : ℝ) : IsFiniteMeasure (ber u) := ⟨by simp [ber]⟩

theorem ber_singleton (u : ℝ) (b : Bool) :
    ber u {b} = if b then ENNReal.ofReal u else ENNReal.ofReal (1 - u) := by
  cases b <;> simp [ber]

theorem P_singleton (m : ℕ) (v : ℝ) (x : Fin m → Bool) :
    P m v {x} = ∏ i, (if x i then ENNReal.ofReal v else ENNReal.ofReal (1 - v)) := by
  have hs : ({x} : Set (Fin m → Bool)) = Set.pi Set.univ (fun i => {x i}) :=
    (Set.univ_pi_singleton x).symm
  rw [hs, P, Measure.pi_pi]
  simp only [ber_singleton]

theorem dens_eq (m : ℕ) (u w : ℝ) (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hw1 : w < 1)
    (x : Fin m → Bool) :
    dens m u w x = ∏ i, (if x i then w / u else (1 - w) / (1 - u)) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  unfold dens
  rw [Finset.mul_sum, Real.exp_sum, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x i = true
  · simp only [h, if_true, mul_one]
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
  · simp [h]

theorem key (m : ℕ) (u w : ℝ) (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, P_singleton,
    P_singleton, dens_eq m u w hu hu1 hw hw1, ENNReal.ofReal_prod_of_nonneg,
    ← Finset.prod_mul_distrib]
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : x i = true
    · simp only [h, if_true]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    · simp only [h, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
  · intro i _
    split_ifs <;> positivity

end OMA.P_arxiv_2310_09284

open MeasureTheory OMA.P_arxiv_2310_09284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu hu1 hw hw1
  have k1 := key m u w hu hu1 hw hw1
  have k2 := key m w u hw hw1 hu hu1
  refine ⟨k1, ?_, ?_⟩
  · rw [k1]; exact withDensity_absolutelyContinuous _ _
  · rw [k2]; exact withDensity_absolutelyContinuous _ _
