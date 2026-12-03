import OMAStatements.S_arxiv_2310_09284

namespace OMA.P2310

open MeasureTheory OMA.S_arxiv_2310_09284

instance berFinite (u : ℝ) : IsFiniteMeasure (ber u) :=
  ⟨by simp [ber, ENNReal.add_lt_top]⟩

noncomputable def pb (u : ℝ) (b : Bool) : ℝ := if b then u else 1 - u

theorem ber_single (u : ℝ) (b : Bool) : ber u {b} = ENNReal.ofReal (pb u b) := by
  cases b <;> simp [ber, pb]

theorem P_single (m : ℕ) (u : ℝ) (hu : 0 < u) (hu1 : u < 1) (x : Fin m → Bool) :
    P m u {x} = ENNReal.ofReal (∏ i, pb u (x i)) := by
  rw [P, Measure.pi_singleton]
  simp_rw [ber_single]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  unfold pb; split_ifs <;> linarith

theorem factor (u w : ℝ) (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hw1 : w < 1) (b : Bool) :
    pb w b = (1 - w) / (1 - u) *
      Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if b then (1 : ℝ) else 0)) *
      pb u b := by
  have h1 : (0 : ℝ) < 1 - u := by linarith
  have h2 : (0 : ℝ) < 1 - w := by linarith
  cases b
  · simp [pb]; field_simp
  · simp only [pb, if_true, mul_one]
    rw [Real.exp_sub, Real.exp_log (div_pos hw h2), Real.exp_log (div_pos hu h1)]
    field_simp

theorem key (m : ℕ) (u w : ℝ) (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, P_single m u hu hu1, P_single m w hw hw1]
  have hd : 0 ≤ dens m u w x := by
    unfold dens
    have : 0 ≤ (1 - w) / (1 - u) := div_nonneg (by linarith) (by linarith)
    positivity
  rw [smul_eq_mul, ← ENNReal.ofReal_mul (by
    apply Finset.prod_nonneg; intro i _; unfold pb; split_ifs <;> linarith)]
  congr 1
  rw [Finset.prod_congr rfl (fun i _ => factor u w hu hu1 hw hw1 (x i)), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, dens, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, Real.exp_sum]
  ring

end OMA.P2310

open MeasureTheory OMA.S_arxiv_2310_09284 OMA.P2310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu hu1 hw hw1
  have h1 := key m u w hu hu1 hw hw1
  have h2 := key m w u hw hw1 hu hu1
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact withDensity_absolutelyContinuous _ _
  · rw [h2]; exact withDensity_absolutelyContinuous _ _
