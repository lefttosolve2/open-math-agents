import OMAStatements.S_mo_198471
open MeasureTheory OMA.S_mo_198471
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  intro Ω I _ _ _ μ p C X Y H S M hp _ tr major cot mono comm bounded f hf R D
  obtain ⟨hH, nH⟩ := bounded H (by simp) f hf
  obtain ⟨hS, nS⟩ := bounded S (by simp) f hf
  obtain ⟨hSH, nSH⟩ := bounded S (by simp) (H f) hH
  obtain ⟨ha, na⟩ := bounded M (by simp) (S (H f)) hSH
  obtain ⟨hb, nb⟩ := bounded M (by simp) (S f) hS
  let B := M (S (H f)) + M (S f)
  have both (ij : I × I) : ∀ᵐ x ∂μ, |Y ij.1 (X ij.2 f) x| ≤ B x := by
    obtain ⟨i, j⟩ := ij
    have hm : ∀ᵐ x ∂μ, |H (X j f) x| ≤ S (H f) x := by
      filter_upwards [comm f hf j, major _ hH j] with x hx h'
      rwa [hx]
    filter_upwards [cot _ (tr _ hf j).1 i, mono _ _ hm, mono _ _ (major _ hf j)]
      with x hx h₁ h₂ using hx.trans (add_le_add h₁ h₂)
  have point : ∀ᵐ x ∂μ, 0 ≤ D x ∧ D x ≤ R x ∧ R x ≤ B x := by
    filter_upwards [ae_all_iff.2 both] with x hx
    have br : BddAbove (Set.range fun ij : I × I => |Y ij.1 (X ij.2 f) x|) :=
      ⟨B x, by rintro _ ⟨ij, rfl⟩; exact hx ij⟩
    have bd : BddAbove (Set.range fun i => |Y i (X i f) x|) :=
      ⟨B x, by rintro _ ⟨i, rfl⟩; exact hx (i,i)⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨(abs_nonneg _).trans (le_ciSup bd i),
      ciSup_le (fun j => le_ciSup br (j,j)), ciSup_le hx⟩
  have meas (i j : I) : AEMeasurable (fun x => |Y i (X j f) x|) μ := by
    simpa only [Real.norm_eq_abs] using
      (tr _ (tr _ hf j).1 i).2.aestronglyMeasurable.norm.aemeasurable
  have mr : AEStronglyMeasurable R μ :=
    (AEMeasurable.iSup fun ij : I × I => meas ij.1 ij.2).aestronglyMeasurable
  have md : AEStronglyMeasurable D μ :=
    (AEMeasurable.iSup fun i => meas i i).aestronglyMeasurable
  have rb : ∀ᵐ x ∂μ, ‖R x‖ ≤ B x := by
    filter_upwards [point] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1.trans hx.2.1)]
    exact hx.2.2
  have dr : ∀ᵐ x ∂μ, ‖D x‖ ≤ R x := by
    filter_upwards [point] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.1
  have hR : MemLp R p μ := (ha.add hb).mono' mr rb
  refine ⟨hR, hR.mono' md dr, eLpNorm_mono_ae_real dr, ?_⟩
  apply (eLpNorm_mono_ae_real rb).trans
  apply (eLpNorm_add_le ha.1 hb.1 hp.le).trans
  exact add_le_add (na.trans (mul_le_mul_of_nonneg_left (nSH.trans (mul_le_mul_of_nonneg_left nH (by exact bot_le))) (by exact bot_le)))
    (nb.trans (mul_le_mul_of_nonneg_left nS (by exact bot_le)))
