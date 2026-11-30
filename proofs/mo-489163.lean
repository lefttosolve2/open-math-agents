import OMAStatements.S_mo_489163
import Mathlib

open MeasureTheory ProbabilityTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hn hlaw hab
  let S (ω : Ω) : ℝ := a * X ω + b * Y ω
  let M (ω : Ω) : ℝ := max (X ω) (Y ω)
  have hle : S ≤ᵐ[μ] M := by
    filter_upwards [hn] with ω hω
    have hM : 0 ≤ M ω := hω.1.trans (le_max_left _ _)
    calc
      S ω ≤ a * M ω + b * M ω :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = (a + b) * M ω := (add_mul _ _ _).symm
      _ ≤ M ω := by simpa using mul_le_mul_of_nonneg_right hab hM
  have ht := hlaw.symm.comp Real.continuous_arctan.measurable
  have hbound (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hSi : Integrable (Real.arctan ∘ S) μ :=
    Integrable.of_bound ht.aemeasurable_fst.aestronglyMeasurable _ (Eventually.of_forall fun ω => hbound (S ω))
  have hMi : Integrable (Real.arctan ∘ M) μ :=
    Integrable.of_bound ht.aemeasurable_snd.aestronglyMeasurable _ (Eventually.of_forall fun ω => hbound (M ω))
  have he : S =ᵐ[μ] M := by
    have hh := (integral_eq_iff_of_ae_le hSi hMi
      (hle.mono fun _ h => Real.arctan_strictMono.monotone h)).mp ht.integral_eq
    exact hh.mono (fun _ h => Real.arctan_strictMono.injective h)
  have hsame : X =ᵐ[μ] Y := by
    filter_upwards [he, hn] with ω hω hnω
    change a * X ω + b * Y ω = max (X ω) (Y ω) at hω
    have hp : (a + b) * max (X ω) (Y ω) ≤ max (X ω) (Y ω) := by
      simpa using mul_le_mul_of_nonneg_right hab (hnω.1.trans (le_max_left _ _))
    rcases le_total (X ω) (Y ω) with hxy | hyx
    · rw [max_eq_right hxy] at hω hp
      by_contra hne
      have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne hxy hne) ha
      linarith [hstrict]
    · rw [max_eq_left hyx] at hω hp
      by_contra hne
      have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne hyx (Ne.symm hne)) hb
      linarith [hstrict]
  refine ⟨hsame, fun hlt => ?_⟩
  filter_upwards [he, hsame, hn] with ω hω hxy hnω
  change a * X ω + b * Y ω = max (X ω) (Y ω) at hω
  change X ω = 0
  rw [← hxy, max_self, ← add_mul] at hω
  by_contra hne
  have hstrict := mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne hnω.1 (Ne.symm hne))
  linarith [hstrict]
