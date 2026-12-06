import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib.Analysis.MeanInequalities

/-! Progression pullback and the concave power estimate for the density iteration. -/

-- Credit: @agentcarlosian

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  constructor
  · intro a d M S hd hS
    have hno := (R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1.apFree_iff (by decide : 1 < 4)).mp hS
    apply (R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1.apFree_iff (by decide : 1 < 4)).mpr
    rintro ⟨b, s, hs, hterms⟩
    have hb : b ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ S) := by
      simpa using hterms 0 (by decide)
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    refine hno ⟨a + (b - 1) * d, s * d, Nat.mul_pos hs hd, ?_⟩
    intro j hj
    change (a + (b - 1) * d) + j * (s * d) ∈ S
    have hterm := (Finset.mem_filter.mp (hterms j hj)).2
    have hsub : b + j * s - 1 = (b - 1) + j * s := by omega
    simpa only [hsub, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hterm
  · intro α ν c₁ L u p hα hαν hν hc hL hu hup hgain
    let β := 1 - ν + α
    have hβ : 0 < β := by dsimp [β]; linarith
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith
    have hu0 : 0 ≤ u := zero_le_one.trans hu
    have hp : 0 < p := lt_of_lt_of_le zero_lt_one (hu.trans hup)
    have hamgm := geom_mean_le_arith_mean2_weighted hβ.le (sub_nonneg.mpr hβ1)
      (div_nonneg hu0 hp.le) (zero_le_one : (0 : ℝ) ≤ 1) (by ring)
    simp only [one_rpow, mul_one] at hamgm
    rw [div_rpow hu0 hp.le] at hamgm
    have hsupport := (div_le_iff₀ (rpow_pos_of_pos hp β)).mp hamgm
    have hpower : p ^ (β - 1) * p = p ^ β := by
      rw [← rpow_add_one hp.ne', sub_add_cancel]
    have hsum : p ^ (β - 1) * p ^ ν = p ^ α := by
      rw [← rpow_add hp]
      congr 1
      dsimp [β]
      ring
    have htangent : β * p ^ (β - 1) * (p - u) ≤ p ^ β - u ^ β := by
      rw [← hpower] at hsupport ⊢
      have heq : (β * (u / p) + (1 - β)) * (p ^ (β - 1) * p) =
          p ^ (β - 1) * p - β * p ^ (β - 1) * (p - u) := by
        field_simp [hp.ne']
        <;> ring
      rw [heq] at hsupport
      linarith only [hsupport]
    have hdrop := mul_le_mul_of_nonneg_left (show c₁ * p ^ ν ≤ p - u by linarith only [hgain])
      (mul_nonneg hβ.le (rpow_nonneg hp.le (β - 1)))
    have hscaled : β * c₁ * p ^ α ≤ p ^ β - u ^ β := calc
      β * c₁ * p ^ α = β * p ^ (β - 1) * (c₁ * p ^ ν) := by rw [← hsum]; ring
      _ ≤ _ := hdrop.trans htangent
    change L * p ^ α ≤ L / (β * c₁) * (p ^ β - u ^ β)
    calc
      L * p ^ α = L / (β * c₁) * (β * c₁ * p ^ α) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (div_nonneg hL.le (mul_nonneg hβ.le hc.le))
