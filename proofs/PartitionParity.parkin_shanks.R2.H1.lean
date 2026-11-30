import OMAReductions.R_PartitionParity_parkin_shanks_R2
import Mathlib

/-!
# Proof of `PartitionParity.parkin_shanks.R2.H1`

Bridge: `(k+1) |2c - D| < 2D` gives `|c/D - 1/2| < 1/(k+1)`, so `c/D → 1/2`.
-/

namespace HalfBridge

lemma gen (c D : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((c b : ℕ) : ℤ) - 1 * ((D b : ℕ) : ℤ)| < 2 * ((D b : ℕ) : ℤ)) :
    Filter.Tendsto (fun b : ℕ => ((c b : ℕ) : ℝ) / ((D b : ℕ) : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun b hb => ?_⟩
  have hz := hN b hb
  have hr : ((k:ℝ) + 1) * |2 * (c b : ℝ) - (D b : ℝ)| < 2 * (D b : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr hz
    push_cast at this
    simpa using this
  have hk1 : (0:ℝ) < k + 1 := by positivity
  have hDpos : (0:ℝ) < (D b : ℝ) := by
    have : (0:ℝ) ≤ ((k:ℝ) + 1) * |2 * (c b : ℝ) - (D b : ℝ)| := by positivity
    linarith
  rw [Real.dist_eq]
  have e : (c b : ℝ) / (D b : ℝ) - 1 / 2 = (2 * (c b : ℝ) - (D b : ℝ)) / (2 * (D b : ℝ)) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (D b : ℝ)), div_lt_iff₀ (by positivity)]
  have h3 : |2 * (c b : ℝ) - (D b : ℝ)| < 2 * (D b : ℝ) / (k + 1) := by
    rw [lt_div_iff₀ hk1]; linarith
  have h4 : 2 * (D b : ℝ) / (k + 1) = 1 / (k + 1) * (2 * (D b : ℝ)) := by ring
  rw [h4] at h3
  exact h3.trans (mul_lt_mul_of_pos_right hk (by positivity))

lemma dens (S : Set ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * (((S ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) :
    S.HasDensity (1 / 2) := by
  have key := gen (fun b => (S ∩ Set.Iio b).ncard) (fun b => b) h
  unfold Set.HasDensity
  refine key.congr (fun b => ?_)
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]

end HalfBridge

theorem OMA.solution : OMA.R_PartitionParity_parkin_shanks_R2.H1 := fun h =>
  ⟨HalfBridge.dens _ h.1, HalfBridge.dens _ h.2⟩
