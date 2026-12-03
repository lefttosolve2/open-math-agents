import OMAStatements.S_mo_475748
import Mathlib
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace OMA.S_mo_475748

lemma entry_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : |M j j| ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single j (1:ℝ)))
  have h1 : ‖(WithLp.toLp 2 (Pi.single j (1:ℝ)) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
    simp
  rw [h1, mul_one] at h
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ Pi.single j (1:ℝ)) : EuclideanSpace ℝ (Fin m)) j
  simp at h h2
  refine le_trans ?_ (h2.trans h)
  simp [Matrix.mulVec, dotProduct]

lemma gauss_lt (r : ℝ) : gaussianReal 0 1 (Set.Icc (-r) r) < 1 := by
  have hne : gaussianReal 0 1 (Set.Ioi r) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' (0:ℝ) (one_ne_zero : (1:ℝ≥0) ≠ 0) h0
    simp at this
  have hdisj : Disjoint (Set.Icc (-r) r) (Set.Ioi r) := by
    rw [Set.disjoint_left]; intro x hx hy; exact absurd hx.2 (not_le.2 hy)
  have hsum := measure_union hdisj (μ := gaussianReal 0 1) measurableSet_Ioi
  have hle : gaussianReal 0 1 (Set.Icc (-r) r ∪ Set.Ioi r) ≤ 1 := prob_le_one
  have : gaussianReal 0 1 (Set.Icc (-r) r) + gaussianReal 0 1 (Set.Ioi r) ≤ 1 := hsum ▸ hle
  by_contra hc
  push_neg at hc
  have h1 : gaussianReal 0 1 (Set.Icc (-r) r) = 1 := le_antisymm prob_le_one hc
  rw [h1] at this
  have : gaussianReal 0 1 (Set.Ioi r) ≤ 0 := by
    exact ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (by simpa using this)
  exact hne (le_antisymm this bot_le)

theorem dis : ¬ (type_of% @OMA.S_mo_475748.main) := by
  rintro ⟨⟨C, p, hC, hp, h⟩, -⟩
  set r := C + 1 with hr
  have hq := gauss_lt r
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (gaussianReal 0 1 (Set.Icc (-r) r)) ^ (k+1) < ENNReal.ofReal p := by
    have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
    have h2 := (this.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp))).and (Filter.eventually_ge_atTop 1)
    obtain ⟨k, hk1, hk2⟩ := h2.exists
    exact ⟨k-1, by rwa [Nat.sub_add_cancel hk2]⟩
  have h0 := h 0 k (fun _ => 1) (fun _ _ _ => le_refl _)
  have hsub : {z : Fin 1 × Fin (k+1) → ℝ | ‖weightedGram (samples (fun _ : Fin (k+1) => (1:ℝ≥0)) z)‖ ≤ C * ((0:ℕ)+1 : ℝ) * ((fun _ : Fin (k+1) => (1:ℝ≥0)) 0 : ℝ)} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-r) r) := by
    intro z hz j _
    obtain ⟨i, j⟩ := j
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have he := entry_le (weightedGram (samples (fun _ : Fin (k+1) => (1:ℝ≥0)) z)) j
    have hz' := le_trans he hz
    have hS : z (0, j) ^ 2 ≤ ∑ j', z (0, j') ^ 2 :=
      Finset.single_le_sum (f := fun j' => z (0, j') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    simp [weightedGram, samples, Matrix.sum_apply, vecMulVec_apply] at hz'
    have h4 : z (0,j) ^ 2 * z (0,j) ^ 2 ≤ (∑ j', z (0, j') ^ 2) * z (0,j) ^ 2 :=
      mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    have hz2 : (∑ j', z (0, j') ^ 2) * z (0,j) ^ 2 ≤ C := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hz'
      nlinarith [hz']
    have hc : (z (0,j)) ^ 2 * z (0,j) ^ 2 ≤ C := h4.trans hz2
    rw [Set.mem_Icc, ← abs_le]
    by_contra hn
    push_neg at hn
    have h1 : 1 < |z (0,j)| := by rw [hr] at hn; linarith
    have e : z (0,j) ^ 2 * z (0,j) ^ 2 = |z (0,j)| ^ 2 * |z (0,j)| ^ 2 := by simp [sq_abs]
    rw [e] at hc
    have h2 : |z (0,j)| ≤ |z (0,j)| ^ 2 := by nlinarith
    have h3 : |z (0,j)| ^ 2 ≤ |z (0,j)| ^ 2 * |z (0,j)| ^ 2 := by nlinarith
    rw [hr] at hn
    linarith
  have := (h0.trans (measure_mono hsub))
  rw [Measure.pi_pi] at this
  simp at this
  exact absurd hk (not_lt.2 this)

end OMA.S_mo_475748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := OMA.S_mo_475748.dis
